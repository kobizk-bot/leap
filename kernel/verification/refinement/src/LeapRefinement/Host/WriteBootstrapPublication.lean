module

public import LeapRefinement.Host.FilePublication
public import LeapRefinement.Host.Twin.Bodies
public import LeapRefinement.Host.Twin.Reads
public import LeapRefinement.Host.Twin.Ops
public import LeapRefinement.Host.FineReplies
public import LeapRefinement.Host.WellBehaved
public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.SessionPoolBody
meta import LeapRefinement.Host.NoBufErr
meta import LeapRefinement.Host.ReadsCores

/-! ABI-polymorphic publication proof for relied `.Ok ()` calls of `snapshot::write_bootstrap`:
1. Derives `NoBufErrOn` across the monomorphized `write_staged` / `encode'` / `flat.writer.*`
   bodies without hardcoding monomorphization suffixes.
2. Decomposes a returning `.Ok ()` coarse evaluation of `snapshot::write_bootstrap` into its
   10 segments (`encode_bootstrap_registry_head`, `stagingLockNew`, `stagingLock`, `stagedCreate`,
   `bufNew`, `encode'`, `bufIntoInner`, `fileSyncAll`, `fsRename`, `stagingUnlock`).
3. Proves the `BoundaryReplay` staging-lock exclusion and unique-live-buffer invariant (`StagingInv`).
4. Steps `BufSink` in lockstep with `SimpleReplies` across the realized staging window to derive
   `published = some (bytes.map u8OfUInt8)`. -/

@[expose] public section

namespace Leap.Host.WriteBootstrapPublication

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.EndStatement Leap.Host.FilePublication Leap.Host.NoBufErr

/-! ### 1. Automatic `NoBufErrOn` derivation for `snapshot.write_staged` -/

derive_no_buf_err Leap.Host.Twin.Body.Kernel.snapshot.write_staged as write_staged_noBufErr
derive_buf_track Leap.Host.Twin.Body.Kernel.snapshot.write_staged

/-! ### 2. Site classifications and coarse decomposition of `snapshot::write_bootstrap` -/

/-- Sites allowed during `encode_bootstrap_registry_head`: pure reply-state-preserving sites (excluding
file/staging-mutex sites) and `pagesGet`. -/
def regSite (s : PureSite) : Bool :=
  match s with
  | .bufNew | .stagingLockNew | .stagingLock | .stagingUnlock => false
  | .pagesGet _ => true
  | _ => keepsReplyState s

/-- Sites allowed during `snapshot::encode::encode'`: `regSite` plus the four `BufWriter` write/seek/flush/pos sites. -/
def encodeSite (s : PureSite) : Bool :=
  regSite s || match s with
  | .bufWriteAll | .bufSeek | .bufFlush | .bufStreamPosition => true
  | _ => false

/-- The 10 fine `Generated.Site` operations that read or mutate `FileState` (excluding `processId` which is read-only). -/
def isFileGenSite : Generated.Site → Bool
  | .fileOpen | .fileSyncAll | .fsRename | .removeFile
  | .bufNew | .bufWriteAll | .bufFlush | .bufSeek | .bufStreamPosition | .bufIntoInner => true
  | _ => false

private theorem encode_bootstrap_registry_head_reads (inp : parse.Input)
    (secs : Slice (U32 × Array U8 32#usize)) (tc : Array U8 32#usize) :
    (Leap.Host.Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_head inp secs tc).ReadsWithin
      (fun s => regSite s = true) := by
  reads_within

private theorem gbind_read_ok {σ : Signature} {k : σ.Site} {arg : σ.Arg k} {α : Type}
    {g : σ.Reply k → Body σ α} {q rest : Cursor σ} {y : α}
    (h : ((Body.read k arg).bind g).eval ((Body.read k arg).bind g).entry q = ok (y, rest)) :
    ∃ (v : σ.Reply k) (t : Nat) (mid : Cursor σ),
      q = ⟨k, arg, v, t⟩ :: mid ∧ (g v).eval (g v).entry mid = ok (y, rest) := by
  obtain ⟨v, mid, hr, hg⟩ := FinePages.gbind_ok h
  obtain ⟨t, rfl⟩ := gread_ok hr
  exact ⟨v, t, mid, rfl, hg⟩

private theorem gread_only_ok {σ : Signature} {k : σ.Site} {arg : σ.Arg k}
    {q rest : Cursor σ} {v : σ.Reply k}
    (h : (Body.read k arg).eval (Body.read k arg).entry q = ok (v, rest)) :
    ∃ t, q = ⟨k, arg, v, t⟩ :: rest :=
  gread_ok h

/-- Coarse decomposition of a returning `.Ok staged` run of `snapshot::write_staged`. -/
theorem write_staged_ok_decompose {dest : std.path.Path} {inp : parse.Input}
    {bs : Slice U8} {secs : Slice (U32 × Array U8 32#usize)} {src : U64 × U64}
    {q rest : Cursor pureSignature} {staged : snapshot.Staged}
    (h : (Leap.Host.Twin.Body.Kernel.snapshot.write_staged dest inp bs secs src).eval
      (Leap.Host.Twin.Body.Kernel.snapshot.write_staged dest inp bs secs src).entry q =
      ok (.Ok staged, rest)) :
    ∃ (file file1 : std.fs.File) (bw bw1 : alloc.io.buffered.bufwriter.BufWriter std.fs.File)
      (cap : Usize) (tSc tBn tBii tSy : Nat) (cs_enc : Cursor pureSignature),
      q = ⟨.stagedCreate, dest, .Ok (staged, file), tSc⟩ ::
          ⟨.bufNew, (cap, file), bw, tBn⟩ ::
          cs_enc ++
          [⟨.bufIntoInner, bw1, .Ok file1, tBii⟩,
           ⟨.fileSyncAll, file1, .Ok (), tSy⟩] ++ rest ∧
      AllReplies (fun r => encodeSite r.site = true) cs_enc ∧
      AllReplies (fun r => !isBufErr r) cs_enc ∧
      (AllReplies sameBwReply q → bw1 = bw ∧ AllReplies (argBwEq bw) cs_enc) := by
  have hnb := write_staged_noBufErr dest inp bs secs src q (.Ok staged) rest h trivial
  obtain ⟨pref, hqpref, hpref_nb⟩ := hnb
  unfold Leap.Host.Twin.Body.Kernel.snapshot.write_staged at h
  obtain ⟨rSc, tSc, q1, hq_, h_next⟩ := gbind_read_ok h; clear h; subst hq_; have h := h_next; clear h_next
  cases rSc with
  | Err e =>
    obtain ⟨heq, _⟩ := FinePages.glift_ok h
    cases Result.ok_injective heq
  | Ok sf =>
    rcases sf with ⟨staged, file⟩
    obtain ⟨cap, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨bw, tBn, q2, hq_, h_next⟩ := gbind_read_ok h; clear h; subst hq_; have h := h_next; clear h_next
    obtain ⟨rEnc, q3, henc, h⟩ := FinePages.gbind_ok h
    obtain ⟨cs_enc, hq2_eq, henc_sites⟩ :=
      Body.ReadsWithin.eval_consumed (P := fun s => encodeSite s = true) (by reads_within) henc
    cases rEnc with
    | Err e =>
      dsimp only at h
      obtain ⟨_, _, _, h⟩ := FinePages.gbind_ok h
      obtain ⟨heq, _⟩ := FinePages.glift_ok h
      cases Result.ok_injective heq
    | Ok bw1 =>
      dsimp only at h
      obtain ⟨rBii, tBii, q4, hq_, h_next⟩ := gbind_read_ok h; clear h; subst hq_; have h := h_next; clear h_next
      cases rBii with
      | Err e =>
        dsimp only at h
        obtain ⟨_, _, h⟩ := FinePages.gbind_lift_ok h
        obtain ⟨_, _, _, h⟩ := FinePages.gbind_ok h
        obtain ⟨heq, _⟩ := FinePages.glift_ok h
        cases Result.ok_injective heq
      | Ok file1 =>
        dsimp only at h
        obtain ⟨rSy, tSy, q5, hq_, h_next⟩ := gbind_read_ok h; clear h; subst hq_; have h := h_next; clear h_next
        cases rSy with
        | Err e =>
          dsimp only at h
          obtain ⟨_, _, _, h⟩ := FinePages.gbind_ok h
          obtain ⟨heq, _⟩ := FinePages.glift_ok h
          cases Result.ok_injective heq
        | Ok u =>
          dsimp only at h
          cases u
          obtain ⟨heq, rfl⟩ := FinePages.glift_ok h
          cases Result.ok_injective heq
          have hpref_eq : pref = ⟨.stagedCreate, dest, .Ok (staged, file), tSc⟩ ::
              ⟨.bufNew, (cap, file), bw, tBn⟩ ::
              cs_enc ++ [⟨.bufIntoInner, bw1, .Ok file1, tBii⟩, ⟨.fileSyncAll, file1, .Ok (), tSy⟩] := by
            have h1 : pref ++ rest =
                (⟨.stagedCreate, dest, .Ok (staged, file), tSc⟩ ::
                  ⟨.bufNew, (cap, file), bw, tBn⟩ ::
                  cs_enc ++ [⟨.bufIntoInner, bw1, .Ok file1, tBii⟩, ⟨.fileSyncAll, file1, .Ok (), tSy⟩]) ++ rest := by
              rw [← hqpref, hq2_eq]
              simp [List.append_assoc]
            exact List.append_cancel_right h1
          refine ⟨file, file1, bw, bw1, cap, tSc, tBn, tBii, tSy, cs_enc, ?_, henc_sites, ?_, ?_⟩
          · rw [hq2_eq]; simp [List.append_assoc]
          · intro r hr
            have := hpref_nb r (by rw [hpref_eq]; simp [hr])
            simp [this]
          · intro hsame_q
            have hsame_q2 : AllReplies sameBwReply q2 := fun r hr =>
              hsame_q r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
            have hbt := buf_track_eval henc, hsame_q2
            obtain ⟨hbw1, pre_bt, hq2_bt, harg_bt⟩ := hbt
            have hpre_eq : cs_enc = pre_bt := List.append_cancel_right (hq2_eq.symm.trans hq2_bt)
            exact ⟨hbw1, hpre_eq ▸ harg_bt⟩

/-- Coarse decomposition of a returning `.Ok ()` run of `snapshot::write_bootstrap`. -/
theorem write_bootstrap_ok_decompose {inp : parse.Input} {dest : std.path.Path}
    {secs : Slice (U32 × Array U8 32#usize)} {tc : Array U8 32#usize}
    {cs : Cursor pureSignature}
    (h : (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).eval
      (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry cs =
      ok (.Ok (), [])) :
    ∃ (cs_reg cs_enc : Cursor pureSignature)
      (m : std.sync.poison.mutex.Mutex Unit)
      (rLock : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
        (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)))
      (guard : std.sync.poison.mutex.MutexGuard Unit)
      (staged : snapshot.Staged) (file file1 : std.fs.File)
      (bw bw1 : alloc.io.buffered.bufwriter.BufWriter std.fs.File) (cap : Usize)
      (tLn tLk tSc tBn tBii tSy tRn tUn : Nat),
      cs = cs_reg ++
           [⟨.stagingLockNew, (), m, tLn⟩,
            ⟨.stagingLock, m, rLock, tLk⟩,
            ⟨.stagedCreate, dest, .Ok (staged, file), tSc⟩,
            ⟨.bufNew, (cap, file), bw, tBn⟩] ++
           cs_enc ++
           [⟨.bufIntoInner, bw1, .Ok file1, tBii⟩,
            ⟨.fileSyncAll, file1, .Ok (), tSy⟩,
            ⟨.fsRename, (staged.path, dest), .Ok (), tRn⟩,
            ⟨.stagingUnlock, guard, (), tUn⟩] ∧
      AllReplies (fun r => regSite r.site = true) cs_reg ∧
      AllReplies (fun r => encodeSite r.site = true) cs_enc ∧
      AllReplies (fun r => !isBufErr r) cs_enc ∧
      (AllReplies sameBwReply cs_enc → bw1 = bw ∧ AllReplies (argBwEq bw) cs_enc) := by
  unfold Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap at h
  obtain ⟨rQ, -, h⟩ := FinePages.gbind_lift_ok h
  cases rQ with
  | Err e =>
    obtain ⟨heq, _⟩ := FinePages.glift_ok h
    cases Result.ok_injective heq
  | Ok u =>
    dsimp only at h
    obtain ⟨rReg, q1, hreg, h⟩ := FinePages.gbind_ok h
    obtain ⟨cs_reg, rfl, hreg_sites⟩ := (encode_bootstrap_registry_head_reads inp secs tc).eval_consumed hreg
    cases rReg with
    | Err e =>
      dsimp only at h
      obtain ⟨heq, _⟩ := FinePages.glift_ok h
      obtain ⟨_, _, heq⟩ := bind_eq_ok heq
      obtain ⟨_, _, heq⟩ := bind_eq_ok heq
      obtain ⟨_, _, heq⟩ := bind_eq_ok heq
      cases Result.ok_injective heq
    | Ok bs =>
      dsimp only at h
      obtain ⟨m, q2, hln, h⟩ := FinePages.gbind_ok h
      unfold Leap.Host.Twin.Body.Kernel.snapshot.STAGING_LOCK at hln
      obtain ⟨tLn, hq1⟩ := gread_only_ok hln
      obtain ⟨rLock, tLk, q3, hq2, h⟩ := gbind_read_ok h
      obtain ⟨guard, -, h⟩ := FinePages.gbind_lift_ok h
      obtain ⟨rStaged, q4, hws, h⟩ := FinePages.gbind_ok h
      cases rStaged with
      | Err e =>
        dsimp only at h
        obtain ⟨_, _, _, _, h⟩ := gbind_read_ok h
        obtain ⟨heq, _⟩ := FinePages.glift_ok h
        cases Result.ok_injective heq
      | Ok staged =>
        dsimp only at h
        obtain ⟨file, file1, bw, bw1, cap, tSc, tBn, tBii, tSy, cs_enc, hq3, henc_sites, henc_nb, henc_bt⟩ :=
          write_staged_ok_decompose hws
        obtain ⟨rRen, q5, hren, h⟩ := FinePages.gbind_ok h
        obtain ⟨_, tUn, q6, hq5, h⟩ := gbind_read_ok h
        obtain ⟨heq, rfl⟩ := FinePages.glift_ok h
        have hren_ok : rRen = .Ok () := Result.ok_injective heq
        subst hren_ok
        unfold Leap.Host.Twin.Body.Kernel.snapshot.Staged.rename at hren
        obtain ⟨rRen0, tRn, q5', hq4, hren⟩ := gbind_read_ok hren
        cases rRen0 with
        | Err e =>
          dsimp only at hren
          obtain ⟨_, _, _, hren⟩ := FinePages.gbind_ok hren
          obtain ⟨heq2, _⟩ := FinePages.glift_ok hren
          cases Result.ok_injective heq2
        | Ok u2 =>
          dsimp only at hren
          cases u2
          obtain ⟨_, hq5'⟩ := FinePages.glift_ok hren
          rw [← hq5'] at hq4
          have hq1' : q1 = ⟨.stagingLockNew, (), m, tLn⟩ :: q2 := hq1
          have hq2' : q2 = ⟨.stagingLock, m, rLock, tLk⟩ :: q3 := hq2
          have hq4' : q4 = ⟨.fsRename, (staged.path, dest), .Ok (), tRn⟩ :: q5 := hq4
          have hq5' : q5 = ⟨.stagingUnlock, guard, (), tUn⟩ :: [] := hq5
          refine ⟨cs_reg, cs_enc, m, rLock, guard, staged, file, file1, bw, bw1, cap,
            tLn, tLk, tSc, tBn, tBii, tSy, tRn, tUn, ?_, hreg_sites, henc_sites, henc_nb, ?_⟩
          · rw [hq1', hq2', hq3, hq4', hq5']
            simp [List.append_assoc]
          · intro hsame_enc
            apply henc_bt
            intro r hr
            rw [hq3, hq4', hq5'] at hr
            simp only [List.cons_append, List.append_assoc, List.nil_append,
              List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | hr | rfl | rfl | rfl | rfl
            · trivial
            · trivial
            · exact hsame_enc r hr
            · trivial
            · trivial
            · trivial
            · trivial

/-- Fine decomposition of `Twin.fineOp .stagedCreate dest` returning `.Ok (staged, file)`:
it reads exactly one `.processId` and one `.fileOpen (staged.path, opts)` with `opts.createNewFlag = true`
returning `.Ok file`. -/
theorem stagedCreate_fine_ok {dest : std.path.Path} {q rest : Cursor Generated.signature}
    {staged : snapshot.Staged} {file : std.fs.File}
    (h : (Twin.fineOp .stagedCreate dest).eval (Twin.fineOp .stagedCreate dest).entry q =
      ok (.Ok (staged, file), rest)) :
    ∃ (pid : U32) (tPid tOpen : Nat) (opts : std.fs.OpenOptions),
      q = ⟨.processId, (), pid, tPid⟩ :: ⟨.fileOpen, (staged.path, opts), .Ok file, tOpen⟩ :: rest ∧
      opts.createNewFlag = true ∧ opts.appendFlag = false := by
  dsimp only [Twin.fineOp, Leap.Host.Generated.Body.TwinLower.stagedCreate] at h
  unfold Leap.Host.Generated.Body.Kernel.snapshot.Staged.create at h
  obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨pid, q1, hr1, h_next⟩ := FinePages.gbind_ok h
  obtain ⟨tPid, hq_⟩ := gread_ok hr1; clear h hr1; subst hq_; have h := h_next; clear h_next
  obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨path, -, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨oo, hoo, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨oo1, hoo1, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨oo2, hoo2, h⟩ := FinePages.gbind_lift_ok h
  obtain ⟨rOpen, q2, hr2, h_next⟩ := FinePages.gbind_ok h
  obtain ⟨tOpen, hq1⟩ := gread_ok hr2
  obtain ⟨heq, hq2⟩ := FinePages.glift_ok h_next
  rw [← hq2] at hq1; clear h hr2 h_next hq2; subst hq1
  cases rOpen with
  | Err e => cases Result.ok_injective heq
  | Ok f =>
    have hsf := Result.ok_injective heq
    cases hsf
    have hoo_eq : oo = ⟨false, false, false, false, false, false⟩ := Result.ok_injective hoo.symm
    subst hoo_eq
    have hoo1_eq : oo1.1 = ⟨false, true, false, false, false, false⟩ := by
      have := Result.ok_injective hoo1.symm
      cases this; rfl
    have hoo2_eq : oo2.1 = ⟨false, true, false, false, false, true⟩ := by
      rw [hoo1_eq] at hoo2
      have := Result.ok_injective hoo2.symm
      cases this; rfl
    exact ⟨pid, tPid, tOpen, oo2.1, rfl, by rw [hoo2_eq], by rw [hoo2_eq]⟩

end Leap.Host.WriteBootstrapPublication

/-! ### 3. `BodyPrefix` bind-splitting and `Generated` `write_bootstrap` lock/buffer ordering -/

namespace Leap.Host.WriteBootstrapPublication

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

/-- Map a `CursorState b.Frame` into `CursorState (b.bind g).Frame` on the `.inl` side. -/
private def csInl {α β : Type} {b : Body Generated.signature α} {g : α → Body Generated.signature β} :
    CursorState b.Frame → CursorState (b.bind g).Frame
  | .running f => .running (.inl f)
  | .waiting f t => .waiting (.inl f) t

/-- Map a `CursorState (g a).Frame` into `CursorState (b.bind g).Frame` on the `.inr` side. -/
private def csInr {α β : Type} {b : Body Generated.signature α} {g : α → Body Generated.signature β}
    (a : α) : CursorState (g a).Frame → CursorState (b.bind g).Frame
  | .running f => .running (.inr ⟨a, f⟩)
  | .waiting f t => .waiting (.inr ⟨a, f⟩) t

/-- Splitting a `BodyPrefix` of `b.bind g` into its `b` prefix and optional `g a` suffix. -/
private theorem bodyPrefix_bind_split_aux {α β : Type} {b : Body Generated.signature α}
    {g : α → Body Generated.signature β}
    {st final : CursorState (b.bind g).Frame} {evs : List BindEvent}
    (h : BodyPrefix (b.bind g) st evs final) :
    (∀ st₁, st = csInl (g := g) st₁ →
      (∃ fin₁, final = csInl (g := g) fin₁ ∧ BodyPrefix b st₁ evs fin₁) ∨
      (∃ a lf evs₁ evs₂ fin₂, evs = evs₁ ++ evs₂ ∧
        BodyPrefix b st₁ evs₁ (.running lf) ∧ b.next lf = .done a ∧
        final = csInr (b := b) a fin₂ ∧
        BodyPrefix (g a) (.running (g a).entry) evs₂ fin₂)) ∧
    (∀ a st₂, st = csInr (b := b) a st₂ →
      ∃ fin₂, final = csInr (b := b) a fin₂ ∧ BodyPrefix (g a) st₂ evs fin₂) := by
  induction h with
  | stop atFrame =>
    constructor
    · intro st₁ hst; subst hst; exact Or.inl ⟨st₁, rfl, .stop _⟩
    · intro a st₂ hst; subst hst; exact ⟨st₂, rfl, .stop _⟩
  | reduce hnext _ ih =>
    constructor
    · intro st₁ hst
      cases st₁ with
      | waiting _ _ => cases hst
      | running f₁ =>
        cases hst
        simp only [Body.bind, Next.translate] at hnext
        cases hb : b.next f₁ with
        | reduce g₁ =>
          rw [hb] at hnext; cases hnext
          rcases ih.1 (.running g₁) rfl with ⟨fin₁, hfin, hp⟩ | ⟨a, lf, e1, e2, fin₂, hev, hp1, hdone, hfin, hp2⟩
          · exact Or.inl ⟨fin₁, hfin, .reduce hb hp⟩
          · exact Or.inr ⟨a, lf, e1, e2, fin₂, hev, .reduce hb hp1, hdone, hfin, hp2⟩
        | done a =>
          rw [hb] at hnext
          simp only at hnext
          cases hnext
          obtain ⟨fin₂, hfin, hp2⟩ := ih.2 a (.running (g a).entry) rfl
          exact Or.inr ⟨a, f₁, [], _, fin₂, rfl, .stop _, hb, hfin, hp2⟩
        | read _ _ _ => rw [hb] at hnext; cases hnext
        | fail _ => rw [hb] at hnext; cases hnext
        | diverge => rw [hb] at hnext; cases hnext
        | unwind _ => rw [hb] at hnext; cases hnext
        | abort _ => rw [hb] at hnext; cases hnext
    · intro a st₂ hst
      cases st₂ with
      | waiting _ _ => cases hst
      | running f₂ =>
        cases hst
        simp only [Body.bind, Next.translate] at hnext
        cases hg : (g a).next f₂ with
        | reduce g₂ =>
          rw [hg] at hnext; cases hnext
          obtain ⟨fin₂, hfin, hp2⟩ := ih.2 a (.running g₂) rfl
          exact ⟨fin₂, hfin, .reduce hg hp2⟩
        | done _ => rw [hg] at hnext; cases hnext
        | read _ _ _ => rw [hg] at hnext; cases hnext
        | fail _ => rw [hg] at hnext; cases hnext
        | diverge => rw [hg] at hnext; cases hnext
        | unwind _ => rw [hg] at hnext; cases hnext
        | abort _ => rw [hg] at hnext; cases hnext
  | enter hnext _ ih =>
    constructor
    · intro st₁ hst
      cases st₁ with
      | waiting _ _ => cases hst
      | running f₁ =>
        cases hst
        simp only [Body.bind, Next.translate] at hnext
        cases hb : b.next f₁ with
        | read k arg res =>
          rw [hb] at hnext; cases hnext
          rcases ih.1 (.waiting f₁ _) rfl with ⟨fin₁, hfin, hp⟩ | ⟨a, lf, e1, e2, fin₂, hev, hp1, hdone, hfin, hp2⟩
          · exact Or.inl ⟨fin₁, hfin, .enter hb hp⟩
          · exact Or.inr ⟨a, lf, _ :: e1, e2, fin₂, by simp [hev], .enter hb hp1, hdone, hfin, hp2⟩
        | reduce _ => rw [hb] at hnext; cases hnext
        | done _ => rw [hb] at hnext; cases hnext
        | fail _ => rw [hb] at hnext; cases hnext
        | diverge => rw [hb] at hnext; cases hnext
        | unwind _ => rw [hb] at hnext; cases hnext
        | abort _ => rw [hb] at hnext; cases hnext
    · intro a st₂ hst
      cases st₂ with
      | waiting _ _ => cases hst
      | running f₂ =>
        cases hst
        simp only [Body.bind, Next.translate] at hnext
        cases hg : (g a).next f₂ with
        | read k arg res =>
          rw [hg] at hnext; cases hnext
          obtain ⟨fin₂, hfin, hp2⟩ := ih.2 a (.waiting f₂ _) rfl
          exact ⟨fin₂, hfin, .enter hg hp2⟩
        | reduce _ => rw [hg] at hnext; cases hnext
        | done _ => rw [hg] at hnext; cases hnext
        | fail _ => rw [hg] at hnext; cases hnext
        | diverge => rw [hg] at hnext; cases hnext
        | unwind _ => rw [hg] at hnext; cases hnext
        | abort _ => rw [hg] at hnext; cases hnext
  | leave hnext _ ih =>
    constructor
    · intro st₁ hst
      cases st₁ with
      | running _ => cases hst
      | waiting f₁ t =>
        cases hst
        simp only [Body.bind, Next.translate] at hnext
        cases hb : b.next f₁ with
        | read k arg res =>
          rw [hb] at hnext; cases hnext
          rcases ih.1 (.running (res _)) rfl with ⟨fin₁, hfin, hp⟩ | ⟨a, lf, e1, e2, fin₂, hev, hp1, hdone, hfin, hp2⟩
          · exact Or.inl ⟨fin₁, hfin, .leave hb hp⟩
          · exact Or.inr ⟨a, lf, _ :: e1, e2, fin₂, by simp [hev], .leave hb hp1, hdone, hfin, hp2⟩
        | reduce _ => rw [hb] at hnext; cases hnext
        | done _ => rw [hb] at hnext; cases hnext
        | fail _ => rw [hb] at hnext; cases hnext
        | diverge => rw [hb] at hnext; cases hnext
        | unwind _ => rw [hb] at hnext; cases hnext
        | abort _ => rw [hb] at hnext; cases hnext
    · intro a st₂ hst
      cases st₂ with
      | running _ => cases hst
      | waiting f₂ t =>
        cases hst
        simp only [Body.bind, Next.translate] at hnext
        cases hg : (g a).next f₂ with
        | read k arg res =>
          rw [hg] at hnext; cases hnext
          obtain ⟨fin₂, hfin, hp2⟩ := ih.2 a (.running (res _)) rfl
          exact ⟨fin₂, hfin, .leave hg hp2⟩
        | reduce _ => rw [hg] at hnext; cases hnext
        | done _ => rw [hg] at hnext; cases hnext
        | fail _ => rw [hg] at hnext; cases hnext
        | diverge => rw [hg] at hnext; cases hnext
        | unwind _ => rw [hg] at hnext; cases hnext
        | abort _ => rw [hg] at hnext; cases hnext

private theorem bodyPrefix_bind_split {α β : Type} {b : Body Generated.signature α}
    {g : α → Body Generated.signature β} {evs : List BindEvent} {final : CursorState (b.bind g).Frame}
    (h : BodyPrefix (b.bind g) (.running (b.bind g).entry) evs final) :
    (∃ fin₁, BodyPrefix b (.running b.entry) evs fin₁) ∨
    (∃ a evs₁ evs₂ fin₂, evs = evs₁ ++ evs₂ ∧
      b.finished evs₁ a ∧ BodyPrefix (g a) (.running (g a).entry) evs₂ fin₂) := by
  rcases (bodyPrefix_bind_split_aux h).1 (.running b.entry) rfl with
    ⟨fin₁, -, hp⟩ | ⟨a, lf, e1, e2, fin₂, hev, hp1, hdone, -, hp2⟩
  · exact Or.inl ⟨fin₁, hp⟩
  · exact Or.inr ⟨a, e1, e2, fin₂, hev, ⟨lf, hp1, hdone⟩, hp2⟩

private def eventSite : BindEvent → Generated.Site
  | .enter _ k _ => k
  | .leave r => r.site

private theorem readsWithin_prefix_mem {α : Type} {P : Generated.Site → Prop}
    {b : Body Generated.signature α} (hb : b.ReadsWithin P)
    {evs : List BindEvent} {final : CursorState b.Frame}
    (hp : BodyPrefix b (.running b.entry) evs final) :
    ∀ e ∈ evs, P (eventSite e) := by
  have ⟨hen, hlv⟩ := hb.prefix hp
  intro e he
  cases e with
  | enter t k a => exact hen t k a he
  | leave r => exact hlv r he

private theorem bodyPrefix_lift_nil {α : Type} {v : Result α} {evs : List BindEvent}
    {final : CursorState (Body.lift (σ := Generated.signature) v).Frame}
    (h : BodyPrefix (Body.lift (σ := Generated.signature) v) (.running ()) evs final) :
    evs = [] := by
  cases evs with
  | nil => rfl
  | cons e es =>
    exact False.elim (readsWithin_prefix_mem (Body.ReadsWithin.lift (P := fun _ => False) v) h e List.mem_cons_self)

private theorem bodyPrefix_lift_bind_split {α β : Type} {v : Result α}
    {g : α → Body Generated.signature β} {evs : List BindEvent}
    {final : CursorState ((Body.lift v).bind g).Frame}
    (h : BodyPrefix ((Body.lift v).bind g) (.running ((Body.lift v).bind g).entry) evs final) :
    evs = [] ∨ ∃ a fin₂, BodyPrefix (g a) (.running (g a).entry) evs fin₂ := by
  rcases bodyPrefix_bind_split h with ⟨_, hp⟩ | ⟨a, e1, e2, fin₂, hev, ⟨_, hp1, _⟩, hp2⟩
  · exact Or.inl (bodyPrefix_lift_nil hp)
  · have h1 := bodyPrefix_lift_nil hp1
    subst h1
    exact Or.inr ⟨a, fin₂, by simpa using hev ▸ hp2⟩

private theorem bodyPrefix_read_prefix {k : Generated.Site} {arg : Generated.Arg k}
    {evs : List BindEvent} {final : CursorState (Body.read (σ := Generated.signature) k arg).Frame}
    (h : BodyPrefix (Body.read (σ := Generated.signature) k arg) (.running none) evs final) :
    evs = [] ∨ (∃ t, evs = [.enter t k arg]) ∨ (∃ t v, evs = [.enter t k arg, .leave ⟨k, arg, v, t⟩]) := by
  cases h with
  | stop => exact Or.inl rfl
  | reduce hn => cases hn
  | enter hn tail =>
    cases hn
    cases tail with
    | stop => exact Or.inr (Or.inl ⟨_, rfl⟩)
    | leave hn2 tail2 =>
      cases hn2
      cases tail2 with
      | stop => exact Or.inr (Or.inr ⟨_, _, rfl⟩)
      | reduce hn3 => cases hn3
      | enter hn3 => cases hn3

private theorem bodyPrefix_read_finished {k : Generated.Site} {arg : Generated.Arg k}
    {evs : List BindEvent} {v : Generated.Reply k}
    (h : (Body.read (σ := Generated.signature) k arg).finished evs v) :
    ∃ t, evs = [.enter t k arg, .leave ⟨k, arg, v, t⟩] := by
  obtain ⟨lf, hp, hdone⟩ := h
  cases hp with
  | stop => cases hdone
  | reduce hn => cases hn
  | enter hn tail =>
    cases hn
    cases tail with
    | leave hn2 tail2 =>
      cases hn2
      cases tail2 with
      | stop =>
        cases hdone
        exact ⟨_, rfl⟩
      | reduce hn3 => cases hn3
      | enter hn3 => cases hn3

private def noFileOrStagingLock : Generated.Site → Bool
  | .mutexLock .staging | .mutexUnlock .staging => false
  | s => !isFileGenSite s

private def noStagingLock : Generated.Site → Bool
  | .mutexLock .staging | .mutexUnlock .staging => false
  | _ => true

private def notBufNew : Generated.Site → Bool
  | .bufNew => false
  | _ => true

private def notFileOpen : Generated.Site → Bool
  | .fileOpen => false
  | _ => true

private theorem gen_encode_bootstrap_registry_head_reads (inp : parse.Input)
    (secs : Slice (U32 × Array U8 32#usize)) (tc : Array U8 32#usize) :
    (Leap.Host.Generated.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_head inp secs tc).ReadsWithin
      (fun s => noFileOrStagingLock s = true) := by
  reads_within

private theorem gen_write_staged_no_staging_lock (dest : std.path.Path) (inp : parse.Input)
    (bs : Slice U8) (secs : Slice (U32 × Array U8 32#usize)) (src : U64 × U64) :
    (Leap.Host.Generated.Body.Kernel.snapshot.write_staged dest inp bs secs src).ReadsWithin
      (fun s => noStagingLock s = true) := by
  reads_within

private theorem gen_staged_rename_no_staging_lock (st : snapshot.Staged) (dest : std.path.Path) :
    (Leap.Host.Generated.Body.Kernel.snapshot.Staged.rename st dest).ReadsWithin
      (fun s => noStagingLock s = true) := by
  reads_within

private theorem gen_staged_rename_no_fileOpen (st : snapshot.Staged) (dest : std.path.Path) :
    (Leap.Host.Generated.Body.Kernel.snapshot.Staged.rename st dest).ReadsWithin
      (fun s => notFileOpen s = true) := by
  reads_within

private theorem gen_staged_create_no_bufNew (dest : std.path.Path) :
    (Leap.Host.Generated.Body.Kernel.snapshot.Staged.create dest).ReadsWithin
      (fun s => notBufNew s = true) := by
  reads_within

private theorem list_append_last_mem {α : Type} {xs ys pre : List α} {a : α}
    (h : pre ++ [a] = xs ++ ys) (hne : ys ≠ []) : a ∈ ys := by
  have h1 : (pre ++ [a]).getLast? = some a := by simp
  rw [h, List.getLast?_append_of_ne_nil _ hne] at h1
  exact List.mem_of_getLast? h1

private theorem list_split_last {α : Type} {xs ys pre : List α} {a : α}
    (h : pre ++ [a] = xs ++ ys) (hne : ys ≠ []) :
    ∃ ys', ys = ys' ++ [a] ∧ pre = xs ++ ys' := by
  have h1 : (pre ++ [a]).getLast? = some a := by simp
  rw [h, List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne] at h1
  have hgl : ys.getLast hne = a := Option.some.inj h1
  refine ⟨ys.dropLast, ?_, ?_⟩
  · conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [hgl]
  · have h2 : pre ++ [a] = (xs ++ ys.dropLast) ++ [a] := by
      rw [h, List.append_assoc]
      congr 1
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [hgl]
    exact List.append_cancel_right h2

private theorem gen_write_staged_no_fileOpen_after_bufNew {dest : std.path.Path} {inp : parse.Input}
    {bs : Slice U8} {secs : Slice (U32 × Array U8 32#usize)} {src : U64 × U64}
    {evs : List BindEvent} {rep : ReplyAt Generated.signature}
    {final : CursorState (Leap.Host.Generated.Body.Kernel.snapshot.write_staged dest inp bs secs src).Frame}
    (h : BodyPrefix (Leap.Host.Generated.Body.Kernel.snapshot.write_staged dest inp bs secs src)
      (.running (Leap.Host.Generated.Body.Kernel.snapshot.write_staged dest inp bs secs src).entry)
      (evs ++ [.leave rep]) final)
    (hopen : rep.site = .fileOpen) :
    ∀ rB, BindEvent.leave rB ∈ evs → rB.site ≠ .bufNew := by
  unfold Leap.Host.Generated.Body.Kernel.snapshot.write_staged at h
  rcases bodyPrefix_bind_split h with ⟨_, hp1⟩ | ⟨rSc, e1, e2, _, hev, hfin1, hp2⟩
  · intro rB hrB hbn
    have hnb := readsWithin_prefix_mem (gen_staged_create_no_bufNew dest) hp1 (.leave rB) (List.mem_append_left _ hrB)
    simp [eventSite, hbn, notBufNew] at hnb
  · have hno_open : ∀ e ∈ e2, notFileOpen (eventSite e) = true := by
      cases rSc with
      | Err e =>
        have hnil := bodyPrefix_lift_nil hp2
        rw [hnil]; intro _ hm; cases hm
      | Ok sf =>
        dsimp only at hp2
        rcases bodyPrefix_lift_bind_split hp2 with hnil | ⟨i, _, hp3⟩
        · rw [hnil]; intro _ hm; cases hm
        · rcases bodyPrefix_bind_split hp3 with ⟨_, hpBn⟩ | ⟨bw, e3, e4, _, hev3, hfinBn, hp4⟩
          · intro e hm
            rcases bodyPrefix_read_prefix hpBn with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩
            · rw [h0] at hm; cases hm
            · rw [h1] at hm; simp at hm; subst hm; rfl
            · rw [h2] at hm; simp at hm; rcases hm with rfl | rfl <;> rfl
          · intro e hm
            rw [hev3] at hm
            rcases List.mem_append.mp hm with hm3 | hm4
            · obtain ⟨t, ht⟩ := bodyPrefix_read_finished hfinBn
              rw [ht] at hm3; simp at hm3; rcases hm3 with rfl | rfl <;> rfl
            · refine readsWithin_prefix_mem (P := fun s => notFileOpen s = true) ?_ hp4 e hm4
              refine Body.ReadsWithin.bind ?_ ?_
              · reads_within
              · intro r1
                cases r1 with
                | Err e =>
                  dsimp only
                  refine Body.ReadsWithin.bind ?_ (fun _ => Body.ReadsWithin.lift _)
                  reads_within
                | Ok bw1 =>
                  dsimp only
                  refine Body.ReadsWithin.bind ((by exact Body.ReadsWithin.read (by rfl) _)) fun r2 => ?_
                  cases r2 with
                  | Err e =>
                    dsimp only
                    refine Body.ReadsWithin.bind (Body.ReadsWithin.lift _) fun _ =>
                      Body.ReadsWithin.bind ?_ (fun _ => Body.ReadsWithin.lift _)
                    reads_within
                  | Ok f1 =>
                    dsimp only
                    refine Body.ReadsWithin.bind ((by exact Body.ReadsWithin.read (by rfl) _)) fun r3 => ?_
                    cases r3 with
                    | Err e =>
                      dsimp only
                      refine Body.ReadsWithin.bind ?_ (fun _ => Body.ReadsWithin.lift _)
                      reads_within
                    | Ok _ =>
                      dsimp only
                      exact Body.ReadsWithin.lift _
    cases e2 with
    | nil =>
      simp at hev
      intro rB hrB hbn
      have hnb := readsWithin_prefix_mem (gen_staged_create_no_bufNew dest) hfin1.choose_spec.1 (.leave rB)
        (hev ▸ List.mem_append_left _ hrB)
      simp [eventSite, hbn, notBufNew] at hnb
    | cons x xs =>
      have hmem := list_append_last_mem hev (List.cons_ne_nil x xs)
      have hbad := hno_open (.leave rep) hmem
      simp [eventSite, hopen, notFileOpen] at hbad

/-- In `Generated.Body.Kernel.snapshot.write_bootstrap`, every file-site return occurs strictly after
`mutexLock .staging` and strictly before `mutexUnlock .staging`, and `fileOpen` occurs before any `bufNew`. -/
theorem write_bootstrap_gen_prefix {inp : parse.Input} {dest : std.path.Path}
    {secs : Slice (U32 × Array U8 32#usize)} {tc : Array U8 32#usize}
    {evs : List BindEvent} {rep : ReplyAt Generated.signature}
    {final : CursorState (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).Frame}
    (h : BodyPrefix (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap inp dest secs tc)
      (.running (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry)
      (evs ++ [.leave rep]) final) :
    (isFileGenSite rep.site = true →
      (∃ rLk, BindEvent.leave rLk ∈ evs ∧ rLk.site = .mutexLock .staging) ∧
      (∀ rU, BindEvent.leave rU ∈ evs → rU.site ≠ .mutexUnlock .staging)) ∧
    (rep.site = .fileOpen → ∀ rB, BindEvent.leave rB ∈ evs → rB.site ≠ .bufNew) := by
  unfold Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap at h
  have hne : evs ++ [.leave rep] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  rcases bodyPrefix_lift_bind_split h with hnil | ⟨rQ, _, h⟩
  · exact absurd hnil hne
  cases rQ with
  | Err _ => exact absurd (bodyPrefix_lift_nil h) hne
  | Ok _ =>
    dsimp only at h
    rcases bodyPrefix_bind_split h with ⟨_, hreg⟩ | ⟨rReg, eReg, eAfterReg, _, hevReg, hfinReg, h⟩
    · have hbad := readsWithin_prefix_mem (gen_encode_bootstrap_registry_head_reads inp secs tc) hreg (.leave rep) (by simp)
      refine ⟨fun hf => ?_, fun ho => ?_⟩
      · cases hrep : rep.site <;> simp [eventSite, hrep, noFileOrStagingLock, isFileGenSite] at hbad hf
      · simp [eventSite, ho, noFileOrStagingLock, isFileGenSite] at hbad
    cases rReg with
    | Err _ =>
      have hnil := bodyPrefix_lift_nil h
      rw [hnil, List.append_nil] at hevReg
      have hbad := readsWithin_prefix_mem (gen_encode_bootstrap_registry_head_reads inp secs tc) hfinReg.choose_spec.1 (.leave rep)
        (by rw [← hevReg]; simp)
      refine ⟨fun hf => ?_, fun ho => ?_⟩
      · cases hrep : rep.site <;> simp [eventSite, hrep, noFileOrStagingLock, isFileGenSite] at hbad hf
      · simp [eventSite, ho, noFileOrStagingLock, isFileGenSite] at hbad
    | Ok bs =>
      dsimp only at h
      have hreg_ok : ∀ e ∈ eReg, noFileOrStagingLock (eventSite e) = true :=
        readsWithin_prefix_mem (gen_encode_bootstrap_registry_head_reads inp secs tc) hfinReg.choose_spec.1
      rcases bodyPrefix_bind_split h with ⟨_, hln⟩ | ⟨m, eLn, eAfterLn, _, hevLn, hfinLn, h⟩
      · have hbad : isFileGenSite rep.site = false := by
          cases eAfterReg with
          | nil =>
            simp at hevReg
            have h1 := hreg_ok (.leave rep) (by rw [← hevReg]; simp)
            cases hrep : rep.site <;> simp [eventSite, hrep, noFileOrStagingLock, isFileGenSite] at h1 ⊢
          | cons x xs =>
            have hmem := list_append_last_mem hevReg (List.cons_ne_nil x xs)
            unfold Leap.Host.Generated.Body.Kernel.snapshot.STAGING_LOCK at hln
            rcases bodyPrefix_read_prefix hln with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩
            · rw [h0] at hmem; cases hmem
            · rw [h1] at hmem; simp at hmem
            · rw [h2] at hmem; simp at hmem; subst hmem; rfl
        exact ⟨fun hf => (by rw [hf] at hbad; cases hbad), fun ho => (by rw [ho] at hbad; cases hbad)⟩
      rcases bodyPrefix_bind_split h with ⟨_, hlk⟩ | ⟨rLk, eLk, eAfterLk, _, hevLk, hfinLk, h⟩
      · have hbad : isFileGenSite rep.site = false := by
          cases eAfterLn with
          | nil =>
            simp at hevLn; rw [hevLn] at hevReg
            unfold Leap.Host.Generated.Body.Kernel.snapshot.STAGING_LOCK at hfinLn
            obtain ⟨_, ht⟩ := bodyPrefix_read_finished hfinLn
            have hmem := list_append_last_mem hevReg (by rw [ht]; exact List.cons_ne_nil _ _)
            rw [ht] at hmem; simp at hmem; subst hmem; rfl
          | cons x xs =>
            have hmem := list_append_last_mem (by rw [hevReg, hevLn, ← List.append_assoc]) (List.cons_ne_nil x xs)
            rcases bodyPrefix_read_prefix hlk with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩
            · rw [h0] at hmem; cases hmem
            · rw [h1] at hmem; simp at hmem
            · rw [h2] at hmem; simp at hmem; subst hmem; rfl
        exact ⟨fun hf => (by rw [hf] at hbad; cases hbad), fun ho => (by rw [ho] at hbad; cases hbad)⟩
      obtain ⟨tLk, heLk⟩ := bodyPrefix_read_finished hfinLk
      unfold Leap.Host.Generated.Body.Kernel.snapshot.STAGING_LOCK at hfinLn
      obtain ⟨tLn, heLn⟩ := bodyPrefix_read_finished hfinLn
      have hpre_no_file : ∀ r, BindEvent.leave r ∈ eReg ++ eLn ++ eLk → isFileGenSite r.site = false := by
        intro r hm
        rw [heLn, heLk] at hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (hr | (h1 | h2)) | (h3 | h4)
        · have h1 := hreg_ok (.leave r) hr
          cases hrep : r.site <;> simp [eventSite, hrep, noFileOrStagingLock, isFileGenSite] at h1 ⊢
        · cases h1
        · cases h2; rfl
        · cases h3
        · cases h4; rfl
      have hpre_no_unl : ∀ rU, BindEvent.leave rU ∈ eReg ++ eLn ++ eLk → rU.site ≠ .mutexUnlock .staging := by
        intro rU hm hunl
        rw [heLn, heLk] at hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (hr | (h1 | h2)) | (h3 | h4)
        · have h1 := hreg_ok (.leave rU) hr
          simp [eventSite, hunl, noFileOrStagingLock] at h1
        · cases h1
        · cases h2; cases hunl
        · cases h3
        · cases h4; cases hunl
      have hpre_no_buf : ∀ rB, BindEvent.leave rB ∈ eReg ++ eLn ++ eLk → rB.site ≠ .bufNew := by
        intro rB hm hbn
        have hf := hpre_no_file rB hm
        rw [hbn] at hf; cases hf
      have hlk_in_pre : BindEvent.leave ⟨.mutexLock .staging, m, rLk, tLk⟩ ∈ eReg ++ eLn ++ eLk := by
        rw [heLk]; simp
      rcases bodyPrefix_lift_bind_split h with hnil | ⟨guard, _, h⟩
      · have heq : evs ++ [.leave rep] = eReg ++ eLn ++ eLk := by
          rw [hevReg, hevLn, hevLk, hnil]; simp [List.append_assoc]
        have hbad := hpre_no_file rep (by rw [← heq]; simp)
        exact ⟨fun hf => (by rw [hf] at hbad; cases hbad), fun ho => (by rw [ho] at hbad; cases hbad)⟩
      have hsplit_all : evs ++ [.leave rep] = (eReg ++ eLn ++ eLk) ++ eAfterLk := by
        rw [hevReg, hevLn, hevLk]; simp [List.append_assoc]
      rcases bodyPrefix_bind_split h with ⟨_, hws⟩ | ⟨r3, eWs, ePostWs, _, hevWs, hfinWs, h⟩
      · cases eAfterLk with
        | nil =>
          simp only [List.append_nil] at hsplit_all
          have hbad := hpre_no_file rep (by rw [← hsplit_all]; simp)
          exact ⟨fun hf => (by rw [hf] at hbad; cases hbad), fun ho => (by rw [ho] at hbad; cases hbad)⟩
        | cons x xs =>
          obtain ⟨eMid, heMid, hevs_eq⟩ := list_split_last hsplit_all (List.cons_ne_nil x xs)
          rw [heMid] at hws
          constructor
          · intro _
            refine ⟨⟨_, by rw [hevs_eq]; exact List.mem_append_left _ hlk_in_pre, rfl⟩, fun rU hrU hunl => ?_⟩
            rw [hevs_eq] at hrU
            rcases List.mem_append.mp hrU with h1 | h2
            · exact hpre_no_unl rU h1 hunl
            · have hns := readsWithin_prefix_mem (gen_write_staged_no_staging_lock dest inp bs.deref secs snapshot.BOOTSTRAP_SOURCE)
                hws (.leave rU) (List.mem_append_left _ h2)
              simp [eventSite, hunl, noStagingLock] at hns
          · intro hopen rB hrB
            rw [hevs_eq] at hrB
            rcases List.mem_append.mp hrB with h1 | h2
            · exact hpre_no_buf rB h1
            · exact gen_write_staged_no_fileOpen_after_bufNew hws hopen rB h2
      · have hws_no_unl : ∀ rU, BindEvent.leave rU ∈ eWs → rU.site ≠ .mutexUnlock .staging := by
          intro rU hm hunl
          have hns := readsWithin_prefix_mem (gen_write_staged_no_staging_lock dest inp bs.deref secs snapshot.BOOTSTRAP_SOURCE)
            hfinWs.choose_spec.1 (.leave rU) hm
          simp [eventSite, hunl, noStagingLock] at hns
        cases ePostWs with
        | nil =>
          simp at hevWs; rw [hevWs] at hsplit_all
          cases eWs with
          | nil =>
            simp only [List.append_nil] at hsplit_all
            have hbad := hpre_no_file rep (by rw [← hsplit_all]; simp)
            exact ⟨fun hf => (by rw [hf] at hbad; cases hbad), fun ho => (by rw [ho] at hbad; cases hbad)⟩
          | cons x xs =>
            obtain ⟨eMid, heMid, hevs_eq⟩ := list_split_last hsplit_all (List.cons_ne_nil x xs)
            obtain ⟨_, hws, _⟩ := hfinWs
            rw [heMid] at hws
            constructor
            · intro _
              refine ⟨⟨_, by rw [hevs_eq]; exact List.mem_append_left _ hlk_in_pre, rfl⟩, fun rU hrU => ?_⟩
              rw [hevs_eq] at hrU
              rcases List.mem_append.mp hrU with h1 | h2
              · exact hpre_no_unl rU h1
              · exact hws_no_unl rU (by rw [heMid]; exact List.mem_append_left _ h2)
            · intro hopen rB hrB
              rw [hevs_eq] at hrB
              rcases List.mem_append.mp hrB with h1 | h2
              · exact hpre_no_buf rB h1
              · exact gen_write_staged_no_fileOpen_after_bufNew hws hopen rB h2
        | cons px pxs =>
          have hsplit_post : evs ++ [.leave rep] = ((eReg ++ eLn ++ eLk) ++ eWs) ++ (px :: pxs) := by
            rw [hsplit_all, hevWs, ← List.append_assoc]
          obtain ⟨ePostMid, hePostMid, hevs_post⟩ := list_split_last hsplit_post (List.cons_ne_nil px pxs)
          have hrep_in_post : BindEvent.leave rep ∈ px :: pxs := by rw [hePostMid]; simp
          cases r3 with
          | Err _ =>
            dsimp only at h
            have hbad : isFileGenSite rep.site = false := by
              rcases bodyPrefix_bind_split h with ⟨_, hunl⟩ | ⟨_, eU, eA, _, hevU, hfinU, hlift⟩
              · rcases bodyPrefix_read_prefix hunl with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩
                · rw [h0] at hrep_in_post; cases hrep_in_post
                · rw [h1] at hrep_in_post; simp at hrep_in_post
                · rw [h2] at hrep_in_post; simp at hrep_in_post; subst hrep_in_post; rfl
              · have hnil := bodyPrefix_lift_nil hlift
                rw [hnil, List.append_nil] at hevU
                obtain ⟨_, ht⟩ := bodyPrefix_read_finished hfinU
                rw [hevU, ht] at hrep_in_post; simp at hrep_in_post; subst hrep_in_post; rfl
            exact ⟨fun hf => (by rw [hf] at hbad; cases hbad), fun ho => (by rw [ho] at hbad; cases hbad)⟩
          | Ok st =>
            dsimp only at h
            have hno_open_post : rep.site ≠ .fileOpen := by
              intro hopen
              rcases bodyPrefix_bind_split h with ⟨_, hren⟩ | ⟨_, eRen, eAfterRen, _, hevR, hfinR, hunl⟩
              · have hno := readsWithin_prefix_mem (gen_staged_rename_no_fileOpen st dest) hren (.leave rep) hrep_in_post
                simp [eventSite, hopen, notFileOpen] at hno
              · rw [hevR] at hrep_in_post
                rcases List.mem_append.mp hrep_in_post with hm1 | hm2
                · have hno := readsWithin_prefix_mem (gen_staged_rename_no_fileOpen st dest) hfinR.choose_spec.1 (.leave rep) hm1
                  simp [eventSite, hopen, notFileOpen] at hno
                · rcases bodyPrefix_bind_split hunl with ⟨_, hu⟩ | ⟨_, eU, eA, _, hevU, hfinU, hlift⟩
                  · rcases bodyPrefix_read_prefix hu with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩
                    · rw [h0] at hm2; cases hm2
                    · rw [h1] at hm2; simp at hm2
                    · rw [h2] at hm2; simp at hm2; subst hm2; cases hopen
                  · have hnil := bodyPrefix_lift_nil hlift
                    rw [hnil, List.append_nil] at hevU
                    obtain ⟨_, ht⟩ := bodyPrefix_read_finished hfinU
                    rw [hevU, ht] at hm2; simp at hm2; subst hm2; cases hopen
            refine ⟨fun hfile => ?_, fun hopen => absurd hopen hno_open_post⟩
            rcases bodyPrefix_bind_split h with ⟨_, hren⟩ | ⟨_, eRen, eAfterRen, _, hevR, hfinR, hunl⟩
            · refine ⟨⟨_, by rw [hevs_post]; exact List.mem_append_left _ (List.mem_append_left _ hlk_in_pre), rfl⟩, fun rU hrU hunl => ?_⟩
              rw [hevs_post] at hrU
              rcases List.mem_append.mp hrU with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact hpre_no_unl rU h1 hunl
                · exact hws_no_unl rU h2 hunl
              · have hns := readsWithin_prefix_mem (gen_staged_rename_no_staging_lock st dest) hren (.leave rU)
                  (by rw [hePostMid]; exact List.mem_append_left _ h3)
                simp [eventSite, hunl, noStagingLock] at hns
            · cases eAfterRen with
              | nil =>
                simp at hevR
                refine ⟨⟨_, by rw [hevs_post]; exact List.mem_append_left _ (List.mem_append_left _ hlk_in_pre), rfl⟩, fun rU hrU hunl => ?_⟩
                rw [hevs_post] at hrU
                rcases List.mem_append.mp hrU with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact hpre_no_unl rU h1 hunl
                  · exact hws_no_unl rU h2 hunl
                · have hns := readsWithin_prefix_mem (gen_staged_rename_no_staging_lock st dest) hfinR.choose_spec.1 (.leave rU)
                    (by rw [← hevR, hePostMid]; exact List.mem_append_left _ h3)
                  simp [eventSite, hunl, noStagingLock] at hns
              | cons ux uxs =>
                have hmem := list_append_last_mem (hePostMid.symm.trans hevR) (List.cons_ne_nil ux uxs)
                exfalso
                rcases bodyPrefix_bind_split hunl with ⟨_, hu⟩ | ⟨_, eU, eA, _, hevU, hfinU, hlift⟩
                · rcases bodyPrefix_read_prefix hu with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩
                  · rw [h0] at hmem; cases hmem
                  · rw [h1] at hmem; simp at hmem
                  · rw [h2] at hmem; simp at hmem; subst hmem; simp [isFileGenSite] at hfile
                · have hnil := bodyPrefix_lift_nil hlift
                  rw [hnil, List.append_nil] at hevU
                  obtain ⟨_, ht⟩ := bodyPrefix_read_finished hfinU
                  rw [hevU, ht] at hmem; simp at hmem; subst hmem; simp [isFileGenSite] at hfile

end Leap.Host.WriteBootstrapPublication

/-! ### 4. Staging-lock exclusion invariant across `BoundaryReplay` -/

namespace Leap.Host.WriteBootstrapPublication

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

/-- Lane/ticket pair used as `Mutex.holder` key. -/
abbrev actKey {p : Nat} (a : Activation p) : ResourceId p .lane × ResourceId p .invocation :=
  (a.lane, a.ticket)

theorem actKey_inj {p : Nat} {a b : Activation p} (h : actKey a = actKey b) : a = b := by
  cases a; cases b; cases h; rfl

/-- An ABI's `CodeTable` is file-disciplined if:
1. every non-`.stagedDrop` entry reads file sites only strictly between `mutexLock .staging` and
   `mutexUnlock .staging`; and
2. every `.stagedDrop` entry never reads `.fileOpen` or `.bufNew`. -/
def FileDisciplinedCode {A : ABI} (code : CodeTable A) : Prop :=
  (∀ (e : Entry A), (∀ path, e ≠ .stagedDrop path) →
    ∀ {evs : List BindEvent} {rep : ReplyAt Generated.signature}
      {final : CursorState (code e).body.Frame},
      BodyPrefix (code e).body (.running (code e).body.entry) (evs ++ [.leave rep]) final →
      isFileGenSite rep.site = true →
      (∃ rLk, BindEvent.leave rLk ∈ evs ∧ rLk.site = .mutexLock .staging) ∧
      (∀ rU, BindEvent.leave rU ∈ evs → rU.site ≠ .mutexUnlock .staging)) ∧
  (∀ (path : std.path.PathBuf) {evs : List BindEvent} {rep : ReplyAt Generated.signature}
      {final : CursorState (code (.stagedDrop path)).body.Frame},
      BodyPrefix (code (.stagedDrop path)).body (.running (code (.stagedDrop path)).body.entry)
        (evs ++ [.leave rep]) final →
      rep.site ≠ .fileOpen ∧ rep.site ≠ .bufNew)

/-- Any entry whose body reads no file site trivially satisfies the non-`.stagedDrop` clause of `FileDisciplinedCode`. -/
theorem fileDisciplined_of_readsWithin {α : Type} {b : Body Generated.signature α}
    (hrw : b.ReadsWithin (fun s => isFileGenSite s = false))
    {evs : List BindEvent} {rep : ReplyAt Generated.signature} {final : CursorState b.Frame}
    (hp : BodyPrefix b (.running b.entry) (evs ++ [.leave rep]) final)
    (hf : isFileGenSite rep.site = true) :
    (∃ rLk, BindEvent.leave rLk ∈ evs ∧ rLk.site = .mutexLock .staging) ∧
    (∀ rU, BindEvent.leave rU ∈ evs → rU.site ≠ .mutexUnlock .staging) := by
  have hbad := (hrw.prefix hp).2 rep (by simp)
  rw [hf] at hbad; cases hbad

/-- Every `fr` in a `StackHistory` sits on `lane`, has serial `< n`, and satisfies `SuspendedAt`. -/
private theorem stackHistory_mem_props {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {lane : ResourceId p .lane} {n : Nat} {stack : List (Saved code p)}
    (hs : StackHistory hist lane n stack) {fr : Saved code p} (hmem : fr ∈ stack) :
    fr.activation.lane = lane ∧ fr.activation.ticket.serial < n ∧
      (fr.unwinding = false → BodyPrefix (code fr.entry).body (.running (code fr.entry).body.entry)
        (fr.entry.events fr.activation hist) fr.frame) := by
  induction hs with
  | nil => cases hmem
  | @cons n frame tail onLane issued prefixRun older ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact ⟨onLane, issued, fun hu => by simpa [SuspendedAt, hu] using prefixRun⟩
    · obtain ⟨hl, hlt, hpr⟩ := ih htail
      exact ⟨hl, Nat.lt_trans hlt issued, hpr⟩

/-- Distinct activations along a `StackHistory`: top frame's activation differs from every tail frame's. -/
private theorem stackHistory_head_ne_tail {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {lane : ResourceId p .lane} {n : Nat}
    {top : Saved code p} {tail : List (Saved code p)}
    (hs : StackHistory hist lane n (top :: tail)) {fr : Saved code p} (hmem : fr ∈ tail) :
    fr.activation ≠ top.activation := by
  cases hs with
  | cons _ _ _ older =>
    obtain ⟨_, hlt, _⟩ := stackHistory_mem_props older hmem
    intro heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt

private theorem stackHistory_second_ne_tail {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {lane : ResourceId p .lane} {n : Nat}
    {cfr fr : Saved code p} {stack : List (Saved code p)}
    (hs : StackHistory hist lane n (cfr :: fr :: stack)) {f : Saved code p} (hmem : f ∈ stack) :
    f.activation ≠ fr.activation := by
  cases hs with
  | cons _ _ _ older => exact stackHistory_head_ne_tail older hmem

/-- Staging-mutex exclusion invariant across `BoundaryReplay`. -/
structure StagingInv {A : ABI} {p : Nat} (code : CodeTable A)
    (hist : List (Label A p)) (r : Resources code p) : Prop where
  actHist : ActivationHistory hist r.activations
  onlyZero : ∀ c cell, r.cells.stdMutexes.entries .staging c = some cell → c = 0
  nonTopNonLeaf : ∀ lane top tail, r.stack lane = top :: tail → ∀ fr ∈ tail, fr.entry.resourceLeaf = false
  guardOwned : ∀ lane fr, fr ∈ r.stack lane → ∀ c, DropItem.guard .staging c ∈ fr.drops →
    c = 0 ∧ ∃ pois last, r.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey fr.activation, false), pois, last⟩
  guardNodup : ∀ lane fr, fr ∈ r.stack lane → ∀ pre post,
    fr.drops = pre ++ DropItem.guard .staging 0 :: post → DropItem.guard .staging 0 ∉ pre ++ post
  stagedNeedsGuard : ∀ lane fr, fr ∈ r.stack lane → ∀ d ∈ fr.drops,
    d.isStagedOrBuf = true → DropItem.guard .staging 0 ∈ fr.drops
  stagedDropParent : ∀ lane fr, fr ∈ r.stack lane → ∀ path, fr.entry = .stagedDrop path →
    ∃ parent pre post, fr.parent = some parent ∧
      r.stack lane = pre ++ fr :: post ∧
      ∃ frP ∈ post, frP.activation = parent ∧ frP.unwinding = true ∧ DropItem.guard .staging 0 ∈ frP.drops
  lockDropSync : ∀ lane fr, fr ∈ r.stack lane → fr.unwinding = false →
    (∃ rLk, BindEvent.leave rLk ∈ bindEvents fr.activation hist ∧ rLk.site = .mutexLock .staging) →
    (∀ rU, BindEvent.leave rU ∈ bindEvents fr.activation hist → rU.site ≠ .mutexUnlock .staging) →
    DropItem.guard .staging 0 ∈ fr.drops

private theorem StagingInv.framesAt {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r : Resources code p}
    (inv : StagingInv code hist r) (lane : ResourceId p .lane) :
    StackHistory hist lane r.nextTicket (r.stack lane) :=
  inv.actHist.frames lane

private theorem nonTopNonLeaf_pop2 {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r r' : Resources code p}
    (inv : StagingInv code hist r) {lane0 : ResourceId p .lane}
    {cfr fr fr' : Saved code p} {stack : List (Saved code p)}
    (hst : r.stack lane0 = cfr :: fr :: stack)
    (hst' : r'.stack lane0 = fr' :: stack)
    (hoth : ∀ lane, lane ≠ lane0 → r'.stack lane = r.stack lane) :
    ∀ lane top tail, r'.stack lane = top :: tail → ∀ f ∈ tail, f.entry.resourceLeaf = false := by
  intro lane top tail hst_l f hf
  by_cases hl : lane = lane0
  · subst hl; rw [hst'] at hst_l; obtain ⟨_, rfl⟩ := List.cons.inj hst_l
    exact inv.nonTopNonLeaf lane _ _ hst f (List.mem_cons_of_mem _ hf)
  · rw [hoth lane hl] at hst_l; exact inv.nonTopNonLeaf lane top tail hst_l f hf

private theorem nonTopNonLeaf_top_update {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r r' : Resources code p}
    (inv : StagingInv code hist r) {lane0 : ResourceId p .lane}
    {fr fr' : Saved code p} {stack : List (Saved code p)}
    (hst : r.stack lane0 = fr :: stack)
    (hst' : r'.stack lane0 = fr' :: stack)
    (hoth : ∀ lane, lane ≠ lane0 → r'.stack lane = r.stack lane) :
    ∀ lane top tail, r'.stack lane = top :: tail → ∀ f ∈ tail, f.entry.resourceLeaf = false := by
  intro lane top tail hst_l f hf
  by_cases hl : lane = lane0
  · subst hl; rw [hst'] at hst_l; obtain ⟨_, rfl⟩ := List.cons.inj hst_l
    exact inv.nonTopNonLeaf lane fr stack hst f hf
  · rw [hoth lane hl] at hst_l; exact inv.nonTopNonLeaf lane top tail hst_l f hf

private theorem removeOne_mem_of_ne {α : Type} {x y : α} {xs ys : List α}
    (hrem : RemoveOne x xs ys) (hy : y ∈ xs) (hne : y ≠ x) : y ∈ ys := by
  obtain ⟨pre, post, rfl, rfl⟩ := hrem
  simp only [List.mem_append, List.mem_cons] at hy ⊢
  rcases hy with h1 | rfl | h2
  · exact Or.inl h1
  · exact absurd rfl hne
  · exact Or.inr h2

private theorem removeOne_subset {α : Type} {x y : α} {xs ys : List α}
    (hrem : RemoveOne x xs ys) (hy : y ∈ ys) : y ∈ xs := by
  obtain ⟨pre, post, rfl, rfl⟩ := hrem
  simp only [List.mem_append, List.mem_cons] at hy ⊢
  rcases hy with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inr h2)

private theorem removeIfPresent_subset {α : Type} {x y : α} {xs ys : List α}
    (hrem : RemoveIfPresent x xs ys) (hy : y ∈ ys) : y ∈ xs := by
  rcases hrem with ⟨_, rfl⟩ | hr
  · exact hy
  · exact removeOne_subset hr hy

private theorem removeIfPresent_mem_of_ne {α : Type} {x y : α} {xs ys : List α}
    (hrem : RemoveIfPresent x xs ys) (hy : y ∈ xs) (hne : y ≠ x) : y ∈ ys := by
  rcases hrem with ⟨_, rfl⟩ | hr
  · exact hy
  · exact removeOne_mem_of_ne hr hy hne

private theorem removeOne_nodup_of_nodup {α : Type} {x y : α} {xs ys : List α}
    (hrem : RemoveOne y xs ys)
    (hn : ∀ pre post, xs = pre ++ x :: post → x ∉ pre ++ post) :
    ∀ pre post, ys = pre ++ x :: post → x ∉ pre ++ post := by
  obtain ⟨p1, q1, rfl, rfl⟩ := hrem
  intro p2 q2 heq hmem
  induction p1 generalizing p2 with
  | nil =>
    simp only [List.nil_append] at heq ⊢
    subst heq
    have h := hn (y :: p2) q2 (by simp)
    exact h (List.mem_cons_of_mem _ hmem)
  | cons a p1 ih =>
    cases p2 with
    | nil =>
      simp only [List.cons_append, List.nil_append] at heq hmem
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      have h := hn [] (p1 ++ y :: q1) rfl
      simp only [List.nil_append, List.mem_append, List.mem_cons] at h
      rcases List.mem_append.mp hmem with h1 | h2
      · exact h (Or.inl h1)
      · exact h (Or.inr (Or.inr h2))
    | cons b p2 =>
      simp only [List.cons_append] at heq hmem
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have hn' : ∀ pre post, p1 ++ y :: q1 = pre ++ x :: post → x ∉ pre ++ post := by
        intro pre post heq' hmem'
        exact hn (a :: pre) post (by simp [heq']) (List.mem_cons_of_mem _ hmem')
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have h := hn [] (p1 ++ y :: q1) rfl
        have hxa : x ∈ p1 ++ q1 := by rw [htail]; simp
        rcases List.mem_append.mp hxa with h1 | h2
        · exact h (by simp [h1])
        · exact h (by simp [h2])
      · exact ih hn' p2 htail hmem'

private theorem removeIfPresent_nodup_of_nodup {α : Type} {x y : α} {xs ys : List α}
    (hrem : RemoveIfPresent y xs ys)
    (hn : ∀ pre post, xs = pre ++ x :: post → x ∉ pre ++ post) :
    ∀ pre post, ys = pre ++ x :: post → x ∉ pre ++ post := by
  rcases hrem with ⟨_, rfl⟩ | hr
  · exact hn
  · exact removeOne_nodup_of_nodup hr hn

private theorem bindEvents_append_other {A : ABI} {p : Nat} {owner : Activation p}
    {hist : List (Label A p)} {l : Label A p} (hne : l.activation ≠ owner) :
    bindEvents owner (hist ++ [l]) = bindEvents owner hist := by
  rw [bindEvents_append]
  suffices h : bindEvents owner [l] = [] by rw [h, List.append_nil]
  obtain ⟨act, obs⟩ := l
  dsimp only at hne
  cases obs <;> simp [bindEvents, hne]

private theorem bindEvents_append_nonReturn {A : ABI} {p : Nat} {owner : Activation p}
    {hist : List (Label A p)} {l : Label A p}
    (hnot : ∀ rep, l.observation ≠ .returnSite rep) :
    ∀ r, BindEvent.leave r ∈ bindEvents owner (hist ++ [l]) ↔ BindEvent.leave r ∈ bindEvents owner hist := by
  intro r
  rw [bindEvents_append, List.mem_append]
  suffices h : BindEvent.leave r ∉ bindEvents owner [l] by simp [h]
  obtain ⟨act, obs⟩ := l
  dsimp only at hnot
  by_cases hact : act = owner
  · subst hact
    cases obs with
    | returnSite rep => exact absurd rfl (hnot rep)
    | beginSite _ _ _ => simp [bindEvents]
    | _ => intro hm; simp [bindEvents] at hm
  · intro hm; simp [bindEvents, hact] at hm

private theorem stdMutexes_set_other_kind {p : Nat} (ms : StdMutexState p)
    {m m' : Generated.MutexKind} (hne : m ≠ m') (c c' : Nat) (v : Option (Mutex p m.Value)) :
    (ms.set m c v).entries m' c' = ms.entries m' c' := by
  unfold StdMutexState.set
  simp [hne.symm]

private theorem stdMutexes_alloc_other_kind {p : Nat} (ms : StdMutexState p)
    {m m' : Generated.MutexKind} (hne : m ≠ m') (v : m.Value) (c' : Nat) :
    (ms.alloc m v).entries m' c' = ms.entries m' c' := by
  unfold StdMutexState.alloc
  exact stdMutexes_set_other_kind ms hne _ _ _

private theorem stdMutexes_set_staging_onlyZero {p : Nat} {ms : StdMutexState p}
    (h0 : ∀ c cell, ms.entries .staging c = some cell → c = 0)
    (v : Option (Mutex p Generated.MutexKind.staging.Value)) :
    ∀ c cell, (ms.set .staging 0 v).entries .staging c = some cell → c = 0 := by
  intro c cell hc
  unfold StdMutexState.set at hc
  simp only [↓reduceDIte] at hc
  by_cases hcz : c = 0
  · exact hcz
  · simp only [hcz, ↓reduceIte] at hc
    exact h0 c cell hc

/-- `StagingInv` holds at `ProcessStart`. -/
theorem StagingInv.start {A : ABI} {p : Nat} {code : CodeTable A} {r : Resources code p}
    {pub : A.State} (hs : ProcessStart r pub) : StagingInv code [] r where
  actHist := hs.act ▸ ActivationHistory.empty code
  onlyZero := by rw [hs.stdMutexes]; intro _ _ h; cases h
  nonTopNonLeaf := by
    intro lane top tail hst
    have h0 : r.stack lane = [] := congrArg (fun a => a.stack lane) hs.act
    rw [h0] at hst; cases hst
  guardOwned := by
    intro lane fr hfr
    have hst : r.stack lane = [] := congrArg (fun a => a.stack lane) hs.act
    rw [hst] at hfr; cases hfr
  guardNodup := by
    intro lane fr hfr
    have hst : r.stack lane = [] := congrArg (fun a => a.stack lane) hs.act
    rw [hst] at hfr; cases hfr
  stagedNeedsGuard := by
    intro lane fr hfr
    have hst : r.stack lane = [] := congrArg (fun a => a.stack lane) hs.act
    rw [hst] at hfr; cases hfr
  stagedDropParent := by
    intro lane fr hfr
    have hst : r.stack lane = [] := congrArg (fun a => a.stack lane) hs.act
    rw [hst] at hfr; cases hfr
  lockDropSync := by
    intro lane fr hfr
    have hst : r.stack lane = [] := congrArg (fun a => a.stack lane) hs.act
    rw [hst] at hfr; cases hfr

/-- Every non-`returnSite`, non-`unwindMutex .staging` observation preserves `stdMutexes.entries .staging`. -/
private theorem cellStep_preserves_staging_mutex {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos : Nat} {s t : CellState p} {l : Label A p}
    (hc : CellStep atom pos s l t)
    (hnotRet : ∀ rep, l.observation ≠ .returnSite rep)
    (hnotUnw : ∀ c v, l.observation ≠ .unwindMutex .staging c v) :
    t.stdMutexes.entries .staging = s.stdMutexes.entries .staging := by
  obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
  obtain ⟨act, obs⟩ := l
  dsimp only at hnotRet hnotUnw
  cases obs with
  | envFile e =>
    obtain ⟨_, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | returnSite rep => exact absurd rfl (hnotRet rep)
  | unwindMutex m c v =>
    obtain ⟨_, _, _, _, _, _, ht, _⟩ := heff
    cases m with
    | staging => exact absurd rfl (hnotUnw c v)
    | _ =>
      rw [congrArg CellState.stdMutexes ht]
      funext c'
      exact stdMutexes_set_other_kind s.stdMutexes (by intro h; cases h) c c' _
  | worker _ _ =>
    obtain ⟨_, _, _, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | pushScope _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | popScope _ | flagWrite _ _ =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | poll fl _ _ =>
    cases fl with
    | allocated _ => obtain ⟨_, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
    | never => obtain ⟨_, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | enterThread _ | onceLockInit _ _ _ _ _ =>
    obtain ⟨_, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | dropBuffer _ _ =>
    obtain ⟨_, _, _, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | _ =>
    obtain ⟨_, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht

/-- Every `SiteEffect` other than `mutexNew .staging`, `mutexLock .staging`, `mutexUnlock .staging`
preserves `stdMutexes.entries .staging`. -/
private theorem siteEffect_preserves_staging_mutex {p : Nat} {owner : Activation p}
    {tls : ThreadLocal p} {pos : Nat} {s t : CellState p}
    {rep : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s rep t preds)
    (hneNew : rep.site ≠ .mutexNew .staging)
    (hneLock : rep.site ≠ .mutexLock .staging)
    (hneUnl : rep.site ≠ .mutexUnlock .staging) :
    t.stdMutexes.entries .staging = s.stdMutexes.entries .staging := by
  obtain ⟨site, arg, val, tk⟩ := rep
  cases site with
  | mutexNew m =>
    cases m with
    | staging => exact absurd rfl hneNew
    | idle =>
      rcases heff.1 with ⟨_, ht⟩ | ⟨_, ht⟩
      · rw [congrArg CellState.stdMutexes ht]; dsimp only; split
        · rfl
        · funext c'; exact stdMutexes_set_other_kind s.stdMutexes (by intro h; cases h) 0 c' _
      · rw [congrArg CellState.stdMutexes ht]; funext id
        simp [StdMutexState.allocPrivateIdle, StdMutexState.set]
    | residents _ | claimQueue | handle =>
      obtain ⟨_, ht, _⟩ := heff
      rw [congrArg CellState.stdMutexes ht]
      funext c'; exact stdMutexes_alloc_other_kind s.stdMutexes (by intro h; cases h) _ c'
  | mutexLock m =>
    cases m with
    | staging => exact absurd rfl hneLock
    | _ =>
      obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := heff
      rw [congrArg CellState.stdMutexes ht]
      funext c'; exact stdMutexes_set_other_kind s.stdMutexes (by intro h; cases h) _ c' _
  | mutexUnlock m =>
    cases m with
    | staging => exact absurd rfl hneUnl
    | _ =>
      obtain ⟨_, _, _, _, ht, _⟩ := heff
      rw [congrArg CellState.stdMutexes ht]
      funext c'; exact stdMutexes_set_other_kind s.stdMutexes (by intro h; cases h) _ c' _
  | mutexIntoInner =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff
    rw [congrArg CellState.stdMutexes ht]
    funext c'; exact stdMutexes_set_other_kind s.stdMutexes (by intro h; cases h) _ c' _
  | spawn =>
    cases val with
    | Ok _ => obtain ⟨_, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
    | Err _ => obtain ⟨ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | onceLockGetMut _ | onceLockGetMutBack _ | onceLockTake _ =>
    obtain ⟨_, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockNew _ _ | onceLockGetOrInit _ _ | channelNew _ =>
    obtain ⟨_, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | send _ =>
    obtain ⟨_, _⟩ := arg
    obtain ⟨_, _, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | recv _ =>
    obtain ⟨_, _, _, _, ht⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | senderClone _ =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | processId | fileOpen | fileSyncAll | fsRename | removeFile | bufNew
  | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, _, ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht
  | _ =>
    obtain ⟨ht, _⟩ := heff; exact congrArg (fun c => c.stdMutexes.entries .staging) ht

/-- Every non-`returnSite`, non-`dropBuffer`, non-`envFile` observation preserves `cells.files`. -/
private theorem cellStep_preserves_files_other {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos : Nat} {s t : CellState p} {l : Label A p}
    (hc : CellStep atom pos s l t)
    (hnotEnv : ∀ e, l.observation ≠ .envFile e)
    (hnotRet : ∀ rep, l.observation ≠ .returnSite rep)
    (hnotDrop : ∀ b h, l.observation ≠ .dropBuffer b h) :
    t.files = s.files := by
  obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
  obtain ⟨act, obs⟩ := l
  dsimp only at hnotEnv hnotRet hnotDrop
  cases obs with
  | envFile e => exact absurd rfl (hnotEnv e)
  | returnSite rep => exact absurd rfl (hnotRet rep)
  | dropBuffer b h => exact absurd rfl (hnotDrop b h)
  | worker _ _ =>
    obtain ⟨_, _, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | pushScope _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | popScope _ | flagWrite _ _ =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | poll fl _ _ =>
    cases fl with
    | allocated _ => obtain ⟨_, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
    | never => obtain ⟨_, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | enterThread _ | onceLockInit _ _ _ _ _ =>
    obtain ⟨_, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | unwindMutex _ _ _ =>
    obtain ⟨_, _, _, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | _ =>
    obtain ⟨_, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h

/-- Every `SiteEffect` with `isFileGenSite rep.site = false` preserves `cells.files`. -/
private theorem siteEffect_preserves_files_nonFile {p : Nat} {owner : Activation p}
    {tls : ThreadLocal p} {pos : Nat} {s t : CellState p}
    {rep : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s rep t preds)
    (hnonFile : isFileGenSite rep.site = false) :
    t.files = s.files := by
  obtain ⟨site, arg, val, tk⟩ := rep
  cases site with
  | fileOpen | fileSyncAll | fsRename | removeFile | bufNew
  | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    simp [isFileGenSite] at hnonFile
  | processId =>
    obtain ⟨_, ⟨hfe, _⟩, ht, _⟩ := heff
    rw [congrArg (fun c : CellState p => c.files) ht]; exact hfe
  | mutexNew m =>
    cases m with
    | idle => rcases heff.1 with ⟨_, ht⟩ | ⟨_, ht⟩ <;> (have h := congrArg (fun c : CellState p => c.files) ht; exact h)
    | _ => obtain ⟨_, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | mutexLock _ =>
    obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | mutexUnlock _ =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | mutexIntoInner =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | spawn =>
    cases val with
    | Ok _ => obtain ⟨_, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
    | Err _ => obtain ⟨ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | onceLockGetMut _ | onceLockGetMutBack _ | onceLockTake _ =>
    obtain ⟨_, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockNew _ _ | onceLockGetOrInit _ _ | channelNew _ =>
    obtain ⟨_, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | send _ =>
    obtain ⟨_, _⟩ := arg
    obtain ⟨_, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | recv _ =>
    obtain ⟨_, _, _, _, ht⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | senderClone _ =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h
  | _ =>
    obtain ⟨ht, _⟩ := heff; have h := congrArg (fun c : CellState p => c.files) ht; exact h

/-- Helper: preserve `stagedDropParent` when a step pops a child above parent `fr` on `act.lane`
(keeping `fr`'s `activation`, `entry`, `unwinding` and only possibly modifying `fr.frame`/`fr.drops`). -/
private theorem stagedDropParent_pop2 {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r r' : Resources code p}
    (inv : StagingInv code hist r) {act : Activation p}
    {cfr fr fr' : Saved code p} {stack : List (Saved code p)}
    (hst : r.stack act.lane = cfr :: fr :: stack)
    (hst' : r'.stack act.lane = fr' :: stack)
    (hoth : ∀ lane, lane ≠ act.lane → r'.stack lane = r.stack lane)
    (hact_eq : fr'.activation = fr.activation)
    (hpar_eq : fr'.parent = fr.parent)
    (hent_eq : fr'.entry = fr.entry) :
    ∀ lane f, f ∈ r'.stack lane → ∀ path, f.entry = .stagedDrop path →
      ∃ parent pre post, f.parent = some parent ∧ r'.stack lane = pre ++ f :: post ∧
        ∃ frP ∈ post, frP.activation = parent ∧ frP.unwinding = true ∧ DropItem.guard .staging 0 ∈ frP.drops := by
  have hnot_top : ∀ f ∈ stack, f.activation ≠ fr.activation := by
    intro f hf
    exact stackHistory_second_ne_tail (hst ▸ inv.framesAt act.lane) hf
  intro lane f hf path hent
  by_cases hl : lane = act.lane
  · subst hl; rw [hst'] at hf
    rcases List.mem_cons.mp hf with rfl | htail
    · rw [hent_eq] at hent
      obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
        inv.stagedDropParent _ fr (by rw [hst]; simp) path hent
      rw [hst] at hstack
      cases pre with
      | nil =>
        simp only [List.nil_append] at hstack
        have hne := stackHistory_head_ne_tail (hst ▸ inv.framesAt act.lane) List.mem_cons_self
        exact absurd (congrArg Saved.activation (List.cons.inj hstack).1).symm hne
      | cons _ pre' =>
        simp only [List.cons_append] at hstack
        obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
        cases pre' with
        | nil =>
          simp only [List.nil_append] at htail_eq
          obtain ⟨_, hpost_eq⟩ := List.cons.inj htail_eq
          exact ⟨parent, [], post, hpar_eq.trans hfp, by rw [hst', hpost_eq]; rfl, frP, hfrP, ha, hu, hg⟩
        | cons _ pre'' =>
          simp only [List.cons_append] at htail_eq
          obtain ⟨_, htail2⟩ := List.cons.inj htail_eq
          have hmem_t : fr ∈ stack := by rw [htail2]; simp
          exact absurd rfl (hnot_top fr hmem_t)
    · obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
        inv.stagedDropParent _ f (by rw [hst]; simp [htail]) path hent
      rw [hst] at hstack
      cases pre with
      | nil =>
        simp only [List.nil_append] at hstack
        have hfeq := (List.cons.inj hstack).1
        have hne := stackHistory_head_ne_tail (hst ▸ inv.framesAt act.lane) (List.mem_cons_of_mem _ htail)
        exact absurd (congrArg Saved.activation hfeq.symm) hne
      | cons _ pre' =>
        simp only [List.cons_append] at hstack
        obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
        cases pre' with
        | nil =>
          simp only [List.nil_append] at htail_eq
          have hfeq := (List.cons.inj htail_eq).1
          exact absurd (congrArg Saved.activation hfeq.symm) (hnot_top f htail)
        | cons _ pre'' =>
          simp only [List.cons_append] at htail_eq
          obtain ⟨_, htail2⟩ := List.cons.inj htail_eq
          exact ⟨parent, fr' :: pre'', post, hfp, by rw [hst', htail2]; rfl, frP, hfrP, ha, hu, hg⟩
  · rw [hoth lane hl] at hf ⊢
    exact inv.stagedDropParent lane f hf path hent

/-- Helper: preserve `stagedDropParent` when top frame `fr` on `act.lane` is updated in place to `fr'`
(without changing its position, `activation`, `parent`, `entry`, and only increasing `unwinding` or changing `drops`
in a way that preserves `.guard .staging 0` if `fr.unwinding = true`). -/
private theorem stagedDropParent_top_update {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r r' : Resources code p}
    (inv : StagingInv code hist r) {act : Activation p}
    {fr fr' : Saved code p} {stack : List (Saved code p)}
    (hst : r.stack act.lane = fr :: stack)
    (hst' : r'.stack act.lane = fr' :: stack)
    (hoth : ∀ lane, lane ≠ act.lane → r'.stack lane = r.stack lane)
    (hpar_eq : fr'.parent = fr.parent)
    (hent_eq : fr'.entry = fr.entry) :
    ∀ lane f, f ∈ r'.stack lane → ∀ path, f.entry = .stagedDrop path →
      ∃ parent pre post, f.parent = some parent ∧ r'.stack lane = pre ++ f :: post ∧
        ∃ frP ∈ post, frP.activation = parent ∧ frP.unwinding = true ∧ DropItem.guard .staging 0 ∈ frP.drops := by
  have hnot_top : ∀ f ∈ stack, f.activation ≠ fr.activation :=
    fun f hf => stackHistory_head_ne_tail (hst ▸ inv.framesAt act.lane) hf
  intro lane f hf path hent
  by_cases hl : lane = act.lane
  · subst hl; rw [hst'] at hf
    rcases List.mem_cons.mp hf with rfl | htail
    · rw [hent_eq] at hent
      obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
        inv.stagedDropParent _ fr (by rw [hst]; simp) path hent
      rw [hst] at hstack
      cases pre with
      | nil =>
        simp only [List.nil_append] at hstack
        obtain ⟨_, hpost_eq⟩ := List.cons.inj hstack
        exact ⟨parent, [], post, hpar_eq.trans hfp, by rw [hst', hpost_eq]; rfl, frP, hfrP, ha, hu, hg⟩
      | cons _ pre' =>
        simp only [List.cons_append] at hstack
        obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
        have hmem_t : fr ∈ stack := by rw [htail_eq]; simp
        exact absurd rfl (hnot_top fr hmem_t)
    · obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
        inv.stagedDropParent _ f (by rw [hst]; simp [htail]) path hent
      rw [hst] at hstack
      cases pre with
      | nil =>
        simp only [List.nil_append] at hstack
        have hfeq := (List.cons.inj hstack).1
        exact absurd (congrArg Saved.activation hfeq.symm) (hnot_top f htail)
      | cons _ pre' =>
        simp only [List.cons_append] at hstack
        obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
        exact ⟨parent, fr' :: pre', post, hfp, by rw [hst', htail_eq]; rfl, frP, hfrP, ha, hu, hg⟩
  · rw [hoth lane hl] at hf ⊢
    exact inv.stagedDropParent lane f hf path hent

/-- Helper: `StagingInv` preservation across `returnSite` where `k` is NOT `mutexNew`/`mutexLock`/`mutexUnlock` `.staging`. -/
private theorem stagingInv_returnSite_other {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r r' : Resources code p}
    {act : Activation p} {ancestor : Option (Activation p)} {e : Entry A}
    {f : (code e).body.Frame} {g : CursorState (code e).body.Frame}
    {t : ResourceId p .invocation} {k : Generated.Site} {a : Generated.Arg k}
    {v : Generated.Reply k} {child : CursorState (code (.site k a)).body.Frame}
    {pdrops pdrops' : List DropItem} {stack : List (Saved code p)}
    (hdisc : FileDisciplinedCode code)
    (inv : StagingInv code hist r)
    (hact' : ActivationHistory (hist ++ [⟨act, .returnSite ⟨k, a, v, t.serial⟩⟩]) r'.activations)
    (hst : r.stack act.lane = ⟨⟨act.lane, t⟩, some act, .site k a, child, false, []⟩ ::
      ⟨act, ancestor, e, .waiting f t.serial, false, pdrops⟩ :: stack)
    (hst' : r'.stack act.lane = ⟨act, ancestor, e, g, false, pdrops'⟩ :: stack)
    (hoth : ∀ lane, lane ≠ act.lane → r'.stack lane = r.stack lane)
    (hresume : BodyPrefix (code e).body (.waiting f t.serial) [.leave ⟨k, a, v, t.serial⟩] g)
    (hdrops : UpdateDrops pdrops ⟨k, a, v, t.serial⟩ pdrops')
    (hmx : r'.cells.stdMutexes.entries .staging = r.cells.stdMutexes.entries .staging)
    (hneLock : k ≠ .mutexLock .staging)
    (hneUnl : k ≠ .mutexUnlock .staging) :
    StagingInv code (hist ++ [⟨act, .returnSite ⟨k, a, v, t.serial⟩⟩]) r' := by
  have hfr_old : (⟨act, ancestor, e, .waiting f t.serial, false, pdrops⟩ : Saved code p) ∈ r.stack act.lane := by
    rw [hst]; simp
  have hleaf : e.resourceLeaf = false := inv.nonTopNonLeaf _ _ _ hst _ List.mem_cons_self
  have hnot_top : ∀ fr ∈ stack, fr.activation ≠ act :=
    fun fr hfr => stackHistory_second_ne_tail (hst ▸ inv.framesAt act.lane) hfr
  have hother_ne : ∀ lane fr, lane ≠ act.lane → fr ∈ r.stack lane → fr.activation ≠ act := by
    intro lane fr hl hfr heq
    have h1 := (stackHistory_mem_props (inv.framesAt lane) hfr).1
    have h2 := (stackHistory_mem_props (inv.framesAt act.lane) hfr_old).1
    rw [heq] at h1; exact hl (h1.symm.trans h2)
  have hguard_iff : ∀ c, DropItem.guard .staging c ∈ pdrops' ↔ DropItem.guard .staging c ∈ pdrops := by
    intro c
    cases k with
    | mutexLock m =>
      have hm : m ≠ .staging := fun h => hneLock (by rw [h])
      dsimp only [UpdateDrops] at hdrops; subst hdrops
      simp [hm.symm]
    | mutexUnlock m =>
      have hm : m ≠ .staging := fun h => hneUnl (by rw [h])
      obtain ⟨hrem, _⟩ := hdrops
      exact ⟨removeOne_subset hrem, fun h => removeOne_mem_of_ne hrem h (fun heq => hm (by cases heq; rfl))⟩
    | fileOpen =>
      obtain ⟨p0, o0⟩ := a
      cases v with
      | Ok _ =>
        dsimp only [UpdateDrops] at hdrops; split at hdrops <;> subst hdrops
        · simp
        · exact Iff.rfl
      | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; exact Iff.rfl
    | bufNew =>
      obtain ⟨_, f0⟩ := a
      dsimp only [UpdateDrops] at hdrops; subst hdrops; simp
    | bufIntoInner =>
      cases v with
      | Ok _ => exact ⟨removeOne_subset hdrops, fun h => removeOne_mem_of_ne hdrops h (by intro h; cases h)⟩
      | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; exact Iff.rfl
    | fsRename =>
      obtain ⟨src0, _⟩ := a
      cases v with
      | Ok _ => exact ⟨removeIfPresent_subset hdrops.2, fun h => removeIfPresent_mem_of_ne hdrops.2 h (by intro h; cases h)⟩
      | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; exact Iff.rfl
    | removeFile =>
      exact ⟨removeIfPresent_subset hdrops.2, fun h => removeIfPresent_mem_of_ne hdrops.2 h (by intro h; cases h)⟩
    | _ =>
      dsimp only [UpdateDrops] at hdrops; subst hdrops; exact Iff.rfl
  have hnodup_top : ∀ pre post, pdrops' = pre ++ DropItem.guard .staging 0 :: post →
      DropItem.guard .staging 0 ∉ pre ++ post := by
    cases k with
    | mutexLock m =>
      have hm : m ≠ .staging := fun h => hneLock (by rw [h])
      dsimp only [UpdateDrops] at hdrops; subst hdrops
      intro pre post hdeq
      cases pre with
      | nil =>
        exact absurd (DropItem.guard.inj (List.cons.inj hdeq).1).1 hm
      | cons d pre' =>
        obtain ⟨rfl, ht⟩ := List.cons.inj hdeq
        intro hmem; rcases List.mem_cons.mp hmem with h1 | h2
        · exact absurd (DropItem.guard.inj h1).1.symm hm
        · exact inv.guardNodup _ _ hfr_old pre' post ht h2
    | mutexUnlock _ =>
      exact removeOne_nodup_of_nodup hdrops.1 (inv.guardNodup _ _ hfr_old)
    | fileOpen =>
      obtain ⟨p0, o0⟩ := a
      cases v with
      | Ok _ =>
        dsimp only [UpdateDrops] at hdrops; split at hdrops <;> subst hdrops
        · intro pre post hdeq
          cases pre with
          | nil => cases (List.cons.inj hdeq).1
          | cons d pre' =>
            obtain ⟨rfl, ht⟩ := List.cons.inj hdeq
            intro hmem; rcases List.mem_cons.mp hmem with h1 | h2
            · cases h1
            · exact inv.guardNodup _ _ hfr_old pre' post ht h2
        · exact inv.guardNodup _ _ hfr_old
      | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; exact inv.guardNodup _ _ hfr_old
    | bufNew =>
      obtain ⟨_, f0⟩ := a
      dsimp only [UpdateDrops] at hdrops; subst hdrops
      intro pre post hdeq
      cases pre with
      | nil => cases (List.cons.inj hdeq).1
      | cons d pre' =>
        obtain ⟨rfl, ht⟩ := List.cons.inj hdeq
        intro hmem; rcases List.mem_cons.mp hmem with h1 | h2
        · cases h1
        · exact inv.guardNodup _ _ hfr_old pre' post ht h2
    | bufIntoInner =>
      cases v with
      | Ok _ => exact removeOne_nodup_of_nodup hdrops (inv.guardNodup _ _ hfr_old)
      | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; exact inv.guardNodup _ _ hfr_old
    | fsRename =>
      obtain ⟨src0, _⟩ := a
      cases v with
      | Ok _ => exact removeIfPresent_nodup_of_nodup hdrops.2 (inv.guardNodup _ _ hfr_old)
      | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; exact inv.guardNodup _ _ hfr_old
    | removeFile =>
      exact removeIfPresent_nodup_of_nodup hdrops.2 (inv.guardNodup _ _ hfr_old)
    | _ =>
      dsimp only [UpdateDrops] at hdrops; subst hdrops; exact inv.guardNodup _ _ hfr_old
  have hfile_guard : (k = .fileOpen ∨ k = .bufNew) → DropItem.guard .staging 0 ∈ pdrops := by
    intro hfb
    have hpref := (stackHistory_mem_props (inv.framesAt act.lane) hfr_old).2.2 rfl
    have hpref' := hpref.append hresume
    have hevs : e.events act hist = bindEvents act hist := by simp [Entry.events, hleaf]
    rw [hevs] at hpref'
    have hnot_sd : ∀ path, e ≠ .stagedDrop path := by
      intro path he; subst he
      have hbad := hdisc.2 path hpref'
      rcases hfb with rfl | rfl
      · exact hbad.1 rfl
      · exact hbad.2 rfl
    have hisF : isFileGenSite k = true := by rcases hfb with rfl | rfl <;> rfl
    obtain ⟨hlk, hunl⟩ := hdisc.1 e hnot_sd hpref' hisF
    exact inv.lockDropSync act.lane _ hfr_old rfl hlk hunl
  refine ⟨hact', fun c cell hc => inv.onlyZero c cell (by rw [← hmx]; exact hc), nonTopNonLeaf_pop2 inv hst hst' hoth, ?_, ?_, ?_,
    stagedDropParent_pop2 inv hst hst' hoth rfl rfl rfl, ?_⟩
  · intro lane fr hfr c hc
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c ((hguard_iff c).mp hc)
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst]; simp [htail]) c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · rw [hoth lane hl] at hfr
      obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
      exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
  · intro lane fr hfr pre post hdeq
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · exact hnodup_top pre post hdeq
      · exact inv.guardNodup _ fr (by rw [hst]; simp [htail]) pre post hdeq
    · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
  · intro lane fr hfr d hd his
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · rw [hguard_iff 0]
        cases k with
        | mutexLock m =>
          dsimp only [UpdateDrops] at hdrops; subst hdrops
          rcases List.mem_cons.mp hd with rfl | h2
          · simp [DropItem.isStagedOrBuf] at his
          · exact inv.stagedNeedsGuard _ _ hfr_old d h2 his
        | mutexUnlock _ =>
          exact inv.stagedNeedsGuard _ _ hfr_old d (removeOne_subset hdrops.1 hd) his
        | fileOpen =>
          obtain ⟨p0, o0⟩ := a
          cases v with
          | Ok _ =>
            dsimp only [UpdateDrops] at hdrops; split at hdrops <;> subst hdrops
            · rcases List.mem_cons.mp hd with rfl | h2
              · exact hfile_guard (Or.inl rfl)
              · exact inv.stagedNeedsGuard _ _ hfr_old d h2 his
            · have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
          | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
        | bufNew =>
          obtain ⟨_, f0⟩ := a
          dsimp only [UpdateDrops] at hdrops; subst hdrops
          rcases List.mem_cons.mp hd with rfl | h2
          · exact hfile_guard (Or.inr rfl)
          · exact inv.stagedNeedsGuard _ _ hfr_old d h2 his
        | bufIntoInner =>
          cases v with
          | Ok _ => exact inv.stagedNeedsGuard _ _ hfr_old d (removeOne_subset hdrops hd) his
          | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
        | fsRename =>
          obtain ⟨src0, _⟩ := a
          cases v with
          | Ok _ => exact inv.stagedNeedsGuard _ _ hfr_old d (removeIfPresent_subset hdrops.2 hd) his
          | Err _ => dsimp only [UpdateDrops] at hdrops; subst hdrops; have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
        | removeFile =>
          exact inv.stagedNeedsGuard _ _ hfr_old d (removeIfPresent_subset hdrops.2 hd) his
        | _ =>
          dsimp only [UpdateDrops] at hdrops; subst hdrops; have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
      · exact inv.stagedNeedsGuard _ fr (by rw [hst]; simp [htail]) d hd his
    · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
  · intro lane fr hfr hu hlk hunl
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · rw [hguard_iff 0]
        apply inv.lockDropSync _ _ hfr_old rfl
        · obtain ⟨rLk, hrLk, hsite⟩ := hlk
          rw [bindEvents_append] at hrLk
          simp only [bindEvents, List.filterMap_cons, List.filterMap_nil, ↓reduceIte, List.mem_append, List.mem_singleton] at hrLk
          rcases hrLk with h1 | h2
          · exact ⟨rLk, h1, hsite⟩
          · cases h2; exact absurd hsite hneLock
        · intro rU hrU; exact hunl rU (by rw [bindEvents_append]; exact List.mem_append_left _ hrU)
      · apply inv.lockDropSync _ fr (by rw [hst]; simp [htail]) hu
        · obtain ⟨rLk, hrLk, hsite⟩ := hlk
          rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))] at hrLk
          exact ⟨rLk, hrLk, hsite⟩
        · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))]; exact hrU)
    · rw [hoth lane hl] at hfr
      apply inv.lockDropSync lane fr hfr hu
      · obtain ⟨rLk, hrLk, hsite⟩ := hlk
        rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))] at hrLk
        exact ⟨rLk, hrLk, hsite⟩
      · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))]; exact hrU)

private theorem stagingInv_returnSite_unchanged {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r r' : Resources code p}
    {act : Activation p} {ancestor : Option (Activation p)} {e : Entry A}
    {f : (code e).body.Frame} {g : CursorState (code e).body.Frame}
    {t : ResourceId p .invocation} {k : Generated.Site} {a : Generated.Arg k}
    {v : Generated.Reply k} {child : CursorState (code (.site k a)).body.Frame}
    {cu : Bool} {pdrops : List DropItem} {stack : List (Saved code p)}
    (inv : StagingInv code hist r)
    (hact' : ActivationHistory (hist ++ [⟨act, .returnSite ⟨k, a, v, t.serial⟩⟩]) r'.activations)
    (hst : r.stack act.lane = ⟨⟨act.lane, t⟩, some act, .site k a, child, cu, []⟩ ::
      ⟨act, ancestor, e, .waiting f t.serial, false, pdrops⟩ :: stack)
    (hst' : r'.stack act.lane = ⟨act, ancestor, e, g, false, pdrops⟩ :: stack)
    (hoth : ∀ lane, lane ≠ act.lane → r'.stack lane = r.stack lane)
    (hmx : r'.cells.stdMutexes.entries .staging = r.cells.stdMutexes.entries .staging)
    (hneLock : k ≠ .mutexLock .staging) :
    StagingInv code (hist ++ [⟨act, .returnSite ⟨k, a, v, t.serial⟩⟩]) r' := by
  have hfr_old : (⟨act, ancestor, e, .waiting f t.serial, false, pdrops⟩ : Saved code p) ∈ r.stack act.lane := by
    rw [hst]; simp
  have hleaf : e.resourceLeaf = false := inv.nonTopNonLeaf _ _ _ hst _ List.mem_cons_self
  have hnot_top : ∀ fr ∈ stack, fr.activation ≠ act :=
    fun fr hfr => stackHistory_second_ne_tail (hst ▸ inv.framesAt act.lane) hfr
  have hother_ne : ∀ lane fr, lane ≠ act.lane → fr ∈ r.stack lane → fr.activation ≠ act := by
    intro lane fr hl hfr heq
    have h1 := (stackHistory_mem_props (inv.framesAt lane) hfr).1
    have h2 := (stackHistory_mem_props (inv.framesAt act.lane) hfr_old).1
    rw [heq] at h1; exact hl (h1.symm.trans h2)
  refine ⟨hact', fun c cell hc => inv.onlyZero c cell (by rw [← hmx]; exact hc), nonTopNonLeaf_pop2 inv hst hst' hoth, ?_, ?_, ?_,
    stagedDropParent_pop2 inv hst hst' hoth rfl rfl rfl, ?_⟩
  · intro lane fr hfr c hc
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst]; simp [htail]) c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · rw [hoth lane hl] at hfr
      obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
      exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
  · intro lane fr hfr pre post hdeq
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · have h := inv.guardNodup _ _ hfr_old pre post hdeq; exact h
      · exact inv.guardNodup _ fr (by rw [hst]; simp [htail]) pre post hdeq
    · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
  · intro lane fr hfr d hd his
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
      · exact inv.stagedNeedsGuard _ fr (by rw [hst]; simp [htail]) d hd his
    · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
  · intro lane fr hfr hu hlk hunl
    by_cases hl : lane = act.lane
    · subst hl; rw [hst'] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · apply inv.lockDropSync _ _ hfr_old rfl
        · obtain ⟨rLk, hrLk, hsite⟩ := hlk
          rw [bindEvents_append] at hrLk
          simp only [bindEvents, List.filterMap_cons, List.filterMap_nil, ↓reduceIte, List.mem_append, List.mem_singleton] at hrLk
          rcases hrLk with h1 | h2
          · exact ⟨rLk, h1, hsite⟩
          · cases h2; exact absurd hsite hneLock
        · intro rU hrU; exact hunl rU (by rw [bindEvents_append]; exact List.mem_append_left _ hrU)
      · apply inv.lockDropSync _ fr (by rw [hst]; simp [htail]) hu
        · obtain ⟨rLk, hrLk, hsite⟩ := hlk
          rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))] at hrLk
          exact ⟨rLk, hrLk, hsite⟩
        · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))]; exact hrU)
    · rw [hoth lane hl] at hfr
      apply inv.lockDropSync lane fr hfr hu
      · obtain ⟨rLk, hrLk, hsite⟩ := hlk
        rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))] at hrLk
        exact ⟨rLk, hrLk, hsite⟩
      · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))]; exact hrU)

/-- `StagingInv` preservation across `.returnSite rep`. -/
private theorem stagingInv_step_returnSite {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p}
    {act : Activation p} {rep : ReplyAt Generated.signature}
    (hdisc : FileDisciplinedCode code)
    (inv : StagingInv code hist r)
    (hstep : BoundaryStep ops atom hist r ⟨act, .returnSite rep⟩ r') :
    StagingInv code (hist ++ [⟨act, .returnSite rep⟩]) r' := by
  have hact' := inv.actHist.step hstep.stack
  have hcur := hstep.stack.current
  have hoth : ∀ lane, lane ≠ _ → r'.stack lane = r.stack lane := hstep.stack.otherLanes
  obtain ⟨_, ⟨tls, _, hseff⟩, _⟩ := hstep.cells.heapAndAtomic
  generalize hbr : (⟨act, .returnSite rep⟩ : Label A p).bracket = br at hcur
  change some (.returnSite rep) = br at hbr
  subst hbr
  dsimp only [Resources.activations] at hcur
  generalize hst_eq : r.stack act.lane = st at hcur
  generalize hst'_eq : r'.stack act.lane = st' at hcur
  generalize hn_eq : r.nextTicket = n at hcur
  generalize hn'_eq : r'.nextTicket = n' at hcur
  cases hcur with
  | @returnCatchErr _ _ _ _ _ k _ _ _ _ _ _ hce _ =>
    have hneNew : k ≠ .mutexNew .staging := by intro h; subst h; simp [isCatchErr] at hce
    have hneLock : k ≠ .mutexLock .staging := by intro h; subst h; simp [isCatchErr] at hce
    have hneUnl : k ≠ .mutexUnlock .staging := by intro h; subst h; simp [isCatchErr] at hce
    have hmx := siteEffect_preserves_staging_mutex hseff hneNew hneLock hneUnl
    exact stagingInv_returnSite_unchanged inv hact' hst_eq hst'_eq hoth hmx hneLock
  | returnOnceLockGetOrInit _ _ =>
    have hmx := siteEffect_preserves_staging_mutex hseff (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    exact stagingInv_returnSite_unchanged inv hact' hst_eq hst'_eq hoth hmx (by intro h; cases h)
  | @returnSite ancestor e f g t k a v child pdrops pdrops' stack _ _ _ hresume hdrops =>
    have hfr_old : (⟨act, ancestor, e, .waiting f t.serial, false, pdrops⟩ : Saved code p) ∈ r.stack act.lane := by
      rw [hst_eq]; simp
    have hleaf : e.resourceLeaf = false := inv.nonTopNonLeaf _ _ _ hst_eq _ List.mem_cons_self
    have hnot_top : ∀ fr ∈ stack, fr.activation ≠ act :=
      fun fr hfr => stackHistory_second_ne_tail (hst_eq ▸ inv.framesAt act.lane) hfr
    have hother_ne : ∀ lane fr, lane ≠ act.lane → fr ∈ r.stack lane → fr.activation ≠ act := by
      intro lane fr hl hfr heq
      have h1 := (stackHistory_mem_props (inv.framesAt lane) hfr).1
      have h2 := (stackHistory_mem_props (inv.framesAt act.lane) hfr_old).1
      rw [heq] at h1; exact hl (h1.symm.trans h2)
    by_cases hkNew : k = .mutexNew .staging
    · subst hkNew
      dsimp only [UpdateDrops] at hdrops; subst hdrops
      obtain ⟨_, hcells, _⟩ := hseff
      have hmx_eq : ∀ c cell, r.cells.stdMutexes.entries .staging c = some cell →
          r'.cells.stdMutexes.entries .staging c = some cell := by
        intro c cell hc
        rw [congrArg CellState.stdMutexes hcells]; dsimp only
        split
        · exact hc
        · rename_i hnone
          have hcz := inv.onlyZero c cell hc; subst hcz
          simp [hc] at hnone
      have honly0 : ∀ c cell, r'.cells.stdMutexes.entries .staging c = some cell → c = 0 := by
        intro c cell hc
        rw [congrArg CellState.stdMutexes hcells] at hc; dsimp only at hc
        split at hc
        · exact inv.onlyZero c cell hc
        · exact stdMutexes_set_staging_onlyZero inv.onlyZero _ c cell hc
      refine ⟨hact', honly0, nonTopNonLeaf_pop2 inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
        stagedDropParent_pop2 inv hst_eq hst'_eq hoth rfl rfl rfl, ?_⟩
      · intro lane fr hfr c hc
        by_cases hl : lane = act.lane
        · subst hl; rw [hst'_eq] at hfr
          rcases List.mem_cons.mp hfr with rfl | htail
          · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c hc
            exact ⟨rfl, pois, last, hmx_eq 0 _ hcell⟩
          · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
            exact ⟨rfl, pois, last, hmx_eq 0 _ hcell⟩
        · rw [hoth lane hl] at hfr
          obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
          exact ⟨rfl, pois, last, hmx_eq 0 _ hcell⟩
      · intro lane fr hfr pre post hdeq
        by_cases hl : lane = act.lane
        · subst hl; rw [hst'_eq] at hfr
          rcases List.mem_cons.mp hfr with rfl | htail
          · have h := inv.guardNodup _ _ hfr_old pre post hdeq; exact h
          · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
        · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
      · intro lane fr hfr d hd his
        by_cases hl : lane = act.lane
        · subst hl; rw [hst'_eq] at hfr
          rcases List.mem_cons.mp hfr with rfl | htail
          · have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
          · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
        · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
      · intro lane fr hfr hu hlk hunl
        by_cases hl : lane = act.lane
        · subst hl; rw [hst'_eq] at hfr
          rcases List.mem_cons.mp hfr with rfl | htail
          · apply inv.lockDropSync _ _ hfr_old rfl
            · obtain ⟨rLk, hrLk, hsite⟩ := hlk
              rw [bindEvents_append] at hrLk
              simp only [bindEvents, List.filterMap_cons, List.filterMap_nil, ↓reduceIte, List.mem_append, List.mem_singleton] at hrLk
              rcases hrLk with h1 | h2
              · exact ⟨rLk, h1, hsite⟩
              · cases h2; cases hsite
            · intro rU hrU; exact hunl rU (by rw [bindEvents_append]; exact List.mem_append_left _ hrU)
          · apply inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu
            · obtain ⟨rLk, hrLk, hsite⟩ := hlk
              rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))] at hrLk
              exact ⟨rLk, hrLk, hsite⟩
            · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))]; exact hrU)
        · rw [hoth lane hl] at hfr
          apply inv.lockDropSync lane fr hfr hu
          · obtain ⟨rLk, hrLk, hsite⟩ := hlk
            rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))] at hrLk
            exact ⟨rLk, hrLk, hsite⟩
          · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))]; exact hrU)
    · by_cases hkLock : k = .mutexLock .staging
      · subst hkLock
        dsimp only [UpdateDrops] at hdrops; subst hdrops
        obtain ⟨cell, poisoned, val, cell', hcell, hacq, _, hcells, _⟩ := hseff
        have hcz : a.cell = 0 := inv.onlyZero a.cell cell hcell
        rw [hcz] at hcell hcells hst'_eq
        simp only [Mutex.acquire, Option.bind_eq_bind, Option.bind_eq_some_iff] at hacq
        obtain ⟨_, hguard, hacq2⟩ := hacq
        have hholder_none : cell.holder = none := by
          cases hh : cell.holder with
          | none => rfl
          | some _ => simp [hh] at hguard
        have hcell'_eq : cell' = ⟨(), some (actKey act, false), cell.poisoned, cell.lastRelease⟩ := by
          cases cell; cases hacq2; rfl
        have hno_old_guard : ∀ lane fr, fr ∈ r.stack lane → ∀ c, DropItem.guard .staging c ∉ fr.drops := by
          intro lane fr hfr c hc
          obtain ⟨rfl, pois, last, hown⟩ := inv.guardOwned lane fr hfr c hc
          rw [hcell] at hown; cases hown; simp at hholder_none
        have hmx_new : r'.cells.stdMutexes.entries .staging 0 =
            some ⟨(), some (actKey act, false), cell.poisoned, cell.lastRelease⟩ := by
          rw [congrArg CellState.stdMutexes hcells, hcell'_eq]; simp [StdMutexState.set]
        have honly0 : ∀ c cell0, r'.cells.stdMutexes.entries .staging c = some cell0 → c = 0 := by
          intro c cell0 hc
          rw [congrArg CellState.stdMutexes hcells] at hc
          exact stdMutexes_set_staging_onlyZero inv.onlyZero _ c cell0 hc
        refine ⟨hact', honly0, nonTopNonLeaf_pop2 inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
          stagedDropParent_pop2 inv hst_eq hst'_eq hoth rfl rfl rfl, ?_⟩
        · intro lane fr hfr c hc
          by_cases hl : lane = act.lane
          · subst hl; rw [hst'_eq] at hfr
            rcases List.mem_cons.mp hfr with rfl | htail
            · simp only [List.mem_cons] at hc
              rcases hc with h1 | h2
              · cases h1; exact ⟨rfl, cell.poisoned, cell.lastRelease, hmx_new⟩
              · exact absurd h2 (hno_old_guard _ _ hfr_old c)
            · exact absurd hc (hno_old_guard _ fr (by rw [hst_eq]; simp [htail]) c)
          · rw [hoth lane hl] at hfr; exact absurd hc (hno_old_guard lane fr hfr c)
        · intro lane fr hfr pre post hdeq
          by_cases hl : lane = act.lane
          · subst hl; rw [hst'_eq] at hfr
            rcases List.mem_cons.mp hfr with rfl | htail
            · cases pre with
              | nil =>
                simp only [List.nil_append] at hdeq
                obtain ⟨_, rfl⟩ := List.cons.inj hdeq
                exact hno_old_guard _ _ hfr_old 0
              | cons d pre' =>
                simp only [List.cons_append] at hdeq
                obtain ⟨_, htail_eq⟩ := List.cons.inj hdeq
                exact absurd (by rw [htail_eq]; simp) (hno_old_guard _ _ hfr_old 0)
            · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
          · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
        · intro lane fr hfr d hd his
          by_cases hl : lane = act.lane
          · subst hl; rw [hst'_eq] at hfr
            rcases List.mem_cons.mp hfr with rfl | htail
            · exact List.mem_cons_self
            · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
          · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
        · intro lane fr hfr hu hlk hunl
          by_cases hl : lane = act.lane
          · subst hl; rw [hst'_eq] at hfr
            rcases List.mem_cons.mp hfr with rfl | htail
            · exact List.mem_cons_self
            · apply inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu
              · obtain ⟨rLk, hrLk, hsite⟩ := hlk
                rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))] at hrLk
                exact ⟨rLk, hrLk, hsite⟩
              · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))]; exact hrU)
          · rw [hoth lane hl] at hfr
            apply inv.lockDropSync lane fr hfr hu
            · obtain ⟨rLk, hrLk, hsite⟩ := hlk
              rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))] at hrLk
              exact ⟨rLk, hrLk, hsite⟩
            · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))]; exact hrU)
      · by_cases hkUnl : k = .mutexUnlock .staging
        · subst hkUnl
          obtain ⟨hrem, hnoStaged⟩ := hdrops
          obtain ⟨cell, cell', hcell, hrel, hcells, _⟩ := hseff
          have hcz : a.cell = 0 := inv.onlyZero a.cell cell hcell
          rw [hcz] at hcell hcells hrem
          have hholder_act : ∃ onE, cell.holder = some (actKey act, onE) := by
            unfold Mutex.release at hrel
            cases hh : cell.holder with
            | none => simp [hh] at hrel
            | some p0 =>
              simp only [hh, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hrel
              obtain ⟨_, hgd, _⟩ := hrel
              have heq : p0.1 = actKey act := by by_contra hne; simp [hne] at hgd
              exact ⟨p0.2, by rw [← heq]⟩
          have hno_guard_self : DropItem.guard .staging 0 ∉ pdrops' := by
            obtain ⟨pre, post, rfl, rfl⟩ := hrem
            exact inv.guardNodup _ _ hfr_old pre post rfl
          have hno_guard_other : ∀ lane fr, fr ∈ r.stack lane → fr.activation ≠ act →
              ∀ c, DropItem.guard .staging c ∉ fr.drops := by
            intro lane fr hfr hne c hc
            obtain ⟨rfl, pois, last, hown⟩ := inv.guardOwned lane fr hfr c hc
            rw [hcell] at hown
            have hce := Option.some.inj hown
            have hhe := congrArg Mutex.holder hce
            obtain ⟨onE, hh⟩ := hholder_act
            rw [hh] at hhe
            exact hne (actKey_inj (Prod.mk.inj (Option.some.inj hhe)).1.symm)
          have honly0 : ∀ c cell0, r'.cells.stdMutexes.entries .staging c = some cell0 → c = 0 := by
            intro c cell0 hc
            rw [congrArg CellState.stdMutexes hcells] at hc
            exact stdMutexes_set_staging_onlyZero inv.onlyZero _ c cell0 hc
          refine ⟨hact', honly0, nonTopNonLeaf_pop2 inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
            stagedDropParent_pop2 inv hst_eq hst'_eq hoth rfl rfl rfl, ?_⟩
          · intro lane fr hfr c hc
            by_cases hl : lane = act.lane
            · subst hl; rw [hst'_eq] at hfr
              rcases List.mem_cons.mp hfr with rfl | htail
              · obtain ⟨rfl, _⟩ := inv.guardOwned _ _ hfr_old c (removeOne_subset hrem hc)
                exact absurd hc hno_guard_self
              · exact absurd hc (hno_guard_other _ fr (by rw [hst_eq]; simp [htail]) (hnot_top fr htail) c)
            · rw [hoth lane hl] at hfr
              exact absurd hc (hno_guard_other lane fr hfr (hother_ne lane fr hl hfr) c)
          · intro lane fr hfr pre post hdeq
            by_cases hl : lane = act.lane
            · subst hl; rw [hst'_eq] at hfr
              rcases List.mem_cons.mp hfr with rfl | htail
              · exact removeOne_nodup_of_nodup hrem (inv.guardNodup _ _ hfr_old) pre post hdeq
              · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
            · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
          · intro lane fr hfr d hd his
            by_cases hl : lane = act.lane
            · subst hl; rw [hst'_eq] at hfr
              rcases List.mem_cons.mp hfr with rfl | htail
              · have hf := hnoStaged rfl d hd; rw [his] at hf; cases hf
              · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
            · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
          · intro lane fr hfr hu hlk hunl
            by_cases hl : lane = act.lane
            · subst hl; rw [hst'_eq] at hfr
              rcases List.mem_cons.mp hfr with rfl | htail
              · exfalso
                exact hunl ⟨.mutexUnlock .staging, a, v, t.serial⟩
                  (by rw [bindEvents_append]; simp [bindEvents]) rfl
              · apply inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu
                · obtain ⟨rLk, hrLk, hsite⟩ := hlk
                  rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))] at hrLk
                  exact ⟨rLk, hrLk, hsite⟩
                · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hnot_top fr htail))]; exact hrU)
            · rw [hoth lane hl] at hfr
              apply inv.lockDropSync lane fr hfr hu
              · obtain ⟨rLk, hrLk, hsite⟩ := hlk
                rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))] at hrLk
                exact ⟨rLk, hrLk, hsite⟩
              · intro rU hrU; exact hunl rU (by rw [bindEvents_append_other (Ne.symm (hother_ne lane fr hl hfr))]; exact hrU)
        · have hmx := siteEffect_preserves_staging_mutex hseff hkNew hkLock hkUnl
          exact stagingInv_returnSite_other hdisc inv hact' hst_eq hst'_eq hoth hresume hdrops hmx hkLock hkUnl

/-- Helper: `StagingInv` preservation across `.unwindMutex .staging c val`. -/
private theorem stagingInv_step_unwindStaging {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p}
    {act : Activation p} {c : Nat} {val : Generated.MutexKind.staging.Value}
    (inv : StagingInv code hist r)
    (hstep : BoundaryStep ops atom hist r ⟨act, .unwindMutex .staging c val⟩ r') :
    StagingInv code (hist ++ [⟨act, .unwindMutex .staging c val⟩]) r' := by
  have hact' := inv.actHist.step hstep.stack
  have hcur := hstep.stack.current
  have hoth : ∀ lane, lane ≠ _ → r'.stack lane = r.stack lane := hstep.stack.otherLanes
  obtain ⟨_, ⟨_, _, cell, cell', hcell, hrel, hcells, _⟩, _⟩ := hstep.cells.heapAndAtomic
  dsimp only [Resources.activations] at hcur
  generalize hbr : (⟨act, .unwindMutex .staging c val⟩ : Label A p).bracket = br at hcur
  change some (.unwindMutex .staging c) = br at hbr
  subst hbr
  generalize hst_eq : r.stack act.lane = st at hcur
  generalize hst'_eq : r'.stack act.lane = st' at hcur
  generalize hn_eq : r.nextTicket = n at hcur
  generalize hn'_eq : r'.nextTicket = n' at hcur
  cases hcur with
  | @unwindMutex ancestor e f u _ _ drops drops' stack hrem hstaging =>
    have hfr_old : (⟨act, ancestor, e, f, u, drops⟩ : Saved code p) ∈ r.stack act.lane := by
      rw [hst_eq]; simp
    have hcz : c = 0 := inv.onlyZero c cell hcell
    subst hcz
    have hholder_act : ∃ onE, cell.holder = some (actKey act, onE) := by
      unfold Mutex.release at hrel
      cases hh : cell.holder with
      | none => simp [hh] at hrel
      | some p0 =>
        simp only [hh, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hrel
        obtain ⟨_, hgd, _⟩ := hrel
        have heq : p0.1 = actKey act := by by_contra hne; simp [hne] at hgd
        exact ⟨p0.2, by rw [← heq]⟩
    have hno_guard_self : DropItem.guard .staging 0 ∉ drops' := by
      obtain ⟨pre, post, rfl, rfl⟩ := hrem
      exact inv.guardNodup _ _ hfr_old pre post rfl
    have hnot_top : ∀ fr ∈ stack, fr.activation ≠ act :=
      fun fr hfr => stackHistory_head_ne_tail (hst_eq ▸ inv.framesAt act.lane) hfr
    have hother_ne : ∀ lane fr, lane ≠ act.lane → fr ∈ r.stack lane → fr.activation ≠ act := by
      intro lane fr hl hfr heq
      have h1 := (stackHistory_mem_props (inv.framesAt lane) hfr).1
      have h2 := (stackHistory_mem_props (inv.framesAt act.lane) hfr_old).1
      rw [heq] at h1; exact hl (h1.symm.trans h2)
    have hno_guard_other : ∀ lane fr, fr ∈ r.stack lane → fr.activation ≠ act →
        ∀ c0, DropItem.guard .staging c0 ∉ fr.drops := by
      intro lane fr hfr hne c0 hc0
      obtain ⟨rfl, pois, last, hown⟩ := inv.guardOwned lane fr hfr c0 hc0
      rw [hcell] at hown
      have hce := Option.some.inj hown
      have hhe := congrArg Mutex.holder hce
      obtain ⟨onE, hh⟩ := hholder_act
      rw [hh] at hhe
      exact hne (actKey_inj (Prod.mk.inj (Option.some.inj hhe)).1.symm)
    have honly0 : ∀ c0 cell0, r'.cells.stdMutexes.entries .staging c0 = some cell0 → c0 = 0 := by
      intro c0 cell0 hc0
      rw [congrArg CellState.stdMutexes hcells] at hc0
      exact stdMutexes_set_staging_onlyZero inv.onlyZero _ c0 cell0 hc0
    have hnonRet : ∀ rep, (⟨act, .unwindMutex .staging 0 val⟩ : Label A p).observation ≠ .returnSite rep := by
      intro rep h; cases h
    refine ⟨hact', honly0, nonTopNonLeaf_top_update inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
      stagedDropParent_top_update inv hst_eq hst'_eq hoth rfl rfl, ?_⟩
    · intro lane fr hfr c0 hc0
      by_cases hl : lane = act.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · obtain ⟨rfl, _⟩ := inv.guardOwned _ _ hfr_old c0 (removeOne_subset hrem hc0)
          exact absurd hc0 hno_guard_self
        · exact absurd hc0 (hno_guard_other _ fr (by rw [hst_eq]; simp [htail]) (hnot_top fr htail) c0)
      · rw [hoth lane hl] at hfr
        exact absurd hc0 (hno_guard_other lane fr hfr (hother_ne lane fr hl hfr) c0)
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = act.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · exact removeOne_nodup_of_nodup hrem (inv.guardNodup _ _ hfr_old) pre post hdeq
        · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = act.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · have hf := hstaging rfl d hd; rw [his] at hf; cases hf
        · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr hu hlk hunl
      have hlk0 : ∃ rLk, BindEvent.leave rLk ∈ bindEvents fr.activation hist ∧ rLk.site = .mutexLock .staging := by
        obtain ⟨rLk, hrLk, hs⟩ := hlk
        exact ⟨rLk, (bindEvents_append_nonReturn hnonRet rLk).mp hrLk, hs⟩
      have hunl0 : ∀ rU, BindEvent.leave rU ∈ bindEvents fr.activation hist → rU.site ≠ .mutexUnlock .staging :=
        fun rU hrU => hunl rU ((bindEvents_append_nonReturn hnonRet rU).mpr hrU)
      by_cases hl : lane = act.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · cases hu
        · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu hlk0 hunl0
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu hlk0 hunl0

/-- Helper: `StagingInv` preservation across `.unwindMutex m cellId` when `m ≠ .staging`. -/
private theorem stagingInv_step_unwindOther {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r r' : Resources code p} {l : Label A p}
    {ancestor : Option (Activation p)} {e : Entry A} {f : CursorState (code e).body.Frame}
    {u : Bool} {m : Generated.MutexKind} {cellId : Nat} {drops drops' : List DropItem}
    {stack : List (Saved code p)}
    (inv : StagingInv code hist r)
    (hact' : ActivationHistory (hist ++ [l]) r'.activations)
    (hmx : r'.cells.stdMutexes.entries .staging = r.cells.stdMutexes.entries .staging)
    (hst_eq : r.stack l.activation.lane = ⟨l.activation, ancestor, e, f, u, drops⟩ :: stack)
    (hst'_eq : r'.stack l.activation.lane = ⟨l.activation, ancestor, e, f, true, drops'⟩ :: stack)
    (hoth : ∀ lane, lane ≠ l.activation.lane → r'.stack lane = r.stack lane)
    (hbe_iff : ∀ a r0, BindEvent.leave r0 ∈ bindEvents a (hist ++ [l]) ↔ BindEvent.leave r0 ∈ bindEvents a hist)
    (hrem : RemoveOne (.guard m cellId) drops drops')
    (hm_ne : m ≠ .staging) :
    StagingInv code (hist ++ [l]) r' := by
  have honly0 : ∀ c cell, r'.cells.stdMutexes.entries .staging c = some cell → c = 0 :=
    fun c cell hc => inv.onlyZero c cell (by rw [← hmx]; exact hc)
  have hfr_old : (⟨l.activation, ancestor, e, f, u, drops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
    rw [hst_eq]; simp
  have hg_ne : DropItem.guard .staging 0 ≠ DropItem.guard m cellId := by
    intro h; exact hm_ne (DropItem.guard.inj h).1.symm
  refine ⟨hact', honly0, nonTopNonLeaf_top_update inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
    stagedDropParent_top_update inv hst_eq hst'_eq hoth rfl rfl, ?_⟩
  · intro lane fr hfr c hc
    by_cases hl : lane = l.activation.lane
    · subst hl; rw [hst'_eq] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c (removeOne_subset hrem hc)
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · rw [hoth lane hl] at hfr
      obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
      exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
  · intro lane fr hfr pre post hdeq
    by_cases hl : lane = l.activation.lane
    · subst hl; rw [hst'_eq] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · exact removeOne_nodup_of_nodup hrem (inv.guardNodup _ _ hfr_old) pre post hdeq
      · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
    · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
  · intro lane fr hfr d hd his
    by_cases hl : lane = l.activation.lane
    · subst hl; rw [hst'_eq] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · exact removeOne_mem_of_ne hrem (inv.stagedNeedsGuard _ _ hfr_old d (removeOne_subset hrem hd) his) hg_ne
      · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
    · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
  · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
    by_cases hl : lane = l.activation.lane
    · subst hl; rw [hst'_eq] at hfr
      rcases List.mem_cons.mp hfr with rfl | htail
      · cases hu
      · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
    · rw [hoth lane hl] at hfr
      exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))

/-- `StagingInv` is preserved by every `BoundaryStep` of a `FileDisciplinedCode`. -/
theorem StagingInv.step {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p} {l : Label A p}
    (hdisc : FileDisciplinedCode code)
    (inv : StagingInv code hist r)
    (hstep : BoundaryStep ops atom hist r l r') :
    StagingInv code (hist ++ [l]) r' := by
  by_cases hret : ∃ rep, l.observation = .returnSite rep
  · obtain ⟨rep, hobs⟩ := hret
    obtain ⟨act, obs⟩ := l
    dsimp only at hobs; subst hobs
    exact stagingInv_step_returnSite hdisc inv hstep
  by_cases hunw : ∃ c val, l.observation = .unwindMutex .staging c val
  · obtain ⟨c, val, hobs⟩ := hunw
    obtain ⟨act, obs⟩ := l
    dsimp only at hobs; subst hobs
    exact stagingInv_step_unwindStaging inv hstep
  have hnotRet : ∀ rep, l.observation ≠ .returnSite rep := fun rep h => hret ⟨rep, h⟩
  have hnotUnw : ∀ c val, l.observation ≠ .unwindMutex .staging c val := fun c val h => hunw ⟨c, val, h⟩
  have hact' := inv.actHist.step hstep.stack
  have hmx := cellStep_preserves_staging_mutex hstep.cells hnotRet hnotUnw
  have hcur := hstep.stack.current
  have hoth : ∀ lane, lane ≠ _ → r'.stack lane = r.stack lane := hstep.stack.otherLanes
  have honly0 : ∀ c cell, r'.cells.stdMutexes.entries .staging c = some cell → c = 0 :=
    fun c cell hc => inv.onlyZero c cell (by rw [← hmx]; exact hc)
  have hbe_iff : ∀ a r0, BindEvent.leave r0 ∈ bindEvents a (hist ++ [l]) ↔ BindEvent.leave r0 ∈ bindEvents a hist :=
    fun a r0 => bindEvents_append_nonReturn hnotRet r0
  dsimp only [Resources.activations] at hcur
  generalize hst_eq : r.stack l.activation.lane = st at hcur
  generalize hst'_eq : r'.stack l.activation.lane = st' at hcur
  generalize hbr_eq : l.bracket = br at hcur
  generalize hn_eq : r.nextTicket = n at hcur
  generalize hn'_eq : r'.nextTicket = n' at hcur
  cases hcur with
  | other | callerDrop | pushScope _ =>
    have hst_same : ∀ lane, r'.stack lane = r.stack lane := fun lane => by
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq, hst_eq]
      · exact hoth lane hl
    refine ⟨hact', honly0,
      fun lane top tail hst_l => inv.nonTopNonLeaf lane top tail (by rw [← hst_same lane]; exact hst_l),
      fun lane fr hfr c hc => by
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr (by rw [← hst_same lane]; exact hfr) c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩,
      fun lane fr hfr => inv.guardNodup lane fr (by rw [← hst_same lane]; exact hfr),
      fun lane fr hfr => inv.stagedNeedsGuard lane fr (by rw [← hst_same lane]; exact hfr),
      fun lane fr hfr => by rw [hst_same lane] at hfr ⊢; exact inv.stagedDropParent lane fr hfr,
      fun lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl => inv.lockDropSync lane fr (by rw [← hst_same lane]; exact hfr) hu
        ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))⟩
  | enter hfresh | enterThread hfresh =>
    have hfresh_be : bindEvents l.activation hist = [] := by
      have hle : r.activations.nextTicket ≤ l.activation.ticket.serial := by
        change r.nextTicket ≤ _; omega
      have h := inv.actHist.fresh l.activation (.stagedDrop ⟨[]⟩) hle
      simp [Entry.events, Entry.resourceLeaf] at h; exact h
    refine ⟨hact', honly0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro lane top tail hst_l f hf
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hst_l; obtain ⟨_, rfl⟩ := List.cons.inj hst_l; cases hf
      · rw [hoth lane hl] at hst_l; exact inv.nonTopNonLeaf lane top tail hst_l f hf
    · intro lane fr hfr c hc
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; simp only [List.mem_singleton] at hfr; subst hfr; cases hc
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; simp only [List.mem_singleton] at hfr; subst hfr
        simp [Saved.start] at hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; simp only [List.mem_singleton] at hfr; subst hfr; cases hd
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr path hent
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; simp only [List.mem_singleton] at hfr; subst hfr; cases hent
      · rw [hoth lane hl] at hfr ⊢; exact inv.stagedDropParent lane fr hfr path hent
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; simp only [List.mem_singleton] at hfr; subst hfr
        have h0 := (hbe_iff _ _).mp hrLk
        simp only [Saved.start] at h0; rw [hfresh_be] at h0; cases h0
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | leave _ | leaveUnwoundABI | leaveThread _ | leaveUnwoundThread =>
    refine ⟨hact', honly0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro lane top tail hst_l; by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hst_l; cases hst_l
      · rw [hoth lane hl] at hst_l; exact inv.nonTopNonLeaf lane top tail hst_l
    · intro lane fr hfr c hc; by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; cases hfr
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr; by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; cases hfr
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr
    · intro lane fr hfr; by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; cases hfr
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr
    · intro lane fr hfr; by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; cases hfr
      · rw [hoth lane hl] at hfr ⊢; exact inv.stagedDropParent lane fr hfr
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl; by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr; cases hfr
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | @beginSite ancestor e f g t k a drops stack hgen hfresh _ =>
    have hfr_old : (⟨l.activation, ancestor, e, f, false, drops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
      rw [hst_eq]; simp
    have hfresh_be : bindEvents ⟨l.activation.lane, t⟩ hist = [] := by
      have h := inv.actHist.fresh ⟨l.activation.lane, t⟩ (.stagedDrop ⟨[]⟩) (by change r.nextTicket ≤ _; rw [hn_eq, hfresh])
      simp [Entry.events, Entry.resourceLeaf] at h; exact h
    have hsd : ∀ lane fr, fr ∈ r'.stack lane → ∀ path, fr.entry = .stagedDrop path →
        ∃ parent pre post, fr.parent = some parent ∧ r'.stack lane = pre ++ fr :: post ∧
          ∃ frP ∈ post, frP.activation = parent ∧ frP.unwinding = true ∧ DropItem.guard .staging 0 ∈ frP.drops := by
      intro lane fr hfr path hent
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · simp [Saved.start] at hent
        · rcases List.mem_cons.mp hrest with rfl | htail
          · obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
              inv.stagedDropParent _ _ hfr_old path hent
            rw [hst_eq] at hstack
            cases pre with
            | nil =>
              simp only [List.nil_append] at hstack; obtain ⟨_, hpost_eq⟩ := List.cons.inj hstack
              exact ⟨parent, [Saved.start code ⟨l.activation.lane, t⟩ (some l.activation) (.site k a)], post,
                hfp, by rw [hst'_eq, hpost_eq]; rfl, frP, hfrP, ha, hu, hg⟩
            | cons _ pre' =>
              simp only [List.cons_append] at hstack; obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
              exact absurd rfl (stackHistory_head_ne_tail (hst_eq ▸ inv.framesAt l.activation.lane) (by rw [htail_eq]; simp))
          · obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
              inv.stagedDropParent _ fr (by rw [hst_eq]; simp [htail]) path hent
            rw [hst_eq] at hstack
            cases pre with
            | nil =>
              simp only [List.nil_append] at hstack
              exact absurd (congrArg Saved.activation (List.cons.inj hstack).1.symm)
                (stackHistory_head_ne_tail (hst_eq ▸ inv.framesAt l.activation.lane) htail)
            | cons _ pre' =>
              simp only [List.cons_append] at hstack; obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
              exact ⟨parent, Saved.start code ⟨l.activation.lane, t⟩ (some l.activation) (.site k a) ::
                ⟨l.activation, ancestor, e, .waiting g t.serial, false, drops⟩ :: pre', post,
                hfp, by rw [hst'_eq, htail_eq]; rfl, frP, hfrP, ha, hu, hg⟩
      · rw [hoth lane hl] at hfr ⊢; exact inv.stagedDropParent lane fr hfr path hent
    refine ⟨hact', honly0, ?_, ?_, ?_, ?_, hsd, ?_⟩
    · intro lane top tail hst_l f hf
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hst_l; obtain ⟨_, rfl⟩ := List.cons.inj hst_l
        rcases List.mem_cons.mp hf with rfl | htail
        · exact hgen
        · exact inv.nonTopNonLeaf _ _ _ hst_eq f htail
      · rw [hoth lane hl] at hst_l; exact inv.nonTopNonLeaf lane top tail hst_l f hf
    · intro lane fr hfr c hc
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · cases hc
        · rcases List.mem_cons.mp hrest with rfl | htail
          · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c hc
            exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
          · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
            exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · simp [Saved.start] at hdeq
        · rcases List.mem_cons.mp hrest with rfl | htail
          · have h := inv.guardNodup _ _ hfr_old pre post hdeq; exact h
          · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · cases hd
        · rcases List.mem_cons.mp hrest with rfl | htail
          · have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
          · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · have h0 := (hbe_iff _ _).mp hrLk; simp only [Saved.start] at h0; rw [hfresh_be] at h0; cases h0
        · rcases List.mem_cons.mp hrest with rfl | htail
          · have h := inv.lockDropSync _ _ hfr_old rfl ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU)); exact h
          · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | returnSite _ _ _ _ _ | returnCatchErr _ _ | returnOnceLockGetOrInit _ _ =>
    cases hobs : l.observation <;> simp [Label.bracket, hobs] at hbr_eq
    exact absurd hobs (hnotRet _)
  | @draw t a answer f g drops stack _ =>
    have hfr_old : (⟨⟨l.activation.lane, t⟩, some l.activation, .site DrawSite a, f, false, drops⟩ : Saved code p) ∈ r.stack l.activation.lane := by rw [hst_eq]; simp
    refine ⟨hact', honly0, nonTopNonLeaf_top_update inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
      stagedDropParent_top_update inv hst_eq hst'_eq hoth rfl rfl, ?_⟩
    · intro lane fr hfr c hc
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c hc
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · have h := inv.guardNodup _ _ hfr_old pre post hdeq; exact h
        · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
        · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · have h := inv.lockDropSync _ _ hfr_old hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU)); exact h
        · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | onceLockInit _ =>
    have hst_same : ∀ lane, r'.stack lane = r.stack lane := fun lane => by
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq, hst_eq]
      · exact hoth lane hl
    refine ⟨hact', honly0,
      fun lane top tail hst_l => inv.nonTopNonLeaf lane top tail (by rw [← hst_same lane]; exact hst_l),
      fun lane fr hfr c hc => by
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr (by rw [← hst_same lane]; exact hfr) c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩,
      fun lane fr hfr => inv.guardNodup lane fr (by rw [← hst_same lane]; exact hfr),
      fun lane fr hfr => inv.stagedNeedsGuard lane fr (by rw [← hst_same lane]; exact hfr),
      fun lane fr hfr => by rw [hst_same lane] at hfr ⊢; exact inv.stagedDropParent lane fr hfr,
      fun lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl => inv.lockDropSync lane fr (by rw [← hst_same lane]; exact hfr) hu
        ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))⟩
  | @dropBuffer ancestor e f u b h drops drops' stack hrem =>
    have hfr_old : (⟨l.activation, ancestor, e, f, u, drops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
      rw [hst_eq]; simp
    refine ⟨hact', honly0, nonTopNonLeaf_top_update inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
      stagedDropParent_top_update inv hst_eq hst'_eq hoth rfl rfl, ?_⟩
    · intro lane fr hfr c hc
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c (removeOne_subset hrem hc)
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · exact removeOne_nodup_of_nodup hrem (inv.guardNodup _ _ hfr_old) pre post hdeq
        · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · exact removeOne_mem_of_ne hrem (inv.stagedNeedsGuard _ _ hfr_old d (removeOne_subset hrem hd) his) (by intro h; cases h)
        · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · exact removeOne_mem_of_ne hrem (inv.lockDropSync _ _ hfr_old hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))) (by intro h; cases h)
        · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | @beginStagedDrop ancestor e f u t path drops stack hgen hfresh hmem _ =>
    have hfr_old : (⟨l.activation, ancestor, e, f, u, drops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
      rw [hst_eq]; simp
    have hguard_parent : DropItem.guard .staging 0 ∈ drops :=
      inv.stagedNeedsGuard _ _ hfr_old (.staged path) hmem rfl
    have hfresh_be : bindEvents ⟨l.activation.lane, t⟩ hist = [] := by
      have h := inv.actHist.fresh ⟨l.activation.lane, t⟩ (.stagedDrop path) (by change r.nextTicket ≤ _; rw [hn_eq, hfresh])
      simp [Entry.events, Entry.resourceLeaf] at h; exact h
    have hsd : ∀ lane fr, fr ∈ r'.stack lane → ∀ path0, fr.entry = .stagedDrop path0 →
        ∃ parent pre post, fr.parent = some parent ∧ r'.stack lane = pre ++ fr :: post ∧
          ∃ frP ∈ post, frP.activation = parent ∧ frP.unwinding = true ∧ DropItem.guard .staging 0 ∈ frP.drops := by
      intro lane fr hfr path0 hent
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · exact ⟨l.activation, [], ⟨l.activation, ancestor, e, f, true, drops⟩ :: stack, rfl,
            by rw [hst'_eq]; rfl, ⟨l.activation, ancestor, e, f, true, drops⟩, List.mem_cons_self, rfl, rfl, hguard_parent⟩
        · rcases List.mem_cons.mp hrest with rfl | htail
          · obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
              inv.stagedDropParent _ _ hfr_old path0 hent
            rw [hst_eq] at hstack
            cases pre with
            | nil =>
              simp only [List.nil_append] at hstack; obtain ⟨_, hpost_eq⟩ := List.cons.inj hstack
              exact ⟨parent, [Saved.start code ⟨l.activation.lane, t⟩ (some l.activation) (.stagedDrop path)], post,
                hfp, by rw [hst'_eq, hpost_eq]; rfl, frP, hfrP, ha, hu, hg⟩
            | cons _ pre' =>
              simp only [List.cons_append] at hstack; obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
              exact absurd rfl (stackHistory_head_ne_tail (hst_eq ▸ inv.framesAt l.activation.lane) (by rw [htail_eq]; simp))
          · obtain ⟨parent, pre, post, hfp, hstack, frP, hfrP, ha, hu, hg⟩ :=
              inv.stagedDropParent _ fr (by rw [hst_eq]; simp [htail]) path0 hent
            rw [hst_eq] at hstack
            cases pre with
            | nil =>
              simp only [List.nil_append] at hstack
              exact absurd (congrArg Saved.activation (List.cons.inj hstack).1.symm)
                (stackHistory_head_ne_tail (hst_eq ▸ inv.framesAt l.activation.lane) htail)
            | cons _ pre' =>
              simp only [List.cons_append] at hstack; obtain ⟨_, htail_eq⟩ := List.cons.inj hstack
              exact ⟨parent, Saved.start code ⟨l.activation.lane, t⟩ (some l.activation) (.stagedDrop path) ::
                ⟨l.activation, ancestor, e, f, true, drops⟩ :: pre', post,
                hfp, by rw [hst'_eq, htail_eq]; rfl, frP, hfrP, ha, hu, hg⟩
      · rw [hoth lane hl] at hfr ⊢; exact inv.stagedDropParent lane fr hfr path0 hent
    refine ⟨hact', honly0, ?_, ?_, ?_, ?_, hsd, ?_⟩
    · intro lane top tail hst_l f hf
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hst_l; obtain ⟨_, rfl⟩ := List.cons.inj hst_l
        rcases List.mem_cons.mp hf with rfl | htail
        · exact hgen
        · exact inv.nonTopNonLeaf _ _ _ hst_eq f htail
      · rw [hoth lane hl] at hst_l; exact inv.nonTopNonLeaf lane top tail hst_l f hf
    · intro lane fr hfr c hc
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · cases hc
        · rcases List.mem_cons.mp hrest with rfl | htail
          · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c hc
            exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
          · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
            exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · simp [Saved.start] at hdeq
        · rcases List.mem_cons.mp hrest with rfl | htail
          · have h := inv.guardNodup _ _ hfr_old pre post hdeq; exact h
          · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · cases hd
        · rcases List.mem_cons.mp hrest with rfl | htail
          · have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
          · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | hrest
        · have h0 := (hbe_iff _ _).mp hrLk; simp only [Saved.start] at h0; rw [hfresh_be] at h0; cases h0
        · rcases List.mem_cons.mp hrest with rfl | htail
          · cases hu
          · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | @endStagedDrop ancestor e f t path child pdrops pdrops' stack _ hrem =>
    have hfr_old : (⟨l.activation, ancestor, e, f, true, pdrops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
      rw [hst_eq]; simp
    refine ⟨hact', honly0, nonTopNonLeaf_pop2 inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
      stagedDropParent_pop2 inv hst_eq hst'_eq hoth rfl rfl rfl, ?_⟩
    · intro lane fr hfr c hc
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c (removeOne_subset hrem hc)
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · exact removeOne_nodup_of_nodup hrem (inv.guardNodup _ _ hfr_old) pre post hdeq
        · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · exact removeOne_mem_of_ne hrem (inv.stagedNeedsGuard _ _ hfr_old d (removeOne_subset hrem hd) his) (by intro h; cases h)
        · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · cases hu
        · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | @leaveUnwoundSite ancestor e f t k a child uChild pdrops stack _ =>
    have hfr_old : (⟨l.activation, ancestor, e, .waiting f t.serial, false, pdrops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
      rw [hst_eq]; simp
    refine ⟨hact', honly0, nonTopNonLeaf_pop2 inv hst_eq hst'_eq hoth, ?_, ?_, ?_,
      stagedDropParent_pop2 inv hst_eq hst'_eq hoth rfl rfl rfl, ?_⟩
    · intro lane fr hfr c hc
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ _ hfr_old c hc
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
        · obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned _ fr (by rw [hst_eq]; simp [htail]) c hc
          exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
      · rw [hoth lane hl] at hfr
        obtain ⟨rfl, pois, last, hcell⟩ := inv.guardOwned lane fr hfr c hc
        exact ⟨rfl, pois, last, by rw [hmx]; exact hcell⟩
    · intro lane fr hfr pre post hdeq
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · have h := inv.guardNodup _ _ hfr_old pre post hdeq; exact h
        · exact inv.guardNodup _ fr (by rw [hst_eq]; simp [htail]) pre post hdeq
      · rw [hoth lane hl] at hfr; exact inv.guardNodup lane fr hfr pre post hdeq
    · intro lane fr hfr d hd his
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · have h := inv.stagedNeedsGuard _ _ hfr_old d hd his; exact h
        · exact inv.stagedNeedsGuard _ fr (by rw [hst_eq]; simp [htail]) d hd his
      · rw [hoth lane hl] at hfr; exact inv.stagedNeedsGuard lane fr hfr d hd his
    · intro lane fr hfr hu ⟨rLk, hrLk, hs⟩ hunl
      by_cases hl : lane = l.activation.lane
      · subst hl; rw [hst'_eq] at hfr
        rcases List.mem_cons.mp hfr with rfl | htail
        · cases hu
        · exact inv.lockDropSync _ fr (by rw [hst_eq]; simp [htail]) hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
      · rw [hoth lane hl] at hfr
        exact inv.lockDropSync lane fr hfr hu ⟨rLk, (hbe_iff _ _).mp hrLk, hs⟩ (fun rU hrU => hunl rU ((hbe_iff _ _).mpr hrU))
  | @unwindMutex ancestor e f u m cellId drops drops' stack hrem _ =>
    have hm_ne : m ≠ .staging := by
      intro hm; subst hm
      cases hobs : l.observation <;> simp [Label.bracket, hobs] at hbr_eq
      obtain ⟨rfl, rfl⟩ := hbr_eq
      exact hnotUnw _ _ hobs
    exact stagingInv_step_unwindOther inv hact' hmx hst_eq hst'_eq hoth hbe_iff hrem hm_ne

/-- `StagingInv` holds across any `BoundaryReplay`. -/
theorem StagingInv.replay {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist labels : List (Label A p)} {r r' : Resources code p}
    (hdisc : FileDisciplinedCode code)
    (inv : StagingInv code hist r)
    (hrep : BoundaryReplay ops atom hist r labels r') :
    StagingInv code (hist ++ labels) r' := by
  induction hrep with
  | nil => simpa using inv
  | cons head _ ih =>
    simpa [List.append_assoc] using ih (inv.step hdisc head)

/-- Mutual exclusion on `cells.files`: while `owner` holds the `.staging` mutex and is not unwinding,
no non-`owner`, non-`.envFile` step can modify `cells.files`. -/
theorem StagingInv.other_no_file {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p} {l : Label A p}
    {owner : Activation p} {pois : Bool} {last : Option Nat}
    (hdisc : FileDisciplinedCode code)
    (inv : StagingInv code hist r)
    (hstep : BoundaryStep ops atom hist r l r')
    (hheld : r.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois, last⟩)
    (hnotUnw : ∀ fr ∈ r.stack owner.lane, fr.activation = owner → fr.unwinding = false)
    (hne : l.activation ≠ owner)
    (hnotEnv : ∀ e, l.observation ≠ .envFile e) :
    r'.cells.files = r.cells.files := by
  cases hobs : l.observation with
  | envFile e => exact absurd hobs (hnotEnv e)
  | dropBuffer b h =>
    exfalso
    have hcur := hstep.stack.current
    have hbr : l.bracket = some (.dropBuffer b h) := by simp [Label.bracket, hobs]
    rw [hbr] at hcur
    dsimp only [Resources.activations] at hcur
    generalize hst_eq : r.stack l.activation.lane = st at hcur
    generalize hst'_eq : r'.stack l.activation.lane = st' at hcur
    generalize hn_eq : r.nextTicket = n at hcur
    generalize hn'_eq : r'.nextTicket = n' at hcur
    cases hcur with
    | @dropBuffer ancestor e f u _ _ drops drops' stack hrem =>
      have hfr : (⟨l.activation, ancestor, e, f, u, drops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
        rw [hst_eq]; simp
      have hbuf_mem : DropItem.bufWriter b h ∈ drops := by
        obtain ⟨pre, post, rfl, _⟩ := hrem; simp
      have hg_mem := inv.stagedNeedsGuard _ _ hfr (.bufWriter b h) hbuf_mem rfl
      obtain ⟨_, _, _, hcell⟩ := inv.guardOwned _ _ hfr 0 hg_mem
      rw [hheld] at hcell
      have hhe := congrArg Mutex.holder (Option.some.inj hcell)
      exact hne (actKey_inj (Prod.mk.inj (Option.some.inj hhe)).1.symm)
  | returnSite rep =>
    by_cases hf : isFileGenSite rep.site = true
    · exfalso
      have hcur := hstep.stack.current
      have hbr : l.bracket = some (.returnSite rep) := by simp [Label.bracket, hobs]
      rw [hbr] at hcur
      dsimp only [Resources.activations] at hcur
      generalize hst_eq : r.stack l.activation.lane = st at hcur
      generalize hst'_eq : r'.stack l.activation.lane = st' at hcur
      generalize hn_eq : r.nextTicket = n at hcur
      generalize hn'_eq : r'.nextTicket = n' at hcur
      cases hcur with
      | @returnCatchErr _ _ _ _ _ k _ _ _ _ _ _ hce _ =>
        cases k <;> simp [isFileGenSite, isCatchErr] at hf hce
      | returnOnceLockGetOrInit _ _ =>
        simp [isFileGenSite] at hf
      | @returnSite ancestor e f g t k a v child pdrops pdrops' stack _ _ _ hresume _ =>
        have hfr : (⟨l.activation, ancestor, e, .waiting f t.serial, false, pdrops⟩ : Saved code p) ∈ r.stack l.activation.lane := by
          rw [hst_eq]; simp
        by_cases hsd : ∃ path, e = .stagedDrop path
        · obtain ⟨path, rfl⟩ := hsd
          obtain ⟨parent, pre, post, _, hstack, frP, hfrP, hactP, huP, hgP⟩ :=
            inv.stagedDropParent _ _ hfr path rfl
          have hfrP_mem : frP ∈ r.stack l.activation.lane := by rw [hstack]; simp [hfrP]
          obtain ⟨_, _, _, hcell⟩ := inv.guardOwned _ frP hfrP_mem 0 hgP
          rw [hheld] at hcell
          have hhe := congrArg Mutex.holder (Option.some.inj hcell)
          have hpar_eq : parent = owner := hactP ▸ (actKey_inj (Prod.mk.inj (Option.some.inj hhe)).1.symm)
          have hlane_eq : l.activation.lane = owner.lane := by
            have h1 := (stackHistory_mem_props (inv.framesAt l.activation.lane) hfrP_mem).1
            rw [hactP, hpar_eq] at h1; exact h1.symm
          rw [hlane_eq] at hfrP_mem
          have hfalse := hnotUnw frP hfrP_mem (hactP.trans hpar_eq)
          rw [huP] at hfalse; cases hfalse
        · have hnot_sd : ∀ path, e ≠ .stagedDrop path := fun path h => hsd ⟨path, h⟩
          have hleaf : e.resourceLeaf = false := inv.nonTopNonLeaf _ _ _ hst_eq _ List.mem_cons_self
          have hpref := (stackHistory_mem_props (inv.framesAt l.activation.lane) hfr).2.2 rfl
          have hpref' := hpref.append hresume
          have hevs : e.events l.activation hist = bindEvents l.activation hist := by simp [Entry.events, hleaf]
          rw [hevs] at hpref'
          obtain ⟨hlk, hunl⟩ := hdisc.1 e hnot_sd hpref' hf
          have hg := inv.lockDropSync _ _ hfr rfl hlk hunl
          obtain ⟨_, _, _, hcell⟩ := inv.guardOwned _ _ hfr 0 hg
          rw [hheld] at hcell
          have hhe := congrArg Mutex.holder (Option.some.inj hcell)
          exact hne (actKey_inj (Prod.mk.inj (Option.some.inj hhe)).1.symm)
    · have hf0 : isFileGenSite rep.site = false := Bool.eq_false_iff.mpr hf
      obtain ⟨_, heff, _⟩ := hstep.cells.heapAndAtomic
      simp only [CellEffect, hobs] at heff
      obtain ⟨_, _, hseff⟩ := heff
      exact siteEffect_preserves_files_nonFile hseff hf0
  | _ =>
    exact cellStep_preserves_files_other hstep.cells hnotEnv
      (fun rep h => by rw [hobs] at h; cases h)
      (fun b h heq => by rw [hobs] at heq; cases heq)

end Leap.Host.WriteBootstrapPublication


/-! ### 5. Lockstep `BufSink` / `SimpleReplies` publication proof -/

namespace Leap.Host.WriteBootstrapPublication

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.EndStatement Leap.Host.FilePublication

/-- Every `regSite` fine expansion reads neither a file site nor `mutexUnlock .staging`. -/
def isRegGenSite (g : Generated.Site) : Bool :=
  !isFileGenSite g && match g with | .mutexUnlock .staging => false | _ => true

/-- Every `encodeSite` fine expansion reads only `isRegGenSite` plus the four `buf*` sites
(never `fileOpen`, `bufNew`, `bufIntoInner`, `fileSyncAll`, `fsRename`, `removeFile`, or `mutexUnlock .staging`). -/
def isEncodeGenSite (g : Generated.Site) : Bool :=
  isRegGenSite g || match g with
  | .bufWriteAll | .bufSeek | .bufFlush | .bufStreamPosition => true
  | _ => false

private theorem regSite_fineOp_readsWithin {k : PureSite} (hk : regSite k = true) (a : PureSite.Arg k) :
    (Twin.fineOp k a).ReadsWithin (fun g => isRegGenSite g = true) := by
  cases k with
  | vecCapacity vk => cases vk <;> reads_within
  | mapCapacity mk => cases mk <;> reads_within
  | storeSize | claimRange | claimQueueNew | mappedAligned | arcPtrEqImage | idleMutexNew
  | limitsDeclaring | cancelNever | cancelPoll => reads_within
  | arcGetMut ak => cases ak <;> reads_within
  | arcStrongCount ak => cases ak <;> reads_within
  | pagesNew pk => cases pk <;> reads_within
  | pagesGet pk => cases pk <;> reads_within
  | pagesTrim pk => cases pk <;> reads_within
  | pagesShare pk => cases pk <;> reads_within
  | pagesRenewed pk => cases pk <;> reads_within
  | pagesBytes pk => cases pk <;> reads_within
  | pagesIsShared pk => cases pk <;> reads_within
  | _ => simp [regSite, keepsReplyState] at hk

private theorem regSite_keepsOrPages {k : PureSite} (hk : regSite k = true) :
    keepsReplyState k = true ∨ ∃ pk, k = .pagesGet pk := by
  cases k with
  | pagesGet pk => exact Or.inr ⟨pk, rfl⟩
  | bufNew | stagingLockNew | stagingLock | stagingUnlock => simp [regSite] at hk
  | _ => exact Or.inl hk

/-- ABI-polymorphic version of `EnvFilePreservesStaging`: every `.envFile` observation along a
`BoundaryReplay` preserves `paths src` and `inodes iSrc`. -/
inductive EnvFilePreserves {A : ABI} {p : Nat} {code : CodeTable A}
    (ops : PublicOps A p) (atom : AtomicExecution p) (src : List U8) (iSrc : Nat) :
    List (Label A p) → Resources code p → List (Label A p) → Resources code p → Prop where
  | nil (history r) : EnvFilePreserves ops atom src iSrc history r [] r
  | cons {history r l mid steps rEnd}
      (head : BoundaryStep ops atom history r l mid)
      (pres : ∀ e, l.observation = .envFile e →
        mid.cells.files.paths src = r.cells.files.paths src ∧
        mid.cells.files.inodes iSrc = r.cells.files.inodes iSrc)
      (tail : EnvFilePreserves ops atom src iSrc (history ++ [l]) mid steps rEnd) :
      EnvFilePreserves ops atom src iSrc history r (l :: steps) rEnd

theorem EnvFilePreserves.toReplay {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p} {src : List U8} {iSrc : Nat}
    {hist steps : List (Label A p)} {r rEnd : Resources code p}
    (h : EnvFilePreserves ops atom src iSrc hist r steps rEnd) :
    BoundaryReplay ops atom hist r steps rEnd := by
  induction h with
  | nil => exact .nil _ _
  | cons head _ _ ih => exact .cons head ih

theorem EnvFilePreserves.split {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p} {src : List U8} {iSrc : Nat}
    {hist first later : List (Label A p)} {r rEnd : Resources code p}
    (h : EnvFilePreserves ops atom src iSrc hist r (first ++ later) rEnd) :
    ∃ rMid, EnvFilePreserves ops atom src iSrc hist r first rMid ∧
      EnvFilePreserves ops atom src iSrc (hist ++ first) rMid later rEnd := by
  induction first generalizing hist r with
  | nil => exact ⟨r, .nil _ _, by simpa using h⟩
  | cons l ls ih =>
    cases h with
    | cons head pres tail =>
      obtain ⟨rMid, h1, h2⟩ := ih tail
      exact ⟨rMid, .cons head pres h1, by simpa [List.append_assoc] using h2⟩

/-- `RealizedBy` distributes over list append on the coarse cursor. -/
theorem realizedBy_append_split {σ τ : Signature}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {q rest : Cursor τ} {cs₁ cs₂ : Cursor σ}
    (h : RealizedBy op q (cs₁ ++ cs₂) rest) :
    ∃ mid, RealizedBy op q cs₁ mid ∧ RealizedBy op mid cs₂ rest := by
  induction cs₁ generalizing q with
  | nil => exact ⟨q, .nil q, h⟩
  | cons r cs₁ ih =>
    cases h with
    | cons run tail =>
      obtain ⟨mid, h1, h2⟩ := ih tail
      exact ⟨mid, .cons run h1, h2⟩

/-- Every `regSite`-bounded coarse cursor consumes a fine prefix all of whose replies satisfy `isRegGenSite`. -/
theorem realizedBy_regSite_consumed {q rest : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs rest)
    (hreg : AllReplies (fun r => regSite r.site = true) cs) :
    ∃ pre, q = pre ++ rest ∧ AllReplies (fun g => isRegGenSite g.site = true) pre := by
  induction cs generalizing q with
  | nil =>
    cases hreal
    exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons r cs ih =>
    cases hreal with
    | @cons k a v t _ mid _ _ run tail =>
      have hk := hreg ⟨k, a, v, t⟩ List.mem_cons_self
      obtain ⟨pre1, hq1, hpre1⟩ := (regSite_fineOp_readsWithin hk a).eval_consumed run
      obtain ⟨pre2, hmid2, hpre2⟩ := ih tail (fun x hx => hreg x (List.mem_cons_of_mem _ hx))
      refine ⟨pre1 ++ pre2, by rw [hq1, hmid2, List.append_assoc], fun g hg => ?_⟩
      rcases List.mem_append.mp hg with h1 | h2
      · exact hpre1 g h1
      · exact hpre2 g h2

/-- Every `encodeSite`-bounded coarse cursor consumes a fine prefix all of whose replies satisfy `isEncodeGenSite`. -/
theorem realizedBy_encodeSite_consumed {q rest : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs rest)
    (henc : AllReplies (fun r => encodeSite r.site = true) cs) :
    ∃ pre, q = pre ++ rest ∧ AllReplies (fun g => isEncodeGenSite g.site = true) pre := by
  induction cs generalizing q with
  | nil =>
    cases hreal
    exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons r cs ih =>
    cases hreal with
    | @cons k a v t _ mid _ _ run tail =>
      have hk : encodeSite k = true := henc ⟨k, a, v, t⟩ List.mem_cons_self
      obtain ⟨pre2, hmid2, hpre2⟩ := ih tail (fun x hx => henc x (List.mem_cons_of_mem _ hx))
      have hstep : ∃ pre1, q = pre1 ++ mid ∧ AllReplies (fun g => isEncodeGenSite g.site = true) pre1 := by
        by_cases hregk : regSite k = true
        · obtain ⟨pre1, hq1, hpre1⟩ := (regSite_fineOp_readsWithin hregk a).eval_consumed run
          exact ⟨pre1, hq1, fun g hg => by simp [isEncodeGenSite, hpre1 g hg]⟩
        · cases k with
          | bufWriteAll =>
            obtain ⟨t', hq'⟩ := gread_ok run
            exact ⟨[⟨.bufWriteAll, a, v, t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; rfl⟩
          | bufSeek =>
            obtain ⟨t', hq'⟩ := gread_ok run
            exact ⟨[⟨.bufSeek, a, v, t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; rfl⟩
          | bufFlush =>
            obtain ⟨t', hq'⟩ := gread_ok run
            exact ⟨[⟨.bufFlush, a, v, t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; rfl⟩
          | bufStreamPosition =>
            obtain ⟨t', hq'⟩ := gread_ok run
            exact ⟨[⟨.bufStreamPosition, a, v, t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; rfl⟩
          | _ => simp [encodeSite, hregk] at hk
      obtain ⟨pre1, hq1, hpre1⟩ := hstep
      refine ⟨pre1 ++ pre2, by rw [hq1, hmid2, List.append_assoc], fun g hg => ?_⟩
      rcases List.mem_append.mp hg with h1 | h2
      · exact hpre1 g h1
      · exact hpre2 g h2

/-- `cursorFor` distributes over list append. -/
theorem cursorFor_append_eq {A : ABI} {p : Nat} (owner : Activation p) (xs ys : List (Label A p)) :
    cursorFor owner (xs ++ ys) = cursorFor owner xs ++ cursorFor owner ys := by
  simp [cursorFor, List.filterMap_append]

/-- Splitting a list `steps` at a prefix of `cursorFor owner steps`. -/
theorem list_split_cursorFor {A : ABI} {p : Nat} (owner : Activation p)
    {steps : List (Label A p)} {pre post : Cursor Generated.signature}
    (h : cursorFor owner steps = pre ++ post) :
    ∃ s1 s2, steps = s1 ++ s2 ∧ cursorFor owner s1 = pre ∧ cursorFor owner s2 = post := by
  induction steps generalizing pre with
  | nil =>
    simp only [cursorFor, List.filterMap_nil] at h
    cases pre with
    | nil => simp at h; subst h; exact ⟨[], [], rfl, rfl, rfl⟩
    | cons _ _ => simp at h
  | cons l ls ih =>
    simp only [cursorFor, List.filterMap_cons] at h
    cases hd : directReply owner l with
    | none =>
      rw [hd] at h
      obtain ⟨s1, s2, hls, h1, h2⟩ := ih h
      exact ⟨l :: s1, s2, by rw [hls]; rfl, by simp only [cursorFor, List.filterMap_cons, hd]; exact h1, h2⟩
    | some r =>
      rw [hd] at h
      cases pre with
      | nil =>
        exact ⟨[], l :: ls, rfl, rfl, by simp [cursorFor, hd]; exact h⟩
      | cons r0 pre' =>
        simp only [List.cons_append] at h
        obtain ⟨rfl, htail⟩ := List.cons.inj h
        obtain ⟨s1, s2, hls, h1, h2⟩ := ih htail
        exact ⟨l :: s1, s2, by rw [hls]; rfl, by simp only [cursorFor, List.filterMap_cons, hd]; exact congrArg (r :: ·) h1, h2⟩

/-- Splitting a list `steps` at the first label whose `directReply owner` produces the head `r`. -/
theorem list_split_cursorFor_cons {A : ABI} {p : Nat} (owner : Activation p)
    {steps : List (Label A p)} {r : ReplyAt Generated.signature} {post : Cursor Generated.signature}
    (h : cursorFor owner steps = r :: post) :
    ∃ s1 s2, steps = s1 ++ ⟨owner, .returnSite r⟩ :: s2 ∧
      cursorFor owner s1 = [] ∧ cursorFor owner s2 = post := by
  induction steps with
  | nil => simp [cursorFor] at h
  | cons l ls ih =>
    simp only [cursorFor, List.filterMap_cons] at h
    cases hd : directReply owner l with
    | none =>
      rw [hd] at h
      obtain ⟨s1, s2, hls, h1, h2⟩ := ih h
      exact ⟨l :: s1, s2, by rw [hls]; rfl, by simp only [cursorFor, List.filterMap_cons, hd]; exact h1, h2⟩
    | some r0 =>
      rw [hd] at h
      obtain ⟨hrr, htail⟩ := List.cons.inj h
      subst hrr
      have hl_eq : l = ⟨owner, .returnSite r0⟩ := by
        obtain ⟨act, obs⟩ := l
        cases obs with
        | returnSite rep =>
          simp only [directReply] at hd
          by_cases hact : act = owner
          · simp only [hact, ↓reduceIte, Option.some.injEq] at hd
            subst hact; subst hd; rfl
          · simp [hact] at hd
        | _ => simp [directReply] at hd
      exact ⟨[], ls, by rw [hl_eq]; rfl, rfl, htail⟩

/-- Every fine reply in `cursorFor owner steps` satisfies `FineRowOK` along a `BoundaryReplay`. -/
theorem boundaryReplay_cursorFor_fineRowOK {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p}
    (owner : Activation p)
    (hrep : BoundaryReplay ops atom hist r steps rEnd) :
    AllReplies FineRowOK (cursorFor owner steps) := by
  induction hrep with
  | nil => intro _ h; cases h
  | @cons hist s l mid ls fin head tail ih =>
    intro x hx
    rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · cases l with
      | mk act obs =>
      cases obs with
      | returnSite rep =>
        simp only [cursorFor, List.filterMap_cons, List.filterMap_nil, directReply] at h1
        by_cases hact : act = owner
        · simp only [hact, ↓reduceIte, List.mem_singleton] at h1
          subst h1
          obtain ⟨_, ⟨tls, _, hseff⟩, _⟩ := head.cells.heapAndAtomic
          exact siteEffect_fineRowOK hseff
        · simp [hact] at h1
      | _ => simp [cursorFor, directReply] at h1
    · exact ih x h2

/-- `SimpleReplies` distributes over append (structural recursion on `q₁`, since `SimpleReplies` is mutually inductive). -/
theorem simpleReplies_append {closures : PureClosures} {own : Option InputId}
    {s₁ s₂ s₃ : ReplyState} {q₁ q₂ : Cursor pureSignature}
    (h₁ : SimpleReplies closures own s₁ q₁ s₂)
    (h₂ : SimpleReplies closures own s₂ q₂ s₃) :
    SimpleReplies closures own s₁ (q₁ ++ q₂) s₃ :=
  match q₁, h₁ with
  | [], .nil => h₂
  | _ :: _, .cons hok tail => .cons hok (simpleReplies_append tail h₂)

/-- `SimpleReplies` across any `regSite`-bounded coarse cursor leaves the `ReplyState` unchanged. -/
theorem regSite_simpleReplies {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {closures : PureClosures} {own : Option InputId} {owner : Activation p}
    {hist steps later : List (Label A p)} {r rEnd : Resources code p}
    {cs : Cursor pureSignature} {rest : Cursor Generated.signature}
    (hrep : BoundaryReplay ops atom hist r steps rEnd)
    (hreal : RealizedBy Twin.fineOp (cursorFor owner steps ++ rest) cs rest)
    (hreg : AllReplies (fun x => regSite x.site = true) cs)
    (hpages : ∀ {k : PageRecordKind} {arg : PureSite.Arg (.pagesGet k)}
      {reply : PureSite.Reply (.pagesGet k)} {tk : Nat} {pre_op : Cursor Generated.signature}
      {l1 seg l2 : List (Label A p)},
      hist ++ steps ++ later = l1 ++ seg ++ l2 →
      cursorFor owner seg = pre_op →
      (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op = ok (reply, []) →
      ∀ s, ReplyOK closures own s ⟨.pagesGet k, arg, reply, tk⟩ s)
    (s : ReplyState) :
    SimpleReplies closures own s cs s := by
  induction cs generalizing hist r steps with
  | nil => exact .nil
  | cons x cs ih =>
    cases hreal with
    | @cons k a v tk _ mid _ _ run tail =>
      have hk := hreg ⟨k, a, v, tk⟩ List.mem_cons_self
      obtain ⟨pre_op, hq_eq, hrun0⟩ := Body.eval_truncate _ run
      obtain ⟨pre_rest, hmid_eq, _⟩ := realizedBy_regSite_consumed tail (fun y hy => hreg y (List.mem_cons_of_mem _ hy))
      have hcur_eq : cursorFor owner steps = pre_op ++ pre_rest :=
        List.append_cancel_right (by rw [hq_eq, hmid_eq, List.append_assoc])
      obtain ⟨s1, s2, hsteps_eq, hs1_cur, hs2_cur⟩ := list_split_cursorFor owner hcur_eq
      subst hsteps_eq
      obtain ⟨rMid, hrep1, hrep2⟩ := hrep.split
      have hok : ReplyOK closures own s ⟨k, a, v, tk⟩ s := by
        rcases regSite_keepsOrPages hk with hkeep | ⟨pk, rfl⟩
        · have hrows := boundaryReplay_cursorFor_fineRowOK owner hrep1
          rw [hs1_cur] at hrows
          exact fineOp_replyOK_stateless closures own hkeep hrun0 hrows s tk
        · exact hpages (l1 := hist) (seg := s1) (l2 := s2 ++ later)
            (by simp [List.append_assoc]) hs1_cur hrun0 s
      have htail_real : RealizedBy Twin.fineOp (cursorFor owner s2 ++ rest) cs rest := by
        rw [hs2_cur, ← hmid_eq]; exact tail
      exact .cons hok (ih hrep2 htail_real (fun y hy => hreg y (List.mem_cons_of_mem _ hy))
        (fun hlog hseg hrun s0 => hpages (by simpa [List.append_assoc] using hlog) hseg hrun s0))

/-- Backwards monotonicity of `unwinding = false`. -/
theorem not_unwinding_backward_step {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p} {l : Label A p}
    {owner : Activation p}
    (hlt : owner.ticket.serial < r.nextTicket)
    (hstep : BoundaryStep ops atom hist r l r')
    (hafter : ∃ fr' ∈ r'.stack owner.lane, fr'.activation = owner ∧ fr'.unwinding = false) :
    ∃ fr ∈ r.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false := by
  obtain ⟨fr', hfr', hact', hu'⟩ := hafter
  by_cases hl : l.activation.lane = owner.lane
  · have hcur := hstep.stack.current
    dsimp only [Resources.activations] at hcur
    rw [hl] at hcur
    generalize hst_eq : r.stack owner.lane = st at hcur
    generalize hst'_eq : r'.stack owner.lane = st' at hcur
    generalize hbr_eq : l.bracket = br at hcur
    generalize hn_eq : r.nextTicket = n at hcur
    generalize hn'_eq : r'.nextTicket = n' at hcur
    rw [hst'_eq] at hfr'
    cases hcur with
    | other | callerDrop | pushScope _ | onceLockInit _ =>
      exact ⟨fr', hst_eq.symm ▸ hfr', hact', hu'⟩
    | enter hfresh | enterThread hfresh =>
      simp only [List.mem_singleton] at hfr'; subst hfr'
      simp only [Saved.start] at hact'
      rw [← hact', hfresh, ← hn_eq] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    | leave _ | leaveUnwoundABI | leaveThread _ | leaveUnwoundThread =>
      cases hfr'
    | @beginSite ancestor e f g t k a drops stack _ hfresh _ =>
      rcases List.mem_cons.mp hfr' with rfl | hrest
      · simp only [Saved.start] at hact'
        have hser : owner.ticket.serial = t.serial := by rw [← hact']
        rw [hser, hfresh, ← hn_eq] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · rcases List.mem_cons.mp hrest with rfl | htail
        · exact ⟨⟨l.activation, ancestor, e, f, false, drops⟩, List.mem_cons_self, hact', rfl⟩
        · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ htail, hact', hu'⟩
    | @returnSite ancestor e f g t k a v child pdrops pdrops' stack _ _ _ _ _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · exact ⟨⟨l.activation, ancestor, e, .waiting f t.serial, false, pdrops⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, hact', rfl⟩
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail), hact', hu'⟩
    | @returnCatchErr ancestor e f g t k a v child cu pdrops stack _ _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · exact ⟨⟨l.activation, ancestor, e, .waiting f t.serial, false, pdrops⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, hact', rfl⟩
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail), hact', hu'⟩
    | @returnOnceLockGetOrInit ancestor e f g t k lv c fn v child pdrops stack _ _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · exact ⟨⟨l.activation, ancestor, e, .waiting f t.serial, false, pdrops⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, hact', rfl⟩
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail), hact', hu'⟩
    | @draw t a answer f g drops stack _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · exact ⟨⟨⟨l.activation.lane, t⟩, some l.activation, .site DrawSite a, f, false, drops⟩,
          List.mem_cons_self, hact', rfl⟩
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ htail, hact', hu'⟩
    | @dropBuffer ancestor e f u b h drops drops' stack _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · exact ⟨⟨l.activation, ancestor, e, f, u, drops⟩, List.mem_cons_self, hact', hu'⟩
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ htail, hact', hu'⟩
    | @beginStagedDrop ancestor e f u t path drops stack _ hfresh _ _ =>
      rcases List.mem_cons.mp hfr' with rfl | hrest
      · simp only [Saved.start] at hact'
        have hser : owner.ticket.serial = t.serial := by rw [← hact']
        rw [hser, hfresh, ← hn_eq] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · rcases List.mem_cons.mp hrest with rfl | htail
        · cases hu'
        · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ htail, hact', hu'⟩
    | @endStagedDrop ancestor e f t path child pdrops pdrops' stack _ _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · cases hu'
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail), hact', hu'⟩
    | @unwindMutex ancestor e f u m cellId drops drops' stack _ _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · cases hu'
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ htail, hact', hu'⟩
    | @leaveUnwoundSite ancestor e f t k a child uChild pdrops stack _ =>
      rcases List.mem_cons.mp hfr' with rfl | htail
      · cases hu'
      · exact ⟨fr', hst_eq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail), hact', hu'⟩
  · have hoth : r'.stack owner.lane = r.stack owner.lane := hstep.stack.otherLanes owner.lane (Ne.symm hl)
    rw [hoth] at hfr'
    exact ⟨fr', hfr', hact', hu'⟩

theorem not_unwinding_backward_replay {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p}
    {owner : Activation p}
    (hlt : owner.ticket.serial < r.nextTicket)
    (hrep : BoundaryReplay ops atom hist r steps rEnd)
    (hafter : ∃ fr' ∈ rEnd.stack owner.lane, fr'.activation = owner ∧ fr'.unwinding = false) :
    ∃ fr ∈ r.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false := by
  induction hrep with
  | nil => exact hafter
  | @cons hist s l mid ls fin head tail ih =>
    have hmono : s.nextTicket ≤ mid.nextTicket := head.stack.current.monotone
    exact not_unwinding_backward_step hlt head (ih (Nat.lt_of_lt_of_le hlt hmono) hafter)

/-- Distinct activations in a `StackHistory`: at most one frame has `fr.activation = owner`. -/
theorem stackHistory_unique_activation {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {lane : ResourceId p .lane} {n : Nat} {stack : List (Saved code p)}
    (hs : StackHistory hist lane n stack) {fr₁ fr₂ : Saved code p}
    (h1 : fr₁ ∈ stack) (h2 : fr₂ ∈ stack) (heq : fr₁.activation = fr₂.activation) :
    fr₁ = fr₂ := by
  induction hs with
  | nil => cases h1
  | @cons n top tail onLane issued prefixRun older ih =>
    rcases List.mem_cons.mp h1 with rfl | h1t <;> rcases List.mem_cons.mp h2 with rfl | h2t
    · rfl
    · exact absurd heq.symm (stackHistory_head_ne_tail (.cons onLane issued prefixRun older) h2t)
    · exact absurd heq (stackHistory_head_ne_tail (.cons onLane issued prefixRun older) h1t)
    · exact ih h1t h2t

/-- Therefore, `∃ fr ∈ r.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false` gives
`∀ fr ∈ r.stack owner.lane, fr.activation = owner → fr.unwinding = false`. -/
theorem stackHistory_all_not_unwinding {A : ABI} {p : Nat} {code : CodeTable A}
    {hist : List (Label A p)} {r : Resources code p} {owner : Activation p}
    (hhist : ActivationHistory hist r.activations)
    (hex : ∃ fr ∈ r.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false) :
    ∀ fr ∈ r.stack owner.lane, fr.activation = owner → fr.unwinding = false := by
  obtain ⟨fr0, hfr0, hact0, hu0⟩ := hex
  intro fr hfr hact
  have heq := stackHistory_unique_activation (hhist.frames owner.lane) hfr hfr0 (hact.trans hact0.symm)
  rw [heq]; exact hu0

/-- `flushAll` keeps `nextBuffer`, all other handles, the flushed handle's inode, and all other buffers. -/
theorem FileState.flushAll_fields {fs mid : FileState} {b h : Nat} {pend0 : List U8} {fh0 : FileHandle}
    (hbuf0 : fs.buffers b = some (h, pend0))
    (hh0 : fs.handles h = some fh0)
    (hfa : FileState.flushAll fs mid b) :
    mid.nextBuffer = fs.nextBuffer ∧
    (∀ j, j ≠ h → mid.handles j = fs.handles j) ∧
    (∃ fh', mid.handles h = some fh' ∧ fh'.inode = fh0.inode) ∧
    (∀ c, c ≠ b → mid.buffers c = fs.buffers c) := by
  obtain ⟨h1, pend1, hb1, h2, pend2, mid1, hb2, _, hw0, rfl⟩ := hfa
  rw [hbuf0] at hb1 hb2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
  obtain ⟨fh1, content1, hh1, hc1, hw1⟩ := hw0
  rw [hh0] at hh1; cases hh1
  split at hw1
  · subst hw1
    refine ⟨rfl, fun _ _ => rfl, ⟨fh0, hh0, rfl⟩, fun c hc => by simp [hc]⟩
  · cases hw1
    refine ⟨rfl, fun j hj => by simp [hj], ⟨{ fh0 with pos := (if fh0.append then content1.length else fh0.pos) + (List.take pend0.length pend0).length }, by simp, rfl⟩, fun c hc => by simp [hc]⟩

/-- `flushPrefix` keeps `nextBuffer`, all other handles, the flushed handle's inode, and all other buffers. -/
theorem FileState.flushPrefix_fields {fs mid : FileState} {b k h : Nat} {pend0 : List U8} {fh0 : FileHandle}
    (hbuf0 : fs.buffers b = some (h, pend0))
    (hh0 : fs.handles h = some fh0)
    (hfp : FileState.flushPrefix fs mid b k) :
    mid.nextBuffer = fs.nextBuffer ∧
    (∀ j, j ≠ h → mid.handles j = fs.handles j) ∧
    (∃ fh', mid.handles h = some fh' ∧ fh'.inode = fh0.inode) ∧
    (∀ c, c ≠ b → mid.buffers c = fs.buffers c) := by
  obtain ⟨h2, pend2, mid1, hb2, _, hw0, rfl⟩ := hfp
  rw [hbuf0] at hb2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
  obtain ⟨fh1, content1, hh1, hc1, hw1⟩ := hw0
  rw [hh0] at hh1; cases hh1
  split at hw1
  · subst hw1
    refine ⟨rfl, fun _ _ => rfl, ⟨fh0, hh0, rfl⟩, fun c hc => by simp [hc]⟩
  · cases hw1
    refine ⟨rfl, fun j hj => by simp [hj], ⟨{ fh0 with pos := (if fh0.append then content1.length else fh0.pos) + (List.take k pend0).length }, by simp, rfl⟩, fun c hc => by simp [hc]⟩

/-- Whether a `Generated` reply is an error on one of the five `BufWriter` sites. -/
def isGenBufErr : ReplyAt Generated.signature → Bool
  | ⟨.bufWriteAll, _, (.Err _, _), _⟩ => true
  | ⟨.bufFlush, _, (.Err _, _), _⟩ => true
  | ⟨.bufSeek, _, (.Err _, _), _⟩ => true
  | ⟨.bufStreamPosition, _, (.Err _, _), _⟩ => true
  | ⟨.bufIntoInner, _, .Err _, _⟩ => true
  | _ => false

/-- Monotonicity of `nextBuffer` and permanence of a freed buffer slot (`b < nextBuffer ∧ buffers b = none`)
across any non-`isGenBufErr` file effect. -/
theorem fileEffect_buffer_none_preserved {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {tk : Nat}
    {fs fs' : FileState} {b : Nat}
    (heff : FileEffect k a v fs fs') (hnoErr : isGenBufErr ⟨k, a, v, tk⟩ = false)
    (hlt : b < fs.nextBuffer) (hnone : fs.buffers b = none) :
    b < fs'.nextBuffer ∧ fs'.buffers b = none := by
  have hwrite_nb : ∀ {m1 m2 h data}, FileState.write m1 m2 h data → m2.nextBuffer = m1.nextBuffer := by
    intro m1 m2 h data hw
    obtain ⟨_, _, _, _, hw1⟩ := hw
    split at hw1
    · subst hw1; rfl
    · cases hw1; rfl
  have hfp_pres : ∀ {m1 m2 b0 kk}, FileState.flushPrefix m1 m2 b0 kk →
      b < m1.nextBuffer → m1.buffers b = none → b < m2.nextBuffer ∧ m2.buffers b = none := by
    intro m1 m2 b0 kk hfp hlt1 hnone1
    obtain ⟨h0, p0, mid1, hb0, _, hw0, rfl⟩ := hfp
    have hne : b ≠ b0 := fun heq => by rw [heq, hb0] at hnone1; cases hnone1
    exact ⟨by rw [hwrite_nb hw0]; exact hlt1, by simp [hne, hnone1]⟩
  have hfa_pres : ∀ {m1 m2 b0}, FileState.flushAll m1 m2 b0 →
      b < m1.nextBuffer → m1.buffers b = none → b < m2.nextBuffer ∧ m2.buffers b = none := by
    intro m1 m2 b0 hfa hlt1 hnone1
    obtain ⟨_, _, _, hfp⟩ := hfa
    exact hfp_pres hfp hlt1 hnone1
  cases k with
  | processId => rw [heff]; exact ⟨hlt, hnone⟩
  | fileOpen =>
    cases v with
    | Ok _ => obtain ⟨_, _, _, _, _, rfl⟩ := heff; exact ⟨hlt, hnone⟩
    | Err _ => rw [heff]; exact ⟨hlt, hnone⟩
  | fileSyncAll =>
    cases v with
    | Ok _ => rw [heff]; exact ⟨hlt, hnone⟩
    | Err _ =>
      obtain ⟨hagr, _⟩ := heff
      exact ⟨by rw [hagr.2.2.2.2.2.2]; exact hlt, by rw [hagr.2.2.2.1 b (by simp)]; exact hnone⟩
  | fsRename =>
    cases v with
    | Ok _ =>
      obtain ⟨_, _, hfe⟩ := heff
      split at hfe <;> subst hfe <;> exact ⟨hlt, hnone⟩
    | Err _ =>
      have hagr := heff
      exact ⟨by rw [hagr.2.2.2.2.2.2]; exact hlt, by rw [hagr.2.2.2.1 b (by simp)]; exact hnone⟩
  | removeFile =>
    cases v with
    | Ok _ => obtain ⟨_, rfl⟩ := heff; exact ⟨hlt, hnone⟩
    | Err _ => rw [heff]; exact ⟨hlt, hnone⟩
  | bufNew =>
    obtain ⟨_, _, rfl⟩ := heff
    exact ⟨Nat.lt_succ_of_lt hlt, by simp [Nat.ne_of_lt hlt, hnone]⟩
  | bufWriteAll =>
    obtain ⟨w, data⟩ := a; obtain ⟨res, _⟩ := v
    cases res with
    | Ok _ =>
      obtain ⟨_, _, _, mid, kk, hwb, rfl, hfp⟩ := heff
      have hne : b ≠ w.buffer := fun heq => by rw [heq, hwb] at hnone; cases hnone
      exact hfp_pres hfp hlt (by simp [hne, hnone])
    | Err _ => cases hnoErr
  | bufFlush =>
    obtain ⟨res, _⟩ := v
    cases res with
    | Ok _ => exact hfa_pres heff.2 hlt hnone
    | Err _ => cases hnoErr
  | bufSeek =>
    obtain ⟨w, _⟩ := a; obtain ⟨res, _⟩ := v
    cases res with
    | Ok _ =>
      obtain ⟨_, mid, _, _, _, hfa, _, _, _, _, rfl⟩ := heff
      obtain ⟨h1, h2⟩ := hfa_pres hfa hlt hnone
      exact ⟨h1, h2⟩
    | Err _ => cases hnoErr
  | bufStreamPosition =>
    obtain ⟨res, _⟩ := v
    cases res with
    | Ok _ => obtain ⟨_, rfl, _⟩ := heff; exact ⟨hlt, hnone⟩
    | Err _ => cases hnoErr
  | bufIntoInner =>
    cases v with
    | Ok _ =>
      obtain ⟨_, mid, hfa, rfl⟩ := heff
      obtain ⟨hlt1, hnone1⟩ := hfa_pres hfa hlt hnone
      refine ⟨hlt1, ?_⟩
      dsimp only
      split <;> [rfl; exact hnone1]
    | Err _ => cases hnoErr
  | _ => exact False.elim heff

theorem cellStep_buffer_none_preserved {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos : Nat} {s t : CellState p} {l : Label A p} {b : Nat}
    (hc : CellStep atom pos s l t)
    (hnoErr : ∀ rep, l.observation = .returnSite rep → isGenBufErr rep = false)
    (hlt : b < s.files.nextBuffer) (hnone : s.files.buffers b = none) :
    b < t.files.nextBuffer ∧ t.files.buffers b = none := by
  by_cases henv : ∃ e, l.observation = .envFile e
  · obtain ⟨e, hobs⟩ := henv
    obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
    simp only [CellEffect, hobs] at heff
    obtain ⟨files', hrow, ht, _⟩ := heff
    have hfeq : t.files = files' := congrArg (fun c : CellState p => c.files) ht
    obtain ⟨_, hb⟩ := FileEnvRow.preserves_handles_buffers hrow
    have hnb : files'.nextBuffer = s.files.nextBuffer := by
      obtain ⟨heff_e, _⟩ := hrow
      cases e with
      | write i pos data =>
        obtain ⟨_, _, hfe⟩ := heff_e
        split at hfe <;> subst hfe <;> rfl
      | replace i content => obtain ⟨_, rfl⟩ := heff_e; rfl
      | create path content => obtain ⟨_, rfl⟩ := heff_e; rfl
      | unlink path => obtain ⟨_, rfl⟩ := heff_e; rfl
      | rebind path i => obtain ⟨_, rfl⟩ := heff_e; rfl
    rw [hfeq, hnb, hb]; exact ⟨hlt, hnone⟩
  · by_cases hret : ∃ rep, l.observation = .returnSite rep
    · obtain ⟨rep, hobs⟩ := hret
      have hne := hnoErr rep hobs
      by_cases hf : isFileGenSite rep.site = true
      · obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, hseff⟩ := heff
        obtain ⟨site, arg, val, tk⟩ := rep
        dsimp only at hf hseff hne
        cases site with
        | fileOpen | fileSyncAll | bufNew | bufWriteAll | bufStreamPosition | bufSeek
        | bufFlush | bufIntoInner | fsRename | removeFile =>
          obtain ⟨fs', ⟨hfeff, _⟩, ht, _⟩ := hseff
          have hfeq : t.files = fs' := congrArg (fun c : CellState p => c.files) ht
          rw [hfeq]; exact fileEffect_buffer_none_preserved hfeff hne hlt hnone
        | _ => cases hf
      · have hf0 : isFileGenSite rep.site = false := Bool.eq_false_iff.mpr hf
        obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, hseff⟩ := heff
        have hfeq := siteEffect_preserves_files_nonFile hseff hf0
        rw [hfeq]; exact ⟨hlt, hnone⟩
    · by_cases hdb : ∃ b0 h0, l.observation = .dropBuffer b0 h0
      · obtain ⟨b0, h0, hobs⟩ := hdb
        obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, fs', hdrop, _, ht, _⟩ := heff
        have hfeq : t.files = fs' := congrArg (fun c : CellState p => c.files) ht
        rw [hfeq]
        obtain ⟨pend0, fh0, mid, hwb, hh0, hmid, rfl⟩ := hdrop
        by_cases hbb : b = b0
        · subst hbb
          rcases hmid with hfa | ⟨hagr, _⟩
          · obtain ⟨hnb, _, _, _⟩ := FileState.flushAll_fields hwb hh0 hfa
            exact ⟨by rw [hnb]; exact hlt, by simp⟩
          · exact ⟨by rw [hagr.2.2.2.2.2.2]; exact hlt, by simp⟩
        · rcases hmid with hfa | ⟨hagr, _⟩
          · obtain ⟨hnb, _, _, hbo⟩ := FileState.flushAll_fields hwb hh0 hfa
            exact ⟨by rw [hnb]; exact hlt, by simp [hbb, hbo b hbb, hnone]⟩
          · exact ⟨by rw [hagr.2.2.2.2.2.2]; exact hlt, by simp [hbb, hagr.2.2.2.1 b (by simp [hbb]), hnone]⟩
      · have hfeq := cellStep_preserves_files_other hc (fun e h => henv ⟨e, h⟩) (fun r h => hret ⟨r, h⟩) (fun b0 h0 h => hdb ⟨b0, h0, h⟩)
        rw [hfeq]; exact ⟨hlt, hnone⟩

/-- `nextTicket` never decreases along a `BoundaryReplay`. -/
theorem boundaryReplay_nextTicket_le {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p}
    (hrep : BoundaryReplay ops atom hist r steps rEnd) :
    r.nextTicket ≤ rEnd.nextTicket := by
  induction hrep with
  | nil => exact Nat.le_refl _
  | cons head _ ih => exact Nat.le_trans head.stack.current.monotone ih

/-- If `y1` satisfies `P` and neither `xs2` nor `zs2` contains any element satisfying `P`, then
`xs1 ++ y1 :: zs1 = xs2 ++ y2 :: zs2` forces `xs1 = xs2 ∧ y1 = y2 ∧ zs1 = zs2`. -/
theorem list_unique_split_rhs {α : Type*} {P : α → Prop} {xs1 xs2 zs1 zs2 : List α} {y1 y2 : α}
    (h : xs1 ++ y1 :: zs1 = xs2 ++ y2 :: zs2)
    (hy1 : P y1) (hxs2 : ∀ x ∈ xs2, ¬ P x) (hzs2 : ∀ z ∈ zs2, ¬ P z) :
    xs1 = xs2 ∧ y1 = y2 ∧ zs1 = zs2 := by
  induction xs1 generalizing xs2 with
  | nil =>
    cases xs2 with
    | nil => cases h; exact ⟨rfl, rfl, rfl⟩
    | cons a as0 =>
      simp only [List.nil_append, List.cons_append] at h
      obtain ⟨rfl, _⟩ := List.cons.inj h
      exact absurd hy1 (hxs2 _ List.mem_cons_self)
  | cons a as0 ih =>
    cases xs2 with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h
      obtain ⟨_, htail⟩ := List.cons.inj h
      have hmem : y1 ∈ zs2 := by rw [← htail]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd hy1 (hzs2 y1 hmem)
    | cons b bs =>
      simp only [List.cons_append] at h
      obtain ⟨rfl, htail⟩ := List.cons.inj h
      obtain ⟨rfl, rfl, rfl⟩ := ih htail (fun x hx => hxs2 x (List.mem_cons_of_mem _ hx))
      exact ⟨rfl, rfl, rfl⟩

/-- Preserving ownership of the `.staging` mutex across any `BoundaryStep` where `owner` neither unlocks it nor unwinds. -/
theorem stagingMutex_held_step {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p} {l : Label A p} {owner : Activation p}
    (hinv : StagingInv code hist r)
    (hheld : ∃ pois last, r.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois, last⟩)
    (hstep : BoundaryStep ops atom hist r l r')
    (hnotUnw' : ∀ fr ∈ r'.stack owner.lane, fr.activation = owner → fr.unwinding = false)
    (hnoUnlockOwner : ∀ rep, l = ⟨owner, .returnSite rep⟩ → rep.site ≠ .mutexUnlock .staging) :
    ∃ pois' last', r'.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois', last'⟩ := by
  obtain ⟨pois, last, hheld⟩ := hheld
  by_cases hret : ∃ rep, l.observation = .returnSite rep
  · obtain ⟨rep, hobs⟩ := hret
    obtain ⟨_, heff, _⟩ := hstep.cells.heapAndAtomic
    simp only [CellEffect, hobs] at heff
    obtain ⟨tls, _, hseff⟩ := heff
    by_cases hkNew : rep.site = .mutexNew .staging
    · obtain ⟨site, arg, val, tk⟩ := rep; dsimp only at hkNew; subst hkNew
      obtain ⟨_, ht, _⟩ := hseff
      refine ⟨pois, last, ?_⟩
      rw [congrArg CellState.stdMutexes ht]; dsimp only
      simp [hheld]
    · by_cases hkLock : rep.site = .mutexLock .staging
      · exfalso
        obtain ⟨site, arg, val, tk⟩ := rep; dsimp only at hkLock; subst hkLock
        obtain ⟨cell, _, _, _, hc, hacq, _, _, _⟩ := hseff
        have hcz := hinv.onlyZero arg.cell cell hc; rw [hcz, hheld] at hc; cases hc
        simp [Mutex.acquire] at hacq
      · by_cases hkUnl : rep.site = .mutexUnlock .staging
        · exfalso
          by_cases hact : l.activation = owner
          · exact hnoUnlockOwner rep (by cases l; dsimp only at hobs hact; subst hobs hact; rfl) hkUnl
          · obtain ⟨site, arg, val, tk⟩ := rep; dsimp only at hkUnl; subst hkUnl
            obtain ⟨cell, _, hc, hrel, _, _⟩ := hseff
            have hcz := hinv.onlyZero arg.cell cell hc; rw [hcz, hheld] at hc; cases hc
            simp only [Mutex.release, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hrel
            obtain ⟨_, hgd, _⟩ := hrel
            have heq : actKey owner = actKey l.activation := by by_contra hne; simp [hne] at hgd
            exact hact (actKey_inj heq).symm
        · have hmx := siteEffect_preserves_staging_mutex hseff hkNew hkLock hkUnl
          exact ⟨pois, last, by rw [hmx, hheld]⟩
  · by_cases hunw : ∃ c val, l.observation = .unwindMutex .staging c val
    · exfalso
      obtain ⟨c, val, hobs⟩ := hunw
      obtain ⟨_, heff, _⟩ := hstep.cells.heapAndAtomic
      simp only [CellEffect, hobs] at heff
      obtain ⟨_, _, cell, _, hc, hrel, _, _⟩ := heff
      have hcz := hinv.onlyZero c cell hc; rw [hcz, hheld] at hc; cases hc
      simp only [Mutex.release, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hrel
      obtain ⟨_, hgd, _⟩ := hrel
      have heq : actKey owner = actKey l.activation := by by_contra hne; simp [hne] at hgd
      have hact : l.activation = owner := (actKey_inj heq).symm
      have hcur := hstep.stack.current
      have hbr : l.bracket = some (.unwindMutex .staging c) := by simp [Label.bracket, hobs]
      rw [hbr] at hcur
      dsimp only [Resources.activations] at hcur
      rw [hact] at hcur
      generalize hst_eq : r.stack owner.lane = st at hcur
      generalize hst'_eq : r'.stack owner.lane = st' at hcur
      generalize hn_eq : r.nextTicket = n at hcur
      generalize hn'_eq : r'.nextTicket = n' at hcur
      cases hcur with
      | unwindMutex _ _ =>
        have hf := hnotUnw' _ (hst'_eq.symm ▸ List.mem_cons_self) rfl
        cases hf
    · have hmx := cellStep_preserves_staging_mutex hstep.cells (fun rep h => hret ⟨rep, h⟩) (fun c v h => hunw ⟨c, v, h⟩)
      exact ⟨pois, last, by rw [hmx, hheld]⟩

/-- Preserving `.staging` mutex ownership across a `BoundaryReplay` segment. -/
theorem stagingMutex_held_replay {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p} {owner : Activation p}
    (hdisc : FileDisciplinedCode code)
    (hinv : StagingInv code hist r)
    (hheld : ∃ pois last, r.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois, last⟩)
    (hrep : BoundaryReplay ops atom hist r steps rEnd)
    (hlt : owner.ticket.serial < r.nextTicket)
    (hafter : ∃ fr ∈ rEnd.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false)
    (hnoUnlock : ∀ g ∈ cursorFor owner steps, g.site ≠ .mutexUnlock .staging) :
    ∃ pois' last', rEnd.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois', last'⟩ := by
  induction hrep with
  | nil => exact hheld
  | @cons hist s l mid ls fin head tail ih =>
    have hinv_mid := hinv.step hdisc head
    have hlt_mid : owner.ticket.serial < mid.nextTicket := Nat.lt_of_lt_of_le hlt head.stack.current.monotone
    have hex_mid := not_unwinding_backward_replay hlt_mid tail hafter
    have hnotUnw' := stackHistory_all_not_unwinding hinv_mid.actHist hex_mid
    have hheld_mid := stagingMutex_held_step hinv hheld head hnotUnw' (fun rep hl =>
      hnoUnlock rep (by
        rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]
        exact List.mem_append_left _ (by simp [cursorFor, directReply, hl])))
    exact ih hinv_mid hheld_mid hlt_mid hafter (fun g hg =>
      hnoUnlock g (by
        rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]
        exact List.mem_append_right _ hg))

theorem boundaryReplay_buffer_none_preserved {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p} {owner : Activation p} {b : Nat}
    (hdisc : FileDisciplinedCode code)
    (hinv : StagingInv code hist r)
    (hheld : ∃ pois last, r.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois, last⟩)
    (hrep : BoundaryReplay ops atom hist r steps rEnd)
    (hlt_act : owner.ticket.serial < r.nextTicket)
    (hafter : ∃ fr ∈ rEnd.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false)
    (hnoUnlock : ∀ g ∈ cursorFor owner steps, g.site ≠ .mutexUnlock .staging)
    (hnoOwnerErr : ∀ g ∈ cursorFor owner steps, isGenBufErr g = false)
    (hlt : b < r.cells.files.nextBuffer) (hnone : r.cells.files.buffers b = none) :
    b < rEnd.cells.files.nextBuffer ∧ rEnd.cells.files.buffers b = none := by
  induction hrep with
  | nil => exact ⟨hlt, hnone⟩
  | @cons hist s l mid ls fin head tail ih =>
    have hinv_mid := hinv.step hdisc head
    have hlt_mid : owner.ticket.serial < mid.nextTicket := Nat.lt_of_lt_of_le hlt_act head.stack.current.monotone
    have hex_mid := not_unwinding_backward_replay hlt_mid tail hafter
    have hex_s := not_unwinding_backward_step hlt_act head hex_mid
    have hnotUnw := stackHistory_all_not_unwinding hinv.actHist hex_s
    have hnotUnw' := stackHistory_all_not_unwinding hinv_mid.actHist hex_mid
    have hheld_mid := stagingMutex_held_step hinv hheld head hnotUnw' (fun rep hl =>
      hnoUnlock rep (by rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]; exact List.mem_append_left _ (by simp [cursorFor, directReply, hl])))
    have hstep_pres : b < mid.cells.files.nextBuffer ∧ mid.cells.files.buffers b = none := by
      by_cases hact : l.activation = owner
      · exact cellStep_buffer_none_preserved head.cells (fun rep hobs =>
          hnoOwnerErr rep (by
            rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]
            exact List.mem_append_left _ (by simp [cursorFor, directReply, hobs, hact]))) hlt hnone
      · by_cases henv : ∃ e, l.observation = .envFile e
        · exact cellStep_buffer_none_preserved head.cells (fun rep hobs => by obtain ⟨e, he⟩ := henv; rw [he] at hobs; cases hobs) hlt hnone
        · obtain ⟨pois, last, hh0⟩ := hheld
          have hfeq := hinv.other_no_file hdisc head hh0 hnotUnw hact (fun e he => henv ⟨e, he⟩)
          rw [hfeq]; exact ⟨hlt, hnone⟩
    exact ih hinv_mid hheld_mid hlt_mid hafter
      (fun g hg => hnoUnlock g (by rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]; exact List.mem_append_right _ hg))
      (fun g hg => hnoOwnerErr g (by rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]; exact List.mem_append_right _ hg))
      hstep_pres.1 hstep_pres.2

theorem isFileGenSite_false_not_bufErr {g : ReplyAt Generated.signature}
    (h : isFileGenSite g.site = false) : isGenBufErr g = false := by
  obtain ⟨s, a, v, t⟩ := g
  cases s <;> first | rfl | cases h

/-- Every `encodeSite` + `!isBufErr` coarse cursor produces a fine prefix with `isGenBufErr = false` and no `.mutexUnlock .staging`. -/
theorem realizedBy_encodeSite_noBufErr {q rest : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs rest)
    (henc : AllReplies (fun r => encodeSite r.site = true) cs)
    (hnobuf : AllReplies (fun r => !isBufErr r) cs) :
    ∃ pre, q = pre ++ rest ∧ AllReplies (fun g => isGenBufErr g = false ∧ g.site ≠ .mutexUnlock .staging) pre := by
  induction cs generalizing q with
  | nil =>
    cases hreal
    exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons r cs ih =>
    cases hreal with
    | @cons k a v t _ mid _ _ run tail =>
      have hk : encodeSite k = true := henc ⟨k, a, v, t⟩ List.mem_cons_self
      have hnb : !isBufErr ⟨k, a, v, t⟩ = true := hnobuf ⟨k, a, v, t⟩ List.mem_cons_self
      obtain ⟨pre2, hmid2, hpre2⟩ := ih tail
        (fun x hx => henc x (List.mem_cons_of_mem _ hx))
        (fun x hx => hnobuf x (List.mem_cons_of_mem _ hx))
      have hstep : ∃ pre1, q = pre1 ++ mid ∧ AllReplies (fun g => isGenBufErr g = false ∧ g.site ≠ .mutexUnlock .staging) pre1 := by
        by_cases hregk : regSite k = true
        · obtain ⟨pre1, hq1, hpre1⟩ := (regSite_fineOp_readsWithin hregk a).eval_consumed run
          refine ⟨pre1, hq1, fun g hg => ?_⟩
          have hrg := hpre1 g hg
          simp only [isRegGenSite, Bool.and_eq_true, Bool.not_eq_true'] at hrg
          exact ⟨isFileGenSite_false_not_bufErr hrg.1, fun hmu => by rw [hmu] at hrg; simp at hrg⟩
        · cases k with
          | bufWriteAll =>
            obtain ⟨res, w'⟩ := v; cases res with
            | Err _ => simp [isBufErr] at hnb
            | Ok u =>
              obtain ⟨t', hq'⟩ := gread_ok run
              exact ⟨[⟨.bufWriteAll, a, (.Ok u, w'), t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, fun h => by cases h⟩⟩
          | bufSeek =>
            obtain ⟨res, w'⟩ := v; cases res with
            | Err _ => simp [isBufErr] at hnb
            | Ok pos =>
              obtain ⟨t', hq'⟩ := gread_ok run
              exact ⟨[⟨.bufSeek, a, (.Ok pos, w'), t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, fun h => by cases h⟩⟩
          | bufFlush =>
            obtain ⟨res, w'⟩ := v; cases res with
            | Err _ => simp [isBufErr] at hnb
            | Ok u =>
              obtain ⟨t', hq'⟩ := gread_ok run
              exact ⟨[⟨.bufFlush, a, (.Ok u, w'), t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, fun h => by cases h⟩⟩
          | bufStreamPosition =>
            obtain ⟨res, w'⟩ := v; cases res with
            | Err _ => simp [isBufErr] at hnb
            | Ok pos =>
              obtain ⟨t', hq'⟩ := gread_ok run
              exact ⟨[⟨.bufStreamPosition, a, (.Ok pos, w'), t'⟩], hq', fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, fun h => by cases h⟩⟩
          | _ => simp [encodeSite, hregk] at hk
      obtain ⟨pre1, hq1, hpre1⟩ := hstep
      refine ⟨pre1 ++ pre2, by rw [hq1, hmid2, List.append_assoc], fun g hg => ?_⟩
      rcases List.mem_append.mp hg with h1 | h2
      · exact hpre1 g h1
      · exact hpre2 g h2

/-- Invariant maintained across the staging window `mid` (`activeBuf = none` before `bufNew` and after `bufIntoInner`,
`some bw.buffer` during `encode`). -/
structure StagingWindowState {A : ABI} {p : Nat} (code : CodeTable A)
    (hist : List (Label A p)) (r : Resources code p)
    (owner : Activation p) (src : List U8) (iSrc hFile : Nat) (activeBuf : Option Nat) : Prop where
  inv : StagingInv code hist r
  held : ∃ pois last, r.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois, last⟩
  pathSrc : r.cells.files.paths src = some iSrc
  uniqInode : ∀ h' fh', h' ≠ hFile → r.cells.files.handles h' = some fh' → fh'.inode ≠ iSrc
  uniqBuf : ∀ b pend, r.cells.files.buffers b = some (hFile, pend) → some b = activeBuf

/-- Any step `l` in `mid` where `owner` executes neither a file site nor `dropBuffer _ hFile`,
preserves `StagingWindowState`, `handles hFile`, `inodes iSrc`, and buffer slots on `hFile`. -/
theorem stagingWindow_step_nonBuf {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p} {l : Label A p}
    {owner : Activation p} {src : List U8} {iSrc hFile : Nat} {activeBuf : Option Nat}
    (hdisc : FileDisciplinedCode code)
    (hw : StagingWindowState code hist r owner src iSrc hFile activeBuf)
    (hstep : BoundaryStep ops atom hist r l r')
    (henv : ∀ e, l.observation = .envFile e →
      r'.cells.files.paths src = r.cells.files.paths src ∧
      r'.cells.files.inodes iSrc = r.cells.files.inodes iSrc)
    (hnotUnw : ∀ fr ∈ r.stack owner.lane, fr.activation = owner → fr.unwinding = false)
    (hnotUnw' : ∀ fr ∈ r'.stack owner.lane, fr.activation = owner → fr.unwinding = false)
    (hnotFileOwner : ∀ rep, l = ⟨owner, .returnSite rep⟩ → isRegGenSite rep.site = true)
    (hnoDropActive : ∀ b, activeBuf = some b → l.observation = .dropBuffer b hFile → False) :
    StagingWindowState code (hist ++ [l]) r' owner src iSrc hFile activeBuf ∧
    r'.cells.files.handles hFile = r.cells.files.handles hFile ∧
    r'.cells.files.inodes iSrc = r.cells.files.inodes iSrc ∧
    (∀ b pend, r.cells.files.buffers b = some (hFile, pend) → r'.cells.files.buffers b = some (hFile, pend)) := by
  have hinv' := hw.inv.step hdisc hstep
  have hheld' := stagingMutex_held_step hw.inv hw.held hstep hnotUnw' (fun rep hl hsite => by
    have hreg := hnotFileOwner rep hl; rw [hsite] at hreg; simp [isRegGenSite] at hreg)
  obtain ⟨pois, last, hheld⟩ := hw.held
  by_cases henvCase : ∃ e, l.observation = .envFile e
  · obtain ⟨e, hobs⟩ := henvCase
    obtain ⟨hp, hi⟩ := henv e hobs
    obtain ⟨_, heff, _⟩ := hstep.cells.heapAndAtomic
    simp only [CellEffect, hobs] at heff
    obtain ⟨files', hrow, ht, _⟩ := heff
    have hfeq : r'.cells.files = files' := congrArg (fun c : CellState p => c.files) ht
    obtain ⟨hh, hb⟩ := FileEnvRow.preserves_handles_buffers hrow
    rw [← hfeq] at hh hb
    refine ⟨⟨hinv', hheld', hp.trans hw.pathSrc,
        fun h' fh' hne hh' => hw.uniqInode h' fh' hne (hh ▸ hh'),
        fun b pend hbuf => hw.uniqBuf b pend (hb ▸ hbuf)⟩,
      congrFun hh hFile, hi, fun b pend hbuf => hb.symm ▸ hbuf⟩
  · have hnotEnv : ∀ e, l.observation ≠ .envFile e := fun e h => henvCase ⟨e, h⟩
    by_cases hact : l.activation = owner
    · cases hobs : l.observation with
      | envFile e => exact absurd hobs (hnotEnv e)
      | dropBuffer b h =>
        obtain ⟨_, heff, _⟩ := hstep.cells.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, fs', hdb, _, ht, _⟩ := heff
        have hfeq : r'.cells.files = fs' := congrArg (fun c : CellState p => c.files) ht
        rw [← hfeq] at hdb
        have hpaths := FileState.dropBuffer_preserves_paths hdb
        obtain ⟨pend0, fh0, mid, hbuf0, hh0, hmid, hfs'⟩ := hdb
        have hne_h : h ≠ hFile := by
          intro heq
          subst heq
          have hab := hw.uniqBuf b pend0 hbuf0
          exact hnoDropActive b hab.symm hobs
        have hfh0_ne : fh0.inode ≠ iSrc := hw.uniqInode h fh0 hne_h hh0
        have hinode := FileState.dropBuffer_preserves_other_inodes hh0 hfh0_ne.symm ⟨pend0, fh0, mid, hbuf0, hh0, hmid, hfs'⟩
        have hhandles_other : ∀ j, j ≠ h → r'.cells.files.handles j = r.cells.files.handles j := by
          intro j hj
          rw [hfs']; dsimp only
          rcases hmid with hfa | ⟨hagr, _⟩
          · exact (FileState.flushAll_fields hbuf0 hh0 hfa).2.1 j hj
          · exact hagr.2.2.1 j (by simp [hj])
        have huniq' : ∀ h' fh', h' ≠ hFile → r'.cells.files.handles h' = some fh' → fh'.inode ≠ iSrc := by
          intro h' fh' hne hh'
          by_cases hj : h' = h
          · subst hj
            rw [hfs'] at hh'; dsimp only at hh'
            rcases hmid with hfa | ⟨_, hsame⟩
            · obtain ⟨fh1, h1, hi1⟩ := (FileState.flushAll_fields hbuf0 hh0 hfa).2.2.1
              rw [h1] at hh'; cases hh'; rw [hi1]; exact hfh0_ne
            · obtain ⟨fh2, h2, hi_eq⟩ := hsame fh0 hh0
              rw [hh'] at h2; cases h2
              rw [hi_eq]; exact hfh0_ne
          · exact hw.uniqInode h' fh' hne (by rw [← hhandles_other h' hj]; exact hh')
        have hbuf_other : ∀ b1, b1 ≠ b → r'.cells.files.buffers b1 = r.cells.files.buffers b1 := by
          intro b1 hbne
          rw [hfs']; dsimp only; simp only [hbne, ↓reduceIte]
          rcases hmid with hfa | ⟨hagr, _⟩
          · exact (FileState.flushAll_fields hbuf0 hh0 hfa).2.2.2 b1 hbne
          · exact hagr.2.2.2.1 b1 (by simp [hbne])
        have huniqBuf' : ∀ b1 pend1, r'.cells.files.buffers b1 = some (hFile, pend1) → some b1 = activeBuf := by
          intro b1 pend1 hb1
          by_cases hbne : b1 = b
          · subst hbne; rw [hfs'] at hb1; simp at hb1
          · rw [hbuf_other b1 hbne] at hb1; exact hw.uniqBuf b1 pend1 hb1
        have hbuf_pres : ∀ b1 pend1, r.cells.files.buffers b1 = some (hFile, pend1) →
            r'.cells.files.buffers b1 = some (hFile, pend1) := by
          intro b1 pend1 hb1
          have hbne : b1 ≠ b := fun heq => by rw [heq, hbuf0] at hb1; exact hne_h (Prod.mk.inj (Option.some.inj hb1)).1
          rw [hbuf_other b1 hbne]; exact hb1
        exact ⟨⟨hinv', hheld', by rw [hpaths]; exact hw.pathSrc, huniq', huniqBuf'⟩,
          hhandles_other hFile hne_h.symm, hinode, hbuf_pres⟩
      | returnSite rep =>
        have hreg := hnotFileOwner rep (by cases l; dsimp only at hobs hact; subst hobs hact; rfl)
        have hnonFile : isFileGenSite rep.site = false := by
          simp only [isRegGenSite, Bool.and_eq_true, Bool.not_eq_true'] at hreg
          exact hreg.1
        obtain ⟨_, heff, _⟩ := hstep.cells.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, hseff⟩ := heff
        have hfiles := siteEffect_preserves_files_nonFile hseff hnonFile
        refine ⟨⟨hinv', hheld', by rw [hfiles]; exact hw.pathSrc,
            fun h' fh' hne hh' => hw.uniqInode h' fh' hne (by rw [← hfiles]; exact hh'),
            fun b pend hb => hw.uniqBuf b pend (by rw [← hfiles]; exact hb)⟩,
          by rw [hfiles], by rw [hfiles], fun b pend hb => by rw [hfiles]; exact hb⟩
      | _ =>
        have hfiles := cellStep_preserves_files_other hstep.cells hnotEnv
          (fun rep h => by rw [hobs] at h; cases h)
          (fun b h heq => by rw [hobs] at heq; cases heq)
        refine ⟨⟨hinv', hheld', by rw [hfiles]; exact hw.pathSrc,
            fun h' fh' hne hh' => hw.uniqInode h' fh' hne (by rw [← hfiles]; exact hh'),
            fun b pend hb => hw.uniqBuf b pend (by rw [← hfiles]; exact hb)⟩,
          by rw [hfiles], by rw [hfiles], fun b pend hb => by rw [hfiles]; exact hb⟩
    · have hfiles := hw.inv.other_no_file hdisc hstep hheld hnotUnw hact hnotEnv
      refine ⟨⟨hinv', hheld', by rw [hfiles]; exact hw.pathSrc,
          fun h' fh' hne hh' => hw.uniqInode h' fh' hne (by rw [← hfiles]; exact hh'),
          fun b pend hb => hw.uniqBuf b pend (by rw [← hfiles]; exact hb)⟩,
        by rw [hfiles], by rw [hfiles], fun b pend hb => by rw [hfiles]; exact hb⟩

/-- Inducting `stagingWindow_step_nonBuf` across any `EnvFilePreserves` segment whose `owner` replies are `isRegGenSite`. -/
theorem stagingWindow_replay_nonBuf {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p}
    {owner : Activation p} {src : List U8} {iSrc hFile : Nat} {activeBuf : Option Nat}
    (hdisc : FileDisciplinedCode code)
    (hw : StagingWindowState code hist r owner src iSrc hFile activeBuf)
    (henv : EnvFilePreserves ops atom src iSrc hist r steps rEnd)
    (hlt : owner.ticket.serial < r.nextTicket)
    (hafter : ∃ fr ∈ rEnd.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false)
    (howner : AllReplies (fun g => isRegGenSite g.site = true) (cursorFor owner steps))
    (hnoDropActive : ∀ l ∈ steps, ∀ b, activeBuf = some b → l.observation = .dropBuffer b hFile → False) :
    StagingWindowState code (hist ++ steps) rEnd owner src iSrc hFile activeBuf ∧
    rEnd.cells.files.handles hFile = r.cells.files.handles hFile ∧
    rEnd.cells.files.inodes iSrc = r.cells.files.inodes iSrc ∧
    (∀ b pend, r.cells.files.buffers b = some (hFile, pend) → rEnd.cells.files.buffers b = some (hFile, pend)) := by
  induction henv with
  | nil => exact ⟨by simpa using hw, rfl, rfl, fun _ _ h => h⟩
  | @cons hist s l mid ls fin head pres tail ih =>
    have hmono := head.stack.current.monotone
    have hlt_mid : owner.ticket.serial < mid.nextTicket := Nat.lt_of_lt_of_le hlt hmono
    have hex_mid := not_unwinding_backward_replay hlt_mid tail.toReplay hafter
    have hex_s := not_unwinding_backward_step hlt head hex_mid
    have hnotUnw := stackHistory_all_not_unwinding hw.inv.actHist hex_s
    have hinv_mid := hw.inv.step hdisc head
    have hnotUnw' := stackHistory_all_not_unwinding hinv_mid.actHist hex_mid
    have howner_head : ∀ rep, l = ⟨owner, .returnSite rep⟩ → isRegGenSite rep.site = true := by
      intro rep hl
      apply howner rep
      rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]
      exact List.mem_append_left _ (by simp [cursorFor, directReply, hl])
    have howner_tail : AllReplies (fun g => isRegGenSite g.site = true) (cursorFor owner ls) := by
      intro g hg
      apply howner g
      rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq]
      exact List.mem_append_right _ hg
    obtain ⟨hw_mid, hh1, hi1, hb1⟩ := stagingWindow_step_nonBuf hdisc hw head pres hnotUnw hnotUnw' howner_head
      (fun b hab hobs => hnoDropActive l List.mem_cons_self b hab hobs)
    obtain ⟨hw_fin, hh2, hi2, hb2⟩ := ih hw_mid hlt_mid hafter howner_tail
      (fun l' hl' b hab hobs => hnoDropActive l' (List.mem_cons_of_mem _ hl') b hab hobs)
    refine ⟨?_, hh2.trans hh1, hi2.trans hi1, fun b pend hb => hb2 b pend (hb1 b pend hb)⟩
    simpa [List.append_assoc] using hw_fin

/-- Preservation of `BufSink` across a `nonBuf` segment. -/
theorem bufSink_of_nonBuf {fs fs' : FileState} {b hFile iSrc : Nat} {s : Sink}
    (hbs : BufSink fs b hFile iSrc s)
    (hh : fs'.handles hFile = fs.handles hFile)
    (hi : fs'.inodes iSrc = fs.inodes iSrc)
    (hb : ∀ b' pend, fs.buffers b' = some (hFile, pend) → fs'.buffers b' = some (hFile, pend)) :
    BufSink fs' b hFile iSrc s := by
  obtain ⟨pend, fh, content, hbuf, hhd, hin, hap, hco, hsink⟩ := hbs
  exact ⟨pend, fh, content, hb b pend hbuf, hh.trans hhd, hin, hap, hi.trans hco, hsink⟩

/-- `Ok` replies to the four `BufWriter` sites return the same `BufWriter`. -/
def sameGenBwReply : ReplyAt Generated.signature → Prop
  | ⟨.bufWriteAll, (w, _), (.Ok (), w'), _⟩ => w' = w
  | ⟨.bufFlush, w, (.Ok (), w'), _⟩ => w' = w
  | ⟨.bufSeek, (w, _), (.Ok _, w'), _⟩ => w' = w
  | ⟨.bufStreamPosition, w, (.Ok _, w'), _⟩ => w' = w
  | _ => True

theorem boundaryReplay_cursorFor_sameGenBwReply {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p}
    (owner : Activation p)
    (hrep : BoundaryReplay ops atom hist r steps rEnd) :
    AllReplies sameGenBwReply (cursorFor owner steps) := by
  induction hrep with
  | nil => intro _ h; cases h
  | @cons hist s l mid ls fin head tail ih =>
    intro x hx
    rw [show l :: ls = [l] ++ ls from rfl, cursorFor_append_eq] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · cases l with
      | mk act obs =>
      cases obs with
      | returnSite rep =>
        simp only [cursorFor, List.filterMap_cons, List.filterMap_nil, directReply] at h1
        by_cases hact : act = owner
        · simp only [hact, ↓reduceIte, List.mem_singleton] at h1; subst h1
          obtain ⟨_, heff, _⟩ := head.cells.heapAndAtomic
          simp only [CellEffect] at heff
          obtain ⟨_, _, hseff⟩ := heff
          obtain ⟨site, arg, val, tk⟩ := x
          cases site with
          | bufWriteAll =>
            obtain ⟨_, ⟨hfe, _⟩, _, _⟩ := hseff
            obtain ⟨w, _⟩ := arg; obtain ⟨res, w'⟩ := val
            cases res with
            | Err _ => trivial
            | Ok u => cases u; exact hfe.1
          | bufFlush =>
            obtain ⟨_, ⟨hfe, _⟩, _, _⟩ := hseff
            obtain ⟨res, w'⟩ := val
            cases res with
            | Err _ => trivial
            | Ok u => cases u; exact hfe.1
          | bufSeek =>
            obtain ⟨_, ⟨hfe, _⟩, _, _⟩ := hseff
            obtain ⟨w, _⟩ := arg; obtain ⟨res, w'⟩ := val
            cases res with
            | Err _ => trivial
            | Ok pos => exact hfe.1
          | bufStreamPosition =>
            obtain ⟨_, ⟨hfe, _⟩, _, _⟩ := hseff
            obtain ⟨res, w'⟩ := val
            cases res with
            | Err _ => trivial
            | Ok pos => exact hfe.1
          | _ => trivial
        · simp only [hact, ↓reduceIte, List.not_mem_nil] at h1
      | _ =>
        simp only [cursorFor, List.filterMap_cons, List.filterMap_nil, directReply, List.not_mem_nil] at h1
    · exact ih x h2

/-- Every `sameGenBwReply`-backed, buffer-error-free realization of `cs` satisfies `AllReplies sameBwReply cs`. -/
theorem realizedBy_sameBwReply {q rest : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs rest)
    (hfine : AllReplies sameGenBwReply q)
    (hnobuf : AllReplies (fun x => !isBufErr x) cs) :
    AllReplies sameBwReply cs := by
  induction hreal with
  | nil => intro _ h; cases h
  | @cons k a v t q mid rest _ run tail ih =>
    obtain ⟨pre, hq_eq⟩ := Body.eval_suffix _ _ _ _ _ run
    have hfine_mid : AllReplies sameGenBwReply mid := fun g hg => hfine g (hq_eq ▸ List.mem_append_right _ hg)
    have hnobuf_x : !isBufErr ⟨k, a, v, t⟩ = true := hnobuf ⟨k, a, v, t⟩ List.mem_cons_self
    have ih' := ih hfine_mid (fun y hy => hnobuf y (List.mem_cons_of_mem _ hy))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · cases k with
      | bufWriteAll =>
        obtain ⟨res, w'⟩ := v
        cases res with
        | Err _ => simp [isBufErr] at hnobuf_x
        | Ok u =>
          cases u
          obtain ⟨t', hq'⟩ := gread_ok run
          exact hfine ⟨.bufWriteAll, a, (.Ok (), w'), t'⟩ (hq' ▸ List.mem_cons_self)
      | bufFlush =>
        obtain ⟨res, w'⟩ := v
        cases res with
        | Err _ => simp [isBufErr] at hnobuf_x
        | Ok u =>
          cases u
          obtain ⟨t', hq'⟩ := gread_ok run
          exact hfine ⟨.bufFlush, a, (.Ok (), w'), t'⟩ (hq' ▸ List.mem_cons_self)
      | bufSeek =>
        obtain ⟨res, w'⟩ := v
        cases res with
        | Err _ => simp [isBufErr] at hnobuf_x
        | Ok pos =>
          obtain ⟨t', hq'⟩ := gread_ok run
          exact hfine ⟨.bufSeek, a, (.Ok pos, w'), t'⟩ (hq' ▸ List.mem_cons_self)
      | bufStreamPosition =>
        obtain ⟨res, w'⟩ := v
        cases res with
        | Err _ => simp [isBufErr] at hnobuf_x
        | Ok pos =>
          obtain ⟨t', hq'⟩ := gread_ok run
          exact hfine ⟨.bufStreamPosition, a, (.Ok pos, w'), t'⟩ (hq' ▸ List.mem_cons_self)
      | _ => trivial
    · exact ih' x hmem

/-- `StagingWindowState` across a single `owner` buffer-op step (`bufWriteAll`, `bufFlush`, `bufSeek`, `bufStreamPosition`). -/
theorem stagingWindow_step_bufOp_core {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p}
    {owner : Activation p} {src : List U8} {iSrc hFile b : Nat}
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {tk : Nat}
    (hdisc : FileDisciplinedCode code)
    (hw : StagingWindowState code hist r owner src iSrc hFile (some b))
    (hstep : BoundaryStep ops atom hist r ⟨owner, .returnSite ⟨k, a, v, tk⟩⟩ r')
    (hk1 : k ≠ .mutexNew .staging) (hk2 : k ≠ .mutexLock .staging) (hk3 : k ≠ .mutexUnlock .staging)
    (hpaths : r'.cells.files.paths = r.cells.files.paths)
    (hhandles : ∀ j, j ≠ hFile → r'.cells.files.handles j = r.cells.files.handles j)
    (hbufs : ∀ c, c ≠ b → r'.cells.files.buffers c = r.cells.files.buffers c) :
    StagingWindowState code (hist ++ [⟨owner, .returnSite ⟨k, a, v, tk⟩⟩]) r' owner src iSrc hFile (some b) := by
  have hinv' := hw.inv.step hdisc hstep
  obtain ⟨pois, last, hheld⟩ := hw.held
  obtain ⟨_, heff, _⟩ := hstep.cells.heapAndAtomic
  simp only [CellEffect] at heff
  obtain ⟨_, _, hseff⟩ := heff
  have hmx := siteEffect_preserves_staging_mutex hseff hk1 hk2 hk3
  refine ⟨hinv', ⟨pois, last, by rw [hmx, hheld]⟩, by rw [hpaths]; exact hw.pathSrc, ?_, ?_⟩
  · intro h' fh' hne hh'
    rw [hhandles h' hne] at hh'
    exact hw.uniqInode h' fh' hne hh'
  · intro c pend hc
    by_cases hcb : c = b
    · rw [hcb]
    · rw [hbufs c hcb] at hc
      exact hw.uniqBuf c pend hc

/-- Lockstep `BufSink` + `SimpleReplies` across the `encode` cursor `cs_enc`. -/
theorem encode_lockstep {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {closures : PureClosures} {own : Option InputId} {draws : Draws}
    {owner : Activation p} {src : List U8} {iSrc hFile : Nat} {bw : FileBufWriter}
    {hist seg later : List (Label A p)} {r rEnd : Resources code p}
    {s : Sink} {cs_enc : Cursor pureSignature}
    (hdisc : FileDisciplinedCode code)
    (hw : StagingWindowState code hist r owner src iSrc hFile (some bw.buffer))
    (hbs : BufSink r.cells.files bw.buffer hFile iSrc s)
    (henv : EnvFilePreserves ops atom src iSrc hist r seg rEnd)
    (hlt : owner.ticket.serial < r.nextTicket)
    (hafter : ∃ fr ∈ rEnd.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false)
    (hnoDrop : ∀ l ∈ seg, l.observation = .dropBuffer bw.buffer hFile → False)
    (hreal : RealizedBy Twin.fineOp (cursorFor owner seg) cs_enc [])
    (henc : AllReplies (fun x => encodeSite x.site = true) cs_enc)
    (hnobuf : AllReplies (fun x => !isBufErr x) cs_enc)
    (hbw : AllReplies (argBwEq bw) cs_enc)
    (hpages : ∀ {k : PageRecordKind} {arg : PureSite.Arg (.pagesGet k)}
      {reply : PureSite.Reply (.pagesGet k)} {tk : Nat} {pre_op : Cursor Generated.signature}
      {l1 seg' l2 : List (Label A p)},
      hist ++ seg ++ later = l1 ++ seg' ++ l2 →
      cursorFor owner seg' = pre_op →
      (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op = ok (reply, []) →
      ∀ s0, ReplyOK closures own s0 ⟨.pagesGet k, arg, reply, tk⟩ s0) :
    ∃ sEnd,
      BufSink rEnd.cells.files bw.buffer hFile iSrc sEnd ∧
      StagingWindowState code (hist ++ seg) rEnd owner src iSrc hFile (some bw.buffer) ∧
      SimpleReplies closures own ⟨draws, [], some s, none⟩ cs_enc ⟨draws, [], some sEnd, none⟩ := by
  induction cs_enc generalizing hist seg r s with
  | nil =>
    generalize hq_eq : cursorFor owner seg = q0 at hreal
    cases hreal with
    | nil =>
      have howner_nil : AllReplies (fun g => isRegGenSite g.site = true) (cursorFor owner seg) := by
        rw [hq_eq]; intro _ h; cases h
      obtain ⟨hw', hh', hi', hb'⟩ := stagingWindow_replay_nonBuf hdisc hw henv hlt hafter howner_nil
        (fun l hl b hab hobs => hnoDrop l hl (by cases hab; exact hobs))
      exact ⟨s, bufSink_of_nonBuf hbs hh' hi' hb', hw', .nil⟩
  | cons x cs' ih =>
    cases hreal with
    | @cons k a v t _ mid _ _ run tail =>
      have hk_enc : encodeSite k = true := henc ⟨k, a, v, t⟩ List.mem_cons_self
      have hnobuf_x : !isBufErr ⟨k, a, v, t⟩ = true := hnobuf ⟨k, a, v, t⟩ List.mem_cons_self
      have hbw_x : argBwEq bw ⟨k, a, v, t⟩ := hbw ⟨k, a, v, t⟩ List.mem_cons_self
      have henc' : AllReplies (fun y => encodeSite y.site = true) cs' := fun y hy => henc y (List.mem_cons_of_mem _ hy)
      have hnobuf' : AllReplies (fun y => !isBufErr y) cs' := fun y hy => hnobuf y (List.mem_cons_of_mem _ hy)
      have hbw' : AllReplies (argBwEq bw) cs' := fun y hy => hbw y (List.mem_cons_of_mem _ hy)
      obtain ⟨pre1, hcur_eq⟩ := Body.eval_suffix _ _ _ _ _ run
      obtain ⟨seg1, seg2, rfl, hcur1, hcur2⟩ := list_split_cursorFor owner hcur_eq.symm
      obtain ⟨rMid, henv1, henv2⟩ := henv.split
      have hlt_mid : owner.ticket.serial < rMid.nextTicket :=
        Nat.lt_of_lt_of_le hlt (boundaryReplay_nextTicket_le henv1.toReplay)
      have hafter_mid := not_unwinding_backward_replay hlt_mid henv2.toReplay hafter
      have hnoDrop1 : ∀ l ∈ seg1, l.observation = .dropBuffer bw.buffer hFile → False :=
        fun l hl => hnoDrop l (List.mem_append_left _ hl)
      have hnoDrop2 : ∀ l ∈ seg2, l.observation = .dropBuffer bw.buffer hFile → False :=
        fun l hl => hnoDrop l (List.mem_append_right _ hl)
      have hpages2 : ∀ {k0 : PageRecordKind} {arg0 : PureSite.Arg (.pagesGet k0)}
          {reply0 : PureSite.Reply (.pagesGet k0)} {tk0 : Nat} {pre_op : Cursor Generated.signature}
          {l1 seg' l2 : List (Label A p)},
          (hist ++ seg1) ++ seg2 ++ later = l1 ++ seg' ++ l2 →
          cursorFor owner seg' = pre_op →
          (Twin.fineOp (.pagesGet k0) arg0).eval (Twin.fineOp (.pagesGet k0) arg0).entry pre_op = ok (reply0, []) →
          ∀ s0, ReplyOK closures own s0 ⟨.pagesGet k0, arg0, reply0, tk0⟩ s0 := by
        intro k0 arg0 reply0 tk0 pre_op l1 seg' l2 heq
        exact hpages (by simpa [List.append_assoc] using heq)
      have hstep_nonreg :
          (∃ s1, BufSink rMid.cells.files bw.buffer hFile iSrc s1 ∧
            StagingWindowState code (hist ++ seg1) rMid owner src iSrc hFile (some bw.buffer) ∧
            ReplyOK closures own ⟨draws, [], some s, none⟩ ⟨k, a, v, t⟩ ⟨draws, [], some s1, none⟩) →
          ∃ sEnd, BufSink rEnd.cells.files bw.buffer hFile iSrc sEnd ∧
            StagingWindowState code (hist ++ (seg1 ++ seg2)) rEnd owner src iSrc hFile (some bw.buffer) ∧
            SimpleReplies closures own ⟨draws, [], some s, none⟩ (⟨k, a, v, t⟩ :: cs')
              ⟨draws, [], some sEnd, none⟩ := by
        intro ⟨s1, hbs1, hw1, hok⟩
        obtain ⟨sEnd, hbsEnd, hwEnd, hsr⟩ := ih hw1 hbs1 henv2 hlt_mid hnoDrop2 (hcur2 ▸ tail)
          henc' hnobuf' hbw' hpages2
        exact ⟨sEnd, hbsEnd, by simpa [List.append_assoc] using hwEnd, .cons hok hsr⟩
      by_cases hregk : regSite k = true
      · obtain ⟨pre1', hq1', hpre1_reg⟩ := (regSite_fineOp_readsWithin hregk a).eval_consumed run
        have hpre1_eq : pre1 = pre1' := List.append_cancel_right (hcur_eq.trans hq1')
        obtain ⟨hw_mid, hh_mid, hi_mid, hb_mid⟩ := stagingWindow_replay_nonBuf hdisc hw henv1 hlt hafter_mid
          (by rw [hcur1, hpre1_eq]; exact hpre1_reg)
          (fun l hl b hab hobs => hnoDrop1 l hl (by cases hab; exact hobs))
        have hreal1 : RealizedBy Twin.fineOp (cursorFor owner seg1 ++ mid) [⟨k, a, v, t⟩] mid :=
          .cons (by rw [hcur1, hcur_eq]; exact run) (.nil mid)
        have hsr1 := regSite_simpleReplies (closures := closures) (own := own) (s := ⟨draws, [], some s, none⟩)
          (later := seg2 ++ later) henv1.toReplay hreal1
          (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hregk)
          (fun heq => hpages (by simpa [List.append_assoc] using heq))
        cases hsr1 with
        | cons hok hnil =>
          cases hnil
          exact hstep_nonreg ⟨s, bufSink_of_nonBuf hbs hh_mid hi_mid hb_mid, hw_mid, hok⟩
      · cases k with
        | bufWriteAll =>
          obtain ⟨w, data⟩ := a
          obtain ⟨res, w'⟩ := v
          cases res with
          | Err _ => simp [isBufErr] at hnobuf_x
          | Ok u =>
            cases u
            dsimp only [argBwEq] at hbw_x; subst hbw_x
            obtain ⟨t', hq'⟩ := gread_ok run
            have hpre1 : pre1 = [⟨.bufWriteAll, (w, data), (.Ok (), w'), t'⟩] :=
              List.append_cancel_right (hcur_eq.trans hq')
            obtain ⟨s_pre, s_post, rfl, hpre_nil, hpost_nil⟩ := list_split_cursorFor_cons owner (hcur1.trans hpre1)
            obtain ⟨r1, henv_pre, henv_rest⟩ := henv1.split
            cases henv_rest with
            | cons hstep_op _ henv_post =>
              have hlt1 : owner.ticket.serial < r1.nextTicket :=
                Nat.lt_of_lt_of_le hlt (boundaryReplay_nextTicket_le henv_pre.toReplay)
              have hlt2 : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt1 hstep_op.stack.current.monotone
              have hafter2 := not_unwinding_backward_replay hlt2 henv_post.toReplay hafter_mid
              have hafter1 := not_unwinding_backward_step hlt1 hstep_op hafter2
              obtain ⟨hw1, hh1, hi1, hb1⟩ := stagingWindow_replay_nonBuf hdisc hw henv_pre hlt hafter1
                (by rw [hpre_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_left _ hl) (by cases hab; exact hobs))
              have hbs1 := bufSink_of_nonBuf hbs hh1 hi1 hb1
              obtain ⟨_, heff, _⟩ := hstep_op.cells.heapAndAtomic
              simp only [CellEffect] at heff
              obtain ⟨_, _, fs2, ⟨hfeff, _⟩, ht2, _⟩ := heff
              have hfeq2 : _ = fs2 := congrArg (fun c : CellState p => c.files) ht2
              obtain ⟨hbs2, hpaths2⟩ := bufWriteAll_ok_bufSink rfl hbs1 (hfeq2 ▸ hfeff)
              have ⟨hhandles2, hbufs2⟩ :
                  (∀ j, j ≠ hFile → fs2.handles j = r1.cells.files.handles j) ∧
                  (∀ c, c ≠ w.buffer → fs2.buffers c = r1.cells.files.buffers c) := by
                obtain ⟨_, h0, pend0, mid0, kk, hwb0, hmid0, hfp0⟩ := hfeff
                obtain ⟨pend1, fh1, _, hb_bs, hh_bs, _, _, _, _⟩ := hbs1
                rw [hb_bs] at hwb0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hwb0)
                have hwb_mid : mid0.buffers w.buffer = some (hFile, pend1 ++ data.val) := by rw [hmid0]; simp
                have hh_mid : mid0.handles hFile = some fh1 := by rw [hmid0]; exact hh_bs
                obtain ⟨_, hhj, _, hbc⟩ := FileState.flushPrefix_fields hwb_mid hh_mid hfp0
                refine ⟨fun j hj => by rw [hhj j hj, hmid0], fun c hc => ?_⟩
                rw [hbc c hc, hmid0]; simp [hc]
              have hw2 := stagingWindow_step_bufOp_core hdisc hw1 hstep_op (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                hpaths2 (by rw [hfeq2]; exact hhandles2) (by rw [hfeq2]; exact hbufs2)
              obtain ⟨hw_mid, hh_mid, hi_mid, hb_mid⟩ := stagingWindow_replay_nonBuf hdisc hw2 henv_post hlt2 hafter_mid
                (by rw [hpost_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_right _ (List.mem_cons_of_mem _ hl)) (by cases hab; exact hobs))
              apply hstep_nonreg
              refine ⟨s.write data.val, bufSink_of_nonBuf hbs2 hh_mid hi_mid hb_mid,
                by simpa [List.append_assoc] using hw_mid,
                .bufWriteAll ⟨rfl, rfl, rfl, fun _ => ⟨s, s.write data.val, rfl, rfl, rfl⟩⟩⟩
        | bufFlush =>
          obtain ⟨res, w'⟩ := v
          cases res with
          | Err _ => simp [isBufErr] at hnobuf_x
          | Ok u =>
            cases u
            dsimp only [argBwEq] at hbw_x; subst hbw_x
            obtain ⟨t', hq'⟩ := gread_ok run
            have hpre1 : pre1 = [⟨.bufFlush, a, (.Ok (), w'), t'⟩] := List.append_cancel_right (hcur_eq.trans hq')
            obtain ⟨s_pre, s_post, rfl, hpre_nil, hpost_nil⟩ := list_split_cursorFor_cons owner (hcur1.trans hpre1)
            obtain ⟨r1, henv_pre, henv_rest⟩ := henv1.split
            cases henv_rest with
            | cons hstep_op _ henv_post =>
              have hlt1 : owner.ticket.serial < r1.nextTicket :=
                Nat.lt_of_lt_of_le hlt (boundaryReplay_nextTicket_le henv_pre.toReplay)
              have hlt2 : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt1 hstep_op.stack.current.monotone
              have hafter2 := not_unwinding_backward_replay hlt2 henv_post.toReplay hafter_mid
              have hafter1 := not_unwinding_backward_step hlt1 hstep_op hafter2
              obtain ⟨hw1, hh1, hi1, hb1⟩ := stagingWindow_replay_nonBuf hdisc hw henv_pre hlt hafter1
                (by rw [hpre_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_left _ hl) (by cases hab; exact hobs))
              have hbs1 := bufSink_of_nonBuf hbs hh1 hi1 hb1
              obtain ⟨_, heff, _⟩ := hstep_op.cells.heapAndAtomic
              simp only [CellEffect] at heff
              obtain ⟨_, _, fs2, ⟨hfeff, _⟩, ht2, _⟩ := heff
              have hfeq2 : _ = fs2 := congrArg (fun c : CellState p => c.files) ht2
              obtain ⟨hbs2, hpaths2⟩ := bufFlush_ok_bufSink rfl hbs1 (hfeq2 ▸ hfeff)
              have ⟨hhandles2, hbufs2⟩ :
                  (∀ j, j ≠ hFile → fs2.handles j = r1.cells.files.handles j) ∧
                  (∀ c, c ≠ a.buffer → fs2.buffers c = r1.cells.files.buffers c) := by
                obtain ⟨_, hfa⟩ := hfeff
                obtain ⟨pend1, fh1, _, hb_bs, hh_bs, _, _, _, _⟩ := hbs1
                obtain ⟨_, hhj, _, hbc⟩ := FileState.flushAll_fields hb_bs hh_bs hfa
                exact ⟨hhj, hbc⟩
              have hw2 := stagingWindow_step_bufOp_core hdisc hw1 hstep_op (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                hpaths2 (by rw [hfeq2]; exact hhandles2) (by rw [hfeq2]; exact hbufs2)
              obtain ⟨hw_mid, hh_mid, hi_mid, hb_mid⟩ := stagingWindow_replay_nonBuf hdisc hw2 henv_post hlt2 hafter_mid
                (by rw [hpost_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_right _ (List.mem_cons_of_mem _ hl)) (by cases hab; exact hobs))
              apply hstep_nonreg
              refine ⟨s, bufSink_of_nonBuf hbs2 hh_mid hi_mid hb_mid,
                by simpa [List.append_assoc] using hw_mid,
                .bufFlush ⟨rfl, rfl, rfl, fun _ => ⟨s, s, rfl, rfl, rfl⟩⟩⟩
        | bufSeek =>
          obtain ⟨w, sf⟩ := a
          obtain ⟨res, w'⟩ := v
          cases res with
          | Err _ => simp [isBufErr] at hnobuf_x
          | Ok pos =>
            dsimp only [argBwEq] at hbw_x; subst hbw_x
            obtain ⟨t', hq'⟩ := gread_ok run
            have hpre1 : pre1 = [⟨.bufSeek, (w, sf), (.Ok pos, w'), t'⟩] := List.append_cancel_right (hcur_eq.trans hq')
            obtain ⟨s_pre, s_post, rfl, hpre_nil, hpost_nil⟩ := list_split_cursorFor_cons owner (hcur1.trans hpre1)
            obtain ⟨r1, henv_pre, henv_rest⟩ := henv1.split
            cases henv_rest with
            | cons hstep_op _ henv_post =>
              have hlt1 : owner.ticket.serial < r1.nextTicket :=
                Nat.lt_of_lt_of_le hlt (boundaryReplay_nextTicket_le henv_pre.toReplay)
              have hlt2 : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt1 hstep_op.stack.current.monotone
              have hafter2 := not_unwinding_backward_replay hlt2 henv_post.toReplay hafter_mid
              have hafter1 := not_unwinding_backward_step hlt1 hstep_op hafter2
              obtain ⟨hw1, hh1, hi1, hb1⟩ := stagingWindow_replay_nonBuf hdisc hw henv_pre hlt hafter1
                (by rw [hpre_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_left _ hl) (by cases hab; exact hobs))
              have hbs1 := bufSink_of_nonBuf hbs hh1 hi1 hb1
              obtain ⟨_, heff, _⟩ := hstep_op.cells.heapAndAtomic
              simp only [CellEffect] at heff
              obtain ⟨_, _, fs2, ⟨hfeff, _⟩, ht2, _⟩ := heff
              have hfeq2 : _ = fs2 := congrArg (fun c : CellState p => c.files) ht2
              obtain ⟨hseek, hbs2, hpaths2⟩ := bufSeek_ok_bufSink rfl hbs1 (hfeq2 ▸ hfeff)
              have ⟨hhandles2, hbufs2⟩ :
                  (∀ j, j ≠ hFile → fs2.handles j = r1.cells.files.handles j) ∧
                  (∀ c, c ≠ w.buffer → fs2.buffers c = r1.cells.files.buffers c) := by
                obtain ⟨_, mid0, h0, fh0, _, hfa, hmb, _, _, _, rfl⟩ := hfeff
                obtain ⟨hb_fa, _, _, _, _⟩ := FileState.flushAll_bufSink hbs1 hfa
                obtain ⟨pend1, fh1, _, hb_bs, hh_bs, _, _, _, _⟩ := hbs1
                rw [hb_fa] at hmb
                obtain ⟨hh_eq, _⟩ := Prod.mk.inj (Option.some.inj hmb)
                obtain ⟨_, hhj, _, hbc⟩ := FileState.flushAll_fields hb_bs hh_bs hfa
                refine ⟨fun j hj => by rw [← hh_eq]; simp [hj, hhj j hj], hbc⟩
              have hw2 := stagingWindow_step_bufOp_core hdisc hw1 hstep_op (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                hpaths2 (by rw [hfeq2]; exact hhandles2) (by rw [hfeq2]; exact hbufs2)
              obtain ⟨hw_mid, hh_mid, hi_mid, hb_mid⟩ := stagingWindow_replay_nonBuf hdisc hw2 henv_post hlt2 hafter_mid
                (by rw [hpost_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_right _ (List.mem_cons_of_mem _ hl)) (by cases hab; exact hobs))
              apply hstep_nonreg
              refine ⟨{ s with pos := pos.val }, bufSink_of_nonBuf hbs2 hh_mid hi_mid hb_mid,
                by simpa [List.append_assoc] using hw_mid,
                .bufSeek ⟨rfl, rfl, rfl, fun _ => ⟨s, { s with pos := pos.val }, rfl, by simp [hseek], rfl⟩⟩⟩
        | bufStreamPosition =>
          obtain ⟨res, w'⟩ := v
          cases res with
          | Err _ => simp [isBufErr] at hnobuf_x
          | Ok pos =>
            dsimp only [argBwEq] at hbw_x; subst hbw_x
            obtain ⟨t', hq'⟩ := gread_ok run
            have hpre1 : pre1 = [⟨.bufStreamPosition, a, (.Ok pos, w'), t'⟩] := List.append_cancel_right (hcur_eq.trans hq')
            obtain ⟨s_pre, s_post, rfl, hpre_nil, hpost_nil⟩ := list_split_cursorFor_cons owner (hcur1.trans hpre1)
            obtain ⟨r1, henv_pre, henv_rest⟩ := henv1.split
            cases henv_rest with
            | cons hstep_op _ henv_post =>
              have hlt1 : owner.ticket.serial < r1.nextTicket :=
                Nat.lt_of_lt_of_le hlt (boundaryReplay_nextTicket_le henv_pre.toReplay)
              have hlt2 : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt1 hstep_op.stack.current.monotone
              have hafter2 := not_unwinding_backward_replay hlt2 henv_post.toReplay hafter_mid
              have hafter1 := not_unwinding_backward_step hlt1 hstep_op hafter2
              obtain ⟨hw1, hh1, hi1, hb1⟩ := stagingWindow_replay_nonBuf hdisc hw henv_pre hlt hafter1
                (by rw [hpre_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_left _ hl) (by cases hab; exact hobs))
              have hbs1 := bufSink_of_nonBuf hbs hh1 hi1 hb1
              obtain ⟨_, heff, _⟩ := hstep_op.cells.heapAndAtomic
              simp only [CellEffect] at heff
              obtain ⟨_, _, fs2, ⟨hfeff, _⟩, ht2, _⟩ := heff
              have hfeq2 : _ = fs2 := congrArg (fun c : CellState p => c.files) ht2
              obtain ⟨hpos, hfs_eq⟩ := bufStreamPosition_ok_bufSink rfl hbs1 (hfeq2 ▸ hfeff)
              have hw2 := stagingWindow_step_bufOp_core hdisc hw1 hstep_op (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                (by rw [hfs_eq]) (fun _ _ => by rw [hfs_eq]) (fun _ _ => by rw [hfs_eq])
              obtain ⟨hw_mid, hh_mid, hi_mid, hb_mid⟩ := stagingWindow_replay_nonBuf hdisc hw2 henv_post hlt2 hafter_mid
                (by rw [hpost_nil]; intro _ h; cases h)
                (fun l hl b hab hobs => hnoDrop1 l (List.mem_append_right _ (List.mem_cons_of_mem _ hl)) (by cases hab; exact hobs))
              apply hstep_nonreg
              refine ⟨s, bufSink_of_nonBuf (hfs_eq.symm ▸ hbs1) hh_mid hi_mid hb_mid,
                by simpa [List.append_assoc] using hw_mid,
                .bufStreamPosition ⟨rfl, rfl, rfl, fun _ => ⟨s, s, rfl, by simp [hpos], rfl⟩⟩⟩
        | _ => simp [encodeSite, hregk] at hk_enc

/-- Before `enterABI` issues `owner`'s ticket, `cursorFor owner prior = []`. -/
theorem cursorFor_prior_nil {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {base rPrior rAfter : Resources code p} {H0 : A.State}
    {prior : List (Label A p)} {owner : Activation p} {c : A.Call} {args : A.Args c}
    (hstart : ProcessStart base H0)
    (hrep : BoundaryReplay ops atom [] base prior rPrior)
    (henter : BoundaryStep ops atom prior rPrior ⟨owner, .enterABI c args⟩ rAfter) :
    cursorFor owner prior = [] := by
  have hcur_enter := henter.stack.current
  have hbr : (⟨owner, .enterABI c args⟩ : Label A p).bracket = some (.enter c args) := rfl
  rw [hbr] at hcur_enter
  dsimp only [Resources.activations] at hcur_enter
  have htk_eq : owner.ticket.serial = rPrior.nextTicket := by
    generalize hst_eq : rPrior.stack owner.lane = st at hcur_enter
    generalize hst'_eq : rAfter.stack owner.lane = st' at hcur_enter
    generalize hn_eq : rPrior.nextTicket = n at hcur_enter
    generalize hn'_eq : rAfter.nextTicket = n' at hcur_enter
    cases hcur_enter with
    | enter hfresh => exact hfresh
  suffices ∀ {hist seg : List (Label A p)} {r0 r1 : Resources code p},
      ActivationHistory hist r0.activations →
      BoundaryReplay ops atom hist r0 seg r1 →
      ∀ l ∈ seg, ∀ rep, l.observation = .returnSite rep → l.activation.ticket.serial < r1.nextTicket by
    have hact0 := (StagingInv.start hstart).actHist
    have hlt_all := this hact0 hrep
    rw [cursorFor, List.filterMap_eq_nil_iff]
    intro l hl
    cases l with
    | mk act obs =>
      cases obs with
      | returnSite rep =>
        dsimp only [directReply]
        by_cases heq : act = owner
        · exfalso
          have hlt := hlt_all ⟨act, .returnSite rep⟩ hl rep rfl
          rw [heq, htk_eq] at hlt
          exact Nat.lt_irrefl _ hlt
        · simp [heq]
      | _ => rfl
  intro hist seg r0 r1 hact hseg
  induction hseg with
  | nil => intro _ h; cases h
  | @cons hist s l mid ls fin head tail ih =>
    have hact_mid := hact.step head.stack
    intro l' hl' rep hobs
    rcases List.mem_cons.mp hl' with rfl | hmem
    · have hcur := head.stack.current
      have hbr' : l'.bracket = some (.returnSite rep) := by simp [Label.bracket, hobs]
      rw [hbr'] at hcur
      dsimp only [Resources.activations] at hcur
      have hlt_s : l'.activation.ticket.serial < s.nextTicket := by
        generalize hst_eq : s.stack l'.activation.lane = st at hcur
        generalize hst'_eq : mid.stack l'.activation.lane = st' at hcur
        generalize hn_eq : s.nextTicket = n at hcur
        generalize hn'_eq : mid.nextTicket = n' at hcur
        have hsh : StackHistory hist l'.activation.lane n st := hst_eq ▸ hn_eq ▸ hact.frames l'.activation.lane
        cases hcur with
        | returnSite | returnCatchErr | returnOnceLockGetOrInit =>
          cases hsh with
          | cons _ hlt1 _ older =>
            cases older with
            | cons _ hlt2 _ _ => exact Nat.lt_trans hlt2 hlt1
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt_s head.stack.current.monotone) (boundaryReplay_nextTicket_le tail)
    · exact ih hact_mid l' hmem rep hobs

/-- Extracting `∃ fr ∈ r.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false` from a trailing `.leaveABI`. -/
theorem leaveABI_not_unwinding {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p}
    {owner : Activation p} {c : A.Call} {args : A.Args c} {ret : A.Return c} {out : A.Writeback c args ret}
    (hstep : BoundaryStep ops atom hist r ⟨owner, .leaveABI c args ret out⟩ r') :
    ∃ fr ∈ r.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false := by
  have hcur := hstep.stack.current
  have hbr : (⟨owner, .leaveABI c args ret out⟩ : Label A p).bracket = some (.leave c args ret out) := rfl
  rw [hbr] at hcur
  dsimp only [Resources.activations] at hcur
  generalize hst_eq : r.stack owner.lane = st at hcur
  generalize hst'_eq : r'.stack owner.lane = st' at hcur
  generalize hn_eq : r.nextTicket = n at hcur
  generalize hn'_eq : r'.nextTicket = n' at hcur
  cases hcur with
  | leave =>
    exact ⟨_, List.mem_cons_self, rfl, rfl⟩

/-- Extracting `owner.ticket.serial < r'.nextTicket` from any `returnSite` step by `owner`. -/
theorem returnSite_owner_serial_lt {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist : List (Label A p)} {r r' : Resources code p}
    {owner : Activation p} {rep : ReplyAt Generated.signature}
    (hact : ActivationHistory (hist ++ [⟨owner, .returnSite rep⟩]) r'.activations)
    (hstep : BoundaryStep ops atom hist r ⟨owner, .returnSite rep⟩ r') :
    owner.ticket.serial < r'.nextTicket := by
  have hcur := hstep.stack.current
  have hbr : (⟨owner, .returnSite rep⟩ : Label A p).bracket = some (.returnSite rep) := rfl
  rw [hbr] at hcur
  dsimp only [Resources.activations] at hcur
  generalize hst_eq : r.stack owner.lane = st at hcur
  generalize hst'_eq : r'.stack owner.lane = st' at hcur
  generalize hn_eq : r.nextTicket = n at hcur
  generalize hn'_eq : r'.nextTicket = n' at hcur
  have hsh : StackHistory (hist ++ [⟨owner, .returnSite rep⟩]) owner.lane n' st' :=
    hst'_eq ▸ hn'_eq ▸ hact.frames owner.lane
  cases hcur with
  | returnSite | returnCatchErr | returnOnceLockGetOrInit =>
    cases hsh with
    | cons _ hlt _ _ => exact hn'_eq ▸ hlt

/-- `FileState.Fresh` is preserved by every `BoundaryStep` and `BoundaryReplay`. -/
theorem cellStep_filesFresh {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos : Nat} {s t : CellState p} {l : Label A p}
    (hc : CellStep atom pos s l t) (hf : s.files.Fresh) : t.files.Fresh := by
  by_cases henv : ∃ e, l.observation = .envFile e
  · obtain ⟨e, hobs⟩ := henv
    obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
    simp only [CellEffect, hobs] at heff
    obtain ⟨files', ⟨_, hfr⟩, ht, _⟩ := heff
    have hfeq : t.files = files' := congrArg (fun c : CellState p => c.files) ht
    rw [hfeq]; exact hfr
  · by_cases hret : ∃ rep, l.observation = .returnSite rep
    · obtain ⟨rep, hobs⟩ := hret
      by_cases hfg : isFileGenSite rep.site = true
      · obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, hseff⟩ := heff
        obtain ⟨site, arg, val, tk⟩ := rep
        dsimp only at hfg hseff
        cases site with
        | fileOpen | fileSyncAll | bufNew | bufWriteAll | bufStreamPosition | bufSeek
        | bufFlush | bufIntoInner | fsRename | removeFile =>
          obtain ⟨fs', ⟨_, hfr⟩, ht, _⟩ := hseff
          have hfeq : t.files = fs' := congrArg (fun c : CellState p => c.files) ht
          rw [hfeq]; exact hfr
        | _ => cases hfg
      · have hfg0 : isFileGenSite rep.site = false := Bool.eq_false_iff.mpr hfg
        obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, hseff⟩ := heff
        rw [siteEffect_preserves_files_nonFile hseff hfg0]; exact hf
    · by_cases hdb : ∃ b0 h0, l.observation = .dropBuffer b0 h0
      · obtain ⟨b0, h0, hobs⟩ := hdb
        obtain ⟨_, heff, _⟩ := hc.heapAndAtomic
        simp only [CellEffect, hobs] at heff
        obtain ⟨_, _, fs', _, hfr, ht, _⟩ := heff
        have hfeq : t.files = fs' := congrArg (fun c : CellState p => c.files) ht
        rw [hfeq]; exact hfr
      · rw [cellStep_preserves_files_other hc (fun e h => henv ⟨e, h⟩) (fun r h => hret ⟨r, h⟩) (fun b0 h0 h => hdb ⟨b0, h0, h⟩)]
        exact hf

theorem boundaryReplay_filesFresh {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {hist steps : List (Label A p)} {r rEnd : Resources code p}
    (hrep : BoundaryReplay ops atom hist r steps rEnd) (hf : r.cells.files.Fresh) :
    rEnd.cells.files.Fresh := by
  induction hrep with
  | nil => exact hf
  | cons head _ ih => exact ih (cellStep_filesFresh head.cells hf)

/-- Splitting `mid` into `bufNew` / `encode` / `bufIntoInner` / `fileSyncAll` and completing the staging-window proof. -/
theorem writeBootstrap_mid_window {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p}
    {closures : PureClosures} {own : Option InputId} {draws : Draws}
    {owner : Activation p} {src : std.path.PathBuf} {dest : std.path.Path}
    {iSrc : Nat} {file file1 : std.fs.File} {cap : Usize} {bw bw1 : FileBufWriter}
    {tBn' tBii' tSy' tRn : Nat}
    {hist mid tail : List (Label A p)} {r0 rPre rRen : Resources code p}
    {pre_enc : Cursor Generated.signature} {cs_enc : Cursor pureSignature}
    {iRen : Nat} {content : List U8}
    (hdisc : FileDisciplinedCode code)
    (hfresh0 : r0.cells.files.Fresh)
    (hw0 : StagingWindowState code hist r0 owner src.bytes iSrc file.handle none)
    (hh0 : r0.cells.files.handles file.handle = some ⟨iSrc, 0, false⟩)
    (hc0 : r0.cells.files.inodes iSrc = some [])
    (henv_mid : EnvFilePreserves ops atom src.bytes iSrc hist r0 mid rPre)
    (hstep_ren : BoundaryStep ops atom (hist ++ mid) rPre
      ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), tRn⟩⟩ rRen)
    (hlt0 : owner.ticket.serial < r0.nextTicket)
    (hafter_pre : ∃ fr ∈ rPre.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false)
    (hmid_cur : cursorFor owner mid =
      ⟨.bufNew, (cap, file), bw, tBn'⟩ :: pre_enc ++
        [⟨.bufIntoInner, bw1, .Ok file1, tBii'⟩, ⟨.fileSyncAll, file1, .Ok (), tSy'⟩])
    (hreal_enc : RealizedBy Twin.fineOp pre_enc cs_enc [])
    (henc_sites : AllReplies (fun x => encodeSite x.site = true) cs_enc)
    (hnobuf : AllReplies (fun x => !isBufErr x) cs_enc)
    (hbw_imp : AllReplies sameBwReply cs_enc → bw1 = bw ∧ AllReplies (argBwEq bw) cs_enc)
    (hpaths_ren : rRen.cells.files.paths dest.bytes = some iRen)
    (hinodes_ren : rRen.cells.files.inodes iRen = some content)
    (hpages : ∀ {k : PageRecordKind} {arg : PureSite.Arg (.pagesGet k)}
      {reply : PureSite.Reply (.pagesGet k)} {tk : Nat} {pre_op : Cursor Generated.signature}
      {l1 seg' l2 : List (Label A p)},
      hist ++ mid ++ tail = l1 ++ seg' ++ l2 →
      cursorFor owner seg' = pre_op →
      (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op = ok (reply, []) →
      ∀ s0, ReplyOK closures own s0 ⟨.pagesGet k, arg, reply, tk⟩ s0) :
    ∃ sEnd, sEnd.bytes = content ∧
      SimpleReplies closures own ⟨draws, [], some ⟨[], 0⟩, none⟩ cs_enc ⟨draws, [], some sEnd, none⟩ := by
  -- Split `mid` at `bufNew`, `pre_enc`, `bufIntoInner`, `fileSyncAll`.
  obtain ⟨s_preBn, mid1, rfl, hcur_preBn, hcur_mid1⟩ := list_split_cursorFor_cons owner hmid_cur
  obtain ⟨s_enc, mid2, rfl, hcur_enc, hcur_mid2⟩ := list_split_cursorFor owner hcur_mid1
  obtain ⟨s_preBii, mid3, rfl, hcur_preBii, hcur_mid3⟩ := list_split_cursorFor_cons owner hcur_mid2
  obtain ⟨s_preSy, s_postSy, rfl, hcur_preSy, hcur_postSy⟩ := list_split_cursorFor_cons owner hcur_mid3
  -- Split `henv_mid` correspondingly.
  obtain ⟨r_preBn, henv_preBn, henv_1⟩ := henv_mid.split
  cases henv_1 with
  | @cons _ _ _ r_bn _ _ hstep_bn _ henv_1' =>
    obtain ⟨r_afterEnc, henv_enc, henv_2⟩ := henv_1'.split
    obtain ⟨r_preBii, henv_preBii, henv_3⟩ := henv_2.split
    cases henv_3 with
    | @cons _ _ _ r_bii _ _ hstep_bii _ henv_3' =>
      obtain ⟨r_preSy, henv_preSy, henv_4⟩ := henv_3'.split
      cases henv_4 with
      | @cons _ _ _ r_sy _ _ hstep_sy _ henv_postSy =>
        -- Propagate `hlt` forward and `hafter` backward.
        have hlt_preBn : owner.ticket.serial < r_preBn.nextTicket :=
          Nat.lt_of_lt_of_le hlt0 (boundaryReplay_nextTicket_le henv_preBn.toReplay)
        have hlt_bn : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt_preBn hstep_bn.stack.current.monotone
        have hlt_afterEnc : owner.ticket.serial < r_afterEnc.nextTicket :=
          Nat.lt_of_lt_of_le hlt_bn (boundaryReplay_nextTicket_le henv_enc.toReplay)
        have hlt_preBii : owner.ticket.serial < r_preBii.nextTicket :=
          Nat.lt_of_lt_of_le hlt_afterEnc (boundaryReplay_nextTicket_le henv_preBii.toReplay)
        have hlt_bii : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt_preBii hstep_bii.stack.current.monotone
        have hlt_preSy : owner.ticket.serial < r_preSy.nextTicket :=
          Nat.lt_of_lt_of_le hlt_bii (boundaryReplay_nextTicket_le henv_preSy.toReplay)
        have hlt_sy : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt_preSy hstep_sy.stack.current.monotone
        have hafter_sy := not_unwinding_backward_replay hlt_sy henv_postSy.toReplay hafter_pre
        have hafter_preSy := not_unwinding_backward_step hlt_preSy hstep_sy hafter_sy
        have hafter_bii := not_unwinding_backward_replay hlt_bii henv_preSy.toReplay hafter_preSy
        have hafter_preBii := not_unwinding_backward_step hlt_preBii hstep_bii hafter_bii
        have hafter_afterEnc := not_unwinding_backward_replay hlt_afterEnc henv_preBii.toReplay hafter_preBii
        have hafter_bn := not_unwinding_backward_replay hlt_bn henv_enc.toReplay hafter_afterEnc
        have hafter_preBn := not_unwinding_backward_step hlt_preBn hstep_bn hafter_bn
        -- (a) Across `s_preBn` (`activeBuf = none`).
        obtain ⟨hw_preBn, hh_preBn, hc_preBn, _⟩ := stagingWindow_replay_nonBuf hdisc hw0 henv_preBn hlt0 hafter_preBn
          (by rw [hcur_preBn]; intro _ h; cases h) (fun _ _ _ hab => by cases hab)
        -- (b) At `hstep_bn` (`.bufNew (cap, file) bw`).
        obtain ⟨_, heff_bn, _⟩ := hstep_bn.cells.heapAndAtomic
        simp only [CellEffect] at heff_bn
        obtain ⟨_, _, fs_bn, ⟨hfeff_bn, _⟩, ht_bn, _⟩ := heff_bn
        have hfeq_bn : _ = fs_bn := congrArg (fun c : CellState p => c.files) ht_bn
        obtain ⟨hbs_bn, _, hpaths_bn⟩ := bufNew_bufSink (hh_preBn.trans hh0) (hc_preBn.trans hc0) (hfeq_bn ▸ hfeff_bn)
        have hw_bn : StagingWindowState code (hist ++ s_preBn ++ [⟨owner, .returnSite ⟨.bufNew, (cap, file), bw, tBn'⟩⟩]) r_bn owner src.bytes iSrc file.handle (some bw.buffer) := by
          have hinv_bn := hw_preBn.inv.step hdisc hstep_bn
          obtain ⟨pois, last, hheld⟩ := hw_preBn.held
          obtain ⟨_, heff, _⟩ := hstep_bn.cells.heapAndAtomic
          simp only [CellEffect] at heff
          obtain ⟨_, _, hseff⟩ := heff
          have hmx := siteEffect_preserves_staging_mutex hseff (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          obtain ⟨hbw_eq, _, hfs_bn_eq⟩ := hfeff_bn
          have hbw_buf : bw.buffer = r_preBn.cells.files.nextBuffer := congrArg (fun w => w.buffer) hbw_eq
          refine ⟨hinv_bn, ⟨pois, last, by rw [hmx, hheld]⟩, by rw [hpaths_bn]; exact hw_preBn.pathSrc, ?_, ?_⟩
          · intro h' fh' hne hh'
            rw [hfeq_bn, hfs_bn_eq] at hh'
            exact hw_preBn.uniqInode h' fh' hne hh'
          · intro b pend hb
            rw [hfeq_bn, hfs_bn_eq] at hb; dsimp only at hb
            by_cases hbb : b = r_preBn.cells.files.nextBuffer
            · rw [hbb, hbw_buf]
            · simp only [hbb, ↓reduceIte] at hb
              have := hw_preBn.uniqBuf b pend hb; cases this
        -- (c) Prove `bw1 = bw` and `AllReplies (argBwEq bw) cs_enc` from `FineRowOK`.
        have hfine_enc := boundaryReplay_cursorFor_sameGenBwReply owner henv_enc.toReplay
        have hsame_bw := realizedBy_sameBwReply (hcur_enc ▸ hreal_enc) hfine_enc hnobuf
        obtain ⟨hbw1_eq, harg_bw⟩ := hbw_imp hsame_bw
        -- (d) Prove `owner` never runs `dropBuffer bw.buffer file.handle` in `s_enc ++ s_preBii` (since `bufIntoInner` needs `buffers bw.buffer = some _`).
        have hbuf_needed_bii : ∃ h0 pend0, r_preBii.cells.files.buffers bw.buffer = some (h0, pend0) := by
          obtain ⟨_, heff_bii, _⟩ := hstep_bii.cells.heapAndAtomic
          simp only [CellEffect] at heff_bii
          obtain ⟨_, _, fs_bii, ⟨hfeff_bii, _⟩, _, _⟩ := heff_bii
          obtain ⟨_, mid_bii, ⟨h0, pend0, hbuf0, _⟩, _⟩ := hfeff_bii
          rw [hbw1_eq] at hbuf0
          exact ⟨h0, pend0, hbuf0⟩
        have hfresh_bn : r_bn.cells.files.Fresh :=
          boundaryReplay_filesFresh (henv_preBn.toReplay.append (.cons hstep_bn (.nil _ _))) hfresh0
        have hnoDrop_enc_preBii : ∀ l ∈ (s_enc ++ s_preBii), l.observation = .dropBuffer bw.buffer file.handle → False := by
          intro l hl hobs
          obtain ⟨s1, s2, hs_eq⟩ := List.mem_iff_append.mp hl
          have hrep_both : BoundaryReplay ops atom _ _ (s_enc ++ s_preBii) r_preBii :=
            henv_enc.toReplay.append henv_preBii.toReplay
          rw [hs_eq] at hrep_both
          obtain ⟨r_d1, hrep_d1, hrep_d2⟩ := hrep_both.split
          cases hrep_d2 with
          | @cons _ _ _ r_d2 _ _ hstep_d hrep_d3 =>
            have hfresh_d1 : r_d1.cells.files.Fresh := boundaryReplay_filesFresh hrep_d1 hfresh_bn
            obtain ⟨_, heff_d, _⟩ := hstep_d.cells.heapAndAtomic
            simp only [CellEffect, hobs] at heff_d
            obtain ⟨_, _, fs_d, hdb_d, _, ht_d, _⟩ := heff_d
            have hfeq_d : _ = fs_d := congrArg (fun c : CellState p => c.files) ht_d
            obtain ⟨pend_d, fh_d, mid_d, hbuf_d, hh_d, hmid_d, hfs_d⟩ := hdb_d
            have hblt_d1 : bw.buffer < r_d1.cells.files.nextBuffer := hfresh_d1.buffer_lt hbuf_d
            have hnb_mid : mid_d.nextBuffer = r_d1.cells.files.nextBuffer := by
              rcases hmid_d with hfa_d | ⟨hagr_d, _⟩
              · exact (FileState.flushAll_fields hbuf_d hh_d hfa_d).1
              · exact hagr_d.2.2.2.2.2.2
            have hblt_after : bw.buffer < r_d2.cells.files.nextBuffer := by rw [hfeq_d, hfs_d]; dsimp only; rw [hnb_mid]; exact hblt_d1
            have hnone_after : r_d2.cells.files.buffers bw.buffer = none := by rw [hfeq_d, hfs_d]; simp
            have hinv_d1 := hw_bn.inv.replay hdisc hrep_d1
            have hinv_d2 := hinv_d1.step hdisc hstep_d
            have hlt_d1 : owner.ticket.serial < r_d1.nextTicket :=
              Nat.lt_of_lt_of_le hlt_bn (boundaryReplay_nextTicket_le hrep_d1)
            have hlt_d2 : owner.ticket.serial < _ := Nat.lt_of_lt_of_le hlt_d1 hstep_d.stack.current.monotone
            obtain ⟨pre_enc', hpe_eq, hpe_ok⟩ := realizedBy_encodeSite_noBufErr hreal_enc henc_sites hnobuf
            have hpe_eq' : pre_enc = pre_enc' := hpe_eq.trans (List.append_nil _)
            have hcur_both : cursorFor owner (s_enc ++ s_preBii) = pre_enc := by
              rw [cursorFor_append_eq, hcur_enc, hcur_preBii, List.append_nil]
            have hcur_split : cursorFor owner (s_enc ++ s_preBii) = cursorFor owner s1 ++ cursorFor owner [l] ++ cursorFor owner s2 := by
              rw [hs_eq, show l :: s2 = [l] ++ s2 from rfl]
              simp only [cursorFor_append_eq, List.append_assoc]
            have hnoUnl_all : ∀ g ∈ cursorFor owner (s_enc ++ s_preBii), g.site ≠ .mutexUnlock .staging := by
              intro g hg; rw [hcur_both, hpe_eq'] at hg; exact (hpe_ok g hg).2
            have hnoErr_all : ∀ g ∈ cursorFor owner (s_enc ++ s_preBii), isGenBufErr g = false := by
              intro g hg; rw [hcur_both, hpe_eq'] at hg; exact (hpe_ok g hg).1
            have hafter_d2 := not_unwinding_backward_replay hlt_d2 hrep_d3 hafter_preBii
            have hafter_d1 := not_unwinding_backward_step hlt_d1 hstep_d hafter_d2
            have hheld_d1 := stagingMutex_held_replay hdisc hw_bn.inv hw_bn.held hrep_d1 hlt_bn hafter_d1
              (fun g hg => hnoUnl_all g (by rw [hcur_split]; exact List.mem_append_left _ (List.mem_append_left _ hg)))
            have hnotUnw_d2 := stackHistory_all_not_unwinding hinv_d2.actHist hafter_d2
            have hheld_d2 := stagingMutex_held_step hinv_d1 hheld_d1 hstep_d hnotUnw_d2
              (fun rep hl => by rw [hl] at hobs; cases hobs)
            have ⟨_, hnone_bii⟩ := boundaryReplay_buffer_none_preserved hdisc hinv_d2 hheld_d2 hrep_d3 hlt_d2 hafter_preBii
              (fun g hg => hnoUnl_all g (by rw [hcur_split]; exact List.mem_append_right _ hg))
              (fun g hg => hnoErr_all g (by rw [hcur_split]; exact List.mem_append_right _ hg))
              hblt_after hnone_after
            obtain ⟨h0, pend0, hsome_bii⟩ := hbuf_needed_bii
            rw [hnone_bii] at hsome_bii; cases hsome_bii
        -- (e) Run `encode_lockstep` across `s_enc`!
        obtain ⟨sEnd, hbs_enc, hw_afterEnc, hsr_enc⟩ := encode_lockstep (closures := closures) (own := own)
          (draws := draws) (later := s_preBii ++ ⟨owner, .returnSite ⟨.bufIntoInner, bw1, .Ok file1, tBii'⟩⟩ ::
            (s_preSy ++ ⟨owner, .returnSite ⟨.fileSyncAll, file1, .Ok (), tSy'⟩⟩ :: s_postSy) ++ tail)
          hdisc hw_bn hbs_bn henv_enc hlt_bn hafter_afterEnc
          (fun l hl hobs => hnoDrop_enc_preBii l (List.mem_append_left _ hl) hobs)
          (hcur_enc ▸ hreal_enc) henc_sites hnobuf harg_bw
          (fun heq => hpages (by simpa [List.append_assoc] using heq))
        -- (f) Across `s_preBii` (`activeBuf = some bw.buffer`).
        obtain ⟨hw_preBii, hh_preBii, hi_preBii, hb_preBii⟩ := stagingWindow_replay_nonBuf hdisc hw_afterEnc henv_preBii
          hlt_afterEnc hafter_preBii (by rw [hcur_preBii]; intro _ h; cases h)
          (fun l hl b hab hobs => hnoDrop_enc_preBii l (List.mem_append_right _ hl) (by cases hab; exact hobs))
        have hbs_preBii := bufSink_of_nonBuf hbs_enc hh_preBii hi_preBii hb_preBii
        -- (g) At `hstep_bii` (`.bufIntoInner bw (.Ok file1)`): flushes `sEnd.bytes` into `inodes iSrc` and clears `buffers bw.buffer`.
        obtain ⟨_, heff_bii, _⟩ := hstep_bii.cells.heapAndAtomic
        simp only [CellEffect] at heff_bii
        obtain ⟨_, _, fs_bii, ⟨hfeff_bii, _⟩, ht_bii, _⟩ := heff_bii
        have hfeq_bii : _ = fs_bii := congrArg (fun c : CellState p => c.files) ht_bii
        obtain ⟨hi_bii, hpaths_bii⟩ := bufIntoInner_ok_bufSink (congrArg (fun w => w.buffer) hbw1_eq) hbs_preBii (hfeq_bii ▸ hfeff_bii)
        have hw_bii : StagingWindowState code (hist ++ s_preBn ++ [⟨owner, .returnSite ⟨.bufNew, (cap, file), bw, tBn'⟩⟩] ++ s_enc ++ s_preBii ++ [⟨owner, .returnSite ⟨.bufIntoInner, bw1, .Ok file1, tBii'⟩⟩]) r_bii owner src.bytes iSrc file.handle none := by
          have hinv_bii := hw_preBii.inv.step hdisc hstep_bii
          obtain ⟨pois, last, hheld⟩ := hw_preBii.held
          obtain ⟨_, heff, _⟩ := hstep_bii.cells.heapAndAtomic
          simp only [CellEffect] at heff
          obtain ⟨_, _, hseff⟩ := heff
          have hmx := siteEffect_preserves_staging_mutex hseff (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          obtain ⟨_, mid_bii, hfa_bii, hfs_bii_eq⟩ := hfeff_bii
          rw [hbw1_eq] at hfa_bii hfs_bii_eq
          obtain ⟨pend1, fh1, _, hb_bs, hh_bs, _, _, _, _⟩ := hbs_preBii
          obtain ⟨_, hhj, _, hbc⟩ := FileState.flushAll_fields hb_bs hh_bs hfa_bii
          refine ⟨hinv_bii, ⟨pois, last, by rw [hmx, hheld]⟩, by rw [hpaths_bii]; exact hw_preBii.pathSrc, ?_, ?_⟩
          · intro h' fh' hne hh'
            rw [hfeq_bii, hfs_bii_eq] at hh'; dsimp only at hh'
            rw [hhj h' hne] at hh'
            exact hw_preBii.uniqInode h' fh' hne hh'
          · intro b pend hb
            rw [hfeq_bii, hfs_bii_eq] at hb; dsimp only at hb
            by_cases hbb : b = bw.buffer
            · simp [hbb] at hb
            · simp only [hbb, ↓reduceIte] at hb
              rw [hbc b hbb] at hb
              have := hw_preBii.uniqBuf b pend hb
              exact absurd (Option.some.inj this) hbb
        -- (h) Across `s_preSy` (`activeBuf = none`).
        obtain ⟨hw_preSy, _, hi_preSy, _⟩ := stagingWindow_replay_nonBuf hdisc hw_bii henv_preSy hlt_bii hafter_preSy
          (by rw [hcur_preSy]; intro _ h; cases h) (fun _ _ _ hab => by cases hab)
        -- (i) At `hstep_sy` (`.fileSyncAll file1 (.Ok ())`): `fs' = fs`.
        obtain ⟨_, heff_sy, _⟩ := hstep_sy.cells.heapAndAtomic
        simp only [CellEffect] at heff_sy
        obtain ⟨_, _, fs_sy, ⟨hfeff_sy, _⟩, ht_sy, _⟩ := heff_sy
        have hfeq_sy : _ = r_preSy.cells.files := (congrArg (fun c : CellState p => c.files) ht_sy).trans hfeff_sy
        have hw_sy : StagingWindowState code (hist ++ s_preBn ++ [⟨owner, .returnSite ⟨.bufNew, (cap, file), bw, tBn'⟩⟩] ++ s_enc ++ s_preBii ++ [⟨owner, .returnSite ⟨.bufIntoInner, bw1, .Ok file1, tBii'⟩⟩] ++ s_preSy ++ [⟨owner, .returnSite ⟨.fileSyncAll, file1, .Ok (), tSy'⟩⟩]) r_sy owner src.bytes iSrc file.handle none := by
          have hinv_sy := hw_preSy.inv.step hdisc hstep_sy
          obtain ⟨pois, last, hheld⟩ := hw_preSy.held
          obtain ⟨_, heff, _⟩ := hstep_sy.cells.heapAndAtomic
          simp only [CellEffect] at heff
          obtain ⟨_, _, hseff⟩ := heff
          have hmx := siteEffect_preserves_staging_mutex hseff (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          exact ⟨hinv_sy, ⟨pois, last, by rw [hmx, hheld]⟩, by rw [hfeq_sy]; exact hw_preSy.pathSrc,
            fun h' fh' hne hh' => hw_preSy.uniqInode h' fh' hne (by rw [← hfeq_sy]; exact hh'),
            fun b pend hb => hw_preSy.uniqBuf b pend (by rw [← hfeq_sy]; exact hb)⟩
        -- (j) Across `s_postSy` (`activeBuf = none`).
        obtain ⟨hw_pre, _, hi_postSy, _⟩ := stagingWindow_replay_nonBuf hdisc hw_sy henv_postSy hlt_sy hafter_pre
          (by rw [hcur_postSy]; intro _ h; cases h) (fun _ _ _ hab => by cases hab)
        have hi_pre : rPre.cells.files.inodes iSrc = some sEnd.bytes :=
          hi_postSy.trans ((congrArg (fun fs : FileState => fs.inodes iSrc) hfeq_sy).trans (hi_preSy.trans hi_bii))
        -- (k) At `hstep_ren` (`.fsRename (src, dest) (.Ok ())`): `dest` maps to `iSrc`, whose content is `sEnd.bytes`!
        obtain ⟨_, heff_ren, _⟩ := hstep_ren.cells.heapAndAtomic
        simp only [CellEffect] at heff_ren
        obtain ⟨_, _, fs_ren, ⟨hfeff_ren, _⟩, ht_ren, _⟩ := heff_ren
        have hfeq_ren : rRen.cells.files = fs_ren := congrArg (fun c : CellState p => c.files) ht_ren
        obtain ⟨i_r, hp_r, hfs_ren_eq⟩ := hfeff_ren
        rw [hw_pre.pathSrc] at hp_r; cases hp_r
        have hdest_iSrc : rRen.cells.files.paths dest.bytes = some iSrc := by
          rw [hfeq_ren, hfs_ren_eq]
          split
          · rename_i hsame; exact hsame
          · simp
        have hinodes_eq : rRen.cells.files.inodes = rPre.cells.files.inodes := by
          rw [hfeq_ren, hfs_ren_eq]
          split <;> rfl
        rw [hdest_iSrc] at hpaths_ren; cases hpaths_ren
        rw [hinodes_eq, hi_pre] at hinodes_ren; cases hinodes_ren
        exact ⟨sEnd, rfl, hsr_enc⟩

/-- Extracting `.staging` lock ownership and fresh staging-file state at `r0` after `preOpen ++ [openLbl]`. -/
theorem writeBootstrap_open_window {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p} {H0 : A.State}
    {base rEnter rPreOpen r0 : Resources code p}
    {owner : Activation p} {front preOpen : List (Label A p)}
    {src : std.path.PathBuf} {opts : std.fs.OpenOptions} {file : std.fs.File} {tOpen iSrc : Nat}
    {pre_reg : Cursor Generated.signature}
    {m : std.sync.poison.mutex.Mutex Unit}
    {rLock : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit))}
    {pid : U32} {tLn' tLk' tPid : Nat}
    (hstart : ProcessStart base H0)
    (hdisc : FileDisciplinedCode code)
    (hrepF : BoundaryReplay ops atom [] base front rEnter)
    (hrepP : BoundaryReplay ops atom front rEnter preOpen rPreOpen)
    (hstep_open : BoundaryStep ops atom (front ++ preOpen) rPreOpen
      ⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok file, tOpen⟩⟩ r0)
    (hpreOpen_cur : cursorFor owner preOpen =
      pre_reg ++ [⟨.mutexNew .staging, (), m, tLn'⟩, ⟨.mutexLock .staging, m, rLock, tLk'⟩,
        ⟨.processId, (), pid, tPid⟩])
    (hcreate_new : opts.createNewFlag = true)
    (happ : opts.appendFlag = false)
    (hpath_src0 : r0.cells.files.paths src.bytes = some iSrc)
    (hafter_0 : ∃ fr ∈ r0.stack owner.lane, fr.activation = owner ∧ fr.unwinding = false) :
    StagingWindowState code (front ++ preOpen ++ [⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok file, tOpen⟩⟩])
      r0 owner src.bytes iSrc file.handle none ∧
    r0.cells.files.handles file.handle = some ⟨iSrc, 0, false⟩ ∧
    r0.cells.files.inodes iSrc = some [] ∧
    r0.cells.files.Fresh ∧
    owner.ticket.serial < r0.nextTicket := by
  set openLbl : Label A p := ⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok file, tOpen⟩⟩
  have hinv_start := StagingInv.start hstart
  have hinv_enter := hinv_start.replay hdisc hrepF
  have hinv_preOpen := hinv_enter.replay hdisc hrepP
  have hinv0 := hinv_preOpen.step hdisc hstep_open
  have hlt0 := returnSite_owner_serial_lt hinv0.actHist hstep_open
  have hheld0 : ∃ pois last, r0.cells.stdMutexes.entries .staging 0 =
      some ⟨(), some (actKey owner, false), pois, last⟩ := by
    obtain ⟨s_reg, s_postReg, hpreOpen_eq1, _, hcur_postReg⟩ :=
      list_split_cursorFor owner hpreOpen_cur
    obtain ⟨s_preLn, s_afterLn, hpostReg_eq, _, hcur_afterLn⟩ :=
      list_split_cursorFor_cons owner hcur_postReg
    obtain ⟨s_preLk, s_afterLk, hafterLn_eq, _, hcur_afterLk⟩ :=
      list_split_cursorFor_cons owner hcur_afterLn
    have hrepP' := hrepP
    rw [hpreOpen_eq1, hpostReg_eq, hafterLn_eq] at hrepP'
    obtain ⟨r_sreg, hrep_sreg, hrep_p1⟩ := hrepP'.split
    obtain ⟨r_preLn, hrep_preLn, hrep_p2⟩ := hrep_p1.split
    cases hrep_p2 with
    | cons hstep_ln hrep_p3 =>
      obtain ⟨r_preLk, hrep_preLk, hrep_p4⟩ := hrep_p3.split
      cases hrep_p4 with
      | @cons _ _ _ r_lk _ _ hstep_lk hrep_afterLk =>
        have hinv_preLk := (((hinv_enter.replay hdisc hrep_sreg).replay hdisc hrep_preLn).step hdisc hstep_ln).replay hdisc hrep_preLk
        have hinv_lk := hinv_preLk.step hdisc hstep_lk
        have hlt_lk := returnSite_owner_serial_lt hinv_lk.actHist hstep_lk
        obtain ⟨_, heff_lk, _⟩ := hstep_lk.cells.heapAndAtomic
        simp only [CellEffect] at heff_lk
        obtain ⟨_, _, cell_lk, c'_lk, pois_lk, last_lk, hc_lk, hacq_lk, _, ht_lk, _⟩ := heff_lk
        have hcz := hinv_preLk.onlyZero m.cell cell_lk hc_lk
        have hheld_lk : ∃ pois last, r_lk.cells.stdMutexes.entries .staging 0 = some ⟨(), some (actKey owner, false), pois, last⟩ := by
          simp only [Mutex.acquire, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hacq_lk
          obtain ⟨_, _, hres_lk⟩ := hacq_lk
          have hlast_eq : last_lk = { cell_lk with holder := some (actKey owner, false) } := (Prod.mk.inj hres_lk).2.symm
          refine ⟨cell_lk.poisoned, cell_lk.lastRelease, ?_⟩
          rw [congrArg CellState.stdMutexes ht_lk, hlast_eq, hcz]; dsimp only
          simp [StdMutexState.set]
        have hrep_lk_to_0 : BoundaryReplay ops atom _ _ (s_afterLk ++ [openLbl]) r0 :=
          hrep_afterLk.append (.cons (by simpa [List.append_assoc, hpreOpen_eq1, hpostReg_eq, hafterLn_eq] using hstep_open) (.nil _ _))
        exact stagingMutex_held_replay hdisc hinv_lk hheld_lk hrep_lk_to_0 hlt_lk hafter_0 (by
          intro g hg hsite
          rw [cursorFor_append_eq, hcur_afterLk] at hg
          simp only [cursorFor, directReply, openLbl, List.filterMap_cons, List.filterMap_nil,
            ↓reduceIte, List.mem_append, List.mem_singleton] at hg
          rcases hg with rfl | rfl <;> cases hsite)
  obtain ⟨_, heff_open, _⟩ := hstep_open.cells.heapAndAtomic
  simp only [CellEffect] at heff_open
  obtain ⟨_, _, fs_open, ⟨hfeff_open, hfresh_open⟩, ht_open, _⟩ := heff_open
  have hfeq_open : r0.cells.files = fs_open := congrArg (fun c : CellState p => c.files) ht_open
  obtain ⟨inode_o, bound_o, content_o, hcond_o, hfh_o, hfs_open_eq⟩ := hfeff_open
  simp only [hcreate_new, ↓reduceIte] at hcond_o
  obtain ⟨_, rfl, rfl, rfl⟩ := hcond_o
  have hiSrc_eq : iSrc = rPreOpen.cells.files.nextInode := by
    rw [hfeq_open, hfs_open_eq] at hpath_src0; simp at hpath_src0; exact hpath_src0.symm
  subst hiSrc_eq
  have hh0 : r0.cells.files.handles file.handle = some ⟨rPreOpen.cells.files.nextInode, 0, false⟩ := by
    rw [hfeq_open, hfs_open_eq, hfh_o, happ]; simp
  have hc0 : r0.cells.files.inodes rPreOpen.cells.files.nextInode = some [] := by
    rw [hfeq_open, hfs_open_eq]; simp
  have hfresh_preOpen : rPreOpen.cells.files.Fresh :=
    boundaryReplay_filesFresh (hrepF.append hrepP) hstart.files
  refine ⟨⟨by simpa [List.append_assoc] using hinv0, hheld0, hpath_src0, ?_, ?_⟩, hh0, hc0, hfeq_open ▸ hfresh_open, hlt0⟩
  · intro h' fh' hne hh'
    rw [hfeq_open, hfs_open_eq] at hh'; dsimp only at hh'
    rw [← hfh_o] at hh'; simp only [hne, ↓reduceIte] at hh'
    exact Nat.ne_of_lt (hfresh_preOpen.2.2.2.2.1 h' fh' hh')
  · intro b pend hb
    rw [hfeq_open, hfs_open_eq] at hb; dsimp only at hb
    have hlt_h := hfresh_preOpen.2.2.2.2.2 b file.handle pend hb
    rw [hfh_o] at hlt_h
    exact absurd hlt_h (Nat.lt_irrefl _)

/-- Suffix-stripping for one `Body.step`. -/
theorem body_step_drop_suffix {σ : Signature} {α : Type} (b : Body σ α) (f : b.Frame)
    {pre mid suf : Cursor σ} {x : Sum α b.Frame}
    (h : b.step f (pre ++ suf) = ok (x, mid ++ suf)) :
    b.step f pre = ok (x, mid) := by
  unfold Body.step at h ⊢
  cases hn : b.next f with
  | reduce next =>
    simp only [hn, pureCore] at h ⊢
    obtain ⟨hx, hq⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [hx, List.append_cancel_right hq]
  | done v =>
    simp only [hn, pureCore] at h ⊢
    obtain ⟨hx, hq⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [hx, List.append_cancel_right hq]
  | read site arg resume =>
    simp only [hn, bindCore] at h ⊢
    obtain ⟨⟨v, r1⟩, h1, h2⟩ := bind_eq_ok h
    unfold pureCore at h2
    obtain ⟨hx, hq⟩ := Prod.mk.inj (Result.ok_injective h2)
    subst hq
    obtain ⟨t, hpre_eq⟩ := (takeReply_ok_iff _ _ _ _ _).1 h1
    cases pre with
    | nil =>
      have hlen := congrArg List.length hpre_eq
      simp at hlen; omega
    | cons y pre' =>
      simp only [List.cons_append] at hpre_eq
      obtain ⟨hy, htail⟩ := List.cons.inj hpre_eq
      have hmid_eq : pre' = mid := List.append_cancel_right htail
      subst hy; subst hmid_eq
      have htake : takeReply site arg (⟨site, arg, v, t⟩ :: pre') = ok (v, pre') :=
        (takeReply_ok_iff _ _ _ _ _).2 ⟨t, rfl⟩
      rw [htake]; simp [pureCore, hx]
  | fail e => simp [hn] at h
  | diverge => simp [hn] at h
  | unwind e => simp [hn] at h
  | abort e => simp [hn] at h

def BodyEvalAt {σ : Signature} {α : Type} (b : Body σ α) (f : b.Frame) (q : Cursor σ) (a : α) (r : Cursor σ) : Prop :=
  b.eval f q = ok (a, r)

/-- Suffix-stripping for `Body.eval`. -/
theorem body_eval_drop_suffix_aux {σ : Signature} {α : Type} (b : Body σ α) :
    ∀ (f : b.Frame) (q : Cursor σ) (a : α) (rest : Cursor σ),
    b.eval f q = ok (a, rest) →
    rest <:+ q ∧ (∀ (pre mid suf : Cursor σ), q = pre ++ suf → rest = mid ++ suf → BodyEvalAt b f pre a mid) := by
  unfold Body.eval
  partial_induct repeatCore
  intro loop ih f q a rest run
  obtain ⟨⟨op, r1⟩, hstep, hcont⟩ := bind_eq_ok run
  have hstep_suf := Body.step_suffix b f hstep
  cases op with
  | inl out =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcont)
    refine ⟨hstep_suf, fun pre mid suf hq hrest => ?_⟩
    subst hq; subst hrest
    have hs := body_step_drop_suffix b f hstep
    dsimp only [BodyEvalAt, Body.eval]
    rw [repeatCore.eq_def]; simp [hs]
  | inr g =>
    obtain ⟨hsuf_cont, hdrop_cont⟩ := ih g r1 a rest hcont
    refine ⟨hsuf_cont.trans hstep_suf, fun pre mid suf hq hrest => ?_⟩
    subst hq; subst hrest
    obtain ⟨u, hu⟩ := hsuf_cont
    have hr1_eq : r1 = (u ++ mid) ++ suf := by rw [← hu, List.append_assoc]
    rw [hr1_eq] at hstep
    have hs := body_step_drop_suffix b f hstep
    have hnext : b.eval g (u ++ mid) = ok (a, mid) := hdrop_cont (u ++ mid) mid suf hr1_eq rfl
    dsimp only [BodyEvalAt, Body.eval] at hnext ⊢
    rw [repeatCore.eq_def]; simp [hs, hnext]

theorem body_eval_drop_suffix {σ : Signature} {α : Type} (b : Body σ α) (f : b.Frame)
    (pre mid suf : Cursor σ) (a : α) (h : b.eval f (pre ++ suf) = ok (a, mid ++ suf)) :
    b.eval f pre = ok (a, mid) :=
  (body_eval_drop_suffix_aux b f (pre ++ suf) a (mid ++ suf) h).2 pre mid suf rfl rfl

/-- Suffix-stripping for `RealizedBy`. -/
theorem realizedBy_drop_suffix {σ τ : Signature} {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {pre suf : Cursor τ} {cs : Cursor σ}
    (h : RealizedBy op (pre ++ suf) cs suf) : RealizedBy op pre cs [] := by
  induction cs generalizing pre with
  | nil =>
    generalize hq : pre ++ suf = q0 at h
    cases h
    have hp : pre = [] := List.append_cancel_right (hq.trans (List.nil_append suf).symm)
    subst hp; exact .nil []
  | cons x cs' ih =>
    generalize hq : pre ++ suf = q0 at h
    cases h with
    | @cons k a v t _ mid _ _ run tail =>
      subst hq
      have hsuf_tail : suf <:+ mid := by
        clear run ih
        induction tail with
        | nil => exact List.suffix_refl _
        | cons r0 _ iht => exact List.IsSuffix.trans iht (Body.eval_suffix _ _ _ _ _ r0)
      obtain ⟨u, hu⟩ := hsuf_tail
      rw [← hu] at run tail
      exact .cons (body_eval_drop_suffix _ _ pre u suf v run) (ih tail)

/-- Master ABI-polymorphic theorem closing relied `writeBootstrap` publication (`m6_writeBootstrap_relied_replies`). -/
theorem writeBootstrap_relied_replies {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {atom : AtomicExecution p} {H0 : A.State}
    {base now : Resources code p} {closures : PureClosures} {own : Option InputId}
    {owner : Activation p} {c : A.Call} {args : A.Args c} {ret : A.Return c} {out : A.Writeback c args ret}
    {prior inner later : List (Label A p)}
    {inp : parse.Input} {dest : std.path.Path}
    {secs : Slice (U32 × Array U8 32#usize)} {tc : Array U8 32#usize}
    {cs : Cursor pureSignature} (draws : Draws)
    (hstart : ProcessStart base H0)
    (hdisc : FileDisciplinedCode code)
    (hcs : (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).eval
      (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry cs = ok (.Ok (), []))
    (hreal : RealizedBy Twin.fineOp
      (cursorFor owner (prior ++ ⟨owner, .enterABI c args⟩ :: inner)) cs [])
    {before after : List (Label A p)} {src : std.path.PathBuf} {tRen : Nat}
    {rRen : Resources code p} {iRen : Nat} {content : List U8}
    (hinner_split : inner = before ++ ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), tRen⟩⟩ :: after)
    (hpaths_ren : rRen.cells.files.paths dest.bytes = some iRen)
    (hinodes_ren : rRen.cells.files.inodes iRen = some content)
    {preOpen mid : List (Label A p)} {opts : std.fs.OpenOptions} {fOpen : std.fs.File} {tOpen : Nat}
    {r0 rPre : Resources code p} {iSrc : Nat}
    (hbefore_split : before = preOpen ++ ⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok fOpen, tOpen⟩⟩ :: mid)
    (hcreate_new : opts.createNewFlag = true)
    (hrep0 : BoundaryReplay ops atom [] base
      ((prior ++ [⟨owner, .enterABI c args⟩]) ++ preOpen ++
        [⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok fOpen, tOpen⟩⟩]) r0)
    (hpath_src0 : r0.cells.files.paths src.bytes = some iSrc)
    (henv_mid : EnvFilePreserves ops atom src.bytes iSrc
      ((prior ++ [⟨owner, .enterABI c args⟩]) ++ preOpen ++
        [⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok fOpen, tOpen⟩⟩]) r0 mid rPre)
    (hstep_ren : BoundaryStep ops atom ((prior ++ [⟨owner, .enterABI c args⟩]) ++ before) rPre
      ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), tRen⟩⟩ rRen)
    (hrep_tail : BoundaryReplay ops atom
      ((prior ++ [⟨owner, .enterABI c args⟩]) ++ before ++
        [⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), tRen⟩⟩]) rRen
      (after ++ ⟨owner, .leaveABI c args ret out⟩ :: later) now)
    (hpages : ∀ {k : PageRecordKind} {arg : PureSite.Arg (.pagesGet k)}
      {reply : PureSite.Reply (.pagesGet k)} {tk : Nat} {pre_op : Cursor Generated.signature}
      {l1 seg' l2 : List (Label A p)},
      prior ++ ⟨owner, .enterABI c args⟩ :: (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later) = l1 ++ seg' ++ l2 →
      cursorFor owner seg' = pre_op →
      (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op = ok (reply, []) →
      ∀ s0, ReplyOK closures own s0 ⟨.pagesGet k, arg, reply, tk⟩ s0) :
    ∃ staged',
      SimpleReplies closures own ⟨draws, [], none, none⟩ cs
        ⟨draws, [], staged', some content⟩ := by
  set front : List (Label A p) := prior ++ [⟨owner, .enterABI c args⟩]
  set openLbl : Label A p := ⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok fOpen, tOpen⟩⟩
  set renLbl : Label A p := ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), tRen⟩⟩
  have hfront_inner : prior ++ ⟨owner, .enterABI c args⟩ :: inner = front ++ inner := by
    simp [front, List.append_assoc]
  -- 1. Decompose `cs`.
  obtain ⟨cs_reg, cs_enc, m, rLock, guard, staged, file, file1, bw, bw1, cap,
    tLn, tLk, tSc, tBn, tBii, tSy, tRn, tUn, hcs_eq, hreg_sites, henc_sites, hnobuf, hbw_imp⟩ :=
    write_bootstrap_ok_decompose hcs
  -- 2. Split `hrep0` into `front`, `preOpen`, `openLbl`.
  have h1 : front ++ preOpen ++ [openLbl] = front ++ (preOpen ++ [openLbl]) := by simp [List.append_assoc]
  have hrep0' := hrep0
  rw [h1] at hrep0'
  obtain ⟨rEnter, hrepF, hrepPO⟩ := hrep0'.split
  obtain ⟨rPreOpen, hrepP, hrepO⟩ := hrepPO.split
  cases hrepO with
  | cons hstep_open hnilO =>
    cases hnilO
    have hstep_open' : BoundaryStep ops atom (front ++ preOpen) rPreOpen openLbl r0 := by
      simpa [List.append_assoc] using hstep_open
    have hcur_front : cursorFor owner front = [] := by
      obtain ⟨rPrior, hrepPrior, hrepE⟩ := hrepF.split
      cases hrepE with
      | cons hstE hnilE =>
        cases hnilE
        have hpr := cursorFor_prior_nil hstart hrepPrior hstE
        rw [show front = prior ++ [⟨owner, .enterABI c args⟩] from rfl, cursorFor_append_eq, hpr, List.nil_append]
        rfl
    have hcur_inner : cursorFor owner (prior ++ ⟨owner, .enterABI c args⟩ :: inner) = cursorFor owner inner := by
      rw [hfront_inner, cursorFor_append_eq, hcur_front, List.nil_append]
    rw [hcur_inner, hcs_eq] at hreal
    -- 3. Unpack `RealizedBy` along `hcs_eq`.
    simp only [List.append_assoc] at hreal
    obtain ⟨q1, hreal_reg, hreal_rest1⟩ := realizedBy_append_split hreal
    simp only [List.cons_append, List.nil_append] at hreal_rest1
    cases hreal_rest1 with
    | cons runLn hreal_rest2 =>
      cases hreal_rest2 with
      | cons runLk hreal_rest3 =>
        cases hreal_rest3 with
        | cons runSc hreal_rest4 =>
          cases hreal_rest4 with
          | cons runBn hreal_enc_tail =>
            obtain ⟨q_after_enc, hreal_enc, hreal_tail⟩ := realizedBy_append_split hreal_enc_tail
            cases hreal_tail with
            | cons runBii hreal_t1 =>
              cases hreal_t1 with
              | cons runSy hreal_t2 =>
                cases hreal_t2 with
                | cons runRn hreal_t3 =>
                  cases hreal_t3 with
                  | cons runUn hreal_nil =>
                    cases hreal_nil
                    obtain ⟨tLn', hq1⟩ := gread_ok runLn
                    obtain ⟨tLk', hq2⟩ := gread_ok runLk
                    obtain ⟨pid, tPid, tOpen', opts', hq3, _, happ'⟩ := stagedCreate_fine_ok runSc
                    obtain ⟨tBn', hq4⟩ := gread_ok runBn
                    obtain ⟨tBii', hq5⟩ := gread_ok runBii
                    obtain ⟨tSy', hq6⟩ := gread_ok runSy
                    obtain ⟨tRn', hq7⟩ := gread_ok runRn
                    obtain ⟨tUn', hq8⟩ := gread_ok runUn
                    obtain ⟨pre_reg, hcur_reg_eq, hpre_reg_sites⟩ := realizedBy_regSite_consumed hreal_reg hreg_sites
                    obtain ⟨pre_enc, hcur_enc_eq, hpre_enc_sites⟩ := realizedBy_encodeSite_consumed hreal_enc henc_sites
                    have hcur_full : cursorFor owner inner =
                        (pre_reg ++ [⟨.mutexNew .staging, (), m, tLn'⟩, ⟨.mutexLock .staging, m, rLock, tLk'⟩,
                          ⟨.processId, (), pid, tPid⟩]) ++
                        ⟨.fileOpen, (staged.path, opts'), .Ok file, tOpen'⟩ ::
                        (⟨.bufNew, (cap, file), bw, tBn'⟩ :: pre_enc ++
                          [⟨.bufIntoInner, bw1, .Ok file1, tBii'⟩, ⟨.fileSyncAll, file1, .Ok (), tSy'⟩]) ++
                        ⟨.fsRename, (staged.path, dest), .Ok (), tRn'⟩ ::
                        [⟨.mutexUnlock .staging, guard, (), tUn'⟩] := by
                      rw [hcur_reg_eq, hq1, hq2, hq3, hq4, hcur_enc_eq, hq5, hq6, hq7, hq8]
                      simp only [List.append_assoc, List.cons_append, List.nil_append]
                    have hcur_from_inner : cursorFor owner inner =
                        (cursorFor owner preOpen ++ ⟨.fileOpen, (src, opts), .Ok fOpen, tOpen⟩ :: cursorFor owner mid) ++
                        ⟨.fsRename, (src, dest), .Ok (), tRen⟩ :: cursorFor owner after := by
                      rw [hinner_split, hbefore_split]
                      simp only [cursorFor_append_eq, List.append_assoc]
                      simp [openLbl, renLbl, cursorFor, directReply]
                    -- 4. Uniquely align `renLbl` and `openLbl`.
                    have hren_eq := list_unique_split_rhs
                      (P := fun g : ReplyAt Generated.signature => g.site = .fsRename)
                      (xs1 := cursorFor owner preOpen ++ ⟨.fileOpen, (src, opts), .Ok fOpen, tOpen⟩ :: cursorFor owner mid)
                      (xs2 := (pre_reg ++ [⟨.mutexNew .staging, (), m, tLn'⟩, ⟨.mutexLock .staging, m, rLock, tLk'⟩,
                          ⟨.processId, (), pid, tPid⟩]) ++
                        ⟨.fileOpen, (staged.path, opts'), .Ok file, tOpen'⟩ ::
                        (⟨.bufNew, (cap, file), bw, tBn'⟩ :: pre_enc ++
                          [⟨.bufIntoInner, bw1, .Ok file1, tBii'⟩, ⟨.fileSyncAll, file1, .Ok (), tSy'⟩]))
                      (y1 := ⟨.fsRename, (src, dest), .Ok (), tRen⟩)
                      (y2 := ⟨.fsRename, (staged.path, dest), .Ok (), tRn'⟩)
                      (zs1 := cursorFor owner after)
                      (zs2 := [⟨.mutexUnlock .staging, guard, (), tUn'⟩])
                      (by rw [← hcur_from_inner, hcur_full])
                      rfl
                      (by
                        intro z hz hsite
                        rcases List.mem_append.mp hz with h1 | h2
                        · rcases List.mem_append.mp h1 with h1a | h1b
                          · have hz' := hpre_reg_sites z h1a; dsimp only at hz'; rw [hsite] at hz'; simp [isRegGenSite, isFileGenSite] at hz'
                          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b
                            rcases h1b with rfl | rfl | rfl <;> cases hsite
                        · rcases List.mem_cons.mp h2 with rfl | h2a
                          · cases hsite
                          · rcases List.mem_cons.mp h2a with rfl | h2b
                            · cases hsite
                            · rcases List.mem_append.mp h2b with h2c | h2d
                              · have hz' := hpre_enc_sites z h2c; dsimp only at hz'; rw [hsite] at hz'; simp [isEncodeGenSite, isRegGenSite, isFileGenSite] at hz'
                              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2d
                                rcases h2d with rfl | rfl <;> cases hsite)
                      (by intro z hz hsite; simp only [List.mem_singleton] at hz; subst hz; cases hsite)
                    obtain ⟨hbefore_cur_eq, _, _⟩ := hren_eq
                    have hopen_eq := list_unique_split_rhs
                      (P := fun g : ReplyAt Generated.signature => g.site = .fileOpen)
                      (xs1 := cursorFor owner preOpen)
                      (xs2 := pre_reg ++ [⟨.mutexNew .staging, (), m, tLn'⟩, ⟨.mutexLock .staging, m, rLock, tLk'⟩,
                        ⟨.processId, (), pid, tPid⟩])
                      (y1 := ⟨.fileOpen, (src, opts), .Ok fOpen, tOpen⟩)
                      (y2 := ⟨.fileOpen, (staged.path, opts'), .Ok file, tOpen'⟩)
                      (zs1 := cursorFor owner mid)
                      (zs2 := ⟨.bufNew, (cap, file), bw, tBn'⟩ :: pre_enc ++
                        [⟨.bufIntoInner, bw1, .Ok file1, tBii'⟩, ⟨.fileSyncAll, file1, .Ok (), tSy'⟩])
                      hbefore_cur_eq rfl
                      (by
                        intro z hz hsite
                        rcases List.mem_append.mp hz with h1 | h2
                        · have hz' := hpre_reg_sites z h1; dsimp only at hz'; rw [hsite] at hz'; simp [isRegGenSite, isFileGenSite] at hz'
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                          rcases h2 with rfl | rfl | rfl <;> cases hsite)
                      (by
                        intro z hz hsite
                        rcases List.mem_cons.mp hz with rfl | hz1
                        · cases hsite
                        · rcases List.mem_append.mp hz1 with h1 | h2
                          · have hz' := hpre_enc_sites z h1; dsimp only at hz'; rw [hsite] at hz'; simp [isEncodeGenSite, isRegGenSite, isFileGenSite] at hz'
                          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                            rcases h2 with rfl | rfl <;> cases hsite)
                    obtain ⟨hpreOpen_cur, hopen_rep_eq, hmid_cur⟩ := hopen_eq
                    cases hopen_rep_eq
                    -- 5. Compute `hafter_pre` & `hafter_0` from `leaveABI`, then get `hw0` via `writeBootstrap_open_window`.
                    have hlt0_raw : owner.ticket.serial < r0.nextTicket := by
                      have hinv0 := (((StagingInv.start hstart).replay hdisc hrepF).replay hdisc hrepP).step hdisc hstep_open'
                      exact returnSite_owner_serial_lt hinv0.actHist hstep_open'
                    obtain ⟨rLeave, hrep_after, hrep_leave⟩ := hrep_tail.split
                    cases hrep_leave with
                    | cons hstep_leave _ =>
                      have hafter_leave := leaveABI_not_unwinding hstep_leave
                      have hlt_pre : owner.ticket.serial < rPre.nextTicket :=
                        Nat.lt_of_lt_of_le hlt0_raw (boundaryReplay_nextTicket_le henv_mid.toReplay)
                      have hlt_ren : owner.ticket.serial < rRen.nextTicket :=
                        Nat.lt_of_lt_of_le hlt_pre hstep_ren.stack.current.monotone
                      have hafter_ren := not_unwinding_backward_replay hlt_ren hrep_after hafter_leave
                      have hafter_pre := not_unwinding_backward_step hlt_pre hstep_ren hafter_ren
                      have hafter_0 := not_unwinding_backward_replay hlt0_raw henv_mid.toReplay hafter_pre
                      obtain ⟨hw0, hh0, hc0, hfresh0, hlt0⟩ :=
                        writeBootstrap_open_window hstart hdisc hrepF hrepP hstep_open' hpreOpen_cur hcreate_new happ' hpath_src0 hafter_0
                      -- 6. Run `writeBootstrap_mid_window`!
                      have hstep_ren' : BoundaryStep ops atom ((front ++ preOpen ++ [openLbl]) ++ mid) rPre renLbl rRen := by
                        simpa [front, openLbl, renLbl, hbefore_split, List.append_assoc] using hstep_ren
                      obtain ⟨sEnd, hsEnd_eq, hsr_enc⟩ := writeBootstrap_mid_window (closures := closures) (own := own)
                        (draws := draws) (tail := renLbl :: (after ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
                        hdisc hfresh0 hw0 hh0 hc0 henv_mid hstep_ren' hlt0 hafter_pre hmid_cur
                        (realizedBy_drop_suffix (hcur_enc_eq ▸ hreal_enc)) henc_sites hnobuf hbw_imp hpaths_ren hinodes_ren
                        (fun heq => hpages (by simpa [front, openLbl, renLbl, hinner_split, hbefore_split, List.append_assoc] using heq))
                      -- 7. Build `SimpleReplies` for `cs_reg` via `regSite_simpleReplies`!
                      obtain ⟨s_reg, s_postReg, hpreOpen_eq1, hcur_sreg, _⟩ :=
                        list_split_cursorFor owner hpreOpen_cur
                      have hrepP_reg := hrepP
                      rw [hpreOpen_eq1] at hrepP_reg
                      obtain ⟨r_sreg, hrep_sreg, _⟩ := hrepP_reg.split
                      have hreal_reg' : RealizedBy Twin.fineOp (cursorFor owner s_reg ++ q1) cs_reg q1 := by
                        rw [hcur_sreg, ← hcur_reg_eq]; exact hreal_reg
                      have hsr_reg := regSite_simpleReplies (closures := closures) (own := own)
                        (s := ⟨draws, [], none, none⟩)
                        (later := s_postReg ++ openLbl :: mid ++ renLbl :: (after ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
                        hrep_sreg hreal_reg' hreg_sites
                        (fun heq => hpages (by simpa [front, openLbl, renLbl, hinner_split, hbefore_split, hpreOpen_eq1, List.append_assoc] using heq))
                      -- 8. Assemble `SimpleReplies` across the whole `cs`!
                      refine ⟨none, ?_⟩
                      rw [hcs_eq]; simp only [List.append_assoc]
                      apply simpleReplies_append hsr_reg
                      apply simpleReplies_append
                      · exact .cons .stagingLockNew (.cons .stagingLock (.cons .stagedCreateOk (.cons .bufNew .nil)))
                      · apply simpleReplies_append hsr_enc
                        refine .cons (.bufIntoInner ⟨rfl, rfl, rfl, fun _ => ⟨sEnd, sEnd, rfl, rfl, rfl⟩⟩)
                          (.cons (.fileSyncAll ⟨rfl, rfl, rfl, fun _ => ⟨sEnd, sEnd, rfl, rfl, rfl⟩⟩)
                            (.cons (hsEnd_eq ▸ .renameOk rfl) (.cons .stagingUnlock .nil)))

end Leap.Host.WriteBootstrapPublication
