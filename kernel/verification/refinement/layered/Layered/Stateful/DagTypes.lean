import Layered.Stateful.Module
import Layered.Stateful.ModuleImport
import Layered.Stateful.StepSim
import LeapRefinement.Statement.MultiProcessAPI
import LeapRefinement.Statement.Runs
import LeapRefinement.Statement.Soundness
import LeapRefinement.Statement.ConsistencyBridge
import LeapRefinement.Host.Concurrent

/-!
# Proof-side helpers for the multi-process call surface (`Layered.Stateful.DagTypes`)

The pure multi-process call surface lives in `LeapRefinement.Statement.MultiProcessAPI`. This file
keeps the proof-side checkpoint owner draw (`DrawOwner`, `drawOwner_pair_strict`), bootstrap step
relations (`WriteBootstrapBytes`, `LoadBootstrapStep`), and well-foundedness helpers on
`ArtifactProvenance`.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

/-! ### 1. Checkpoint owner draw and bootstrap step relations -/

/-- One atomic draw from `CHECKPOINTS` (`parse/transaction.rs:8-14`):
returns `none` at `U64.max`, otherwise `some (c + 1)` and advances the counter. -/
def DrawOwner (c : U64) (ans : Option U64) (c' : U64) : Prop :=
  if c.val = U64.max then ans = none ∧ c' = c
  else
    let next : U64 := ⟨BitVec.ofNat 64 (c.val + 1)⟩
    ans = some next ∧ c' = next

/-- Host draw-contract bridge for paired artifact checkpoint draws (`beginModuleArtifactDraw` /
`importModuleArtifactDraw`): two consecutive `DrawOwner` steps from `c` with `ctr ≤ c.val`
supply strict owner ordering (`ctr < o₁.val` and `o₁.val < o₂.val`) for serial draw-explicit
artifact steps. -/
theorem drawOwner_pair_strict {c mid c' : U64} {draw₁ draw₂ : Option U64} {ctr : Nat}
    (hctr : ctr ≤ c.val)
    (hd₁ : DrawOwner c draw₁ mid) (hd₂ : DrawOwner mid draw₂ c') :
    (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
    (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val) := by
  unfold DrawOwner at hd₁ hd₂
  split at hd₁
  · obtain ⟨rfl, -⟩ := hd₁
    refine ⟨?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ h _; cases h
  · rename_i hlt₁
    obtain ⟨rfl, rfl⟩ := hd₁
    have hmax : U64.max = 2 ^ 64 - 1 := by scalar_tac
    have hc1 : c.val < U64.max := Nat.lt_of_le_of_ne (by scalar_tac) hlt₁
    have hval₁ : (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val = c.val + 1 := by
      change (BitVec.ofNat 64 (c.val + 1)).toNat = c.val + 1
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨fun o₁ ho₁ => ?_, fun o₁ o₂ ho₁ ho₂ => ?_⟩
    · cases ho₁; omega
    · cases ho₁
      split at hd₂
      · obtain ⟨rfl, -⟩ := hd₂; cases ho₂
      · rename_i hlt₂
        obtain ⟨rfl, -⟩ := hd₂; cases ho₂
        have hc2 : (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val < U64.max :=
          Nat.lt_of_le_of_ne (by scalar_tac) hlt₂
        have hval₂ : (⟨BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val + 1)⟩ : U64).val =
            (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val + 1 := by
          change (BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val + 1)).toNat = _
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        omega

/-- What an `Ok bytes` return of `snapshot::write_bootstrap` produces (`snapshot.rs:49-58, 102-114`),
parameterized over an arbitrary 10-bit `PtrEqReplies` record `r` via `Layered.Check.encodeReply r`
(covering runs that answer two `Arc::ptr_eq` calls on equal images differently; the extracted
`snapshot.encode.encode'` call is included by `Layered.Check.encode_eq_some_reply`). -/
def WriteBootstrapBytes (inp : parse.Input) (secs : List (U32 × Model.Digest))
    (tc : Model.Digest) (bytes : List UInt8) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max) (reg : alloc.vec.Vec Std.U8)
    (hreg : reg.val.length ≤ Usize.max) (r : Layered.Check.PtrEqReplies)
    (ioErr : MultiProcess.IoError) (buf : ByteBuf),
    parse.Input.ensure_quiescent inp = .ok (.Ok ()) ∧
    parse.artifact.io.bootstrap.encode_bootstrap_registry_head
      inp (MultiProcess.abiSections secs hsecs) (MultiProcess.abiDigest tc) = .ok (.Ok reg) ∧
    Layered.Check.encodeReply r (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      inp (Slice.from reg.val hreg) (MultiProcess.abiSections secs hsecs) (0#u64, 0#u64) ByteBuf.empty = .ok (.Ok buf) ∧
    bytes = buf.bytes

/-- What `snapshot::load_bootstrap_mapped{,_root}` runs (`snapshot.rs:118-145`). -/
def LoadBootstrapStep (isRoot : Bool) (backing : MultiProcess.Backing) (secs : List (U32 × Model.Digest))
    (tc : Model.Digest) (threads : NonZeroUsize)
    (res : core.result.Result parse.Input MultiProcess.IoError) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max),
    (if isRoot then snapshot.load_bootstrap_mapped_root
     else snapshot.load_bootstrap_mapped)
      backing (MultiProcess.abiSections secs hsecs) (MultiProcess.abiDigest tc) threads = .ok res

/-! ### 2. Well-foundedness helpers on `ArtifactProvenance` -/

/-- Strict site order induced by a rank-based `ArtifactProvenance`. -/
def _root_.Leap.Statement.MultiProcess.ArtifactProvenance.lt {F : List MultiProcess.Transcript}
    (W : MultiProcess.ArtifactProvenance F) : Model.EventPos → Model.EventPos → Prop :=
  InvImage (· < ·) W.rank

theorem _root_.Leap.Statement.MultiProcess.ArtifactProvenance.wf {F : List MultiProcess.Transcript}
    (W : MultiProcess.ArtifactProvenance F) : WellFounded W.lt :=
  InvImage.wf W.rank Nat.lt_wfRel.wf

theorem _root_.Leap.Statement.MultiProcess.ArtifactProvenance.runMono {F : List MultiProcess.Transcript}
    (W : MultiProcess.ArtifactProvenance F) (r s₁ s₂ : Nat)
    (h : s₁ < s₂) : W.lt ⟨r, s₁⟩ ⟨r, s₂⟩ := by
  induction s₂ with
  | zero => exact False.elim (Nat.not_lt_zero s₁ h)
  | succ s₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (W.rankStep r s₂)
    · exact W.rankStep r s₁

end Layered.Stateful
