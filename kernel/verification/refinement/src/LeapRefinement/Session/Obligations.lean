module

public import LeapRefinement.Session.Invariant

/-!
# Open physical obligations of the session theorem

Each field is a fact about one returned Rust call of a reachable session: the call's graph
equation from `StepGraph`, under `Reachable` for the whole prefix ending in it, yields the
physical effect on the input's poison bit, drain state and declaration map that the journal's
compulsory observations record. No field mentions typing, the journal or an observation of the
prefix; the session theorem composes them.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-- Kind-specific agreement of a duplicate submission with the existing rows `existing`, exactly
the final conjunct of `DuplicateMatches`. -/
def DupShape (arenas : CapturedArenas) (fpRel : U32 → U128 → Prop)
    (d : Kernel.declaration.Declaration) (existing : List InstalledEntry) : Prop :=
  match d with
  | .MutualDefinitions defs s =>
    List.Forall₂ (fun a e =>
      dupSingle arenas fpRel (.Definition a.signature a.value a.hints s) e.decl) defs.val existing
  | .Inductive b =>
    (∀ i ∈ b.types.val,
      ∃ eI ∈ existing, eI.key = i.signature.«name» ∧ dupFormerEq arenas b i eI.decl ∧
      ∀ c ∈ i.constructors.val,
        ∃ eC ∈ existing, eC.key = c.signature.«name» ∧ dupCtorEq arenas b i c eC.decl)
  | _ =>
    ∃ e, existing = [e] ∧ dupSingle arenas fpRel d e.decl

theorem DuplicateMatches_iff (H : HistoryCut) (Q : List SubmittedRecord) (arenas : CapturedArenas)
    (fpRel : U32 → U128 → Prop) (d : Kernel.declaration.Declaration)
    (existing : List InstalledEntry) :
    DuplicateMatches H Q arenas fpRel d existing ↔
      submittedPrimaryNames d ≠ [] ∧ (submittedPrimaryNames d).Nodup ∧
      existing.map InstalledEntry.key = submittedPrimaryNames d ∧
      (∀ e ∈ existing, EntryStatusInCut H Q e) ∧ DupShape arenas fpRel d existing := by
  unfold DuplicateMatches DupShape
  rfl

/-- The physical rows of `inp` at the submitted keys of `d` agree with `d` as a duplicate: the
keys are nonempty and distinct, all present, and the rows match `d` kind by kind. -/
def PhysDuplicate (arenas : CapturedArenas) (fpRel : U32 → U128 → Prop)
    (d : Kernel.declaration.Declaration) (inp : Kernel.parse.Input) : Prop :=
  submittedPrimaryNames d ≠ [] ∧ (submittedPrimaryNames d).Nodup ∧
  (∀ n ∈ submittedPrimaryNames d, ∃ r, lookupDeclInMap inp.env.decls n = Result.ok (some r)) ∧
  ∀ existing : List InstalledEntry, existing.map InstalledEntry.key = submittedPrimaryNames d →
    (∀ e ∈ existing, lookupDeclInMap inp.env.decls e.key = Result.ok (some e.decl)) →
    DupShape arenas fpRel d existing

/-- Previously present arena cells survive: a query does not overwrite its operands. -/
def ArenasKeep (inp inp' : Kernel.parse.Input) : Prop :=
  (∀ i n, (captureArenas inp).nodes i = some n → (captureArenas inp').nodes i = some n) ∧
  (∀ i u, (captureArenas inp).levels i = some u → (captureArenas inp').levels i = some u) ∧
  (∀ i k, (captureArenas inp).keys i = some k → (captureArenas inp').keys i = some k)

/-- Open physical obligations for the alphabet `A`, one per call family and return. -/
structure PhysicalObligations (b : Leap.Statement.BuildIdentity) (A : Leap.Statement.Call → Prop) : Prop where
  /-- `Input::new` returns a drained input with an empty declaration map. -/
  newInput : ∀ (p : RustPrefix) threads pre (ret : Leap.Statement.InputId) post obs inp,
    Reachable b A (p ++ [⟨.newInput threads, pre, ret, post, obs⟩]) →
    Kernel.parse.Input.new threads = Result.ok inp →
    drained inp ∧ ∀ k, lookupDeclInMap inp.env.decls k = Result.ok none
  /-- `str_name` stores the requested name and touches neither poison nor rows. -/
  strName : ∀ (p : RustPrefix) iid pfx s pre ret post obs inp inp' (hs : s.toUTF8.size ≤ Usize.max),
    Reachable b A (p ++ [⟨.mkStrName iid pfx s, pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.str_name inp pfx (Leap.Statement.stringToStr s hs) = Result.ok (ret, inp') →
    arenaCell inp'.env.name_keys ret.val = some (.Str pfx (Leap.Statement.stringToStr s hs)) ∧
    inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- `num_name` stores the requested name and touches neither poison nor rows. -/
  numName : ∀ (p : RustPrefix) iid pfx k pre ret post obs inp inp',
    Reachable b A (p ++ [⟨.mkNumName iid pfx k, pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.num_name inp pfx k = Result.ok (ret, inp') →
    arenaCell inp'.env.name_keys ret.val = some (.Num pfx k) ∧
    inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- `level` stores the requested level and touches neither poison nor rows. -/
  level : ∀ (p : RustPrefix) iid u pre ret post obs inp inp',
    Reachable b A (p ++ [⟨.level iid u, pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.level inp u = Result.ok (ret, inp') →
    arenaCell inp'.t.u.levels ret.val = some u ∧
    inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- `node` stores the requested node and touches neither poison nor rows. -/
  node : ∀ (p : RustPrefix) iid e pre ret post obs inp inp',
    Reachable b A (p ++ [⟨.node iid e, pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.node inp e = Result.ok (ret, inp') →
    termCell inp'.t.scope ret.val = some e ∧
    inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- A successful `declare` ran on an unpoisoned input and leaves it unpoisoned. With every
  submitted key absent it installs exactly the fresh rows of the submission at fresh keys; with
  some submitted key present it installs nothing and the existing rows duplicate it. -/
  declareOk : ∀ (p : RustPrefix) iid d pre post obs inp inp',
    Reachable b A (p ++ [⟨.declare iid d, pre, .Ok (), post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.declaration.Input.declare inp d = Result.ok (.Ok (), inp') →
    inp.transaction_failed = false ∧ inp'.transaction_failed = false ∧
    ((∀ n ∈ submittedPrimaryNames d, ∀ r, lookupDeclInMap inp.env.decls n ≠ Result.ok (some r)) →
      (∀ n ∈ submittedPrimaryNames d, lookupDeclInMap inp.env.decls n = Result.ok none) ∧
      (∀ r ∈ obs.installedDelta, lookupDeclInMap inp.env.decls r.1 = Result.ok none) ∧
      ExactFreshRows (captureArenas inp) (preInputFingerprint inp) d
        { rows := obs.installedDelta, removed := obs.removedKeys, postArenas := captureArenas inp' }) ∧
    ((∃ n ∈ submittedPrimaryNames d, ∃ r, lookupDeclInMap inp.env.decls n = Result.ok (some r)) →
      obs.installedDelta = [] ∧ obs.removedKeys = [] ∧
      PhysDuplicate (captureArenas inp) (preInputFingerprint inp) d inp)
  /-- A refused `declare` leaves its input poisoned and keeps every earlier row. -/
  declareErr : ∀ (p : RustPrefix) iid d pre e post obs inp inp',
    Reachable b A (p ++ [⟨.declare iid d, pre, .Err e, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.declaration.Input.declare inp d = Result.ok (.Err e, inp') →
    PoisonedPost inp inp'
  /-- A successful `flush` settles the queue without changing rows. -/
  flushOk : ∀ (p : RustPrefix) iid pre post obs inp inp',
    Reachable b A (p ++ [⟨.flush iid, pre, .Ok (), post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.flush inp = Result.ok (.Ok (), inp') →
    SettledPost inp inp'
  /-- A failed `flush` poisons its input and keeps every earlier row. -/
  flushErr : ∀ (p : RustPrefix) iid pre e post obs inp inp',
    Reachable b A (p ++ [⟨.flush iid, pre, .Err e, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.flush inp = Result.ok (.Err e, inp') →
    PoisonedPost inp inp'
  /-- A successful `checkpoint` settled the queue in its opening flush without changing rows. -/
  checkpointOk : ∀ (p : RustPrefix) iid pre tid post obs inp inp' cp,
    Reachable b A (p ++ [⟨.checkpoint iid, pre, .Ok tid, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp') →
    SettledPost inp inp'
  /-- A refused `checkpoint` either settled the queue before refusing, or poisoned its input. -/
  checkpointErr : ∀ (p : RustPrefix) iid pre e post obs inp inp',
    Reachable b A (p ++ [⟨.checkpoint iid, pre, .Err e, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.transaction.Input.checkpoint inp = Result.ok (.Err e, inp') →
    SettledPost inp inp' ∨ PoisonedPost inp inp'
  /-- A successful `commit_checkpoint` settled the queue without changing rows. -/
  commitOk : ∀ (p : RustPrefix) iid tid pre post obs inp inp' cp,
    Reachable b A (p ++ [⟨.commitCheckpoint iid tid, pre, .Ok (), post, obs⟩]) →
    pre.inputs iid = some inp → pre.tokens tid = some cp →
    Kernel.parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp') →
    SettledPost inp inp'
  /-- A `commit_checkpoint` refused with the right token failed in its flush and poisoned its input. -/
  commitErrOwned : ∀ (p : RustPrefix) iid tid pre e post obs inp inp' cp,
    Reachable b A (p ++ [⟨.commitCheckpoint iid tid, pre, .Err e, post, obs⟩]) →
    pre.inputs iid = some inp → pre.tokens tid = some cp →
    OwnsActiveCheckpoint pre iid tid →
    Kernel.parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Err e, inp') →
    PoisonedPost inp inp'
  /-- A successful `rollback` drains its input and restores the declaration map the
  `checkpoint` call that returned the token left behind. -/
  rollbackOk : ∀ (p : RustPrefix) iid tid pre post obs inp inp' cp (k : Nat) spre spost sobs saveInp,
    Reachable b A (p ++ [⟨.rollbackCheckpoint iid tid, pre, .Ok (), post, obs⟩]) →
    pre.inputs iid = some inp → pre.tokens tid = some cp →
    Kernel.parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp') →
    p[k]? = some ⟨.checkpoint iid, spre, .Ok tid, spost, sobs⟩ →
    spost.inputs iid = some saveInp →
    drained inp' ∧ MapSame saveInp inp'
  /-- A successful `whnf_under` settled the queue and keeps every arena cell. -/
  whnfOk : ∀ (p : RustPrefix) iid params e n pre res post obs inp inp' (hp : params.length ≤ Usize.max),
    Reachable b A (p ++ [⟨.whnfUnder iid params e n, pre, .Ok res, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.query.Input.whnf_under inp (Leap.Statement.listToVec params hp) e n = Result.ok (.Ok res, inp') →
    SettledPost inp inp' ∧ ArenasKeep inp inp'
  /-- A refused `whnf_under` either settled the queue first, or poisoned its input. -/
  whnfErr : ∀ (p : RustPrefix) iid params e n pre err post obs inp inp' (hp : params.length ≤ Usize.max),
    Reachable b A (p ++ [⟨.whnfUnder iid params e n, pre, .Err err, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.query.Input.whnf_under inp (Leap.Statement.listToVec params hp) e n = Result.ok (.Err err, inp') →
    SettledPost inp inp' ∨ PoisonedPost inp inp'
  /-- A successful `infer_under` settled the queue and keeps every arena cell. -/
  inferOk : ∀ (p : RustPrefix) iid params e n pre res post obs inp inp' (hp : params.length ≤ Usize.max),
    Reachable b A (p ++ [⟨.inferUnder iid params e n, pre, .Ok res, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.query.Input.infer_under inp (Leap.Statement.listToVec params hp) e n = Result.ok (.Ok res, inp') →
    SettledPost inp inp' ∧ ArenasKeep inp inp'
  /-- A refused `infer_under` either settled the queue first, or poisoned its input. -/
  inferErr : ∀ (p : RustPrefix) iid params e n pre err post obs inp inp' (hp : params.length ≤ Usize.max),
    Reachable b A (p ++ [⟨.inferUnder iid params e n, pre, .Err err, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.query.Input.infer_under inp (Leap.Statement.listToVec params hp) e n = Result.ok (.Err err, inp') →
    SettledPost inp inp' ∨ PoisonedPost inp inp'
  /-- A successful `is_def_eq_under` settled the queue and keeps every arena cell. -/
  defEqOk : ∀ (p : RustPrefix) iid params x y n pre res post obs inp inp' (hp : params.length ≤ Usize.max),
    Reachable b A (p ++ [⟨.defEqUnder iid params x y n, pre, .Ok res, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.query.Input.is_def_eq_under inp (Leap.Statement.listToVec params hp) x y n = Result.ok (.Ok res, inp') →
    SettledPost inp inp' ∧ ArenasKeep inp inp'
  /-- A refused `is_def_eq_under` either settled the queue first, or poisoned its input. -/
  defEqErr : ∀ (p : RustPrefix) iid params x y n pre err post obs inp inp' (hp : params.length ≤ Usize.max),
    Reachable b A (p ++ [⟨.defEqUnder iid params x y n, pre, .Err err, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.query.Input.is_def_eq_under inp (Leap.Statement.listToVec params hp) x y n = Result.ok (.Err err, inp') →
    SettledPost inp inp' ∨ PoisonedPost inp inp'
  /-- An inspection returns the value its physical cells and maps hold. -/
  inspect : ∀ (p : RustPrefix) iid op pre ret post obs inp,
    Reachable b A (p ++ [⟨.inspect iid op, pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    op.run inp = Result.ok ret →
    InspectSpec inp op ret
  /-- `declaration_name` returns the name the view routes the display name to afterwards, and
  touches neither poison nor rows. -/
  declarationName : ∀ (p : RustPrefix) iid n pre ret post obs inp inp',
    Reachable b A (p ++ [⟨.viewOp iid (.declarationName n), pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    Leap.Statement.ViewCallOp.run inp (.declarationName n) = Result.ok (ret, inp') →
    RoutesTo inp' n ret ∧ inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- `display_name` returns the display name, and touches neither poison nor rows. -/
  displayName : ∀ (p : RustPrefix) iid n pre ret post obs inp inp',
    Reachable b A (p ++ [⟨.viewOp iid (.displayName n), pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    Leap.Statement.ViewCallOp.run inp (.displayName n) = Result.ok (ret, inp') →
    DisplayOf inp (arenaCell inp'.env.name_keys) n ret ∧
      inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- A successful memory release leaves its input drained, with poison and rows unchanged. -/
  releaseMemOk : ∀ (p : RustPrefix) iid pre post obs inp inp',
    Reachable b A (p ++ [⟨.releaseCheckingMemory iid, pre, .Ok (), post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.release_checking_memory inp = Result.ok (.Ok (), inp') →
    drained inp' ∧ inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- A refused memory release leaves poison and rows unchanged. -/
  releaseMemErr : ∀ (p : RustPrefix) iid pre e post obs inp inp',
    Reachable b A (p ++ [⟨.releaseCheckingMemory iid, pre, .Err e, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.release_checking_memory inp = Result.ok (.Err e, inp') →
    inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'
  /-- `take_large_checking_release` returns and clears the release flag, with poison and rows
  unchanged. -/
  takeRelease : ∀ (p : RustPrefix) iid pre ret post obs inp inp',
    Reachable b A (p ++ [⟨.takeRelease iid, pre, ret, post, obs⟩]) →
    pre.inputs iid = some inp →
    Kernel.parse.Input.take_large_checking_release inp = Result.ok (ret, inp') →
    ret = inp.large_checking_release ∧ inp'.large_checking_release = false ∧
      inp'.transaction_failed = inp.transaction_failed ∧ MapSame inp inp'

end Leap.EndStatement
