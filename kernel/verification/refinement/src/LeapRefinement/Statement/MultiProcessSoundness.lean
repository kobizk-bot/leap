module

public import LeapRefinement.Statement.MultiProcessAPI
public import LeapRefinement.Statement.MultiProcessHost
public import LeapRefinement.Statement.Reads
public import LeapRefinement.Statement.Realizes
public import LeapRefinement.Statement.Reading
public import LeapRefinement.Statement.AnswerHolds
public import LeapRefinement.Statement.Soundness
public import LeapRefinement.Statement.Runs
public import Model.Module.Dag

/-!
# Multi-process soundness statement

Per-process runs (`Runs`), open-checkpoint tracking and rollback predicates (`OpenCheckpoint`,
`cpStep`, `cpStackAt`, `OwnsModule`, `IsRollbackAt`, `RollsBackTo`, `NoRollbackBetween`,
`SinceLastRollback`), BLAKE3 collision (`emittedSections`, `HasBlake3Collision`), valid handle
interpretations (`ValidHandleInterp`, `ValidFamilyInterp`), settled declarations across an acyclic
process family (`SettledState`, `stepOwn`, `moduleDecls`, `freezeSite`, `settledDeclsState`,
`settledDecls`), dependency closure (`DependencyClosed`), answer specifications
(`InspectAnswerHolds`, `CallAnswerHolds`), per-process transcript soundness
(`SoundProcessTranscript`), and the multi-process soundness conclusion (`KernelSoundConclusion`).
-/

@[expose] public section

open Aeneas Aeneas.Std Kernel

namespace Leap.Statement.MultiProcess

/-! ### Per-process runs -/

/-- The calls and returns of one process in a multi-process build `b`, in return order, for a
concurrent run whose relied-on snapshot writes satisfy `ExternalStagingUnmodified`. -/
def Runs (b : BuildIdentity) (relied : Nat → Prop) (tr : Transcript) : Prop :=
  ∃ pref, (∃ σ, ExecToConcurrent b relied pref σ) ∧ tr = pref.map fun ev => ⟨ev.call, ev.ret⟩

/-! ### Checkpoints, rollbacks, and BLAKE3 collisions -/

/-- Open checkpoints tracked from a single run's transcript. -/
inductive OpenCheckpoint where
  | session (tid : TokenId)
  | modOuter (cp : ModuleTokenId)
  | modInner (cp : ModuleTokenId)
  deriving DecidableEq

/-- Effect of one event on the open checkpoint stack of `iid`, innermost first. -/
def cpStep (iid : InputId) (ev : Event) (s : List OpenCheckpoint) : List OpenCheckpoint :=
  if ev.input? ≠ some iid then s else
  match ev.call, ev.ret with
  | .session (.checkpoint _), .Ok tid => .session tid :: s
  | .session (.commitCheckpoint _ tid), .Ok () | .session (.rollbackCheckpoint _ tid), .Ok () =>
      match s with
      | .session t :: rest => if t = tid then rest else s
      | _ => s
  | .beginModuleArtifact _ _, .Ok cp => .modInner cp :: .modOuter cp :: s
  | .commitModuleArtifact _ cp _ _, _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match s with
      | .modInner a :: .modOuter b :: rest => if a = cp ∧ b = cp then rest else s
      | _ => s
  | .thaw _ _, _ | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ => []
  | _, _ => s

/-- Open-checkpoint stack of kernel state `iid` just before event `i` of transcript `tr`. -/
def cpStackAt (tr : Transcript) (i : Nat) (iid : InputId) : List OpenCheckpoint :=
  (tr.take i).foldl (fun s ev => cpStep iid ev s) ([] : List _)

/-- Before event `i`, `cp` is the innermost open checkpoint of `iid`. -/
def OwnsModule (tr : Transcript) (i : Nat) (iid : InputId) (cp : ModuleTokenId) : Prop :=
  ∃ rest, cpStackAt tr i iid = .modInner cp :: .modOuter cp :: rest

/-- All section byte vectors emitted by `Ok` `commitModuleArtifact` events across `F`. -/
def emittedSections (F : List Transcript) : List (List UInt8) :=
  F.flatMap fun tr => tr.filterMap fun ev =>
    match ev.call, ev.ret with
    | .commitModuleArtifact .., .Ok (bytes, _) => some bytes
    | _, _ => none

/-- Two distinct module kernel sections committed across the process family `F` share the same
BLAKE3 digest. -/
def HasBlake3Collision (F : List Transcript) : Prop :=
  ∃ s₁ ∈ emittedSections F, ∃ s₂ ∈ emittedSections F,
    s₁ ≠ s₂ ∧ blake3 s₁ = blake3 s₂

/-- Whether event `i` of `tr` rolls back its input: an `Ok` session rollback, an `Ok` module
rollback, or a refused commit of the innermost open module (`OwnsModule tr i iid cp`). -/
def IsRollbackAt (tr : Transcript) (i : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCheckpoint iid tid), .Ok ()⟩) ∨
     (∃ iid cp, ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩) ∨
     (∃ iid cp M prov e, ev = ⟨.commitModuleArtifact iid cp M prov, .Err e⟩ ∧
        OwnsModule tr i iid cp))

/-- Event `i` returns its input to the state before event `j`, which opened the checkpoint. -/
def RollsBackTo (tr : Transcript) (i j : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCheckpoint iid tid), .Ok ()⟩ ∧
        tr[j]? = some (⟨.session (.checkpoint iid), .Ok tid⟩ : Event)) ∨
     (∃ iid cp M,
        (ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩ ∨
         ∃ M' prov e, ev = ⟨.commitModuleArtifact iid cp M' prov, .Err e⟩ ∧
            OwnsModule tr i iid cp) ∧
        tr[j]? = some (⟨.beginModuleArtifact iid M, .Ok cp⟩ : Event)))

/-- Holds when no rollback on kernel state `iid` occurs in `tr` at any index `k` with `i₀ ≤ k < i`. -/
def NoRollbackBetween (tr : Transcript) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ (k : Nat) (ev : Event), i₀ ≤ k → k < i →
    tr[k]? = some ev → ev.input? = some iid → ¬ IsRollbackAt tr k

/-- Holds when no rollback on kernel state `iid` occurred strictly between event `j` and index `i`. -/
def SinceLastRollback (tr : Transcript) (iid : InputId) (j i : Nat) : Prop :=
  NoRollbackBetween tr iid (j + 1) i

/-! ### Valid handle interpretations -/

/-- The name-handle operand of a `ViewCallOp`. -/
def viewCallOpOperand : ViewCallOp → U32
  | .declarationName n => n
  | .displayName n => n

/-- Valid handle interpretation along one multi-process transcript `tr`, extending
`Leap.Statement.ValidHandleInterp` with view-naming calls and module rollbacks. -/
structure ValidHandleInterp (tr : Transcript) (ms : Nat → InputId → HandleInterp) : Prop where
  base : ∀ i iid, (ms i iid).name 0#u32 = some .anonymous ∧ (ms i iid).level 0#u32 = some .zero
  built : ∀ (i : Nat) (c : Leap.Statement.Call) (r : Leap.Statement.CallReturn c),
    tr[i]? = some (⟨.session c, r⟩ : Event) → BuilderAgrees (ms i) ⟨c, r⟩ (ms (i + 1))
  inspected : ∀ (i : Nat) (c : Leap.Statement.Call) (r : Leap.Statement.CallReturn c),
    tr[i]? = some (⟨.session c, r⟩ : Event) → InspectionAgrees (ms (i + 1)) ⟨c, r⟩
  named : ∀ (i : Nat) (iid : InputId) (op : ViewCallOp) (n : U32),
    tr[i]? = some (⟨.session (.viewOp iid op), n⟩ : Event) →
    ((ms i iid).name (viewCallOpOperand op)).isSome →
    ((ms (i + 1) iid).name n).isSome
  kept : ∀ (i : Nat) (ev : Event) (iid : InputId), tr[i]? = some ev →
    (ev.input? ≠ some iid ∨ ¬ IsRollbackAt tr i) → ms i iid ≤ ms (i + 1) iid
  otherInput : ∀ (i : Nat) (ev : Event) (iid : InputId), tr[i]? = some ev →
    ev.input? ≠ some iid → ms (i + 1) iid = ms i iid
  restored : ∀ (i j : Nat) (ev : Event) (iid : InputId), tr[i]? = some ev →
    ev.input? = some iid → RollsBackTo tr i j → ms (i + 1) iid = ms j iid
  declared : ∀ (i : Nat) (iid : InputId) (raw : declaration.Declaration),
    tr[i]? = some (⟨.session (.declare iid raw), .Ok ()⟩ : Event) →
    ((ms i iid).readDecl raw).isSome

/-- Family-wide handle interpretation: `ValidHandleInterp` per run, plus exact handle-meaning
inheritance across `thaw` and `loadBootstrapMapped{,Root}`. -/
structure ValidFamilyInterp (F : List Transcript) (W : ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) : Prop where
  perRun : ∀ (k : Nat) (tr : Transcript), F[k]? = some tr → ValidHandleInterp tr (ms k)
  thawInherits : ∀ (k i j : Nat) (tr : Transcript) (fid : FrozenId)
      (threads : NonZeroUsize) (iidF iid' : InputId),
      F[k]? = some tr → j < i →
      tr[j]? = some (⟨.freeze iidF, .Ok fid⟩ : Event) →
      tr[i]? = some (⟨.thaw fid threads, iid'⟩ : Event) →
      ms k (i + 1) iid' = ms k j iidF
  loadInherits : ∀ (k i : Nat) (trK : Transcript) (ev : Event)
      (bytes : List UInt8) (secsL secsW : List (U32 × Model.Digest))
      (tcL tcW : Model.Digest) (threads : NonZeroUsize) (iid' : InputId)
      (t : Model.EventPos) (trJ : Transcript) (iidJ : InputId) (pathJ : String),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
      W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : Event) →
      ms k (i + 1) iid' = ms t.run t.step iidJ

/-! ### Settled declarations across a process family -/

/-- State of the transcript pass for one input. -/
structure SettledState where
  decls : List (Model.Decl × Bool)
  saved : List (OpenCheckpoint × List (Model.Decl × Bool))

/-- Marks all pending declarations in `st` as settled (checked). -/
def SettledState.settle (st : SettledState) : SettledState :=
  { st with decls := st.decls.map fun (d, _) => (d, true) }

/-- Produces the settled, checkpoint-free state inherited when thawing a frozen state or loading a
saved image. -/
def SettledState.inherit (st : SettledState) : SettledState :=
  { st.settle with saved := [] }

/-- Effect on `st` of an event of its own input needing nothing of the family. -/
def stepOwn (m : HandleInterp) (ev : Event) (st : SettledState) : SettledState :=
  match ev.call, ev.ret with
  | .session (.declare _ raw), .Ok () =>
      match m.readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => Leap.Statement.Decl.primaryNames d'
          if (Leap.Statement.Decl.primaryNames d).all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .session (.flush _), .Ok ()
  | .session (.whnfUnder _ _ _ _), .Ok _
  | .session (.inferUnder _ _ _ _), .Ok _
  | .session (.defEqUnder _ _ _ _ _), .Ok _
  | .writeBootstrap _ _ _ _, .Ok _ => st.settle
  | .session (.checkpoint _), .Ok tid =>
      let s := st.settle
      { s with saved := (.session tid, s.decls) :: s.saved }
  | .session (.commitCheckpoint _ tid), .Ok () =>
      match st.saved with
      | (.session t, _) :: rest => if t = tid then { st.settle with saved := rest } else st
      | _ => st
  | .session (.rollbackCheckpoint _ tid), .Ok () =>
      match st.saved with
      | (.session t, snap) :: rest => if t = tid then ⟨snap, rest⟩ else st
      | _ => st
  | .beginModuleArtifact _ _, .Ok cp =>
      let s := st.settle
      { s with saved := (.modInner cp, s.decls) :: (.modOuter cp, s.decls) :: s.saved }
  | .commitModuleArtifact _ cp _ _, .Ok _ =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, _) :: rest =>
          if a = cp ∧ b = cp then { st.settle with saved := rest } else st
      | _ => st
  | .commitModuleArtifact _ cp _ _, .Err _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, snap) :: rest =>
          if a = cp ∧ b = cp then ⟨snap, rest⟩ else st
      | _ => st
  | _, _ => st

/-- Declarations a module commit publishes from its input's state before the commit event. -/
def moduleDecls (stBefore : SettledState) (cp : ModuleTokenId) : List Model.Decl :=
  match stBefore.saved with
  | (.modInner a, _) :: (.modOuter b, snap) :: _ =>
      if a = cp ∧ b = cp then (stBefore.decls.drop snap.length).map (·.1) else ([] : List _)
  | _ => []

/-- The `freeze` of `tr` before event `i` that returned `fid`: its index `< i` and its input. -/
def freezeSite (tr : Transcript) (i : Nat) (fid : FrozenId) : Option (Nat × InputId) :=
  (List.range i).findSome? fun j =>
    match (tr[j]? : Option Event) with
    | some ⟨.freeze iidF, .Ok f⟩ => if f = fid then some (j, iidF) else none
    | _ => none

/-- Settled-declaration state of input `iid` of run `k` after the first `i` events of that run,
defined by well-founded recursion on `W.rank ⟨k, i⟩`. -/
def settledDeclsState (F : List Transcript) (W : ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) (importRen : Model.EventPos → Model.Renaming)
    (k i : Nat) (iid : InputId) : SettledState :=
  match i with
  | 0 => ⟨[], []⟩
  | i + 1 =>
    let st := settledDeclsState F W ms importRen k i iid
    match (F[k]?).bind (·[i]?) with
    | none => st
    | some ev =>
      if ev.input? ≠ some iid then st else
      match ev.call, ev.ret with
      | .thaw fid _, _ =>
          match hfr : (F[k]?).bind (freezeSite · i fid) with
          | some (j, iidF) =>
              have hlt : j < i := by
                cases hfk : F[k]? with
                | none => simp [hfk] at hfr
                | some tr =>
                  simp [hfk] at hfr
                  unfold freezeSite at hfr
                  obtain ⟨j', hj', hval⟩ := List.exists_of_findSome?_eq_some hfr
                  have hjlt : j' < i := List.mem_range.mp hj'
                  cases hget : tr[j']? with
                  | none => simp [hget] at hval
                  | some ev' =>
                    rcases ev' with ⟨c', r'⟩
                    cases c' <;> simp [hget] at hval
                    case freeze iid0 =>
                      cases r' <;> simp at hval
                      case Ok f =>
                        obtain ⟨_, rfl, _⟩ := hval
                        exact hjlt
              (settledDeclsState F W ms importRen k j iidF).inherit
          | none => ⟨[], []⟩
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
          match hsrc : W.snapshotSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.step]?) with
              | some ⟨.writeBootstrap iidW _ _ _, .Ok _⟩ =>
                  (settledDeclsState F W ms importRen t.run t.step iidW).inherit
              | _ => ⟨[], []⟩
          | none => ⟨[], []⟩
      | .importModuleArtifact _ _ _ _, .Ok _ =>
          match hsrc : W.importSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.step]?) with
              | some ⟨.commitModuleArtifact iidW cp _ _, .Ok _⟩ =>
                  let src := settledDeclsState F W ms importRen t.run t.step iidW
                  let new := (moduleDecls src cp).map fun d => (d.rename (importRen ⟨k, i⟩), true)
                  { st.settle with decls := st.settle.decls ++ new }
              | _ => st
          | none => st
      | _, _ => stepOwn (ms k i iid) ev st
  termination_by W.rank ⟨k, i⟩
  decreasing_by
    all_goals first
      | exact W.rankStep k i
      | exact Nat.lt_trans (by
          have hmono : ∀ n, j < n → W.rank ⟨k, j⟩ < W.rank ⟨k, n⟩ := fun n => by
            induction n with
            | zero => intro h; exact False.elim (Nat.not_lt_zero j h)
            | succ n ih =>
              intro h
              rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt' | rfl
              · exact Nat.lt_trans (ih hlt') (W.rankStep k n)
              · exact W.rankStep k j
          exact hmono i hlt) (W.rankStep k i)
      | exact Nat.lt_trans (W.acyclic ⟨k, i⟩ t (Or.inr hsrc)) (W.rankStep k i)
      | exact Nat.lt_trans (W.acyclic ⟨k, i⟩ t (Or.inl hsrc)) (W.rankStep k i)

/-- Ordered list of settled declarations on kernel state `iid` after `i` steps of run `k` across
the wired process family `F`. -/
def settledDecls (F : List Transcript) (W : ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) (importRen : Model.EventPos → Model.Renaming)
    (k i : Nat) (iid : InputId) : List Model.Decl :=
  ((settledDeclsState F W ms importRen k i iid).decls.filter (·.2)).map (·.1)

/-! ### Dependency closure, answers, and soundness conclusion -/

/-- Multi-process dependency closure extending `Leap.Statement.DependencyClosed` so any quotient
type also includes every inductive declaration of `Eq` or a copy of `Eq`. -/
def DependencyClosed (ds ds' : List Model.Decl) : Prop :=
  Leap.Statement.DependencyClosed ds ds' ∧
  ((∃ s, Model.Decl.quotient s .type ∈ ds') →
    ∀ d₀ ∈ ds, (∃ ps types t, d₀ = .inductive ps types ∧ t ∈ types ∧ IsEqName t.sig.name) →
      d₀ ∈ ds')

/-- Multi-process inspection answer specification: session inspections (`getDecl`) agree with the
accepted environment at every later prefix since the last rollback. -/
def InspectAnswerHolds {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (ρ : Roles E)
    (ds : List Model.Decl) (m : HandleInterp) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .session c, r => Leap.Statement.InspectAnswerHolds E ρ ds m ⟨c, r⟩
  | _, _ => True

/-- Multi-process query and artifact-commit answer specification: session queries hold at their
own post-state `j + 1`, and a committed module artifact's returned digest matches its bytes. -/
def CallAnswerHolds {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (ρ : Roles E)
    (m : HandleInterp) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .commitModuleArtifact .., .Ok (bytes, hash) => hash = blake3 bytes
  | .session c, r => QueryAnswerHolds E ρ m ⟨c, r⟩
  | _, _ => True

/-- What process `k` accepted on each input of its transcript `tr` is realized by a well-formed
environment that answers every inspection since the last rollback and every query at its own
post-state as the transcript says (with committed artifact digests matching their bytes), extends
between rollbacks, and realizes every dependency-closed part using only the standard axioms in a
well-formed consistent environment. -/
def SoundProcessTranscript (F : List Transcript) (W : ArtifactProvenance F) (ms : Nat → Nat → InputId → HandleInterp)
    (importRen : Model.EventPos → Model.Renaming) (k : Nat) (tr : Transcript) : Prop :=
  ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId →
      Σ ζ : Metalean.Sigs, Σ E : Metalean.Env ζ, Roles E),
    (∀ i (hi : i ≤ tr.length) iid,
      let E := (envAt i hi iid).2.1
      let ρ := (envAt i hi iid).2.2
      Metalean.EnvWF E ∧
      Realizes E ρ (settledDecls F W ms importRen k i iid) ∧
      (∀ j ev, j < i → tr[j]? = some ev → ev.input? = some iid →
        SinceLastRollback tr iid j i →
        InspectAnswerHolds E ρ (settledDecls F W ms importRen k i iid)
          (ms k (j + 1) iid) ev) ∧
      (∀ ds', ds'.Sublist (settledDecls F W ms importRen k i iid) →
        DependencyClosed (settledDecls F W ms importRen k i iid) ds' →
        StandardAxioms ds' →
        ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
          Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
    (∀ j (hj : j < tr.length) ev iid, tr[j]? = some ev → ev.input? = some iid →
      CallAnswerHolds (envAt (j + 1) hj iid).2.1 (envAt (j + 1) hj iid).2.2
        (ms k (j + 1) iid) ev) ∧
    (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
      i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
      EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
        (envAt i hi iid).2.1 (envAt i hi iid).2.2)

/-- Conclusion of the multi-process soundness theorem: single-session runs are non-vacuous, and
every wired family of runs either has a BLAKE3 collision between committed sections or makes every
process transcript sound. -/
def KernelSoundConclusion (b : BuildIdentity) : Prop :=
  AdmitsAcceptingAndRejectingRuns (Leap.Statement.Runs b) ∧
  ∀ (F : List Transcript) (W : ArtifactProvenance F),
    (∀ (k : Nat) tr, F[k]? = some tr → Runs b (UsedSnapshotWrite W k) tr) →
    HasBlake3Collision F ∨
    ∃ (ms : Nat → Nat → InputId → HandleInterp)
      (importRen : Model.EventPos → Model.Renaming),
      ValidFamilyInterp F W ms ∧
      ∀ (k : Nat) (tr : Transcript), F[k]? = some tr → SoundProcessTranscript F W ms importRen k tr

/-- Either two distinct committed sections of `F` share a BLAKE3 hash, or: for every process, at every prefix of
its transcript and on every input, if every safe axiom accepted there is one of the three standard ones, the
accepted declarations are realized by a well-formed environment in which no closed term has type `∀ P : Prop, P`. -/
def ConsistentFamily (F : List Transcript) (W : ArtifactProvenance F) : Prop :=
  HasBlake3Collision F ∨
  ∃ (ms : Nat → Nat → InputId → HandleInterp) (importRen : Model.EventPos → Model.Renaming),
    ValidFamilyInterp F W ms ∧
    ∀ (k : Nat) (tr : Transcript), F[k]? = some tr →
      ∀ (i : Nat), i ≤ tr.length → ∀ (iid : InputId),
        StandardAxioms (settledDecls F W ms importRen k i iid) →
        ∃ (ζ : Metalean.Sigs) (E : Metalean.Env ζ) (ρ : Roles E),
          Metalean.EnvWF E ∧ Realizes E ρ (settledDecls F W ms importRen k i iid) ∧ Consistent E

end Leap.Statement.MultiProcess
