module

public import LeapRefinement.Statement.Reading
public import LeapRefinement.Statement.AnswerHolds
public import Model.Host
public import Metalean.SetSemantics.Consistency.Environment

/-!
# Soundness of a transcript

Which handle interpretations a transcript has (`ValidHandleInterp`), what it accepted on each input (`settledDecls`), when a set of
declarations is dependency-closed, uses only the standard axioms, and is consistent, and the two notions the
theorems are stated with: `SoundTranscript` and `AdmitsAcceptingAndRejectingRuns`.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Hints Rule QuotKind Kind Row Signature Safety CtorDecl IndDecl
  MutualDef Decl spelledNames)

/-! ### Rollback scoping -/

/-- Holds when event `ev` is a successful transaction rollback. -/
def Event.IsOkRollback (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .rollbackCheckpoint _ _, .Ok () => True
  | _, _ => False

/-- Event `ev` rolls back its input to the checkpoint created at index `j` of `tr`. -/
def Event.RollsBackTo (ev : Event) (tr : Transcript) (j : Nat) : Prop :=
  match ev.call, ev.ret with
  | .rollbackCheckpoint iid tid, .Ok () =>
      ∃ evCp, tr[j]? = some evCp ∧
        match evCp.call, evCp.ret with
        | .checkpoint iid', .Ok tid' => iid' = iid ∧ tid' = tid
        | _, _ => False
  | _, _ => False

/-- No `Ok` rollback on input `iid` occurred in `tr` at any index `k` with `i₀ ≤ k < i`. -/
def NoRollbackBetween (tr : Transcript) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ k ev, i₀ ≤ k → k < i → tr[k]? = some ev → ev.input = iid → ¬ ev.IsOkRollback

/-- Event at index `j` has not been followed by an `Ok` rollback on its input before index `i`. -/
def Event.SinceLastRollback (ev : Event) (tr : Transcript) (j i : Nat) : Prop :=
  NoRollbackBetween tr ev.input (j + 1) i

/-! ### Handle meanings along a transcript -/

/-- Valid handle interpretation `ms` along transcript `tr`: agrees with builders, name-key/level/node inspections, and successful declaration decoding, grows monotonically between rollbacks, and restores on rollback. -/
structure ValidHandleInterp (tr : Transcript) (ms : Nat → InputId → HandleInterp) : Prop where
  base : ∀ i iid, (ms i iid).name 0#u32 = some .anonymous ∧ (ms i iid).level 0#u32 = some .zero
  built : ∀ i ev, tr[i]? = some ev → BuilderAgrees (ms i) ev (ms (i + 1))
  inspected : ∀ i ev, tr[i]? = some ev → InspectionAgrees (ms (i + 1)) ev
  kept : ∀ i ev iid, tr[i]? = some ev → (ev.input ≠ iid ∨ ¬ ev.IsOkRollback) →
    ms i iid ≤ ms (i + 1) iid
  otherInput : ∀ i ev iid, tr[i]? = some ev → ev.input ≠ iid → ms (i + 1) iid = ms i iid
  restored : ∀ i j ev, tr[i]? = some ev → ev.RollsBackTo tr j →
    ms (i + 1) ev.input = ms j ev.input
  declared : ∀ (i : Nat) (ev : Event), tr[i]? = some ev →
    match ev.call, ev.ret with
    | .declare iid raw, .Ok () => ((ms i iid).readDecl raw).isSome
    | _, _ => True

/-! ### The settled declaration pass (`settledDecls`, §1.9) -/

/-- State of the transcript pass for one input: declarations seen so far (each paired with whether
a settling call has succeeded after it), plus the LIFO stack of checkpoint snapshots. -/
structure SettledState where
  decls : List (Decl × Bool)
  saved : List (TokenId × List (Decl × Bool))

/-- Initial empty transcript-pass state with no declarations and no open checkpoints. -/
def SettledState.empty : SettledState := ⟨[], []⟩

/-- One step of the transcript pass on event `i` for input `iid`. -/
def stepSettled (ms : Nat → InputId → HandleInterp) (iid : InputId)
    (i : Nat) (ev : Event) (st : SettledState) : SettledState :=
  if Call.targetInput ev.call ≠ some iid then st
  else match ev.call, ev.ret with
  | .declare _ raw, .Ok () =>
      match (ms i iid).readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => Decl.primaryNames d'
          if (Decl.primaryNames d).all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .flush _, .Ok ()
  | .whnfUnder _ _ _ _, .Ok _
  | .inferUnder _ _ _ _, .Ok _
  | .defEqUnder _ _ _ _ _, .Ok _ =>
      { st with decls := st.decls.map fun (d, _) => (d, true) }
  | .checkpoint _, .Ok tid =>
      let settled := st.decls.map fun (d, _) => (d, true)
      { decls := settled, saved := (tid, settled) :: st.saved }
  | .commitCheckpoint _ tid, .Ok () =>
      let settled := st.decls.map fun (d, _) => (d, true)
      match st.saved with
      | (tid', _) :: rest => if tid' = tid then { decls := settled, saved := rest } else st
      | [] => st
  | .rollbackCheckpoint _ tid, .Ok () =>
      match st.saved with
      | (tid', snap) :: rest => if tid' = tid then { decls := snap, saved := rest } else st
      | [] => st
  | _, _ => st

/-- Runs the settled-declaration pass across all events of transcript `tr` for kernel state `iid`. -/
def settledDeclsState (tr : Transcript) (ms : Nat → InputId → HandleInterp) (iid : InputId) :
    SettledState :=
  tr.zipIdx.foldl (fun st (ev, i) => stepSettled ms iid i ev st) SettledState.empty

/-- The settled declarations of input `iid` after the transcript `tr`, in order, read in `ms`. -/
def settledDecls (tr : Transcript) (ms : Nat → InputId → HandleInterp) (iid : InputId) : List Decl :=
  ((settledDeclsState tr ms iid).decls.filter (·.2)).map (·.1)

/-! ### `DependencyClosed`, `StandardAxioms`, and `Consistent` (§1.11) -/

/-- `d` can generate recursor name `n` (`T.rec` for a type `T` of `d`, or `T₀.rec_k` under the
first type for a block with nested occurrences). -/
def Decl.declaresRec (d : Decl) (n : Name) : Prop :=
  match d with
  | .inductive _ types =>
      (∃ t ∈ types, n = .str t.sig.name "rec") ∨
      (∃ t₀ k, types.head? = some t₀ ∧ 1 ≤ k ∧ n = .str t₀.sig.name s!"rec_{k}")
  | _ => False

/-- List `ds'` is closed under references from its safe declarations (pulling in matching declarations from `ds`) and includes every `spelledNames` declaration in `ds`.
`ds'` is a part of `ds` closed under dependency (§1.11). -/
def DependencyClosed (ds ds' : List Decl) : Prop :=
  (∀ d ∈ ds', Decl.safe d = true → ∀ n ∈ d.mentions,
    (∀ d₀ ∈ ds, n ∈ (Decl.sigs d₀).map (·.name) → d₀ ∈ ds') ∧
    ((∃ d₀ ∈ ds', n ∈ (Decl.sigs d₀).map (·.name)) ∨ ∃ d₀ ∈ ds', Decl.declaresRec d₀ n)) ∧
  (∀ d ∈ ds, (∃ n ∈ (Decl.sigs d).map (·.name), n ∈ spelledNames) → d ∈ ds')

/-- Helper building a constant reference term `n.{us}`. -/
def cTerm (n : Name) (us : List ULevel) : Term := .const n us
/-- Helper building a two-argument application `f a b`. -/
def app2 (f a b : Term) : Term := .app (.app f a) b
/-- Helper building a three-argument application `f a b d`. -/
def app3 (f a b d : Term) : Term := .app (app2 f a b) d
/-- Helper for the universe `Prop` (`Sort 0`). -/
def propTerm : Term := .sort .zero

/-- `propext : Π (a b : Prop), Iff a b → Eq.{1} Prop a b`. -/
def propextType : Term :=
  .pi propTerm (.pi propTerm (.pi (app2 (cTerm `Iff List.nil) (.bound 1) (.bound 0))
    (app3 (cTerm `Eq ([.succ .zero])) propTerm (.bound 2) (.bound 1))))

/-- `Classical.choice.{u} : Π (α : Sort u), Nonempty.{u} α → α`. -/
def choiceType (u : Name) : Term :=
  .pi (.sort (.param u)) (.pi (.app (cTerm `Nonempty ([.param u])) (.bound 0)) (.bound 1))

/-- `Quot.sound.{u} : Π (α : Sort u) (r : α → α → Prop) (x y : α), r x y →
Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r x) (Quot.mk.{u} α r y)`. -/
def quotSoundType (u : Name) : Term :=
  let U := ([ULevel.param u])
  .pi (.sort (.param u))
    (.pi (.pi (.bound 0) (.pi (.bound 1) propTerm))
      (.pi (.bound 1)
        (.pi (.bound 2)
          (.pi (app2 (.bound 2) (.bound 1) (.bound 0))
            (app3 (cTerm `Eq U)
              (app2 (cTerm `Quot U) (.bound 4) (.bound 3))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 2))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 1)))))))

/-- Every safe axiom is one of the three standard ones, at its standard statement. -/
def StandardAxioms (ds : List Decl) : Prop :=
  ∀ s, Decl.axiom s false ∈ ds →
    (s.name = `propext ∧ s.params = [] ∧ s.type = propextType) ∨
    (∃ u, s.name = `Classical.choice ∧ s.params = [u] ∧ s.type = choiceType u) ∨
    (∃ u, s.name = `Quot.sound ∧ s.params = [u] ∧ s.type = quotSoundType u)

/-- No closed term has type `∀ P : Prop, P` (`Expr.falseTy`). -/
def Consistent {ζ : Sigs} (E : Env ζ) : Prop :=
  ¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : .falseTy

/-- `E` has a Metalean set-theoretic model in which every derivable closed typing and
definitional-equality judgment holds: at every ground level instantiation, convertible closed terms
denote the same ZFC set and belong to the denotation of their type (typing is the reflexive case
`e₁ = e₂`). -/
def HasSetModel {ζ : Sigs} (E : Env ζ) : Prop :=
  ∃ m : Env.Model.{0} E,
    ∀ {ℓ : Nat} {e₁ e₂ T : Expr ζ ℓ 0}, E[.nil] ⊢ e₁ ≡ e₂ : T →
      ∀ ls : Fin ℓ → Level 0,
        m.atoms[![]]⟦e₁{ls}⟧ = m.atoms[![]]⟦e₂{ls}⟧ ∧
        m.atoms[![]]⟦e₁{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧

/-- A Metalean environment together with its signature and name-role mapping. -/
structure InterpretedEnv where
  sigs : Sigs
  env : Env sigs
  roles : Roles env

/-- Every dependency-closed part of `ds` (under `closed`) whose safe axioms are standard is
realized by some well-formed, consistent environment. -/
def SubenvConsistent (closed : List Decl → List Decl → Prop) (ds : List Decl) : Prop :=
  ∀ ds', ds'.Sublist ds → closed ds ds' → StandardAxioms ds' →
    ∃ e : InterpretedEnv, EnvWF e.env ∧ Realizes e.env e.roles ds' ∧ Consistent e.env

/-! ### Soundness and non-vacuity -/

/-- At every prefix of `tr` and on every input, everything the kernel accepted is realized by a well-formed
environment `E`, which answers every inspection since the last rollback and every query as the transcript says, and
which extends along the transcript between rollbacks. Every dependency-closed part of what was accepted that uses only
the standard axioms is realized by a well-formed, consistent environment `E'`, possibly different from `E`. -/
def SoundTranscript (tr : Transcript) : Prop :=
  ∃ ms, ValidHandleInterp tr ms ∧
  ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → InterpretedEnv),
    (∀ i (hi : i ≤ tr.length) iid,
      let e := envAt i hi iid
      let ds := settledDecls (tr.take i) ms iid
      EnvWF e.env ∧
      Realizes e.env e.roles ds ∧
      (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
        InspectAnswerHolds e.env e.roles ds (ms (j + 1) iid) ev) ∧
      SubenvConsistent DependencyClosed ds) ∧
    (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
      let e := envAt (j + 1) hj ev.input
      QueryAnswerHolds e.env e.roles (ms (j + 1) ev.input) ev) ∧
    (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
      i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
      let e₀ := envAt i₀ hi₀ iid
      let e₁ := envAt i hi iid
      EnvExtends e₀.env e₀.roles e₁.env e₁.roles)

/-- Non-vacuity witness showing that `runs` admits both an accepting check and a rejecting check.
`runs` contains a transcript that builds `D : Type := Prop`, declares it `Ok` and flushes `Ok`, and one that
builds `D : Prop := Prop`, declares it `Ok` and gets `Err` from `flush`. -/
def AdmitsAcceptingAndRejectingRuns (runs : Transcript → Prop) : Prop :=
  (∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    runs ([
      ⟨.newInput threads, iid⟩,
      ⟨.mkStrName iid 0#u32 "D", nD⟩,
      ⟨.level iid (.Succ 0#u32), l1⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.node iid (.«Sort» l1), eType⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Ok ()⟩
    ])) ∧
  (∃ (threads : NonZeroUsize) (iid : InputId) (nD eProp : U32) (err : KernelError),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    runs ([
      ⟨.newInput threads, iid⟩,
      ⟨.mkStrName iid 0#u32 "D", nD⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Err err⟩
    ]))

/-- At every prefix of `tr` and on every input, if every safe axiom accepted there is one of the three standard
ones, the accepted declarations are realized by a well-formed environment in which no closed term has type
`∀ P : Prop, P` and which has a Metalean set-theoretic model satisfying every derivable closed typing and
definitional-equality judgment. -/
def ConsistentTranscript (tr : Transcript) : Prop :=
  ∃ ms, ValidHandleInterp tr ms ∧
    ∀ (i : Nat), i ≤ tr.length → ∀ (iid : InputId),
      let ds := settledDecls (tr.take i) ms iid
      StandardAxioms ds →
      ∃ e : InterpretedEnv,
        EnvWF e.env ∧ Realizes e.env e.roles ds ∧ Consistent e.env ∧ HasSetModel e.env

end Leap.Statement
