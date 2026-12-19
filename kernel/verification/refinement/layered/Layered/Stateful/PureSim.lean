import Layered.Stateful.StepSim
import Layered.Host.Refinement
import Layered.Stateful.Flush
import Layered.Stateful.FlushP
import Layered.Stateful.DeclareInstallP
import Layered.Stateful.DeclareMutualP
import Layered.Stateful.InductiveRunP
import LeapRefinement.EndStatement.ToSimple
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Accessors
import LeapRefinement.Host.Transfer.Initialization
import LeapRefinement.Transfer.Twin.Parse
import LeapRefinement.Transfer.Twin.ParseViews
import LeapRefinement.Transfer.Twin.ParseViewNames
import Layered.Stateful.DeclareExpectedP
import LeapRefinement.Statement.AnswerSim

/-!
# Layer (A): one step of the simple host simulates one model step

A run of the simple host (`SimpleHost.RunsOf pureSessionProgram tr`) is a chain of
`SimpleStep`s; each runs its call's entry body on a reply cursor that obeys the rules. This file states, per public
call, that such a step carries the simulation relation of `StepSim` (`HostSim`, the meaning maps, the model step)
from the step's pre-state to its post-state, and folds the steps into the inputs of `SoundTranscript`.

The simple host knows the public handles only (`SimpleState`). The simulation relation is stated over any host state
that projects onto them (`HostState.toSimple`); the step returns a host state projecting onto the post-state. The
checkpoint owners and the per-input counters are tied to the draws (`DrawInv`), whose freshness the reply rules give.

The milestone 3 and 4 simulations are applied through their pure-run forms (`declare_body_simP`, `flush_simP`,
`checkpoint_simP`, `commit_checkpoint_owned_simP`, `whnf_under_simP`, `infer_under_simP`, `is_def_eq_under_simP`). Each concludes the same predicate as its source
theorem (`DeclareSimPost`, `FlushSimPost`, `CheckpointSimPost`, `CommitSimPost`, `WhnfSimPost`, `InferSimPost`, `DefEqSimPost`, each the source theorem's
conclusion with the marks of the witness ghost fixed (`….source`), over the entry body's run on the generated program's replies (`pureSessionProgram.closures`). A body
that reaches no pool, catch or draw site (`declare`) takes pointwise legality (`AllReplies (LegalReply …)`); one that
does (`flush`, `checkpoint`, `commit_checkpoint`, the three queries) takes the connected derivation `SimpleReplies` of the replies it
consumes, from a state without outstanding handles. A body that reaches the
cancellation poll has no source equation on a legal cursor, so each is proved by replaying the source proof against
the evaluator's knot contracts and the run-level contract of `positive`'s budget beat.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check Layered.Session
open Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
open Leap.Host.Transfer (ArcReplyOK)

/-- The draws' invariant over a host state's checkpoint events and the per-input owner counters: the owner of each of
the first `n` checkpoint events is a drawn identity, and each input's counter is zero or at most an identity drawn for
that input. -/
def DrawInv (draws : Draws) (n : Nat) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  (∀ oid, oid < n → ∃ iid, (iid, ownerOf oid) ∈ draws) ∧
  ∀ iid, ctr iid = 0 ∨ ∃ v, (iid, v) ∈ draws ∧ ctr iid ≤ v.val

/-- One step of the simple host from `pre` with `draws` to `post` with `draws'` for the event `ev`:
from every host state projecting onto `pre` that carries the simulation relation, the meaning map and the draws'
invariant, some host state projecting onto `post` carries them after the model step (`StepSimStep`). -/
def SimpleStepSim (draws : Draws) (pre : SimpleState) (ev : Event) (post : SimpleState) (draws' : Draws)
    (msPre : InputId → HandleInterp) (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  ∀ hpre : HostState, hpre.toSimple = pre → HostSim hpre k g tids ownerOf ctr →
    MeaningMatchesState hpre msPre → DrawInv draws hpre.nextTokenEvent ownerOf ctr →
    ∃ (hpost : HostState) (obs : HostObs ev.call) (k' : InputId → Model.K) (g' : InputId → RepGhost)
      (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hpre ⟨ev.call, hpre, ev.ret, hpost, obs⟩ msPre (stepMeaningPost msPre hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawInv draws' hpost.nextTokenEvent ownerOf' ctr'

/-! ### The milestone 3 and 4 conclusions, shared by the source and pure-run theorems -/

/-- Postcondition established by a `declare` run from `s` to `s'` with result `r`. -/
def DeclareSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (raw : declaration.Declaration)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ d, DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ d, Model.Step k (.declare d) .err k') ∧
      k' = { k with failed := true } ∧ RepFailed s' k' g' ctr)

/-- What a flush run from `s` to `s'` with result `r` establishes. -/
def FlushSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
    ArenasExtend s s' ∧
    (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
      s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
    (∀ err, r = .Err err → k' = { k with failed := true } ∧ g'.marks = g.marks ∧ RepFailed s' k' g' ctr)

/-- What a checkpoint run from `s` to `s'` with result `r` establishes, the new mark carrying token `tid`. -/
def CheckpointSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (tid : TokenId)
    (r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)) (s' : parse.Input) :
    Prop :=
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ cp, r = .Ok cp →
      ∃ e0,
        let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
        k' = { k.flushed with marks := k.entries.length :: k.marks } ∧
        g' = { g with marks := m :: g.marks } ∧
        Model.Step k .checkpoint .ok k' ∧
        ArenasExtend s' s ∧
        Rep s' k' g' cp.owner.val) ∧
    (∀ err, r = .Err err →
      Model.Step k .checkpoint .err k' ∧ g'.marks = g.marks ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- What a commit run of the innermost owned mark `m` from `s` to `s'` with result `r` establishes. -/
def CommitSimPost (s : parse.Input) (k : Model.K) (m : SavedMark) (rest : List SavedMark) (rows : U32 → Option env.Decl)
    (ctr cut : Nat) (krest : List Nat)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    ArenasExtend s s' ∧
    (r = .Ok () →
      k' = { k.flushed with marks := krest } ∧
      g' = ⟨rows, rest⟩ ∧
      Model.Step { k with marks := cut :: krest } .commit .ok k' ∧
      Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      Model.Step { k with marks := cut :: krest } .commit .err k' ∧
      k'.failed = true ∧ g'.marks = m :: rest ∧ RepFailed s' k' g' ctr)

/-- Forget the marks of the witness ghost in `DeclareSimPost`. -/
theorem DeclareSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : DeclareSimPost s k g ctr raw r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ d, DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ d, Model.Step k (.declare d) .err k') ∧
      k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- Project the model step and represented state from the flush postcondition. -/
theorem FlushSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : FlushSimPost s k g ctr r s') :
  ∃ k' g',
    Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
    ArenasExtend s s' ∧
    (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
      s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
    (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  obtain ⟨k', g', h1, h2, h3, h4⟩ := h
  exact ⟨k', g', h1, h2, h3, fun err he => ⟨(h4 err he).1, (h4 err he).2.2⟩⟩

/-- Project the model step and represented state from the checkpoint postcondition. -/
theorem CheckpointSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {tid : TokenId}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : CheckpointSimPost s k g ctr tid r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ cp, r = .Ok cp →
      ∃ e0,
        let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
        k' = { k.flushed with marks := k.entries.length :: k.marks } ∧
        g' = { g with marks := m :: g.marks } ∧
        Model.Step k .checkpoint .ok k' ∧
        ArenasExtend s' s ∧
        Rep s' k' g' cp.owner.val) ∧
    (∀ err, r = .Err err →
      Model.Step k .checkpoint .err k' ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr)) := by
  obtain ⟨k', g', h1, h2, h3⟩ := h
  exact ⟨k', g', h1, h2, fun err he => ⟨(h3 err he).1, (h3 err he).2.2⟩⟩

/-- Project the model step and represented state from the commit postcondition. -/
theorem CommitSimPost.source {s : parse.Input} {k : Model.K} {m : SavedMark} {rest : List SavedMark} {rows : U32 → Option env.Decl}
    {ctr cut : Nat} {krest : List Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : CommitSimPost s k m rest rows ctr cut krest r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (r = .Ok () →
      k' = { k.flushed with marks := krest } ∧
      g' = ⟨rows, rest⟩ ∧
      Model.Step { k with marks := cut :: krest } .commit .ok k' ∧
      Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      Model.Step { k with marks := cut :: krest } .commit .err k' ∧
      k'.failed = true ∧ RepFailed s' k' g' ctr) := by
  obtain ⟨k', g', h1, h2, h3⟩ := h
  exact ⟨k', g', h1, h2, fun err he => ⟨(h3 err he).1, (h3 err he).2.1, (h3 err he).2.2.2⟩⟩

/-! ### Reply states -/

/-- Draws only grow along a reply derivation: every draw of the starting state is a draw of the final state. The
`checkpoint_simP` proof uses it to carry freshness from the draw site back to the starting draws. -/
theorem SimpleReplies.draws_sub {c : PureClosures} {o : Option InputId} {σ σ' : ReplyState}
    {q : Cursor pureSignature} (h : SimpleReplies c o σ q σ') : ∀ p ∈ σ.draws, p ∈ σ'.draws := by
  induction h using SimpleReplies.rec
    (motive_1 := fun before _ after _ => ∀ p ∈ before.draws, p ∈ after.draws)
  all_goals try intro p hp
  all_goals first
    | assumption
    | exact List.mem_cons_of_mem _ (by assumption)
    | rwa [‹FileStep _ _ _ _›.1]
    | solve_by_elim

/-! ### Milestone 3 and 4 simulations over pure runs -/

/-- Dispatches `declare_inner` across identical redeclaration and the seven declaration arms. -/
private theorem declare_inner_simP {o : Option InputId} {q : Cursor pureSignature}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.declaration.Input.declare_inner s raw) q = .ok (result, s₁)) :
    DeclareInnerPost s k g ctr raw result s₁ := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, _, duplicate, run⟩ := body_bind_ok run
  have hid := identical_redeclaration_src hrep hq duplicate
  cases answer with
  | Err err =>
    dsimp only at run
    obtain ⟨eq, _⟩ := Leap.Host.PureRun.body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    exact ⟨ArenasExtend.refl s, (fun bad => by cases bad), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok same =>
    dsimp only at run
    cases same with
    | true =>
      replace run := (body_dite_pos (show (true : Bool) = true from rfl)).symm.trans run
      obtain ⟨eq, _⟩ := Leap.Host.PureRun.body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
      obtain ⟨d, hden, hident⟩ := identical_redeclaration_sound hrep hid
      exact ⟨ArenasExtend.refl s,
        fun _ => ⟨d, k, g, hden,
          fun sig qk hd => identical_quotient_name hinv hstdQuot (hd ▸ hident),
          .declareIdentical hrep.2.1 hident, rfl, hrep⟩,
        fun _ bad => by cases bad⟩
    | false =>
      cases raw with
      | Axiom signature unsafe_ => exact declare_axiom_armP hrep hinv hid hq hrun
      | Definition signature value hints safety => exact declare_definition_armP hrep hinv hid hq hrun
      | Theorem signature value => exact declare_theorem_armP hrep hinv hid hq hrun
      | Opaque signature value unsafe_ => exact declare_opaque_armP hrep hinv hid hq hrun
      | Quotient sig qk => exact declare_quotient_armP hrep hinv hstdQuot hid hq hrun
      | MutualDefinitions defs safety => exact declare_mutual_armP hrep hinv hid hq hrun
      | Inductive block => exact declare_inductive_armP hrep hinv hid hq hrun

/-- Declaration simulation for the public `declare` body run on the generated program's replies.
`declare` reaches no pool, catch, or draw site, so each reply is legal on its own. -/
theorem declare_body_simP {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.declaration.Input.declare s raw) q = .ok (r, s')) :
    DeclareSimPost s k g ctr raw r s' := by
  obtain ⟨result, s₁, hinner, hfinish⟩ := declare_wrapperP hrep hrun
  have hpost : DeclareInnerPost s k g ctr raw result s₁ := by
    rcases hinner with ⟨err, hres, hs1⟩ | ⟨pre, q₁, hqeq, hinnerRun⟩
    · rw [hres, hs1]
      exact ⟨ArenasExtend.refl s, (fun bad => by cases bad), fun _ _ => IndFailCore.of_rep hrep⟩
    · exact declare_inner_simP hrep hinv hstdQuot (allReplies_suffix (hqeq ▸ hq)) hinnerRun
  cases result with
  | Ok u =>
    cases u
    obtain ⟨d, k', g', hden, hquot, hstep, hmarks, hrep'⟩ := hpost.2.1 rfl
    have hnoMod : parse.views.Input.in_module s₁ = .ok false := by
      simp [parse.views.Input.in_module, core.option.Option.is_some, hrep'.2.2.2.2.1.views.current]
    have htr := hfinish hnoMod
    simp only [parse.transaction.Input.transaction_result, core.result.Result.is_err, bind_ok] at htr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htr)
    exact ⟨k', g', hmarks, hpost.1, fun _ => ⟨d, hden, hquot, hstep, hrep'⟩,
      fun _ bad => by cases bad⟩
  | Err err =>
    have hcore := hpost.2.2 err rfl
    have hnoMod : parse.views.Input.in_module s₁ = .ok false := by
      obtain ⟨_, _, _, _, _, hmarks, _⟩ := hcore
      simp [parse.views.Input.in_module, core.option.Option.is_some, hmarks.views.current]
    have htr := hfinish hnoMod
    simp only [parse.transaction.Input.transaction_result, core.result.Result.is_err, bind_ok] at htr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htr)
    obtain ⟨g', hmarks, hfail⟩ := repFailed_of_indFailCore hcore
    exact ⟨{ k with failed := true }, g', hmarks, ArenasExtend.failOn hpost.1,
      (fun bad => by cases bad),
      fun _ _ => ⟨⟨.axiom ⟨.anonymous, [], .sort .zero⟩ false, .declareRefused⟩, rfl, hfail⟩⟩

theorem session_flush_post {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (entry : Rep s k g ctr) (post : FlushPost s out k g r) :
    FlushSimPost s k g ctr r out := by
  cases r with
  | Ok u =>
    cases u
    obtain ⟨checks, back, empty, ready⟩ := post.success rfl
    exact ⟨k.flushed, g, .flush entry.2.1 checks, post.frame.growth,
      fun _ => ⟨rfl, rfl, back, empty, post.frame.sessionReady entry ready⟩,
      fun _ bad => by cases bad⟩
  | Err err =>
    exact ⟨{ k with failed := true }, g, .flushRefused, post.frame.growth,
      (fun bad => by cases bad),
      fun _ hit => ⟨rfl, rfl, post.frame.sessionPoisoned entry (post.refusal _ hit)⟩⟩

/-- Simulate the generated flush body on a legal reply derivation
from a state without outstanding handles. The `waitOk` replies carry the workers' generated `Work.run` executions. -/
theorem flush_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    FlushSimPost s k g ctr r s' := by
  obtain ⟨entry, rows⟩ := session_supplier hrep
  exact session_flush_post hrep (flush_with_order_simP entry rows hinv hq hrun)

/-- A successful `checkpoint_after_flush` hands out the identity it was given. -/
theorem checkpoint_after_flush_owner {s s' : parse.Input} {o : U64} {q rest : Cursor pureSignature}
    {cp : parse.transaction.Checkpoint}
    (h : (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s (some o)).eval
      (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s (some o)).entry q =
      Result.ok ((core.result.Result.Ok cp, s'), rest)) : cp.owner = o := by
  rw [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at h
  obtain ⟨x, hx, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
  simp only [core.option.Option.ok_or] at hx
  cases Result.ok_injective hx
  obtain ⟨a, m1, hf1, h2⟩ :=
    Leap.Host.PureRun.body_bind_ok (b := Leap.Host.Twin.Body.Kernel.term.Terms.freeze s.t) h
  obtain ⟨⟨r1, e⟩, m2, hf2, h3⟩ := Leap.Host.PureRun.body_bind_ok h2
  obtain ⟨hv, -⟩ := Leap.Host.PureRun.body_lift_ok h3
  cases r1 with
  | Err err => simp at hv
  | Ok val1 =>
  simp at hv
  obtain ⟨_, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  obtain ⟨_, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  obtain ⟨_, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  obtain ⟨⟨_, _⟩, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  obtain ⟨⟨_, _⟩, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  obtain ⟨_, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  obtain ⟨_, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hv
  rw [← hv.1]

/-- Simulate the generated checkpoint body on a legal reply derivation
from a state without outstanding handles. The input's counter is zero or bounded by one of its draws (`hctr`); a
successful checkpoint's owner is the identity drawn in this run, fresh for the starting draws, so it exceeds the
counter. -/
theorem checkpoint_simP {iid : InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {tid : TokenId}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ σ.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s) used rest (r, s')) :
    CheckpointSimPost s k g ctr tid r s' ∧
      ∀ cp, r = .Ok cp → FreshDraw σ.draws iid cp.owner ∧ (iid, cp.owner) ∈ σ'.draws := by
  obtain ⟨⟨r1, s1⟩, u₁, u₂, rfl, hfl, hcont⟩ := BodyRun.bind hrun
  obtain ⟨σ₁, hq₁, hq₂⟩ := SimpleReplies.split hq
  have hsub₁ := SimpleReplies.draws_sub hq₁
  have hsub₂ := SimpleReplies.draws_sub hq₂
  obtain ⟨k₁, g₁, hstep₁, hext₁, hok₁, herr₁⟩ := flush_simP hrep hinv hq₁ hfl
  cases r1 with
  | Err e =>
    unfold BodyRun at hcont
    change (Body.lift (σ := Leap.Host.Twin.signature) (Result.ok (core.result.Result.Err e, s1))).eval
      (Body.lift (σ := Leap.Host.Twin.signature) (Result.ok (core.result.Result.Err e, s1))).entry (u₂ ++ rest) =
      Result.ok ((r, s'), rest) at hcont
    obtain ⟨hv, -⟩ := Leap.Host.PureRun.body_lift_ok hcont
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hv).symm
    obtain ⟨hk₁, hmarks, hfail⟩ := herr₁ e rfl
    subst hk₁
    refine ⟨⟨{ k with failed := true }, g₁, hext₁, ?_, ?_⟩, ?_⟩
    · intro cp h; simp at h
    · intro err _
      exact ⟨Model.Step.refusedInFlush .checkpoint (Or.inr (Or.inl rfl)), hmarks,
        fun h => by simp at h, fun _ => hfail⟩
    · intro cp h; simp at h
  | Ok u =>
    obtain ⟨hk₁, hg₁, hext₁', hjobs, hrep₁⟩ := hok₁ rfl
    subst hk₁
    subst g₁
    have hfOK : k.FlushOK := by cases hstep₁; assumption
    have hnf : k.failed = false := hrep.2.1
    unfold BodyRun at hcont
    change ((Body.lift (σ := Leap.Host.Twin.signature) parse.transaction.CHECKPOINTS).bind fun a =>
      (Body.read (σ := Leap.Host.Twin.signature) Leap.Statement.PureSite.nextCheckpoint a).bind fun a =>
        Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s1 a).eval
      ((Body.lift (σ := Leap.Host.Twin.signature) parse.transaction.CHECKPOINTS).bind fun a =>
      (Body.read (σ := Leap.Host.Twin.signature) Leap.Statement.PureSite.nextCheckpoint a).bind fun a =>
        Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s1 a).entry (u₂ ++ rest) =
      Result.ok ((r, s'), rest) at hcont
    obtain ⟨a₂, -, hc₁⟩ := Leap.Host.PureRun.body_bind_lift_ok hcont
    obtain ⟨a₃, mid, hread, hc₂⟩ := Leap.Host.PureRun.body_bind_ok hc₁
    obtain ⟨t, hcur⟩ := Leap.Host.PureRun.body_read_ok hread
    obtain ⟨u₃, rfl⟩ := Leap.Host.PureRun.body_prefix _ _ hc₂
    have hu₂ : u₂ = ⟨Leap.Statement.PureSite.nextCheckpoint, a₂, a₃, t⟩ :: u₃ := by
      have := hcur
      rw [← List.cons_append] at this
      exact List.append_cancel_right this
    subst hu₂
    cases hq₂ with
    | cons hr hq₃ =>
    have hsub₃ := SimpleReplies.draws_sub hq₃
    have hlegal := SimpleReplies.allLegal hq₃
    have hat : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s1 a₃) u₃ =
        Result.ok (r, s') := BodyRun.bodyAt (rest := rest) hc₂
    cases r with
    | Err err =>
      obtain ⟨hrep', hext₂⟩ := rep_checkpoint_after_flush_errP hrep₁ hat
      refine ⟨⟨k.flushed, g, hext₁.trans hext₂, ?_, ?_⟩, ?_⟩
      · intro cp h; simp at h
      · intro err' _
        exact ⟨Model.Step.refusedAfter .checkpoint (Or.inr rfl) hnf hfOK, rfl, fun _ => hrep',
          fun h => by simp [Model.K.flushed, hnf] at h⟩
      · intro cp h; simp at h
    | Ok cp =>
      cases hr with
      | drawNone =>
        exfalso
        rw [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at hc₂
        obtain ⟨x, hx, hc₃⟩ := Leap.Host.PureRun.body_bind_lift_ok hc₂
        simp only [core.option.Option.ok_or] at hx
        cases Result.ok_injective hx
        dsimp only at hc₃
        obtain ⟨hv, -⟩ := body_lift_ok' hc₃
        obtain ⟨e1, -, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
        simp at hv
      | @drawSome _ _ o _ _ hi hfresh =>
        cases hi
        have hfresh₀ : FreshDraw σ.draws iid o :=
          ⟨hfresh.1, fun p hp => hfresh.2.1 p (hsub₁ p hp), fun p hp => hfresh.2.2 p (hsub₁ p hp)⟩
        have hlt : ctr < o.val := by
          rcases hctr with h0 | ⟨v, hv, hle⟩
          · rw [h0]; exact hfresh₀.1
          · exact Nat.lt_of_le_of_lt hle (hfresh₀.2.2 _ hv rfl)
        have hcpo : cp.owner = o := checkpoint_after_flush_owner hc₂
        obtain ⟨e0, -, hrep', hext₂, hext₂'⟩ :=
          rep_checkpoint_okP (tid := tid) hrep₁ hjobs (hcpo ▸ hlt) hlegal hat
        subst hcpo
        refine ⟨⟨{ k.flushed with marks := k.entries.length :: k.marks },
          { g with marks := ⟨s', cp, tid, e0, g.rows⟩ :: g.marks }, hext₁.trans hext₂, ?_, ?_⟩, ?_⟩
        · intro cp' h
          cases h
          exact ⟨e0, by simp [Model.K.flushed], rfl, Model.Step.checkpoint hnf hfOK, hext₂'.trans hext₁',
            by simpa [Model.K.flushed] using hrep'⟩
        · intro err h; simp at h
        · intro cp' h
          cases h
          exact ⟨hfresh₀, hsub₃ _ (List.mem_cons_self ..)⟩

/-- `flush` on a live, quiescent input outside a clique returns `.Ok ()` and leaves the input unchanged (the budget
constants `STORE_BASE_BYTES` and `STORE_BYTES` evaluate). -/
private theorem flush_quiescent_selfP {s : parse.Input} {i i1 : Usize}
    (htf : s.transaction_failed = false) (hjobs : s.jobs.val = []) (hcl : s.clique = none)
    (hbase : parse.STORE_BASE_BYTES = .ok i) (hmax : parse.STORE_BYTES = .ok i1) :
    parse.Input.flush s = .ok (.Ok (), s) := by
  unfold parse.Input.flush parse.Input.flush_with_order
  simp only [parse.transaction.Input.transaction_ready, htf, Bool.false_eq_true, ↓reduceIte,
    bind_ok, hbase, hmax]
  simp only [parse.Input.check_queued_with_order, alloc.vec.Vec.is_empty, hjobs,
    List.isEmpty_nil, ↓reduceIte, bind_ok]
  simp [core.result.Result.and_then,
    parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once,
    parse.Input.clique_complete, hcl,
    parse.transaction.Input.transaction_result, core.result.Result.is_err]

/-- The twin `commit_transaction` on legal replies returns what the source returns: its two exclusive borrows hand out
the payloads with the identity write-back. -/
theorem commit_transaction_twin_src {e e' : env.Environment} {own : Option InputId} {q rest : Cursor pureSignature}
    (hq : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.commit_transaction e).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.commit_transaction e).entry q = Result.ok (e', rest)) :
    env.Environment.commit_transaction e = Result.ok e' := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.commit_transaction.eq_body] at h
  obtain ⟨b, hb, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
  obtain ⟨u, hu, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
  obtain ⟨⟨m, back⟩, mid1, hx1, h⟩ := Leap.Host.PureRun.body_bind_ok h
  have hs1 := Leap.Host.Accessors.arc_exclusive_mut_transfer .declMap hq (by exact hx1)
  obtain ⟨w, hw⟩ := Leap.Host.PureRun.body_prefix _ _ hx1
  have hq1 : AllReplies (LegalReply pureSessionProgram.closures own) mid1 := by
    rw [hw] at hq; exact Leap.Host.PureRun.allReplies_suffix hq
  obtain ⟨m1, hm1, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
  obtain ⟨b1, hb1, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
  obtain ⟨u1, hu1, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
  obtain ⟨⟨m2, back1⟩, mid2, hx2, h⟩ := Leap.Host.PureRun.body_bind_ok h
  have hs2 := Leap.Host.Accessors.arc_exclusive_mut_transfer .nameMap hq1 (by exact hx2)
  obtain ⟨hv, -⟩ := Leap.Host.PureRun.body_lift_ok h
  unfold env.Environment.commit_transaction
  simp only [hb, hu, hs1, bind_ok]
  change Std.bind (storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m) _ =
    Result.ok e'
  rw [hm1]
  rw [bind_ok]
  simp only [hb1, hu1, hs2, bind_ok]
  exact hv

/-- Simulate the generated commit body on a legal reply derivation from a state without outstanding handles. -/
theorem commit_checkpoint_owned_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest' : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s { k with marks := cut :: krest } ⟨rows, m :: rest'⟩ ctr)
    (hinv : Model.Inv { k with marks := cut :: krest })
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s m.cp) used rest
      (r, s')) :
    CommitSimPost s k m rest' rows ctr cut krest r s' := by
  have hm := hrep.2.2.2.2.1
  have hcur : s.views.current = none := hm.views.current
  rw [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at hrun
  obtain ⟨rOwn, hOwn, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨hiff, -⟩ := owns_checkpoint_iff hm hOwn
  have hrOwn : rOwn = .Ok () := hiff.mpr ⟨m, rest', rfl, rfl⟩
  subst hrOwn
  have hclMod : (if core.option.Option.is_none m.cp.views.current = true then parse.views.Input.in_module s
      else Result.ok false) = Result.ok false := by
    split
    · simp [parse.views.Input.in_module, hcur]
    · rfl
  obtain ⟨cm, hcm, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨_, _⟩, vis, hrun⟩ := BodyRun.lift_bind hrun
  cases commitVisibility vis
  rw [hclMod] at hcm
  cases Result.ok_injective hcm
  simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
  obtain ⟨x, hx, hrun⟩ := BodyRun.lift_bind hrun
  cases Result.ok_injective hx
  obtain ⟨⟨r1, s1⟩, u₁, u₂, rfl, hfl, hcont⟩ := BodyRun.bind hrun
  obtain ⟨σ₁, hq₁, hq₂⟩ := SimpleReplies.split hq
  obtain ⟨kFl, gFl, hstepFl, hExt1, hFlOk, hFlErr⟩ := flush_simP hrep hinv hq₁ hfl
  cases r1 with
  | Err err =>
    obtain ⟨hv, -⟩ := BodyRun.lift hcont
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hv).symm
    obtain ⟨hkFl, hmarks, hrf⟩ := hFlErr err rfl
    refine ⟨kFl, gFl, hExt1, ?_, ?_⟩
    · intro h; simp at h
    · intro _ _
      refine ⟨?_, ?_, hmarks, hrf⟩
      · rw [hkFl]; exact .refusedInFlush .commit (Or.inr (Or.inr rfl))
      · rw [hkFl]
  | Ok u =>
    cases u
    obtain ⟨hkFl, hgFl, hExt1', hjobs1, hrep1⟩ := hFlOk rfl
    have hFlOK : ({ k with marks := cut :: krest } : Model.K).FlushOK := by cases hstepFl; assumption
    simp only at hcont
    obtain ⟨s2, hs2, hcont⟩ := BodyRun.lift_bind hcont
    cases Result.ok_injective hs2
    obtain ⟨e5, w₁, w₂, rfl, hct, hcont⟩ := BodyRun.bind hcont
    have hlegal := SimpleReplies.allLegal hq₂
    have hlw : AllReplies (LegalReply pureSessionProgram.closures o) w₁ :=
      fun r hr => hlegal r (List.mem_append_left _ hr)
    have hct' := commit_transaction_twin_src hlw (BodyRun.truncate hct)
    -- the budget constants, read off the twin flush run
    have hfl0 : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order s false) _ _
        (core.result.Result.Ok (), s1) := hfl
    rw [Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at hfl0
    obtain ⟨rTr, hTr, hfl0⟩ := BodyRun.lift_bind hfl0
    have hrTr : rTr = .Ok () := by
      simp only [parse.transaction.Input.transaction_ready, hrep.1, Bool.false_eq_true, ↓reduceIte] at hTr
      exact (Result.ok_injective hTr).symm
    subst hrTr
    obtain ⟨iBase, hBase, hfl0⟩ := BodyRun.lift_bind hfl0
    obtain ⟨iMax, hMax, -⟩ := BodyRun.lift_bind hfl0
    have hfl1 : parse.Input.flush s1 = .ok (.Ok (), s1) :=
      flush_quiescent_selfP hrep1.1 hjobs1 hrep1.2.2.2.2.2.1.entry.2 hBase hMax
    have hown1 : parse.transaction.Input.owns_checkpoint s1 m.cp = .ok (.Ok ()) := by
      have hm1 := hrep1.2.2.2.2.1
      unfold parse.transaction.Input.owns_checkpoint at hOwn ⊢
      rw [hm1.transaction, ← hm.transaction]
      exact hOwn
    have hcur1 : s1.views.current = none := hrep1.2.2.2.2.1.views.current
    have hclMod1 : (if core.option.Option.is_none m.cp.views.current = true then parse.views.Input.in_module s1
        else Result.ok false) = Result.ok false := by
      split
      · simp [parse.views.Input.in_module, hcur1]
      · rfl
    -- the site-free tail
    obtain ⟨n1, hn1, hcont⟩ := BodyRun.lift_bind hcont
    obtain ⟨l1, hl1, hcont⟩ := BodyRun.lift_bind hcont
    obtain ⟨x1, hx1, hcont⟩ := BodyRun.lift_bind hcont
    obtain ⟨v1, hv1, hcont⟩ := BodyRun.lift_bind hcont
    obtain ⟨st, hst, hcont⟩ := BodyRun.lift_bind hcont
    cases Result.ok_injective hst
    obtain ⟨hfin, -⟩ := BodyRun.lift hcont
    have hcom1 : parse.transaction.Input.commit_checkpoint s1 m.cp = .ok (r, s') := by
      unfold parse.transaction.Input.commit_checkpoint
      rw [hown1, bind_ok]
      dsimp only
      rw [hclMod1, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hfl1]
      change Std.bind (env.Environment.commit_transaction s1.env) _ = Result.ok (r, s')
      rw [hct', bind_ok]
      simp only [hn1, hl1, hx1, hv1, bind_ok]
      exact hfin
    have hrOk : r = .Ok () := by
      split at hfin
      · obtain ⟨_, -, hfin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hfin
        simp only [parse.views.ModuleViews.clear_unexposed_undo, alloc.vec.Vec.clear, bind_ok] at hfin
        exact (Prod.mk.inj (Result.ok_injective hfin)).1.symm
      · exact (Prod.mk.inj (Result.ok_injective hfin)).1.symm
    subst hrOk
    have hrep1' : Rep s1 { k.flushed with marks := cut :: krest } ⟨rows, m :: rest'⟩ ctr := by
      simpa [hkFl, Model.K.flushed] using hrep1
    obtain ⟨hrep', hExt2⟩ := rep_commit_checkpoint_ok hrep1' hjobs1 hcom1
    exact ⟨{ k.flushed with marks := krest }, ⟨rows, rest'⟩, hExt1.trans hExt2,
      fun _ => ⟨rfl, rfl, by
          have hst := Model.Step.commit (k := { k with marks := cut :: krest }) hrep.2.1 hFlOK rfl
          simpa [Model.K.flushed] using hst, hrep'⟩,
      fun _ h => by simp at h⟩

/-! ### Queries -/

/-- What a `whnf_under` run from `s` to `s'` with result `r` establishes. -/
def WhnfSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32) (e : U32)
    (n : Usize) (r : core.result.Result U32 (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.whnf ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- What an `infer_under` run from `s` to `s'` with result `r` establishes. -/
def InferSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32) (e : U32)
    (n : Usize) (r : core.result.Result U32 (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.infer ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- What an `is_def_eq_under` run from `s` to `s'` with result `r` establishes. -/
def DefEqSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32) (a b : U32)
    (n : Usize) (r : core.result.Result Bool (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ eq, r = .Ok eq →
      ∃ ps ta tb,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
        Model.Step k (.query (.defEq ps ta tb n.val)) (.answer (.flag eq)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- Project the model step and represented state from the weak-head normalization postcondition. -/
theorem WhnfSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {params : alloc.vec.Vec U32} {e : U32}
    {n : Usize} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : WhnfSimPost s k g ctr params e n r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.whnf ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr)) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- Project the model step and represented state from the type inference postcondition. -/
theorem InferSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {params : alloc.vec.Vec U32} {e : U32}
    {n : Usize} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : InferSimPost s k g ctr params e n r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.infer ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr)) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- Project the model step and represented state from the definitional equality postcondition. -/
theorem DefEqSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {params : alloc.vec.Vec U32} {a b : U32}
    {n : Usize} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : DefEqSimPost s k g ctr params a b n r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ eq, r = .Ok eq →
      ∃ ps ta tb,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
        Model.Step k (.query (.defEq ps ta tb n.val)) (.answer (.flag eq)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr)) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- Simulate the generated weak-head normalization query on a legal reply derivation. -/
theorem whnf_under_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under s params e n) used rest (r, s')) :
    WhnfSimPost s k g ctr params e n r s' := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := session_supplier hrep
  obtain ⟨k', g', hm, hext, hok, herr⟩ :=
    session_query_post hrep (query_simP entry rows hinv hq hb)
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', g', hm, hext, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only at hmq
        rename_i ps' tm m
        obtain ⟨h1, htm, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only at hmans
        exact ⟨ps', tm, _, hps, hnd, htm, hmans, hstep, hrep'⟩
      · intro err hr
        cases hr
    | DefEq b => simp at hf
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', g', hm, hext, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

/-- Simulate the generated type-inference query on a legal reply derivation. -/
theorem infer_under_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under s params e n) used rest (r, s')) :
    InferSimPost s k g ctr params e n r s' := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := session_supplier hrep
  obtain ⟨k', g', hm, hext, hok, herr⟩ :=
    session_query_post hrep (query_simP entry rows hinv hq hb)
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', g', hm, hext, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only at hmq
        rename_i ps' tm m
        obtain ⟨h1, htm, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only at hmans
        exact ⟨ps', tm, _, hps, hnd, htm, hmans, hstep, hrep'⟩
      · intro err hr
        cases hr
    | DefEq b => simp at hf
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', g', hm, hext, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

/-- Simulate the generated definitional-equality query on a legal reply derivation. -/
theorem is_def_eq_under_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under s params a b n) used rest
      (r, s')) :
    DefEqSimPost s k g ctr params a b n r s' := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := session_supplier hrep
  obtain ⟨k', g', hm, hext, hok, herr⟩ :=
    session_query_post hrep (query_simP entry rows hinv hq hb)
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w => simp at hf
    | DefEq b0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', g', hm, hext, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only at hmq
        rename_i ps' ta tb m
        obtain ⟨h1, hta, htb, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only at hmans
        subst hmans
        exact ⟨ps', ta, tb, hps, hnd, hta, htb, hstep, hrep'⟩
      · intro err hr
        cases hr
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', g', hm, hext, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

/-! ### The per-call steps -/

private def updateHostInput (st : HostState) (iid : InputId) (inp : parse.Input) : HostState :=
  { st with inputs := (st.toSimple.updateInput iid inp).inputs }

private theorem updateHostInput_sim {hst : HostState} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp out : parse.Input} {nextK : Model.K} {nextG : RepGhost}
    (hsim : HostSim hst k g tids ownerOf ctr) (hin : hst.inputs iid = some inp)
    (hinv : Model.Inv nextK ∧ StandardQuots nextK.entries)
    (hrep : if nextK.failed then RepFailed out nextK nextG (ctr iid) else Rep out nextK nextG (ctr iid))
    (hmarks : nextG.marks = (g iid).marks) :
    HostSim (updateHostInput hst iid out) (Function.update k iid nextK) (Function.update g iid nextG)
      tids ownerOf ctr := by
  refine ⟨?_, ?_, ?_, ⟨hsim.tokens.ownerInj, hsim.tokens.liveTokens, hsim.tokens.tokenIdsMatch, ?_⟩⟩
  · intro j hj
    have old := hsim.freshInputs j hj
    have hne : j ≠ iid := by
      rintro rfl
      rw [hin] at old
      cases old.1
    simpa [updateHostInput, HostState.toSimple, SimpleState.updateInput, hne, Function.update_of_ne] using old
  · intro j newIn hnew
    by_cases hj : j = iid
    · subst j
      have : out = newIn := by
        simpa [updateHostInput, HostState.toSimple, SimpleState.updateInput] using hnew
      subst newIn
      simpa using hrep
    · have hprev : hst.inputs j = some newIn := by
        simpa [updateHostInput, HostState.toSimple, SimpleState.updateInput, hj] using hnew
      simpa [Function.update_of_ne hj] using hsim.liveInv j newIn hprev
  · intro j
    by_cases hj : j = iid
    · subst j
      simpa using hinv
    · simpa [Function.update_of_ne hj] using hsim.allInv j
  · intro j newIn hnew
    by_cases hj : j = iid
    · subst j
      simpa [updateHostInput, hmarks] using hsim.tokens.inputMarks iid inp hin
    · have hprev : hst.inputs j = some newIn := by
        simpa [updateHostInput, HostState.toSimple, SimpleState.updateInput, hj] using hnew
      simpa [updateHostInput, Function.update_of_ne hj] using hsim.tokens.inputMarks j newIn hprev

private theorem updateHostInput_meaning {hst : HostState} {ms : InputId → HandleInterp}
    {iid : InputId} {out : parse.Input} (hms : MeaningMatchesState hst ms) :
    stepMeaningPost ms (updateHostInput hst iid out) = Function.update ms iid (meaningOfInput out) := by
  funext j
  by_cases hj : j = iid
  · subst j
    simp [stepMeaningPost, updateHostInput, HostState.toSimple, SimpleState.updateInput]
  · simp only [stepMeaningPost, updateHostInput, HostState.toSimple, SimpleState.updateInput,
      hj, ↓reduceIte, Function.update_of_ne hj]
    cases hprev : hst.inputs j with
    | none => rfl
    | some inp => exact (hms.1 j inp hprev).symm

private theorem rep_phys_of_live {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : if k.failed then RepFailed s k g ctr else Rep s k g ctr) :
    RepPhysFailed s g.rows := by
  by_cases hf : k.failed = true
  · exact (show RepFailed s k g ctr from by simpa [hf] using h).2.2.1
  · exact (show Rep s k g ctr from by simpa [hf] using h).2.2.1.core

private theorem drawInv_mono {draws draws' : Draws} {n : Nat}
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (sub : ∀ p ∈ draws, p ∈ draws') (h : DrawInv draws n ownerOf ctr) :
    DrawInv draws' n ownerOf ctr := by
  refine ⟨?_, ?_⟩
  · intro oid hold
    obtain ⟨iid, hmem⟩ := h.1 oid hold
    exact ⟨iid, sub _ hmem⟩
  · intro iid
    rcases h.2 iid with hzero | ⟨v, hmem, hle⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨v, sub _ hmem, hle⟩

private theorem updateInput_step {draws draws' : Draws} {post : SimpleState} {c : Call} {ret : CallReturn c}
    {hst : HostState} {ms : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp out : parse.Input} {nextK : Model.K} {nextG : RepGhost}
    (hproj : hst.toSimple.updateInput iid out = post)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hdraw : DrawInv draws hst.nextTokenEvent ownerOf ctr) (hsub : ∀ p ∈ draws, p ∈ draws')
    (hin : hst.inputs iid = some inp) (htarget : Call.targetInput c = some iid)
    (hinput : (⟨c, ret⟩ : Event).input = iid)
    (hplain : match (generalizing := false) c, ret with
      | .checkpoint _, .Ok _ | .commitCheckpoint .., .Ok () | .rollbackCheckpoint .., .Ok () => False
      | _, _ => True)
    (hinv : Model.Inv nextK ∧ StandardQuots nextK.entries)
    (hrep : if nextK.failed then RepFailed out nextK nextG (ctr iid) else Rep out nextK nextG (ctr iid))
    (hmarks : nextG.marks = (g iid).marks)
    (hext : ArenasExtend inp out)
    (hmodel : ∀ i, ModelEventSim (fun t => if t ≤ i then ms else
      stepMeaningPost ms (updateHostInput hst iid out)) iid i ⟨c, ret⟩ (k iid) nextK (tids iid) (tids iid))
    (hbuild : BuilderAgrees ms ⟨c, ret⟩ (stepMeaningPost ms (updateHostInput hst iid out)))
    (hinspect : InspectionAgrees (stepMeaningPost ms (updateHostInput hst iid out)) ⟨c, ret⟩)
    (hdecl : match (generalizing := false) c, ret with
      | .declare j raw, .Ok () => ((ms j).readDecl raw).isSome
      | _, _ => True) :
    ∃ (hpost : HostState) (obs : HostObs c) (k' : InputId → Model.K) (g' : InputId → RepGhost)
      (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hst ⟨c, hst, ret, hpost, obs⟩ ms (stepMeaningPost ms hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawInv draws' hpost.nextTokenEvent ownerOf' ctr' := by
  let hpost := updateHostInput hst iid out
  let obs : HostObs c := ⟨[], [], hst.limits, [], []⟩
  have sameMarks (j : InputId) : (Function.update g iid nextG j).marks = (g j).marks := by
    by_cases hj : j = iid
    · subst j
      simpa using hmarks
    · simp [Function.update_of_ne hj]
  refine ⟨hpost, obs, Function.update k iid nextK, Function.update g iid nextG, tids, ownerOf, ctr,
    hproj, ?_, drawInv_mono hsub hdraw⟩
  refine ⟨updateHostInput_sim hsim hin hinv hrep hmarks, fun _ => le_rfl,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, fun _ _ => sameMarks _⟩
  · intro i j
    by_cases hj : j = iid
    · subst j
      simpa using hmodel i
    · simp [ModelEventSim, htarget, Ne.symm hj, Function.update_of_ne hj]
  · have hm : stepMeaningPost ms hpost = Function.update ms iid (meaningOfInput out) :=
      updateHostInput_meaning hms
    refine ⟨hbuild, hinspect, ?_, ?_, hdecl, ?_⟩
    · intro j _
      rw [hm]
      by_cases hj : j = iid
      · subst j
        simpa [hms.1 iid inp hin] using
          meaningOfInput_le_of_arenasExtend hext
      · simpa [Function.update_of_ne hj] using (show ms j ≤ ms j from
          ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩)
    · intro j hj
      rw [hm]
      exact Function.update_of_ne (by simpa [hinput, eq_comm] using hj) _ _
    · cases c <;> try trivial
      cases ret <;> first | exact hplain.elim | trivial
  · cases c <;> try exact sameMarks
    all_goals
      cases ret <;> first | exact hplain.elim | exact sameMarks

private theorem failedDeclareSimPost {q : Cursor pureSignature} {s out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {ret : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepFailed s k g ctr)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare s raw) q = .ok (ret, out)) :
    DeclareSimPost s k g ctr raw ret out := by
  obtain ⟨mid, hrun⟩ := of_bodyAt hrun
  unfold Twin.Body.Kernel.declaration.Input.declare at hrun
  obtain ⟨ready, hready, hrun⟩ := body_bind_lift_ok hrun
  unfold parse.transaction.Input.transaction_ready at hready
  simp only [hrep.1, ↓reduceIte] at hready
  obtain ⟨err, _, herr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hready
  cases Result.ok_injective herr
  dsimp only at hrun
  obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hout)
  have hk : { k with failed := true } = k := by
    have failed := hrep.2.1
    cases k
    cases failed
    rfl
  exact ⟨k, g, rfl, ArenasExtend.refl s, (fun h => by cases h),
    fun _ _ => ⟨⟨Model.Decl.inductive 0 List.nil, hk ▸ Model.Step.declareRefused⟩, hk.symm, hrep⟩⟩

/-- A `declare` step of the simple host, applying `declare_body_simP` directly.
The bookkeeping around it: the entry's run is the body's run on the step's cursor, whose replies are legal one by one
(`SimpleReplies.allLegal`). The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
applies `declare_body_simP` directly; an already-failed input (`RepFailed`) refuses at `transaction_ready` before reaching any site, which the
step proves on the twin's body directly. The post-state's host state, meaning map and draws' invariant follow. -/
theorem simple_declare_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {d : declaration.Declaration}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .declare iid d) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .declare iid d at hcall
  subst c
  obtain ⟨inp, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have hin : hst.inputs iid = some inp := resolved
  have hleave : some (hst.toSimple.updateInput iid out) = some post := leave
  have hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare inp d) q = .ok (ret, out) := by
    apply bodyAt_of (rest := ([] : Cursor pureSignature))
    simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
      simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have postSim : DeclareSimPost inp (k iid) (g iid) (ctr iid) d ret out := by
    by_cases hfail : (k iid).failed = true
    · exact failedDeclareSimPost (by simpa [hfail] using hrep) hrun
    · exact declare_body_simP (by simpa [hfail] using hrep) (hsim.allInv iid).1
        (hsim.allInv iid).2 (SimpleReplies.allLegal replies) hrun
  obtain ⟨nextK, nextG, hmarks, hext, hok, herr⟩ := postSim
  cases ret with
  | Ok u =>
    cases u
    obtain ⟨decl, hden, hquot, hmodel, hrepNext⟩ := hok rfl
    have hread : (msPre iid).readDecl d = some decl := by
      rw [hms.1 iid inp hin]
      exact meaningOfInput_readDecl_iff.2 hden
    have hinv : Model.Inv nextK ∧ StandardQuots nextK.entries := by
      refine ⟨Model.inv_step (hsim.allInv iid).1 hmodel, ?_⟩
      apply standardQuots_of_step (hsim.allInv iid).2 hmodel
      intro decl' hd _
      cases hd
      exact hquot
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial hinv (by simpa [hrepNext.2.1] using hrepNext) hmarks hext
      ?_ trivial trivial (by simp [hread])
    intro i
    simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
    exact ⟨decl, by simpa using hread, hquot, hmodel, trivial⟩
  | Err err =>
    obtain ⟨⟨decl, hmodel⟩, _, hrepNext⟩ := herr err rfl
    have hinv : Model.Inv nextK ∧ StandardQuots nextK.entries :=
      ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
        standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro _ _ he; cases he)⟩
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial hinv (by simpa [hrepNext.2.1] using hrepNext) hmarks hext
      ?_ trivial trivial trivial
    intro i
    simpa [ModelEventSim, Call.targetInput] using (show ∃ decl, Model.Step (k iid) (.declare decl) .err nextK from ⟨decl, hmodel⟩)

theorem failedFlushRun {q rest : Cursor pureSignature} {s out : parse.Input}
    {ret : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfailed : s.transaction_failed = true)
    (hrun : (Twin.Body.Kernel.parse.Input.flush s).eval
      (Twin.Body.Kernel.parse.Input.flush s).entry q = .ok ((ret, out), rest)) :
    ∃ err, ret = .Err err ∧ out = s := by
  simp only [Twin.Body.Kernel.parse.Input.flush,
    Twin.Body.Kernel.parse.Input.flush_with_order] at hrun
  obtain ⟨ready, hready, hrun⟩ := body_bind_lift_ok hrun
  unfold parse.transaction.Input.transaction_ready at hready
  simp only [hfailed, ↓reduceIte] at hready
  obtain ⟨err, _, herr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hready
  cases Result.ok_injective herr
  dsimp only at hrun
  obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hout)
  exact ⟨err, rfl, rfl⟩

private theorem failedFlushSimPost {q : Cursor pureSignature} {s out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ret : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepFailed s k g ctr)
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.flush s) q ([] : Cursor pureSignature) (ret, out)) :
    FlushSimPost s k g ctr ret out := by
  obtain ⟨err, hr, ho⟩ := failedFlushRun hrep.1 (by simpa only [BodyRun, List.append_nil] using hrun)
  subst ret
  subst out
  have hk : { k with failed := true } = k := by
    have failed := hrep.2.1
    cases k
    cases failed
    rfl
  exact ⟨k, g, hk ▸ Model.Step.flushRefused, ArenasExtend.refl s,
    (fun h => by cases h), fun _ _ => ⟨hk.symm, rfl, hrep⟩⟩

/-- A `flush` step of the simple host, applying `flush_simP` directly. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
applies `flush_simP` directly; an already-failed input (`RepFailed`) refuses at `transaction_ready` before reaching any site, which the
step proves on the twin's body directly. The post-state's host state, meaning map and draws' invariant follow. -/
theorem simple_flush_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .flush iid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .flush iid at hcall
  subst c
  obtain ⟨inp, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have hin : hst.inputs iid = some inp := resolved
  have hleave : some (hst.toSimple.updateInput iid out) = some post := leave
  have hrun : BodyRun (Twin.Body.Kernel.parse.Input.flush inp) q ([] : Cursor pureSignature) (ret, out) := by
    simpa only [BodyRun, List.append_nil, pureSessionProgram, pureSessionImpl,
      Occurrence.BodyImplementation.implementation, simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have postSim : FlushSimPost inp (k iid) (g iid) (ctr iid) ret out := by
    by_cases hfail : (k iid).failed = true
    · exact failedFlushSimPost (by simpa [hfail] using hrep) hrun
    · exact flush_simP (by simpa [hfail] using hrep) (hsim.allInv iid).1
        replies hrun
  obtain ⟨nextK, nextG, hmodel, hext, hok, herr⟩ := postSim
  have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
    ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
      standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro d h; cases h)⟩
  have ⟨hmarks, hrepNext⟩ : nextG.marks = (g iid).marks ∧
      (if nextK.failed then RepFailed out nextK nextG (ctr iid) else Rep out nextK nextG (ctr iid)) := by
    cases ret with
    | Ok u =>
      cases u
      obtain ⟨_, hg, _, _, h⟩ := hok rfl
      subst nextG
      exact ⟨rfl, by simpa only [h.2.1, Bool.false_eq_true, ↓reduceIte] using h⟩
    | Err err =>
      obtain ⟨_, hm, h⟩ := herr err rfl
      exact ⟨hm, by simpa only [h.2.1, ↓reduceIte] using h⟩
  refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
    hin rfl rfl trivial invNext hrepNext hmarks hext ?_ trivial trivial trivial
  intro i
  cases ret with
  | Ok u =>
    cases u
    simpa [ModelEventSim, Call.targetInput] using hmodel
  | Err err =>
    simpa [ModelEventSim, Call.targetInput] using hmodel

private def checkpointHost (hst : HostState) (iid : InputId) (out : parse.Input)
    (cp : parse.transaction.Checkpoint) : HostState :=
  { updateHostInput hst iid out with
    tokens := ((hst.toSimple.updateInput iid out).allocToken cp).tokens
    nextTokenEvent := hst.nextTokenEvent + 1
    activeOwnerIds := Function.update hst.activeOwnerIds iid
      (hst.nextTokenEvent :: hst.activeOwnerIds iid)
    tokenOwnerIds := fun tid =>
      if tid = (hst.nextTokenEvent, 0) then some hst.nextTokenEvent else hst.tokenOwnerIds tid }

private theorem checkpointHost_sim {hst : HostState} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp out : parse.Input} {nextK : Model.K} {nextG : RepGhost}
    {cp : parse.transaction.Checkpoint} {e0 : env.Environment} {draws : Draws}
    (hsim : HostSim hst k g tids ownerOf ctr) (hin : hst.inputs iid = some inp)
    (hdraw : DrawInv draws hst.nextTokenEvent ownerOf ctr) (hfresh : FreshDraw draws iid cp.owner)
    (hinv : Model.Inv nextK ∧ StandardQuots nextK.entries)
    (hrep : Rep out nextK nextG cp.owner.val)
    (hmarks : nextG.marks = ⟨out, cp, (hst.nextTokenEvent, 0), e0, (g iid).rows⟩ :: (g iid).marks) :
    HostSim (checkpointHost hst iid out cp) (Function.update k iid nextK) (Function.update g iid nextG)
      (Function.update tids iid ((hst.nextTokenEvent, 0) :: tids iid))
      (Function.update ownerOf hst.nextTokenEvent cp.owner)
      (Function.update ctr iid cp.owner.val) := by
  let oid := hst.nextTokenEvent
  let tid : TokenId := (oid, 0)
  let hpost := checkpointHost hst iid out cp
  have oldTid {j : Nat} (hj : j < oid) : (j, 0) ≠ tid := fun h =>
    Nat.ne_of_lt hj (congrArg Prod.fst h)
  have oldToken {j : Nat} (hj : j < oid) : hpost.tokens (j, 0) = hst.tokens (j, 0) := by
    simp [hpost, checkpointHost, HostState.toSimple, SimpleState.allocToken, SimpleState.updateInput,
      oldTid hj, tid, oid]
  have oldOwner {j : Nat} (hj : j < oid) : ownerOf j ≠ cp.owner := by
    obtain ⟨source, member⟩ := hdraw.1 j hj
    exact hfresh.2.1 (source, ownerOf j) member
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    have old := hsim.freshInputs j hj
    have hne : j ≠ iid := by
      rintro rfl
      rw [hin] at old
      cases old.1
    simpa [checkpointHost, updateHostInput, HostState.toSimple, SimpleState.updateInput, hne,
      Function.update_of_ne] using old
  · intro j newIn hnew
    by_cases hj : j = iid
    · subst j
      have : out = newIn := by
        simpa [checkpointHost, updateHostInput, HostState.toSimple, SimpleState.updateInput] using hnew
      subst newIn
      simpa [hrep.2.1] using hrep
    · have hprev : hst.inputs j = some newIn := by
        simpa [checkpointHost, updateHostInput, HostState.toSimple, SimpleState.updateInput, hj] using hnew
      simpa [Function.update_of_ne hj] using hsim.liveInv j newIn hprev
  · intro j
    by_cases hj : j = iid
    · subst j
      simpa using hinv
    · simpa [Function.update_of_ne hj] using hsim.allInv j
  · intro a b ha hb he
    change a < oid + 1 at ha
    change b < oid + 1 at hb
    by_cases hA : a = oid
    · subst a
      by_cases hB : b = oid
      · exact hB.symm
      · have hb' : b < oid := by omega
        exact (oldOwner hb' (by simpa [oid, Function.update_of_ne hB] using he.symm)).elim
    · have ha' : a < oid := by omega
      by_cases hB : b = oid
      · subst b
        exact (oldOwner ha' (by simpa [oid, Function.update_of_ne hA] using he)).elim
      · have hb' : b < oid := by omega
        exact hsim.tokens.ownerInj a b ha' hb'
          (by simpa [oid, Function.update_of_ne hA, Function.update_of_ne hB] using he)
  · intro token entry hentry
    change (if token = tid then some cp else hst.tokens token) = some entry at hentry
    by_cases ht : token = tid
    · subst token
      simp only [↓reduceIte, Option.some.injEq] at hentry
      subst entry
      exact ⟨oid, Nat.lt_succ_self _, rfl, by simp [checkpointHost, tid, oid], by simp [oid]⟩
    · simp only [ht, ↓reduceIte] at hentry
      obtain ⟨j, hj, hjt, howner, hcp⟩ := hsim.tokens.liveTokens token entry hentry
      exact ⟨j, Nat.lt_succ_of_lt hj, hjt, by simpa [checkpointHost, tid, oid, ht] using howner,
        by simpa [oid, Function.update_of_ne (Nat.ne_of_lt hj)] using hcp⟩
  · intro token j howner
    change (if token = tid then some oid else hst.tokenOwnerIds token) = some j at howner
    by_cases ht : token = tid
    · subst token
      simp only [↓reduceIte, Option.some.injEq] at howner
      subst j
      exact ⟨cp, by simp [checkpointHost, HostState.toSimple, SimpleState.allocToken, SimpleState.updateInput, tid, oid],
        rfl, Nat.lt_succ_self _⟩
    · simp only [ht, ↓reduceIte] at howner
      obtain ⟨entry, hentry, hjt, hj⟩ := hsim.tokens.tokenIdsMatch token j howner
      exact ⟨entry, by simpa [checkpointHost, HostState.toSimple, SimpleState.allocToken, SimpleState.updateInput,
          tid, oid, ht] using hentry, hjt, Nat.lt_succ_of_lt hj⟩
  · intro j newIn hnew
    by_cases hj : j = iid
    · subst j
      obtain ⟨oldTids, oldLen, oldBound, oldAlign⟩ := hsim.tokens.inputMarks iid inp hin
      simp only [checkpointHost, Function.update_self, hmarks, List.map_cons, oldTids,
        List.length_cons, oldLen, true_and]
      refine ⟨?_, ?_⟩
      · intro t hmem
        rcases List.mem_cons.mp hmem with he | hmem
        · exact he.symm ▸ Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (oldBound _ hmem)
      · intro pos j m hpos hm
        cases pos with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hpos hm
          subst j m
          refine ⟨by simp, rfl, fun c hc => ?_⟩
          simpa [checkpointHost, HostState.toSimple, SimpleState.allocToken, SimpleState.updateInput] using hc.symm
        | succ pos =>
          simp only [List.getElem?_cons_succ] at hpos hm
          have hlt : j < oid := oldBound j (List.mem_of_getElem? hpos)
          obtain ⟨hp, ht, hc⟩ := oldAlign pos j m hpos hm
          exact ⟨by simpa [oid, Function.update_of_ne (Nat.ne_of_lt hlt)] using hp, ht,
            fun c h => hc c ((oldToken hlt).symm ▸ h)⟩
    · have hprev : hst.inputs j = some newIn := by
        simpa [checkpointHost, updateHostInput, HostState.toSimple, SimpleState.updateInput, hj] using hnew
      obtain ⟨oldTids, oldLen, oldBound, oldAlign⟩ := hsim.tokens.inputMarks j newIn hprev
      simp only [checkpointHost, Function.update_of_ne hj]
      refine ⟨oldTids, oldLen, fun t ht => Nat.lt_succ_of_lt (oldBound t ht), ?_⟩
      intro pos x m hx hm
      have hlt : x < oid := oldBound x (List.mem_of_getElem? hx)
      obtain ⟨hp, ht, hc⟩ := oldAlign pos x m hx hm
      exact ⟨by simpa [oid, Function.update_of_ne (Nat.ne_of_lt hlt)] using hp, ht,
        fun c h => hc c ((oldToken hlt).symm ▸ h)⟩

private theorem failedCheckpointSimPost {q : Cursor pureSignature} {s out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {tid : TokenId}
    {ret : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepFailed s k g ctr)
    (hcall : BodyRun (Twin.Body.Kernel.parse.transaction.Input.checkpoint s) q
      ([] : Cursor pureSignature) (ret, out)) :
    CheckpointSimPost s k g ctr tid ret out := by
  simp only [BodyRun, List.append_nil, Twin.Body.Kernel.parse.transaction.Input.checkpoint] at hcall
  obtain ⟨⟨r, s₁⟩, mid, hflush, hrun⟩ := body_bind_ok hcall
  obtain ⟨err, hr, hs⟩ := failedFlushRun hrep.1 hflush
  subst r
  subst s₁
  dsimp only at hrun
  obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hout)
  refine ⟨k, g, ArenasExtend.refl s, (fun _ h => by cases h), fun _ _ => ?_⟩
  exact ⟨Model.Step.refusedBefore .checkpoint (Or.inr (Or.inl rfl)), rfl,
    (fun h => by rw [hrep.2.1] at h; cases h), fun _ => hrep⟩

private theorem checkpoint_success_step {draws draws' : Draws} {post : SimpleState}
    {hst : HostState} {ms : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp out : parse.Input} {nextK : Model.K} {nextG : RepGhost}
    {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    (hproj : (hst.toSimple.updateInput iid out).allocToken cp = post)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hdraw : DrawInv draws hst.nextTokenEvent ownerOf ctr) (hsub : ∀ p ∈ draws, p ∈ draws')
    (hin : hst.inputs iid = some inp)
    (hfresh : FreshDraw draws iid cp.owner) (hmem : (iid, cp.owner) ∈ draws')
    (hstep : Model.Step (k iid) .checkpoint .ok nextK)
    (hrep : Rep out nextK nextG cp.owner.val)
    (hmarks : nextG.marks = ⟨out, cp, (hst.nextTokenEvent, 0), e0, (g iid).rows⟩ :: (g iid).marks)
    (hgrow : ArenasExtend inp out) (hshrink : ArenasExtend out inp) :
    ∃ (hpost : HostState) (obs : HostObs (.checkpoint iid)) (k' : InputId → Model.K)
      (g' : InputId → RepGhost) (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hst ⟨.checkpoint iid, hst, .Ok (hst.nextTokenEvent, 0), hpost, obs⟩ ms (stepMeaningPost ms hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawInv draws' hpost.nextTokenEvent ownerOf' ctr' := by
  let oid := hst.nextTokenEvent
  let tid : TokenId := (oid, 0)
  let hpost := checkpointHost hst iid out cp
  let own' := Function.update ownerOf oid cp.owner
  let ctr' := Function.update ctr iid cp.owner.val
  let tids' := Function.update tids iid (tid :: tids iid)
  let obs : HostObs (.checkpoint iid) := ⟨[], [], hst.limits, [], []⟩
  have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
    ⟨Model.inv_step (hsim.allInv iid).1 hstep,
      standardQuots_of_step (hsim.allInv iid).2 hstep (by intro d h; cases h)⟩
  have sameMeaning : meaningOfInput out = ms iid := by
    rw [hms.1 iid inp hin]
    exact meaningOfInput_eq_of_mutual_arenasExtend hshrink hgrow
  have msPost : stepMeaningPost ms hpost = ms := by
    change stepMeaningPost ms (updateHostInput hst iid out) = ms
    rw [updateHostInput_meaning hms, sameMeaning]
    funext j
    by_cases hj : j = iid
    · subst j; simp
    · exact Function.update_of_ne hj _ _
  have counter : ctr iid ≤ cp.owner.val := by
    rcases hdraw.2 iid with hzero | ⟨v, hmem, hle⟩
    · rw [hzero]; exact Nat.zero_le _
    · exact hle.trans (Nat.le_of_lt (hfresh.2.2 (iid, v) hmem rfl))
  refine ⟨hpost, obs, Function.update k iid nextK, Function.update g iid nextG,
    tids', own', ctr', hproj, ?_, ?_⟩
  · refine ⟨checkpointHost_sim hsim hin hdraw hfresh invNext hrep hmarks,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = iid
      · subst j; simpa [ctr'] using counter
      · simp [ctr', Function.update_of_ne hj]
    · intro j hs
      have hne : j ≠ iid := fun e => by subst j; exact hs tid rfl
      exact Function.update_of_ne hne _ _
    · intro j hj
      exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
    · intro i j
      by_cases hj : j = iid
      · subst j
        simpa [ModelEventSim, Call.targetInput, tids', tid, oid] using hstep
      · simp [ModelEventSim, Call.targetInput, tids', Ne.symm hj, Function.update_of_ne hj]
    · rw [msPost]
      exact ⟨trivial, trivial, fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
        fun _ _ => rfl, trivial, rfl⟩
    · exact ⟨⟨out, cp, tid, e0, (g iid).rows⟩, by simpa [tid, oid] using hmarks, rfl, sameMeaning⟩
    · intro j hj
      have hne : j ≠ iid := fun e => by subst j; exact hj rfl
      rw [Function.update_of_ne hne]
  · refine ⟨?_, ?_⟩
    · intro j hj
      change j < oid + 1 at hj
      by_cases he : j = oid
      · subst j
        exact ⟨iid, by simpa [own'] using hmem⟩
      · have hj' : j < oid := by omega
        obtain ⟨source, member⟩ := hdraw.1 j hj'
        exact ⟨source, by simpa [own', Function.update_of_ne he] using hsub _ member⟩
    · intro j
      by_cases hj : j = iid
      · subst j
        exact Or.inr ⟨cp.owner, hmem, by simp [ctr']⟩
      · rcases hdraw.2 j with hz | ⟨v, hv, hl⟩
        · exact Or.inl (by simpa [ctr', Function.update_of_ne hj] using hz)
        · exact Or.inr ⟨v, hsub _ hv, by simpa [ctr', Function.update_of_ne hj] using hl⟩

/-- A `checkpoint` step of the simple host, applying `checkpoint_simP` directly. The
bookkeeping around it: the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey
the rules from the step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a
represented input (`Rep`) applies `checkpoint_simP` directly, with `hctr` from the draws' invariant; an already-failed input (`RepFailed`)
refuses before reaching any site, which the step proves on the twin's body directly. On success the new token's owner
is the fresh draw `checkpoint_simP` returns, which re-establishes the draws' invariant for the new event and for the
input's counter. -/
theorem simple_checkpoint_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .checkpoint iid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  classical
  obtain ⟨c, ret⟩ := ev
  change c = .checkpoint iid at hcall
  subst c
  obtain ⟨inp, q, ⟨out, raw⟩, staged, resolved, ran, replies, leave⟩ := hstep
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have hin : hst.inputs iid = some inp := resolved
  let tid : TokenId := (hst.nextTokenEvent, 0)
  have hrun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.checkpoint inp) q
      ([] : Cursor pureSignature) (raw, out) := by
    simpa only [BodyRun, List.append_nil, pureSessionProgram, pureSessionImpl,
      Occurrence.BodyImplementation.implementation, simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have postSim : CheckpointSimPost inp (k iid) (g iid) (ctr iid) tid raw out ∧
      ∀ cp, raw = .Ok cp → FreshDraw draws iid cp.owner ∧ (iid, cp.owner) ∈ draws' := by
    by_cases hfail : (k iid).failed = true
    · have hfailed : RepFailed inp (k iid) (g iid) (ctr iid) := by simpa [hfail] using hrep
      refine ⟨failedCheckpointSimPost hfailed hrun, ?_⟩
      intro cp hcp
      subst raw
      obtain ⟨_, _, _, hok, _⟩ := failedCheckpointSimPost (tid := tid) hfailed hrun
      obtain ⟨_, _, _, hm, _⟩ := hok cp rfl
      cases hm with
      | checkpoint hk _ => simp [hfail] at hk
    · exact checkpoint_simP (by simpa [hfail] using hrep) (hsim.allInv iid).1 (hdraw.2 iid) replies hrun
  obtain ⟨⟨nextK, nextG, hgrow, hok, herr⟩, hdrawn⟩ := postSim
  cases raw <;> cases ret
  case Ok.Ok cp token =>
    change (if token = tid then some ((hst.toSimple.updateInput iid out).allocToken cp) else none) = some post at leave
    split at leave
    · rename_i htoken
      subst token
      obtain ⟨e0, _, hm, hs, hshrink, hrep'⟩ := hok cp rfl
      obtain ⟨hfresh, hmem⟩ := hdrawn cp rfl
      exact checkpoint_success_step (Option.some.inj leave) hsim hms hdraw (SimpleReplies.draws_sub replies)
        hin hfresh hmem hs hrep' (by rw [hm]) hgrow hshrink
    · cases leave
  case Err.Err errRaw err =>
    change (if errRaw = err then some (hst.toSimple.updateInput iid out) else none) = some post at leave
    split at leave
    · obtain ⟨hs, hm, hp, hf⟩ := herr errRaw rfl
      have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
        ⟨Model.inv_step (hsim.allInv iid).1 hs,
          standardQuots_of_step (hsim.allInv iid).2 hs (by intro d h; cases h)⟩
      have hrep' : if nextK.failed then RepFailed out nextK nextG (ctr iid) else Rep out nextK nextG (ctr iid) := by
        cases he : nextK.failed
        · simpa [he] using hp he
        · simpa [he] using hf he
      refine updateInput_step (Option.some.inj leave) hsim hms hdraw (SimpleReplies.draws_sub replies)
        hin rfl rfl trivial invNext hrep' hm hgrow ?_ trivial trivial trivial
      intro i
      simpa [ModelEventSim, Call.targetInput] using hs
    · cases leave
  all_goals contradiction

private theorem rep_marks_of_live {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : if k.failed then RepFailed s k g ctr else Rep s k g ctr) :
    RepMarks s k g ctr := by
  by_cases hf : k.failed = true
  · exact (show RepFailed s k g ctr from by simpa [hf] using h).2.2.2.2.1
  · exact (show Rep s k g ctr from by simpa [hf] using h).2.2.2.2.1

private theorem ownedToken_top {hst : HostState} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp : parse.Input} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    {m : SavedMark} {rest : List SavedMark}
    (hsim : HostSim hst k g tids ownerOf ctr) (hin : hst.inputs iid = some inp)
    (htoken : hst.tokens tid = some cp) (hmarks : (g iid).marks = m :: rest)
    (hown : m.cp.owner = cp.owner) :
    cp = m.cp ∧ m.tokenId = tid ∧ tids iid = tid :: (tids iid).tail := by
  obtain ⟨oid, hlt, htid, _, hcp⟩ := hsim.tokens.liveTokens tid cp htoken
  obtain ⟨htids, hlen, hbound, halign⟩ := hsim.tokens.inputMarks iid inp hin
  cases hs : hst.activeOwnerIds iid with
  | nil => simp [hs, hmarks] at hlen
  | cons head owners =>
    have hhead : head < hst.nextTokenEvent := hbound head (by simp [hs])
    obtain ⟨hmo, hmt, hcp'⟩ := halign 0 head m (by simp [hs]) (by simp [hmarks])
    have heq : head = oid := hsim.tokens.ownerInj head oid hhead hlt
      (hmo.symm.trans (hown.trans hcp))
    subst head
    exact ⟨hcp' cp (htid ▸ htoken), hmt.trans htid.symm, by simp only [htids, hs, htid, List.map_cons, List.tail_cons]⟩

private def popHostMark (hst : HostState) (iid : InputId) (out : parse.Input) : HostState :=
  { updateHostInput hst iid out with
    activeOwnerIds := Function.update hst.activeOwnerIds iid
      (hst.activeOwnerIds iid).tail }

private theorem popHostMark_sim {hst : HostState} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp out : parse.Input} {nextK : Model.K} {nextG : RepGhost}
    {m : SavedMark} {rest : List SavedMark}
    (hsim : HostSim hst k g tids ownerOf ctr) (hin : hst.inputs iid = some inp)
    (hinv : Model.Inv nextK ∧ StandardQuots nextK.entries)
    (hrep : Rep out nextK nextG (ctr iid))
    (hmarks : (g iid).marks = m :: rest) (hmarks' : nextG.marks = rest) :
    HostSim (popHostMark hst iid out) (Function.update k iid nextK) (Function.update g iid nextG)
      (Function.update tids iid (tids iid).tail) ownerOf ctr := by
  refine ⟨?_, ?_, ?_, ⟨hsim.tokens.ownerInj, hsim.tokens.liveTokens, hsim.tokens.tokenIdsMatch, ?_⟩⟩
  · intro j hj
    have old := hsim.freshInputs j hj
    have hne : j ≠ iid := by
      rintro rfl
      rw [hin] at old
      cases old.1
    simpa [popHostMark, updateHostInput, HostState.toSimple, SimpleState.updateInput, hne,
      Function.update_of_ne] using old
  · intro j newIn hnew
    by_cases hj : j = iid
    · subst j
      have : out = newIn := by
        simpa [popHostMark, updateHostInput, HostState.toSimple, SimpleState.updateInput] using hnew
      subst newIn
      simpa [hrep.2.1] using hrep
    · have hprev : hst.inputs j = some newIn := by
        simpa [popHostMark, updateHostInput, HostState.toSimple, SimpleState.updateInput, hj] using hnew
      simpa [Function.update_of_ne hj] using hsim.liveInv j newIn hprev
  · intro j
    by_cases hj : j = iid
    · subst j
      simpa using hinv
    · simpa [Function.update_of_ne hj] using hsim.allInv j
  · intro j newIn hnew
    by_cases hj : j = iid
    · subst j
      obtain ⟨htids, hlen, hbound, halign⟩ := hsim.tokens.inputMarks iid inp hin
      cases ha : hst.activeOwnerIds iid with
      | nil => simp [ha, hmarks] at hlen
      | cons head owners =>
        simp only [popHostMark, updateHostInput, Function.update_self, hmarks', ha, List.tail_cons]
        refine ⟨by simp only [htids, ha, List.map_cons, List.tail_cons], ?_, ?_, ?_⟩
        · simpa [ha, hmarks] using hlen
        · intro x hx
          exact hbound x (by rw [ha]; exact List.mem_cons_of_mem _ hx)
        · intro pos x saved hx hm
          exact halign (pos + 1) x saved (by simpa [ha] using hx) (by simpa [hmarks] using hm)
    · have hprev : hst.inputs j = some newIn := by
        simpa [popHostMark, updateHostInput, HostState.toSimple, SimpleState.updateInput, hj] using hnew
      simpa [popHostMark, updateHostInput, Function.update_of_ne hj] using hsim.tokens.inputMarks j newIn hprev

private theorem failedOwnedCommitRun {s out : parse.Input} {cp : parse.transaction.Checkpoint}
    {q : Cursor pureSignature} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : RepFailed s k g ctr)
    (hown : parse.transaction.Input.owns_checkpoint s cp = .ok (.Ok ()))
    (hbody : BodyRun (Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s cp) q
      ([] : Cursor pureSignature) (r, out)) :
    ∃ err, r = .Err err ∧ out = s := by
  simp only [BodyRun, List.append_nil, Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint] at hbody
  obtain ⟨owned, he, next⟩ := body_bind_lift_ok hbody
  rw [hown] at he
  cases Result.ok_injective he
  dsimp only at next
  obtain ⟨inModule, hmodule, afterModule⟩ := body_bind_lift_ok next
  have hcur := hrep.2.2.2.2.1.views.current
  have hmod : (if core.option.Option.is_none cp.views.current = true
      then parse.views.Input.in_module s else Result.ok false) = .ok false := by
    split
    · simp [parse.views.Input.in_module, hcur]
    · rfl
  rw [hmod] at hmodule
  cases Result.ok_injective hmodule
  obtain ⟨⟨_, _⟩, vis, afterModule⟩ := body_bind_lift_ok afterModule
  cases commitVisibility vis
  obtain ⟨branch, mid, branchRun, afterBranch⟩ := body_bind_ok afterModule
  replace branchRun := (body_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans branchRun
  obtain ⟨hb, _⟩ := Leap.Host.PureRun.body_lift_ok branchRun
  cases Result.ok_injective hb
  dsimp only at afterBranch
  obtain ⟨⟨fl, sFl⟩, mid', flushRun, afterFlush⟩ := body_bind_ok afterBranch
  obtain ⟨err, fr, fo⟩ := failedFlushRun hrep.1 flushRun
  subst fl
  subst sFl
  dsimp only at afterFlush
  obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok afterFlush
  obtain ⟨hr, ho⟩ := Prod.mk.inj (Result.ok_injective hout)
  exact ⟨err, hr.symm, ho.symm⟩

private theorem commit_success_step {draws draws' : Draws} {post : SimpleState}
    {hst : HostState} {ms : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp out : parse.Input} {nextK : Model.K} {nextG : RepGhost}
    {tid : TokenId} {m : SavedMark} {rest : List SavedMark}
    (hproj : hst.toSimple.updateInput iid out = post)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hdraw : DrawInv draws hst.nextTokenEvent ownerOf ctr) (hsub : ∀ p ∈ draws, p ∈ draws')
    (hin : hst.inputs iid = some inp) (htids : tids iid = tid :: (tids iid).tail)
    (hstep : Model.Step (k iid) .commit .ok nextK)
    (hrep : Rep out nextK nextG (ctr iid))
    (hmarks : (g iid).marks = m :: rest) (hmarks' : nextG.marks = rest)
    (hext : ArenasExtend inp out) :
    ∃ (hpost : HostState) (obs : HostObs (.commitCheckpoint iid tid)) (k' : InputId → Model.K)
      (g' : InputId → RepGhost) (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hst ⟨.commitCheckpoint iid tid, hst, .Ok (), hpost, obs⟩ ms (stepMeaningPost ms hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawInv draws' hpost.nextTokenEvent ownerOf' ctr' := by
  let hpost := popHostMark hst iid out
  let obs : HostObs (.commitCheckpoint iid tid) := ⟨[], [], hst.limits, [], []⟩
  let tids' := Function.update tids iid (tids iid).tail
  have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
    ⟨Model.inv_step (hsim.allInv iid).1 hstep,
      standardQuots_of_step (hsim.allInv iid).2 hstep (by intro d h; cases h)⟩
  refine ⟨hpost, obs, Function.update k iid nextK, Function.update g iid nextG,
    tids', ownerOf, ctr, hproj, ?_, drawInv_mono hsub hdraw⟩
  refine ⟨popHostMark_sim hsim hin invNext hrep hmarks hmarks', fun _ => le_rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hj : j = iid
    · subst j
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
        Function.update_self, tids']
      exact ⟨(tids iid).tail, htids, hstep, rfl⟩
    · simp [ModelEventSim, Call.targetInput, tids', Ne.symm hj, Function.update_of_ne hj]
  · have hm : stepMeaningPost ms hpost = Function.update ms iid (meaningOfInput out) :=
      updateHostInput_meaning hms
    rw [hm]
    refine ⟨trivial, trivial, ?_, ?_, trivial, trivial⟩
    · intro j _
      by_cases hj : j = iid
      · subst j
        simpa [hms.1 iid inp hin] using
          meaningOfInput_le_of_arenasExtend hext
      · simpa [Function.update_of_ne hj] using (show ms j ≤ ms j from
          ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩)
    · intro j hj
      have hne : j ≠ iid := fun e => by subst j; exact hj rfl
      exact Function.update_of_ne hne _ _
  · exact ⟨m, rest, hmarks, by simpa using hmarks'⟩
  · intro j hj
    have hne : j ≠ iid := fun e => by subst j; exact hj rfl
    rw [Function.update_of_ne hne]

/-- A `commitCp` step of the simple host, applying `commit_checkpoint_owned_simP` directly. The
bookkeeping around it: the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey
the rules from the step's draws without handles. The target input's `HostSim.liveInv` arm and the token select the
case: a represented input whose innermost mark is the token's (`Rep`, owned) applies `commit_checkpoint_owned_simP` directly; an already-failed input
(`RepFailed`) and a token that is not the innermost mark's (unowned, refused by `owns_checkpoint_iff` before the
flush) refuse before reaching any site, which the step proves on the twin's body directly. The post-state's host
state, meaning map and draws' invariant follow. -/
theorem simple_commit_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {tid : TokenId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .commitCheckpoint iid tid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .commitCheckpoint iid tid at hcall
  subst c
  obtain ⟨⟨inp, cp⟩, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have ⟨hin, htoken⟩ : hst.inputs iid = some inp ∧ hst.tokens tid = some cp := by
    change (hst.inputs iid).bind (fun x => (hst.tokens tid).bind fun y => some (x, y)) =
      some (inp, cp) at resolved
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at resolved
    obtain ⟨found, hf, token, ht, eq⟩ := resolved
    cases eq
    exact ⟨hf, ht⟩
  have hleave : some (hst.toSimple.updateInput iid out) = some post := leave
  have hrun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint inp cp) q
      ([] : Cursor pureSignature) (ret, out) := by
    simpa only [BodyRun, List.append_nil, pureSessionProgram, pureSessionImpl,
      Occurrence.BodyImplementation.implementation, simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have finishRefused (err : error_ast.Error error.Diagnostic) (hr : ret = .Err err) (ho : out = inp) :
      ∃ (hpost : HostState) (obs : HostObs (.commitCheckpoint iid tid)) (k' : InputId → Model.K)
        (g' : InputId → RepGhost) (tids' : InputId → List TokenId)
        (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
        hpost.toSimple = post ∧
        StepSimStep hst ⟨.commitCheckpoint iid tid, hst, ret, hpost, obs⟩ msPre (stepMeaningPost msPre hpost)
          k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
        DrawInv draws' hpost.nextTokenEvent ownerOf' ctr' := by
    subst ret
    subst out
    refine updateInput_step (c := .commitCheckpoint iid tid) (ret := .Err err) (Option.some.inj hleave) hsim hms
      hdraw (SimpleReplies.draws_sub replies) hin rfl rfl trivial (hsim.allInv iid) hrep rfl (ArenasExtend.refl inp)
      ?_ trivial trivial trivial
    intro i
    simpa [ModelEventSim, Call.targetInput] using
      (Model.Step.refusedBefore (k := k iid) .commit (Or.inr (Or.inr rfl)))
  have hbody := hrun
  simp only [BodyRun, List.append_nil, Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint] at hbody
  obtain ⟨owned, hown, afterOwned⟩ := body_bind_lift_ok hbody
  cases owned with
  | Err err =>
    dsimp only at afterOwned
    obtain ⟨he, _⟩ := Leap.Host.PureRun.body_lift_ok afterOwned
    obtain ⟨hr, ho⟩ := Prod.mk.inj (Result.ok_injective he)
    exact finishRefused err hr.symm ho.symm
  | Ok u =>
    cases u
    by_cases hfail : (k iid).failed = true
    · obtain ⟨err, hr, ho⟩ := failedOwnedCommitRun (by simpa [hfail] using hrep) hown hrun
      exact finishRefused err hr ho
    have hp : Rep inp (k iid) (g iid) (ctr iid) := by simpa [hfail] using hrep
    have hm := rep_marks_of_live hrep
    obtain ⟨m, rest, hmarks, howner⟩ := (owns_checkpoint_iff hm hown).1.mp rfl
    obtain ⟨hc, _, htids⟩ := ownedToken_top hsim hin htoken hmarks howner
    have len := hm.model.lenEq
    rw [hmarks] at len
    obtain ⟨cut, krest, hkMarks⟩ : ∃ cut rest, (k iid).marks = cut :: rest := by
      cases h : (k iid).marks with
      | nil => simp [h] at len
      | cons cut rest => exact ⟨cut, rest, rfl⟩
    have kEq : { k iid with marks := cut :: krest } = k iid := by
      rw [← hkMarks]
    have gEq : (⟨(g iid).rows, m :: rest⟩ : RepGhost) = g iid := by
      rw [← hmarks]
    have postSim : CommitSimPost inp (k iid) m rest (g iid).rows (ctr iid) cut krest ret out :=
      commit_checkpoint_owned_simP (by simpa only [kEq, gEq] using hp) (by simpa only [kEq] using (hsim.allInv iid).1)
        replies (hc ▸ hrun)
    obtain ⟨nextK, nextG, hext, hok, herr⟩ := postSim
    cases ret with
    | Ok u =>
      cases u
      obtain ⟨_, hg, hstep', hrep'⟩ := hok rfl
      rw [kEq] at hstep'
      exact commit_success_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
        hin htids hstep' hrep' hmarks (by rw [hg]) hext
    | Err err =>
      obtain ⟨hstep', hf, hg, hrep'⟩ := herr err rfl
      rw [kEq] at hstep'
      have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
        ⟨Model.inv_step (hsim.allInv iid).1 hstep',
          standardQuots_of_step (hsim.allInv iid).2 hstep' (by intro d h; cases h)⟩
      refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
        hin rfl rfl trivial invNext (by simpa [hf] using hrep') (hg.trans hmarks.symm) hext
        ?_ trivial trivial trivial
      intro i
      simpa [ModelEventSim, Call.targetInput] using hstep'

private def dropHostToken (st : HostState) (tid : TokenId) : HostState :=
  { st with
    tokens := (st.toSimple.dropToken tid).tokens
    tokenOwnerIds := fun t => if t = tid then none else st.tokenOwnerIds t }

private theorem dropHostToken_sim {st : HostState} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hsim : HostSim st k g tids ownerOf ctr) (iid : InputId) (tid : TokenId) :
    HostSim (dropHostToken st tid) k g tids ownerOf ctr := by
  apply hostSim_frame_between (c := .rollbackCheckpoint iid tid)
    (obs := ⟨List.nil, [tid], st.limits, List.nil, List.nil⟩) hsim
  exact ⟨fun _ => by simp [dropHostToken], rfl,
    fun _ => by simp [dropHostToken, SimpleState.dropToken, HostState.toSimple], rfl,
    fun _ => by simp [dropHostToken],
    fun _ => by simp [dropHostToken], rfl⟩

private theorem rep_failed_caches_of_live {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : if k.failed then RepFailed s k g ctr else Rep s k g ctr) :
    RepCachesFailed s := by
  by_cases hf : k.failed = true
  · exact (show RepFailed s k g ctr from by simpa [hf] using h).2.2.2.2.2
  · have cache := (show Rep s k g ctr from by simpa [hf] using h).2.2.2.2.2.1
    exact ⟨cache.baseHolder, cache.constant⟩

private theorem rollback_success_step {draws draws' : Draws} {post : SimpleState}
    {hst : HostState} {ms : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp out : parse.Input} {nextK : Model.K} {nextG : RepGhost}
    {tid : TokenId} {m : SavedMark} {rest : List SavedMark}
    (hproj : (hst.toSimple.updateInput iid out).dropToken tid = post)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hdraw : DrawInv draws hst.nextTokenEvent ownerOf ctr) (hsub : ∀ p ∈ draws, p ∈ draws')
    (hin : hst.inputs iid = some inp) (htids : tids iid = tid :: (tids iid).tail)
    (hstep : Model.Step (k iid) .rollback .ok nextK)
    (hrep : Rep out nextK nextG (ctr iid))
    (hmarks : (g iid).marks = m :: rest) (hmarks' : nextG.marks = rest) (htoken : m.tokenId = tid)
    (hrestored : meaningOfInput out = meaningOfInput m.inpC) :
    ∃ (hpost : HostState) (obs : HostObs (.rollbackCheckpoint iid tid)) (k' : InputId → Model.K)
      (g' : InputId → RepGhost) (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hst ⟨.rollbackCheckpoint iid tid, hst, .Ok (), hpost, obs⟩ ms (stepMeaningPost ms hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawInv draws' hpost.nextTokenEvent ownerOf' ctr' := by
  let hpost := dropHostToken (popHostMark hst iid out) tid
  let obs : HostObs (.rollbackCheckpoint iid tid) := ⟨[], [], hst.limits, [], []⟩
  let tids' := Function.update tids iid (tids iid).tail
  have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
    ⟨Model.inv_step (hsim.allInv iid).1 hstep,
      standardQuots_of_step (hsim.allInv iid).2 hstep (by intro d h; cases h)⟩
  have simNext := dropHostToken_sim (popHostMark_sim hsim hin invNext hrep hmarks hmarks') iid tid
  have hm : stepMeaningPost ms hpost = Function.update ms iid (meaningOfInput out) :=
    updateHostInput_meaning hms
  refine ⟨hpost, obs, Function.update k iid nextK, Function.update g iid nextG,
    tids', ownerOf, ctr, hproj, ?_, drawInv_mono hsub hdraw⟩
  refine ⟨simNext, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hj : j = iid
    · subst j
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
        Function.update_self, tids']
      exact ⟨(tids iid).tail, htids, hstep, rfl⟩
    · simp [ModelEventSim, Call.targetInput, tids', Ne.symm hj, Function.update_of_ne hj]
  · have unchanged : ∀ j, (⟨.rollbackCheckpoint iid tid, .Ok ()⟩ : Event).input ≠ j →
        stepMeaningPost ms hpost j = ms j := by
      intro j hj
      have hne : j ≠ iid := fun e => by subst j; exact hj rfl
      rw [hm, Function.update_of_ne hne]
    refine ⟨trivial, trivial, ?_, unchanged, trivial, trivial⟩
    intro j h
    rcases h with hn | hn
    · rw [unchanged j hn]
      exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    · exact (hn trivial).elim
  · refine ⟨m, rest, hmarks, by simpa using hmarks', htoken, ?_⟩
    simpa [hm] using hrestored
  · intro j hj
    have hne : j ≠ iid := fun e => by subst j; exact hj rfl
    rw [Function.update_of_ne hne]

private theorem rollback_refused_step {draws draws' : Draws} {post : SimpleState}
    {hst : HostState} {ms : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp : parse.Input} {tid : TokenId} {err : error_ast.Error error.Diagnostic}
    (hproj : (hst.toSimple.updateInput iid inp).dropToken tid = post)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hdraw : DrawInv draws hst.nextTokenEvent ownerOf ctr) (hsub : ∀ p ∈ draws, p ∈ draws')
    (hin : hst.inputs iid = some inp) :
    ∃ (hpost : HostState) (obs : HostObs (.rollbackCheckpoint iid tid)) (k' : InputId → Model.K)
      (g' : InputId → RepGhost) (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hst ⟨.rollbackCheckpoint iid tid, hst, .Err err, hpost, obs⟩ ms (stepMeaningPost ms hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawInv draws' hpost.nextTokenEvent ownerOf' ctr' := by
  let hpost := dropHostToken hst tid
  let obs : HostObs (.rollbackCheckpoint iid tid) := ⟨[], [], hst.limits, [], []⟩
  have upd : hst.toSimple.updateInput iid inp = hst.toSimple := by
    have same : (fun j => if j = iid then some inp else hst.inputs j) = hst.inputs := by
      funext j
      by_cases hj : j = iid
      · subst j; simpa using hin.symm
      · simp [hj]
    simp only [SimpleState.updateInput, HostState.toSimple, same]
  have proj : hpost.toSimple = post := by
    rw [upd] at hproj
    exact hproj
  have sameMeaning : stepMeaningPost ms hpost = ms := by
    funext j
    cases hp : hst.inputs j with
    | none => simp [stepMeaningPost, hpost, dropHostToken, hp]
    | some inp => simpa [stepMeaningPost, hpost, dropHostToken, hp] using (hms.1 j inp hp).symm
  refine ⟨hpost, obs, k, g, tids, ownerOf, ctr, proj, ?_, drawInv_mono hsub hdraw⟩
  refine ⟨dropHostToken_sim hsim iid tid, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, fun _ => rfl, fun _ _ => rfl⟩
  · intro i j
    by_cases hj : j = iid
    · subst j
      simpa [ModelEventSim, Call.targetInput] using (Model.Step.rollbackRefused (k := k iid))
    · simp [ModelEventSim, Call.targetInput, Ne.symm hj]
  · rw [sameMeaning]
    exact ⟨trivial, trivial, fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
      fun _ _ => rfl, trivial, trivial⟩

/-- A `rollbackCp` step of the simple host. -/
theorem simple_rollback_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {tid : TokenId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .rollbackCheckpoint iid tid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .rollbackCheckpoint iid tid at hcall
  subst c
  obtain ⟨⟨inp, cp⟩, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have ⟨hin, htoken⟩ : hst.inputs iid = some inp ∧ hst.tokens tid = some cp := by
    change (hst.inputs iid).bind (fun x => (hst.tokens tid).bind fun y => some (x, y)) =
      some (inp, cp) at resolved
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at resolved
    obtain ⟨found, hf, token, ht, eq⟩ := resolved
    cases eq
    exact ⟨hf, ht⟩
  have hleave : some ((hst.toSimple.updateInput iid out).dropToken tid) = some post := leave
  have hbody : (Twin.Body.Kernel.parse.transaction.Input.rollback inp cp).eval
      (Twin.Body.Kernel.parse.transaction.Input.rollback inp cp).entry q = .ok ((ret, out), []) := by
    simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
      simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have hm := rep_marks_of_live hrep
  have hrun := hbody
  unfold Twin.Body.Kernel.parse.transaction.Input.rollback at hrun
  obtain ⟨owned, hown, remaining⟩ := body_bind_lift_ok hrun
  cases owned with
  | Err err =>
    dsimp only at remaining
    obtain ⟨hf, _⟩ := Leap.Host.PureRun.body_lift_ok remaining
    have hr : ret = .Err err := (Prod.mk.inj (Result.ok_injective hf)).1.symm
    subst ret
    have ho := rep_rollback_wrong_ownerP hm ((owns_checkpoint_iff hm hown).2 err rfl)
      (bodyAt_of hbody)
    subst out
    exact rollback_refused_step (Option.some.inj hleave) hsim hms hdraw
      (SimpleReplies.draws_sub replies) hin
  | Ok u =>
    cases u
    dsimp only at remaining
    repeat obtain ⟨_, _, _, remaining⟩ := body_bind_ok remaining
    obtain ⟨hf, _⟩ := Leap.Host.PureRun.body_lift_ok remaining
    have hr : ret = .Ok () := (Prod.mk.inj (Result.ok_injective hf)).1.symm
    subst ret
    obtain ⟨m, rest, hmarks, howner⟩ := (owns_checkpoint_iff hm hown).1.mp rfl
    obtain ⟨hc, ht, htids⟩ := ownedToken_top hsim hin htoken hmarks howner
    have len := hm.model.lenEq
    rw [hmarks] at len
    obtain ⟨cut, krest, hkMarks⟩ : ∃ cut rest, (k iid).marks = cut :: rest := by
      cases h : (k iid).marks with
      | nil => simp [h] at len
      | cons cut rest => exact ⟨cut, rest, rfl⟩
    have kEq : { k iid with marks := cut :: krest } = k iid := by rw [← hkMarks]
    have gEq : (⟨(g iid).rows, m :: rest⟩ : RepGhost) = g iid := by rw [← hmarks]
    obtain ⟨hrep', hgrow, hshrink⟩ :=
      rep_rollback_ownedP (k := k iid) (m := m) (rest := rest) (ctr := ctr iid) (cut := cut) (krest := krest)
        (rep_phys_of_live hrep) (by simpa only [kEq, gEq] using hm)
        (rep_failed_caches_of_live hrep) (SimpleReplies.allLegal replies) (hc ▸ bodyAt_of hbody)
    have markOk := hm.mark 0 m (by simp [hmarks])
    have hrestored := meaningOfInput_eq_of_mutual_arenasExtend hshrink hgrow
    exact rollback_success_step (Option.some.inj hleave) hsim hms hdraw
      (SimpleReplies.draws_sub replies) hin htids (Model.Step.rollback hkMarks)
      hrep' hmarks rfl ht hrestored

private theorem failedQueryLoopRun {s : parse.Input}
    {iter : core.slice.iter.Iter U32} {params : alloc.vec.Vec U32} {query : parse.query.Query} {n : Usize}
    {q rest : Cursor pureSignature}
    {out : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input}
    (hfailed : s.transaction_failed = true)
    (hrun : (Twin.Body.Kernel.parse.query.Input.query_loop0 iter s params query n).eval
      (Twin.Body.Kernel.parse.query.Input.query_loop0 iter s params query n).entry q = .ok (out, rest)) :
    ∃ err, out = (.Err err, s) := by
  unfold Twin.Body.Kernel.parse.query.Input.query_loop0 at hrun
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : core.slice.iter.Iter U32 × parse.Input × alloc.vec.Vec U32 ×
      parse.query.Query × Usize) _ result _ =>
      args.2.1.transaction_failed = true → ∃ err, result = (.Err err, args.2.1))
    _ ?_ () (iter, s, params, query, n) q out rest hrun hfailed
  intro _ args calls ih start result tail run fail
  obtain ⟨it, state, params, qry, fuel⟩ := args
  dsimp only at run fail ⊢
  obtain ⟨⟨item, it'⟩, _, afterNext⟩ := bind_lift_ok run
  cases item with
  | some nameId =>
    dsimp only at afterNext
    obtain ⟨next, mid, _, afterName⟩ := bind_body_ok afterNext
    cases next with
    | Ok value =>
      dsimp only at afterName
      exact ih _ _ _ _ _ (MBody.evalWith_call_ok afterName) fail
    | Err err =>
      dsimp only at afterName
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterName
      exact ⟨err, (Result.ok_injective h).symm⟩
  | none =>
    dsimp only at afterNext
    obtain ⟨shape, mid, shapeRun, afterShape⟩ := MBody.evalWith_bind_ok afterNext
    have shapeRefusal : match (generalizing := false) shape with
        | .inr (.inr output) => ∃ err, output = (.Err err, state)
        | _ => True := by
      cases qry with
      | Whnf e | Infer e =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok shapeRun
        cases Result.ok_injective h
        trivial
      | DefEq a b =>
        obtain ⟨aValid, qa, _, afterA⟩ := bind_body_ok shapeRun
        cases aValid with
        | Err err =>
          dsimp only at afterA
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterA
          cases Result.ok_injective h
          exact ⟨err, rfl⟩
        | Ok u =>
          dsimp only at afterA
          obtain ⟨bValid, qb, _, afterB⟩ := bind_body_ok afterA
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterB
          cases bValid with
          | Ok v =>
            cases Result.ok_injective h
            trivial
          | Err err =>
            cases Result.ok_injective h
            exact ⟨err, rfl⟩
    obtain ⟨validated, mid', validateRun, afterValidate⟩ := MBody.evalWith_bind_ok afterShape
    have validationRefusal : match (generalizing := false) validated with
        | .inr output => ∃ err, output = (.Err err, state)
        | _ => True := by
      cases shape with
      | inr selected =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok validateRun
        cases Result.ok_injective h
        cases validated <;> exact shapeRefusal
      | inl selected =>
        obtain ⟨valid, mid'', _, afterExpr⟩ := bind_body_ok validateRun
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterExpr
        cases valid with
        | Ok u =>
          cases Result.ok_injective h
          trivial
        | Err err =>
          cases Result.ok_injective h
          exact ⟨err, rfl⟩
    cases validated with
    | inr vals =>
      obtain ⟨err, hv⟩ := validationRefusal
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterValidate
      exact ⟨err, (Result.ok_injective h).symm.trans hv⟩
    | inl vals =>
      dsimp only at afterValidate
      obtain ⟨⟨fl, sFl⟩, mid'', flushRun, afterFlush⟩ := bind_body_ok afterValidate
      obtain ⟨err, hr, hs⟩ := failedFlushRun fail flushRun
      subst fl
      subst sFl
      dsimp only at afterFlush
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterFlush
      exact ⟨err, (Result.ok_injective h).symm⟩

theorem failedQueryRun {s : parse.Input} {params : alloc.vec.Vec U32}
    {query : parse.query.Query} {n : Usize} {q rest : Cursor pureSignature}
    {out : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input}
    (hfailed : s.transaction_failed = true)
    (hrun : (Twin.Body.Kernel.parse.query.Input.query' s params query n).eval
      (Twin.Body.Kernel.parse.query.Input.query' s params query n).entry q = .ok (out, rest)) :
    ∃ err, out = (.Err err, s) := by
  unfold Twin.Body.Kernel.parse.query.Input.query' at hrun
  obtain ⟨iter, _, loop⟩ := body_bind_lift_ok hrun
  exact failedQueryLoopRun hfailed loop

theorem failedQueryEntryRun {α : Type} {s out : parse.Input}
    {params : alloc.vec.Vec U32} {query : parse.query.Query} {n : Usize} {q rest : Cursor pureSignature}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    {finish : (core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input) →
      Result (core.result.Result α (error_ast.Error error.Diagnostic) × parse.Input)}
    (hfailed : s.transaction_failed = true)
    (hrun : ((Twin.Body.Kernel.parse.query.Input.query' s params query n).bind fun x => Body.lift (finish x)).eval
      ((Twin.Body.Kernel.parse.query.Input.query' s params query n).bind fun x => Body.lift (finish x)).entry q
      = .ok ((r, out), rest))
    (hfinish : ∀ err, finish (.Err err, s) = .ok (.Err err, s)) :
    ∃ err, r = .Err err ∧ out = s := by
  obtain ⟨p, _, queryRun, tailRun⟩ := body_bind_ok hrun
  obtain ⟨err, hp⟩ := failedQueryRun hfailed queryRun
  subst p
  obtain ⟨h, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
  rw [hfinish] at h
  obtain ⟨hr, ho⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨err, hr.symm, ho.symm⟩

theorem readQueryParams {inp : parse.Input}
    {raw : List U32} {ps : List Model.Name}
    (h : List.Forall₂ (DenotesName inp) raw ps) :
    raw.mapM (meaningOfInput inp).name = some ps := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp [List.mapM_cons, meaningOfInput_name_iff.2 h, ih]

theorem modelQueryRefused (k : Model.K) : ∃ q, Model.Step k (.query q) .err k := by
  let q := Model.Query.whnf List.nil (.sort .zero) 0
  exact ⟨q, Model.Step.refusedBefore _ (Or.inl ⟨q, rfl⟩)⟩

private theorem queryInput_resolved {st : HostState} {iid : InputId} {inp : parse.Input}
    {ps : List U32} {h : ps.length ≤ Usize.max}
    (resolved : (st.inputs iid).bind (fun x => if ht : ps.length ≤ Usize.max
      then some (⟨x, ht⟩ : Subtype (fun _ : parse.Input => ps.length ≤ Usize.max)) else none) = some ⟨inp, h⟩) :
    st.inputs iid = some inp := by
  obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp resolved
  simp only [dite_eq_left h, Option.some.injEq, Subtype.mk.injEq] at hr
  simpa only [hr] using hx

/-- A `whnfUnder` step of the simple host, applying `whnf_under_simP` directly. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
applies `whnf_under_simP` directly. On an already-failed input (`RepFailed`) the query first validates its parameters and terms
(`valid_name`, `valid_expr`, arena lookups that may read pages) and then refuses at `transaction_ready`; the step carries
the validators' legal prefix into that refusal, which does not rely on the input being unpacked. The post-state's host
state, meaning map and draws' invariant follow. -/
theorem simple_whnf_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {e : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .whnfUnder iid ps e n) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .whnfUnder iid ps e n at hcall
  subst c
  obtain ⟨⟨inp, hps⟩, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  change parse.Input at out
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have hin : hst.inputs iid = some inp := queryInput_resolved resolved
  have hleave : some (hst.toSimple.updateInput iid out) = some post := leave
  have hrun : BodyRun (Twin.Body.Kernel.parse.query.Input.whnf_under inp (u32Vec ps hps) e n) q
      ([] : Cursor pureSignature) (ret, out) := by
    simpa only [BodyRun, List.append_nil, pureSessionProgram, pureSessionImpl,
      Occurrence.BodyImplementation.implementation, simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have postSim : WhnfSimPost inp (k iid) (g iid) (ctr iid) (u32Vec ps hps) e n ret out := by
    by_cases hfail : (k iid).failed = true
    · have failed : RepFailed inp (k iid) (g iid) (ctr iid) := by simpa [hfail] using hrep
      simp only [BodyRun, List.append_nil, Twin.Body.Kernel.parse.query.Input.whnf_under] at hrun
      obtain ⟨err, hr, ho⟩ := failedQueryEntryRun failed.1 hrun (fun _ => rfl)
      subst ret
      subst out
      exact ⟨k iid, g iid, rfl, ArenasExtend.refl inp, (fun _ h => by cases h),
        fun _ _ => ⟨modelQueryRefused _, (fun h => by rw [hfail] at h; cases h), fun _ => failed⟩⟩
    · exact whnf_under_simP (by simpa [hfail] using hrep) (hsim.allInv iid).1 replies hrun
  obtain ⟨nextK, nextG, hmarks, hext, hok, herr⟩ := postSim
  cases ret with
  | Err err =>
    obtain ⟨⟨query, hmodel⟩, hp, hf⟩ := herr err rfl
    have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
      ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
        standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro d h; cases h)⟩
    have hrep' : if nextK.failed then RepFailed out nextK nextG (ctr iid) else Rep out nextK nextG (ctr iid) := by
      cases he : nextK.failed
      · simpa [he] using hp he
      · simpa [he] using hf he
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial invNext hrep' hmarks hext ?_ trivial trivial trivial
    intro i
    simpa [ModelEventSim, Call.targetInput] using (show ∃ q, Model.Step (k iid) (.query q) .err nextK from ⟨query, hmodel⟩)
  | Ok output =>
    obtain ⟨params, term, answer, hp, _, hterm, hans, hmodel, hrep'⟩ := hok output rfl
    have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
      ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
        standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro d h; cases h)⟩
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial invNext (by simpa [hrep'.2.1] using hrep') hmarks hext ?_ trivial trivial trivial
    intro i
    have hmeaning : stepMeaningPost msPre (updateHostInput hst iid out) iid = meaningOfInput out := by
      have he := congrFun (updateHostInput_meaning (iid := iid) (out := out) hms) iid
      simpa using he
    simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
      Nat.not_succ_le_self, hmeaning]
    have hparams : (u32Vec ps hps).val = ps := alloc.vec.Vec.from_val _ _
    rw [hparams] at hp
    exact ⟨params, term, answer, readQueryParams hp,
      meaningOfInput_term_iff.2 hterm, meaningOfInput_term_iff.2 hans, hmodel, trivial⟩

/-- A `inferUnder` step of the simple host, applying `infer_under_simP` directly. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
applies `infer_under_simP` directly. On an already-failed input (`RepFailed`) the query first validates its parameters and terms
(`valid_name`, `valid_expr`, arena lookups that may read pages) and then refuses at `transaction_ready`; the step carries
the validators' legal prefix into that refusal, which does not rely on the input being unpacked. The post-state's host
state, meaning map and draws' invariant follow. -/
theorem simple_infer_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {e : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .inferUnder iid ps e n) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .inferUnder iid ps e n at hcall
  subst c
  obtain ⟨⟨inp, hps⟩, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  change parse.Input at out
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have hin : hst.inputs iid = some inp := queryInput_resolved resolved
  have hleave : some (hst.toSimple.updateInput iid out) = some post := leave
  have hrun : BodyRun (Twin.Body.Kernel.parse.query.Input.infer_under inp (u32Vec ps hps) e n) q
      ([] : Cursor pureSignature) (ret, out) := by
    simpa only [BodyRun, List.append_nil, pureSessionProgram, pureSessionImpl,
      Occurrence.BodyImplementation.implementation, simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have postSim : InferSimPost inp (k iid) (g iid) (ctr iid) (u32Vec ps hps) e n ret out := by
    by_cases hfail : (k iid).failed = true
    · have failed : RepFailed inp (k iid) (g iid) (ctr iid) := by simpa [hfail] using hrep
      simp only [BodyRun, List.append_nil, Twin.Body.Kernel.parse.query.Input.infer_under] at hrun
      obtain ⟨err, hr, ho⟩ := failedQueryEntryRun failed.1 hrun (fun _ => rfl)
      subst ret
      subst out
      exact ⟨k iid, g iid, rfl, ArenasExtend.refl inp, (fun _ h => by cases h),
        fun _ _ => ⟨modelQueryRefused _, (fun h => by rw [hfail] at h; cases h), fun _ => failed⟩⟩
    · exact infer_under_simP (by simpa [hfail] using hrep) (hsim.allInv iid).1 replies hrun
  obtain ⟨nextK, nextG, hmarks, hext, hok, herr⟩ := postSim
  cases ret with
  | Err err =>
    obtain ⟨⟨query, hmodel⟩, hp, hf⟩ := herr err rfl
    have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
      ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
        standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro d h; cases h)⟩
    have hrep' : if nextK.failed then RepFailed out nextK nextG (ctr iid) else Rep out nextK nextG (ctr iid) := by
      cases he : nextK.failed
      · simpa [he] using hp he
      · simpa [he] using hf he
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial invNext hrep' hmarks hext ?_ trivial trivial trivial
    intro i
    simpa [ModelEventSim, Call.targetInput] using (show ∃ q, Model.Step (k iid) (.query q) .err nextK from ⟨query, hmodel⟩)
  | Ok output =>
    obtain ⟨params, term, answer, hp, _, hterm, hans, hmodel, hrep'⟩ := hok output rfl
    have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
      ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
        standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro d h; cases h)⟩
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial invNext (by simpa [hrep'.2.1] using hrep') hmarks hext ?_ trivial trivial trivial
    intro i
    have hmeaning : stepMeaningPost msPre (updateHostInput hst iid out) iid = meaningOfInput out := by
      have he := congrFun (updateHostInput_meaning (iid := iid) (out := out) hms) iid
      simpa using he
    simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
      Nat.not_succ_le_self, hmeaning]
    have hparams : (u32Vec ps hps).val = ps := alloc.vec.Vec.from_val _ _
    rw [hparams] at hp
    exact ⟨params, term, answer, readQueryParams hp,
      meaningOfInput_term_iff.2 hterm, meaningOfInput_term_iff.2 hans, hmodel, trivial⟩

/-- A `defEqUnder` step of the simple host, applying `is_def_eq_under_simP` directly. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
applies `is_def_eq_under_simP` directly. On an already-failed input (`RepFailed`) the query first validates its parameters and terms
(`valid_name`, `valid_expr`, arena lookups that may read pages) and then refuses at `transaction_ready`; the step carries
the validators' legal prefix into that refusal, which does not rely on the input being unpacked. The post-state's host
state, meaning map and draws' invariant follow. -/
theorem simple_defEq_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {a b : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .defEqUnder iid ps a b n) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .defEqUnder iid ps a b n at hcall
  subst c
  obtain ⟨⟨inp, hps⟩, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  change parse.Input at out
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have hin : hst.inputs iid = some inp := queryInput_resolved resolved
  have hleave : some (hst.toSimple.updateInput iid out) = some post := leave
  have hrun : BodyRun (Twin.Body.Kernel.parse.query.Input.is_def_eq_under inp (u32Vec ps hps) a b n) q
      ([] : Cursor pureSignature) (ret, out) := by
    simpa only [BodyRun, List.append_nil, pureSessionProgram, pureSessionImpl,
      Occurrence.BodyImplementation.implementation, simplePack, SimpleOutput] using ran
  have hrep := hsim.liveInv iid inp hin
  have postSim : DefEqSimPost inp (k iid) (g iid) (ctr iid) (u32Vec ps hps) a b n ret out := by
    by_cases hfail : (k iid).failed = true
    · have failed : RepFailed inp (k iid) (g iid) (ctr iid) := by simpa [hfail] using hrep
      simp only [BodyRun, List.append_nil, Twin.Body.Kernel.parse.query.Input.is_def_eq_under] at hrun
      obtain ⟨err, hr, ho⟩ := failedQueryEntryRun failed.1 hrun (fun _ => rfl)
      subst ret
      subst out
      exact ⟨k iid, g iid, rfl, ArenasExtend.refl inp, (fun _ h => by cases h),
        fun _ _ => ⟨modelQueryRefused _, (fun h => by rw [hfail] at h; cases h), fun _ => failed⟩⟩
    · exact is_def_eq_under_simP (by simpa [hfail] using hrep) (hsim.allInv iid).1 replies hrun
  obtain ⟨nextK, nextG, hmarks, hext, hok, herr⟩ := postSim
  cases ret with
  | Err err =>
    obtain ⟨⟨query, hmodel⟩, hp, hf⟩ := herr err rfl
    have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
      ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
        standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro d h; cases h)⟩
    have hrep' : if nextK.failed then RepFailed out nextK nextG (ctr iid) else Rep out nextK nextG (ctr iid) := by
      cases he : nextK.failed
      · simpa [he] using hp he
      · simpa [he] using hf he
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial invNext hrep' hmarks hext ?_ trivial trivial trivial
    intro i
    simpa [ModelEventSim, Call.targetInput] using (show ∃ q, Model.Step (k iid) (.query q) .err nextK from ⟨query, hmodel⟩)
  | Ok output =>
    obtain ⟨params, lhs, rhs, hp, _, hleft, hright, hmodel, hrep'⟩ := hok output rfl
    have invNext : Model.Inv nextK ∧ StandardQuots nextK.entries :=
      ⟨Model.inv_step (hsim.allInv iid).1 hmodel,
        standardQuots_of_step (hsim.allInv iid).2 hmodel (by intro d h; cases h)⟩
    refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
      hin rfl rfl trivial invNext (by simpa [hrep'.2.1] using hrep') hmarks hext ?_ trivial trivial trivial
    intro i
    have hmeaning : stepMeaningPost msPre (updateHostInput hst iid out) iid = meaningOfInput out := by
      have he := congrFun (updateHostInput_meaning (iid := iid) (out := out) hms) iid
      simpa using he
    simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
      Nat.not_succ_le_self, hmeaning]
    have hparams : (u32Vec ps hps).val = ps := alloc.vec.Vec.from_val _ _
    rw [hparams] at hp
    exact ⟨params, lhs, rhs, readQueryParams hp,
      meaningOfInput_term_iff.2 hleft, meaningOfInput_term_iff.2 hright, hmodel, trivial⟩

/-- A `newInput` step of the simple host. -/
theorem simple_newInput_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {threads : NonZeroUsize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .newInput threads) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  change c = .newInput threads at hcall
  subst c
  obtain ⟨⟨⟩, q, out, staged, _, ran, replies, leave⟩ := hstep
  intro hst hproj hsim hms hdraw
  rw [← hproj] at leave
  have hrun : (Twin.Body.Kernel.parse.Input.new threads).eval
      (Twin.Body.Kernel.parse.Input.new threads).entry q = .ok (out, []) := by
    simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
      simplePack, SimpleOutput] using ran
  have hnew := Leap.Host.Transfer.input_new_src (SimpleReplies.allLegal replies) hrun
  change (if ret = hst.nextInputId then some (hst.toSimple.allocInput out) else none) = some post at leave
  split at leave
  · rename_i hret
    let hpost : HostState :=
      { hst with inputs := (hst.toSimple.allocInput out).inputs
                 nextInputId := hst.nextInputId + 1 }
    let obs : HostObs (.newInput threads) := ⟨[], [], hst.limits, [], []⟩
    let event : CallEvent := ⟨.newInput threads, hst, ret, hpost, obs⟩
    have frame : HostFrameBetween hst obs hst := by
      exact ⟨fun _ => by simp [obs], rfl, fun _ => by simp [obs], rfl,
        fun _ => by simp [obs], fun _ => by simp [obs], rfl⟩
    have graph : StepGraph hst event :=
      ⟨frame, out, hnew, hret, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨k', g', tids', ownerOf', ctr', simulated⟩ :=
      stepGraph_sim_newInput (ev := event) rfl hsim hms graph
    have ownSame : ∀ oid, oid < hst.nextTokenEvent → ownerOf' oid = ownerOf oid :=
      simulated.2.2.2.1
    have ctrSame : ∀ iid, ctr' iid = ctr iid := fun iid =>
      simulated.2.2.1 iid (fun _ h => by cases h)
    have drawNext : DrawInv draws' hpost.nextTokenEvent ownerOf' ctr' := by
      obtain ⟨oldOwner, oldCtr⟩ := drawInv_mono (SimpleReplies.draws_sub replies) hdraw
      refine ⟨?_, ?_⟩
      · intro oid hold
        rw [ownSame oid hold]
        exact oldOwner oid hold
      · intro iid
        rw [ctrSame iid]
        exact oldCtr iid
    exact ⟨hpost, obs, k', g', tids', ownerOf', ctr', Option.some.inj leave, simulated, drawNext⟩
  · cases leave

private def OtherTransferArm : Call → Prop
  | .mkStrName .. | .mkNumName .. | .level .. | .node .. | .viewOp .. => True
  | .inspect _ .nameCount | .inspect _ .termCounts | .inspect _ .viewGeneration => False
  | .inspect .. => True
  | _ => False

private def OtherSourceArm : Call → Prop
  | .mkStrName .. | .mkNumName .. | .level .. | .node .. | .inspect .. | .viewOp .. | .takeRelease _ => True
  | _ => False

/-- An unpacked closure table whose length is its number of values is a well-formed flat base. -/
private theorem flatBaseOK_of_unpacked {T : Type} {inst : storage.PageRecord T}
    {b : storage.Base T} (hf : b.flat = none) (hl : b.values.val.length = b.len.val) :
    Leap.Refinement.Terms.FlatBaseOK inst b where
  valuesLe := by omega
  memLen := fun _ => hl
  flatOK := fun _ h => by rw [hf] at h; cases h

/-- The closure table of an idle input is a well-formed flat base. -/
private theorem views_idle_closures_flatBaseOK {inp : parse.Input} {k : Nat} (h : ViewsIdle inp k) :
    Leap.Refinement.Terms.FlatBaseOK Accessors.GetKind.VecU64.kind.record inp.views.closures :=
  flatBaseOK_of_unpacked h.closuresUnpacked.1 h.closuresUnpacked.2

/-- The physical backing and idle views of a live (or failed) input of `HostSim`. -/
private theorem hostSim_input {hst : HostState} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hsim : HostSim hst k g tids ownerOf ctr) {iid : InputId} {inp : parse.Input}
    (hin : hst.inputs iid = some inp) :
    RepPhysFailed inp (g iid).rows ∧ ViewsIdle inp (g iid).marks.length := by
  have hinv := hsim.liveInv iid inp hin
  split at hinv
  · exact ⟨hinv.2.2.1, hinv.2.2.2.2.1.views⟩
  · exact ⟨hinv.2.2.1.core, hinv.2.2.2.2.1.views⟩

/-- The three environment maps have no flat backing. -/
private theorem mapsFlat {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) :
    s.env.name_map.flat = none ∧ s.env.name_intern.flat = none ∧ s.env.decls.flat = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, map, intern, decls⟩ := hp.unpacked
  exact ⟨map, intern, decls⟩

/-- The nontrivial source equations for the ordinary public entries, on legal replies and represented inputs. -/
private theorem otherTransferSource {c : Call} {args : SimpleArgs c} {out : SimpleOutput c}
    {hst : HostState} {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : InputId → Nat} {q : Cursor pureSignature}
    (hcall : OtherTransferArm c) (hresolve : simpleArgsAt hst.toSimple c = some args)
    (hsim : HostSim hst k g tids ownerOf ctr)
    (hq : AllReplies (LegalReply pureSessionProgram.closures (Call.targetInput c)) q)
    (hrun : pureSessionProgram.entry c args q = .ok (out, [])) :
    sessionSourceCall c args = .ok out := by
  cases c <;> try exact hcall.elim
  case mkStrName iid pfx text =>
    obtain ⟨inp, hsize⟩ := args
    have hin : hst.inputs iid = some inp := by
      change (hst.inputs iid).bind (fun x => if ht : text.toUTF8.size ≤ Usize.max
        then some (⟨x, ht⟩ : Subtype (fun _ : parse.Input => text.toUTF8.size ≤ Usize.max)) else none) =
        some ⟨inp, hsize⟩ at hresolve
      obtain ⟨found, hf, he⟩ := Option.bind_eq_some_iff.mp hresolve
      simp only [dite_eq_left hsize, Option.some.injEq, Subtype.mk.injEq] at he
      simpa only [he] using hf
    obtain ⟨hphys, _⟩ := hostSim_input hsim hin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmap, hintern, -⟩ := hphys.unpacked
    obtain ⟨-, -, -, -, -, -, -, _, hnamesWF, hkeysWF⟩ := repPhysFailed_arenas_wf hphys
    have hrun' : (Twin.Body.Kernel.parse.Input.str_name inp pfx (utf8Slice text hsize)).eval
        (Twin.Body.Kernel.parse.Input.str_name inp pfx (utf8Slice text hsize)).entry q = Result.ok (out, []) := by
      simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
        simplePack, SimpleOutput] using hrun
    exact Leap.Host.Transfer.parse.Input.str_name_src hnamesWF.base hkeysWF.base
      (fun fm hf => by rw [hintern] at hf; exact nomatch hf)
      (fun fm hf => by
        rw [show inp.env.name_map.deref.flat = none from hmap] at hf; exact nomatch hf) hq hrun'
  case mkNumName iid pfx k =>
    have hin : hst.inputs iid = some args := hresolve
    obtain ⟨hphys, _⟩ := hostSim_input hsim hin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmap, hintern, -⟩ := hphys.unpacked
    obtain ⟨-, -, -, -, -, -, -, _, hnamesWF, hkeysWF⟩ := repPhysFailed_arenas_wf hphys
    have hrun' : (Twin.Body.Kernel.parse.Input.num_name args pfx k).eval
        (Twin.Body.Kernel.parse.Input.num_name args pfx k).entry q = Result.ok (out, []) := by
      simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
        simplePack, SimpleOutput] using hrun
    exact Leap.Host.Transfer.parse.Input.num_name_src hnamesWF.base hkeysWF.base
      (fun fm hf => by rw [hintern] at hf; exact nomatch hf)
      (fun fm hf => by
        rw [show args.env.name_map.deref.flat = none from hmap] at hf; exact nomatch hf) hq hrun'
  case level iid u =>
    have hin : hst.inputs iid = some args := hresolve
    obtain ⟨hphys, _⟩ := hostSim_input hsim hin
    have hrun' : (Twin.Body.Kernel.parse.Input.level args u).eval
        (Twin.Body.Kernel.parse.Input.level args u).entry q = Result.ok (out, []) := by
      simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
        simplePack, SimpleOutput] using hrun
    exact Leap.Host.Transfer.parse.Input.level_src hphys.terms.levels.mem
      (fun _ hf => by rw [(Leap.Host.Transfer.TermReplayOK.fromPhys hphys).universeMap] at hf; cases hf) hq hrun'
  case node iid e =>
    have hin : hst.inputs iid = some args := hresolve
    obtain ⟨hphys, _⟩ := hostSim_input hsim hin
    have hrun' : (Twin.Body.Kernel.parse.Input.node args e).eval
        (Twin.Body.Kernel.parse.Input.node args e).entry q = Result.ok (out, []) := by
      simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
        simplePack, SimpleOutput] using hrun
    exact Leap.Host.Transfer.parse.Input.node_src hphys.terms.store.terms.store
      hphys.terms.levels.mem hq hrun'
  case inspect iid op =>
    cases op <;> try exact hcall.elim
    case nameKey n =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, _⟩ := hostSim_input hsim hin
      obtain ⟨-, -, -, -, -, -, -, _, -, hkeysWF⟩ := repPhysFailed_arenas_wf hphys
      have hrun' : (Twin.Body.Kernel.parse.Input.name_key args n).eval
          (Twin.Body.Kernel.parse.Input.name_key args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.Input.name_key_src hkeysWF hq hrun'
    case nameText n =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, _⟩ := hostSim_input hsim hin
      obtain ⟨-, -, -, -, -, -, -, -, hnamesWF, -⟩ := repPhysFailed_arenas_wf hphys
      have hrun' : (Twin.Body.Kernel.parse.Input.name_text args n).eval
          (Twin.Body.Kernel.parse.Input.name_text args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.Input.name_text_src hnamesWF hq hrun'
    case getLevel l =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, _⟩ := hostSim_input hsim hin
      obtain ⟨-, -, -, -, -, -, -, hlevelsWF, -, -⟩ := repPhysFailed_arenas_wf hphys
      have hrun' : (Twin.Body.Kernel.parse.Input.get_level args l).eval
          (Twin.Body.Kernel.parse.Input.get_level args l).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.Input.get_level_src hlevelsWF hq hrun'
    case getNode e =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, _⟩ := hostSim_input hsim hin
      obtain ⟨hpacked, hextra, hlevelArgs, hwide, hnats, hstrs, -, -, -, -, -⟩ :=
        repPhysFailed_arenas_wf hphys
      have hrun' : (Twin.Body.Kernel.parse.Input.get_node args e).eval
          (Twin.Body.Kernel.parse.Input.get_node args e).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.Input.get_node_src
        (fun s hs => by
          cases Result.ok_injective hs
          exact ⟨hpacked, hextra, hlevelArgs, hnats, hstrs⟩) hq hrun'
    case getDecl n =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, _⟩ := hostSim_input hsim hin
      obtain ⟨-, -, -, -, -, -, -, -, hnamesWF, -⟩ := repPhysFailed_arenas_wf hphys
      obtain ⟨-, -, hdecls⟩ := mapsFlat hphys
      have hrun' : (Twin.Body.Kernel.parse.Input.get_decl args n).eval
          (Twin.Body.Kernel.parse.Input.get_decl args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.Input.get_decl_src
        (fun fm hf => by
          rw [show args.env.decls.deref.flat = none from hdecls] at hf; exact nomatch hf)
        hnamesWF hq hrun'
    case visibleConstant n =>
      have hrun' : (Twin.Body.Kernel.parse.views.Input.visible_constant args n).eval
          (Twin.Body.Kernel.parse.views.Input.visible_constant args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.views.Input.visible_constant_src hq hrun'
    case declared n =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, hidle⟩ := hostSim_input hsim hin
      obtain ⟨-, -, hdecls⟩ := mapsFlat hphys
      have hrun' : (Twin.Body.Kernel.parse.views.Input.declared args n).eval
          (Twin.Body.Kernel.parse.views.Input.declared args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.views.Input.declared_src
        (fun m hm fm hf => by
          have hsame : m = args.env.decls.deref :=
            Result.ok_injective (by simpa only [Kernel.env.Environment.impl.decls] using hm.symm)
          subst hsame
          rw [show args.env.decls.deref.flat = none from hdecls] at hf; exact nomatch hf)
        (views_idle_closures_flatBaseOK hidle) hq hrun'
    case repeated n =>
      have hrun' : (Twin.Body.Kernel.parse.views.Input.repeated args n).eval
          (Twin.Body.Kernel.parse.views.Input.repeated args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.views.Input.repeated_src hq hrun'
  case viewOp iid op =>
    cases op
    case declarationName n =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, hidle⟩ := hostSim_input hsim hin
      obtain ⟨-, -, -, -, -, -, -, -, hnamesWF, hkeysWF⟩ := repPhysFailed_arenas_wf hphys
      obtain ⟨hmap, hintern, hdecls⟩ := mapsFlat hphys
      have hrun' : (Twin.Body.Kernel.parse.views.Input.declaration_name args n).eval
          (Twin.Body.Kernel.parse.views.Input.declaration_name args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.views.Input.declaration_name_src
        (fun fm hf => by
          rw [hdecls] at hf; exact nomatch hf)
        (fun _ _ => views_idle_closures_flatBaseOK hidle)
        hnamesWF.base hkeysWF.base
        (fun fm hf => by rw [hintern] at hf; exact nomatch hf)
        (fun fm hf => by rw [hmap] at hf; exact nomatch hf)
        hq hrun'
    case displayName n =>
      have hin : hst.inputs iid = some args := hresolve
      obtain ⟨hphys, _⟩ := hostSim_input hsim hin
      obtain ⟨-, -, -, -, -, -, -, -, hnamesWF, hkeysWF⟩ := repPhysFailed_arenas_wf hphys
      obtain ⟨hmap, hintern, -⟩ := mapsFlat hphys
      have hrun' : (Twin.Body.Kernel.parse.views.Input.display_name args n).eval
          (Twin.Body.Kernel.parse.views.Input.display_name args n).entry q = Result.ok (out, []) := by
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using hrun
      exact Leap.Host.Transfer.parse.views.Input.display_name_src
        hnamesWF.base hkeysWF.base
        (fun fm hf => by rw [hintern] at hf; exact nomatch hf)
        (fun fm hf => by rw [hmap] at hf; exact nomatch hf)
        hq hrun'

private theorem pureLiftSource {α : Type} {source : Result α} {out : α} {q rest : Cursor pureSignature}
    (h : liftCore (σ := pureSignature) source q = .ok (out, rest)) :
    source = .ok out := by
  obtain ⟨res, hr, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have he := (Prod.mk.inj (Result.ok_injective h)).1
  simpa only [he] using hr

private theorem otherEntrySource {c : Call} {args : SimpleArgs c} {out : SimpleOutput c}
    {hst : HostState} {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : InputId → Nat} {q : Cursor pureSignature}
    (hcall : OtherSourceArm c) (hresolve : simpleArgsAt hst.toSimple c = some args)
    (hsim : HostSim hst k g tids ownerOf ctr)
    (hq : AllReplies (LegalReply pureSessionProgram.closures (Call.targetInput c)) q)
    (hrun : pureSessionProgram.entry c args q = .ok (out, [])) :
    sessionSourceCall c args = .ok out := by
  cases c <;> try exact hcall.elim
  all_goals try exact otherTransferSource trivial hresolve hsim hq hrun
  case inspect iid op =>
    cases op <;> try exact otherTransferSource trivial hresolve hsim hq hrun
    all_goals
      apply pureLiftSource (q := q) (rest := ([] : Cursor pureSignature))
      simpa only [pureSessionProgram, pureSessionImpl, Implementation.lift, sessionSourceCall, SimpleOutput] using hrun
  case takeRelease =>
    apply pureLiftSource (q := q) (rest := ([] : Cursor pureSignature))
    simpa only [pureSessionProgram, pureSessionImpl, Implementation.lift, sessionSourceCall, SimpleOutput] using hrun

private theorem graphNoDrops {c : Call} (hst : HostState) :
    HostFrameBetween (c := c) hst ⟨[], [], hst.limits, [], []⟩ hst := by
  exact ⟨fun _ => by simp, rfl, fun _ => by simp, rfl, fun _ => by simp, fun _ => by simp, rfl⟩

private theorem graphUpdateInput {hst : HostState} {iid : InputId} {out : parse.Input} :
    FrameUpdateInput hst (updateHostInput hst iid out) iid out :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem otherSourceGraph {c : Call} {ret : CallReturn c} {args : SimpleArgs c}
    {hst : HostState} {out : SimpleWriteback c args ret} {post : SimpleState}
    (hcall : OtherSourceArm c) (hresolve : simpleArgsAt hst.toSimple c = some args)
    (hleave : simpleLeaveState hst.toSimple c args ret out = some post)
    (hsource : sessionSourceCall c args = .ok (simplePack c args ret out)) :
    ∃ (hpost : HostState) (obs : HostObs c), hpost.toSimple = post ∧
      hpost.nextTokenEvent = hst.nextTokenEvent ∧ StepGraph hst ⟨c, hst, ret, hpost, obs⟩ := by
  cases c <;> try exact hcall.elim
  case mkStrName iid pfx text =>
    obtain ⟨inp, hsize⟩ := args
    have hin : hst.inputs iid = some inp := by
      change (hst.inputs iid).bind (fun x => if ht : text.toUTF8.size ≤ Usize.max
        then some (⟨x, ht⟩ : Subtype (fun _ : parse.Input => text.toUTF8.size ≤ Usize.max)) else none) =
        some ⟨inp, hsize⟩ at hresolve
      obtain ⟨found, hf, he⟩ := Option.bind_eq_some_iff.mp hresolve
      simp only [dite_eq_left hsize, Option.some.injEq, Subtype.mk.injEq] at he
      simpa only [he] using hf
    exact ⟨updateHostInput hst iid out, ⟨[], [], hst.limits, [], []⟩, Option.some.inj hleave, rfl,
      graphNoDrops hst, inp, out, hsize, hin, hsource, graphUpdateInput⟩
  case mkNumName iid pfx value =>
    exact ⟨updateHostInput hst iid out, ⟨[], [], hst.limits, [], []⟩, Option.some.inj hleave, rfl,
      graphNoDrops hst, args, out, hresolve, hsource, graphUpdateInput⟩
  case level iid u =>
    exact ⟨updateHostInput hst iid out, ⟨[], [], hst.limits, [], []⟩, Option.some.inj hleave, rfl,
      graphNoDrops hst, args, out, hresolve, hsource, graphUpdateInput⟩
  case node iid expr =>
    exact ⟨updateHostInput hst iid out, ⟨[], [], hst.limits, [], []⟩, Option.some.inj hleave, rfl,
      graphNoDrops hst, args, out, hresolve, hsource, graphUpdateInput⟩
  case inspect iid op =>
    cases out
    have hin : hst.inputs iid = some args := hresolve
    have hf : FrameUpdateInput hst hst iid args := by
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      intro j
      by_cases hj : j = iid
      · subst j
        rw [ite_eq_left rfl]
        exact hin
      · simp [hj]
    have hr : op.run args = .ok ret := by cases op <;> exact hsource
    exact ⟨hst, ⟨[], [], hst.limits, [], []⟩, Option.some.inj hleave, rfl,
      graphNoDrops hst, args, hin, hr, hf⟩
  case viewOp iid op =>
    have hr : op.run args = .ok (ret, out) := by cases op <;> exact hsource
    exact ⟨updateHostInput hst iid out, ⟨[], [], hst.limits, [], []⟩, Option.some.inj hleave, rfl,
      graphNoDrops hst, args, out, hresolve, hr, graphUpdateInput⟩
  case takeRelease iid =>
    exact ⟨updateHostInput hst iid out, ⟨[], [], hst.limits, [], []⟩, Option.some.inj hleave, rfl,
      graphNoDrops hst, args, out, hresolve, hsource, graphUpdateInput⟩

/-- A step of one of the other calls (the builders, `inspect`, `viewOp`, `releaseMem`, `takeRelease`)
of the simple host. -/
theorem simple_other_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : match ev.call with
      | .mkStrName .. | .mkNumName .. | .level .. | .node ..
      | .inspect .. | .viewOp .. | .releaseCheckingMemory _ | .takeRelease _ => True
      | _ => False) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  obtain ⟨c, ret⟩ := ev
  obtain ⟨args, q, out, staged, resolved, ran, replies, leave⟩ := hstep
  intro hst hproj hsim hms hdraw
  rw [← hproj] at resolved leave
  have hleg := SimpleReplies.allLegal replies
  by_cases hsrc : OtherSourceArm c
  · have source := otherEntrySource hsrc resolved hsim hleg ran
    obtain ⟨hpost, obs, proj, counter, graph⟩ := otherSourceGraph hsrc resolved leave source
    obtain ⟨k', g', tids', ownerOf', ctr', simulated⟩ :=
      stepGraph_sim (ev := ⟨c, hst, ret, hpost, obs⟩) hcall hsim hms graph
    have ownSame : ∀ oid, oid < hst.nextTokenEvent → ownerOf' oid = ownerOf oid :=
      simulated.2.2.2.1
    have ctrSame : ∀ iid, ctr' iid = ctr iid := fun iid =>
      simulated.2.2.1 iid (fun t h => by
        have hc : c = .checkpoint iid := (Event.mk.inj h).1
        rw [hc] at hsrc
        exact hsrc.elim)
    refine ⟨hpost, obs, k', g', tids', ownerOf', ctr', proj, simulated, ?_⟩
    obtain ⟨oldOwner, oldCtr⟩ := drawInv_mono (SimpleReplies.draws_sub replies) hdraw
    refine ⟨?_, ?_⟩
    · intro oid hold
      rw [counter] at hold
      rw [ownSame oid hold]
      exact oldOwner oid hold
    · intro iid
      rw [ctrSame iid]
      exact oldCtr iid
  · cases c
    case releaseCheckingMemory iid =>
      change parse.Input at out
      have hin : hst.inputs iid = some args := resolved
      have hleave : some (hst.toSimple.updateInput iid out) = some post := leave
      have hrun : bodyAt (Twin.Body.Kernel.parse.Input.release_checking_memory args) q = .ok (ret, out) := by
        apply bodyAt_of (rest := ([] : Cursor pureSignature))
        simpa only [pureSessionProgram, pureSessionImpl, Occurrence.BodyImplementation.implementation,
          simplePack, SimpleOutput] using ran
      obtain ⟨repNext, hext, _⟩ := rep_release_checking_memoryP (hsim.liveInv iid args hin) hleg hrun
      refine updateInput_step (Option.some.inj hleave) hsim hms hdraw (SimpleReplies.draws_sub replies)
        hin rfl rfl ?_ (hsim.allInv iid) repNext rfl hext ?_ trivial trivial ?_
      · cases ret <;> trivial
      · intro i
        cases ret <;> simp [ModelEventSim, Call.targetInput]
      · cases ret <;> trivial
    all_goals first | exact hcall.elim | exact (hsrc (by trivial)).elim

/-- Every step of the simple host simulates its model step. -/
theorem simple_step_sim {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws') :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  match hc : ev.call with
  | .declare _ _ => exact simple_declare_step hstep hc
  | .flush _ => exact simple_flush_step hstep hc
  | .checkpoint _ => exact simple_checkpoint_step hstep hc
  | .commitCheckpoint _ _ => exact simple_commit_step hstep hc
  | .rollbackCheckpoint _ _ => exact simple_rollback_step hstep hc
  | .newInput _ => exact simple_newInput_step hstep hc
  | .whnfUnder .. => exact simple_whnf_step hstep hc
  | .inferUnder .. => exact simple_infer_step hstep hc
  | .defEqUnder .. => exact simple_defEq_step hstep hc
  | .mkStrName .. | .mkNumName .. | .level .. | .node .. | .inspect .. | .viewOp .. | .releaseCheckingMemory _ | .takeRelease _ =>
    exact simple_other_step hstep (by rw [hc]; trivial)

/-- Caller drops between two steps keep the simulation relation: a host state projecting onto the state before the
drops has one projecting onto the state after them, with the same relation, meaning map and draws' invariant. -/
theorem simple_afterDrops_sim {st pre : SimpleState} {draws : Draws} {hst : HostState}
    {ms : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hdrops : SimpleState.AfterDrops st pre) (hproj : hst.toSimple = st)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hdraws : DrawInv draws hst.nextTokenEvent ownerOf ctr) :
    ∃ hpre : HostState, hpre.toSimple = pre ∧ HostSim hpre k g tids ownerOf ctr ∧
      MeaningMatchesState hpre ms ∧ DrawInv draws hpre.nextTokenEvent ownerOf ctr := by
  subst st
  obtain ⟨hnext, hevent, hinputs, htokens⟩ := hdrops
  change pre.nextInputId = hst.nextInputId at hnext
  change pre.nextTokenEvent = hst.nextTokenEvent at hevent
  let hpre : HostState :=
    { hst with
      inputs := pre.inputs
      nextInputId := pre.nextInputId
      tokens := pre.tokens
      nextTokenEvent := pre.nextTokenEvent
      tokenOwnerIds := fun tid => (pre.tokens tid).bind fun _ => hst.tokenOwnerIds tid }
  have inputKept {iid inp} (h : pre.inputs iid = some inp) : hst.inputs iid = some inp :=
    hinputs iid inp h
  have tokenKept {tid cp} (h : pre.tokens tid = some cp) : hst.tokens tid = some cp :=
    htokens tid cp h
  refine ⟨hpre, by cases pre; rfl, ?_, ?_, by simpa [hpre, hevent] using hdraws⟩
  · refine ⟨?_, fun iid inp h => hsim.liveInv iid inp (inputKept h), hsim.allInv, ?_⟩
    · intro iid hi
      have fresh := hsim.freshInputs iid (by simpa [hpre, hnext] using hi)
      refine ⟨?_, fresh.2⟩
      change pre.inputs iid = none
      cases h : pre.inputs iid with
      | none => rfl
      | some inp =>
        have kept := inputKept h
        rw [fresh.1] at kept
        cases kept
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b ha hb heq
        exact hsim.tokens.ownerInj a b (by simpa [hpre, hevent] using ha)
          (by simpa [hpre, hevent] using hb) heq
      · intro tid cp h
        have present : pre.tokens tid = some cp := h
        obtain ⟨oid, hlt, hid, howner, hcp⟩ := hsim.tokens.liveTokens tid cp (tokenKept present)
        exact ⟨oid, by simpa [hpre, hevent] using hlt, hid, by simp [hpre, present, howner], hcp⟩
      · intro tid oid h
        cases hcp : pre.tokens tid with
        | none => simp [hpre, hcp] at h
        | some cp =>
          have howner : hst.tokenOwnerIds tid = some oid := by simpa [hpre, hcp] using h
          obtain ⟨_, _, hid, hlt⟩ := hsim.tokens.tokenIdsMatch tid oid howner
          exact ⟨cp, hcp, hid, by simpa [hpre, hevent] using hlt⟩
      · intro iid inp hin
        obtain ⟨htids, hlen, hlt, hmarks⟩ := hsim.tokens.inputMarks iid inp (inputKept hin)
        refine ⟨htids, hlen, by simpa [hpre, hevent] using hlt, ?_⟩
        intro pos oid m hpos hm
        obtain ⟨howner, htid, hcp⟩ := hmarks pos oid m hpos hm
        exact ⟨howner, htid, fun cp h => hcp cp (tokenKept h)⟩
  · exact ⟨fun iid inp h => hms.1 iid inp (inputKept h),
      fun iid hi => hms.2.1 iid (by simpa [hpre, hnext] using hi), hms.2.2⟩

private theorem simpleStep_counters {prog : PureSessionProgram} {st post : SimpleState} {draws draws' : Draws} {ev : Event}
    (step : SimpleStep prog draws st ev post draws') :
    st.nextInputId ≤ post.nextInputId ∧ st.nextTokenEvent ≤ post.nextTokenEvent ∧
      (∀ iid tid, ev = ⟨.checkpoint iid, .Ok tid⟩ →
        tid = (st.nextTokenEvent, 0) ∧ post.nextTokenEvent = st.nextTokenEvent + 1) := by
  cases step with
  | intro args q out staged resolved ran replies leave =>
    obtain ⟨c, ret⟩ := ev
    cases c <;> simp only [simpleLeaveState] at leave
    all_goals try
      cases (Option.some.inj leave)
      exact ⟨Nat.le_refl _, Nat.le_refl _, by intro iid tid h; cases h⟩
    case newInput =>
      split at leave
      · cases (Option.some.inj leave)
        exact ⟨Nat.le_succ _, Nat.le_refl _, by intro iid tid h; cases h⟩
      · cases leave
    case checkpoint =>
      obtain ⟨inp, raw⟩ := out
      cases raw <;> cases ret <;> simp only at leave
      all_goals try contradiction
      all_goals split at leave
      all_goals try contradiction
      · rename_i htid
        cases (Option.some.inj leave)
        refine ⟨Nat.le_refl _, Nat.le_succ _, ?_⟩
        intro iid tid h
        obtain ⟨hc, hret⟩ := Event.mk.inj h
        have hi := Call.checkpoint.inj hc
        subst iid
        cases eq_of_heq hret
        exact ⟨htid, rfl⟩
      · cases (Option.some.inj leave)
        refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
        intro iid tid h
        obtain ⟨hc, hret⟩ := Event.mk.inj h
        have hi := Call.checkpoint.inj hc
        subst iid
        cases eq_of_heq hret

private theorem simpleSteps_checkpoint_order {prog : PureSessionProgram} {st : SimpleState} {draws : Draws} {tr : Transcript}
    (steps : SimpleSteps prog st draws tr) :
    (∀ (i : Nat) (iid : InputId) (tid : TokenId), tr[i]? = some ⟨.checkpoint iid, .Ok tid⟩ → st.nextTokenEvent ≤ tid.1) ∧
    (∀ (i j : Nat) (iid jid : InputId) (tid : TokenId), tr[i]? = some ⟨.checkpoint iid, .Ok tid⟩ →
      tr[j]? = some ⟨.checkpoint jid, .Ok tid⟩ → i = j) := by
  induction steps with
  | nil =>
    exact ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ _ h _ => by simp at h⟩
  | @cons st pre post draws draws' ev rest drops step tail ih =>
    obtain ⟨_, hmono, hcheckpoint⟩ := simpleStep_counters step
    have counter := drops.2.1
    have head : ∀ iid tid, ev = ⟨.checkpoint iid, .Ok tid⟩ →
        tid.1 = st.nextTokenEvent ∧ post.nextTokenEvent = tid.1 + 1 := by
      intro iid tid h
      obtain ⟨htid, hpost⟩ := hcheckpoint iid tid h
      have heq : tid.1 = pre.nextTokenEvent := congrArg Prod.fst htid
      exact ⟨heq.trans counter, by rw [heq]; exact hpost⟩
    constructor
    · intro i iid tid hi
      cases i with
      | zero => exact (head iid tid (by simpa using hi)).1.ge
      | succ i =>
        have later := ih.1 i iid tid (by simpa using hi)
        simpa only [counter] using hmono.trans later
    · intro i j iid jid tid hi hj
      cases i <;> cases j
      · rfl
      · rename_i j
        have before := (head iid tid (by simpa using hi)).2
        have after := ih.1 j jid tid (by simpa using hj)
        omega
      · rename_i i
        have before := (head jid tid (by simpa using hj)).2
        have after := ih.1 i iid tid (by simpa using hi)
        omega
      · rename_i i j
        exact congrArg Nat.succ (ih.2 i j iid jid tid (by simpa using hi) (by simpa using hj))

private structure SimpleTraceHistory (tr : Transcript) (n : Nat)
    (ms : Nat → InputId → HandleInterp) (k : Nat → InputId → Model.K)
    (tids : Nat → InputId → List TokenId) : Prop where
  base : ∀ i iid, (ms i iid).name 0#u32 = some .anonymous ∧ (ms i iid).level 0#u32 = some .zero
  init : ∀ iid, k 0 iid = Model.K.init ∧ tids 0 iid = []
  steps : ∀ i, i < n → ∀ ev, tr[i]? = some ev →
    StepReadable (ms i) (ms (i + 1)) ev ∧
    (∀ iid, ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) ∧
    (∀ j, ev.RollsBackTo tr j → j < i ∧ ms (i + 1) ev.input = ms j ev.input)

private def SimpleTracePrefix (tr : Transcript) (n : Nat) (st : SimpleState) (draws : Draws) : Prop :=
  ∃ (hst : HostState) (ms : Nat → InputId → HandleInterp) (k : Nat → InputId → Model.K)
    (g : InputId → RepGhost) (tids : Nat → InputId → List TokenId) (ownerOf : Nat → U64)
    (ctr : InputId → Nat),
    hst.toSimple = st ∧ HostSim hst (k n) g (tids n) ownerOf ctr ∧
    MeaningMatchesState hst (ms n) ∧ DrawInv draws hst.nextTokenEvent ownerOf ctr ∧
    MarksMatchTranscript tr ms g n ∧ SimpleTraceHistory tr n ms k tids

private abbrev UniqueCheckpointEvents (tr : Transcript) : Prop :=
  ∀ (i j : Nat) (iid jid : InputId) (tid : TokenId), tr[i]? = some ⟨.checkpoint iid, .Ok tid⟩ →
    tr[j]? = some ⟨.checkpoint jid, .Ok tid⟩ → i = j

private theorem simpleTrace_restored {tr : Transcript} {ms : Nat → InputId → HandleInterp}
    {g : InputId → RepGhost} {n : Nat} {ev : Event}
    (unique : UniqueCheckpointEvents tr) (marks : MarksMatchTranscript tr ms g n)
    (rollback :
      match ev.call, ev.ret with
      | .rollbackCheckpoint iid tid, .Ok () =>
          ∃ m rest, (g iid).marks = m :: rest ∧ m.tokenId = tid ∧ ms (n + 1) iid = meaningOfInput m.inpC
      | _, _ => True) :
    ∀ j, ev.RollsBackTo tr j → j < n ∧ ms (n + 1) ev.input = ms j ev.input := by
  intro j hr
  obtain ⟨c, ret⟩ := ev
  cases c <;> try exact hr.elim
  rename_i iid tid
  cases ret with
  | Err err => exact hr.elim
  | Ok u =>
    cases u
    obtain ⟨m, rest, hhead, htid, hpost⟩ := rollback
    have hm : m ∈ (g iid).marks := by rw [hhead]; exact List.mem_cons_self ..
    obtain ⟨j', hj', hcp', hmean⟩ := marks iid m hm
    obtain ⟨⟨c, r⟩, hcp, hmatch⟩ := hr
    cases c <;> try exact hmatch.elim
    cases r with
    | Err err => exact hmatch.elim
    | Ok t =>
      obtain ⟨rfl, rfl⟩ := hmatch
      have hj := unique j j' _ _ _ hcp (by simpa only [htid] using hcp')
      exact ⟨by simpa only [hj] using hj', hpost.trans (by simpa [hj, Event.input, Call.targetInput] using hmean)⟩

private theorem simpleTracePrefix_step {tr : Transcript} {n : Nat}
    {st pre post : SimpleState} {draws draws' : Draws} {ev : Event}
    (unique : UniqueCheckpointEvents tr) (atIndex : tr[n]? = some ev)
    (drops : SimpleState.AfterDrops st pre) (step : SimpleStep pureSessionProgram draws pre ev post draws')
    (prior : SimpleTracePrefix tr n st draws) :
    SimpleTracePrefix tr (n + 1) post draws' := by
  obtain ⟨hst, ms, k, g, tids, ownerOf, ctr, proj, sim, meaning, owners, marks, history⟩ := prior
  obtain ⟨hpre, preProj, preSim, preMeaning, preOwners⟩ :=
    simple_afterDrops_sim drops proj sim meaning owners
  obtain ⟨hpost, obs, k', g', tids', ownerOf', ctr', postProj, stepped, postOwners⟩ :=
    simple_step_sim step hpre preProj preSim preMeaning preOwners
  have hnext : hpre.nextInputId ≤ hpost.nextInputId := by
    have hpreNext := congrArg SimpleState.nextInputId preProj
    have hpostNext := congrArg SimpleState.nextInputId postProj
    change hpre.nextInputId = pre.nextInputId at hpreNext
    change hpost.nextInputId = post.nextInputId at hpostNext
    rw [hpreNext, hpostNext]
    exact (simpleStep_counters step).1
  let nextMeaning := stepMeaningPost (ms n) hpost
  have postMeaning : MeaningMatchesState hpost nextMeaning := meaningMatchesState_step preMeaning hnext stepped
  let extend {α : Type} (f : Nat → α) (next : α) : Nat → α := fun i =>
    if i ≤ n then f i else next
  let ms' := extend ms nextMeaning
  let kNext := extend k k'
  let tidsNext := extend tids tids'
  have msHere : ms' n = ms n := ite_eq_left le_rfl
  have msNext : ms' (n + 1) = nextMeaning := ite_eq_right (Nat.not_succ_le_self n)
  let call : CallEvent := ⟨ev.call, hpre, ev.ret, hpost, obs⟩
  have atCall : tr[n]? = some ⟨call.call, call.ret⟩ := by cases ev; exact atIndex
  have stepAtIndex : StepSimStep hpre call (ms' n) (ms' (n + 1))
      (k n) g (tids n) ownerOf ctr k' g' tids' ownerOf' ctr' := by
    rw [msHere, msNext]
    exact stepped
  have oldMarks : MarksMatchTranscript tr ms' g n := by
    intro iid m hm
    obtain ⟨j, hj, hcp, hmean⟩ := marks iid m hm
    exact ⟨j, hj, hcp, by simpa [ms', extend, hj.le] using hmean⟩
  have nextMarks := marksMatchTranscript_step atCall oldMarks stepAtIndex
  have hnot : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
  refine ⟨hpost, ms', kNext, g', tidsNext, ownerOf', ctr', postProj,
    by simpa [kNext, tidsNext, extend, hnot] using stepped.1,
    by simpa only [msNext] using postMeaning, postOwners, nextMarks, ?_⟩
  refine ⟨?_, by simpa [kNext, tidsNext, extend] using history.init, ?_⟩
  · intro i iid
    by_cases hi : i ≤ n
    · simpa [ms', extend, hi] using history.base i iid
    · simpa [ms', extend, hi] using postMeaning.2.2 iid
  · intro i hi event hevent
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · obtain ⟨read, model, restored⟩ := history.steps i hlt event hevent
      have hi' : i + 1 ≤ n := hlt
      refine ⟨by simpa [ms', extend, hlt.le, hi'] using read, fun iid => ?_, fun j hroll => ?_⟩
      · have result := modelEventSim_congr
          (ms₂ := ms') (i := i) (iid := iid) (by simp [ms', extend, hlt.le])
          (by simp [ms', extend, hi']) (model iid)
        simpa [kNext, tidsNext, extend, hlt.le, hi'] using result
      · obtain ⟨hj, hrestore⟩ := restored j hroll
        exact ⟨hj, by simpa [ms', extend, hi', (hj.trans hlt).le] using hrestore⟩
    · subst i
      have same := Option.some.inj (hevent.symm.trans atIndex)
      subst event
      have hEvent : (⟨call.call, call.ret⟩ : Event) = ev := by cases ev; rfl
      refine ⟨?_, fun iid => ?_, ?_⟩
      · simpa only [hEvent] using stepAtIndex.2.2.2.2.2.1
      · have model := modelEventSim_congr (ms₂ := ms')
          (by simp) (by simp [hnot]) (stepAtIndex.2.2.2.2.1 n iid)
        simpa [kNext, tidsNext, extend, hnot, hEvent] using model
      · apply simpleTrace_restored unique oldMarks
        obtain ⟨c, r⟩ := ev
        cases c <;> try trivial
        cases r with
        | Err _ => trivial
        | Ok u =>
          cases u
          obtain ⟨m, rest, hhead, _, htid, hpost⟩ := stepAtIndex.2.2.2.2.2.2.1
          exact ⟨m, rest, hhead, htid, hpost⟩

private theorem simpleSteps_trace_fold {tr rest : Transcript} {st : SimpleState} {draws : Draws}
    (unique : UniqueCheckpointEvents tr) (steps : SimpleSteps pureSessionProgram st draws rest) :
    ∀ prior : Transcript, tr = prior ++ rest →
      SimpleTracePrefix tr prior.length st draws →
      ∃ ms k tids, SimpleTraceHistory tr tr.length ms k tids := by
  induction steps with
  | nil =>
    intro prior split hprefix
    obtain ⟨_, ms, k, _, tids, _, _, _, _, _, _, _, history⟩ := hprefix
    have same : tr.length = prior.length := by simp [split]
    exact ⟨ms, k, tids, same.symm ▸ history⟩
  | @cons st pre post draws draws' ev rest drops step tail ih =>
    intro prior split hprefix
    have atIndex : tr[prior.length]? = some ev := by simp [split]
    have extended := simpleTracePrefix_step unique atIndex drops step hprefix
    exact ih (prior ++ [ev]) (by simpa [List.append_assoc] using split) (by simpa using extended)

/-- A run of the simple host gives the meaning sequence and the per-input model trajectories that
`pure_kernel_sound` assembles into `SoundTranscript tr`. -/
theorem pure_session_trace_sim {tr : Transcript}
    (hrun : SimpleHost.RunsOf pureSessionProgram tr) :
    ∃ ms : Nat → InputId → HandleInterp,
      ValidHandleInterp tr ms ∧
      ∃ (k : Nat → InputId → Model.K) (tids : Nat → InputId → List TokenId),
        (∀ iid, k 0 iid = Model.K.init ∧ tids 0 iid = []) ∧
        (∀ i ev iid, tr[i]? = some ev →
          ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) := by
  have init : SimpleTracePrefix tr 0 SimpleState.empty ([] : Draws) := by
    refine ⟨HostState.empty, fun _ _ => defaultMeaning, fun _ _ => Model.K.init,
      fun _ => ⟨fun _ => none, []⟩, fun _ _ => [], fun _ => 0#u64, fun _ => 0,
      HostState.empty_toSimple, hostSim_empty, ?_, ?_, ?_, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩⟩
    · exact ⟨fun _ _ h => by simp [HostState.empty] at h, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => Or.inl rfl⟩
    · intro _ _ hm
      cases hm
    · exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  obtain ⟨ms, k, tids, history⟩ :=
    simpleSteps_trace_fold (simpleSteps_checkpoint_order hrun).2 hrun ([] : Transcript) rfl init
  have eventAt {i : Nat} {ev : Event} (h : tr[i]? = some ev) :=
    history.steps i (List.getElem?_eq_some_iff.mp h).1 ev h
  exact ⟨ms, ⟨history.base, fun _ _ h => (eventAt h).1.built,
    fun _ _ h => (eventAt h).1.inspected, fun _ _ iid h hno => (eventAt h).1.kept iid hno,
    fun _ _ iid h hne => (eventAt h).1.otherInput iid hne,
    fun _ j _ h hr => ((eventAt h).2.2 j hr).2, fun _ _ h => (eventAt h).1.declared⟩,
    k, tids, history.init, fun _ _ iid h => (eventAt h).2.1 iid⟩

/-- Pure soundness: every transcript the simple host produces with the generated session program is
sound. Assembled from the per-call rows through `pure_session_trace_sim` and `kernel_sound_of_trace_sim`. -/
theorem pure_kernel_sound {tr : Transcript}
    (hrun : SimpleHost.RunsOf pureSessionProgram tr) : SoundTranscript tr := by
  obtain ⟨ms, hread, k, tids, hinit, hstep⟩ := pure_session_trace_sim hrun
  exact ⟨ms, hread, kernel_sound_of_trace_sim tr ms k tids hinit hstep⟩

/-- Pure consistency: every transcript the simple host produces with the generated session program is
consistent (`ConsistentTranscript`). Assembled through `pure_session_trace_sim` and `consistent_of_trace_sim`. -/
theorem pure_kernel_consistent {tr : Transcript}
    (hrun : SimpleHost.RunsOf pureSessionProgram tr) : ConsistentTranscript tr := by
  obtain ⟨ms, hread, k, tids, hinit, hstep⟩ := pure_session_trace_sim hrun
  exact ⟨ms, hread, consistent_of_trace_sim tr ms k tids hinit hstep⟩

end Layered.Stateful
