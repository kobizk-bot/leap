import Model.ProofParts
import SessionTheory.ListLemmas
import LeapRefinement.Transfer.Twin.EnvInstallM4
import LeapRefinement.Transfer.Twin.InputDependencies
import LeapRefinement.Transfer.Twin.ParseInstallM4
import LeapRefinement.Transfer.Twin.InductiveDeclare
import Layered.Check.ModuleDeclareFacts
import Layered.Check.ModulePayloadReads
import Layered.Nbe.AllocationBE
import Layered.Stateful.DeclareP
import Layered.Stateful.IdenticalP
import LeapRefinement.Transfer.Twin.DeclarationM4
import Layered.Stateful.DeclareChecksP
import Layered.Stateful.DeclareScopeP
import Layered.Stateful.DeclareValidationP
import Layered.Stateful.Inductive
import Layered.Stateful.EvalPollSimRun
import Layered.Stateful.WorkerPhysWiringP
import Layered.Stateful.EvalPollSimEntry
import Layered.Stateful.EvalPollSimTermFrame
import LeapRefinement.Transfer.Twin.ParseViewNames

/-! Lower single constant declarations to the installation body, and replay quotient declarations, on a legal reply
cursor. -/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check

private abbrev DeclareResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

private def IsSingleConstant : declaration.Declaration → Prop
  | .Axiom .. | .Definition .. | .Theorem .. | .Opaque .. => True
  | _ => False

private def LoweredConstant (s s' : parse.Input) (raw : declaration.Declaration)
    (q : Cursor pureSignature) (result : DeclareResult) : Prop :=
  (∃ err, result = .Err err ∧ s' = s) ∨
    ∃ (d : Model.Decl) (row : env.Decl) (val : Option U32) (isThm fp : Bool)
      (pre q₁ : Cursor pureSignature),
      DenotesDeclaration s raw d ∧ DenotesInstallInput s row val isThm d ∧
      (fp = true → isThm = true) ∧ (∀ np trees, d ≠ .inductive np trees) ∧
      (∀ sig qk, d ≠ .quotient sig qk) ∧ q = pre ++ q₁ ∧
      bodyAt (Twin.Body.Kernel.parse.Input.install s row val isThm fp) q₁ = .ok (result, s')

private theorem LoweredConstant.refused {s s' : parse.Input} {raw : declaration.Declaration}
    {q : Cursor pureSignature} {result : DeclareResult}
    {err : error_ast.Error error.Diagnostic} {rest tail : Cursor pureSignature}
    (run : (Body.lift (σ := pureSignature) (.ok ((.Err err : DeclareResult), s))).eval
      (Body.lift (.ok ((.Err err : DeclareResult), s))).entry rest = .ok ((result, s'), tail)) :
    LoweredConstant s s' raw q result := by
  obtain ⟨eq, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  exact .inl ⟨err, rfl, rfl⟩

theorem runPair {α β γ : Type} {b : Body pureSignature (α × β)}
    {g : α × β → Body pureSignature γ} {q rest : Cursor pureSignature} {y : γ} {P : Prop}
    (h : (b.bind g).eval (b.bind g).entry q = .ok (y, rest))
    (next : ∀ a c mid, b.eval b.entry q = .ok ((a, c), mid) →
      (g (a, c)).eval (g (a, c)).entry mid = .ok (y, rest) → P) : P := by
  obtain ⟨⟨a, c⟩, mid, step, tail⟩ := body_bind_ok h
  exact next a c mid step tail

theorem runStep {α γ : Type} {b : Body pureSignature α}
    {g : α → Body pureSignature γ} {q rest : Cursor pureSignature} {y : γ} {P : Prop}
    (h : (b.bind g).eval (b.bind g).entry q = .ok (y, rest))
    (next : ∀ a mid, b.eval b.entry q = .ok (a, mid) →
      (g a).eval (g a).entry mid = .ok (y, rest) → P) : P := by
  obtain ⟨a, mid, step, tail⟩ := body_bind_ok h
  exact next a mid step tail

theorem runLift {α γ : Type} {v : Result α}
    {g : α → Body pureSignature γ} {q rest : Cursor pureSignature} {y : γ} {P : Prop}
    (h : ((Body.lift v).bind g).eval ((Body.lift v).bind g).entry q = .ok (y, rest))
    (next : ∀ a, v = .ok a → (g a).eval (g a).entry q = .ok (y, rest) → P) : P := by
  obtain ⟨a, step, tail⟩ := body_bind_lift_ok h
  exact next a step tail

private theorem declare_constant_lowerP {s s' : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    (hrep : Rep s k g ctr) (single : IsSingleConstant raw)
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q = .ok (result, s')) :
    LoweredConstant s s' raw q result := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, mid, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  have phys := hrep.2.2.1.core
  have wf := phys.terms.store.terms.store
  obtain ⟨pre, hPre⟩ := body_prefix _ _ duplicate
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := allReplies_suffix (hPre ▸ hq)
  cases raw with
  | Axiom sig flag =>
    obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
    have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
      wf.wide_masks.base wf.free_bounds.base legalMid lower
    cases lowered with
    | Err _ => exact LoweredConstant.refused afterLower
    | Ok row =>
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes phys sourceLower
      obtain ⟨front, hFront⟩ := body_prefix _ _ lower
      dsimp only at afterLower
      rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
      exact .inr ⟨.axiom signature flag, row, none, false, false, pre ++ front, q₁, ⟨rawSig, rfl⟩,
        ⟨rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
        by simp, by simp, by simp, by rw [hPre, hFront, List.append_assoc], bodyAt_of afterLower⟩
  | Definition sig value hints safety =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok _ =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨unsafeFlag, raised, run⟩ := body_bind_lift_ok run
      obtain ⟨partialFlag, partialRun, run⟩ := body_bind_lift_ok run
      have u : unsafeFlag = (safetyOfRaw safety == .unsafe) := by
        cases safety <;> exact (Result.ok_injective raised).symm
      have p : partialFlag = (safetyOfRaw safety == .partial) := by
        cases safety <;> exact (Result.ok_injective partialRun).symm
      subst unsafeFlag partialFlag
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
        wf.wide_masks.base wf.free_bounds.base legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
        exact .inr ⟨.definition signature body (hintsOfRaw hints) (safetyOfRaw safety),
          row, some value, false, false, pre ++ checkedPrefix ++ lowerPrefix, q₁,
          ⟨rawSig, bodyRead, rfl, rfl⟩,
          ⟨value, hints, rowSig, nodup, bodyRead, rfl, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Theorem sig value =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok _ =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
        wf.wide_masks.base wf.free_bounds.base legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.typed_theorem.eq_body] at afterLower
        exact .inr ⟨.theorem signature body, row, some value, true, true,
          pre ++ checkedPrefix ++ lowerPrefix, q₁, ⟨rawSig, bodyRead⟩,
          ⟨value, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Opaque sig value flag =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok _ =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
        wf.wide_masks.base wf.free_bounds.base legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
        exact .inr ⟨.opaque signature body flag, row, some value, false, false,
          pre ++ checkedPrefix ++ lowerPrefix, q₁, ⟨rawSig, bodyRead, rfl⟩,
          ⟨value, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Inductive _ | Quotient _ _ | MutualDefinitions _ _ => exact single.elim

/-- A deferred install queues the job with the limits returned by the host. -/
theorem deferred_install_queueP {after s' : parse.Input}
    {row : alloc.sync.Arc env.Decl} {value : Option U32} {isThm : Bool}
    {ctx : alloc.sync.Arc synthetic.Context} {result : DeclareResult} {q : Cursor pureSignature}
    (run : bodyAt ((Body.read (σ := pureSignature) .limitsDeclaring ()).bind fun limits =>
      Body.lift (do
        let jobs ← alloc.vec.Vec.push after.jobs
          ({ decl := row, value, «theorem» := isThm, limits, context := ctx } : parse.Job)
        let count ← lift (Usize.wrapping_add after.count 1#usize)
        Result.ok ((.Ok () : DeclareResult), { after with jobs, count }))) q = Result.ok (result, s')) :
    result = .Ok () ∧
    ∃ limits,
      s'.jobs.val = after.jobs.val ++
        [⟨row, value, isThm, limits, ctx⟩] ∧ s' = { after with count := s'.count, jobs := s'.jobs } := by
  obtain ⟨_, run⟩ := of_bodyAt run
  obtain ⟨limits, _, _, run⟩ := body_bind_ok run
  have source := (body_lift_ok run).1
  obtain ⟨_, append, source⟩ := bind_eq_ok source
  obtain ⟨_, _, source⟩ := bind_eq_ok source
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective source).symm
  exact ⟨rfl, limits, Layered.Nbe.vec_push_eq append, rfl⟩

private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

private def InstallPassP (s s' : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (row : env.Decl) (value : Option U32) (isThm fp : Bool) (result : Verdict) : Prop :=
  (∀ err, result = .Err err → IndFailCore s k g ctr s') ∧
  (result = .Ok () →
    ((row.unsafe_ = true ∨ row.partial = true) →
      ImmediateInstallPass (s := s) (s' := s') (k := k) (g := g) (ctr := ctr) row value isThm) ∧
    ((row.unsafe_ = false ∧ row.partial = false) →
      DeferredInstallPass (s := s) (s' := s') (k := k) (g := g) (ctr := ctr) row value isThm fp))

private theorem InstallPassP.refused {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {row : env.Decl} {value : Option U32} {isThm fp : Bool} {result : Verdict}
    {err : error_ast.Error error.Diagnostic} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr)
    (run : (Body.lift (σ := pureSignature) (Result.ok ((.Err err : Verdict), s))).eval
      (Body.lift (Result.ok ((.Err err : Verdict), s))).entry q = Result.ok ((result, s'), rest)) :
    InstallPassP s s' k g ctr row value isThm fp result := by
  obtain ⟨eq, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  exact ⟨fun _ _ => IndFailCore.of_rep hrep, fun impossible => by cases impossible⟩

private theorem sameInstallArenas {s s' : parse.Input}
    (terms : s'.t = s.t) (environment : s'.env = s.env) : ArenasExtend s s' := by
  unfold ArenasExtend
  rw [terms, environment]
  exact ArenasExtend.refl s

private structure InstallPrefix (s a : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop where
  rep : Rep a k g ctr
  terms : a.t = s.t
  environment : a.env = s.env
  views : a.views = s.views

private theorem InstallPrefix.extend {s a b : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : InstallPrefix s a k g ctr) (step : InstallPrefix a b k g ctr) :
    InstallPrefix s b k g ctr :=
  ⟨step.rep, step.terms.trans h.terms, step.environment.trans h.environment, step.views.trans h.views⟩

private theorem InstallPrefix.of_repStep {s a b : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : InstallPrefix s a k g ctr) (step : RepStep a b) :
    InstallPrefix s b k g ctr :=
  h.extend ⟨h.rep.of_repStep step, step.fields.t, step.fields.env, step.fields.views⟩

private theorem InstallPrefix.growth {s a : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : InstallPrefix s a k g ctr) : ArenasExtend s a :=
  sameInstallArenas h.terms h.environment

private theorem InstallPrefix.root {s a : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {self root : U32} (h : InstallPrefix s a k g ctr) (rootValid : RootOK a self root) : RootOK s self root := by
  refine ⟨fun n reach => ?_, fun nm literal => h.environment ▸ rootValid.2 nm (h.terms.symm ▸ literal)⟩
  rcases rootValid.1 n (h.terms.symm ▸ reach) with declared | selfName
  · exact .inl ((declared_congr (inp := s) (inp' := a) h.views h.environment).mp declared)
  · exact .inr selfName

private def MentionsInstalled (s : parse.Input) (e : U32) (k : Model.K) : Prop :=
  ∀ tm, DenotesTerm s e tm →
    (∀ nm ∈ tm.mentions, ∃ row ∈ Model.allRows k.entries, row.name = nm) ∧
    (Model.TermHasStrTree tm → StringPackageAdmitted s)

private theorem install_dependenciesP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e self : U32} {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (hden : ∃ tm, DenotesTerm s e tm)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies s e).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies s e).entry q = Result.ok ((r, s'), rest)) :
    ArenasExtend s s' ∧
    (r = .Ok () → MentionsInstalled s e k ∧ RootOK s self e ∧ InstallPrefix s s' k g ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  have store := phys.terms.store.terms.store
  have call : s.check_dependencies e = Result.ok (r, s') := by
    refine parse.Input.check_dependencies_src store.packed store.extra store.level_args
      phys.terms.levels.mem phys.keys.tables.1 ?_ ?_ ?_ legal run
    · intro fm flat
      change s.env.name_map.flat = some fm at flat
      rw [names] at flat
      cases flat
    · intro fm flat
      change s.env.decls.flat = some fm at flat
      rw [decls] at flat
      cases flat
    · intro current active
      rw [views.current] at active
      cases active
  obtain ⟨tm, den⟩ := hden
  obtain ⟨terms, environment, good, refused⟩ := check_dependencies_rep_frame hrep den call
  refine ⟨sameInstallArenas terms environment, ?_, refused⟩
  intro settledDecls
  have success := settledDecls ▸ call
  have caches := hrep.2.2.2.2.2.1
  have dep := dep_ok phys.terms.store.terms.store phys.terms.store.cellsDecode caches.entry.1.2.2 success
  have hsp := (check_dependencies_stringPackageOK caches.constant.1 phys.keys.tables
    phys.terms.store.terms.store phys.terms.store.cellsDecode caches.entry.1.2.2
    caches.stringPackageSafe caches.natLitVisible success).2.1
  have literals := (plain_dependencies_literals caches.constant.1 phys.keys.tables
    phys.terms.store.terms.store phys.terms.store.cellsDecode caches.entry.1.2.2 caches.literals success).2.2
  refine ⟨?_, ⟨fun n reach => .inl (dep.2.2.2.2.2.1 n reach), literals⟩,
    ⟨(good settledDecls).2, terms, environment, dep.2.2.1⟩⟩
  intro other otherDen
  refine ⟨fun nm mem => (good settledDecls).1 nm ((DenotesTerm.functional den otherDen).symm ▸ mem),
    fun hstr => by
      obtain ⟨eStr, xStr, hnb, hcell⟩ := denotesTerm_hasStr_nodeBelow otherDen hstr
      exact StringPackageAdmitted.congr environment.symm dep.2.2.1.symm (hsp eStr xStr hnb hcell)⟩

private theorem install_uninterpretedP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects : Bool}
    {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s e params scope rejects).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s e params scope rejects).entry q =
        Result.ok ((r, s'), rest)) :
    InstallPrefix s s' k g ctr ∧
      (r = .Ok () → ∀ self, (∀ p ∈ scope.val, p.1 = self) → RootOK s self e) := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  have call := parse.Input.check_uninterpreted_expr_src phys.terms.store.terms.store
    phys.terms.levels.mem phys.keys.tables.1
    (fun fm hf => by change s.env.name_map.flat = some fm at hf; rw [names] at hf; cases hf)
    (fun fm hf => by change s.env.decls.flat = some fm at hf; rw [decls] at hf; cases hf)
    (fun _ hc => by rw [views.current] at hc; cases hc) legal run
  have step := check_uninterpreted_expr_repStep phys.keys.tables call
  refine ⟨⟨hrep.of_repStep step, step.fields.t, step.fields.env, step.fields.views⟩, ?_⟩
  intro settledDecls self onlySelf
  obtain ⟨_, _, constants, literals⟩ := uninterp_ok phys.keys.tables phys.terms.store.terms.store
    hrep.2.2.2.2.2.1.literals.cached (settledDecls ▸ call)
  refine ⟨fun n reach => ?_, literals⟩
  rcases constants n reach with declared | ⟨p, mem, named⟩
  · exact .inl declared
  · exact .inr (named.symm.trans (onlySelf p mem))

private abbrev UniverseScopeReplay (o : Option InputId) :=
  ∀ {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
      {root nm : U32} {params : Slice U32} {r : Verdict} {q rest : Cursor pureSignature},
    Rep s k g ctr → AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).eval
      (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).entry q = Result.ok ((r, s'), rest) →
    s.check_universe_scope root params nm = Result.ok (r, s')

set_option hygiene false in
local macro "installNameRefusal" : tactic => `(tactic| (
  iterate 2
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have finish := (body_lift_ok run).1
  unwind finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  exact ⟨fun _ _ => IndFailCore.of_rep hrep, fun impossible => by cases impossible⟩
))

private theorem install_arc_src {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : alloc.sync.Arc env.Decl} {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl_arc s d).eval
      (Twin.Body.Kernel.parse.Input.insert_decl_arc s d).entry q = Result.ok ((r, out), rest)) :
    s.insert_decl_arc d = Result.ok (r, out) := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  exact parse.Input.insert_decl_arc_src phys.keys.tables.1
    (fun fm hf => by change s.env.name_map.flat = some fm at hf; rw [names] at hf; cases hf)
    (fun fm hf => by change s.env.decls.flat = some fm at hf; rw [decls] at hf; cases hf)
    (fun _ hc => by rw [views.current] at hc; cases hc) legal run

private theorem install_row_src {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl s d).eval
      (Twin.Body.Kernel.parse.Input.insert_decl s d).entry q = Result.ok ((r, out), rest)) :
    s.insert_decl d = Result.ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl.eq_body] at run
  rw [parse.Input.insert_decl.eq_def]
  obtain ⟨arc, lifted, run⟩ := body_bind_lift_ok run
  rw [lifted, bind_ok]
  exact install_arc_src hrep legal run

private def InstallKind (row : env.Decl) : Prop :=
  row.kind = .Axiom ∨ (∃ value hints, row.kind = .Definition value hints) ∨ row.kind = .Opaque

private def InstallIdentity (row : env.Decl) (val : Option U32) (isThm fp : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) : Prop :=
  match row.kind, val with
  | .Opaque, some v =>
    if fp then ∃ fpv, id = some (alloc.sync.Arc.new (.Theorem fpv))
    else id = some (alloc.sync.Arc.new (.Body v isThm))
  | _, _ => id = none

private def immediateIdentity (kind : env.Kind) (val : Option U32) (isThm : Bool)
    (previous : Option (alloc.sync.Arc env.Identity)) : Option (alloc.sync.Arc env.Identity) :=
  match kind, val with
  | .Opaque, some v => some (alloc.sync.Arc.new (.Body v isThm))
  | _, _ => previous

private theorem InstallIdentity.immediate {row : env.Decl} {val : Option U32}
    {isThm fp : Bool} {id : Option (alloc.sync.Arc env.Identity)} (h : InstallIdentity row val isThm fp id)
    (identity : row.identity = none) (noFingerprint : fp = false) :
    id = immediateIdentity row.kind val isThm row.identity := by
  subst fp
  rcases row with ⟨nm, params, type, kind, unsafeFlag, partialFlag, oldId⟩
  dsimp only at identity
  subst oldId
  cases kind <;> cases val <;> exact h

private abbrev SignatureReplay (o : Option InputId) :=
  ∀ {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
      {row : env.Decl} {ctx : synthetic.Context} {out : Verdict × term.Terms} {q rest : Cursor pureSignature},
    Rep s k g ctr → InstallKind row → AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.parse.validate_signature s.t s.env ctx row).eval
      (Twin.Body.Kernel.parse.validate_signature s.t s.env ctx row).entry q = Result.ok (out, rest) →
    parse.validate_signature s.t s.env ctx row = Result.ok out

private theorem InstallIdentity.of_nonopaque {row : env.Decl} {value : Option U32} {isThm fp : Bool}
    (h : row.kind ≠ .Opaque) : InstallIdentity row value isThm fp none := by
  unfold InstallIdentity
  generalize row.kind = kind at h ⊢
  cases kind <;> first | rfl | exact False.elim (h rfl)

private theorem install_run_pass {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {row : env.Decl} {value : Option U32} {isThm fp : Bool} {result : Verdict}
    {o : Option InputId} {q : Cursor pureSignature}
    (hrep : Rep s k g ctr) (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (scopeReplay : UniverseScopeReplay o) (signatureReplay : SignatureReplay o)
    (kind : InstallKind row) (identity : row.identity = none)
    (opaqueValue : row.kind = .Opaque → ∃ v, value = some v)
    (immediateNoFingerprint : (row.unsafe_ = true ∨ row.partial = true) → fp = true → False)
    (refusedInsert : ∀ {a b : parse.Input} {row : env.Decl} {err : error_ast.Error error.Diagnostic},
      parse.Input.insert_decl a row = .ok (.Err err, b) → b = a)
    (fingerprintReplay : ∀ {a : parse.Input} {e : U32}
      {r : core.result.Result U128 (error_ast.Error error.Diagnostic)} {b : parse.Input} {q rest : Cursor pureSignature},
      Rep a k g ctr → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.declaration.identical.fingerprint_of a e).eval
        (Twin.Body.Kernel.declaration.identical.fingerprint_of a e).entry q = Result.ok ((r, b), rest) →
      declaration.identical.fingerprint_of a e = .ok (r, b))
    (keepFingerprint : ∀ {a b : parse.Input} {e : U32}
      {r : core.result.Result U128 (error_ast.Error error.Diagnostic)},
      declaration.identical.fingerprint_of a e = .ok (r, b) → Rep a k g ctr → Rep b k g ctr)
    (typeDen : ∃ tm, DenotesTerm s row.ty tm)
    (valueDen : ∀ v, value = some v → ∃ tm, DenotesTerm s v tm)
    (hrun : bodyAt (Twin.Body.Kernel.parse.Input.install s row value isThm fp) q = .ok (result, s')) :
    InstallPassP s s' k g ctr row value isThm fp result := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.Input.install.eq_body] at run
  refine runStep run ?_
  intro screened _ screen run
  cases screened with
  | Err err => exact InstallPassP.refused hrep run
  | Ok _ =>
    have phys := hrep.2.2.1.core
    obtain ⟨_, preScreen⟩ := body_prefix _ _ screen
    replace hq := allReplies_suffix (preScreen ▸ hq)
    refine runStep run ?_
    intro nested _ root run
    obtain ⟨_, preRoot⟩ := body_prefix _ _ root
    replace hq := allReplies_suffix (preRoot ▸ hq)
    by_cases nestedName : nested = true
    · replace run := (body_dite_pos nestedName).symm.trans run
      installNameRefusal
    replace run := (body_dite_neg nestedName).symm.trans run
    refine runStep run ?_
    intro taken _ takenRun run
    obtain ⟨_, preTaken⟩ := body_prefix _ _ takenRun
    replace hq := allReplies_suffix (preTaken ▸ hq)
    by_cases takenName : taken = true
    · replace run := (body_dite_pos takenName).symm.trans run
      installNameRefusal
    replace run := (body_dite_neg takenName).symm.trans run
    refine runStep run ?_
    intro closed _ typeCheck run
    have typeSource := parse.Input.check_closed_src phys.keys.tables.1 phys.terms.store.terms.store.packed hq typeCheck
    cases closed with
    | Err err => exact InstallPassP.refused hrep run
    | Ok settledDecls =>
      cases settledDecls
      obtain ⟨_, preType⟩ := body_prefix _ _ typeCheck
      replace hq := allReplies_suffix (preType ▸ hq)
      refine runStep run ?_
      intro valueCheck _ checkValue continuation
      have valueReady : (∃ err, valueCheck = .inr ((.Err err : Verdict), s)) ∨
          (valueCheck = .inl value ∧
            ∀ v, value = some v → s.check_closed row.name v = Result.ok (.Ok ())) := by
        cases value with
        | none =>
          exact .inr ⟨(Result.ok_injective (body_lift_ok checkValue).1).symm, fun _ h => by cases h⟩
        | some v =>
          refine runStep checkValue ?_
          intro verdict _ checked checkValue
          have source := parse.Input.check_closed_src phys.keys.tables.1
            phys.terms.store.terms.store.packed hq checked
          cases verdict with
          | Err err => exact .inl ⟨err, (Result.ok_injective (body_lift_ok checkValue).1).symm⟩
          | Ok settledDecls =>
            cases settledDecls
            exact .inr ⟨(Result.ok_injective (body_lift_ok checkValue).1).symm,
              fun w h => Option.some.inj h ▸ source⟩
      rcases valueReady with ⟨err, failed⟩ | ⟨ready, valueSource⟩
      · rw [failed] at continuation
        exact InstallPassP.refused hrep continuation
      · rw [ready] at continuation
        obtain ⟨_, preValue⟩ := body_prefix _ _ checkValue
        replace hq := allReplies_suffix (preValue ▸ hq)
        refine runLift continuation ?_
        intro flagged flagsRun continuation
        refine runStep continuation ?_
        intro phase _ checked afterChecks
        have groupKind (kind : env.Kind × Bool)
            (classified :
              (match row.kind with
                | .Axiom => Result.ok (.Axiom, false)
                | .Definition .. => Result.ok (row.kind, true)
                | .Opaque => Result.ok (.Opaque, false)
                | _ => Result.ok (row.kind, false)) = Result.ok kind) :
            kind.1 = row.kind := by
          generalize atKind : row.kind = actual at classified ⊢
          cases actual <;> cases Result.ok_injective classified <;> rfl
        have beforeSuffix :
            (∃ err a, phase = .inr (.Err err, a) ∧ IndFailCore s k g ctr a) ∨
            ∃ a, phase = .inl (a, row.kind, value) ∧ InstallPrefix s a k g ctr ∧
              RootOK s row.name row.ty ∧ (∀ v, value = some v → RootOK s row.name v) ∧
              (flagged = false → MentionsInstalled s row.ty k ∧
                ∀ v, value = some v → MentionsInstalled s v k) := by
          by_cases immediate : flagged = true
          · replace checked := (body_dite_pos immediate).symm.trans checked
            refine runLift checked ?_
            intro _ emptyTypeScope checked
            refine runPair checked ?_
            intro tyVerdict afterType _ checkType checked
            obtain ⟨afterTy, checkedTyRoot⟩ := install_uninterpretedP hrep hq checkType
            obtain ⟨_, preType⟩ := body_prefix _ _ checkType
            replace hq := allReplies_suffix (preType ▸ hq)
            cases tyVerdict with
            | Err _ =>
              dsimp only at checked
              refine runStep checked ?_
              intro mapped _ mapping checked
              refine runStep mapping ?_
              intro err _ _ mapping
              obtain rfl := Result.ok_injective (body_lift_ok mapping).1
              exact .inl ⟨err, afterType, (Result.ok_injective (body_lift_ok checked).1).symm,
                IndFailCore.of_rep_extend afterTy.growth afterTy.rep⟩
            | Ok settledDecls =>
              cases settledDecls
              have tyRoot := checkedTyRoot rfl row.name (by
                intro p hp
                rw [← Result.ok_injective emptyTypeScope] at hp
                simp [Std.Array.to_slice, Std.Array.empty] at hp)
              dsimp only at checked
              refine runLift checked ?_
              intro _ first checked
              cases Result.ok_injective first
              cases value with
              | none =>
                exact .inr ⟨afterType, (Result.ok_injective (body_lift_ok checked).1).symm,
                  afterTy, tyRoot, (fun _ bad => nomatch bad), fun falseFlag => by simp [immediate] at falseFlag⟩
              | some v =>
                refine runLift checked ?_
                intro kind classified checked
                refine runLift checked ?_
                intro scope scopeRun checked
                refine runPair checked ?_
                intro verdict afterValue _ checkValue checked
                obtain ⟨afterVal, checkedValRoot⟩ := install_uninterpretedP afterTy.rep hq checkValue
                have ready := afterTy.extend afterVal
                obtain ⟨_, preValue⟩ := body_prefix _ _ checkValue
                replace hq := allReplies_suffix (preValue ▸ hq)
                cases verdict with
                | Err _ =>
                  dsimp only at checked
                  refine runStep checked ?_
                  intro mapped _ mapping checked
                  refine runStep mapping ?_
                  intro err _ _ mapping
                  obtain rfl := Result.ok_injective (body_lift_ok mapping).1
                  exact .inl ⟨err, afterValue, (Result.ok_injective (body_lift_ok checked).1).symm,
                    IndFailCore.of_rep_extend ready.growth ready.rep⟩
                | Ok settledDecls =>
                  cases settledDecls
                  dsimp only at checked
                  refine runLift checked ?_
                  intro _ mapped checked
                  cases Result.ok_injective mapped
                  have onlySelf : ∀ p ∈ scope.val, p.1 = row.name := by
                    intro p mem
                    split at scopeRun
                    · rw [← Result.ok_injective scopeRun] at mem
                      simp [Std.Array.to_slice] at mem
                      rw [mem]
                    · rw [← Result.ok_injective scopeRun] at mem
                      simp [Std.Array.to_slice, Std.Array.empty] at mem
                  have valueRoot := checkedValRoot rfl row.name onlySelf
                  refine .inr ⟨afterValue, ?_, ready, tyRoot,
                    (fun w h => Option.some.inj h ▸ afterTy.root valueRoot),
                    fun falseFlag => by simp [immediate] at falseFlag⟩
                  simpa only [groupKind kind classified] using
                    (Result.ok_injective (body_lift_ok checked).1).symm
          · replace checked := (body_dite_neg immediate).symm.trans checked
            refine runPair checked ?_
            intro tyVerdict afterDeps _ typeDeps checked
            obtain ⟨_, goodDeps, badDeps⟩ := install_dependenciesP (self := row.name) hrep typeDen hq typeDeps
            cases tyVerdict with
            | Err refused =>
              exact .inl ⟨refused, afterDeps, (Result.ok_injective (body_lift_ok checked).1).symm,
                badDeps refused rfl⟩
            | Ok settledDecls =>
              cases settledDecls
              obtain ⟨deps, tyRoot, afterTy⟩ := goodDeps rfl
              obtain ⟨_, front⟩ := body_prefix _ _ typeDeps
              replace hq := allReplies_suffix (front ▸ hq)
              refine runPair checked ?_
              intro scopeVerdict afterScope _ typeScope checked
              have source := scopeReplay afterTy.rep hq typeScope
              have afterTyScope := afterTy.of_repStep
                (check_universe_scope_repStep afterTy.rep.2.2.1.core.keys.tables source)
              cases scopeVerdict with
              | Err refused =>
                exact .inl ⟨refused, afterScope, (Result.ok_injective (body_lift_ok checked).1).symm,
                  IndFailCore.of_rep_extend afterTyScope.growth afterTyScope.rep⟩
              | Ok settledDecls =>
                cases settledDecls
                obtain ⟨_, preScope⟩ := body_prefix _ _ typeScope
                replace hq := allReplies_suffix (preScope ▸ hq)
                dsimp only at checked
                cases value with
                | none =>
                  exact .inr ⟨afterScope, (Result.ok_injective (body_lift_ok checked).1).symm,
                    afterTyScope, tyRoot, (fun _ bad => nomatch bad),
                    fun _ => ⟨deps, fun _ impossible => by cases impossible⟩⟩
                | some v =>
                  obtain ⟨vTerm, vDen⟩ := valueDen v rfl
                  refine runPair checked ?_
                  intro verdict afterValue _ checkValue checked
                  have ⟨_, goodValue, badValue⟩ :=
                    install_dependenciesP (self := row.name) afterTyScope.rep
                      ⟨vTerm, vDen.mono afterTyScope.growth⟩ hq checkValue
                  cases verdict with
                  | Err refused =>
                    obtain ⟨unfailed, grows, fields⟩ := badValue refused rfl
                    exact .inl ⟨refused, afterValue,
                      (Result.ok_injective (body_lift_ok checked).1).symm,
                      ⟨unfailed, afterTyScope.growth.trans grows, fields⟩⟩
                  | Ok settledDecls =>
                    cases settledDecls
                    obtain ⟨vDeps, vRoot, afterVal⟩ := goodValue rfl
                    have valueRoot (i : U32) (same : some v = some i) : RootOK s row.name i :=
                      Option.some.inj same ▸ afterTyScope.root vRoot
                    have ready := afterTyScope.extend afterVal
                    have dependencies : MentionsInstalled s row.ty k ∧
                        ∀ i, some v = some i → MentionsInstalled s i k := by
                      refine ⟨deps, ?_⟩
                      intro i same tm den
                      cases Option.some.inj same
                      have hv := vDeps tm (den.mono afterTyScope.growth)
                      exact ⟨hv.1, fun hstr => StringPackageAdmitted.congr afterTyScope.environment.symm
                        afterTyScope.views.symm (hv.2 hstr)⟩
                    obtain ⟨_, preValue⟩ := body_prefix _ _ checkValue
                    replace hq := allReplies_suffix (preValue ▸ hq)
                    refine runLift checked ?_
                    intro kind classified checked
                    by_cases definitionScope : kind.2 = true
                    · replace checked := (body_dite_pos definitionScope).symm.trans checked
                      refine runPair checked ?_
                      intro verdict afterValueScope _ valueScope checked
                      have source := scopeReplay afterVal.rep hq valueScope
                      have afterValScope := ready.of_repStep
                        (check_universe_scope_repStep afterVal.rep.2.2.1.core.keys.tables source)
                      cases verdict with
                      | Err refused =>
                        exact .inl ⟨refused, afterValueScope, (Result.ok_injective (body_lift_ok checked).1).symm,
                          IndFailCore.of_rep_extend afterValScope.growth afterValScope.rep⟩
                      | Ok settledDecls =>
                        cases settledDecls
                        refine .inr ⟨afterValueScope, ?_, afterValScope, tyRoot, valueRoot, fun _ => dependencies⟩
                        simpa only [groupKind kind classified] using
                          (Result.ok_injective (body_lift_ok checked).1).symm
                    · replace checked := (body_dite_neg definitionScope).symm.trans checked
                      refine .inr ⟨afterValue, ?_, ready, tyRoot, valueRoot, fun _ => dependencies⟩
                      simpa only [groupKind kind classified] using
                        (Result.ok_injective (body_lift_ok checked).1).symm
        rcases beforeSuffix with ⟨err, a, stop, core⟩ | ⟨a, ready, preChecks, tyRoot, valueRoot, deps⟩
        · rw [stop] at afterChecks
          obtain ⟨returned, _⟩ := body_lift_ok afterChecks
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
          exact ⟨fun _ _ => core, fun impossible => by cases impossible⟩
        · obtain ⟨_, front⟩ := body_prefix _ _ checked
          replace hq := allReplies_suffix (front ▸ hq)
          rw [ready] at afterChecks
          dsimp only at afterChecks
          have isFlagged : flagged = (row.unsafe_ || row.partial) := by
            cases unsafeFlag : row.unsafe_ <;>
              simp only [unsafeFlag, ↓reduceIte, Bool.false_eq_true] at flagsRun <;>
              simpa only [Bool.true_or, Bool.false_or] using (Result.ok_injective flagsRun).symm
          refine runLift afterChecks ?_
          intro opaqueFlag classified afterChecks
          have opaqueKind : opaqueFlag = true ↔ row.kind = .Opaque := by
            generalize eq : row.kind = kind at classified ⊢
            cases kind <;> cases Result.ok_injective classified <;> simp
          refine runStep afterChecks ?_
          intro phase _ buildIdentity afterIdentity
          have identityPrepared :
              (∃ err a, phase = .inr (.Err err, a) ∧ IndFailCore s k g ctr a) ∨
              ∃ b id, phase = .inl (b, id) ∧ InstallPrefix s b k g ctr ∧
                InstallIdentity row value isThm fp id := by
            by_cases opaqueRow : opaqueFlag = true
            · replace buildIdentity := (body_dite_pos opaqueRow).symm.trans buildIdentity
              have isOpaque := opaqueKind.mp opaqueRow
              have missing : core.option.Option.is_none row.identity = true := by
                rw [identity]
                rfl
              replace buildIdentity := (body_dite_pos missing).symm.trans buildIdentity
              obtain ⟨v, atValue⟩ := opaqueValue isOpaque
              rw [atValue] at buildIdentity
              refine runLift buildIdentity ?_
              intro inputValue readValue buildIdentity
              have exactValue : inputValue = v := (Result.ok_injective readValue).symm
              subst inputValue
              refine runStep buildIdentity ?_
              intro out _ build finish
              by_cases fingerprinted : fp = true
              · replace build := (body_dite_pos fingerprinted).symm.trans build
                refine runPair build ?_
                intro digest b _ computed build
                have call := fingerprintReplay preChecks.rep hq computed
                have fields := (Layered.Check.fingerprint_of_valid call).1
                have ready := preChecks.extend (b := b) ⟨keepFingerprint call preChecks.rep,
                  by rw [fields], by rw [fields], by rw [fields]⟩
                cases digest with
                | Err err =>
                  cases Result.ok_injective (body_lift_ok build).1
                  exact .inl ⟨err, b, (Result.ok_injective (body_lift_ok finish).1).symm,
                    IndFailCore.of_rep_extend ready.growth ready.rep⟩
                | Ok fpv =>
                  cases Result.ok_injective (body_lift_ok build).1
                  have committed := (body_lift_ok finish).1
                  dsimp only [lift, Aeneas.Std.uncurry, Function.uncurry] at committed
                  simp only [bind_ok] at committed
                  refine .inr ⟨b, some (alloc.sync.Arc.new (.Theorem fpv)),
                    (Result.ok_injective committed).symm, ready, ?_⟩
                  simp only [InstallIdentity, isOpaque, atValue, fingerprinted, ↓reduceIte]
                  exact ⟨fpv, rfl⟩
              · replace build := (body_dite_neg fingerprinted).symm.trans build
                cases Result.ok_injective (body_lift_ok build).1
                have committed := (body_lift_ok finish).1
                dsimp only [lift, Aeneas.Std.uncurry, Function.uncurry] at committed
                simp only [bind_ok] at committed
                exact .inr ⟨a, some (alloc.sync.Arc.new (.Body v isThm)),
                  (Result.ok_injective committed).symm, preChecks,
                  by simp [InstallIdentity, isOpaque, atValue, fingerprinted]⟩
            · replace buildIdentity := (body_dite_neg opaqueRow).symm.trans buildIdentity
              have props : InstallIdentity row value isThm fp none := by
                exact InstallIdentity.of_nonopaque fun h => opaqueRow (opaqueKind.mpr h)
              exact .inr ⟨a, none, by
                have eq := (Result.ok_injective (body_lift_ok buildIdentity).1).symm
                simpa only [identity] using eq, preChecks, props⟩
          rcases identityPrepared with ⟨err, b, stop, core⟩ | ⟨b, id, ready, preValidation, idOK⟩
          · rw [stop] at afterIdentity
            obtain ⟨returned, _⟩ := body_lift_ok afterIdentity
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
            exact ⟨fun _ _ => core, fun impossible => by cases impossible⟩
          · obtain ⟨_, front⟩ := body_prefix _ _ buildIdentity
            replace hq := allReplies_suffix (front ▸ hq)
            rw [ready] at afterIdentity
            dsimp only at afterIdentity
            refine runLift afterIdentity ?_
            intro captured ctxRun afterIdentity
            have ctxEq : captured = b.context := by
              simpa [parse.views.Input.context, alloc.sync.Arc.clone, lift, bind_ok] using
                (Result.ok_injective ctxRun).symm
            subst captured
            refine runLift afterIdentity ?_
            intro ctx ctxRead afterIdentity
            have exactContext : ctx = b.context := (Result.ok_injective ctxRead).symm
            subst ctx
            refine runPair afterIdentity ?_
            intro verdict checkedT _ validation finish
            have source := signatureReplay preValidation.rep (row := { row with identity := id }) kind hq validation
            obtain ⟨grows, _, represented, _⟩ := validate_signature_rep_frame preValidation.rep source
            have grown := preValidation.growth.trans grows
            cases verdict with
            | Err err =>
              obtain ⟨returned, _⟩ := body_lift_ok finish
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
              exact ⟨fun _ _ => IndFailCore.of_rep_extend grown represented, fun impossible => by cases impossible⟩
            | Ok settledDecls =>
              cases settledDecls
              dsimp only at finish
              obtain ⟨_, front⟩ := body_prefix _ _ validation
              replace hq := allReplies_suffix (front ▸ hq)
              let prepared : parse.Input := { b with t := checkedT }
              let installed : env.Decl := { row with identity := id }
              by_cases immediate : flagged = true
              · replace finish := (body_dite_pos immediate).symm.trans finish
                refine runPair finish ?_
                intro answer after _ insert finish
                have inserted := install_row_src represented hq insert
                cases answer with
                | Err err =>
                  have unchanged := refusedInsert inserted
                  subst after
                  obtain ⟨returned, _⟩ := body_lift_ok finish
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  exact ⟨fun _ _ => IndFailCore.of_rep_extend grown represented, (fun bad => nomatch bad)⟩
                | Ok settledDecls =>
                  cases settledDecls
                  have returned := (body_lift_ok finish).1
                  obtain ⟨_, _, returned⟩ := bind_eq_ok returned
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  have flaggedRow : row.unsafe_ = true ∨ row.partial = true := by
                    simpa using (isFlagged.symm.trans immediate)
                  have noFingerprint : fp = false :=
                    Bool.eq_false_iff.mpr (fun uses => immediateNoFingerprint flaggedRow uses)
                  have expectedId := idOK.immediate identity noFingerprint
                  rw [expectedId] at source inserted
                  refine ⟨(fun _ bad => nomatch bad), fun _ => ⟨?_, ?_⟩⟩
                  · intro _
                    refine ⟨typeSource, valueSource, tyRoot, valueRoot, b, b.context, checkedT, after,
                        preValidation.growth, preValidation.rep, preValidation.terms, preValidation.environment,
                        preValidation.views, source, ?_, rfl⟩
                    change prepared.insert_decl
                      { row with identity := immediateIdentity row.kind value isThm row.identity } =
                        Result.ok (.Ok (), after)
                    exact inserted
                  · intro both
                    simp [both.1, both.2, immediate] at isFlagged
              · replace finish := (body_dite_neg immediate).symm.trans finish
                refine runLift finish ?_
                intro arc allocated finish
                have arcEq : arc = alloc.sync.Arc.new installed := (Result.ok_injective allocated).symm
                subst arc
                refine runLift finish ?_
                intro clone copied finish
                have cloneEq : clone = alloc.sync.Arc.new installed := (Result.ok_injective copied).symm
                subst clone
                refine runPair finish ?_
                intro answer after _ insert finish
                have inserted : prepared.insert_decl_arc (alloc.sync.Arc.new installed) =
                    Result.ok (answer, after) := install_arc_src represented hq insert
                cases answer with
                | Err err =>
                  have equivalent : prepared.insert_decl installed = .ok (.Err err, after) := by
                    simpa only [parse.Input.insert_decl, lift, bind_ok] using inserted
                  have unchanged := refusedInsert equivalent
                  subst after
                  obtain ⟨returned, _⟩ := body_lift_ok finish
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  exact ⟨fun _ _ => IndFailCore.of_rep_extend grown represented, (fun bad => nomatch bad)⟩
                | Ok settledDecls =>
                  cases settledDecls
                  refine runStep finish ?_
                  intro limits _ _ finish
                  have returned := (body_lift_ok finish).1
                  obtain ⟨_, appended, returned⟩ := bind_eq_ok returned
                  obtain ⟨_, _, returned⟩ := bind_eq_ok returned
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  have flagFalse : flagged = false := Bool.eq_false_iff.mpr immediate
                  obtain ⟨typeDeps, valueDeps⟩ := deps flagFalse
                  refine ⟨(fun _ bad => nomatch bad), fun _ => ⟨?_, ?_⟩⟩
                  · intro existsFlag
                    have disj : (row.unsafe_ || row.partial) = true := by simpa using existsFlag
                    exact (immediate (isFlagged.trans disj)).elim
                  · intro _
                    exact ⟨typeSource, valueSource, typeDeps, valueDeps, tyRoot, valueRoot, b, checkedT, after,
                      limits, id, preValidation.growth, preValidation.rep, preValidation.terms, preValidation.environment,
                      preValidation.views, source, inserted, idOK, Layered.Nbe.vec_push_eq appended, rfl⟩

private theorem install_scope_src {o : Option InputId} : UniverseScopeReplay o := by
  intro s s' k g ctr root nm params result q rest hrep legal run
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  exact parse.Input.check_universe_scope_of_params_src phys.terms.store.terms.store
    phys.terms.levels.mem phys.keys.tables.1
    (fun fm hf => by change s.env.name_map.flat = some fm at hf; rw [names] at hf; cases hf)
    (fun fm hf => by change s.env.decls.flat = some fm at hf; rw [decls] at hf; cases hf)
    (fun _ hc => by rw [views.current] at hc; cases hc)
    (parse.Input.params_within_fast_idle_src hrep.2.2.2.2.2.1.constant.1
      phys.terms.store.terms.store phys.terms.levels.mem) legal run

private theorem install_input_facts {s : parse.Input} {row : env.Decl} {val : Option U32}
    {d : Model.Decl} {isThm fp : Bool}
    (denotes : DenotesInstallInput s row val isThm d) (hfp : fp = true → isThm = true) :
    InstallKind row ∧ row.identity = none ∧ (row.kind = .Opaque → ∃ v, val = some v) ∧
    ((row.unsafe_ = true ∨ row.partial = true) → fp = true → False) ∧
    (∃ type, DenotesTerm s row.ty type) ∧
    (∀ v, val = some v → ∃ body, DenotesTerm s v body) ∧
    (Model.Immediate d ↔ row.unsafe_ = true ∨ row.partial = true) := by
  cases d with
  | «axiom» sig u =>
    obtain ⟨signature, _, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    exact ⟨.inl kind, identity, by simp [kind], (fun _ flag => nomatch hfp flag),
      ⟨sig.type, signature.2.2⟩, (fun _ bad => nomatch bad),
      by cases u <;> simp [Model.Immediate, unsafeFlag, partialFlag]⟩
  | definition sig body _ safety =>
    obtain ⟨handle, hints, signature, _, term, _, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    refine ⟨.inr (.inl ⟨handle, hints, kind⟩), identity, by simp [kind], (fun _ flag => nomatch hfp flag),
      ⟨sig.type, signature.2.2⟩, ?_, ?_⟩
    · intro v eq
      cases Option.some.inj eq
      exact ⟨body, term⟩
    · cases safety <;> simp [Model.Immediate, unsafeFlag, partialFlag]
  | «theorem» sig body =>
    obtain ⟨handle, signature, _, term, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    refine ⟨.inr (.inr kind), identity, fun _ => ⟨handle, rfl⟩,
      by simp [unsafeFlag, partialFlag], ⟨sig.type, signature.2.2⟩, ?_,
      by simp [Model.Immediate, unsafeFlag, partialFlag]⟩
    intro v eq
    cases Option.some.inj eq
    exact ⟨body, term⟩
  | «opaque» sig body u =>
    obtain ⟨handle, signature, _, term, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    refine ⟨.inr (.inr kind), identity, fun _ => ⟨handle, rfl⟩, (fun _ flag => nomatch hfp flag),
      ⟨sig.type, signature.2.2⟩, ?_, by cases u <;> simp [Model.Immediate, unsafeFlag, partialFlag]⟩
    intro v eq
    cases Option.some.inj eq
    exact ⟨body, term⟩
  | _ => exact denotes.elim

private theorem declare_constant_armP {s s' : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (single : IsSingleConstant raw)
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q = .ok (result, s')) :
    DeclareInnerPost s k g ctr raw result s' := by
  rcases declare_constant_lowerP hrep single hid hq hrun with
    ⟨err, rfl, rfl⟩ | ⟨d, row, val, isThm, fp, pre, q₁, rawDen, den, hfp, nonInd, nonQuot, cursor, run⟩
  · exact ⟨ArenasExtend.refl _, (fun bad => nomatch bad), fun _ _ => IndFailCore.of_rep hrep⟩
  obtain ⟨kind, noId, opaqueValue, noFp, typeDen, valueDen, flags⟩ := install_input_facts den hfp
  obtain ⟨refused, settledDecls⟩ := install_run_pass hrep (allReplies_suffix (cursor ▸ hq))
    install_scope_src parse.validate_signature_constant_src kind noId opaqueValue noFp
    insert_decl_refused
    (fun rep legal run =>
      let p := rep.2.2.1.core
      Leap.Host.Transfer.declaration.identical.fingerprint_of_src
        p.terms.levels.mem p.terms.store.terms.store p.keys.tables.2.1 p.keys.tables.1
        (fun _ flat => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, unpacked⟩ := p.unpacked
          dsimp only [alloc.sync.Arc.deref] at flat
          rw [unpacked] at flat; cases flat)
        legal run)
    fingerprint_of_rep typeDen valueDen run
  cases result with
  | Err err =>
    have core := refused err rfl
    exact ⟨core.2.1, (fun bad => nomatch bad), fun _ _ => core⟩
  | Ok acceptedUnit =>
    cases acceptedUnit
    have ⟨immediatePass, deferredPass⟩ := settledDecls rfl
    by_cases immediate : Model.Immediate d
    · obtain ⟨growth, spelled, rows, g', spelling, rowFacts, checks, marks, represented⟩ :=
        install_immediate_sim_of_pass hrep hinv den immediate (immediatePass (flags.mp immediate))
      refine ⟨growth, fun _ => ⟨d, _, g', rawDen, ?_, ?_, marks, represented⟩, (fun _ bad => nomatch bad)⟩
      · intro signature rule eq
        exact (nonQuot signature rule eq).elim
      · exact .declareNow hrep.2.1 immediate spelling rowFacts checks (fun np ts h _ => (nonInd np ts h).elim)
    · have safe : row.unsafe_ = false ∧ row.partial = false := by
        constructor
        · exact Bool.eq_false_iff.mpr (fun bad => immediate (flags.mpr (.inl bad)))
        · exact Bool.eq_false_iff.mpr (fun bad => immediate (flags.mpr (.inr bad)))
      obtain ⟨growth, spelled, rows, g', spelling, rowFacts, marks, represented⟩ :=
        install_deferred_sim_of_pass hrep hinv den hfp immediate (deferredPass safe)
      refine ⟨growth, fun _ => ⟨d, _, g', rawDen, ?_, ?_, marks, represented⟩, (fun _ bad => nomatch bad)⟩
      · intro signature rule eq
        exact (nonQuot signature rule eq).elim
      · exact .declareDeferred hrep.2.1 immediate spelling rowFacts

-- Replay lowering, validation, and installation.
theorem declare_axiom_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {unsafeFlag : Bool}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Axiom signature unsafeFlag) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Axiom signature unsafeFlag)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Axiom signature unsafeFlag) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun

-- Replay lowering, validation, and installation.
theorem declare_definition_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {value : U32} {hints : env.Hints} {safety : declaration.Safety}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Definition signature value hints safety) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Definition signature value hints safety)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Definition signature value hints safety) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun

-- Replay lowering, validation, and installation.
theorem declare_theorem_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {value : U32}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Theorem signature value) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Theorem signature value)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Theorem signature value) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun

-- Replay lowering, validation, and installation.
theorem declare_opaque_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {value : U32} {unsafeFlag : Bool}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Opaque signature value unsafeFlag) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Opaque signature value unsafeFlag)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Opaque signature value unsafeFlag) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun


/-! ### The quotient arm on the generated run -/

section QuotientRun

open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext Leap.Refinement.Terms

private abbrev QuotVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- The cursor left by a returning run on a legal cursor is legal. -/
theorem QuotientReplay.quotientSourceRest
    {α : Type} {owner : Option InputId} {q rest : Cursor pureSignature}
    {body : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : body.eval body.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureClosures owner) rest := by
  obtain ⟨consumedPrefix, cut⟩ := body_prefix _ _ run
  exact allReplies_suffix (cut ▸ legal)

open QuotientReplay

set_option hygiene false in
local macro "quotient_term " transfer:term : tactic => `(tactic| (
  refine runPair run ?_
  intro result state cursor step run
  obtain ⟨eq, terms, levels, grown⟩ := $transfer (TermsFlatWF.of_evalTransferWF wf) legal step
  erw [eq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := quotientSourceRest legal step
  have wf := EvalTransferWF.withTerms wf terms levels
))

set_option hygiene false in
local macro "quotient_checker " transfer:term : tactic => `(tactic| (
  refine runPair run ?_
  intro result state cursor step run
  obtain ⟨eq, wfNext, frame, keep⟩ := $transfer tok wf legal step
  erw [eq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := quotientSourceRest legal step
  have wf := wfNext
  have ready := keep ready
))

set_option hygiene false in
local macro "quotient_lift" : tactic => `(tactic| (
  refine runLift run ?_
  intro value eq run
  rw [eq, bind_ok]
))

private theorem quotientBindPostEx {α β γ : Type} {x : Result α} {f : α → Result β} {a : α}
    {P : Prop} {g : γ → β} {Q : γ → Prop} (head : x = .ok a ∧ P) (tail : P → ∃ c, f a = .ok (g c) ∧ Q c) :
    ∃ c, Aeneas.Std.bind x f = .ok (g c) ∧ Q c := by
  rw [head.1, bind_ok]
  exact tail head.2

set_option hygiene false in
local macro "quotient_finish_build" : tactic => `(tactic| (
  refine runPair build ?_
  intro ty stage₁ cursor binding finish
  obtain ⟨source, stageWF, frame, stageReady⟩ := checker_bind_flat_sim_gen tok wf legal binding
  erw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨endEq, consumed⟩ := body_lift_ok finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective endEq)
  exact ⟨rfl, stageWF, stageReady ready⟩
))

open scoped Model.ProofParts

/- An accepting run of `check_quotient_type` replays with the source token: the canonical signature is built by
non-polling term operations, and the closing sort inference is the single polling call. -/
start_proof quotientCheckTypeAcceptedSrc
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {ck out : check.Checker} {d : env.Decl} {kind : Str} {quot mk eq u v : U32}
    (tok : limits.CancelToken) (wf : EvalTransferWF ck.en) (ready : RecordedModeOK ck.en)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).eval
      (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).entry q =
        .ok ((.Ok (), out), rest)) :
    ∃ out₀, quotient.check_quotient_type (withTokenChecker tok ck) d kind quot mk eq u v =
      .ok (.Ok (), out₀) ∧ CheckerEqModToken out out₀ := by
  rw [Twin.Body.Kernel.quotient.check_quotient_type.eq_body] at run
  unfold quotient.check_quotient_type
  quotient_term term_node_flat_src
  quotient_term term_node_flat_src
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  refine runLift run ?_
  intro argPair argPairAt run
  rw [argPairAt, bind_ok]
  quotient_checker checker_bind_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  refine runLift run ?_
  intro levelsU levelsUAt run
  rw [levelsUAt, bind_ok]
  quotient_term term_constant_flat_src
  refine runLift run ?_
  intro qArgs qArgsMade run
  rw [qArgsMade, bind_ok]
  quotient_term terms_apps_flat_src
  refine runLift run ?_
  intro isType tested run
  rw [tested, bind_ok]
  refine runPair run ?_
  intro stage expected cursor build run
  have checkLegal := quotientSourceRest legal build
  refine quotientBindPostEx (a := (withTokenChecker tok stage, expected))
    (P := EvalTransferWF stage.en ∧ RecordedModeOK stage.en) (g := fun out₀ => ((.Ok () : QuotVerdict), out₀))
    (Q := fun out₀ => CheckerEqModToken out out₀) ?_ ?_
  rotate_left
  · intro ⟨stageWF, stageReady⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    have legal := checkLegal
    refine runStep run ?_
    intro same cursor check run
    have store := stageWF.storeWF
    erw [Leap.Host.Transfer.term.Terms.same_structure_src store.packed store.extra store.level_args store.nats
      store.strs legal check, bind_ok]
    have legal := quotientSourceRest legal check
    by_cases matching : same = true
    · rw [ite_eq_left matching]
      replace run := (body_dite_pos matching).symm.trans run
      refine runPair run ?_
      intro verdict checked cursor infer finish
      obtain ⟨result, -⟩ := body_lift_ok finish
      cases verdict with
      | Err refusal =>
        cases (Prod.mk.inj (Result.ok_injective result)).1
      | Ok lv =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
        obtain ⟨⟨source, sourceAt, related⟩, -⟩ := checker_infer_sort_accepted_replay stageWF stageReady
          (checkerEqModToken_withToken_right stage tok) legal infer
        refine ⟨source, ?_, related⟩
        erw [sourceAt, bind_ok]
        rfl
    · replace run := (body_dite_neg matching).symm.trans run
      obtain ⟨finish, -⟩ := body_lift_ok run
      obtain ⟨value, -, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok finish
      cases (Prod.mk.inj (Result.ok_injective finish)).1
  by_cases typeKind : isType = true
  · rw [ite_eq_left typeKind]
    replace build := (body_dite_pos typeKind).symm.trans build
    refine runLift build ?_
    intro slice made build
    have sameSlice := Result.ok_injective (made.symm.trans qArgsMade)
    subst slice
    simp only [bind_ok]
    quotient_finish_build
  rw [ite_eq_right typeKind]
  replace build := (body_dite_neg typeKind).symm.trans build
  refine runLift build ?_
  intro isCtor ctorAt build
  rw [ctorAt, bind_ok]
  by_cases ctorKind : isCtor = true
  · rw [ite_eq_left ctorKind]
    replace build := (body_dite_pos ctorKind).symm.trans build
    refine runLift build ?_
    intro value made build
    rw [made, bind_ok]
    quotient_finish_build
  rw [ite_eq_right ctorKind]
  replace build := (body_dite_neg ctorKind).symm.trans build
  refine runLift build ?_
  intro isLift liftAt run
  rw [liftAt, bind_ok]
  by_cases liftKind : isLift = true
  all_goals clear * - run liftKind wf ready legal argPairAt levelsUAt

resume_proof quotientCheckTypeAcceptedSrc := by
  rw [ite_eq_left liftKind]
  replace run := (body_dite_pos liftKind).symm.trans run
  quotient_term term_node_flat_src
  quotient_checker checker_local_flat_sim_gen
  quotient_lift
  quotient_checker checker_bind_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  refine runLift run ?_
  intro rabArgs rabArgsAt run
  have rabArgsEq := Result.ok_injective (rabArgsAt.symm.trans argPairAt)
  subst rabArgs
  simp only [bind_ok]
  quotient_term terms_apps_flat_src
  quotient_checker checker_local_flat_sim_gen
  quotient_term terms_app_flat_src
  quotient_term terms_app_flat_src
  quotient_lift
  quotient_term term_constant_flat_src
  quotient_lift
  quotient_term terms_apps_flat_src
  quotient_lift
  quotient_checker checker_bind_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_lift
  have build := run
  quotient_finish_build

finish_proof quotientCheckTypeAcceptedSrc := by
  rw [ite_eq_right liftKind]
  replace run := (body_dite_neg liftKind).symm.trans run
  quotient_lift
  quotient_lift
  quotient_checker checker_local_flat_sim_gen
  quotient_lift
  quotient_checker checker_bind_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  refine runLift run ?_
  intro ctorLevels ctorLevelsAt run
  have ctorLevelsEq := Result.ok_injective (ctorLevelsAt.symm.trans levelsUAt)
  subst ctorLevels
  simp only [bind_ok]
  quotient_term term_constant_flat_src
  quotient_lift
  quotient_term terms_apps_flat_src
  quotient_term terms_app_flat_src
  quotient_lift
  quotient_checker checker_bind_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_term terms_app_flat_src
  quotient_lift
  have build := run
  quotient_finish_build

/-- A returning run of `check_eq` replays with the source token: it uses only non-polling term operations. -/
theorem QuotientReplay.quotientCheckEqSrc
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {ck out : check.Checker} {eq eu : U32} {family ctor : env.Decl}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tok : limits.CancelToken) (wf : EvalTransferWF ck.en) (ready : RecordedModeOK ck.en)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_eq ck eq eu family ctor).eval
      (Twin.Body.Kernel.quotient.check_eq ck eq eu family ctor).entry q = .ok ((status, out), rest)) :
    quotient.check_eq (withTokenChecker tok ck) eq eu family ctor =
      .ok (status, withTokenChecker tok out) := by
  rw [Twin.Body.Kernel.quotient.check_eq.eq_body] at run
  unfold quotient.check_eq
  quotient_term term_node_flat_src
  quotient_term term_node_flat_src
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_lift
  quotient_checker checker_bind_flat_sim_gen
  obtain ⟨same, cursor, check, run⟩ := body_bind_ok run
  have store := wf.storeWF
  erw [Leap.Host.Transfer.term.Terms.same_structure_src store.packed store.extra store.level_args store.nats
    store.strs legal check, bind_ok]
  have legal := quotientSourceRest legal check
  by_cases matching : same = true
  · rw [ite_eq_left matching]
    replace run := (body_dite_pos matching).symm.trans run
    obtain ⟨levels, levelsAt, run⟩ := body_bind_lift_ok run
    rw [levelsAt, bind_ok]
    quotient_term term_constant_flat_src
    quotient_lift
    quotient_term terms_apps_flat_src
    quotient_lift
    quotient_checker checker_bind_flat_sim_gen
    obtain ⟨levels', levelsAt', run⟩ := body_bind_lift_ok run
    have sameLevels := Result.ok_injective (levelsAt'.symm.trans levelsAt)
    subst levels'
    simp only [bind_ok]
    obtain ⟨⟨actual, t⟩, cursor, inst, run⟩ := body_bind_ok run
    obtain ⟨source, terms, levelsWF, grown⟩ :=
      terms_instantiate_levels_flat_src (TermsFlatWF.of_evalTransferWF wf) wf.termLevelMapFlat legal inst
    erw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have legal := quotientSourceRest legal inst
    obtain ⟨sameCtor, cursor, checkCtor, run⟩ := body_bind_ok run
    have store := terms.storeWF
    erw [Leap.Host.Transfer.term.Terms.same_structure_src store.packed store.extra store.level_args store.nats
      store.strs legal checkCtor, bind_ok]
    obtain ⟨finish, -⟩ := body_lift_ok run
    by_cases ctorMatches : sameCtor = true
    · simp only [ctorMatches, ↓reduceIte] at finish ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      rfl
    · rw [ite_eq_right ctorMatches] at finish ⊢
      obtain ⟨value, errAt, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok finish
      cases Result.ok_injective finish
      rw [errAt, bind_ok]
      rfl
  · replace run := (body_dite_neg matching).symm.trans run
    rw [ite_eq_right matching]
    obtain ⟨returned, errAt, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok (body_lift_ok run).1
    cases Result.ok_injective finish
    rw [errAt, bind_ok]

set_option hygiene false in
local macro "quot_vars" : tactic => `(tactic|
  (intro root mem
   simp only [to_slice_make_val, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
   repeat' (first | (obtain rfl | mem := mem) | subst mem)
   all_goals qmem))

private theorem TermReplayOK.constant_src {t : term.Terms} {nm : U32} {us : Slice U32}
    {out : U32 × term.Terms} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.constant t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant t nm us).entry q = .ok (out, rest)) :
    t.constant nm us = .ok out ∧ TermReplayOK out.2 := by
  rw [Twin.Body.Kernel.term.Terms.constant.eq_body] at run
  rw [term.Terms.constant.eq_def]
  obtain ⟨value, args, run⟩ := body_bind_lift_ok run
  rw [args, bind_ok]
  exact pre.node_src legal run

set_option hygiene false in
local macro "frame_term " transfer:term ", " replayed:term ", " grow:term : tactic => `(tactic| (
  refine runPair run ?_
  intro result state cursor step run
  obtain ⟨source, terms, levels, grown⟩ := $transfer (TermsFlatWF.of_evalTransferWF wf) legal step
  obtain ⟨eq, replayNext⟩ := $replayed replay legal step
  have legal := quotientSourceRest legal step
  have wf := EvalTransferWF.withTerms wf terms levels
  have replay := replayNext
  have build := $grow
))

set_option hygiene false in
local macro "frame_local" : tactic => `(tactic| (
  refine runPair run ?_
  intro result state cursor step run
  obtain ⟨source, wfNext, frame, keep⟩ := checker_local_flat_sim_gen ck.en.budget.cancel wf legal step
  obtain ⟨eq, replayNext, keptEnv⟩ := TermReplayOK.local_src replay legal step
  have legal := quotientSourceRest legal step
  have wf := wfNext
  have ready := keep ready
  have replay := replayNext
  have build := build.local_ (by qmem) eq
))

set_option hygiene false in
local macro "frame_bind " slices:term : tactic => `(tactic| (
  refine runPair run ?_
  intro result state cursor step run
  obtain ⟨source, wfNext, frame, keep⟩ := checker_bind_flat_sim_gen ck.en.budget.cancel wf legal step
  obtain ⟨eq, bound⟩ := TermReplayOK.bind_of_abstract_src TermReplayOK.abstract_free_src replay legal step
  have legal := quotientSourceRest legal step
  have wf := wfNext
  have ready := keep ready
  have replay := bound.1
  have build := build.bind (by qmem) (by rw [← Result.ok_injective $slices]; quot_vars) eq
))

set_option hygiene false in
local macro "frame_lift" : tactic => `(tactic| (
  refine runLift run ?_
  intro value lifted run
))

set_option hygiene false in
local macro "frame_finish " slices:term : tactic => `(tactic| (
  frame_bind $slices
  obtain ⟨endEq, consumed⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective endEq)
  exact ⟨_, build, wf, ready⟩
))

-- The frame walks every term operation of the four signature shapes.
/- Every returning run of `check_quotient_type`, cancelled inference included, keeps the checker's physical
invariant, grows its terms and keeps their backing: the canonical signature is built by replayed term operations and
the closing sort inference preserves the frame on every verdict (`checker_infer_sort_phys_run`). -/
start_proof quotientCheckTypeFrame {rows : U32 → Option env.Decl}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {ck out : check.Checker} {d : env.Decl} {kind : Str} {quot mk eq u v : U32} {r : QuotVerdict}
    (wf : EvalTransferWF ck.en) (ready : RecordedModeOK ck.en)
    (phys : EnginePhysOK rows ck.en) (replay : TermReplayOK ck.en.t)
    (quotBound : quot.val < arenaLen ck.en.env.names) (mkBound : mk.val < arenaLen ck.en.env.names)
    (eqBound : kind = toStr "lift" → eq.val < arenaLen ck.en.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).eval
      (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).entry q =
        .ok ((r, out), rest)) :
    EnginePhysOK rows out.en ∧ TermsPrefix ck.en.t out.en.t ∧ out.en.env = ck.en.env ∧
      TermsBackingKept ck.en.t out.en.t := by
  have startHints := replay.hints
  have build : QuotBuild rows ck ck ([]) :=
    ⟨phys, Layered.Check.TermsPrefix.refl _, rfl, by simp [TermsBackingKept], by simp⟩
  rw [Twin.Body.Kernel.quotient.check_quotient_type.eq_body] at run
  frame_term term_node_flat_src, TermReplayOK.node_src, build.sort eq
  frame_term term_node_flat_src, TermReplayOK.node_src, build.sort eq
  frame_local
  frame_local
  frame_local
  refine runLift run ?_
  intro argPair argPairAt run
  frame_bind argPairAt
  frame_local
  frame_lift
  frame_term term_constant_flat_src, TermReplayOK.constant_src, build.constant quotBound eq
  refine runLift run ?_
  intro qArgs qArgsMade run
  frame_term terms_apps_flat_src, TermReplayOK.apps_src, build.apps (by qmem) eq
  refine runLift run ?_
  intro isType _ run
  refine runPair run ?_
  intro stage expected cursor build_run run
  have checkLegal := quotientSourceRest legal build_run
  suffices staged : ∃ roots, QuotBuild rows ck stage roots ∧
      EvalTransferWF stage.en ∧ RecordedModeOK stage.en by
    obtain ⟨roots, built, stageWF, stageReady⟩ := staged
    have stagePhys : EnginePhysOK rows stage.en := built.phys
    have legal := checkLegal
    refine runStep run ?_
    intro same cursor check run
    have legal := quotientSourceRest legal check
    by_cases matching : same = true
    · replace run := (body_dite_pos matching).symm.trans run
      refine runPair run ?_
      intro verdict checked cursor infer finish
      have returned := (body_lift_ok finish).1
      have outEq : out = checked := by
        cases verdict <;> cases Result.ok_injective returned <;> rfl
      subst outEq
      obtain ⟨used, -, usedLegal, exactRun⟩ := eval_to_consumed _ legal infer
      obtain ⟨⟨termsPhys, termsPrefix, environment, -, names⟩, -⟩ :=
        checker_infer_sort_phys_run (rows := rows) stageWF stagePhys.terms usedLegal exactRun
      have stageHints : HintBasesUnpacked stage.en.t.scope.hints := built.backing.hintBasesUnpacked startHints
      have backing := (checker_infer_sort_term_frame_run checkerBackingFrame stageWF
        (Rec.HasRecMode.ofRecordedModeOK stageReady).weaken stageHints usedLegal exactRun).backing
      exact ⟨⟨termsPhys, names stagePhys.names⟩, built.pref.trans termsPrefix, environment.trans built.env,
        built.backing.trans backing⟩
    · replace run := (body_dite_neg matching).symm.trans run
      obtain ⟨finish, -⟩ := body_lift_ok run
      obtain ⟨value, -, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok finish
      cases (Prod.mk.inj (Result.ok_injective finish)).2
      exact ⟨stagePhys, built.pref, built.env, built.backing⟩
  by_cases typeKind : isType = true
  · replace build_run := (body_dite_pos typeKind).symm.trans build_run
    refine runLift build_run ?_
    intro slice made build_run
    have run := build_run
    frame_finish made
  replace build_run := (body_dite_neg typeKind).symm.trans build_run
  refine runLift build_run ?_
  intro isCtor _ build_run
  by_cases ctorKind : isCtor = true
  · replace build_run := (body_dite_pos ctorKind).symm.trans build_run
    refine runLift build_run ?_
    intro value made build_run
    have run := build_run
    frame_finish made
  replace build_run := (body_dite_neg ctorKind).symm.trans build_run
  refine runLift build_run ?_
  intro isLift liftAt run
  by_cases liftKind : isLift = true
  all_goals clear * - run liftKind wf ready legal argPairAt replay build mkBound eqBound liftAt

resume_proof quotientCheckTypeFrame := by
  have kindLift : kind = toStr "lift" := by
    simpa only [liftKind, decide_eq_true_eq] using (str_eq_ok liftAt).symm
  replace run := (body_dite_pos liftKind).symm.trans run
  frame_term term_node_flat_src, TermReplayOK.node_src, build.sort eq
  frame_local
  refine runLift run ?_
  intro value ftArgs run
  frame_bind ftArgs
  frame_local
  refine runLift run ?_
  intro rabArgs rabArgsAt run
  have rabArgsEq := Result.ok_injective (rabArgsAt.symm.trans argPairAt)
  subst rabArgs
  frame_term terms_apps_flat_src, TermReplayOK.apps_src, build.apps (by qmem) eq
  frame_local
  frame_term terms_app_flat_src, TermReplayOK.app_src, build.app eq
  frame_term terms_app_flat_src, TermReplayOK.app_src, build.app eq
  clear * - build ready replay wf legal run eqBound kindLift

resume_proof quotientCheckTypeFrame := by
  frame_lift
  frame_term term_constant_flat_src, TermReplayOK.constant_src, build.constant (eqBound kindLift) eq
  refine runLift run ?_
  intro value eqArgs run
  frame_term terms_apps_flat_src, TermReplayOK.apps_src, build.apps (by qmem) eq
  refine runLift run ?_
  intro value htArgs run
  frame_bind htArgs
  frame_local
  frame_local
  refine runLift run ?_
  intro value lastArgs run
  frame_finish lastArgs

finish_proof quotientCheckTypeFrame := by
  replace run := (body_dite_neg liftKind).symm.trans run
  frame_lift
  frame_lift
  frame_local
  refine runLift run ?_
  intro value btArgs run
  frame_bind btArgs
  frame_local
  frame_lift
  frame_term term_constant_flat_src, TermReplayOK.constant_src, build.constant mkBound eq
  refine runLift run ?_
  intro value ctorArgs run
  frame_term terms_apps_flat_src, TermReplayOK.apps_src, build.apps (by qmem) eq
  frame_term terms_app_flat_src, TermReplayOK.app_src, build.app eq
  refine runLift run ?_
  intro value haArgs run
  frame_bind haArgs
  frame_local
  frame_local
  frame_term terms_app_flat_src, TermReplayOK.app_src, build.app eq
  refine runLift run ?_
  intro value lastArgs run
  frame_finish lastArgs

/-- A fresh checker on the live context keeps the universes of its store. -/
theorem QuotientReplay.quotientCheckerNewUniverses {cfg : limits.Config} {ctx : synthetic.Context}
    {t : term.Terms} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {st : nbe.Store} {ck : check.Checker}
    (call : check.Checker.new cfg t ev ctx st params = .ok ck) :
    ck.en.s.u = st.u := by
  unfold check.Checker.new at call
  exact checker_with_safety_universes call

/-- A fresh checker on a represented input replays with the source token and is recorded and well formed. -/
private theorem quotientCheckerNewRun {cfg : limits.Config}
    {s : parse.Input} {rows : U32 → Option env.Decl} {params : alloc.vec.Vec U32}
    {st : nbe.Store} {ck : check.Checker} {owner : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepPhysFailed s rows)
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params).eval
      (Twin.Body.Kernel.check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params).entry q = .ok (ck, rest)) :
    ∃ src, check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params = .ok src ∧
      CheckerEqModToken ck src ∧ RecordedModeOK ck.en ∧ EvalTransferWF ck.en ∧
      ck.en.t = s.t ∧ ck.en.env = s.env := by
  obtain ⟨used, split, usedLegal, newRun⟩ := eval_to_consumed _ legal run
  have unpackedMap := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨src, built, token, ready, terms, environment⟩ := checker_new_sim
    (fun live fm packed => by
      change s.env.name_map.flat = some fm at packed
      rw [unpackedMap] at packed
      cases packed) usedLegal newRun
  have sourceU := quotientCheckerNewUniverses built
  have sameU : ck.en.s.u = src.en.s.u := by rw [token.1]
  have store := store_default_universes defaulted
  refine ⟨src, built, token, ready, ?_, terms, environment⟩
  exact EvalTransferWF.of_repPhysFailed terms environment phys
    ((sameU.trans sourceU).symm ▸ (Layered.Nbe.Physical.universes_default_wf store).mem)
    ((sameU.trans sourceU).symm ▸ Layered.Nbe.universes_default_uFlat store)

/-- The failed physical representation of a represented input with grown terms. -/
private theorem QuotTerms.phys {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {t : term.Terms}
    (hrep : Rep s k g ctr) (state : QuotTerms s t) : RepPhysFailed { s with t } g.rows :=
  RepPhysFailed.of_terms_backing hrep.2.2.1.core state.terms state.names state.pref state.backing

private theorem QuotTerms.level {s : parse.Input} {t out : term.Terms} {p l : U32}
    (state : QuotTerms s t) (bound : p.val < arenaLen s.env.names)
    (run : term.Terms.level t (.Param p) = .ok (l, out)) : QuotTerms s out := by
  obtain ⟨phys, names, pref, levelBound⟩ := terms_level_phys_frame state.terms state.names (u := .Param p) bound run
  exact state.advance phys names pref (terms_level_backing run).2

/-- The signature stage of the primitive check on the generated program: a fresh checker on the input's terms runs
`check_quotient_type`, and its terms return to the input. -/
noncomputable def QuotientReplay.quotientPrimitiveTailBody (cfg : limits.Config)
    (input : parse.Input) (d : env.Decl) (kind : Str) (quot mk u v : U32) (eq : Option U32) :
    Body pureSignature (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) :=
  (Body.lift (parse.views.Input.live_context input)).bind fun live =>
    ((Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
      Body.lift (.ok (input.t, replacement))).bind fun terms =>
        Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default.bind fun store =>
          (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 d.params)).bind fun params =>
            (Twin.Body.Kernel.check.Checker.new cfg terms.1 input.env live store params).bind fun ck =>
              (Body.lift (lift (core.option.Option.unwrap_or eq 0#u32))).bind fun eqKey =>
                (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eqKey u v).bind fun out =>
                  Body.lift do
                    let (t, released) ← out.2.into_parts
                    .ok (out.1, { input with t }))

/-- The signature stage of `quotient.check_primitive`. -/
noncomputable def QuotientReplay.quotientPrimitiveTail (cfg : limits.Config)
    (input : parse.Input) (d : env.Decl) (kind : Str) (quot mk u v : U32) (eq : Option U32) :
    Result (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) := do
  let live ← parse.views.Input.live_context input
  let (t, replacement) ← core.mem.take term.Terms.Insts.CoreDefaultDefault input.t
  let store ← nbe.Store.Insts.CoreDefaultDefault.default
  let params ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
  let ck ← check.Checker.new cfg t input.env live store params
  let eqKey ← lift (core.option.Option.unwrap_or eq 0#u32)
  let (r, checked) ← quotient.check_quotient_type ck d kind quot mk eqKey u v
  let (t, store) ← checked.into_parts
  .ok (r, { input with t })

/-- An accepting run of the primitive check's signature stage replays with the source token. -/
private theorem quotientPrimitiveTailAcceptedSrc {cfg : limits.Config}
    {input output : parse.Input} {d : env.Decl} {kind : Str} {quot mk u v : U32} {eq : Option U32}
    {rows : U32 → Option env.Decl} {owner : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepPhysFailed input rows) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientPrimitiveTailBody cfg input d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody cfg input d kind quot mk u v eq).entry q = .ok ((.Ok (), output), rest)) :
    quotientPrimitiveTail cfg input d kind quot mk u v eq = .ok (.Ok (), output) := by
  unfold quotientPrimitiveTailBody at run
  obtain ⟨live, liveAt, run⟩ := body_bind_lift_ok run
  rw [input_live_context] at liveAt
  cases Result.ok_injective liveAt
  unfold quotientPrimitiveTail
  rw [input_live_context, bind_ok]
  obtain ⟨terms, cursor, takeTerms, run⟩ := body_bind_ok run
  obtain ⟨value, cursor, makeTerms, takeTerms⟩ := body_bind_ok takeTerms
  have termSource := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
  have legal := quotientSourceRest legal makeTerms
  have legal := quotientSourceRest legal takeTerms
  have termsEq := Result.ok_injective (body_lift_ok takeTerms).1
  subst terms
  simp only [core.mem.take, termSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨store, cursor, makeStore, run⟩ := body_bind_ok run
  have storeSource := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
  have legal := quotientSourceRest legal makeStore
  rw [storeSource, bind_ok]
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  rw [cloned, bind_ok]
  obtain ⟨ck, cursor, opened, run⟩ := body_bind_ok run
  have legal' := quotientSourceRest legal opened
  obtain ⟨ck₀, ck₀At, token, ready, wf, ckTerms, ckEnv⟩ := quotientCheckerNewRun phys storeSource legal opened
  obtain ⟨eqKey, optionAt, run⟩ := body_bind_lift_ok run
  rw [ck₀At, bind_ok, optionAt, bind_ok]
  obtain ⟨⟨status, checked⟩, cursor, check, run⟩ := body_bind_ok run
  obtain ⟨finish, -⟩ := body_lift_ok run
  unfold Kernel.check.Checker.into_parts nbe.Engine.into_parts at finish
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  rw [checkerEqModToken_eq_withToken token]
  obtain ⟨out₀, typeAt, related⟩ := quotientCheckTypeAcceptedSrc ck₀.en.budget.cancel wf ready legal' check
  rw [typeAt, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, Kernel.check.Checker.into_parts, nbe.Engine.into_parts, bind_ok]
  rw [congrArg nbe.Engine.t related.1]

/-- Every returning run of the primitive check's signature stage, cancellation included, grows only the terms of
its input and keeps their physical invariants. -/
private theorem quotientPrimitiveTailFrame {cfg : limits.Config}
    {s output : parse.Input} {t : term.Terms} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk u v : U32} {eq : Option U32} {r : QuotVerdict}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (state : QuotTerms s t)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientPrimitiveTailBody cfg { s with t } d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody cfg { s with t } d kind quot mk u v eq).entry q = .ok ((r, output), rest)) :
    output = { s with t := output.t } ∧ QuotTerms s output.t := by
  have phys := state.phys hrep
  unfold quotientPrimitiveTailBody at run
  obtain ⟨live, liveAt, run⟩ := body_bind_lift_ok run
  rw [input_live_context] at liveAt
  cases Result.ok_injective liveAt
  obtain ⟨terms, cursor, takeTerms, run⟩ := body_bind_ok run
  obtain ⟨value, cursor, makeTerms, takeTerms⟩ := body_bind_ok takeTerms
  have legal := quotientSourceRest legal makeTerms
  have legal := quotientSourceRest legal takeTerms
  have termsEq := Result.ok_injective (body_lift_ok takeTerms).1
  subst terms
  obtain ⟨store, cursor, makeStore, run⟩ := body_bind_ok run
  have storeSource := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
  have legal := quotientSourceRest legal makeStore
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, cursor, opened, run⟩ := body_bind_ok run
  have legal' := quotientSourceRest legal opened
  obtain ⟨ck₀, ck₀At, token, ready, wf, ckTermsAt, ckEnvAt⟩ := quotientCheckerNewRun phys storeSource legal opened
  have ckTerms : ck.en.t = t := ckTermsAt
  have ckEnv : ck.en.env = s.env := ckEnvAt
  have paramsAt : ∀ p ∈ params.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact paramsBound
  obtain ⟨srcPhys, srcTerms, srcEnv⟩ := quotientCheckerNew phys.terms phys.termNames phys.envRows phys.envNames phys.keys
    storeSource paramsAt ck₀At
  have ckPhys : EnginePhysOK g.rows ck.en := srcPhys.of_eqModToken token.1
  obtain ⟨eqKey, optionAt, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨status, checked⟩, cursor, check, run⟩ := body_bind_ok run
  obtain ⟨finish, -⟩ := body_lift_ok run
  unfold Kernel.check.Checker.into_parts nbe.Engine.into_parts at finish
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  have replay : TermReplayOK ck.en.t := ckTerms ▸ TermReplayOK.fromPhys phys
  have eqIn : kind = toStr "lift" → eqKey.val < arenaLen ck.en.env.names := by
    intro isLift
    rw [ckEnv]
    cases eq with
    | none =>
      have zero : eqKey = 0#u32 := (Result.ok_injective optionAt).symm
      exact zero ▸ quotientNameBound phys.keys (.root phys.keys.tables.2.2.2.1)
    | some e =>
      have same : eqKey = e := (Result.ok_injective optionAt).symm
      exact same ▸ eqBound e rfl
  obtain ⟨checkedPhys, pref, keptEnv, backing⟩ := quotientCheckTypeFrame wf ready ckPhys replay
    (ckEnv ▸ quotBound) (ckEnv ▸ mkBound) eqIn legal' check
  refine ⟨rfl, state.advance checkedPhys.terms.terms ?_ (ckTerms ▸ pref) (ckTerms ▸ backing)⟩
  have named := checkedPhys.names.tNames
  rwa [keptEnv, ckEnv] at named

/-- The equality check of the primitive stage keeps the grown terms of a represented input physical. -/
private theorem quotientEqTerms {cfg : limits.Config} {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {t : term.Terms}
    {key eu formerKey ctorKey : U32} {former ctor : env.Decl}
    {params : alloc.vec.Vec U32} {st : nbe.Store} {ck checked : check.Checker} {status : QuotVerdict}
    (hrep : Rep s k g ctr) (state : QuotTerms s t) (eqBound : key.val < arenaLen s.env.names)
    (levelBound : eu.val < arenaLen t.u.levels)
    (formerRead : env.Environment.get s.env formerKey = .ok (.Ok former))
    (ctorRead : env.Environment.get s.env ctorKey = .ok (.Ok ctor))
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (cloned : alloc.vec.CloneVec.clone core.clone.CloneU32 former.params = .ok params)
    (opened : check.Checker.new cfg t s.env (liveContext s.views.current_opaque) st params = .ok ck)
    (call : quotient.check_eq ck key eu former ctor = .ok (status, checked)) :
    QuotTerms s checked.en.t := by
  have phys := state.phys hrep
  have formerAt := (env_get_rows phys.envRows _ _).mp formerRead
  have ctorAt := (env_get_rows phys.envRows _ _).mp ctorRead
  have paramsAt : ∀ p ∈ params.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact (phys.envNames _ _ formerAt).2.1
  obtain ⟨pre, termsAtIn, envAtIn⟩ :=
    quotientCheckerNew phys.terms phys.termNames phys.envRows phys.envNames phys.keys defaulted paramsAt opened
  have termsAt : ck.en.t = t := termsAtIn
  have envAt : ck.en.env = s.env := envAtIn
  have ctorBound := (phys.envHandles _ _ ctorAt).1
  obtain ⟨rawFormer, denFormer⟩ := phys.terms.store.terms.decodes _ (phys.envHandles _ _ formerAt).1
  obtain ⟨rawCtor, denCtor⟩ := phys.terms.store.terms.decodes _ ctorBound
  obtain ⟨post, pref, keptEnv, backing, meaning⟩ :=
    quotientEqPhysical pre (envAt.symm ▸ eqBound) (termsAt.symm ▸ ctorBound)
      (termsAt.symm ▸ levelBound) (termsAt.symm ▸ denFormer) (termsAt.symm ▸ denCtor) call
  have named := post.names.tNames
  rw [keptEnv, envAt] at named
  exact state.advance post.terms.terms named (termsAt ▸ pref) (termsAt ▸ backing)

/-- A returning run of the primitive check either agrees with the source or reached its signature stage, whose
result the source then returns. -/
private def QuotPrimReach (cfg : limits.Config) (owner : Option InputId) (s : parse.Input) (d : env.Decl) (kind : Str) (quot mk : U32)
    (eq : Option U32) (r : QuotVerdict) (out : parse.Input) (y : Result (QuotVerdict × parse.Input)) : Prop :=
  y = .ok (r, out) ∨
  ∃ (t : term.Terms) (u v : U32) (q' rest' : Cursor pureSignature),
    QuotTerms s t ∧ AllReplies (LegalReply pureClosures owner) q' ∧
    (quotientPrimitiveTailBody cfg { s with t } d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody cfg { s with t } d kind quot mk u v eq).entry q' = .ok ((r, out), rest') ∧
    ∀ r' out', quotientPrimitiveTail cfg { s with t } d kind quot mk u v eq = .ok (r', out') → y = .ok (r', out')

private theorem QuotPrimReach.bind {cfg : limits.Config} {α : Type} {owner : Option InputId} {s : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32} {r : QuotVerdict} {out : parse.Input}
    {x : Result α} {f : α → Result (QuotVerdict × parse.Input)} {a : α} {P : Prop}
    (head : x = .ok a ∧ P) (tail : P → QuotPrimReach cfg owner s d kind quot mk eq r out (f a)) :
    QuotPrimReach cfg owner s d kind quot mk eq r out (Aeneas.Std.bind x f) := by
  rw [head.1, bind_ok]
  exact tail head.2

private abbrev EqGate := (term.Terms × Option U32) ⊕ (QuotVerdict × parse.Input)

private def rejectEqKind (input : parse.Input) : Result EqGate := do
  let e ← core.convert.IntoFrom.into
    error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
    (toStr "quotient package requires the primitive Eq inductive")
  .ok (.inr (.Err e, input))

private def EqGatePost (s : parse.Input) (eq : Option U32) : EqGate → Prop
  | .inl (t, chosen) => QuotTerms s t ∧ chosen = eq
  | .inr _ => True

private theorem rejectEqKind_run (input : parse.Input) {q rest : Cursor pureSignature}
    {gate : EqGate} {s : parse.Input} {eq : Option U32}
    (run : (Body.lift (σ := pureSignature) (rejectEqKind input)).eval
      (Body.lift (rejectEqKind input)).entry q = .ok (gate, rest)) :
    rejectEqKind input = .ok gate ∧
      EqGatePost s eq gate := by
  have result := (body_lift_ok run).1
  refine ⟨result, ?_⟩
  unfold rejectEqKind at result
  obtain ⟨_, _, result⟩ := Leap.Refinement.Fixpoint.bind_eq_ok result
  cases Result.ok_injective result
  exact True.intro

local macro "quotient_gate_return " run:term : tactic => `(tactic| (
  have returned := (body_lift_ok $run).1
  refine ⟨returned, ?_⟩
  first
   | (obtain ⟨value, step, returned⟩ := Leap.Refinement.Fixpoint.bind_eq_ok returned
      cases Result.ok_injective returned <;> trivial)
   | (cases Result.ok_injective returned <;> trivial)
))

set_option hygiene false in
local macro "quotient_gate_guard " test:term : tactic => `(tactic| (
  by_cases refused : $test
  · rw [ite_eq_left refused]
    have refusedRun := (body_dite_pos refused).symm.trans eqRun
    quotient_gate_return refusedRun
  rw [ite_eq_right refused]
  replace eqRun := (body_dite_neg refused).symm.trans eqRun
))

/- A returning run of the primitive check on a represented input replays its universe arity, prerequisite and
equality stages with the source, up to the signature stage. -/
start_proof quotientPrimitiveReach {cfg : limits.Config}
    {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32} {r : QuotVerdict}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).entry q = .ok ((r, out), rest)) :
    QuotPrimReach cfg owner s d kind quot mk eq r out (quotient.check_primitive cfg s d kind quot mk eq) := by
  have phys := hrep.2.2.1.core
  have declsNone := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
  have declsFlat : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro fm flat
    change s.env.decls.flat = some fm at flat
    rw [declsNone] at flat
    cases flat
  rw [Twin.Body.Kernel.quotient.check_primitive.eq_body] at run
  unfold quotient.check_primitive
  refine runLift run ?_
  intro isLift liftAt run
  rw [liftAt, bind_ok]
  refine runLift run ?_
  intro count countAt run
  rw [countAt, bind_ok]
  by_cases wrongCount : (d.params.len != count) = true
  · replace run := (body_dite_pos wrongCount).symm.trans run
    rw [ite_eq_left wrongCount]
    exact .inl (body_lift_ok run).1
  rw [ite_eq_right wrongCount]
  replace run := (body_dite_neg wrongCount).symm.trans run
  refine runLift run ?_
  intro p param run
  rw [param, bind_ok]
  have start := QuotTerms.start phys.terms phys.termNames
  refine runPair run ?_
  intro u t cursor firstLevel run
  obtain ⟨firstAt, -⟩ := TermReplayOK.level_src (TermReplayOK.fromPhys phys) legal firstLevel
  rw [firstAt, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := quotientSourceRest legal firstLevel
  have firstState := start.level (paramsBound p (List.mem_of_getElem? (Layered.Check.ModuleCodec.vector_index_at param))) firstAt
  refine runPair run ?_
  intro t₁ v cursor secondLevel run
  have nextLegal := quotientSourceRest legal secondLevel
  refine QuotPrimReach.bind (a := (t₁, v)) (P := QuotTerms s t₁) ?_ ?_
  · by_cases two : count = 2#usize
    · rw [ite_eq_left two]
      replace secondLevel := (body_dite_pos two).symm.trans secondLevel
      refine runLift secondLevel ?_
      intro p₂ param₂ secondLevel
      rw [param₂, bind_ok]
      refine runPair secondLevel ?_
      intro idx t₂ cursor second finish
      obtain ⟨secondAt, -⟩ := TermReplayOK.level_src (TermReplayOK.fromPhys (firstState.phys hrep)) legal second
      rw [secondAt, bind_ok]
      have returned := (body_lift_ok finish).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
      exact ⟨rfl, firstState.level (paramsBound p₂ (List.mem_of_getElem? (Layered.Check.ModuleCodec.vector_index_at param₂))) secondAt⟩
    · rw [ite_eq_right two]
      replace secondLevel := (body_dite_neg two).symm.trans secondLevel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok secondLevel).1)
      exact ⟨rfl, firstState⟩
  intro staged
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := nextLegal
  refine runLift run ?_
  intro isMember classify run
  rw [classify, bind_ok]
  refine runStep run ?_
  intro gate cursor familyRun run
  have later := quotientSourceRest legal familyRun
  refine QuotPrimReach.bind (a := gate) (P := True) ?_ ?_
  · by_cases check : isMember = true
    · rw [ite_eq_left check]
      replace familyRun := (body_dite_pos check).symm.trans familyRun
      refine runStep familyRun ?_
      intro found cursor read finish
      have source := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
      rw [source, bind_ok]
      exact ⟨(body_lift_ok finish).1, trivial⟩
    · rw [ite_eq_right check]
      exact ⟨(body_lift_ok ((body_dite_neg check).symm.trans familyRun)).1, trivial⟩
  intro _
  cases gate
  case inr => exact .inl (body_lift_ok run).1
  rename_i proceed
  cases proceed
  have legal := later
  refine runLift run ?_
  intro value liftAgain run
  cases Result.ok_injective (liftAgain.symm.trans liftAt)
  simp only [bind_ok]
  refine runLift run ?_
  intro needsCtor classify run
  rw [classify, bind_ok]
  refine runStep run ?_
  intro gate cursor ctorRun run
  have later := quotientSourceRest legal ctorRun
  refine QuotPrimReach.bind (a := gate) (P := True) ?_ ?_
  · by_cases check : needsCtor = true
    · rw [ite_eq_left check]
      replace ctorRun := (body_dite_pos check).symm.trans ctorRun
      refine runStep ctorRun ?_
      intro found cursor read finish
      have source := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
      rw [source, bind_ok]
      exact ⟨(body_lift_ok finish).1, trivial⟩
    · rw [ite_eq_right check]
      exact ⟨(body_lift_ok ((body_dite_neg check).symm.trans ctorRun)).1, trivial⟩
  intro _
  cases gate
  case inr => exact .inl (body_lift_ok run).1
  rename_i proceed
  cases proceed
  have legal := later
  refine runStep run ?_
  intro gate cursor eqRun run
  have later := quotientSourceRest legal eqRun
  clear * - hrep eqBound staged phys declsFlat legal later run eqRun

resume_proof quotientPrimitiveReach := by
  refine QuotPrimReach.bind (a := gate)
    (P := EqGatePost s eq gate) ?_ ?_
  rotate_left
  · intro post
    cases gate with
    | inr refused => exact .inl (body_lift_ok run).1
    | inl passed =>
      obtain ⟨t₂, resolved⟩ := passed
      obtain ⟨state, chosen⟩ := post
      subst resolved
      exact .inr ⟨t₂, u, v, _, _, state, later, run, fun verdict output h => h⟩
  clear * - hrep eqBound staged phys declsFlat legal eqRun

resume_proof quotientPrimitiveReach := by
  cases eq
  case none =>
    have returned := (body_lift_ok eqRun).1
    cases Result.ok_injective returned
    exact ⟨rfl, staged, rfl⟩
  rename_i eqKey
  dsimp only
  refine runStep eqRun ?_
  intro found cursor read eqRun
  have formerAt := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
  have legal := quotientSourceRest legal read
  rw [formerAt, bind_ok]
  cases found
  case Err =>
    have returned := (body_lift_ok eqRun).1
    cases Result.ok_injective returned
    exact ⟨rfl, trivial⟩
  rename_i info
  clear * - formerAt hrep eqBound staged phys declsFlat legal eqRun

resume_proof quotientPrimitiveReach := by
  rcases info with ⟨eqName, eqParams, eqTy, familyKind, eqUnsafe, eqPartial, eqIdentity⟩
  cases familyKind
  case Axiom | Definition | Opaque | Constructor | Recursor | Quot =>
    exact rejectEqKind_run { s with t := t₁ } eqRun
  rename_i params fields ctors _ _ nested all _ _

finish_proof quotientPrimitiveReach := by
  dsimp only at eqRun ⊢
  by_cases paramsAt : params.val = 2
  · replace eqRun := (body_dite_pos paramsAt).symm.trans eqRun
    simp only [paramsAt]
    by_cases fieldsAt : fields.val = 1
    · replace eqRun := (body_dite_pos fieldsAt).symm.trans eqRun
      simp only [fieldsAt]
      refine runLift eqRun ?_
      intro value sliceAt eqRun
      rw [sliceAt, bind_ok]
      refine runLift eqRun ?_
      intro different membersAt eqRun
      rw [membersAt, bind_ok]
      quotient_gate_guard (different = true)
      quotient_gate_guard ((nested != 0#usize) = true)
      quotient_gate_guard ((eqParams.len != 1#usize) = true)
      quotient_gate_guard ((ctors.len != 1#usize) = true)
      refine runLift eqRun ?_
      intro value ctorAt eqRun
      rw [ctorAt, bind_ok]
      refine runStep eqRun ?_
      intro ctorRead cursor read eqRun
      have ctorAt := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
      have legal := quotientSourceRest legal read
      rw [ctorAt, bind_ok]
      cases ctorRead with
      | Err err => quotient_gate_return eqRun
      | Ok ctor =>
        refine runLift eqRun ?_
        intro pair shapeAt eqRun
        obtain ⟨shapeRow, shape⟩ := pair
        dsimp only
        rw [shapeAt, bind_ok]
        cases shape with
        | false => quotient_gate_return eqRun
        | true =>
          have actual : shapeRow = ctor := by
            clear * - shapeAt
            unwind shapeAt
            all_goals first | (cases Result.ok_injective shapeAt; rfl) | cases Result.ok_injective shapeAt
          subst shapeRow
          simp only [Aeneas.Std.uncurry_apply_pair] at eqRun ⊢
          quotient_gate_guard (eqUnsafe = true)
          quotient_gate_guard (eqPartial = true)
          quotient_gate_guard (ctor.unsafe_ = true)
          quotient_gate_guard (ctor.partial = true)
          refine runLift eqRun ?_
          intro p param eqRun
          rw [param, bind_ok]
          refine runPair eqRun ?_
          intro eu t₂ cursor level eqRun
          obtain ⟨levelAt, -⟩ := TermReplayOK.level_src (TermReplayOK.fromPhys (staged.phys hrep))
            legal level
          have legal := quotientSourceRest legal level
          rw [levelAt, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          have foundRow := (env_get_rows phys.envRows _ _).mp formerAt
          have bounded := (phys.envNames _ _ foundRow).2.1 p
            (List.mem_of_getElem? (Layered.Check.ModuleCodec.vector_index_at param))
          have levelState := staged.level bounded levelAt
          have levelBound := (terms_level_phys_frame (u := .Param p) staged.terms
            staged.names bounded levelAt).2.2.2
          refine runLift eqRun ?_
          intro live liveAt eqRun
          rw [liveAt, bind_ok]
          rw [input_live_context] at liveAt
          cases Result.ok_injective liveAt
          refine runStep eqRun ?_
          intro taken cursor takeRun eqRun
          refine runStep takeRun ?_
          intro replacement cursor makeTerms takeRun
          have termsAt := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
          have legal := quotientSourceRest (quotientSourceRest legal makeTerms) takeRun
          have takenAt := Result.ok_injective (body_lift_ok takeRun).1
          subst taken
          simp only [core.mem.take, termsAt, bind_ok, Aeneas.Std.uncurry_apply_pair]
          refine runStep eqRun ?_
          intro store cursor makeStore eqRun
          have storeAt := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
          have legal := quotientSourceRest legal makeStore
          rw [storeAt, bind_ok]
          refine runLift eqRun ?_
          intro params cloned eqRun
          rw [cloned, bind_ok]
          refine runStep eqRun ?_
          intro ck cursor opened eqRun
          have legal' := quotientSourceRest legal opened
          obtain ⟨src, openedAt, tok, mode, wf, -, -⟩ :=
            quotientCheckerNewRun (s := { s with t := t₂ }) (levelState.phys hrep) storeAt legal opened
          rw [openedAt, bind_ok, checkerEqModToken_eq_withToken tok]
          refine runPair eqRun ?_
          intro status checked cursor eqCheck eqRun
          have checkedAt := quotientCheckEqSrc src.en.budget.cancel wf mode legal' eqCheck
          rw [checkedAt, bind_ok]
          have source := checkedAt
          rw [← checkerEqModToken_eq_withToken tok] at source
          have after := quotientEqTerms hrep levelState (eqBound eqKey rfl) levelBound formerAt
            ctorAt storeAt cloned openedAt source
          have returned := (body_lift_ok eqRun).1
          cases status <;>
            simp only [Kernel.check.Checker.into_parts, nbe.Engine.into_parts,
              Aeneas.Std.uncurry_apply_pair, bind_ok] at returned ⊢
          all_goals cases Result.ok_injective returned
          · exact ⟨rfl, after, rfl⟩
          · exact ⟨rfl, trivial⟩
    · replace eqRun := (body_dite_neg fieldsAt).symm.trans eqRun
      split <;> first | contradiction | quotient_gate_return eqRun
  · replace eqRun := (body_dite_neg paramsAt).symm.trans eqRun
    split <;> first | contradiction | quotient_gate_return eqRun

/-- The run of the primitive check on a represented input satisfies the conclusion of the source simulation: an
accepting or refusing run that the source replays applies `quotient_check_primitive_sim`, and a run whose signature
stage refuses, cancellation included, keeps the input represented with grown terms. -/
private theorem quotientPrimitiveRun {cfg : limits.Config} {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {sig : Model.Signature} {qk : Model.QuotKind} {quotNm mkNm : Model.Name} {r : QuotVerdict}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hsig : DenotesSig s d sig)
    (hdH : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).entry q = .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    (r = .Ok () →
      Rep s' k g ctr ∧
      sig.params.length = Model.quotArity qk ∧
      (∀ e eqNm, eq = some e → DenotesName s e eqNm →
        Model.HasCanonicalEqAt eqNm (Model.logical k.entries) ∧
        sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params) ∧
      (kind ≠ toStr "type" → ∃ q, g.rows quot = some q ∧ q.kind = .Quot "type" ∧
        q.unsafe_ = false ∧ q.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ q, g.rows mk = some q ∧ q.kind = .Quot "ctor" ∧
        q.unsafe_ = false ∧ q.«partial» = false)) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  have keys := hrep.2.2.1.core.keys
  have replayed : quotient.check_primitive cfg s d kind quot mk eq = .ok (r, s') ∨
      (∃ err, r = .Err err) ∧ s' = { s with t := s'.t } ∧ QuotTerms s s'.t := by
    rcases quotientPrimitiveReach hrep hdH.2.2.1 heq legal run with direct |
      ⟨t, u, v, q', rest', state, legal', tail, compose⟩
    · exact .inl direct
    · cases r with
      | Ok settledDecls =>
        cases settledDecls
        exact .inl (compose _ _ (quotientPrimitiveTailAcceptedSrc (state.phys hrep) legal' tail))
      | Err err =>
        exact .inr ⟨⟨err, rfl⟩, quotientPrimitiveTailFrame hrep state (quotientNameBound keys hquot)
          (quotientNameBound keys hmk) heq hdH.2.2.1 legal' tail⟩
  rcases replayed with source | ⟨⟨err, refusal⟩, shape, state⟩
  · obtain ⟨grow, envEq, settledDecls, refused⟩ :=
      quotient_check_primitive_sim hrep hinv hsig hdH hquot hmk heq hkind source
    refine ⟨grow, envEq, fun acceptedOk => ?_, refused⟩
    obtain ⟨rep', arity, canon⟩ := settledDecls acceptedOk
    subst acceptedOk
    obtain ⟨family, ctor⟩ := quotient_primitive_prerequisites hrep.2.2.1.core.envRows source
    exact ⟨rep', arity, canon, family, ctor⟩
  · subst refusal
    obtain ⟨grow, rep'⟩ := state.rep hrep
    rw [shape]
    refine ⟨grow, rfl, ?_, fun err refusal => quotientFailCore grow rep'⟩
    intro settledDecls
    cases settledDecls

/-- The `Limits::declaring()` read and the primitive check it configures, run at a fixed cursor, as a function of
the check's arguments. -/
private noncomputable def quotientPrimitiveAt (q : Cursor pureSignature)
    (s : parse.Input) (d : env.Decl) (kind : Str) (quot mk : U32) (eq : Option U32) :
    Result (QuotVerdict × parse.Input) :=
  let b := (Body.read (σ := pureSignature) .limitsDeclaring ()).bind fun l =>
    Twin.Body.Kernel.quotient.check_primitive l.config s d kind quot mk eq
  Aeneas.Std.bind (b.eval b.entry q) fun p => .ok p.1

private theorem quotientPrimitiveAt_sound {owner : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q) :
    QuotientPrimitiveSound (quotientPrimitiveAt q) := by
  intro s s' k g ctr d kind quot mk eq sig qk quotNm mkNm r hrep hinv hsig hdH hquot hmk heq hkind call
  unfold quotientPrimitiveAt at call
  obtain ⟨⟨⟨verdict, output⟩, rest⟩, run, returned⟩ := bind_eq_ok call
  cases Result.ok_injective returned
  obtain ⟨lim, mid, limRun, primRun⟩ := body_bind_ok run
  obtain ⟨_, cut⟩ := body_read_ok limRun
  rw [cut] at legal
  exact quotientPrimitiveRun hrep hinv hsig hdH hquot hmk heq hkind (allReplies_suffix (u := [_]) legal) primRun

private theorem nameBasesOK_of_phys {s : parse.Input} {rows : U32 → Option env.Decl}
    (phys : RepPhysFailed s rows) : NameBasesOK s.env := by
  have internNone := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have mapNone := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨phys.keys.tables.1.base, phys.keys.tables.2.1.base, ?_, ?_⟩
  · intro fm flat
    rw [internNone] at flat
    cases flat
  · intro fm flat
    rw [mapNone] at flat
    cases flat

/-- A prerequisite of a non-root input interns its name and keeps everything else. -/
private theorem quotient_prerequisite_src {owner : Option InputId} {s : parse.Input} {text : Str}
    {q rest : Cursor pureSignature} {key : U32} {out : parse.Input}
    (backing : NameBasesOK s.env) (root : s.root = false)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.prerequisite s text).eval
      (Twin.Body.Kernel.quotient.prerequisite s text).entry q = .ok ((key, out), rest)) :
    quotient.prerequisite s text = .ok (key, out) := by
  rw [Twin.Body.Kernel.quotient.prerequisite.eq_body] at run
  unfold quotient.prerequisite
  obtain ⟨⟨named, ev⟩, cursor, nameRun, run⟩ := body_bind_ok run
  rw [(env.Environment.name_src backing.1 backing.2.1 backing.2.2.1 backing.2.2.2 legal nameRun).1, bind_ok]
  obtain ⟨isRoot, rootAt, run⟩ := body_bind_lift_ok run
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [rootAt, bind_ok]
  have notRoot : isRoot = false := by
    have same : (Result.ok s.root : Result Bool) = Result.ok isRoot := rootAt
    exact (Result.ok_injective same).symm.trans root
  subst notRoot
  exact (body_lift_ok ((body_dite_neg Bool.false_ne_true).symm.trans run)).1

/-- An input outside a module view has no view closures to read. -/
private theorem idleClosures {s : parse.Input} (idle : s.views.current = none) :
    ∀ current, s.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures :=
  fun _ found => by rw [idle] at found; cases found

/-- Transfer a dependency visibility check. -/
theorem quotient_visibility_src {owner : Option InputId} {s : parse.Input} {n : U32}
    {q rest : Cursor pureSignature} {out : QuotVerdict}
    (names : ArenaWF s.env.names)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.views.Input.check_dependency_visibility s n).eval
      (Twin.Body.Kernel.parse.views.Input.check_dependency_visibility s n).entry q = .ok (out, rest)) :
    parse.views.Input.check_dependency_visibility s n = .ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.check_dependency_visibility.eq_body] at run
  unfold parse.views.Input.check_dependency_visibility
  obtain ⟨visible, cursor, visibleRun, run⟩ := body_bind_ok run
  rw [parse.views.ModuleViews.visible_src closures legal visibleRun, bind_ok]
  have legal := quotientSourceRest legal visibleRun
  by_cases shown : visible = true
  · rw [ite_eq_left shown]
    exact (body_lift_ok ((body_dite_pos shown).symm.trans run)).1
  · rw [ite_eq_right shown]
    replace run := (body_dite_neg shown).symm.trans run
    obtain ⟨value, cursor, unknown, run⟩ := body_bind_ok run
    rw [env.Environment.unknown_constant_src names legal unknown, bind_ok]
    exact (body_lift_ok run).1

theorem quotient_first_constructor_src {owner : Option InputId} {s : parse.Input} {n : U32}
    {q rest : Cursor pureSignature} {out : Option U32}
    (decls : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (names : ArenaWF s.env.names) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.first_constructor s n).eval
      (Twin.Body.Kernel.quotient.first_constructor s n).entry q = .ok (out, rest)) :
    quotient.first_constructor s n = .ok out := by
  rw [Twin.Body.Kernel.quotient.first_constructor.eq_body] at run
  unfold quotient.first_constructor
  obtain ⟨found, cursor, read, run⟩ := body_bind_ok run
  rw [env.Environment.get_src decls names legal read, bind_ok]
  exact (body_lift_ok run).1

/-- Transfer builtin validation of a quotient row: no quotient row reaches a computing reserved check. -/
theorem builtins.validate_quot_src {ev : env.Environment} {t : term.Terms} {ctx : synthetic.Context}
    {d : env.Decl} {tag : String} {owner : Option InputId} {q rest : Cursor pureSignature}
    {out : QuotVerdict × term.Terms}
    (kindEq : d.kind = .Quot tag) (wf : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx d).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx d).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx d = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨names, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = names := Result.ok_injective getNames
  subst names
  rw [getNames, bind_ok]
  obtain ⟨index, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨value, mid, inspect, run⟩ := body_bind_ok run
  erw [Leap.Host.Accessors.arena_index_transfer .ArcStr wf.base legal inspect, bind_ok]
  obtain ⟨value, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨value, quotRun, run⟩ := body_bind_lift_ok run
  rw [quotRun, bind_ok]
  obtain ⟨value, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  cases route with
  | inr refused => exact (body_lift_ok run).1
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : d.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      exact (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : d.partial = true
    · rw [ite_eq_left partialFlag]
      exact (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none => exact (body_lift_ok run).1
    | some shape =>
      obtain ⟨arity, kind⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (d.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        exact (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, midStep, before, run⟩ := body_bind_ok run
      rw [kindEq] at before ⊢
      cases kind <;> dsimp only at before ⊢
      all_goals rw [(body_lift_ok before).1, bind_ok]
      all_goals cases step
      all_goals try exact (body_lift_ok run).1
      all_goals
        have impossible := (body_lift_ok before).1
        unwind impossible
        cases Result.ok_injective impossible

theorem quotient_name_cell_src {a : verified_arena.Arena (alloc.sync.Arc Str)} {i : Usize}
    {owner : Option InputId} {q rest : Cursor pureSignature} {v : alloc.sync.Arc Str}
    (base : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a.base)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9
        a i).eval
      (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9
        a i).entry q = .ok (v, rest)) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i = .ok v := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body] at run
  exact Leap.Host.Accessors.arena_get_transfer .ArcStr base legal run

private theorem quotientDeclBind {α : Type} {L : Cursor pureSignature → Prop} {x : Result α}
    {F : Cursor pureSignature → (parse.Input → U32 → Str → U32 → Result QuotVerdict) → α →
      Result (QuotVerdict × parse.Input)} {a : α}
    {b : QuotVerdict × parse.Input} {P : Prop}
    (head : x = .ok a ∧ P) (tail : P → ∃ c v, L c ∧ F c v a = .ok b) :
    ∃ c v, L c ∧ Aeneas.Std.bind x (F c v) = .ok b := by
  obtain ⟨c, v, legal, run⟩ := tail head.2
  exact ⟨c, v, legal, by rw [head.1, bind_ok]; exact run⟩

private theorem quotientPrimitiveAt_of {lim : limits.Limits} {q mid rest : Cursor pureSignature} {s out : parse.Input}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32} {r : QuotVerdict}
    (read : (Body.read (σ := pureSignature) .limitsDeclaring ()).eval
      (Body.read (σ := pureSignature) .limitsDeclaring ()).entry q = .ok (lim, mid))
    (run : (Twin.Body.Kernel.quotient.check_primitive lim.config s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive lim.config s d kind quot mk eq).entry mid = .ok ((r, out), rest)) :
    quotientPrimitiveAt q s d kind quot mk eq = .ok (r, out) := by
  unfold quotientPrimitiveAt
  dsimp only
  rw [(Body.bind_eval_ok_iff _ _).2 (by rw [bindCore, read, bind_ok]; exact run), bind_ok]

/-- The membership check run at a fixed cursor. -/
private noncomputable def quotientMemberAt (q : Cursor pureSignature) (s : parse.Input) (quot : U32) (kind : Str)
    (display : U32) : Result QuotVerdict :=
  Aeneas.Std.bind ((Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).eval
    (Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).entry q) fun p => .ok p.1

private theorem quotient_insert_src {s out : parse.Input} {d : env.Decl}
    {r : QuotVerdict} {owner : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (noFlat : s.env.decls.flat = none) (nameMapFlat : s.env.name_map.flat = none)
    (idle : s.views.current = none)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl s d).eval
      (Twin.Body.Kernel.parse.Input.insert_decl s d).entry q = .ok ((r, out), rest)) :
    s.insert_decl d = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl.eq_body] at run
  rw [parse.Input.insert_decl.eq_def]
  obtain ⟨arc, lifted, run⟩ := body_bind_lift_ok run
  rw [lifted, bind_ok]
  exact parse.Input.insert_decl_arc_src names
    (fun fm hf => by change s.env.name_map.flat = some fm at hf; rw [nameMapFlat] at hf; cases hf)
    (fun fm hf => by change s.env.decls.flat = some fm at hf; rw [noFlat] at hf; cases hf)
    (fun _ hc => by rw [idle] at hc; cases hc) legal run

private theorem quotientMemberAt_of {q rest : Cursor pureSignature} {s : parse.Input} {quot display : U32}
    {kind : Str} {r : QuotVerdict}
    (run : (Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).eval
      (Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).entry q = .ok (r, rest)) :
    quotientMemberAt q s quot kind display = .ok r := by
  unfold quotientMemberAt
  rw [run, bind_ok]

/-- Every returning run of the primitive check's signature stage changes only the terms of its input. -/
private theorem quotientPrimitiveTailShape {cfg : limits.Config} {input output : parse.Input} {d : env.Decl} {kind : Str}
    {quot mk u v : U32} {eq : Option U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (run : (quotientPrimitiveTailBody cfg input d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody cfg input d kind quot mk u v eq).entry q = .ok ((r, output), rest)) :
    output = { input with t := output.t } := by
  unfold quotientPrimitiveTailBody at run
  obtain ⟨live, liveAt, run⟩ := body_bind_lift_ok run
  rw [input_live_context] at liveAt
  cases Result.ok_injective liveAt
  obtain ⟨terms, takenCursor, takeTerms, run⟩ := body_bind_ok run
  obtain ⟨store, storeCursor, makeStore, run⟩ := body_bind_ok run
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, openedCursor, opened, run⟩ := body_bind_ok run
  obtain ⟨eqKey, optionAt, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨status, checked⟩, checkedCursor, check, run⟩ := body_bind_ok run
  obtain ⟨finish, -⟩ := body_lift_ok run
  unfold Kernel.check.Checker.into_parts nbe.Engine.into_parts at finish
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at finish
  obtain ⟨verdictEq, outputEq⟩ := Prod.mk.inj (Result.ok_injective finish)
  rw [← outputEq]

/-- A returning run of the primitive check changes only the terms of its input. -/
private theorem quotientPrimitiveShape {cfg : limits.Config} {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).entry q = .ok ((r, out), rest)) :
    out = { s with t := out.t } := by
  rcases quotientPrimitiveReach hrep paramsBound eqBound legal run with direct |
    ⟨t, u, v, q', rest', -, -, tail, -⟩
  · exact Layered.Check.quotient_primitive_frame direct
  · have shaped := quotientPrimitiveTailShape tail
    exact shaped

set_option hygiene false in
local macro "declare_return" : tactic => `(tactic| (
  exact ⟨q, fun _ _ _ _ => .ok (.Ok ()), legalStart, (body_lift_ok run).1⟩
))

/- A returning run of `quotient::declare` on a represented input agrees with `quotientDeclareWith` at the primitive
check run on the run's cursor and the membership verdict of the run. -/
start_proof quotientDeclareReplay {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {r : QuotVerdict} {owner : Option InputId} {q rest : Cursor pureSignature}
    {sig : Model.Signature} {tag : String}
    (hrep : Rep s k g ctr) (hsig : DenotesSig s d sig) (kindEq : d.kind = .Quot tag)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.declare s d kind).eval
      (Twin.Body.Kernel.quotient.declare s d kind).entry q = .ok ((r, s'), rest)) :
    ∃ (qP : Cursor pureSignature) (member : parse.Input → U32 → Str → U32 → Result QuotVerdict),
      AllReplies (LegalReply pureClosures owner) qP ∧
      quotientDeclareWith (quotientPrimitiveAt qP) member s d kind = .ok (r, s') := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  have root : s.root = false := views.root
  have legalStart := legal
  rw [Twin.Body.Kernel.quotient.declare.eq_body] at run
  unfold quotientDeclareWith
  refine runStep run ?_
  intro closed cursor closedRun run
  have closedAt := parse.Input.check_closed_src phys.keys.tables.1 phys.terms.store.terms.store.packed legal closedRun
  simp only [closedAt, bind_ok]
  have legal₁ := quotientSourceRest legal closedRun
  cases closed
  case Err => declare_return
  rename_i closedOk
  refine runLift run ?_
  intro named namedAt run
  simp only [namedAt, bind_ok]
  cases named
  case Err => declare_return
  rename_i display
  refine runLift run ?_
  intro isRoot rootAt run
  have notRoot : isRoot = false := by
    have same : (Result.ok s.root : Result Bool) = Result.ok isRoot := rootAt
    exact (Result.ok_injective same).symm.trans root
  subst notRoot
  simp only [rootAt, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  refine runPair run ?_
  intro input₁ shown cursor displayRun run
  obtain ⟨displayEq, -⟩ := body_lift_ok ((body_dite_neg Bool.false_ne_true).symm.trans displayRun)
  obtain ⟨inputEq, shownEq⟩ := Prod.mk.inj (Result.ok_injective displayEq).symm
  subst input₁ shown
  have legal := quotientSourceRest legal₁ displayRun
  refine runLift run ?_
  intro names namesAt run
  have namesEq : names = s.env.names := (Result.ok_injective namesAt).symm
  subst namesEq
  simp only [env.Environment.impl.names, bind_ok]
  refine runLift run ?_
  intro index indexAt run
  dsimp only at indexAt
  simp only [indexAt, bind_ok]
  refine runStep run ?_
  intro cell cursor cellRun run
  have cellAt : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names index = .ok cell :=
    quotient_name_cell_src phys.keys.tables.1.base legal cellRun
  simp only [cellAt, bind_ok]
  have legal := quotientSourceRest legal cellRun
  refine runLift run ?_
  intro spelled spelledAt run
  simp only [spelledAt, bind_ok]
  refine runLift run ?_
  intro mismatch mismatchAt run
  simp only [mismatchAt, bind_ok]
  by_cases wrongName : mismatch = true
  · replace run := (body_dite_pos wrongName).symm.trans run
    simp only [wrongName, ↓reduceIte]
    declare_return
  replace run := (body_dite_neg wrongName).symm.trans run
  simp only [wrongName, Bool.false_eq_true, ↓reduceIte]
  refine runLift run ?_
  intro isType typeAt run
  simp only [typeAt, bind_ok]
  refine runPair run ?_
  intro input₂ quot cursor quotRun run
  have legal₂ := quotientSourceRest legal quotRun
  refine quotientDeclBind (a := (input₂, quot))
    (P := Rep input₂ k g ctr ∧ ArenasExtend s input₂ ∧ input₂ = { s with env := input₂.env }) ?_ ?_
  · by_cases typeKind : isType = true
    · simp only [typeKind, ↓reduceIte]
      obtain ⟨same, -⟩ := body_lift_ok ((body_dite_pos typeKind).symm.trans quotRun)
      obtain ⟨inputEq, quotEq⟩ := Prod.mk.inj (Result.ok_injective same).symm
      subst input₂ quot
      exact ⟨rfl, hrep, ArenasExtend.refl _, rfl⟩
    · simp only [typeKind, Bool.false_eq_true, ↓reduceIte]
      replace quotRun := (body_dite_neg typeKind).symm.trans quotRun
      refine runPair quotRun ?_
      intro quot₁ input₃ cursor prereqRun finish
      have prereqAt := quotient_prerequisite_src (nameBasesOK_of_phys phys) root legal prereqRun
      obtain ⟨same, -⟩ := body_lift_ok finish
      obtain ⟨inputEq, quotEq⟩ := Prod.mk.inj (Result.ok_injective same).symm
      subst input₂ quot
      simp only [prereqAt, bind_ok]
      obtain ⟨ev, named, rfl⟩ := quotient_prerequisite_nonroot root prereqAt
      obtain ⟨grow, rep, -⟩ := quotient_plain_name hrep (text := "Quot")
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl named
      exact ⟨rfl, rep, grow, rfl⟩
  rintro ⟨rep₂, grow₂, -⟩
  refine runPair run ?_
  intro mk input₃ cursor mkRun run
  have mkAt := quotient_prerequisite_src (nameBasesOK_of_phys rep₂.2.2.1.core)
    rep₂.2.2.2.2.1.views.root legal₂ mkRun
  simp only [mkAt, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have legal₃ := quotientSourceRest legal₂ mkRun
  obtain ⟨ev₃, named₃, rfl⟩ := quotient_prerequisite_nonroot rep₂.2.2.2.2.1.views.root mkAt
  obtain ⟨grow₃, rep₃, -⟩ := quotient_mk_name rep₂ named₃
  clear * - hsig kindEq grow₂ grow₃ rep₃ run legal₃ legalStart

finish_proof quotientDeclareReplay := by
  refine runLift run ?_
  intro notType notTypeAt run
  simp only [notTypeAt, bind_ok]
  refine runStep run ?_
  intro gate₁ cursor gate₁Run run
  have legal₄ := quotientSourceRest legal₃ gate₁Run
  refine quotientDeclBind (a := gate₁) (P := ∀ x, gate₁ = .inl x → x = { input₂ with env := ev₃ }) ?_ ?_
  · by_cases other : notType = true
    · simp only [other, ↓reduceIte]
      replace gate₁Run := (body_dite_pos other).symm.trans gate₁Run
      refine runStep gate₁Run ?_
      intro visible cursor visRun finish
      simp only [quotient_visibility_src rep₃.2.2.1.core.keys.tables.1
        (idleClosures rep₃.2.2.2.2.1.views.current) legal₃ visRun,
        bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases visible <;> cases Result.ok_injective returned
      rfl
    · simp only [other, Bool.false_eq_true, ↓reduceIte]
      have returned := (body_lift_ok ((body_dite_neg other).symm.trans gate₁Run)).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases Result.ok_injective returned
      rfl
  intro passed₁
  cases gate₁ with
  | inr refused => declare_return
  | inl input₄ =>
  have same₄ := passed₁ input₄ rfl
  subst same₄
  refine runLift run ?_
  intro isLift liftAt run
  simp only [liftAt, bind_ok]
  refine runLift run ?_
  intro needsMk needsMkAt run
  simp only [needsMkAt, bind_ok]
  refine runStep run ?_
  intro gate₂ cursor gate₂Run run
  have legal₅ := quotientSourceRest legal₄ gate₂Run
  refine quotientDeclBind (a := gate₂) (P := True) ?_ ?_
  · by_cases eliminator : needsMk = true
    · simp only [eliminator, ↓reduceIte]
      replace gate₂Run := (body_dite_pos eliminator).symm.trans gate₂Run
      refine runStep gate₂Run ?_
      intro visible cursor visRun finish
      simp only [quotient_visibility_src rep₃.2.2.1.core.keys.tables.1
        (idleClosures rep₃.2.2.2.2.1.views.current) legal₄ visRun,
        bind_ok]
      exact ⟨(body_lift_ok finish).1, trivial⟩
    · simp only [eliminator, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(body_lift_ok ((body_dite_neg eliminator).symm.trans gate₂Run)).1, trivial⟩
  intro _
  cases gate₂ with
  | inr refused => declare_return
  | inl passed₂ =>
  cases passed₂
  refine runPair run ?_
  intro eq input₅ cursor eqRun run
  have eqAt := quotient_prerequisite_src (nameBasesOK_of_phys rep₃.2.2.1.core)
    rep₃.2.2.2.2.1.views.root legal₅ eqRun
  simp only [eqAt, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have legal₆ := quotientSourceRest legal₅ eqRun
  obtain ⟨ev₅, named₅, rfl⟩ := quotient_prerequisite_nonroot rep₃.2.2.2.2.1.views.root eqAt
  obtain ⟨grow₅, rep₅, eqDen⟩ := quotient_plain_name rep₃ (text := "Eq")
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl named₅
  have names₅ := rep₅.2.2.1.core.keys.tables.1
  have idle₅ := rep₅.2.2.2.2.1.views.current
  refine runStep run ?_
  intro eqVisible cursor eqVisRun run
  simp only [quotient_visibility_src names₅ (idleClosures idle₅) legal₆ eqVisRun, bind_ok]
  have legal₇ := quotientSourceRest legal₆ eqVisRun
  cases eqVisible with
  | Err err => declare_return
  | Ok eqShown =>
  have declsNone := rep₅.2.2.1.core.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
  have decls₅ : ∀ fm, (alloc.sync.Arc.deref ev₅.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro fm flat
    change ev₅.decls.flat = some fm at flat
    rw [show ev₅.decls.flat = none from declsNone] at flat
    cases flat
  refine runStep run ?_
  intro ctor cursor ctorRun run
  simp only [quotient_first_constructor_src decls₅ names₅ legal₇ ctorRun, bind_ok]
  have legal₈ := quotientSourceRest legal₇ ctorRun
  refine runStep run ?_
  intro gate₃ cursor₅ gate₃Run run
  have legal₉ := quotientSourceRest legal₈ gate₃Run
  refine quotientDeclBind (a := gate₃) (P := True) ?_ ?_
  · cases ctor with
    | none => exact ⟨(body_lift_ok gate₃Run).1, trivial⟩
    | some first =>
      refine runStep gate₃Run ?_
      intro visible cursor visRun finish
      simp only [quotient_visibility_src names₅ (idleClosures idle₅) legal₈ visRun, bind_ok]
      exact ⟨(body_lift_ok finish).1, trivial⟩
  intro _
  cases gate₃ with
  | inr refused => declare_return
  | inl passed₃ =>
  cases passed₃
  refine runStep run ?_
  intro lim cursorL limRun run
  have legalL : AllReplies (LegalReply pureClosures owner) cursorL := by
    obtain ⟨_, cut⟩ := body_read_ok limRun
    rw [cut] at legal₉
    exact allReplies_suffix (u := [_]) legal₉
  refine runPair run ?_
  intro checked input₆ cursor₆ primRun run
  have legal₁₀ := quotientSourceRest legalL primRun
  refine ⟨cursor₅, ?_⟩
  simp only [quotientPrimitiveAt_of limRun primRun, bind_ok]
  cases checked with
  | Err err => exact ⟨fun _ _ _ _ => .ok (.Ok ()), legal₉, (body_lift_ok run).1⟩
  | Ok primOk =>
  have grow₅' : ArenasExtend s { { input₂ with env := ev₃ } with env := ev₅ } := (grow₂.trans grow₃).trans grow₅
  have keys₅ := rep₅.2.2.1.core.keys
  have sig₅ := hsig.mono grow₅'
  have shape₆ := quotientPrimitiveShape rep₅
    (fun p member => by
      obtain ⟨nm, -, den⟩ := List.Forall₂.mem_left sig₅.2.1 member
      exact quotientNameBound keys₅ den)
    (fun key chosen => by
      cases Option.some.inj chosen
      exact quotientNameBound keys₅ eqDen) legalL primRun
  generalize terms₆ : input₆.t = t₆ at shape₆
  subst shape₆
  refine runLift run ?_
  intro notType₂ notType₂At run
  have sameTest : notType₂ = notType := Result.ok_injective (notType₂At.symm.trans notTypeAt)
  rw [sameTest] at run
  refine ⟨fun _ _ _ _ =>
      quotientMemberAt cursor₆ { { { input₂ with env := ev₃ } with env := ev₅ } with t := t₆ } quot kind d.name,
    legal₉, ?_⟩
  refine runStep run ?_
  intro gate₄ cursor gate₄Run run
  have legal₁₁ := quotientSourceRest legal₁₀ gate₄Run
  refine Layered.Check.bind_ok_step (a := gate₄)
    (P := fun step => ∀ x, step = .inl x → x = { { { input₂ with env := ev₃ } with env := ev₅ } with t := t₆ }) ?_ ?_
  · by_cases member : notType = true
    · simp only [member, ↓reduceIte]
      replace gate₄Run := (body_dite_pos member).symm.trans gate₄Run
      refine runLift gate₄Run ?_
      intro rule ruleAt gate₄Run
      have ruleOn : rule = true := (Result.ok_injective ruleAt).symm
      subst ruleOn
      simp only [ruleAt, bind_ok, ↓reduceIte]
      replace gate₄Run := (body_dite_pos rfl).symm.trans gate₄Run
      refine runStep gate₄Run ?_
      intro verdict cursor memberRun finish
      simp only [quotientMemberAt_of memberRun, bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases verdict <;> cases Result.ok_injective returned
      rfl
    · simp only [member, Bool.false_eq_true, ↓reduceIte]
      have returned := (body_lift_ok ((body_dite_neg member).symm.trans gate₄Run)).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases Result.ok_injective returned
      rfl
  intro passed₄
  cases gate₄ with
  | inr refused => exact (body_lift_ok run).1
  | inl input₇ =>
  have same₇ := passed₄ input₇ rfl
  subst same₇
  refine runLift run ?_
  intro live liveAt run
  dsimp only
  erw [liveAt, bind_ok]
  refine runPair run ?_
  intro validated t₇ cursor validateRun run
  have legal₁₂ := quotientSourceRest legal₁₁ validateRun
  simp only [builtins.validate_quot_src kindEq rep₅.2.2.1.core.keys.tables.1 legal₁₁ validateRun, bind_ok]
  cases validated with
  | Err err => exact (body_lift_ok run).1
  | Ok validOk =>
  have unpacked₅ := rep₅.2.2.1.core.unpacked
  exact quotient_insert_src rep₅.2.2.1.core.keys.tables.1
    unpacked₅.2.2.2.2.2.2.2.2.2.2.2.2.2 unpacked₅.2.2.2.2.2.2.2.2.2.2.2.1 rep₅.2.2.2.2.1.views.current
    legal₁₂ run

private theorem quotient_kind_tags {qk : declaration.QuotientKind} {spelling : Str} {tag : String}
    (spelled : declaration.QuotientKind.as_str qk = .ok spelling)
    (converted : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag) :
    tag = (match quotKindOfRaw qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind") ∧
    strToUTF8? spelling = some (match quotKindOfRaw qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind") := by
  have strings := quotientWireStrings
  cases qk <;> cases Result.ok_injective spelled
  all_goals
    change StdModel.stringOfStr (toStr _) = .ok tag at converted
    rw [stringOfStr_toStr (lit_fits _ (by decide)) converted]
  · exact ⟨rfl, strings.1⟩
  · exact ⟨rfl, strings.2.1⟩
  · exact ⟨rfl, strings.2.2.1⟩
  · exact ⟨rfl, strings.2.2.2⟩

end QuotientRun

/-- The quotient arm of `declare_inner` on the generated run. The run of
`quotient::declare` agrees with `quotientDeclareWith` at the primitive check run on its own cursor
(`quotientDeclareReplay`), which satisfies `QuotientPrimitiveSound` on every verdict, cancellation of the closing sort
inference included (`quotientPrimitiveAt_sound`). `quotient_declare_sim` gives the entry and its marks, and
`finish_package` closes it (`finish_package_frame`). -/
theorem declare_quotient_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {sig : declaration.Signature} {qk : declaration.QuotientKind}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hid : declaration.identical.Input.identical_redeclaration s (.Quotient sig qk) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Quotient sig qk)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Quotient sig qk) result s' := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, mid, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  have phys := hrep.2.2.1.core
  have wf := phys.terms.store.terms.store
  obtain ⟨pre, hPre⟩ := body_prefix _ _ duplicate
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := allReplies_suffix (hPre ▸ hq)
  obtain ⟨spelling, spelled, run⟩ := body_bind_lift_ok run
  obtain ⟨tag, converted, run⟩ := body_bind_lift_ok run
  obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
  have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
    wf.wide_masks.base wf.free_bounds.base legalMid lower
  cases lowered with
  | Err err =>
    obtain ⟨eq, consumed⟩ := body_lift_ok afterLower
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    exact ⟨ArenasExtend.refl _, (fun bad => nomatch bad), fun err refusal => IndFailCore.of_rep hrep⟩
  | Ok row =>
    obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
      into_decl_denotes phys sourceLower
    obtain ⟨⟨res, s₁⟩, q₂, declareRun, finishRun⟩ := body_bind_ok afterLower
    obtain ⟨consumedPrefix, hLower⟩ := body_prefix _ _ lower
    have legal₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (hLower ▸ legalMid)
    obtain ⟨qP, member, legalP, replayed⟩ := quotientDeclareReplay hrep rowSig kindEq legal₁ declareRun
    have tags := quotient_kind_tags spelled converted
    have sim : ArenasExtend s s₁ ∧
        (res = .Ok () →
          signature.name = Model.quotName (quotKindOfRaw qk) ∧
          ∃ sp rs g',
            sp ⊆ Model.spelledNames ∧
            Model.RowsOf k.entries (.quotient signature (quotKindOfRaw qk)) rs ∧
            Model.Checks sp k.entries (.quotient signature (quotKindOfRaw qk)) rs ∧
            g'.marks = g.marks ∧
            Rep s₁ { k with entries := k.entries ++ [⟨.quotient signature (quotKindOfRaw qk), rs, true, sp⟩] } g'
              ctr) ∧
        (∀ err, res = .Err err → IndFailCore s k g ctr s₁) := by
      cases qk
      all_goals
        obtain ⟨tagEq, spellingText⟩ := tags
        exact quotient_declare_sim hrep hinv hstdQuot rowSig nodup (by rw [kindEq, tagEq]; rfl)
          ⟨unsafeEq, partialEq⟩ spellingText identityEq (quotientPrimitiveAt_sound legalP) replayed
    have fin : parse.Input.finish_package s₁ res = Result.ok (result, s') := (body_lift_ok finishRun).1
    obtain ⟨sameResult, okShape, -, -, -, -, -, failKeep, -⟩ :=
      finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) fin
    subst sameResult
    cases result with
    | Err err =>
      have core := failKeep (sim.2.2 err rfl)
      exact ⟨core.2.1, (fun bad => nomatch bad), fun e he => by cases he; exact core⟩
    | Ok settledDecls =>
      cases settledDecls
      obtain ⟨canonical, sp, rs, g', spelledSub, rowsOf, checks, marks, rep⟩ := sim.2.1 rfl
      have grow' : ArenasExtend s s' := by
        rw [okShape rfl]
        exact sim.1
      refine ⟨grow', fun settledDecls => ⟨.quotient signature (quotKindOfRaw qk), _, g', ⟨rawSig, rfl⟩, ?_, ?_, marks,
        (finish_package_frame (s₀ := s) fin).2.2.2.2.2.2.2.2 rep⟩, fun err bad => nomatch bad⟩
      · intro named kind same
        cases same
        exact canonical
      · exact .declareNow hrep.2.1 trivial spelledSub rowsOf checks (fun np types same safe => nomatch same)

end Layered.Stateful
