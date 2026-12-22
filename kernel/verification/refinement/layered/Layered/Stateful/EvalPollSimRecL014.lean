import Layered.Stateful.EvalPollSimRecMutualBase
import Layered.Stateful.EvalPollSimL014
import Layered.Stateful.EvalPollSimSolver
import LeapRefinement.Host.Twin.Reads.L014_0
import LeapRefinement.Host.ReadsCores
import Lean

/-!
# Evaluator frames on returning runs

The members of `L014_0` preserve the `TEUCFrame` on any legal cursor. The recorded
specialization also tracks `HasRecMode` at the caller's strictness, which a recursive probe
can weaken. Both inductions use the same traversal of the generated bodies.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Mutual Layered.Stateful.EvalPollSim.L014
open Model.ProofParts
open Layered.Stateful.EvalPollSim.Rec

namespace Layered.Stateful.EvalPollSim.RecL014

/-! ### 1. Additional `rec_mode` registrations & small helper lemmas -/

theorem nbe.Engine.view.rec_mode (nv₀ : nbe.Native) (wn₀ : Option U32) (ab₀ : Bool) (pr₀ : Option U32)
    {en : nbe.Engine} {vw : nbe.View} (_ : RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ en)
    (_ : nbe.Engine.view en = Result.ok vw) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ vw := trivial

theorem term.Terms.Insts.CoreOpsDerefDerefStorage.deref.rec_mode
    (nv₀ : nbe.Native) (wn₀ : Option U32) (ab₀ : Bool) (pr₀ : Option U32)
    {t : term.Terms} {st : scope_backend.Storage}
    (_ : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok st) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ st := trivial

theorem false_eq_true_elim {P : Prop} (h : false = true) : P := by cases h

theorem mem_take_bool_snd {b b2 b3 : Bool}
    (h : core.mem.take Bool.Insts.CoreDefaultDefault b = Result.ok (b2, b3)) :
    b3 = false := by
  unfold core.mem.take at h
  simp only [core.default.DefaultBool.default, bind_ok] at h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

theorem native_eq_onDemand_false_of_recorded {nv : nbe.Native} {b : Bool}
    (hnv : nv = nbe.Native.Recorded)
    (h : nbe.Native.Insts.CoreCmpPartialEqNative.eq nv nbe.Native.OnDemand = Result.ok b) :
    b = false := by
  subst hnv
  simp only [nbe.Native.Insts.CoreCmpPartialEqNative.eq, nbe.Native.read_discriminant,
    Result.ok.injEq] at h
  rw [← h]
  have hne : (1#isize) ≠ (2#isize) := by
    intro heq
    have hv := congrArg Aeneas.Std.IScalar.val heq
    simp at hv
  simp [hne]

theorem hasRecMode_of_fields {strict : Bool} {en : nbe.Engine}
    (hn : en.native = .Recorded) (hw : en.wanted = none)
    (hsp : strict = true → en.aborted = false ∧ en.probe = none) :
    HasRecMode strict en :=
  ⟨hn, hw, hsp⟩

theorem hasRecMode_of_fields_uncond {strict : Bool} {en : nbe.Engine}
    (hn : en.native = .Recorded) (hw : en.wanted = none)
    (ha : en.aborted = false) (hp : en.probe = none) :
    HasRecMode strict en :=
  ⟨hn, hw, fun _ => ⟨ha, hp⟩⟩

theorem hasRecMode_native {strict : Bool} {en : nbe.Engine} (h : HasRecMode strict en) :
    en.native = .Recorded := h.1

theorem hasRecMode_wanted {strict : Bool} {en : nbe.Engine} (h : HasRecMode strict en) :
    en.wanted = none := h.2.1

theorem hasRecMode_aborted {en : nbe.Engine} (h : HasRecMode true en) :
    en.aborted = false := (h.2.2 rfl).1

theorem hasRecMode_probe {en : nbe.Engine} (h : HasRecMode true en) :
    en.probe = none := (h.2.2 rfl).2

theorem hasRecMode_strict_imp {strict : Bool} {en : nbe.Engine} (h : HasRecMode strict en) :
    strict = true → en.aborted = false ∧ en.probe = none := h.2.2

theorem hasRecMode_with_probe_eq {strict : Bool} {en : nbe.Engine} {o : Option U32}
    (h : HasRecMode strict en) (ho : o = en.probe) :
    HasRecMode strict { en with probe := o } := by
  subst ho; exact h

/-! ### 2. `L014OutTEUC`, `L014InRec`, `L014OutRec`, and `L014RecSpec` -/

/-- High-priority `RecOutStrict` instance for `probe_spines_loop`'s flattened `.inr`
38-tuple: preserves `native = .Recorded ∧ wanted = none ∧ aborted = false` across both the
intermediate `Sum` bind inside `probe_spines_loop` and its return into `probe_spines`. -/
instance (priority := high) : RecOutStrict
    (core.result.Result Bool nbe.Fail × term.Terms × Slice scope_backend.PackedNode ×
     Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context ×
     nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) ×
     table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool ×
     nbe.Known × limits.Config × Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 ×
     limits.Budget × nbe.reduction.Admission × Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
     Bool × Option nbe.Failure × core.ops.range.Range Usize ×
     (core.ops.range.Range Usize → core.ops.range.Range Usize)) where
  holds := fun _ t =>
    let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nv, wn, _, _, _, _, _, _, _, _, _, _, _, _, _, ab, _, _, _) := t
    nv = .Recorded ∧ wn = none ∧ ab = false

open Lean Meta Elab Command Tactic

-- Generating concrete member dispatch tables for L014OutTEUC, L014InRec, L014OutRec.
run_cmd liftTermElabM do
  let memberIndex ← l014MemberIndex
  let outC := mkConst ``Out

  -- 1. `L014OutTEUC : term.Terms → env.Environment → synthetic.Context → (i : _) → Out i → Prop`
  let outTeucTy ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `i memberIndex fun i => do
      mkForallFVars #[t₀, env₀, ctx₀, i] (← mkArrow (mkApp outC i) (mkSort Level.zero))
  let outTeucVal ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ => do
      let m ← withLocalDeclD `i memberIndex fun i => do
        mkLambdaFVars #[i] (← mkArrow (mkApp outC i) (mkSort Level.zero))
      let tbl ← buildMemberTable m fun owner => do
        let kFin := mkConst (owner ++ `index)
        let outTy ← whnf (mkApp outC kFin)
        withLocalDeclD `w outTy fun w => do
          if owner == ``Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut ||
              owner == ``Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then
            let w2 ← mkAppM ``Prod.snd #[w]
            let w21 ← mkAppM ``Prod.fst #[w2]
            let w22 ← mkAppM ``Prod.snd #[w2]
            let w222 ← mkAppM ``Prod.snd #[w22]
            let w2222 ← mkAppM ``Prod.snd #[w222]
            let p ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, mkApp w2222 w21]
            mkLambdaFVars #[w] p
          else if owner == ``Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then
            let w2 ← mkAppM ``Prod.snd #[w]
            let w21 ← mkAppM ``Prod.fst #[w2]
            let w22 ← mkAppM ``Prod.snd #[w2]
            let p ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, mkApp w22 w21]
            mkLambdaFVars #[w] p
          else
            let p ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, w]
            mkLambdaFVars #[w] p
      mkLambdaFVars #[t₀, env₀, ctx₀] tbl
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.RecL014.L014OutTEUC
    levelParams := []
    type := outTeucTy
    value := outTeucVal
    hints := .regular 0
    safety := .safe
  })

run_cmd liftTermElabM do
  let memberIndex ← l014MemberIndex
  let inC := mkConst ``In
  -- 2. `L014InRec : Bool → (i : _) → In i → Prop`
  let inRecTy ←
    withLocalDeclD `strict (mkConst ``Bool) fun strict =>
    withLocalDeclD `i memberIndex fun i => do
      mkForallFVars #[strict, i] (← mkArrow (mkApp inC i) (mkSort Level.zero))
  let inRecVal ←
    withLocalDeclD `strict (mkConst ``Bool) fun strict => do
      let m ← withLocalDeclD `i memberIndex fun i => do
        mkLambdaFVars #[i] (← mkArrow (mkApp inC i) (mkSort Level.zero))
      let tbl ← buildMemberTable m fun owner => do
        let kFin := mkConst (owner ++ `index)
        let inTy ← whnf (mkApp inC kFin)
        withLocalDeclD `x inTy fun x => do
          let p ← mkAppM ``RecOutStrict.holds #[strict, x]
          mkLambdaFVars #[x] p
      mkLambdaFVars #[strict] tbl
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.RecL014.L014InRec
    levelParams := []
    type := inRecTy
    value := inRecVal
    hints := .regular 0
    safety := .safe
  })

run_cmd liftTermElabM do
  let memberIndex ← l014MemberIndex
  let outC := mkConst ``Out
  -- 3. `L014OutRec : Bool → (i : _) → Out i → Prop`
  let outRecTy ←
    withLocalDeclD `strict (mkConst ``Bool) fun strict =>
    withLocalDeclD `i memberIndex fun i => do
      mkForallFVars #[strict, i] (← mkArrow (mkApp outC i) (mkSort Level.zero))
  let outRecVal ←
    withLocalDeclD `strict (mkConst ``Bool) fun strict => do
      let m ← withLocalDeclD `i memberIndex fun i => do
        mkLambdaFVars #[i] (← mkArrow (mkApp outC i) (mkSort Level.zero))
      let tbl ← buildMemberTable m fun owner => do
        let kFin := mkConst (owner ++ `index)
        let outTy ← whnf (mkApp outC kFin)
        withLocalDeclD `w outTy fun w => do
          if owner == ``Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut ||
              owner == ``Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then
            let w2 ← mkAppM ``Prod.snd #[w]
            let w21 ← mkAppM ``Prod.fst #[w2]
            let w22 ← mkAppM ``Prod.snd #[w2]
            let w222 ← mkAppM ``Prod.snd #[w22]
            let w2222 ← mkAppM ``Prod.snd #[w222]
            let p ← mkAppM ``RecOutStrict.holds #[strict, mkApp w2222 w21]
            mkLambdaFVars #[w] p
          else if owner == ``Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then
            let w2 ← mkAppM ``Prod.snd #[w]
            let w21 ← mkAppM ``Prod.fst #[w2]
            let w22 ← mkAppM ``Prod.snd #[w2]
            let p ← mkAppM ``RecOutStrict.holds #[strict, mkApp w22 w21]
            mkLambdaFVars #[w] p
          else
            let p ← mkAppM ``RecOutStrict.holds #[strict, w]
            mkLambdaFVars #[w] p
      mkLambdaFVars #[strict] tbl
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.RecL014.L014OutRec
    levelParams := []
    type := outRecTy
    value := outRecVal
    hints := .regular 0
    safety := .safe
  })

/-- Unconditional `TEUCFrame` + `HasRecMode` mutual specification for all members of `L014_0`. -/
def L014RecSpec (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context)
    (i : _) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
  (AllReplies (LegalReply pureClosures own) q →
    L014InTEUC t₀ env₀ ctx₀ i x →
    ∀ strict, L014InRec strict i x →
      L014OutTEUC t₀ env₀ ctx₀ i w ∧ L014OutRec strict i w)

/-- The `TEUCFrame` specification of the members of `L014_0` in every native mode: `L014RecSpec` without the
recorded-mode clauses. The run consumes a prefix of its cursor, and on a legal cursor a member entered with the
`TEUCFrame` input facts returns with the `TEUCFrame` output facts. -/
def _root_.Layered.Stateful.EvalPollSim.ArbL014.L014TEUCSpec (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment) (ctx₀ : synthetic.Context)
    (i : _) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
  (AllReplies (LegalReply pureClosures own) q →
    L014InTEUC t₀ env₀ ctx₀ i x → L014OutTEUC t₀ env₀ ctx₀ i w)

/-! ### 3. `MBody` unconditional `TEUCFrame` + `HasRecMode` combinators -/

section RecComb

variable {I : Type} {InF OutF : I → Type}
  {cc : ∀ i, InF i → Core pureSignature (OutF i)}
  {own : Option InputId} {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}

theorem mbody_frame_bind {α β : Type}
    {b : MBody pureSignature I InF OutF α} {k : α → MBody pureSignature I InF OutF β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop} (frame : α → Prop)
    (hpre : ∀ i x q w mid, cc i x q = Result.ok (w, mid) → ∃ u, q = u ++ mid)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (b.bind k).evalWith cc (b.bind k).entry q = Result.ok (w, rest))
    (hb : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      frame a)
    (hk : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      AllReplies (LegalReply pureClosures own) mid →
      frame a →
      (k a).evalWith cc (k a).entry mid = Result.ok (w, rest) → P) : P := by
  obtain ⟨a, mid, hrun1, hrun2⟩ := MBody.evalWith_bind_ok run
  obtain ⟨u₁, hu₁⟩ := member_prefix hpre _ _ hrun1
  have hleg_mid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu₁ ▸ hleg)
  exact hk a mid hrun1 hleg_mid (hb a mid hrun1) hrun2

theorem mbody_rec_bind_lift {α β : Type} [TEUCFrame α] [RecOutStrict α]
    {m : Result α} {k : α → MBody pureSignature I InF OutF β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop} {strict : Bool}
    (run : ((MBody.lift m).bind k).evalWith cc ((MBody.lift m).bind k).entry q = Result.ok (w, rest))
    (hm : ∀ a, m = Result.ok a → TEUCFrame.holds t₀ env₀ ctx₀ a ∧ RecOutStrict.holds strict a)
    (hk : ∀ a, m = Result.ok a → TEUCFrame.holds t₀ env₀ ctx₀ a → RecOutStrict.holds strict a →
      (k a).evalWith cc (k a).entry q = Result.ok (w, rest) → P) : P := by
  obtain ⟨a, ha, hrun2⟩ := bind_lift_ok run
  obtain ⟨ht, hr⟩ := hm a ha
  exact hk a ha ht hr hrun2

theorem mbody_rec_bind_lift_skip {α β : Type}
    {m : Result α} {k : α → MBody pureSignature I InF OutF β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop}
    (run : ((MBody.lift m).bind k).evalWith cc ((MBody.lift m).bind k).entry q = Result.ok (w, rest))
    (hk : ∀ a, m = Result.ok a → (k a).evalWith cc (k a).entry q = Result.ok (w, rest) → P) : P := by
  obtain ⟨a, ha, hrun2⟩ := bind_lift_ok run
  exact hk a ha hrun2

theorem mbody_rec_bind_lift_ite {α β : Type} {c : Prop} [Decidable c]
    {tm em : Result α} {k : α → MBody pureSignature I InF OutF β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop}
    (run : ((MBody.lift (if c then tm else em)).bind k).evalWith cc
      ((MBody.lift (if c then tm else em)).bind k).entry q = Result.ok (w, rest))
    (ht : c → ((MBody.lift tm).bind k).evalWith cc ((MBody.lift tm).bind k).entry q = Result.ok (w, rest) → P)
    (he : ¬ c → ((MBody.lift em).bind k).evalWith cc ((MBody.lift em).bind k).entry q = Result.ok (w, rest) → P) : P := by
  by_cases hc : c
  · rw [ite_eq_left hc] at run; exact ht hc run
  · rw [ite_eq_right hc] at run; exact he hc run

theorem mbody_rec_bind_lift_dite {α β : Type} {c : Prop} [Decidable c]
    {tm : c → Result α} {em : ¬ c → Result α} {k : α → MBody pureSignature I InF OutF β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop}
    (run : ((MBody.lift (if hc : c then tm hc else em hc)).bind k).evalWith cc
      ((MBody.lift (if hc : c then tm hc else em hc)).bind k).entry q = Result.ok (w, rest))
    (ht : ∀ hc : c, ((MBody.lift (tm hc)).bind k).evalWith cc ((MBody.lift (tm hc)).bind k).entry q = Result.ok (w, rest) → P)
    (he : ∀ hc : ¬ c, ((MBody.lift (em hc)).bind k).evalWith cc ((MBody.lift (em hc)).bind k).entry q = Result.ok (w, rest) → P) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at run; exact ht hc run
  · rw [dite_eq_right hc] at run; exact he hc run

theorem mbody_rec_bind_ofBody {α β : Type} [TEUCFrame α] [RecOutStrict α]
    {b : Body pureSignature α} {k : α → MBody pureSignature I InF OutF β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop} {strict : Bool}
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : ((MBody.ofBody b).bind k).evalWith cc ((MBody.ofBody b).bind k).entry q = Result.ok (w, rest))
    (hb : ∀ a mid, b.eval b.entry q = Result.ok (a, mid) →
      TEUCFrame.holds t₀ env₀ ctx₀ a ∧ RecOutStrict.holds strict a)
    (hk : ∀ a mid, b.eval b.entry q = Result.ok (a, mid) →
      AllReplies (LegalReply pureClosures own) mid →
      TEUCFrame.holds t₀ env₀ ctx₀ a → RecOutStrict.holds strict a →
      (k a).evalWith cc (k a).entry mid = Result.ok (w, rest) → P) : P := by
  obtain ⟨a, mid, hrun1, hrun2⟩ := bind_body_ok run
  obtain ⟨u₁, hu₁⟩ := body_prefix _ _ hrun1
  have hleg_mid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu₁ ▸ hleg)
  obtain ⟨ht, hr⟩ := hb a mid hrun1
  exact hk a mid hrun1 hleg_mid ht hr hrun2

theorem mbody_rec_bind_call {j : _} {y : In j} {β : Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)}
    {k : Out j → MBody pureSignature _ In Out β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop} {strict : Bool}
    (hcc : ∀ i x q w mid, cc i x q = Result.ok (w, mid) → L014RecSpec own t₀ env₀ ctx₀ i x q w mid)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : ((MBody.call j y).bind k).evalWith cc ((MBody.call j y).bind k).entry q = Result.ok (w, rest))
    (hyT : L014InTEUC t₀ env₀ ctx₀ j y)
    (hyR : L014InRec strict j y)
    (hk : ∀ a mid, cc j y q = Result.ok (a, mid) →
      AllReplies (LegalReply pureClosures own) mid →
      L014OutTEUC t₀ env₀ ctx₀ j a → L014OutRec strict j a →
      (k a).evalWith cc (k a).entry mid = Result.ok (w, rest) → P) : P := by
  obtain ⟨a, mid, hcall, hrun2⟩ := bind_call_ok run
  have hspec := hcc j y q a mid hcall
  obtain ⟨u₁, hu₁⟩ := hspec.1
  have hleg_mid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu₁ ▸ hleg)
  obtain ⟨ht, hr⟩ := hspec.2 hleg hyT strict hyR
  exact hk a mid hcall hleg_mid ht hr hrun2

theorem mbody_rec_lift {α : Type} {m : Result α} {q rest : Cursor pureSignature} {w : α} {P : Prop}
    (run : (MBody.lift (I := I) (In := InF) (Out := OutF) m).evalWith cc
      (MBody.lift m).entry q = Result.ok (w, rest))
    (hm : m = Result.ok w → P) : P :=
  hm (MBody.evalWith_lift_ok run).1

theorem mbody_rec_ofBody {α : Type} {b : Body pureSignature α} {q rest : Cursor pureSignature}
    {w : α} {P : Prop}
    (run : (MBody.ofBody (I := I) (In := InF) (Out := OutF) b).evalWith cc
      (MBody.ofBody b).entry q = Result.ok (w, rest))
    (hb : b.eval b.entry q = Result.ok (w, rest) → P) : P :=
  hb (MBody.evalWith_ofBody_ok run)

theorem mbody_rec_call_gen {j : _} {y : In j} {P : Prop}
    {cc : ∀ i, In i → Core pureSignature (Out i)}
    {q rest : Cursor pureSignature} {w : Out j} {strict : Bool}
    (hcc : ∀ i x q w mid, cc i x q = Result.ok (w, mid) → L014RecSpec own t₀ env₀ ctx₀ i x q w mid)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (MBody.call j y).evalWith cc (MBody.call j y).entry q = Result.ok (w, rest))
    (hyT : L014InTEUC t₀ env₀ ctx₀ j y)
    (hyR : L014InRec strict j y)
    (hk : L014OutTEUC t₀ env₀ ctx₀ j w → L014OutRec strict j w → P) : P :=
  let h := (hcc j y q w rest (MBody.evalWith_call_ok run)).2 hleg hyT strict hyR
  hk h.1 h.2

theorem mbody_rec_ite {α : Type} {c : Prop} [Decidable c]
    {tb eb : MBody pureSignature I InF OutF α}
    {q rest : Cursor pureSignature} {w : α} {P : Prop}
    (run : (if c then tb else eb).evalWith cc (if c then tb else eb).entry q = Result.ok (w, rest))
    (ht : c → tb.evalWith cc tb.entry q = Result.ok (w, rest) → P)
    (he : ¬ c → eb.evalWith cc eb.entry q = Result.ok (w, rest) → P) : P := by
  by_cases hc : c
  · exact ht hc ((evalWith_dite_pos hc).symm.trans run)
  · exact he hc ((evalWith_dite_neg hc).symm.trans run)

theorem mbody_rec_dite {α : Type} {c : Prop} [Decidable c]
    {tb : c → MBody pureSignature I InF OutF α} {eb : ¬ c → MBody pureSignature I InF OutF α}
    {q rest : Cursor pureSignature} {w : α} {P : Prop}
    (run : (if hc : c then tb hc else eb hc).evalWith cc
      (if hc : c then tb hc else eb hc).entry q = Result.ok (w, rest))
    (ht : ∀ hc : c, (tb hc).evalWith cc (tb hc).entry q = Result.ok (w, rest) → P)
    (he : ∀ hc : ¬ c, (eb hc).evalWith cc (eb hc).entry q = Result.ok (w, rest) → P) : P := by
  by_cases hc : c
  · exact ht hc ((evalWith_dite_pos hc).symm.trans run)
  · exact he hc ((evalWith_dite_neg hc).symm.trans run)

theorem rec_strict_bind {α β : Type} [RecOutStrict α] [RecOutStrict β] {strict : Bool}
    {m : Result α} {k : α → Result β} {r : β}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hm : ∀ a, m = Result.ok a → RecOutStrict.holds strict a)
    (hk : ∀ a, m = Result.ok a → RecOutStrict.holds strict a → k a = Result.ok r →
      RecOutStrict.holds strict r) :
    RecOutStrict.holds strict r := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  exact hk a ha (hm a ha) hka

theorem rec_strict_bind_skip {α β : Type} [RecOutStrict β] {strict : Bool}
    {m : Result α} {k : α → Result β} {r : β}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hk : ∀ a, m = Result.ok a → k a = Result.ok r → RecOutStrict.holds strict r) :
    RecOutStrict.holds strict r := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  exact hk a ha hka

theorem rec_strict_ite {α : Type} [RecOutStrict α] {strict : Bool}
    {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = Result.ok r)
    (ht : c → t = Result.ok r → RecOutStrict.holds strict r)
    (he : ¬ c → e = Result.ok r → RecOutStrict.holds strict r) :
    RecOutStrict.holds strict r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc h
  · simp only [hc, ↓reduceIte] at h; exact he hc h

theorem rec_strict_dite {α : Type} [RecOutStrict α] {strict : Bool}
    {c : Prop} [Decidable c] {t : c → Result α} {e : ¬ c → Result α} {r : α}
    (h : (if hc : c then t hc else e hc) = Result.ok r)
    (ht : ∀ hc : c, t hc = Result.ok r → RecOutStrict.holds strict r)
    (he : ∀ hc : ¬ c, e hc = Result.ok r → RecOutStrict.holds strict r) :
    RecOutStrict.holds strict r := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h; exact ht hc h
  · simp only [hc, ↓reduceDIte] at h; exact he hc h

theorem rec_strict_ok {α : Type} [RecOutStrict α] {strict : Bool}
    {v r : α} (h : Result.ok v = Result.ok r)
    (hv : RecOutStrict.holds strict v) :
    RecOutStrict.holds strict r := by
  cases Result.ok_injective h; exact hv

theorem rec_strict_fail {α : Type} [RecOutStrict α] {strict : Bool}
    {err : Aeneas.Std.Error} {r : α} (h : Result.fail err = Result.ok r) :
    RecOutStrict.holds strict r :=
  absurd h (by simp)

theorem rec_strict_div {α : Type} [RecOutStrict α] {strict : Bool}
    {r : α} (h : Result.div = Result.ok r) :
    RecOutStrict.holds strict r :=
  absurd h (by simp)

theorem rec_strict_uncurry {α β γ : Type} [RecOutStrict γ] {strict : Bool}
    {f : α → β → Result γ} {p : α × β} {r : γ}
    (h : Aeneas.Std.uncurry f p = Result.ok r)
    (hk : f p.1 p.2 = Result.ok r → RecOutStrict.holds strict r) :
    RecOutStrict.holds strict r := by
  rw [uncurry_pair_eq] at h; exact hk h

end RecComb

private theorem allFalsePolls_of_reads_no_poll {α : Type} {b : Body pureSignature α}
    {q rest : Cursor pureSignature} {out : α}
    (run : b.eval b.entry q = Result.ok (out, rest))
    (reads : b.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll)) :
    ∀ used, q = used ++ rest → AllFalsePolls used := by
  intro used cut
  obtain ⟨pre, split, noPoll⟩ := reads.eval_consumed run
  have eq : pre = used := List.append_cancel_right (split.symm.trans cut)
  subst pre
  apply (allFalsePolls_iff_not_hasTruePoll _).mpr
  rintro ⟨_, _, _, found⟩
  exact noPoll _ found rfl

private theorem heartbeat_teuc {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {en : nbe.Engine} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    {q rest : Cursor pureSignature}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  obtain ⟨_, _⟩ := r
  obtain ⟨ht, hv, hc, hs, _⟩ := heartbeat_rec_uncond run
  exact ⟨trivial, ht.trans he.1, hv.trans he.2.1, hc.trans he.2.2.1,
    hs ▸ he.2.2.2.1, hs ▸ he.2.2.2.2⟩

private theorem charge_probe_teuc {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {en : nbe.Engine} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    {q rest : Cursor pureSignature}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  obtain ⟨_, _⟩ := r
  obtain ⟨ht, hv, hc, hs, _⟩ := charge_probe_run_frame run
  exact ⟨trivial, ht.trans he.1, hv.trans he.2.1, hc.trans he.2.2.1,
    hs ▸ he.2.2.2.1, hs ▸ he.2.2.2.2⟩

/-! ### 4. `proveRecStrict`, `solveLiftRecStrict`, `solveMBodyRec`, `derive_l014_rec` -/

meta def extRecThmName (bodyFnName : Name) : Name :=
  `Layered.Stateful.EvalPollSim.Rec ++
    (bodyFnName.replacePrefix `Leap.Host.Twin.Body.Kernel .anonymous) ++ `ext_rec

private meta def reduceMatchers (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun sub => do
    match ← Meta.reduceMatcher? sub with
    | .reduced r => return .visit r.headBeta
    | _ => return .continue)

private meta def dsimpClean (e : Expr) : MetaM Expr := do
  let simpCtx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[← SimpTheorems.addDeclToUnfold {} ``Prod.casesOn
      >>= fun s => s.addDeclToUnfold ``Aeneas.Std.uncurry])
  let (res, _) ← Meta.dsimp e simpCtx
  reduceMatchers res

private meta def extractMBodyFromRun (hrun : FVarId) : MetaM Expr := do
  let hTy ← instantiateMVars (← hrun.getType)
  let some (_, lhs, _) := hTy.eq? | throwError "extractMBodyFromRun: expected eq, got {hTy}"
  let lhs := lhs.consumeMData.headBeta
  unless lhs.isAppOf ``MBody.evalWith do
    throwError "extractMBodyFromRun: expected MBody.evalWith, got {lhs}"
  return lhs.getAppArgs[6]!.consumeMData.headBeta

private meta def replaceMBodyInRun (goal : MVarId) (hrun : FVarId) (m' : Expr) :
    MetaM (FVarId × MVarId) := goal.withContext do
  let hTy ← instantiateMVars (← hrun.getType)
  let some (_, lhs, rhs) := hTy.eq? | throwError "replaceMBodyInRun: expected eq"
  let lArgs := lhs.getAppArgs
  let entry' ← mkAppM ``MBody.entry #[m']
  let lhs' := mkAppN lhs.getAppFn (lArgs.set! 6 m' |>.set! 7 entry')
  changeHyp goal hrun (← mkEq lhs' rhs)

private meta def rewriteMBodyInRun (goal : MVarId) (hrun : FVarId) (mEq : Expr) :
    MetaM (FVarId × MVarId) := goal.withContext do
  let mEqTy ← instantiateMVars (← inferType mEq)
  let some (_, _, m') := mEqTy.eq? | throwError "rewriteMBodyInRun: expected eq"
  let hTy ← instantiateMVars (← hrun.getType)
  let some (_, lhs, rhs) := hTy.eq? | throwError "rewriteMBodyInRun: expected eq"
  let lArgs := lhs.getAppArgs
  let entry' ← mkAppM ``MBody.entry #[m']
  let lhs' := mkAppN lhs.getAppFn (lArgs.set! 6 m' |>.set! 7 entry')
  let newTy ← mkEq lhs' rhs
  let newPrf ← withLocalDeclD `m0 (← inferType m') fun m0 => do
    let e0 ← mkAppM ``MBody.entry #[m0]
    let mot ← mkLambdaFVars #[m0] (← mkEq (mkAppN lhs.getAppFn (lArgs.set! 6 m0 |>.set! 7 e0)) rhs)
    mkAppOptM ``Eq.ndrec #[none, none, some mot, some (mkFVar hrun), none, some mEq]
  let (fv, g') ← goal.assert `hrunRw newTy newPrf >>= fun g => g.intro1P
  return (fv, g')

private meta partial def splitProdTree (fv : FVarId) (tracked : Array FVarId) (goal : MVarId) :
    MetaM (Array FVarId × MVarId) := do
  let ty ← goal.withContext do whnfR (← fv.getType)
  if ty.isAppOfArity ``Prod 2 then
    let #[sg] ← goal.cases fv | return (tracked, goal)
    let sub := sg.mvarId
    let mapFV (old : FVarId) :=
      match sg.subst.apply (mkFVar old) with | .fvar fid => fid | _ => old
    let tracked := tracked.map mapFV
    let f1 := sg.fields[0]!.fvarId!
    let f2 := sg.fields[1]!.fvarId!
    let (tracked1, sub) ← splitProdTree f1 (tracked.push f2) sub
    let f2' := tracked1.back!
    splitProdTree f2' tracked1.pop sub
  else
    return (tracked, goal)

private meta def splitProdAndClean (aFV hrun : FVarId) (goal : MVarId) :
    MetaM (FVarId × MVarId) := do
  let ty ← goal.withContext do whnfR (← aFV.getType)
  unless ty.isAppOfArity ``Prod 2 do
    return (hrun, goal)
  let (tr, sub) ← splitProdTree aFV #[hrun] goal
  return (tr[0]!, sub)

private meta partial def unfoldRecStrict (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  if e.isAppOf ``L014InRec || e.isAppOf ``L014OutRec then
    let e' ← reduceMemberTable e
    if e' != e then unfoldRecStrict e' else return e'
  else if e.isAppOf ``RecOutStrict.holds then
    let e' ← withTransparency .instances (whnf e)
    if e' != e then unfoldRecStrict e' else return e'
  else
    return e

private meta partial def proveTrivRecOut (ty s x : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR ty
  if mentionsRecTy ty then return none
  if ty.isAppOfArity ``Prod 2 then
    let some p1 ← proveTrivRecOut (ty.getArg! 0) s (mkProj ``Prod 0 x) | return none
    let some p2 ← proveTrivRecOut (ty.getArg! 1) s (mkProj ``Prod 1 x) | return none
    return some (← mkAppM ``And.intro #[p1, p2])
  if ty.isAppOfArity ``Option 1 then
    let α := ty.getArg! 0
    let body ← withLocalDeclD `a α fun a => do
      let some pa ← proveTrivRecOut α s a | return none
      some <$> mkLambdaFVars #[a] pa
    let some b := body | return none
    let mot ← withLocalDeclD `o ty fun o => do
      mkLambdaFVars #[o] (← mkAppM ``RecOutStrict.holds #[s, o])
    return some (← mkAppOptM ``Option.casesOn #[some α, some mot, some x, some (mkConst ``True.intro), some b])
  if ty.isAppOfArity ``core.result.Result 2 then
    let α := ty.getArg! 0
    let β := ty.getArg! 1
    let b1 ← withLocalDeclD `a α fun a => do
      let some pa ← proveTrivRecOut α s a | return none
      some <$> mkLambdaFVars #[a] pa
    let b2 ← withLocalDeclD `b β fun b => do
      let some pb ← proveTrivRecOut β s b | return none
      some <$> mkLambdaFVars #[b] pb
    let (some f1, some f2) := (b1, b2) | return none
    let mot ← withLocalDeclD `r ty fun r => do
      mkLambdaFVars #[r] (← mkAppM ``RecOutStrict.holds #[s, r])
    return some (← mkAppOptM ``core.result.Result.casesOn #[some α, some β, some mot, some x, some f1, some f2])
  if ty.isAppOfArity ``_root_.Sum 2 then
    let α := ty.getArg! 0
    let β := ty.getArg! 1
    let b1 ← withLocalDeclD `a α fun a => do
      let some pa ← proveTrivRecOut α s a | return none
      some <$> mkLambdaFVars #[a] pa
    let b2 ← withLocalDeclD `b β fun b => do
      let some pb ← proveTrivRecOut β s b | return none
      some <$> mkLambdaFVars #[b] pb
    let (some f1, some f2) := (b1, b2) | return none
    let mot ← withLocalDeclD `u ty fun u => do
      mkLambdaFVars #[u] (← mkAppM ``RecOutStrict.holds #[s, u])
    return some (← mkAppOptM ``Sum.casesOn #[some α, some β, some mot, some x, some f1, some f2])
  let tgt ← mkAppM ``RecOutStrict.holds #[s, x]
  if ← isDefEq tgt (mkConst ``True) then
    return some (mkConst ``True.intro)
  return none

/-- Prove `RecOutStrict.holds strict e` / `HasRecMode strict e` / `nv = .Recorded` / `wn = none` /
`ab = false` / `pr = none` from local hypotheses, including probe weakening & restoration. -/
theorem hasRecMode_of_probe_is_some {strict : Bool} {en en' : nbe.Engine}
    (hrec : HasRecMode strict en')
    (hsome : core.option.Option.is_some en'.probe = true)
    (hnv : en.native = .Recorded) (hwn : en.wanted = none) :
    HasRecMode strict en :=
  ⟨hnv, hwn, fun hs => by
    have hpr := (hrec.2.2 hs).2
    rw [hpr] at hsome
    cases hsome⟩

meta partial def proveRecStrict (goal : Expr) : MetaM (Option Expr) := do
  let goal0 := goal.consumeMData.headBeta
  if goal0.isAppOf ``RecOutStrict.holds then
    let args := goal0.getAppArgs
    if args.size == 4 then
      if let some tr ← proveTrivRecOut args[0]! args[2]! args[3]! then
        return some tr
  let goal ← unfoldRecStrict goal
  if goal.isConstOf ``True then
    return some (mkConst ``True.intro)
  if goal.isAppOfArity ``And 2 then
    let some p1 ← proveRecStrict (goal.getArg! 0) | return none
    let some p2 ← proveRecStrict (goal.getArg! 1) | return none
    return some (← mkAppM ``And.intro #[p1, p2])
  let goalR ← whnfR goal
  if goalR != goal then
    return ← proveRecStrict goalR
  if let some (_, l, r) := goal.eq? then
    if ← withReducible (isDefEq l r) then
      return some (← mkEqRefl l)
  -- Search the most recent call results first. A record update that
  -- preserves the four mode fields already has the required evidence.
  if goal.isAppOfArity ``HasRecMode 2 then
    let rec findFrame (prf ty : Expr) : MetaM (Option Expr) := do
      let ty ← unfoldRecStrict ty
      if ty.isAppOfArity ``And 2 then
        if let some p ← findFrame (mkProj ``And 1 prf) (ty.getArg! 1) then return some p
        return ← findFrame (mkProj ``And 0 prf) (ty.getArg! 0)
      if ty.isAppOfArity ``HasRecMode 2 && (← isDefEq ty goal) then return some prf
      return none
    for ld in (← getLCtx).getFVarIds.reverse do
      let ty ← ld.getType
      if ty.isAppOf ``HasRecMode || ty.isAppOf ``And || ty.isAppOf ``RecOutStrict.holds then
        if let some p ← findFrame (mkFVar ld) ty then return some p
  -- Collect atomic hypotheses (flattening `And`, `RecOutStrict`, `L014InRec`, `L014OutRec`, `ProbeSpinesLoopOutRec`,
  -- AND projecting `HasRecMode` fields!)
  let lctx ← getLCtx
  let rec collect (e ty : Expr) : MetaM (Array (Expr × Expr) × Array (Expr × Expr × Expr)) := do
    let ty ← unfoldRecStrict ty
    if ty.isAppOfArity ``And 2 then
      let (h1, r1) ← collect (mkProj ``And 0 e) (ty.getArg! 0)
      let (h2, r2) ← collect (mkProj ``And 1 e) (ty.getArg! 1)
      return (h1 ++ h2, r1 ++ r2)
    let mut hs := #[(e, ty)]
    let mut rs : Array (Expr × Expr × Expr) := #[]
    if ty.isAppOfArity ``HasRecMode 2 then
      let s := ty.getArg! 0
      let en := ty.getArg! 1
      rs := rs.push (e, s, en)
      let pNat ← mkAppM ``hasRecMode_native #[e]
      let pWan ← mkAppM ``hasRecMode_wanted #[e]
      hs := hs.push (pNat, ← inferType pNat)
      hs := hs.push (pWan, ← inferType pWan)
      let pImp ← mkAppM ``hasRecMode_strict_imp #[e]
      hs := hs.push (pImp, ← inferType pImp)
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isAppOf ``core.mem.take && rhs.isAppOf ``Result.ok then
        if let some p ← (try some <$> mkAppM ``mem_take_bool_snd #[e] catch _ => pure none) then
          hs := hs.push (p, ← inferType p)
    return (hs, rs)
  let mut hyps : Array (Expr × Expr) := #[]
  let mut recHyps : Array (Expr × Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ldeclTy ← instantiateMVars ldecl.type
    if ← isProp ldeclTy then
      if let some (_, _, r) := ldeclTy.eq? then
        if r.isAppOf ``Result.ok && !ldeclTy.getAppArgs[1]!.isAppOf ``core.mem.take then continue
      let (hs, rs) ← collect ldecl.toExpr ldeclTy
      hyps := hyps ++ hs
      recHyps := recHyps ++ rs
  -- Direct match (and `P` vs `¬ P` contradiction check for dead `ite` branches like `probed = true`!)
  for (e, ty) in hyps do
    if ← withReducible (isDefEq ty goal) then return some e
  for (e1, ty1) in hyps do
    if ty1.isAppOfArity ``Not 1 then
      let inner := ty1.getArg! 0
      if inner.isEq then
        for (e2, ty2) in hyps do
          if ty2.isEq then
            if ← withReducible (isDefEq ty2 inner) then
              return some (← mkAppOptM ``absurd #[some inner, some goal, some e2, some e1])
  -- `Eq` symmetry / transitivity
  if let some (_, l, r) := goal.eq? then
    for (e, ty) in hyps do
      if let some (_, hl, hr) := ty.eq? then
        if (← withReducible (isDefEq hl l)) && (← withReducible (isDefEq hr r)) then
          return some e
        if (← withReducible (isDefEq hl r)) && (← withReducible (isDefEq hr l)) then
          return some (← mkEqSymm e)
  -- `HasRecMode strict en` synthesis:
  if goal.isAppOfArity ``HasRecMode 2 then
    let gStrict := goal.getArg! 0
    let gEn := goal.getArg! 1
    -- (a) Weakening: `HasRecMode false en` from `HasRecMode s en'` where `en.native = en'.native ∧ en.wanted = en'.wanted`
    if gStrict.isConstOf ``Bool.false then
      for (e, _, _) in recHyps do
        if let some pw ← (try
            let w ← mkAppM ``HasRecMode.weaken #[e]
            if ← withReducible (isDefEq (← inferType w) goal) then pure (some w) else pure none
          catch _ => pure none) then
          return some pw
    -- (b) Componentwise construction from `en.native = .Recorded`, `en.wanted = none`, and either
    --     (i) `en.aborted = false ∧ en.probe = none` (unconditional — e.g., after `mem.take` + `probe := none`!), or
    --     (ii) `strict = true → en.aborted = false ∧ en.probe = none`, or
    --     (iii) `gStrict = false`!
    let nvExpr ← mkProjection gEn `native
    let wnExpr ← mkProjection gEn `wanted
    let abExpr ← mkProjection gEn `aborted
    let prExpr ← mkProjection gEn `probe
    let nvEq ← mkEq nvExpr (mkConst ``nbe.Native.Recorded)
    let wnEq ← mkEq wnExpr (mkApp (mkConst ``Option.none (List.cons Level.zero List.nil)) (mkConst ``U32))
    let some pNv ← proveEqFromHyps hyps nvEq | pure ()
    let some pWn ← proveEqFromHyps hyps wnEq | pure ()
    if gStrict.isConstOf ``Bool.false then
      let fImp ← withLocalDeclD `hc (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun hc => do
        let tgt ← mkAppM ``And #[
          ← mkEq abExpr (mkConst ``Bool.false),
          ← mkEq prExpr (mkApp (mkConst ``Option.none (List.cons Level.zero List.nil)) (mkConst ``U32))]
        let prf ← mkAppOptM ``false_eq_true_elim #[some tgt, some hc]
        mkLambdaFVars #[hc] prf
      return some (← mkAppOptM ``hasRecMode_of_fields #[some gStrict, some gEn, some pNv, some pWn, some fImp])
    -- Try unconditional `ab = false ∧ pr = none`
    let abEq ← mkEq abExpr (mkConst ``Bool.false)
    let prEq ← mkEq prExpr (mkApp (mkConst ``Option.none (List.cons Level.zero List.nil)) (mkConst ``U32))
    if let (some pAb, some pPr) := (← proveEqFromHyps hyps abEq, ← proveEqFromHyps hyps prEq) then
      return some (← mkAppOptM ``hasRecMode_of_fields_uncond #[some gStrict, some gEn, some pNv, some pWn, some pAb, some pPr])
    -- Try matching `gStrict = true → ab = false ∧ pr = none`
    let impTy ← mkArrow (← mkEq gStrict (mkConst ``Bool.true)) (← mkAppM ``And #[abEq, prEq])
    for (e, ty) in hyps do
      if ← withReducible (isDefEq ty impTy) then
        return some (← mkAppOptM ``hasRecMode_of_fields #[some gStrict, some gEn, some pNv, some pWn, some e])
    -- Try `en = { en' with probe := o }` with `o = en'.probe`!
    for (e, s, en') in recHyps do
      if ← withReducible (isDefEq s gStrict) then
        let pr' ← mkProjection en' `probe
        let ab' ← mkProjection en' `aborted
        if let (some eqAb, some eqPr) := (← proveEqFromHyps hyps (← mkEq abExpr ab'),
                                          ← proveEqFromHyps hyps (← mkEq prExpr pr')) then
          let pImp ← withLocalDeclD `hs (← mkEq gStrict (mkConst ``Bool.true)) fun hs => do
            let hBoth := mkApp (← mkAppM ``hasRecMode_strict_imp #[e]) hs
            let p1 ← mkEqTrans eqAb (mkProj ``And 0 hBoth)
            let p2 ← mkEqTrans eqPr (mkProj ``And 1 hBoth)
            mkLambdaFVars #[hs] (← mkAppM ``And.intro #[p1, p2])
          return some (← mkAppOptM ``hasRecMode_of_fields #[some gStrict, some gEn, some pNv, some pWn, some pImp])
    -- Try contradiction from `core.option.Option.is_some en'.probe = true` (cannot happen when `strict = true`)!
    for (e, s, en') in recHyps do
      if ← withReducible (isDefEq s gStrict) then
        let pr' ← mkProjection en' `probe
        let isSomeTy ← mkEq (← mkAppM ``core.option.Option.is_some #[pr']) (mkConst ``Bool.true)
        for (hsome, hsomeTy) in hyps do
          if ← withReducible (isDefEq hsomeTy isSomeTy) then
            return some (← mkAppOptM ``hasRecMode_of_probe_is_some
              #[some gStrict, some gEn, some en', some e, some hsome, some pNv, some pWn])
  return none
where
  proveEqFromHyps (hyps : Array (Expr × Expr)) (eqGoal : Expr) : MetaM (Option Expr) := do
    let some (_, l, r) := eqGoal.eq? | return none
    if ← withReducible (isDefEq l r) then return some (← mkEqRefl l)
    for (e, ty) in hyps do
      if let some (_, hl, hr) := ty.eq? then
        if (← withReducible (isDefEq hl l)) && (← withReducible (isDefEq hr r)) then
          return some e
        if (← withReducible (isDefEq hl r)) && (← withReducible (isDefEq hr l)) then
          return some (← mkEqSymm e)
    -- 2-step transitivity (e.g. `o2 = e.probe` and `e.probe = none`)
    for (e1, ty1) in hyps do
      if let some (_, hl1, hr1) := ty1.eq? then
        let mut mid? : Option (Expr × Expr) := none
        if ← withReducible (isDefEq hl1 l) then mid? := some (e1, hr1)
        else if ← withReducible (isDefEq hr1 l) then mid? := some (← mkEqSymm e1, hl1)
        if let some (p1, mid) := mid? then
          for (e2, ty2) in hyps do
            if let some (_, hl2, hr2) := ty2.eq? then
              if (← withReducible (isDefEq hl2 mid)) && (← withReducible (isDefEq hr2 r)) then
                return some (← mkEqTrans p1 e2)
              if (← withReducible (isDefEq hr2 mid)) && (← withReducible (isDefEq hl2 r)) then
                return some (← mkEqTrans p1 (← mkEqSymm e2))
    return none

private meta partial def liftRmStrict (hrec p pTy tgt : Expr) : MetaM (Option Expr) := do
  -- Handle trivial non-Engine components (incl. `Option U32`, `Result U32 Fail`, etc.) immediately!
  let tgt0 := tgt.consumeMData.headBeta
  if tgt0.isAppOf ``RecOutStrict.holds then
    let args := tgt0.getAppArgs
    if args.size == 4 then
      if let some tr ← proveTrivRecOut args[0]! args[2]! args[3]! then
        return some tr
  let tgt ← unfoldRecStrict tgt
  if tgt.isConstOf ``True then return some (mkConst ``True.intro)
  let pTy ← withTransparency .instances (whnf pTy)
  if tgt.isAppOfArity ``HasRecMode 2 then
    return some (← mkAppM ``HasRecMode.of_recModeFrame #[hrec, p])
  if tgt.isAppOfArity ``And 2 && pTy.isAppOfArity ``And 2 then
    let some a ← liftRmStrict hrec (mkProj ``And 0 p) (pTy.getArg! 0) (tgt.getArg! 0) | return none
    let some b ← liftRmStrict hrec (mkProj ``And 1 p) (pTy.getArg! 1) (tgt.getArg! 1) | return none
    return some (← mkAppM ``And.intro #[a, b])
  return none

/-- Lift a `RecModeFrame` lemma for a pure helper `fnName` to `RecOutStrict.holds strict r`. -/
private meta def applyRecModeHelper (fnName : Name) (lhs hTy gTy : Expr) (h : FVarId) (strict : Expr) :
    MetaM (Option Expr) := do
  let env ← getEnv
  let lemName := recThmName fnName
  unless env.contains lemName do return none
  let args := lhs.getAppArgs
  let mut srcEn? : Option (Expr × Expr) := none
  for a in args do
    let aTy ← whnfR (← inferType a)
    if aTy.isConstOf ``nbe.Engine then
      if let some hrec ← proveRecStrict (← mkAppM ``HasRecMode #[strict, a]) then
        srcEn? := some (a, hrec)
        break
  let some (en, hrec) := srcEn? | return none
  let nv ← mkProjection en `native
  let wn ← mkProjection en `wanted
  let ab ← mkProjection en `aborted
  let pr ← mkProjection en `probe
  let lem ← mkConstWithFreshMVarLevels lemName
  let (mvars, _, concl) ← forallMetaTelescope (← inferType lem)
  if mvars.size ≥ 4 then
    let _ ← isDefEq mvars[0]! nv
    let _ ← isDefEq mvars[1]! wn
    let _ ← isDefEq mvars[2]! ab
    let _ ← isDefEq mvars[3]! pr
  let mut matchedH := false
  for mv in mvars do
    let mv ← instantiateMVars mv
    if mv.isMVar then
      let mTy ← instantiateMVars (← inferType mv)
      if ← isDefEq mTy hTy then
        mv.mvarId!.assign (mkFVar h)
        matchedH := true
        break
  unless matchedH do return none
  for mv in mvars do
    let mv ← instantiateMVars mv
    if mv.isMVar then
      let mTy ← instantiateMVars (← inferType mv)
      if ← isProp mTy then
        if let some p ← proveRec mTy then
          mv.mvarId!.assign p
  let rmPrf ← instantiateMVars (mkAppN lem mvars)
  if ← hasAssignableMVar rmPrf then return none
  let rmTy ← instantiateMVars concl
  liftRmStrict hrec rmPrf rmTy gTy

/-- Core solver for `h : lhs = Result.ok r ⊢ RecOutStrict.holds strict r`. -/
private meta partial def solveLiftRecStrict (parts : ProofParts) (fuel : Nat) (strict : Expr) (h : FVarId) (goal : MVarId) :
    Elab.Term.TermElabM Unit := goal.withContext do
  unless ← parts.takeStep do
    return ← parts.defer #[(strict.fvarId!, `frameStrict), (h, `strictRun)] goal
  if fuel == 0 then
    throwError "solveLiftRecStrict: out of fuel on\n  h: {← h.getType}\n  goal: {← goal.getType}"
  let fuel := fuel - 1
  let gTy ← instantiateMVars (← goal.getType)
  let hTy ← instantiateMVars (← h.getType)
  let some (_, lhs0, _) := hTy.eq? | throwError "solveLiftRecStrict: expected eq, got {hTy}"
  let lhs := lhs0.cleanupAnnotations.headBeta
  unless gTy.isAppOf ``RecOutStrict.holds && mentionsRecTy (gTy.getArg! 0) do
    if let some prf ← proveRecStrict gTy then
      goal.assign prf
      return


  if lhs.isAppOf ``Eq.ndrec_symm && lhs.getAppArgs.size == 6 then
    let eqPrf ← mkAppM ``eq_ndrec_symm_const_eq #[lhs.getArg! 3, lhs.getArg! 5]
    let hNew ← mkEqTrans (← mkEqSymm eqPrf) (mkFVar h)
    let g1 ← goal.assert `h (← inferType hNew) hNew
    let (h', g2) ← g1.intro1P
    let g3 ← try g2.clear h catch _ => pure g2
    return ← solveLiftRecStrict parts fuel strict h' g3

  if (lhs.isAppOf ``Eq.ndrec || lhs.isAppOf ``Eq.rec) && lhs.getAppArgs.size == 6 then
    let eqPrf ← mkAppM ``eq_ndrec_const_eq #[lhs.getArg! 3, lhs.getArg! 5]
    let hNew ← mkEqTrans (← mkEqSymm eqPrf) (mkFVar h)
    let g1 ← goal.assert `h (← inferType hNew) hNew
    let (h', g2) ← g1.intro1P
    let g3 ← try g2.clear h catch _ => pure g2
    return ← solveLiftRecStrict parts fuel strict h' g3

  if lhs.isLet then
    let lhs' := lhs.letBody!.instantiate1 lhs.letValue!
    let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
    return ← solveLiftRecStrict parts fuel strict h' goal

  if lhs.isAppOf ``Aeneas.Std.uncurry then
    let [sub] ← applyWithH goal ``rec_strict_uncurry h | throwError "rec_strict_uncurry"
    let (h', sub) ← sub.intro1P
    return ← solveLiftRecStrict parts fuel strict h' sub

  if lhs.isAppOf ``Result.ok then
    let [sub] ← applyWithH goal ``rec_strict_ok h | throwError "rec_strict_ok"
    sub.withContext do
      let subTy ← instantiateMVars (← sub.getType)
      let some prf ← proveRecStrict subTy | throwError "solveLiftRecStrict: cannot prove {subTy}"
      sub.assign prf
    return

  if lhs.isAppOf ``Result.fail then
    let [] ← applyWithH goal ``rec_strict_fail h | throwError "rec_strict_fail"
    return
  if lhs.isAppOf ``Result.div then
    let [] ← applyWithH goal ``rec_strict_div h | throwError "rec_strict_div"
    return

  if lhs.isAppOfArity ``Aeneas.Std.bind 4 || lhs.isAppOfArity ``Bind.bind 6 then
    let lArgs := lhs.getAppArgs
    let m := lArgs[lArgs.size - 2]!
    let aTy ← instantiateMVars ((← whnfR (← inferType m)).appArg!)
    if !(mentionsRecTy aTy) then
      let [sub] ← applyWithH goal ``rec_strict_bind_skip h | throwError "rec_strict_bind_skip"
      let (_, sub) ← sub.intro1P
      let (_, sub) ← sub.intro1P
      let (hk, sub) ← sub.intro1P
      return ← solveLiftRecStrict parts fuel strict hk sub
    let [subM, subK] ← applyWithH goal ``rec_strict_bind h | throwError "rec_strict_bind"
    let (_, subM) ← subM.intro1P
    let (ha, subM) ← subM.intro1P
    solveLiftRecStrict parts fuel strict ha subM
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (hk, subK) ← subK.intro1P
    return ← solveLiftRecStrict parts fuel strict hk subK

  if lhs.isAppOfArity ``ite 5 then
    let [subT, subE] ← applyWithH goal ``rec_strict_ite h | throwError "rec_strict_ite"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveLiftRecStrict parts fuel strict h' sub
    return
  if lhs.isAppOfArity ``dite 5 then
    let [subT, subE] ← applyWithH goal ``rec_strict_dite h | throwError "rec_strict_dite"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveLiftRecStrict parts fuel strict h' sub
    return

  if let some fnName := lhs.getAppFn.constName? then
    if let some prf ← applyRecModeHelper fnName lhs hTy gTy h strict then
      goal.assign prf
      return

  if let some m ← matchMatcherApp? lhs (alsoCasesOn := true) then
    if let some d := m.discrs[0]? then
      let dTy ← whnfR (← inferType d)
      if dTy.isAppOf ``UScalar then
        let hIdent := mkIdent (← h.getUserName)
        let subgoals ← Tactic.run goal do
          evalTactic (← `(tactic| split at $hIdent:ident))
        for sub in subgoals do
          sub.withContext do
            let mut hFound : Option FVarId := none
            for ld in ← getLCtx do
              if ld.isImplementationDetail then continue
              let t ← instantiateMVars ld.type
              if let some (_, _, r) := t.eq? then
                if r.isAppOf ``Result.ok then hFound := some ld.fvarId
            let some hf := hFound | throwError "solveLiftRecStrict: lost eq hyp after UScalar split"
            solveLiftRecStrict parts fuel strict hf sub
        return
      let (discrFVar, hUse, goal) ← goal.withContext do
        if d.isFVar then return (d.fvarId!, h, goal)
        let (reverted, g1) ← goal.revert #[h]
        let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
        let (reintros, g3) ← g2.introNP reverted.size
        let hIdx := reverted.idxOf? h |>.getD 0
        return (fvs[0]!, reintros[hIdx]!, g3)
      let subgoals ← goal.cases discrFVar
      for sg in subgoals do
        let sub := sg.mvarId
        let hNew := match sg.subst.apply (mkFVar hUse) with
          | .fvar fid => fid
          | _ => hUse
        let (hNew', sub) ← sub.withContext do
          let ht ← instantiateMVars (← hNew.getType)
          let ht' ← Core.betaReduce (← dsimpClean ht)
          changeHyp sub hNew ht'
        solveLiftRecStrict parts fuel strict hNew' sub
      return

  if let some fnName := lhs.getAppFn.constName? then
    if (← isMatcher fnName) then
      let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold matcher {fnName}"
      let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
      return ← solveLiftRecStrict parts fuel strict h' goal

  throwError "solveLiftRecStrict: stuck on\n  lhs: {lhs}\n  goal: {gTy}"

meta structure RecCtx where
  t₀ : Expr
  env₀ : Expr
  ctx₀ : Expr
  strict : Option Expr
  hst : Expr
  hpre : Expr
  hcc : Expr

private meta partial def solveLiftTEUCRec (parts : Option ProofParts) (fuel : Nat) (t₀ env₀ ctx₀ : Expr) (h : FVarId) (goal : MVarId) :
    Elab.Term.TermElabM Unit := goal.withContext do
  if let some parts := parts then
    unless ← parts.takeStep do
      return ← parts.defer #[(t₀.fvarId!, `frameTerms), (env₀.fvarId!, `frameEnv),
        (ctx₀.fvarId!, `frameCtx), (h, `teucRun)] goal
  if fuel == 0 then
    throwError "solveLiftTEUCRec: out of fuel"
  let gTy ← instantiateMVars (← goal.getType)
  let hTy ← instantiateMVars (← h.getType)
  let some (_, lhs0, _) := hTy.eq? | return ← solveTEUC 120 t₀ env₀ ctx₀ none h goal
  let raw := lhs0.cleanupAnnotations.headBeta
  let lhs ← if raw.isAppOf ``Aeneas.Std.bind || raw.isAppOf ``Bind.bind || raw.isAppOf ``ite ||
      raw.isAppOf ``dite || raw.isAppOf ``Result.ok then pure raw else dsimpClean raw
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind || lhs.isAppOf ``ite || lhs.isAppOf ``dite do
    if let some prf ← proveTEUC gTy then
      goal.assign prf
      return

  -- A closure adapter's postcondition projects the third writeback, so transport
  -- along the equality of the whole result before projecting that engine.
  let rhs := (hTy.getArg! 2).cleanupAnnotations.headBeta
  if lhs.isAppOf ``Result.ok && rhs.isAppOf ``Result.ok then
    let actual := lhs.appArg!.consumeMData
    let output := rhs.appArg!.consumeMData
    if output.isFVar then
      let pred ← withLocalDeclD `out (← inferType actual) fun out =>
        mkLambdaFVars #[out] (gTy.replaceFVar output out)
      let closedTarget ← dsimpClean (mkApp pred actual).headBeta
      if let some proof ← proveTEUC closedTarget then
        let eq ← mkAppM ``Result.ok_injective #[mkFVar h]
        let result ← mkAppOptM ``Eq.ndrec #[none, some actual, some pred, some proof, some output, some eq]
        goal.assign result
        return

  if lhs.isLet then
    let lhs' := lhs.letBody!.instantiate1 lhs.letValue!
    let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
    return ← solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ h' goal
  if lhs.isAppOf ``Eq.ndrec_symm && lhs.getAppArgs.size == 6 then
    let eqPrf ← mkAppM ``eq_ndrec_symm_const_eq #[lhs.getArg! 3, lhs.getArg! 5]
    let hNew ← mkEqTrans (← mkEqSymm eqPrf) (mkFVar h)
    let g1 ← goal.assert `h (← inferType hNew) hNew
    let (h', g2) ← g1.intro1P
    let g3 ← try g2.clear h catch _ => pure g2
    return ← solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ h' g3
  if (lhs.isAppOf ``Eq.ndrec || lhs.isAppOf ``Eq.rec) && lhs.getAppArgs.size == 6 then
    let eqPrf ← mkAppM ``eq_ndrec_const_eq #[lhs.getArg! 3, lhs.getArg! 5]
    let hNew ← mkEqTrans (← mkEqSymm eqPrf) (mkFVar h)
    let g1 ← goal.assert `h (← inferType hNew) hNew
    let (h', g2) ← g1.intro1P
    let g3 ← try g2.clear h catch _ => pure g2
    return ← solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ h' g3
  if lhs.isAppOfArity ``Aeneas.Std.bind 4 || lhs.isAppOfArity ``Bind.bind 6 then
    let lArgs := lhs.getAppArgs
    let m := lArgs[lArgs.size - 2]!
    let aTy ← instantiateMVars ((← whnfR (← inferType m)).appArg!)
    if !(mentionsAnyTEUCTy aTy) then
      let [sub] ← applyWithH goal ``wf_bind_skip h | throwError "solveLiftTEUCRec: wf_bind_skip"
      let (_, sub) ← sub.intro1P
      let (_, sub) ← sub.intro1P
      let (hk, sub) ← sub.intro1P
      return ← solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ hk sub
    let [subM, subK] ← applyWithH goal ``wf_bind h | throwError "solveLiftTEUCRec: wf_bind"
    let (_, subM) ← subM.intro1P
    let (ha, subM) ← subM.intro1P
    solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ ha subM
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (hk, subK) ← subK.intro1P
    return ← solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ hk subK
  if lhs.isAppOfArity ``dite 5 then
    let [subT, subE] ← applyWithH goal ``wf_dite h | throwError "solveLiftTEUCRec: wf_dite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ h' sub
    return
  if lhs.isAppOfArity ``ite 5 then
    let [subT, subE] ← applyWithH goal ``wf_ite h | throwError "solveLiftTEUCRec: wf_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ h' sub
    return
  if let some ma ← matchMatcherApp? lhs (alsoCasesOn := true) then
    if let some d := ma.discrs[0]? then
      let dTy ← whnfR (← inferType d)
      if dTy.isAppOf ``UScalar then
        let hIdent := mkIdent (← h.getUserName)
        let subgoals ← Tactic.run goal do
          evalTactic (← `(tactic| split at $hIdent:ident))
        for sub in subgoals do
          sub.withContext do
            let mut hFound : Option FVarId := none
            for ld in ← getLCtx do
              if ld.isImplementationDetail then continue
              let t ← instantiateMVars ld.type
              if let some (_, _, r) := t.eq? then
                if r.isAppOf ``Result.ok then hFound := some ld.fvarId
            let some hf := hFound | throwError "solveLiftTEUCRec: lost eq hyp after UScalar split"
            solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ hf sub
        return
      let (discrFVar, hUse, goal) ← goal.withContext do
        if d.isFVar then return (d.fvarId!, h, goal)
        let (reverted, g1) ← goal.revert #[h]
        let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
        let (reintros, g3) ← g2.introNP reverted.size
        let hIdx := reverted.idxOf? h |>.getD 0
        return (fvs[0]!, reintros[hIdx]!, g3)
      let subgoals ← goal.cases discrFVar
      for sg in subgoals do
        let sub := sg.mvarId
        let hNew := match sg.subst.apply (mkFVar hUse) with | .fvar fid => fid | _ => hUse
        let (hNew', sub) ← sub.withContext do
          let ht ← instantiateMVars (← hNew.getType)
          let ht' ← Core.betaReduce (← reduceMatchers (← dsimpClean ht))
          changeHyp sub hNew ht'
        solveLiftTEUCRec parts (fuel - 1) t₀ env₀ ctx₀ hNew' sub
      return
  solveTEUC 120 t₀ env₀ ctx₀ none h goal

/-- Close `L014OutTEUC ... ∧ L014OutRec strict ...` (or `TEUCFrame.holds ... ∧ RecOutStrict.holds ...`)
from a lift equality `h : lhs = ok w`. -/
private meta def closeLiftGoal (parts : ProofParts) (ctx : RecCtx) (h : FVarId) (goal : MVarId) : Elab.Term.TermElabM Unit :=
  goal.withContext do
    -- Strip leading `Eq.ndrec` / `Eq.ndrec_symm` cast on `h : (⋯ ▸ m) = ok w`
    let (h, goal) ← do
      let hTy ← instantiateMVars (← h.getType)
      if let some (_, lhs0, rhs0) := hTy.eq? then
        let lhs := lhs0.cleanupAnnotations.headBeta
        if (lhs.isAppOf ``Eq.ndrec || lhs.isAppOf ``Eq.ndrec_symm) && lhs.getAppArgs.size == 6 then
          let args := lhs.getAppArgs
          let lem := if lhs.isAppOf ``Eq.ndrec then ``eq_ndrec_const_eq else ``eq_ndrec_symm_const_eq
          if let some eq ← (try some <$> mkAppM lem #[args[3]!, args[5]!] catch _ => pure none) then
            let newPrf ← mkEqTrans (← mkEqSymm eq) (mkFVar h)
            let newTy ← mkEq args[3]! rhs0
            let (h', goal') ← goal.assert `hStrip newTy newPrf >>= fun g => g.intro1P
            pure (h', goal')
          else pure (h, goal)
        else pure (h, goal)
      else pure (h, goal)
    let (gT, recGoal) ← match ctx.strict with
      | none => pure (goal, none)
      | some strict =>
        let [gT, gR] ← goal.apply (mkConst ``And.intro)
          | throwError "closeLiftGoal: expected And goal, got {← goal.getType}"
        pure (gT, some (strict, gR))
    -- `reduceMemberTable` only unfolds the member table at a literal index, so its result is the goal's own entry;
    -- checking that again unfolds the whole table through `isDefEq` (the kernel checks the finished proof).
    let gT ← gT.withContext do
      let ty ← instantiateMVars (← gT.getType)
      if ty.isAppOf ``L014OutTEUC then
        gT.change (← reduceMemberTable ty) (checkDefEq := false)
      else
        pure gT
    solveLiftTEUCRec (ctx.strict.map fun _ => parts) 80 ctx.t₀ ctx.env₀ ctx.ctx₀ h gT
    let some (strict, gR) := recGoal | return
    let gR ← gR.withContext do
      let ty ← instantiateMVars (← gR.getType)
      if ty.isAppOf ``L014OutRec then
        let ty' ← reduceMemberTable ty
        gR.change ty' (checkDefEq := false)
      else pure gR
    -- Handle `ProbeSpinesLoopOutRec` or normal `RecOutStrict`:
    gR.withContext do
      let ty ← instantiateMVars (← gR.getType)
      if let some p ← proveRecStrict ty then
        gR.assign p
        return
      if ty.isAppOf ``RecOutStrict.holds then
        solveLiftRecStrict parts 250 strict h gR
      else
        -- `ProbeSpinesLoopOutRec` after `mbody_rec_lift`: `h` is `ok v = ok w` (or `bind`/`ite`)
        let hTy ← instantiateMVars (← h.getType)
        let some (_, lhs0, _) := hTy.eq? | throwError "closeLiftGoal: bad hyp {hTy}"
        let lhs := lhs0.cleanupAnnotations.headBeta
        if lhs.isAppOf ``Result.ok then
          let eqPrf ← mkAppM ``Result.ok_injective #[mkFVar h]
          let v := lhs.appArg!
          let w := (hTy.getArg! 2).appArg!
          let vTy ← inferType v
          let mot ← withLocalDeclD `w0 vTy fun w0 => do
            let tyW0 := ty.replaceFVar w w0
            mkLambdaFVars #[w0] tyW0
          let tgtV := (mkApp mot v).headBeta
          let some pV ← proveRecStrict tgtV | throwError "closeLiftGoal: cannot prove {tgtV}"
          let pW ← mkAppOptM ``Eq.ndrec #[none, some v, some mot, some pV, some w, some eqPrf]
          gR.assign pW
        else
          throwError "closeLiftGoal: unexpected non-ok on {ty}\n  lhs: {lhs}"

private meta def closeOfBodyRec (ctx : RecCtx) (bodyApp : Expr) (hb hleg : FVarId) (sub : MVarId) : TermElabM Unit :=
  sub.withContext do
    let gTy ← instantiateMVars (← sub.getType)
    let gTy ← if gTy.isAppOf ``L014OutTEUC then reduceMemberTable gTy else pure gTy
    let neutral := ctx.strict.isNone
    if neutral then
      if let some proof ← proveTEUC gTy then
        sub.assign proof
        return
    let some bodyFn := bodyApp.getAppFn.constName?
      | throwError "closeOfBodyRec: not a const app: {bodyApp}"
    let recName := extRecThmName bodyFn
    let recTy := (← getEnv).find? recName |>.map (·.type)
    if !neutral && recTy.isNone then
      let gTy ← whnf gTy
      if gTy.isAppOfArity ``And 2 then
        if let some frame ← proveTEUC (gTy.getArg! 0) then
          if let some mode ← proveRecStrict (gTy.getArg! 1) then
            sub.assign (← mkAppM ``And.intro #[frame, mode])
            return
    let needsMode := recTy.any fun ty => ty.foldConsts false fun c found => found || c == ``HasRecMode
    let (lemmaName, project, useSim) :=
      if !neutral then (recName, false, false)
      else if bodyFn == ``Twin.Body.Kernel.nbe.Engine.heartbeat then (``heartbeat_teuc, false, false)
      else if bodyFn == ``Twin.Body.Kernel.nbe.Engine.charge_probe then (``charge_probe_teuc, false, false)
      else if needsMode then (extSimThmName bodyFn, true, true)
      else (recName, true, false)
    let callee ← mkConstWithFreshMVarLevels lemmaName
    let (mvars, _, conclusion) ← forallMetaTelescope (← inferType callee)
    let target := if !project then conclusion
      else conclusion.getArg! (if useSim then 1 else 0)
    unless ← isDefEq target gTy do
      throwError "closeOfBodyRec {lemmaName}: conclusion mismatch\n  conclusion: {target}\n  goal: {gTy}"
    -- Match the run before matching the premises about its arguments.
    let mut hyps : Array Expr := #[mkFVar hb, ctx.hst, mkFVar hleg]
    if useSim then
      let some engine ← bodyApp.getAppArgs.findM? fun a => do
          return (← whnfR (← inferType a)).isConstOf ``nbe.Engine
        | throwError "closeOfBodyRec {lemmaName}: no engine argument"
      let token ← mkAppM ``limits.Budget.cancel #[← mkAppM ``nbe.Engine.budget #[engine]]
      hyps := hyps.push token
    else if let some strict := ctx.strict then
      hyps := hyps.push strict
    else if project then
      hyps := hyps.push (mkConst ``Bool.false)
    for h in hyps do
      let hTy ← instantiateMVars (← inferType h)
      for mv in mvars do
        let mv ← instantiateMVars mv
        if mv.isMVar then
          let mTy ← instantiateMVars (← inferType mv)
          if ← isDefEq mTy hTy then
            mv.mvarId!.assign h
            break
    for mv in mvars do
      let mv ← instantiateMVars mv
      if mv.isMVar then
        let mTy ← instantiateMVars (← inferType mv)
        if ← isProp mTy then
          if let some proof ← proveTEUC (← whnf mTy) then
            mv.mvarId!.assign proof
          else if !neutral then
            if let some proof ← proveRecStrict mTy then
              mv.mvarId!.assign proof
          else if useSim && mTy.foldConsts false (fun c found => found || c == ``AllFalsePolls) then
            let excludesPoll ← Term.elabTerm (← `(fun site : PureSite => site ≠ .cancelPoll)) none
            let readType ← mkAppOptM ``Body.ReadsWithin
              #[some (mkConst ``pureSignature), none, some excludesPoll, some bodyApp]
            let read ← mkFreshExprMVar readType
            let [] ← Tactic.run read.mvarId! do evalTactic (← `(tactic| reads_within))
              | throwError "closeOfBodyRec {lemmaName}: read bound proof did not finish"
            let allFalse ← mkAppM ``allFalsePolls_of_reads_no_poll #[mkFVar hb, ← instantiateMVars read]
            mv.mvarId!.assign allFalse
    let proof ← instantiateMVars (mkAppN callee mvars)
    if ← hasAssignableMVar proof then
      throwError "closeOfBodyRec {lemmaName}: unassigned mvars in {proof}"
    sub.assign (if project then mkProj ``And (if useSim then 1 else 0) proof else proof)

private abbrev RecContinuation := FVarId → FVarId → MVarId → TermElabM Unit

private meta def solveRecLiftedBind (parts : ProofParts) (recurse : RecContinuation) (ctx : RecCtx)
    (hrun hleg : FVarId) (goal : MVarId) (b : Expr) : TermElabM Bool := do
  let m0 := b.getAppArgs.back!
  let m0b := m0.cleanupAnnotations.headBeta
  if m0b.isAppOf ``Result.ok then
    let [sub] ← applyWithHyps goal ``mbody_sim_bind_lift_ok #[mkFVar hrun]
      | throwError "solveMBodyRec: mbody_sim_bind_lift_ok failed"
    let (hrun2, sub) ← sub.intro1P
    recurse hrun2 hleg sub
    return true
  let aTy ← instantiateMVars ((← whnfR (← inferType m0)).appArg!)
  if !(mentionsAnyTEUCTy aTy) && (!ctx.strict.isSome || !(mentionsRecTy aTy)) then
    -- Only split `ite` on `Option U32` (specifically `let o2 ← if probed then ok (some PROBE_BUDGET) else ok e.probe`!)
    let isOptU32 := aTy.isAppOfArity ``Option 1 && (aTy.getArg! 0).isConstOf ``U32
    if ctx.strict.isSome && isOptU32 && m0b.isAppOfArity ``ite 5 then
      let [subT, subE] ← applyWithHyps goal ``mbody_rec_bind_lift_ite #[mkFVar hrun]
        | throwError "solveMBodyRec: mbody_rec_bind_lift_ite failed"
      for sub in [subT, subE] do
        let (_, sub) ← sub.intro1P
        let (hrun', sub) ← sub.intro1P
        recurse hrun' hleg sub
      return true
    let [sub] ← applyWithHyps goal ``mbody_rec_bind_lift_skip #[mkFVar hrun]
      | throwError "solveMBodyRec: mbody_rec_bind_lift_skip failed"
    let (aFV, sub) ← sub.intro1P
    let (_, sub) ← sub.intro1P
    let (hrun2, sub) ← sub.intro1P
    -- Split Prod-typed `aFV` if it's a `core.mem.take` result or nested pair
    let (hrun2, sub) ← splitProdAndClean aFV hrun2 sub
    recurse hrun2 hleg sub
    return true
  if let some strict := ctx.strict then
    let [subM, subK] ← applyWithHyps goal ``mbody_rec_bind_lift
        #[mkFVar hrun, ctx.t₀, ctx.env₀, ctx.ctx₀, strict]
      | throwError "solveMBodyRec: mbody_rec_bind_lift failed"
    let (_, subM) ← subM.intro1P
    let (ha, subM) ← subM.intro1P
    closeLiftGoal parts ctx ha subM
    let (aFV, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (hrun2, subK) ← subK.intro1P
    let (hrun2, subK) ← splitProdAndClean aFV hrun2 subK
    recurse hrun2 hleg subK
    return true
  return false

private meta def solveRecEmbeddedBind (recurse : RecContinuation) (ctx : RecCtx)
    (hrun hleg : FVarId) (goal : MVarId) (b : Expr) (strict : Expr) : TermElabM Unit := do
  let bodyApp := b.getAppArgs.back!
  let [subB, subK] ← applyWithHyps goal ``mbody_rec_bind_ofBody
      #[mkFVar hleg, mkFVar hrun, ctx.t₀, ctx.env₀, ctx.ctx₀, strict]
    | throwError "solveMBodyRec: mbody_rec_bind_ofBody failed"
  let (_, subB) ← subB.intro1P
  let (_, subB) ← subB.intro1P
  let (hb, subB) ← subB.intro1P
  closeOfBodyRec ctx bodyApp hb hleg subB
  let (aFV, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (hleg2, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (hrun2, subK) ← subK.intro1P
  let (hrun2, subK) ← splitProdAndClean aFV hrun2 subK
  return ← recurse hrun2 hleg2 subK

private meta def solveRecCallBind (recurse : RecContinuation) (ctx : RecCtx)
    (hrun hleg : FVarId) (goal : MVarId) (strict : Expr) : TermElabM Unit := do
  -- First try ONLY the call preconditions at `ctx.strict`; if `L014InRec ctx.strict j y` fails
  -- (e.g., probe call!), fall back to `strict = false` BEFORE running the continuation!
  let callRes ← do
    let saved ← saveState
    try
      let [gT, gR, subK] ← applyWithHyps goal ``mbody_rec_bind_call
          #[ctx.hcc, mkFVar hleg, mkFVar hrun, strict]
        | throwError "mbody_rec_bind_call"
      gT.withContext do
        let ty ← reduceMemberTable (← instantiateMVars (← gT.getType))
        let some p ← proveTEUC ty | throwError "call TEUC failed"
        gT.assign p
      gR.withContext do
        let ty ← instantiateMVars (← gR.getType)
        let some p ← proveRecStrict ty | throwError "call Rec failed"
        gR.assign p
      pure (some subK)
    catch _ =>
      restoreState saved
      pure none
  let subK ← match callRes with
    | some subK => pure subK
    | none =>
      -- Fallback: call at `strict = false` (probe call like `conv` inside `probe_spines_loop` or `native_operands`!)
      let [gT, gR, subK] ← applyWithHyps goal ``mbody_rec_bind_call
          #[ctx.hcc, mkFVar hleg, mkFVar hrun, mkConst ``Bool.false]
        | throwError "solveMBodyRec: mbody_rec_bind_call (false) failed"
      gT.withContext do
        let ty ← reduceMemberTable (← instantiateMVars (← gT.getType))
        let some p ← proveTEUC ty | throwError "solveMBodyRec: call(false) TEUC failed: {ty}"
        gT.assign p
      gR.withContext do
        let ty ← instantiateMVars (← gR.getType)
        let some p ← proveRecStrict ty | throwError "solveMBodyRec: call(false) Rec failed: {ty}"
        gR.assign p
      pure subK
  let (aFV, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (hleg2, subK) ← subK.intro1P
  let (hOutTFV, subK) ← subK.intro1P
  let (hOutRFV, subK) ← subK.intro1P
  let (hrun2, subK) ← subK.intro1P
  let subK ← subK.withContext do
    let tTy ← reduceMemberTable (← instantiateMVars (← hOutTFV.getType))
    let (_, subK) ← changeHyp subK hOutTFV tTy
    let rTy ← unfoldRecStrict (← instantiateMVars (← hOutRFV.getType))
    let (_, subK) ← changeHyp subK hOutRFV rTy
    pure subK
  let (hrun2, subK) ← splitProdAndClean aFV hrun2 subK
  return ← recurse hrun2 hleg2 subK

private meta def solveRecGeneralBind (recurse : RecContinuation) (ctx : RecCtx)
    (hrun hleg : FVarId) (goal : MVarId) (b : Expr) : TermElabM Unit := do
  let aTy := (← whnfR (← inferType b)).getAppArgs.back!
  let frame ← withLocalDeclD `a aTy fun a => do
    let teuc ←
      if b.isAppOf ``MBody.call && ctx.strict.isNone then
        let args := b.getAppArgs
        pure <| mkAppN (mkConst ``L014OutTEUC) #[ctx.t₀, ctx.env₀, ctx.ctx₀, args[args.size - 2]!, a]
      else
        mkAppM ``TEUCFrame.holds #[ctx.t₀, ctx.env₀, ctx.ctx₀, a]
    let result ← match ctx.strict with
      | none => pure teuc
      | some strict =>
        mkAppM ``And #[teuc, ← mkAppM ``RecOutStrict.holds #[strict, a]]
    mkLambdaFVars #[a] result
  let bindFrame := mkConst ``mbody_frame_bind
  let (args, infos, result) ← forallMetaTelescope (← inferType bindFrame)
  let #[frameArg, prefixArg, legalArg, runArg, bodyArg, nextArg] :=
    (args.zip infos).filterMap fun (arg, info) => if info.isExplicit then some arg else none
    | throwError "mbody_frame_bind has unexpected parameters"
  unless ← isDefEq result (← goal.getType) do
    throwError "mbody_frame_bind has an incompatible continuation"
  for (arg, value) in #[(runArg, mkFVar hrun), (frameArg, frame), (prefixArg, ctx.hpre),
      (legalArg, mkFVar hleg)] do
    unless ← isDefEq (← inferType arg) (← inferType value) do
      throwError "mbody_frame_bind argument mismatch: {← inferType value}"
    arg.mvarId!.assign value
  goal.assign (mkAppN bindFrame args)
  let subB := bodyArg.mvarId!
  let subK := nextArg.mvarId!
  let (_, subB) ← subB.intro1P
  let (_, subB) ← subB.intro1P
  let (hrunB, subB) ← subB.intro1P
  recurse hrunB hleg subB
  let (aFV, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (hleg2, subK) ← subK.intro1P
  let (frameFV, subK) ← subK.intro1P
  let (hrun2, subK) ← subK.intro1P
  let subK ← subK.withContext do
    let frameTy := (← instantiateMVars (← frameFV.getType)).headBeta
    if frameTy.isAppOf ``L014OutTEUC then
      (·.2) <$> changeHyp subK frameFV (← reduceMemberTable frameTy)
    else
      pure subK
  let (hrun2, subK) ← splitProdAndClean aFV hrun2 subK
  return ← recurse hrun2 hleg2 subK

private meta def deferFrame (parts : ProofParts) (ctx : RecCtx) (hrun hleg : FVarId)
    (goal : MVarId) : TermElabM Unit := do
  let mut names := #[(ctx.t₀.fvarId!, `frameTerms), (ctx.env₀.fvarId!, `frameEnv),
    (ctx.ctx₀.fvarId!, `frameCtx), (ctx.hst.fvarId!, `frameStatic), (ctx.hcc.fvarId!, `frameCalls),
    (hrun, `frameRun), (hleg, `frameLegal)]
  if let some strict := ctx.strict then
    names := names.push (strict.fvarId!, `frameStrict)
  parts.defer names goal

/-- Walk the returning `MBody` run, applying the call hypothesis on the legal cursor
at each recursive call. In recorded mode a call inside a probe can use the weakened
hypothesis at `strict = false`. -/
private meta partial def solveMBodyRec (parts : ProofParts) (fuel : Nat) (ctx : RecCtx)
    (hrun hleg : FVarId) (goal : MVarId) : Elab.Term.TermElabM Unit := goal.withContext do
  unless ← parts.takeStep do return ← deferFrame parts ctx hrun hleg goal
  if fuel == 0 then
    throwError "solveMBodyRec: out of fuel\n  run: {← hrun.getType}\n  goal: {← goal.getType}"
  let fuel := fuel - 1

  if ctx.strict.isSome then
    -- Quick contradiction check: if local context has `hc : b = true` and `heq : Native.eq nv OnDemand = ok b`
    -- with `nv = .Recorded`, close immediately!
    let lctx ← getLCtx
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs.isAppOf ``nbe.Native.Insts.CoreCmpPartialEqNative.eq && rhs.isAppOf ``Result.ok then
          let nv := lhs.getArg! 0
          let rhsArg := lhs.getArg! 1
          let bVar := rhs.appArg!
          if rhsArg.isConstOf ``nbe.Native.OnDemand then
            if let some pNv ← proveRecStrict (← mkEq nv (mkConst ``nbe.Native.Recorded)) then
              let hbFalse ← mkAppM ``native_eq_onDemand_false_of_recorded #[pNv, ld.toExpr]
              -- Check if `bVar = true` is in context
              for ld2 in lctx do
                if ld2.isImplementationDetail then continue
                let ty2 ← instantiateMVars ld2.type
                if let some (_, l2, r2) := ty2.eq? then
                  if (← withReducible (isDefEq l2 bVar)) && r2.isConstOf ``Bool.true then
                    let fEq ← mkEqTrans (← mkEqSymm ld2.toExpr) hbFalse
                    let prf ← mkAppOptM ``Bool.noConfusion #[some (← goal.getType), some (mkConst ``Bool.true), some (mkConst ``Bool.false), some fEq]
                    goal.assign prf
                    return

  let m ← extractMBodyFromRun hrun
  let m := m.cleanupAnnotations.headBeta

  -- 0a. Strip `Eq.ndrec` / `Eq.ndrec_symm` casts
  if m.isAppOf ``Eq.ndrec || m.isAppOf ``Eq.ndrec_symm then
    let args := m.getAppArgs
    if args.size == 6 then
      let inner := args[3]!
      let pf := args[5]!
      let lem := if m.isAppOf ``Eq.ndrec then ``eq_ndrec_const_eq else ``eq_ndrec_symm_const_eq
      if let some eq ← (try some <$> mkAppM lem #[inner, pf] catch _ => pure none) then
        let (hrun', goal') ← rewriteMBodyInRun goal hrun eq
        return ← solveMBodyRec parts fuel ctx hrun' hleg goal'

  -- 0b. `let`
  if m.isLet then
    let m' := m.letBody!.instantiate1 m.letValue!
    let (hrun', goal') ← replaceMBodyInRun goal hrun m'
    return ← solveMBodyRec parts fuel ctx hrun' hleg goal'

  -- 0c. `Aeneas.Std.uncurry`
  if m.isAppOf ``Aeneas.Std.uncurry then
    let args := m.getAppArgs
    let m' := (mkApp2 args[3]! (← mkAppM ``Prod.fst #[args[4]!]) (← mkAppM ``Prod.snd #[args[4]!])).headBeta
    let (hrun', goal') ← replaceMBodyInRun goal hrun m'
    return ← solveMBodyRec parts fuel ctx hrun' hleg goal'

  -- 0d. Unfold `guarded`, `under`, or `FnOnce.call_once`
  if let some fnName := m.getAppFn.constName? then
    if fnName == ``nbe.Engine.guarded || fnName == ``nbe.Engine.under ||
       fnName == ``core.ops.function.FnOnce.call_once then
      if let some m' ← unfoldDefinition? m then
        let (hrun', goal') ← replaceMBodyInRun goal hrun m'.cleanupAnnotations.headBeta
        return ← solveMBodyRec parts fuel ctx hrun' hleg goal'

  -- 1. `MBody.lift`
  if m.isAppOf ``MBody.lift then
    let [sub] ← applyWithHyps goal ``mbody_rec_lift #[mkFVar hrun]
      | throwError "solveMBodyRec: mbody_rec_lift failed"
    let (hm, sub) ← sub.intro1P
    return ← closeLiftGoal parts ctx hm sub

  -- 2. `MBody.ofBody`
  if m.isAppOf ``MBody.ofBody then
    let bodyApp := m.getAppArgs.back!
    let [sub] ← applyWithHyps goal ``mbody_rec_ofBody #[mkFVar hrun]
      | throwError "solveMBodyRec: mbody_rec_ofBody failed"
    let (hb, sub) ← sub.intro1P
    return ← closeOfBodyRec ctx bodyApp hb hleg sub

  -- 3. `MBody.call`
  if m.isAppOf ``MBody.call then
    let args := m.getAppArgs
    let j := args[args.size - 2]!
    let some strict := ctx.strict | do
      let call ← mkAppM ``MBody.evalWith_call_ok #[mkFVar hrun]
      let some (_, lhs, rhs) := (← inferType call).eq?
        | throwError "expected recursive call equation"
      let x := lhs.getAppArgs[1]!
      let q := lhs.getAppArgs[2]!
      let out ← mkAppM ``Prod.fst #[rhs.appArg!]
      let rest ← mkAppM ``Prod.snd #[rhs.appArg!]
      let ih := mkAppN ctx.hcc #[j, x, q, out, rest, call]
      let input := mkAppN (mkConst ``L014InTEUC) #[ctx.t₀, ctx.env₀, ctx.ctx₀, j, x]
      let some frame ← proveTEUC (← reduceMemberTable input)
        | throwError "recursive call needs a TEUC frame: {input}"
      let post := mkApp2 (mkProj ``And 1 ih) (mkFVar hleg) frame
      let postType ← reduceMemberTable (← inferType post)
      let goalType ← reduceMemberTable (← instantiateMVars (← goal.getType))
      if ← isDefEq postType goalType then
        goal.assign post
      else
        let (_, sub) ← goal.assert `callFrame postType post >>= fun g => g.intro1P
        sub.withContext do
          let some p ← proveTEUC goalType
            | throwError "recursive call cannot supply TEUC frame: {goalType}"
          sub.assign p
      return
    let [gT, gR, gK] ← applyWithHyps goal ``mbody_rec_call_gen
        #[ctx.hcc, mkFVar hleg, mkFVar hrun, strict]
      | throwError "solveMBodyRec: mbody_rec_call_gen failed"
    gT.withContext do
      let ty ← reduceMemberTable (← instantiateMVars (← gT.getType))
      let some p ← proveTEUC ty | throwError "solveMBodyRec: call TEUC failed on {j}: {ty}"
      gT.assign p
    gR.withContext do
      let ty ← instantiateMVars (← gR.getType)
      let some p ← proveRecStrict ty | throwError "solveMBodyRec: call Rec failed on {j}: {ty}"
      gR.assign p
    let (hOutTFV, gK) ← gK.intro1P
    let (hOutRFV, gK) ← gK.intro1P
    let gK ← gK.withContext do
      let tTy ← reduceMemberTable (← instantiateMVars (← hOutTFV.getType))
      let (_, gK) ← changeHyp gK hOutTFV tTy
      let rTy ← unfoldRecStrict (← instantiateMVars (← hOutRFV.getType))
      let (_, gK) ← changeHyp gK hOutRFV rTy
      pure gK
    let [gKT, gKR] ← gK.apply (mkConst ``And.intro)
      | throwError "solveMBodyRec: call post And.intro failed"
    gKT.withContext do
      let ty ← whnf (← instantiateMVars (← gKT.getType))
      let some p ← proveTEUC ty | throwError "solveMBodyRec: call post TEUC failed: {ty}"
      gKT.assign p
    gKR.withContext do
      let ty ← instantiateMVars (← gKR.getType)
      let some p ← proveRecStrict ty | throwError "solveMBodyRec: call post Rec failed: {ty}"
      gKR.assign p
    return

  if m.isAppOf ``MBody.bind then
    let args := m.getAppArgs
    let b := args[args.size - 2]!.cleanupAnnotations.headBeta
    let recurse := solveMBodyRec parts fuel ctx
    if b.isAppOf ``MBody.lift then
      if ← solveRecLiftedBind parts recurse ctx hrun hleg goal b then return
    if let some strict := ctx.strict then
      if b.isAppOf ``MBody.ofBody then
        return ← solveRecEmbeddedBind recurse ctx hrun hleg goal b strict
      if b.isAppOf ``MBody.call then
        return ← solveRecCallBind recurse ctx hrun hleg goal strict
    return ← solveRecGeneralBind recurse ctx hrun hleg goal b

  -- 5. `ite` / `dite`
  if m.isAppOfArity ``ite 5 then
    let [subT, subE] ← applyWithHyps goal ``mbody_rec_ite #[mkFVar hrun]
      | throwError "solveMBodyRec: mbody_rec_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (hrun', sub) ← sub.intro1P
      solveMBodyRec parts fuel ctx hrun' hleg sub
    return

  if m.isAppOfArity ``dite 5 then
    let c := m.getArg! 1
    if let some (_, l, r) := c.eq? then
      if ← withReducible (isDefEq l r) then
        let [sub] ← applyWithHyps goal ``mbody_sim_dite_rfl #[mkFVar hrun]
          | throwError "solveMBodyRec: mbody_sim_dite_rfl failed"
        let (hrun', sub) ← sub.intro1P
        return ← solveMBodyRec parts fuel ctx hrun' hleg sub
    let [subT, subE] ← applyWithHyps goal ``mbody_rec_dite #[mkFVar hrun]
      | throwError "solveMBodyRec: mbody_rec_dite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (hrun', sub) ← sub.intro1P
      solveMBodyRec parts fuel ctx hrun' hleg sub
    return

  -- 6. Matcher / `casesOn`
  if let some ma ← matchMatcherApp? m (alsoCasesOn := true) then
    if let some d := ma.discrs[0]? then
      let (discrFVar, hrunUse, hlegUse, goal) ← goal.withContext do
        if d.isFVar then return (d.fvarId!, hrun, hleg, goal)
        let (reverted, g1) ← goal.revert #[hrun, hleg]
        let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
        let (reintros, g3) ← g2.introNP reverted.size
        let rIdx := reverted.idxOf? hrun |>.getD 0
        let lIdx := reverted.idxOf? hleg |>.getD 0
        return (fvs[0]!, reintros[rIdx]!, reintros[lIdx]!, g3)
      let subgoals ← goal.cases discrFVar
      for sg in subgoals do
        let sub := sg.mvarId
        let hrunNew := match sg.subst.apply (mkFVar hrunUse) with | .fvar fid => fid | _ => hrunUse
        let hlegNew := match sg.subst.apply (mkFVar hlegUse) with | .fvar fid => fid | _ => hlegUse
        let (hrunNew', sub) ← sub.withContext do
          -- Only the chosen arm is needed. Traversing the entire run here
          -- also normalizes the entry and every pending continuation.
          let body ← extractMBodyFromRun hrunNew
          if let .reduced arm ← Meta.reduceMatcher? body then
            replaceMBodyInRun sub hrunNew arm.headBeta
          else
            let ht ← instantiateMVars (← hrunNew.getType)
            changeHyp sub hrunNew (← dsimpClean ht)
        solveMBodyRec parts fuel ctx hrunNew' hlegNew sub
      return

  -- 6b. Recursor (`.rec`)
  if let some fnName := m.getAppFn.constName? then
    if let some (.recInfo ri) := (← getEnv).find? fnName then
      let args := m.getAppArgs
      if let some d := args[ri.getMajorIdx]? then
        let (discrFVar, hrunUse, hlegUse, goal) ← goal.withContext do
          if d.isFVar then return (d.fvarId!, hrun, hleg, goal)
          let (reverted, g1) ← goal.revert #[hrun, hleg]
          let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
          let (reintros, g3) ← g2.introNP reverted.size
          let rIdx := reverted.idxOf? hrun |>.getD 0
          let lIdx := reverted.idxOf? hleg |>.getD 0
          return (fvs[0]!, reintros[rIdx]!, reintros[lIdx]!, g3)
        let subgoals ← goal.cases discrFVar
        for sg in subgoals do
          let sub := sg.mvarId
          let hrunNew := match sg.subst.apply (mkFVar hrunUse) with | .fvar fid => fid | _ => hrunUse
          let hlegNew := match sg.subst.apply (mkFVar hlegUse) with | .fvar fid => fid | _ => hlegUse
          let (hrunNew', sub) ← sub.withContext do
            let ht ← instantiateMVars (← hrunNew.getType)
            let ht' ← Core.betaReduce (← reduceMatchers (← dsimpClean ht))
            changeHyp sub hrunNew ht'
          solveMBodyRec parts fuel ctx hrunNew' hlegNew sub
        return

  -- 7. Unfold matcher head
  if let some fnName := m.getAppFn.constName? then
    if (← isMatcher fnName) then
      let some m' ← unfoldDefinition? m | throwError "cannot unfold matcher {fnName}"
      let (hrun', goal') ← replaceMBodyInRun goal hrun m'.cleanupAnnotations.headBeta
      return ← solveMBodyRec parts fuel ctx hrun' hleg goal'

  throwError "solveMBodyRec: stuck on\n  m: {m}\n  goal: {← goal.getType}"

private meta def startFrame (parts : ProofParts) (owner : Name) (recorded : Bool) : TermElabM (Expr × Expr) := do
  let specName := if recorded then ``L014RecSpec else ``Layered.Stateful.EvalPollSim.ArbL014.L014TEUCSpec
  let memName := owner ++ `member
  let memberIndex ← l014MemberIndex
  let kFin := mkConst (owner ++ `index)
  let ownTy := mkApp (mkConst ``Option (List.cons Level.zero List.nil)) (mkConst ``InputId)
  let ccTy ← withLocalDeclD `i memberIndex fun i => do
    mkForallFVars #[i] (← mkArrow (mkApp (mkConst ``In) i)
      (mkApp2 (mkConst ``Core) (mkConst ``pureSignature) (mkApp (mkConst ``Out) i)))
  let thmTy ←
    withLocalDeclD `own ownTy fun own =>
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `hst (mkApp2 (mkConst ``StaticTransferWF) t₀ env₀) fun hst =>
    withLocalDeclD `x (mkApp (mkConst ``In) kFin) fun x =>
    withLocalDeclD `cc ccTy fun cc => do
      let hccTy ←
        withLocalDeclD `j memberIndex fun j =>
        withLocalDeclD `y (mkApp (mkConst ``In) j) fun y =>
        withLocalDeclD `q (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun q =>
        withLocalDeclD `w (mkApp (mkConst ``Out) j) fun w =>
        withLocalDeclD `rest (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun rest => do
          let eqTy ← mkEq (mkApp3 cc j y q) (← mkAppM ``Result.ok #[← mkAppM ``Prod.mk #[w, rest]])
          let specTy := mkAppN (mkConst specName) #[own, t₀, env₀, ctx₀, j, y, q, w, rest]
          mkForallFVars #[j, y, q, w, rest] (← mkArrow eqTy specTy)
      withLocalDeclD `hcc hccTy fun hcc =>
      withLocalDeclD `q (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun q =>
      withLocalDeclD `w (mkApp (mkConst ``Out) kFin) fun w =>
      withLocalDeclD `rest (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun rest => do
        let b := mkApp2 (mkConst ``members) kFin x
        let entryB ← mkAppM ``MBody.entry #[b]
        let evalExpr ← mkAppM ``MBody.evalWith #[cc, b, entryB, q]
        let pairWR ← mkAppM ``Prod.mk #[w, rest]
        let okPairWR ← mkAppM ``Result.ok #[pairWR]
        let runTy ← mkEq evalExpr okPairWR
        let concl := mkAppN (mkConst specName) #[own, t₀, env₀, ctx₀, kFin, x, q, w, rest]
        mkForallFVars #[own, t₀, env₀, ctx₀, hst, x, cc, hcc, q, w, rest] (← mkArrow runTy concl)

  let mvar ← mkFreshExprMVar thmTy
  let (fvs, g0) ← mvar.mvarId!.introNP 12
  let t₀ := mkFVar fvs[1]!
  let env₀ := mkFVar fvs[2]!
  let ctx₀ := mkFVar fvs[3]!
  let hst := mkFVar fvs[4]!
  let hcc := mkFVar fvs[7]!
  let xFV := fvs[5]!
  let hrunFV := fvs[11]!

  let [gPre, gMain] ← g0.apply (mkConst ``And.intro)
    | throwError "derive_l014_rec {owner}: And.intro failed"

  let hpre ← g0.withContext do
    forallTelescope (← inferType hcc) fun args =>
      Function.const Expr (mkLambdaFVars args (mkProj ``And 0 (mkAppN hcc args)))
  gPre.withContext do
    let [] ← applyWithHyps gPre ``member_prefix #[hpre, mkFVar hrunFV]
      | throwError "derive_l014_rec {owner}: member_prefix failed"

  let (hlegFV, gMain) ← gMain.intro1P
  let (hteucFV, gMain) ← gMain.intro1P
  let (mode, gMain) ←
    if recorded then
      let (strictFV, gMain) ← gMain.intro1P
      let (hrecFV, gMain) ← gMain.intro1P
      pure (some (strictFV, hrecFV), gMain)
    else
      pure (none, gMain)
  gMain.withContext do
    let memConst := mkConst memName
    let memArity ← forallTelescope (← inferType memConst) fun xs _ => pure xs.size
    let xMemArgs ← unpackTuple (mkFVar xFV) memArity
    let m1 := mkAppN memConst xMemArgs
    let m2 ← match ← unfoldDefinition? m1 with | some v => pure v | none => pure m1
    let (hrun1, gMain) ← replaceMBodyInRun gMain hrunFV m2
    let teucTy ← whnf (← reduceMemberTable (← instantiateMVars (← hteucFV.getType)))
    let (_, gMain) ← changeHyp gMain hteucFV teucTy
    let gMain ← match mode with
      | none => pure gMain
      | some (_, hrecFV) =>
        let recTy ← unfoldRecStrict (← instantiateMVars (← hrecFV.getType))
        (·.2) <$> changeHyp gMain hrecFV recTy
    let ctx : RecCtx := { t₀, env₀, ctx₀, strict := mode.map (mkFVar ∘ Prod.fst), hst, hpre, hcc }
    solveMBodyRec parts 400 ctx hrun1 hlegFV gMain

  return (thmTy, ← instantiateMVars mvar)

private meta def frameName (owner : Name) (recorded : Bool) : Name :=
  (if recorded then `Layered.Stateful.EvalPollSim.RecL014.Rec
    else `Layered.Stateful.EvalPollSim.ArbL014.Teuc) ++ l014MemberKey owner

private meta def resumeFrame (parts : ProofParts) (recorded : Bool) (ty : Expr) : TermElabM Expr := do
  let proof ← mkFreshExprMVar ty
  let (_, g) ← proof.mvarId!.introNP ty.getForallArity
  g.withContext do
    let arg : Name → TermElabM Expr := fun nm => do pure (← getLocalDeclFromUserName nm).toExpr
    let lctx ← getLCtx
    if let some run := lctx.findFromUserName? `strictRun then
      return ← solveLiftRecStrict parts 250 (← arg `frameStrict) run.fvarId g
    if let some run := lctx.findFromUserName? `teucRun then
      return ← solveLiftTEUCRec (some parts) 80 (← arg `frameTerms) (← arg `frameEnv) (← arg `frameCtx) run.fvarId g
    let hcc ← arg `frameCalls
    let hpre ← forallTelescope (← inferType hcc) fun args _ =>
      mkLambdaFVars args (mkProj ``And 0 (mkAppN hcc args))
    let strict ← if recorded then some <$> arg `frameStrict else pure none
    let ctx : RecCtx := {
      t₀ := ← arg `frameTerms, env₀ := ← arg `frameEnv, ctx₀ := ← arg `frameCtx,
      strict, hst := ← arg `frameStatic, hcc, hpre }
    solveMBodyRec parts 400 ctx (← arg `frameRun).fvarId! (← arg `frameLegal).fvarId! g
  return ← instantiateMVars proof

private meta def deriveL014Frame (owner : Name) (recorded : Bool) (steps : Option Nat) : TermElabM Unit := do
  assembleProofParts (frameName owner recorded) steps (startFrame · owner recorded) (resumeFrame · recorded)

elab "split_l014_rec " key:ident steps:num : command => liftTermElabM do
  deriveL014Frame (← l014MemberOwner key) true (some steps.getNat)

elab "split_l014_teuc " key:ident steps:num : command => liftTermElabM do
  deriveL014Frame (← l014MemberOwner key) false (some steps.getNat)

/-- Derive the frame and mode induction step for the selected recorded member. -/
elab "derive_l014_rec " key:ident : command => liftTermElabM do
  deriveL014Frame (← l014MemberOwner key) true none

/-- Derive the frame induction step for the selected member on any legal cursor. -/
elab "derive_l014_teuc " key:ident : command => liftTermElabM do
  deriveL014Frame (← l014MemberOwner key) false none

/-! ### 5. Direct proofs for `conv_lambdas`, `conv_pis` and the conversion closure writebacks -/

theorem Rec.Engine.conv_lambdas (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_lambdas.index) :
    MBodySpec (L014RecSpec own t₀ env₀ ctx₀)
      (L014RecSpec own t₀ env₀ ctx₀ Engine.conv_lambdas.index x)
      (members Engine.conv_lambdas.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hteuc strict hrec
  rw [show members Engine.conv_lambdas.index = Engine.conv_lambdas.member from
    member_eq% Engine.conv_lambdas.index] at run
  rcases x with ⟨self, vx, vy⟩
  rcases w with ⟨wres, wen⟩
  change TEUCFrame.holds t₀ env₀ ctx₀ (self, vx, vy) at hteuc
  change RecOutStrict.holds strict (self, vx, vy) at hrec
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.member at run
  obtain ⟨⟨res, c, b0, b1, back2⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  obtain ⟨hteucBack, hrecBack⟩ := (hcc Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
    ((vx, vy, self, self.d), PUnit.unit) q
    (res, c, b0, b1, back2) rest hcall').2 hleg ⟨hteuc.1, trivial⟩ strict ⟨hrec.1, trivial⟩
  change Result.ok (res, { (back2 c).2.2.1 with d := self.d }) = Result.ok (wres, wen) at hliftEq
  cases Result.ok_injective hliftEq
  exact ⟨⟨trivial, hteucBack.1, hteucBack.2.1, hteucBack.2.2.1, hteucBack.2.2.2.1, hteucBack.2.2.2.2⟩,
    ⟨(by cases wres <;> trivial), hrecBack⟩⟩

theorem Rec.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014RecSpec own t₀ env₀ ctx₀)
      (L014RecSpec own t₀ env₀ ctx₀ Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hteuc strict hrec
  rw [show members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨v, v1, e, i⟩, ⟨⟩⟩
  have heT : TEUCFrame.holds t₀ env₀ ctx₀ e := hteuc.1
  have heR : HasRecMode strict e := hrec.1
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨r, v2, v3, e1⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  obtain ⟨hteucLoop, hrecLoop⟩ := (hcc Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
    (v, v1, e, i) q (r, v2, v3, e1) rest hcall').2
    hleg ⟨trivial, trivial, heT, trivial⟩ strict ⟨trivial, trivial, heR, trivial⟩
  cases Result.ok_injective hliftEq
  exact ⟨hteucLoop.2.2.2, hrecLoop.2.2.2⟩

theorem Rec.Engine.conv_pis (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_pis.index) :
    MBodySpec (L014RecSpec own t₀ env₀ ctx₀)
      (L014RecSpec own t₀ env₀ ctx₀ Engine.conv_pis.index x)
      (members Engine.conv_pis.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hteuc strict hrec
  rw [show members Engine.conv_pis.index = Engine.conv_pis.member from
    member_eq% Engine.conv_pis.index] at run
  rcases x with ⟨self, vx, vy⟩
  rcases w with ⟨wres, wen⟩
  change TEUCFrame.holds t₀ env₀ ctx₀ (self, vx, vy) at hteuc
  change RecOutStrict.holds strict (self, vx, vy) at hrec
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.member at run
  obtain ⟨⟨res, c, b0, b1, back2⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  obtain ⟨hteucBack, hrecBack⟩ := (hcc Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
    ((vx, vy, self, self.d), PUnit.unit) q
    (res, c, b0, b1, back2) rest hcall').2 hleg ⟨hteuc.1, trivial⟩ strict ⟨hrec.1, trivial⟩
  change Result.ok (res, { (back2 c).2.2.1 with d := self.d }) = Result.ok (wres, wen) at hliftEq
  cases Result.ok_injective hliftEq
  exact ⟨⟨trivial, hteucBack.1, hteucBack.2.1, hteucBack.2.2.1, hteucBack.2.2.2.1, hteucBack.2.2.2.2⟩,
    ⟨(by cases wres <;> trivial), hrecBack⟩⟩

theorem Rec.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014RecSpec own t₀ env₀ ctx₀)
      (L014RecSpec own t₀ env₀ ctx₀ Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hteuc strict hrec
  rw [show members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨v, v1, e, i⟩, ⟨⟩⟩
  have heT : TEUCFrame.holds t₀ env₀ ctx₀ e := hteuc.1
  have heR : HasRecMode strict e := hrec.1
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨r, v2, v3, e1⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  obtain ⟨hteucLoop, hrecLoop⟩ := (hcc Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
    (v, v1, e, i) q (r, v2, v3, e1) rest hcall').2
    hleg ⟨trivial, trivial, heT, trivial⟩ strict ⟨trivial, trivial, heR, trivial⟩
  cases Result.ok_injective hliftEq
  exact ⟨hteucLoop.2.2.2, hrecLoop.2.2.2⟩

theorem Rec.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014RecSpec own t₀ env₀ ctx₀)
      (L014RecSpec own t₀ env₀ ctx₀ Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hteuc strict hrec
  rw [show members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨vx, vy, vt, i, i1, e, i2, i3, i4, i5⟩, ⟨⟩⟩
  have heT : TEUCFrame.holds t₀ env₀ ctx₀ e := hteuc.1
  have heR : HasRecMode strict e := hrec.1
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨r, e1⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  obtain ⟨hteucLoop, hrecLoop⟩ := (hcc Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
    ({ start := i, «end» := i1 }, e, i2, i3, i4, i5, vx, vy, vt) q (r, e1) rest hcall').2
    hleg ⟨trivial, heT, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ strict
    ⟨trivial, heR, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  cases Result.ok_injective hliftEq
  exact ⟨hteucLoop.2, hrecLoop.2⟩

end Layered.Stateful.EvalPollSim.RecL014
