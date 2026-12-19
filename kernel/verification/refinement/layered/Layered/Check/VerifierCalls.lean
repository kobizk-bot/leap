import Layered.Check.VerdictProvenance
import LeapRefinement.Host.Accessors
import LeapRefinement.Transfer.Twin.Synthetic

/-! Returning verifier subruns for native authorization and recording. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Leap.Refinement.Terms Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Leap.Host.Transfer

private theorem known_lookup_src {ev : env.Environment} {nm : Str}
    {out : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm).eval
      (Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm).entry q =
        Result.ok (out, rest)) :
    synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm = Result.ok out := by
  rw [Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_body] at run
  rw [synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_def]
  obtain ⟨m, get, run⟩ := body_bind_lift_ok run
  have eq : m = ev.name_map := (Result.ok_injective get).symm
  subst m
  rw [get, bind_ok]
  obtain ⟨_, _, lookup, run⟩ := body_bind_ok run
  rw [Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
    (m := ev.name_map) flat legal lookup, bind_ok]
  exact (body_lift_ok run).1

private theorem synthetic_known_resolved_src {ev : env.Environment}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_7 ev).eval
      (Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_7 ev).entry q =
        Result.ok (out, rest)) :
    nbe.Known.resolved synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32 ev =
      Result.ok out := by
  rw [Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [nbe.Known.resolved.eq_def]
  dsimp only [synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32]
  iterate 14
    obtain ⟨_, _, lookup, run⟩ := body_bind_ok run
    rw [known_lookup_src flat legal lookup, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ lookup
    replace legal := allReplies_suffix (pre ▸ legal)
  exact (body_lift_ok run).1

private theorem synthetic_known_src {ev : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.synthetic.known ev ctx).eval
      (Twin.Body.Kernel.synthetic.known ev ctx).entry q = Result.ok (out, rest)) :
    synthetic.known ev ctx = Result.ok out := by
  rw [Twin.Body.Kernel.synthetic.known.eq_body] at run
  rw [synthetic.known.eq_def]
  by_cases live : ctx.live = true
  · rw [ite_eq_left live]
    exact synthetic_known_resolved_src flat legal ((body_dite_pos live).symm.trans run)
  · rw [ite_eq_right live]
    exact (body_lift_ok ((body_dite_neg live).symm.trans run)).1

theorem nbe.Known.new_src {ev : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.new ev ctx).eval
      (Twin.Body.Kernel.nbe.Known.new ev ctx).entry q = Result.ok (out, rest)) :
    nbe.Known.new ev ctx = Result.ok out := by
  rw [Twin.Body.Kernel.nbe.Known.new.eq_body] at run
  exact synthetic_known_src flat legal run

end Leap.Host.Transfer

namespace Layered.Check

private abbrev VerifierIn := Twin.Body.Kernel.native.authorized.In
private abbrev VerifierOut := Twin.Body.Kernel.native.authorized.Out

private abbrev VerifyRow (ev : env.Environment) (n : U32) : Prop :=
  ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d

private def verifierRowSpec (owner : Option InputId) : ∀ i, VerifierIn i →
    Cursor pureSignature → VerifierOut i → Cursor pureSignature → Prop
  | ⟨1, _⟩, input, q, out, _ =>
    AllReplies (LegalReply pureClosures owner) q →
    (∀ fm, (alloc.sync.Arc.deref input.2.1.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    out.1 = true → VerifyRow input.2.1 input.2.2.2.2
  | _, _, _, _, _ => True

private theorem verifierRow_member (owner : Option InputId) :
    ∀ i x, MBodySpec (verifierRowSpec owner) (verifierRowSpec owner i x)
      (Twin.Body.Kernel.native.authorized.members i x)
  | ⟨0, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨1, _⟩, input => by
    change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at input
    rcases input with ⟨t, ev, ctx, vs, n⟩
    intro calls _ q out rest run legal flat yes
    change VerifyRow ev n
    change MBody.evalWith calls (Twin.Body.Kernel.native.verify.member (t, ev, ctx, vs, n)) _ q = .ok (out, rest) at run
    unfold Twin.Body.Kernel.native.verify.member at run
    dsimp only at run
    have refuse {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
        (bad : (MBody.lift (Result.ok (false, t₀, vs₀))).evalWith calls (MBody.lift (Result.ok (false, t₀, vs₀))).entry q₀ = .ok (out, rest)) : False := by
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
      have impossible := congrArg Prod.fst (Result.ok_injective eq)
      exact Bool.false_ne_true (impossible.trans yes)
    obtain ⟨spell, afterName, nameRun, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok nameRun)
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨text, _, run⟩ := bind_lift_ok run
    obtain ⟨op, _, run⟩ := bind_lift_ok run
    cases op with
    | none => exact (refuse run).elim
    | some op =>
      obtain ⟨map, selected, run⟩ := bind_lift_ok run
      have same : map = alloc.sync.Arc.deref ev.decls := by
        simpa [env.Environment.impl.decls] using (Result.ok_injective selected).symm
      subst map
      obtain ⟨row, _, read, run⟩ := bind_body_ok run
      have found := Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl flat legal read
      cases row with
      | none => exact (refuse run).elim
      | some row =>
        obtain ⟨_, deref, run⟩ := bind_lift_ok run
        obtain rfl := Result.ok_injective deref
        obtain ⟨empty, args, run⟩ := bind_lift_ok run
        by_cases noParams : empty = true
        · replace run := (evalWith_dite_pos noParams).symm.trans run
          obtain ⟨_, deref, run⟩ := bind_lift_ok run
          obtain rfl := Result.ok_injective deref
          by_cases isUnsafe : (alloc.sync.Arc.deref row).unsafe_ = true
          · exact (refuse ((evalWith_dite_pos isUnsafe).symm.trans run)).elim
          · replace run := (evalWith_dite_neg isUnsafe).symm.trans run
            obtain ⟨_, deref, run⟩ := bind_lift_ok run
            obtain rfl := Result.ok_injective deref
            by_cases isPartial : (alloc.sync.Arc.deref row).partial = true
            · exact (refuse ((evalWith_dite_pos isPartial).symm.trans run)).elim
            · subst empty
              refine ⟨row, found, ?_, Bool.eq_false_iff.mpr isUnsafe, Bool.eq_false_iff.mpr isPartial⟩
              change Result.ok (alloc.sync.Arc.deref row).params.val.isEmpty = Result.ok true at args
              simpa [alloc.sync.Arc.deref] using Result.ok_injective args
        · exact (refuse ((evalWith_dite_neg noParams).symm.trans run)).elim
  | ⟨2, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨i + 3, h⟩, _ => absurd h (by omega)

theorem NativeVerifierRun.queryRow {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs after : NativeVerdicts} {n : U32}
    {owner : Option InputId} {used : Cursor pureSignature} {rows : U32 → Option env.Decl}
    (envOK : EnvOK t ev ctx rows) (receipt : NativeVerifierRun t ev ctx vs n out after owner used) :
    ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d := by
  have run := receipt.returns
  dsimp only at run
  rw [Twin.Body.Kernel.native.verify.eq_body] at run
  have row := Body.mutual_spec (spec := verifierRowSpec owner) _ (verifierRow_member owner)
    1 (t, ev, ctx, vs, n) used (true, out, after) [] run
  exact row receipt.legal envOK.declsFlat rfl

private noncomputable abbrev verdictLookup (vs : NativeVerdicts) (n : U32) : Result (Option Bool) :=
  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 vs n

private noncomputable abbrev verdictInsert (vs : NativeVerdicts) (n : U32) (yes : Bool) :
    Result (Option Bool × NativeVerdicts) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher vs n yes

private def authorizationSpec : ∀ i, VerifierIn i → Cursor pureSignature →
    VerifierOut i → Cursor pureSignature → Prop
  | ⟨0, _⟩, p, q, out, rest =>
    (verdictLookup p.2.2.2.1 p.2.2.2.2 = .ok (some out.1) ∧ out.2.1 = p.1 ∧
      out.2.2 = p.2.2.2.1 ∧ rest = q) ∨
    (verdictLookup p.2.2.2.1 p.2.2.2.2 = .ok none ∧
      ∃ vs' previous,
        let body := Twin.Body.Kernel.native.verify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        body.eval body.entry q = .ok ((out.1, out.2.1, vs'), rest) ∧
          verdictInsert vs' p.2.2.2.2 out.1 = .ok (previous, out.2.2))
  | _, _, _, _, _ => True

private theorem authorization_member :
    ∀ i x, MBodySpec (fun j a q w mid =>
      let body := Body.mutual Twin.Body.Kernel.native.authorized.members j a
      body.eval body.entry q = .ok (w, mid) ∧ authorizationSpec j a q w mid)
      (authorizationSpec i x) (Twin.Body.Kernel.native.authorized.members i x)
  | ⟨0, _⟩, input => by
    change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at input
    rcases input with ⟨t, ev, ctx, vs, n⟩
    intro calls ih q out rest run
    change (Twin.Body.Kernel.native.authorized.member (t, ev, ctx, vs, n)).evalWith calls _ q =
      .ok (out, rest) at run
    unfold Twin.Body.Kernel.native.authorized.member at run
    dsimp only at run
    obtain ⟨cached, found, run⟩ := bind_lift_ok run
    cases cached with
    | some yes =>
      obtain ⟨returned, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective returned
      exact .inl ⟨found, rfl, rfl, same⟩
    | none =>
      dsimp only at run
      obtain ⟨⟨yes, t', vs'⟩, mid, checked, insert⟩ := MBody.evalWith_bind_ok run
      have actual := (ih (1 : Fin 3) (t, ev, ctx, vs, n) q (yes, t', vs') mid
        (MBody.evalWith_call_ok checked)).1
      obtain ⟨insertResult, sameRest⟩ := MBody.evalWith_lift_ok insert
      obtain ⟨⟨previous, after⟩, updated, done⟩ := bind_eq_ok insertResult
      cases Result.ok_injective done
      exact .inr ⟨found, vs', previous, sameRest.symm ▸ actual, updated⟩
  | ⟨1, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨2, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨i + 3, h⟩, _ => absurd h (by omega)

theorem nativeAuthorized_callsP {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {yes : Bool} {q rest : Cursor pureSignature}
    (run : let body := Twin.Body.Kernel.native.authorized t ev ctx vs n
      body.eval body.entry q = .ok ((yes, t', after), rest)) :
    (verdictLookup vs n = .ok (some yes) ∧ t' = t ∧ after = vs ∧ rest = q) ∨
    (verdictLookup vs n = .ok none ∧
      ∃ vs' previous,
        let body := Twin.Body.Kernel.native.verify t ev ctx vs n
        body.eval body.entry q = .ok ((yes, t', vs'), rest) ∧
          verdictInsert vs' n yes = .ok (previous, after)) := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.authorized.eq_body] at run
  exact Body.mutual_spec_of_runs (spec := authorizationSpec) _ authorization_member
    0 (t, ev, ctx, vs, n) q (yes, t', after) rest run

private abbrev KnownFlat (ev : env.Environment) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev VerifyLoopResult :=
  (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)

-- Unfolding the generated verifier exposes every refusal before its dependency loop.
/-- A positive verification reaches the dependency loop for the operation read from the root spelling. -/
theorem nativeVerify_dependencies_startP {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs after : NativeVerdicts} {n : U32}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
      body.eval body.entry q = .ok ((true, out, after), rest)) :
    ∃ spelling text op closure deps afterName afterRow beforeLoop,
      (let body := Twin.Body.Kernel.native.spelling ev n
       body.eval body.entry q = .ok (spelling, afterName)) ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref spelling = .ok text ∧
      native.Op.of text = .ok (some op) ∧
      AllReplies (LegalReply pureClosures owner) afterRow ∧
      (let body := Twin.Body.Kernel.native.Closure.of t ev n
       body.eval body.entry afterRow = .ok (some closure, beforeLoop)) ∧
      op.dependencies = .ok deps ∧
      AllReplies (LegalReply pureClosures owner) beforeLoop ∧
      (let body := Twin.Body.Kernel.native.verify_loop t ev ctx vs n op closure deps 0#usize
       body.eval body.entry beforeLoop = .ok (.inr (true, out, after), rest)) := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.verify.eq_body] at run
  obtain ⟨calls, actual, run⟩ := Body.mutual_local_run _ run
  change (Twin.Body.Kernel.native.verify.member (t, ev, ctx, vs, n)).evalWith calls _ q =
    .ok ((true, out, after), rest) at run
  unfold Twin.Body.Kernel.native.verify.member at run
  dsimp only at run
  have refuse {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (false, t₀, vs₀))).evalWith calls
        (MBody.lift (Result.ok (false, t₀, vs₀))).entry q₀ = .ok ((true, out, after), rest)) : False := by
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
    exact Bool.false_ne_true (congrArg Prod.fst (Result.ok_injective eq))
  obtain ⟨spelling, afterName, nameRun, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ nameRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨text, deref, run⟩ := bind_lift_ok run
  obtain ⟨op, recognized, run⟩ := bind_lift_ok run
  cases op with
  | none => exact (refuse run).elim
  | some op =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨row, afterRow, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    have legal := allReplies_suffix (cut ▸ legal)
    cases row with
    | none => exact (refuse run).elim
    | some row =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨empty, _, run⟩ := bind_lift_ok run
      by_cases params : empty = true
      · replace run := (evalWith_dite_pos params).symm.trans run
        obtain ⟨d, _, run⟩ := bind_lift_ok run
        by_cases isUnsafe : d.unsafe_ = true
        · exact (refuse ((evalWith_dite_pos isUnsafe).symm.trans run)).elim
        · replace run := (evalWith_dite_neg isUnsafe).symm.trans run
          obtain ⟨d, _, run⟩ := bind_lift_ok run
          by_cases isPartial : d.partial = true
          · exact (refuse ((evalWith_dite_pos isPartial).symm.trans run)).elim
          · replace run := (evalWith_dite_neg isPartial).symm.trans run
            obtain ⟨_, _, run⟩ := bind_lift_ok run
            obtain ⟨isDefinition, _, run⟩ := bind_lift_ok run
            by_cases definition : isDefinition = true
            · replace run := (evalWith_dite_pos definition).symm.trans run
              obtain ⟨closure, beforeLoop, closed, run⟩ := bind_body_ok run
              obtain ⟨_, cut⟩ := body_prefix _ _ closed
              have legalBefore := allReplies_suffix (cut ▸ legal)
              cases closure with
              | none => exact (refuse run).elim
              | some closure =>
                obtain ⟨deps, dependencies, run⟩ := bind_lift_ok run
                obtain ⟨loop, _, loopRun, finish⟩ := MBody.evalWith_bind_ok run
                obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
                rcases loop with ⟨t', vs'⟩ | verdict
                · exact (Bool.false_ne_true (congrArg Prod.fst (Result.ok_injective done))).elim
                · obtain rfl := Result.ok_injective done
                  exact ⟨spelling, text, op, closure, deps, afterName, afterRow, beforeLoop, nameRun, deref,
                    recognized, legal, closed, dependencies, legalBefore,
                    actual (2 : Fin 3) (t, ev, ctx, vs, n, op, closure, deps, 0#usize) beforeLoop _ _
                      (MBody.evalWith_call_ok loopRun)⟩
            · exact (refuse ((evalWith_dite_neg definition).symm.trans run)).elim
      · exact (refuse ((evalWith_dite_neg params).symm.trans run)).elim

private abbrev CallRun {α : Type} (body : Body pureSignature α)
    (q : Cursor pureSignature) (out : α) (rest : Cursor pureSignature) : Prop :=
  body.eval body.entry q = .ok (out, rest)

/-- Each named dependency authorizes the handle in its closure, at the preceding call's returned terms and verdicts. -/
inductive NativeDependencyRuns (ev : env.Environment) (ctx : synthetic.Context) (closure : native.Closure) :
    List native.Op → term.Terms → NativeVerdicts → Cursor pureSignature →
      term.Terms → NativeVerdicts → Cursor pureSignature → Prop where
  | nil {t vs q} : NativeDependencyRuns ev ctx closure List.nil t vs q t vs q
  | cons {dep deps t vs q t₁ vs₁ q₁ out after rest text d} :
      dep.spelling = .ok text → closure.get text = .ok (some d) →
      (let body := Twin.Body.Kernel.native.authorized t ev ctx vs d
       body.eval body.entry q = .ok ((true, t₁, vs₁), q₁)) →
      NativeDependencyRuns ev ctx closure deps t₁ vs₁ q₁ out after rest →
      NativeDependencyRuns ev ctx closure (dep :: deps) t vs q out after rest

theorem NativeDependencyRuns.legal {ev : env.Environment} {ctx : synthetic.Context} {closure : native.Closure}
    {deps : List native.Op} {t out : term.Terms} {vs after : NativeVerdicts}
    {q rest : Cursor pureSignature} {owner : Option InputId}
    (calls : NativeDependencyRuns ev ctx closure deps t vs q out after rest)
    (legal : AllReplies (LegalReply pureClosures owner) q) :
    AllReplies (LegalReply pureClosures owner) rest := by
  induction calls with
  | nil => exact legal
  | cons _ _ authorized _ ih =>
    obtain ⟨_, cut⟩ := body_prefix _ _ authorized
    exact ih (allReplies_suffix (cut ▸ legal))

/-- A positive dependency loop consists of its ordered authorization runs and the terminal verifier step. -/
theorem nativeVerifyLoop_dependenciesP {ev : env.Environment} {ctx : synthetic.Context} {n : U32}
    {op : native.Op} {closure : native.Closure} {deps : Slice native.Op}
    {out : term.Terms} {after : NativeVerdicts} {rest : Cursor pureSignature}
    (i : Usize) (t : term.Terms) (vs : NativeVerdicts) (q : Cursor pureSignature)
    (run : let body := Twin.Body.Kernel.native.verify_loop t ev ctx vs n op closure deps i
      body.eval body.entry q = .ok (.inr (true, out, after), rest)) :
    ∃ j entry maps cursor, ¬ j < deps.len ∧
      NativeDependencyRuns ev ctx closure (deps.val.drop i.val) t vs q entry maps cursor ∧
      (let body := Twin.Body.Kernel.native.verify_loop entry ev ctx maps n op closure deps j
       body.eval body.entry cursor = .ok (.inr (true, out, after), rest)) := by
  by_cases more : i < deps.len
  · have localRun := run
    dsimp only at localRun
    rw [Twin.Body.Kernel.native.verify_loop.eq_body] at localRun
    obtain ⟨oracle, actual, localRun⟩ := Body.mutual_local_run _ localRun
    change (Twin.Body.Kernel.native.verify_loop.member (t, ev, ctx, vs, n, op, closure, deps, i)).evalWith
      oracle _ q = .ok (.inr (true, out, after), rest) at localRun
    unfold Twin.Body.Kernel.native.verify_loop.member at localRun
    dsimp only at localRun
    replace localRun := (evalWith_dite_pos more).symm.trans localRun
    obtain ⟨dep, indexed, localRun⟩ := bind_lift_ok localRun
    obtain ⟨text, spelling, localRun⟩ := bind_lift_ok localRun
    obtain ⟨target, lookup, localRun⟩ := bind_lift_ok localRun
    cases target with
    | none =>
      obtain ⟨refused, _⟩ := MBody.evalWith_lift_ok localRun
      cases Result.ok_injective refused
    | some target =>
      obtain ⟨⟨b, t₁, vs₁⟩, q₁, launched, localRun⟩ := MBody.evalWith_bind_ok localRun
      cases b with
      | false =>
        replace localRun := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans localRun
        obtain ⟨refused, _⟩ := MBody.evalWith_lift_ok localRun
        cases Result.ok_injective refused
      | true =>
        replace localRun := (evalWith_dite_pos (rfl : true = true)).symm.trans localRun
        have authorized := actual (0 : Fin 3) (t, ev, ctx, vs, target) q _ q₁
          (MBody.evalWith_call_ok launched)
        obtain ⟨next, advanced, again⟩ := bind_lift_ok localRun
        have continued := actual (2 : Fin 3) (t₁, ev, ctx, vs₁, n, op, closure, deps, next) q₁ _ rest
          (MBody.evalWith_call_ok again)
        obtain ⟨bound, depEq⟩ := slice_index_val indexed
        have advance : next.val = i.val + 1 := by
          have eq : i.wrapping_add 1#usize = next := Result.ok_injective advanced
          rw [← eq, usize_wrapping_succ_val i bound deps.property]
        obtain ⟨j, entry, maps, cursor, last, ordered, terminal⟩ :=
          nativeVerifyLoop_dependenciesP next t₁ vs₁ q₁ continued
        refine ⟨j, entry, maps, cursor, last, ?_, terminal⟩
        rw [List.drop_eq_getElem_cons bound, ← depEq]
        exact .cons spelling lookup authorized (by simpa only [advance] using ordered)
  · refine ⟨i, t, vs, q, more, ?_, run⟩
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt more)]
    exact .nil
termination_by deps.val.length - i.val
decreasing_by simp only [advance]; omega

/-- After authorizing its dependencies, a positive verifier checks one operation and rewinds its terms. -/
private abbrev VerifyTail (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (n : U32) (op : native.Op) (closure : native.Closure) (out : term.Terms)
    (q rest : Cursor pureSignature) : Prop :=
  ∃ known nat zero succ mark blank hb en one built boolean checked rewindTerms
    afterKnown beforeEngine afterEngine afterOne afterBool afterOp,
    CallRun (Twin.Body.Kernel.nbe.Known.new ev ctx) q known afterKnown ∧
    known.nat = some nat ∧ known.nat_zero = some zero ∧ known.nat_succ = some succ ∧
    t.checkpoint = .ok mark ∧ native.HEARTBEATS = .ok hb ∧
    CallRun Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default
      afterKnown blank beforeEngine ∧
    CallRun (Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb native.DEPTH)
      beforeEngine en afterEngine ∧
    CallRun (Twin.Body.Kernel.term.Terms.succ en.t 0#u32) afterEngine (one, built) afterOne ∧
    CallRun (Twin.Body.Kernel.native.boolean ev known) afterOne boolean afterBool ∧
    CallRun (Twin.Body.Kernel.native.Verifier.op
      ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ op n ev closure)
      afterBool (some (), checked) afterOp ∧
    (let parts := checked.en.into_parts
     ∃ store, parts = .ok (rewindTerms, store)) ∧
    CallRun (Twin.Body.Kernel.term.Terms.rewind rewindTerms mark) afterOp out rest

private theorem nativeVerifyLoop_tail_finish {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs after : NativeVerdicts} {n : U32} {op : native.Op}
    {closure : native.Closure} {known : nbe.Known} {nat zero succ : U32}
    {mark : term.TermsCheckpoint} {blank : term.Terms} {hb : Std.U64}
    {en : nbe.Engine} {one : U32} {built : term.Terms} {boolean : Option (Std.U32 × Std.U32 × Std.U32)}
    {verdict : Option Unit} {checked : native.Verifier}
    {q afterKnown beforeEngine afterEngine afterOne afterBool afterOp rest : Cursor pureSignature}
    {calls : ∀ i, VerifierIn i → Core Twin.signature (VerifierOut i)}
    (knownRun : CallRun (Twin.Body.Kernel.nbe.Known.new ev ctx) q known afterKnown)
    (hn : known.nat = some nat) (hz : known.nat_zero = some zero) (hs : known.nat_succ = some succ)
    (checkpoint : t.checkpoint = .ok mark) (heartbeats : native.HEARTBEATS = .ok hb)
    (blankRun : CallRun Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default
      afterKnown blank beforeEngine)
    (engineRun : CallRun (Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb native.DEPTH)
      beforeEngine en afterEngine)
    (oneRun : CallRun (Twin.Body.Kernel.term.Terms.succ en.t 0#u32) afterEngine (one, built) afterOne)
    (boolRun : CallRun (Twin.Body.Kernel.native.boolean ev known) afterOne boolean afterBool)
    (opRun : CallRun (Twin.Body.Kernel.native.Verifier.op
      ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ op n ev closure)
      afterBool (verdict, checked) afterOp)
    (run : let b := MBody.bind (MBody.lift checked.en.into_parts) fun parts =>
        MBody.bind (MBody.ofBody (Twin.Body.Kernel.term.Terms.rewind parts.1 mark)) fun rewound =>
        MBody.lift (Result.ok ((.inr (core.option.Option.is_some verdict, rewound, vs)) : VerifyLoopResult))
      b.evalWith calls b.entry afterOp = .ok ((.inr (true, out, after) : VerifyLoopResult), rest)) :
    after = vs ∧ VerifyTail t ev ctx n op closure out q rest := by
  obtain ⟨⟨rewindTerms, store⟩, parts, run⟩ := bind_lift_ok run
  obtain ⟨rewound, _, rewindRun, finish⟩ := bind_body_ok run
  obtain ⟨done, sameCursor⟩ := MBody.evalWith_lift_ok finish
  subst rest
  have output := Sum.inr.inj (Result.ok_injective done)
  obtain ⟨accepted, fields⟩ := Prod.mk.inj output
  obtain ⟨termsEq, mapEq⟩ := Prod.mk.inj fields
  subst out after
  have someVerdict : verdict = some () := by
    cases verdict with
    | none => exact nomatch accepted
    | some u => cases u; rfl
  subst verdict
  exact ⟨rfl, known, nat, zero, succ, mark, blank, hb, en, one, built, boolean, checked, rewindTerms,
    afterKnown, beforeEngine, afterEngine, afterOne, afterBool, afterOp,
    knownRun, hn, hz, hs, checkpoint, heartbeats, blankRun, engineRun, oneRun, boolRun,
    opRun, ⟨store, parts⟩, rewindRun⟩

theorem nativeVerifyLoop_tailP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {op : native.Op} {closure : native.Closure}
    {deps : Slice native.Op} {i : Usize} {q rest : Cursor pureSignature}
    (last : ¬ i < deps.len)
    (run : CallRun (Twin.Body.Kernel.native.verify_loop t ev ctx vs n op closure deps i)
      q (.inr (true, out, after)) rest) :
    after = vs ∧ VerifyTail t ev ctx n op closure out q rest := by
  unfold CallRun at run
  rw [Twin.Body.Kernel.native.verify_loop.eq_body] at run
  obtain ⟨calls, _, run⟩ := Body.mutual_local_run _ run
  change (Twin.Body.Kernel.native.verify_loop.member (t, ev, ctx, vs, n, op, closure, deps, i)).evalWith
    calls _ q = .ok ((.inr (true, out, after) : VerifyLoopResult), rest) at run
  unfold Twin.Body.Kernel.native.verify_loop.member at run
  dsimp only at run
  replace run := (evalWith_dite_neg last).symm.trans run
  have refuse {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (.inl (t₀, vs₀) : VerifyLoopResult))).evalWith calls
        (MBody.lift (Result.ok (.inl (t₀, vs₀) : VerifyLoopResult))).entry q₀ =
        .ok (.inr (true, out, after), rest)) : False := by
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
    cases Result.ok_injective eq
  obtain ⟨known, afterKnown, knownRun, run⟩ := bind_body_ok run
  cases hn : known.nat with
  | none =>
    rw [hn] at run
    exact (refuse run).elim
  | some nat =>
    rw [hn] at run
    cases hz : known.nat_zero with
    | none =>
      rw [hz] at run
      exact (refuse run).elim
    | some zero =>
      rw [hz] at run
      cases hs : known.nat_succ with
      | none =>
        rw [hs] at run
        exact (refuse run).elim
      | some succ =>
        rw [hs] at run
        obtain ⟨mark, checkpoint, run⟩ := bind_lift_ok run
        obtain ⟨unmasked, hmask, run⟩ := bind_lift_ok run
        obtain rfl := Result.ok_injective hmask
        obtain ⟨⟨input, _⟩, beforeEngine, init, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨blank, _, blankRun, init⟩ := bind_body_ok init
        obtain ⟨inputEq, sameBefore⟩ := MBody.evalWith_lift_ok init
        obtain ⟨inputSame, _⟩ := Prod.mk.inj (Result.ok_injective inputEq)
        subst input
        obtain ⟨hb, heartbeats, run⟩ := bind_lift_ok run
        obtain ⟨en, afterEngine, engineRun, run⟩ := bind_body_ok run
        obtain ⟨⟨one, built⟩, afterOne, oneRun, run⟩ := bind_body_ok run
        obtain ⟨boolean, afterBool, boolRun, run⟩ := bind_body_ok run
        obtain ⟨⟨verdict, checked⟩, afterOp, opRun, run⟩ := bind_body_ok run
        exact nativeVerifyLoop_tail_finish knownRun hn hz hs checkpoint heartbeats
          (sameBefore.symm ▸ blankRun) engineRun oneRun boolRun opRun run

theorem nativeVerify_knownNatP {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {owner : Option InputId}
    {q rest : Cursor pureSignature} (flat : KnownFlat ev)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
      body.eval body.entry q = .ok ((true, t', after), rest)) :
    ∃ known nat zero succ, nbe.Known.new ev ctx = .ok known ∧
      known.nat = some nat ∧ known.nat_zero = some zero ∧ known.nat_succ = some succ := by
  obtain ⟨_, _, _, _, _, _, _, before, _, _, _, _, _, _, legalBefore, loop⟩ :=
    nativeVerify_dependencies_startP legal run
  obtain ⟨_, _, _, _, last, deps, terminal⟩ := nativeVerifyLoop_dependenciesP 0#usize t vs before loop
  have legalTerm := deps.legal legalBefore
  obtain ⟨_, known, nat, zero, succ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    knownRun, hn, hz, hs, _⟩ := nativeVerifyLoop_tailP last terminal
  exact ⟨known, nat, zero, succ, Leap.Host.Transfer.nbe.Known.new_src flat legalTerm knownRun, hn, hz, hs⟩

/-- An invariant preserved by each generated authorization is preserved by the recording loop. -/
theorem nativeRecord_loopP {P : term.Terms → NativeVerdicts → Prop}
    {ev : env.Environment} {ctx : synthetic.Context} {ops : Slice U32}
    {t out : term.Terms} {vs after : NativeVerdicts} {i : Usize}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (authorize : ∀ {start next : term.Terms} {before verdicts : NativeVerdicts} {n : U32}
      {accepted : Bool} {q₀ cursor : Cursor pureSignature},
      P start before →
      AllReplies (LegalReply pureClosures owner) q₀ →
      (let body := Twin.Body.Kernel.native.authorized start ev ctx before n
       body.eval body.entry q₀ = .ok ((accepted, next, verdicts), cursor)) →
      P next verdicts)
    (entry : P t vs) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.record_loop ops t ev ctx vs i
      body.eval body.entry q = .ok ((out, after), rest)) :
    P out after := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.record_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice U32 × term.Terms × env.Environment × synthetic.Context × NativeVerdicts × Usize)
      q (out : term.Terms × NativeVerdicts) _ =>
      p.2.2.1 = ev → p.2.2.2.1 = ctx →
      P p.2.1 p.2.2.2.2.1 → AllReplies (LegalReply pureClosures owner) q → P out.1 out.2)
    _ ?_ () _ q (out, after) rest run rfl rfl entry legal
  intro _ ⟨ops, t, ev, ctx, vs, i⟩ calls ih q out rest localRun envEq ctxEq localEntry localLegal
  subst envEq ctxEq
  dsimp only at localRun
  by_cases more : i < ops.len
  · replace localRun := (evalWith_dite_pos more).symm.trans localRun
    obtain ⟨_, _, localRun⟩ := bind_lift_ok localRun
    obtain ⟨⟨_, _, _⟩, mid, step, localRun⟩ := bind_body_ok localRun
    have post := authorize localEntry localLegal step
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    obtain ⟨_, _, localRun⟩ := bind_lift_ok localRun
    exact ih () _ mid out rest (MBody.evalWith_call_ok localRun) rfl rfl post
      (allReplies_suffix (cut ▸ localLegal))
  · replace localRun := (evalWith_dite_neg more).symm.trans localRun
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok localRun
    cases Result.ok_injective eq
    exact localEntry

/-- Recording native verdicts threads the invariant through every authorization subrun. -/
theorem nativeRecord_frameP {P : term.Terms → NativeVerdicts → Prop}
    {ev : env.Environment} {ctx : synthetic.Context} {ops : Slice U32}
    {t out : term.Terms} {vs after : NativeVerdicts}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (authorize : ∀ {start next : term.Terms} {before verdicts : NativeVerdicts} {n : U32}
      {accepted : Bool} {q₀ cursor : Cursor pureSignature},
      P start before →
      AllReplies (LegalReply pureClosures owner) q₀ →
      (let body := Twin.Body.Kernel.native.authorized start ev ctx before n
       body.eval body.entry q₀ = .ok ((accepted, next, verdicts), cursor)) →
      P next verdicts)
    (entry : P t vs) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.record t ev ctx vs ops
      body.eval body.entry q = .ok ((out, after), rest)) :
    P out after := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.record.eq_body] at run
  exact nativeRecord_loopP authorize entry legal run

theorem NativeMatch.natZero {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    ∃ zero, synthetic.resolve ev ctx (toStr "Nat.zero") = Result.ok (some zero) := by
  induction receipt with
  | run _ _ _ envOK _ known resolve _ _ receipt _ =>
    obtain ⟨observed, _, zero, _, returned, _, zeroAt, _⟩ :=
      nativeVerify_knownNatP envOK.nameMapFlat receipt.legal receipt.returns
    have same := Result.ok_injective (known.symm.trans returned)
    exact ⟨zero, resolve 1 _ _ rfl (by change some _ = some (some zero); rw [same, zeroAt])⟩
  | grow _ _ _ _ heads _ _ ih =>
    obtain ⟨zero, read⟩ := ih
    exact ⟨zero, heads _ (by simp [knownTexts]) _ read⟩
  | shrink => assumption

theorem NativeMatch.queryRow {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d := by
  induction receipt with
  | run _ _ _ envOK _ _ _ _ _ receipt _ => exact receipt.queryRow envOK
  | grow _ _ _ _ _ rows _ ih =>
    obtain ⟨d, read, params, safe⟩ := ih
    exact ⟨d, rows.safe read safe, params, safe⟩
  | shrink => assumption

end Layered.Check
