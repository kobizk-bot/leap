import Layered.Check.HintUnpacked
import Layered.Terms.ScopeContract
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.VerifiedInterner
import LeapRefinement.Transfer.Twin.VerifiedLeafScope
import LeapRefinement.Transfer.Twin.Env
import LeapRefinement.Transfer.Twin.Synthetic
import LeapRefinement.Transfer.Twin.FixedInputReplay
import LeapRefinement.Host.Twin.Bodies.L012_1
import LeapRefinement.Host.Twin.Bodies.L014_1

/-! Source replay for building expressions during declaration validation. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Stateful

set_option hygiene false in
local macro "nodeInsert" : tactic => `(tactic| (
  dsimp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨_, _, insert, run⟩ := body_bind_ok run
  have source := scope_backend.TermHints.insert_src legal insert
  rw [source, bind_ok]
  exact (body_lift_ok run).1
))

set_option hygiene false in
local macro "prepareNodeLookup" : tactic => `(tactic| (
  obtain ⟨_, len, run⟩ := body_bind_lift_ok run
  rw [len, bind_ok]
  obtain ⟨valid, children, run⟩ := body_bind_lift_ok run
  rw [children, bind_ok]
  by_cases childrenBefore : valid = true
  on_goal 2 =>
    rw [ite_eq_right childrenBefore]
    exact (body_lift_ok ((body_dite_neg childrenBefore).symm.trans run)).1
  rw [ite_eq_left childrenBefore]
  replace run := (body_dite_pos childrenBefore).symm.trans run
  obtain ⟨_, hashRun, run⟩ := body_bind_lift_ok run
  rw [hashRun, bind_ok]
  obtain ⟨lookup, _, search, run⟩ := body_bind_ok run
  refine (bind_ok_of (a := lookup) ?_).trans ?_
  on_goal 1 =>
    obtain ⟨_, includeRun, search⟩ := body_bind_lift_ok search
    rw [includeRun, bind_ok]
    obtain ⟨_, _, find, search⟩ := body_bind_ok search
    rw [scope_backend.Storage.find_hinted_src wf.packed wf.extra wf.level_args wf.nats wf.strs legal find, bind_ok]
    exact (body_lift_ok search).1
  obtain ⟨_, preLookup⟩ := body_prefix _ _ search
  replace legal := allReplies_suffix (preLookup ▸ legal)
  cases lookup <;> try exact (body_lift_ok run).1
))

set_option hygiene false in
/-- The non-free branch of `Storage.node`: the hinted lookup, then the inline or slow write. -/
local macro "nodeArm" : tactic => `(tactic| (
  rw [Twin.Body.Kernel.scope_backend.Storage.node.eq_body] at run
  rw [scope_backend.Storage.node.eq_def]
  dsimp only [↓reduceIte, ↓reduceDIte] at run ⊢
  prepareNodeLookup
  all_goals
    dsimp only at run ⊢
    obtain ⟨⟨inlineResult, sc⟩, midInline, pushInline, run⟩ := body_bind_ok run
    have inlineSource := scope_backend.Storage.try_push_inline_src
      wf.packed wf.wide_masks wf.free_bounds legal pushInline
    rw [inlineSource, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, preInline⟩ := body_prefix _ _ pushInline
    replace legal := allReplies_suffix (preInline ▸ legal)
    obtain ⟨phase, midPhase, push, run⟩ := body_bind_ok run
    cases inlineResult with
    | none =>
      have same : sc = s := Layered.Terms.try_push_inline_spec wf inlineSource
      subst sc
      dsimp only at push ⊢
      obtain ⟨⟨result, sc⟩, midSlow, pushSlow, push⟩ := body_bind_ok push
      have slowSource := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal pushSlow
      simp only [Aeneas.Std.bind_assoc]
      rw [slowSource, bind_ok]
      obtain ⟨_, prePhase⟩ := body_prefix _ _ pushSlow
      replace legal := allReplies_suffix (prePhase ▸ legal)
      cases result
      all_goals
        simp only [Aeneas.Std.uncurry_apply_pair] at push ⊢
        obtain ⟨resultEq, rfl⟩ := body_lift_ok push
        have phaseEq := (Result.ok_injective resultEq).symm
        subst phase
        simp only [bind_ok, ite_true, Aeneas.Std.uncurry_apply_pair]
      · exact (body_lift_ok run).1
      · nodeInsert
    | some res =>
      dsimp only at push ⊢
      cases res
      all_goals
        obtain ⟨resultEq, rfl⟩ := body_lift_ok push
        have phaseEq := (Result.ok_injective resultEq).symm
        subst phase
        simp only [bind_ok, ite_true, Aeneas.Std.uncurry_apply_pair]
      · exact (body_lift_ok run).1
      · nodeInsert
))

private theorem scope_backend.Storage.node_bound_src {a : U32}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Bound a) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Bound a) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Bound a) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_sort_src {a : U32}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Sort a) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Sort a) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Sort a) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_const_src {a : U32} {us : expr_ast.universe_args.UniverseArgs}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Const a us) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Const a us) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Const a us) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_app_src {a b : U32}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.App a b) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.App a b) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.App a b) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_lam_src {a b : U32}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Lam a b) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Lam a b) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Lam a b) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_pi_src {a b : U32}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Pi a b) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Pi a b) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Pi a b) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_let_src {a b c : U32}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Let a b c) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Let a b c) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Let a b c) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_proj_src {a b c : U32}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Proj a b c) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Proj a b c) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Proj a b c) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_nat_src {a : alloc.sync.Arc num_bigint.biguint.BigUint}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Nat a) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Nat a) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Nat a) leaf true = Result.ok out := by
  nodeArm

private theorem scope_backend.Storage.node_str_src {a : alloc.sync.Arc String}
    {s : scope_backend.Storage} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s (.Str a) leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s (.Str a) leaf true).entry q =
        Result.ok (out, rest)) :
    s.node (.Str a) leaf true = Result.ok out := by
  nodeArm

/-- Replay a node write: the free-variable branch, or the shared hinted write path. -/
private theorem scope_backend.Storage.node_src
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).entry q = Result.ok (out, rest)) :
    s.node node leaf true = Result.ok out := by
  cases node
  case Free _ =>
    rw [Twin.Body.Kernel.scope_backend.Storage.node.eq_body] at run
    rw [scope_backend.Storage.node.eq_def]
    exact scope_backend.Storage.free_variable_src wf.packed legal run
  case Bound => exact scope_backend.Storage.node_bound_src wf legal run
  case «Sort» => exact scope_backend.Storage.node_sort_src wf legal run
  case Const => exact scope_backend.Storage.node_const_src wf legal run
  case App => exact scope_backend.Storage.node_app_src wf legal run
  case Lam => exact scope_backend.Storage.node_lam_src wf legal run
  case Pi => exact scope_backend.Storage.node_pi_src wf legal run
  case Let => exact scope_backend.Storage.node_let_src wf legal run
  case Proj => exact scope_backend.Storage.node_proj_src wf legal run
  case Nat => exact scope_backend.Storage.node_nat_src wf legal run
  case Str => exact scope_backend.Storage.node_str_src wf legal run

/-- Replay an artifact node write with scratch hint maps and an optional packed hint index. -/
theorem scope_backend.Storage.construct_artifact_src
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.construct_artifact s node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.construct_artifact s node leaf).entry q =
        Result.ok (out, rest)) :
    s.construct_artifact node leaf = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.construct_artifact.eq_body] at run
  exact scope_backend.Storage.node_src wf legal run

private theorem scope_backend.Storage.construct_src {s : scope_backend.Storage} {node : expr_ast.Node}
    {source : verified_arena.Arena level_ast.Univ}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (terms : TermStoreWF s) (levels : ArenaWF source)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.construct s node source).eval
      (Twin.Body.Kernel.scope_backend.Storage.construct s node source).entry q = Result.ok (out, rest)) :
    s.construct node source = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.construct.eq_body] at run
  rw [scope_backend.Storage.construct.eq_def]
  obtain ⟨_, length, run⟩ := body_bind_lift_ok run
  obtain ⟨valid, bounds, run⟩ := body_bind_lift_ok run
  rw [length, bind_ok, bounds, bind_ok]
  by_cases inRange : valid = true
  · rw [ite_eq_left inRange]
    replace run := (body_dite_pos inRange).symm.trans run
    obtain ⟨_, _, params, run⟩ := body_bind_ok run
    rw [verified_leaf_scope.parameters_src levels legal params, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ params
    exact scope_backend.Storage.node_src terms (allReplies_suffix (pre ▸ legal)) run
  · rw [ite_eq_right inRange]
    exact (body_lift_ok ((body_dite_neg inRange).symm.trans run)).1

/-- Replay a term write using the occupied arenas and the packed hint index. -/
theorem term.Terms.node_src {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    t.node node = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.node.eq_body] at run
  rw [term.Terms.node.eq_def]
  obtain ⟨⟨_, _⟩, _, construct, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.construct_src terms levels legal construct, bind_ok]
  exact (body_lift_ok run).1

/-- Replay the write of a constant expression with its universe arguments. -/
theorem term.Terms.constant_src {t : term.Terms} {nm : U32} {us : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.constant t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant t nm us).entry q = Result.ok (out, rest)) :
    t.constant nm us = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.constant.eq_body] at run
  rw [term.Terms.constant.eq_def]
  obtain ⟨_, args, run⟩ := body_bind_lift_ok run
  rw [args, bind_ok]
  exact term.Terms.node_src terms levels legal run

set_option hygiene false in
local macro "read_bound_lift" : tactic => `(tactic| (
  obtain ⟨_, source, run⟩ := bind_lift_ok run
  refine (bind_ok_of source).trans ?_
))

set_option hygiene false in
local macro "record_bound_hint" : tactic => `(tactic| (
  obtain ⟨_, _, record, run⟩ := bind_body_ok run
  have source := scope_backend.TermHints.insert_src legal record
  refine (bind_ok_of source).trans ?_
  exact (MBody.evalWith_lift_ok run).1
))

set_option hygiene false in
local macro "with_bound_slot " body:tacticSeq : tactic => `(tactic| (
  read_bound_lift
  obtain ⟨idx, slot, run⟩ := bind_lift_ok run
  refine (bind_ok_of slot).trans ?_
  cases idx with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some index => $body
))

private theorem intern_bound_loop_src {s : scope_backend.Storage} {next : Option U32}
    {i tag : U32} {hash : U64} {out : Option U32 × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0 next s i hash tag).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0 next s i hash tag).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0.eq_body] at run
  let spec (_ : Unit) (p : Option U32 × scope_backend.Storage × U32 × U64 × U32)
      (q : Cursor pureSignature) (out : Option U32 × scope_backend.Storage) (finish : Cursor pureSignature) :=
    let (next, s, i, hash, tag) := p
    (∃ used, q = used ++ finish) ∧
      (TermStoreWF s →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok out)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (next, s, i, hash, tag) q out rest run).2 wf legal
  intro _ ⟨next, s, i, hash, tag⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  rw [scope_backend.Storage.intern_bound_loop0.eq_def]
  cases next with
  | some id =>
    dsimp only at run ⊢
    obtain ⟨j, cast, run⟩ := bind_lift_ok run
    rw [cast, bind_ok]
    obtain ⟨cell, _, read, run⟩ := bind_body_ok run
    have readSource : scope_backend.Storage.try_packed_uncached s j = Result.ok cell :=
      scope_backend.Storage.try_packed_uncached_src wf.packed.base legal read
    rw [readSource, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨matchResult, source, run⟩ := bind_lift_ok run
    refine (bind_ok_of source).trans ?_
    cases matchResult with
    | inr _ => exact (MBody.evalWith_lift_ok run).1
    | inl _ =>
      obtain ⟨_, _, previous, run⟩ := bind_body_ok run
      rw [verified_interner.Interner.get_U32_src legal previous, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ previous
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨next, copied, run⟩ := bind_lift_ok run
      rw [copied, bind_ok]
      exact (ih () (next, s, i, hash, tag) _ _ _ (MBody.evalWith_call_ok run)).2 wf legal
  | none =>
    dsimp only at run ⊢
    obtain ⟨hints, loaded, run⟩ := bind_lift_ok run
    rw [loaded, bind_ok]
    obtain ⟨route, mid, inspect, run⟩ := MBody.evalWith_bind_ok run
    refine (bind_ok_of (a := route) ?_).trans ?_
    · cases hints with
      | none => exact (MBody.evalWith_lift_ok inspect).1
      | some packedHints =>
        dsimp only at inspect ⊢
        obtain ⟨_, deref, inspect⟩ := bind_lift_ok inspect
        rw [deref, bind_ok]
        obtain ⟨_, candidates, inspect⟩ := bind_lift_ok inspect
        rw [candidates, bind_ok]
        obtain ⟨hit, _, scan, inspect⟩ := bind_body_ok inspect
        rw [scope_backend.Storage.intern_bound_loop0_loop0_src wf.packed.base legal scan, bind_ok]
        cases hit <;> exact (MBody.evalWith_lift_ok inspect).1
    · obtain ⟨_, pre⟩ := member_prefix
        (fun i x q w mid call => (ih i x q w mid call).1) _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases route with
      | inr out => exact (MBody.evalWith_lift_ok run).1
      | inl _ =>
        by_cases small : i < 31#u32
        · rw [ite_eq_left small]
          replace run := (evalWith_dite_pos small).symm.trans run
          with_bound_slot
            iterate 4 read_bound_lift
            record_bound_hint
        · rw [ite_eq_right small]
          replace run := (evalWith_dite_neg small).symm.trans run
          by_cases wide : i < 64#u32
          · rw [ite_eq_left wide]
            replace run := (evalWith_dite_pos wide).symm.trans run
            with_bound_slot
              iterate 2 read_bound_lift
              obtain ⟨wid, cast, run⟩ := bind_lift_ok run
              rw [cast, bind_ok]
              cases wid with
              | none => exact (MBody.evalWith_lift_ok run).1
              | some w =>
                read_bound_lift
                obtain ⟨limit, compute, run⟩ := bind_lift_ok run
                rw [compute, bind_ok]
                by_cases full : w ≥ limit
                · rw [ite_eq_left full]
                  exact (MBody.evalWith_lift_ok ((evalWith_dite_pos full).symm.trans run)).1
                · rw [ite_eq_right full]
                  replace run := (evalWith_dite_neg full).symm.trans run
                  iterate 7 read_bound_lift
                  record_bound_hint
          · rw [ite_eq_right wide]
            replace run := (evalWith_dite_neg wide).symm.trans run
            read_bound_lift
            obtain ⟨limit, compute, run⟩ := bind_lift_ok run
            rw [compute, bind_ok]
            by_cases inline : i < limit
            · rw [ite_eq_left inline]
              replace run := (evalWith_dite_pos inline).symm.trans run
              with_bound_slot
                iterate 3 read_bound_lift
                record_bound_hint
            · rw [ite_eq_right inline]
              replace run := (evalWith_dite_neg inline).symm.trans run
              obtain ⟨⟨idx, storage⟩, _, slow, run⟩ := bind_body_ok run
              have source := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal slow
              refine (bind_ok_of source).trans ?_
              simp only [Aeneas.Std.uncurry_apply_pair]
              obtain ⟨_, pre⟩ := body_prefix _ _ slow
              replace legal := allReplies_suffix (pre ▸ legal)
              cases idx with
              | none => exact (MBody.evalWith_lift_ok run).1
              | some index => record_bound_hint

/-- Replay bound-variable interning on a well-formed term store. -/
private theorem scope_backend.Storage.intern_bound_src {s : scope_backend.Storage} {i : U32}
    {out : Option U32 × scope_backend.Storage} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_bound s i).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_bound s i).entry q = Result.ok (out, rest)) :
    s.intern_bound i = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_bound.eq_body] at run
  rw [scope_backend.Storage.intern_bound.eq_def]
  iterate 3
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨_, _, heads, run⟩ := body_bind_ok run
  rw [verified_interner.Interner.get_U32_src legal heads, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ heads
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
  rw [copied, bind_ok]
  exact intern_bound_loop_src wf legal run

private theorem binary_inline_hint_frame {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {out : Option (Option U32) × scope_backend.Storage}
    (call : s.push_binary_inline kind binder a b = Result.ok out) :
    out.2.hints = s.hints ∧ (out.1 = none → out.2 = s) := by
  obtain ⟨value, out⟩ := out
  refine ⟨(Layered.Terms.push_binary_inline_hints call).1, fun none => ?_⟩
  subst none
  exact Layered.Terms.push_binary_inline_none call

private abbrev BinaryScanArgs :=
  scope_backend.Storage × scope_backend.PackedKind × Bool × U64 × U32 × U32 × Usize × U64 × U32 × Bool × Option U32

private abbrev BinaryScanOut := Sum (Option U32 × scope_backend.Storage) (U32 × scope_backend.Storage)

private abbrev BinaryPush := Sum (scope_backend.Storage × U32) (Option U32 × scope_backend.Storage)

private noncomputable def binaryPush (kind : scope_backend.PackedKind) (a b : U32)
    (inlineResult : Option (Option U32)) (store : scope_backend.Storage) : Result BinaryPush := do
  match inlineResult with
  | none =>
    let node : expr_ast.Node ← match kind with
      | .App => Result.ok (.App a b)
      | .Lam => Result.ok (.Lam a b)
      | _ => Result.ok (.Pi a b)
    let (found, store') ← store.push_node_slow node false
    match found with
    | some index => Result.ok (.inl (store', index))
    | none => Result.ok (.inr (none, store'))
  | some found =>
    match found with
    | some index => Result.ok (.inl (store, index))
    | none => Result.ok (.inr (none, store))

private theorem intern_binary_loop_src {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {word hash : U64} {a b tag : U32} {len : Usize} {inc : Bool} {next : Option U32}
    {out : BinaryScanOut} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0 s kind binder word a b len hash tag inc next).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0 s kind binder word a b len hash tag inc next).entry q =
        Result.ok (out, rest)) :
    s.intern_binary_loop0 kind binder word a b len hash tag inc next = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0.eq_body] at run
  let spec (_ : Unit) (p : BinaryScanArgs) (q : Cursor pureSignature) (out : BinaryScanOut) (finish : Cursor pureSignature) :=
    let (s, kind, binder, word, a, b, len, hash, tag, inc, next) := p
    (∃ used, q = used ++ finish) ∧
      (TermStoreWF s →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        s.intern_binary_loop0 kind binder word a b len hash tag inc next = Result.ok out)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, kind, binder, word, a, b, len, hash, tag, inc, next)
    q out rest run).2 wf legal
  intro _ ⟨s, kind, binder, word, a, b, len, hash, tag, inc, next⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  rw [scope_backend.Storage.intern_binary_loop0.eq_def]
  obtain ⟨route, _, work, finish⟩ := MBody.evalWith_bind_ok run
  cases next with
  | some id =>
    dsimp only at work ⊢
    obtain ⟨idx, cast, work⟩ := bind_lift_ok work
    rw [cast, bind_ok]
    obtain ⟨cell, _, read, work⟩ := bind_body_ok work
    have readSource : scope_backend.Storage.try_packed_uncached s idx = Result.ok cell :=
      scope_backend.Storage.try_packed_uncached_src wf.packed.base legal read
    rw [readSource, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨matched, cmp, work⟩ := bind_lift_ok work
    refine (bind_bind_ok_of cmp).trans ?_
    cases matched with
    | inr _ =>
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
      refine (bind_ok_of eq).trans ?_
      cases Result.ok_injective eq
      exact (MBody.evalWith_lift_ok finish).1
    | inl _ =>
      obtain ⟨_, _, prev, work⟩ := bind_body_ok work
      rw [verified_interner.Interner.get_U32_src legal prev, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ prev
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
      obtain ⟨next, _, routeEq⟩ := bind_eq_ok eq
      refine (bind_ok_of eq).trans ?_
      cases Result.ok_injective routeEq
      exact (ih () (s, kind, binder, word, a, b, len, hash, tag, inc, next) _ _ _
        (MBody.evalWith_call_ok finish)).2 wf legal
  | none =>
    dsimp only at work ⊢
    obtain ⟨cache, afterLookup, lookup, afterCache⟩ := MBody.evalWith_bind_ok work
    refine (bind_bind_ok_of (a := cache) ?_).trans ?_
    · by_cases useBase : inc = true
      · rw [ite_eq_left useBase]
        replace lookup := (evalWith_dite_pos useBase).symm.trans lookup
        obtain ⟨opts, view, lookup⟩ := bind_lift_ok lookup
        rw [view, bind_ok]
        cases opts with
        | none => exact (MBody.evalWith_lift_ok lookup).1
        | some packedHints =>
          dsimp only at lookup ⊢
          obtain ⟨_, node, lookup⟩ := bind_lift_ok lookup
          rw [node, bind_ok]
          obtain ⟨_, deref, lookup⟩ := bind_lift_ok lookup
          rw [deref, bind_ok]
          obtain ⟨_, candidates, lookup⟩ := bind_lift_ok lookup
          rw [candidates, bind_ok]
          obtain ⟨hit, _, scan, lookup⟩ := bind_body_ok lookup
          rw [scope_backend.Storage.intern_binary_loop0_loop0_src wf.packed.base legal scan, bind_ok]
          cases hit <;> exact (MBody.evalWith_lift_ok lookup).1
      · rw [ite_eq_right useBase]
        exact (MBody.evalWith_lift_ok ((evalWith_dite_neg useBase).symm.trans lookup)).1
    · obtain ⟨_, pre⟩ := member_prefix
        (fun i x q w mid call => (ih i x q w mid call).1) _ _ lookup
      replace legal := allReplies_suffix (pre ▸ legal)
      cases cache with
      | inr hit =>
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok afterCache
        refine (bind_ok_of eq).trans ?_
        cases Result.ok_injective eq
        exact (MBody.evalWith_lift_ok finish).1
      | inl chosenKind =>
        dsimp only at afterCache ⊢
        obtain ⟨⟨inlineResult, sc⟩, _, pushed, work⟩ := bind_body_ok afterCache
        have source := scope_backend.Storage.push_binary_inline_src
          wf.packed wf.wide_masks wf.free_bounds legal pushed
        rw [source, bind_ok]
        obtain ⟨_, same⟩ := binary_inline_hint_frame source
        obtain ⟨_, pre⟩ := body_prefix _ _ pushed
        replace legal := allReplies_suffix (pre ▸ legal)
        obtain ⟨stage, afterChoice, choose, work⟩ := MBody.evalWith_bind_ok work
        have advance : binaryPush chosenKind a b inlineResult sc = Result.ok stage ∧
            AllReplies (LegalReply pureSessionProgram.closures o) afterChoice := by
          cases inlineResult with
          | some found =>
            cases found with
            | none =>
              obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok choose
              obtain rfl := Result.ok_injective source
              exact ⟨source, legal⟩
            | some index =>
              obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok choose
              obtain rfl := Result.ok_injective source
              exact ⟨source, legal⟩
          | none =>
            have sameStorage : sc = s := same rfl
            subst sc
            dsimp only at choose
            obtain ⟨_, nodeRun, choose⟩ := bind_lift_ok choose
            obtain ⟨⟨found, storage⟩, _, slow, choose⟩ := bind_body_ok choose
            have slowSource := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal slow
            obtain ⟨_, pre⟩ := body_prefix _ _ slow
            replace legal := allReplies_suffix (pre ▸ legal)
            cases found
            all_goals
              obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok choose
              obtain rfl := Result.ok_injective source
              refine ⟨?_, legal⟩
              dsimp only [binaryPush]
              refine (bind_ok_of nodeRun).trans ?_
              refine (bind_ok_of slowSource).trans ?_
              exact source
        obtain ⟨sourceChoice, legal⟩ := advance
        refine (bind_bind_ok_of sourceChoice).trans ?_
        obtain ⟨committed, _, commit, work⟩ := MBody.evalWith_bind_ok work
        cases stage with
        | inr out =>
          dsimp only at commit ⊢
          obtain ⟨commitEq, rfl⟩ := MBody.evalWith_lift_ok commit
          refine (bind_bind_ok_of commitEq).trans ?_
          cases Result.ok_injective commitEq
          dsimp only at work ⊢
          obtain ⟨phaseEq, rfl⟩ := MBody.evalWith_lift_ok work
          refine (bind_ok_of phaseEq).trans ?_
          cases Result.ok_injective phaseEq
          exact (MBody.evalWith_lift_ok finish).1
        | inl out =>
          obtain ⟨storage, index⟩ := out
          dsimp only at commit ⊢
          obtain ⟨_, _, ins, commit⟩ := bind_body_ok commit
          have sourceIns := scope_backend.TermHints.insert_src legal ins
          refine (bind_bind_bind_ok_of sourceIns).trans ?_
          obtain ⟨commitEq, rfl⟩ := MBody.evalWith_lift_ok commit
          refine (bind_bind_ok_of commitEq).trans ?_
          cases Result.ok_injective commitEq
          dsimp only at work ⊢
          obtain ⟨phaseEq, rfl⟩ := MBody.evalWith_lift_ok work
          refine (bind_ok_of phaseEq).trans ?_
          cases Result.ok_injective phaseEq
          exact (MBody.evalWith_lift_ok finish).1

private theorem scope_backend.Storage.intern_binary_src {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {word : U64} {a b : U32} {out : Option U32 × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_binary s kind binder word a b).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_binary s kind binder word a b).entry q = Result.ok (out, rest)) :
    s.intern_binary kind binder word a b = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_binary.eq_body] at run
  rw [scope_backend.Storage.intern_binary.eq_def]
  obtain ⟨len, lengthRun, run⟩ := body_bind_lift_ok run
  rw [lengthRun, bind_ok]
  obtain ⟨aIdx, aCast, run⟩ := body_bind_lift_ok run
  rw [aCast, bind_ok]
  by_cases aOutside : aIdx ≥ len
  · rw [ite_eq_left aOutside]
    exact (body_lift_ok ((body_dite_pos aOutside).symm.trans run)).1
  rw [ite_eq_right aOutside]
  replace run := (body_dite_neg aOutside).symm.trans run
  obtain ⟨bIdx, bCast, run⟩ := body_bind_lift_ok run
  rw [bCast, bind_ok]
  by_cases bOutside : bIdx ≥ len
  · rw [ite_eq_left bOutside]
    exact (body_lift_ok ((body_dite_pos bOutside).symm.trans run)).1
  rw [ite_eq_right bOutside]
  replace run := (body_dite_neg bOutside).symm.trans run
  iterate 4
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨tag, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨inc, includeBase, run⟩ := body_bind_lift_ok run
  rw [aCast, bCast] at includeBase
  rw [includeBase, bind_ok]
  obtain ⟨next, _, heads, run⟩ := body_bind_ok run
  have source :
      (if inc then do
        let hit ← verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads tag
        core.option.OptionShared0T.copied core.marker.CopyU32 hit
      else do
        let hit ← verified_interner.Interner.get_local U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 s.hints.heads tag
        core.option.OptionShared0T.copied core.marker.CopyU32 hit) = Result.ok next := by
    by_cases included : inc = true
    · replace heads := (body_dite_pos included).symm.trans heads
      obtain ⟨_, _, entry, heads⟩ := body_bind_ok heads
      have eq := verified_interner.Interner.get_U32_src legal entry
      rw [ite_eq_left included, eq, bind_ok]
      exact (body_lift_ok heads).1
    · rw [ite_eq_right included]
      exact (body_lift_ok ((body_dite_neg included).symm.trans heads)).1
  rw [source, bind_ok]
  obtain ⟨_, before⟩ := body_prefix _ _ heads
  replace legal := allReplies_suffix (before ▸ legal)
  obtain ⟨phase, _, loop, run⟩ := body_bind_ok run
  rw [intern_binary_loop_src wf legal loop, bind_ok]
  cases phase <;> exact (body_lift_ok run).1

/-- Replay scope-store interning using the mapped arenas and the packed and mutable hint tables. -/
theorem scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern_src
    {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32 × scope_backend.Storage} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).eval
      (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern.eq_body] at run
  rw [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern.eq_def]
  cases shape <;> dsimp only at run ⊢
  case Bound => exact scope_backend.Storage.intern_bound_src wf legal run
  case App => exact scope_backend.Storage.intern_binary_src wf legal run
  case Bind lambda a b =>
    by_cases isLambda : lambda = true
    · rw [ite_eq_left isLambda]
      exact scope_backend.Storage.intern_binary_src wf legal
        ((body_dite_pos isLambda).symm.trans run)
    · rw [ite_eq_right isLambda]
      exact scope_backend.Storage.intern_binary_src wf legal
        ((body_dite_neg isLambda).symm.trans run)
  case Rigid =>
    obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
    rw [cast, bind_ok]
    obtain ⟨cell, _, read, run⟩ := body_bind_ok run
    have readSource := scope_backend.Storage.try_packed_uncached_src wf.packed.base legal read
    refine (bind_ok_of readSource).trans ?_
    cases cell <;> exact (body_lift_ok run).1
  all_goals
    obtain ⟨candidate, made, run⟩ := body_bind_lift_ok run
    rw [made, bind_ok]
    cases candidate with
    | none => exact (body_lift_ok run).1
    | some _ => exact scope_backend.Storage.node_src wf legal run

private theorem nodeSpec_storeWF {s : scope_backend.Storage} {node : expr_ast.Node}
    {out : Option U32 × scope_backend.Storage} (wf : TermStoreWF s)
    (spec : Layered.Terms.NodeSpec s node out) : TermStoreWF out.2 ∧ TermArenasExtend s out.2 := by
  obtain ⟨index, next⟩ := out
  cases index with
  | none =>
    have heq : next = s := spec
    subst heq
    exact ⟨wf, TermArenasExtend.refl _⟩
  | some _ => exact ⟨spec.1, spec.2.1⟩

/-- Scope-store interning preserves the well-formedness and extends the arenas of the returned store. -/
theorem scope_intern_storeWF {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32 × scope_backend.Storage} (wf : TermStoreWF s)
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok out) :
    TermStoreWF out.2 ∧ TermArenasExtend s out.2 := by
  cases shape with
  | Rigid key =>
    obtain ⟨index, next⟩ := out
    rw [Layered.Terms.intern_rigid_same call]
    exact ⟨wf, TermArenasExtend.refl _⟩
  | Bound index =>
    exact nodeSpec_storeWF wf (Layered.Terms.intern_bound_spec wf call)
  | App a b =>
    exact nodeSpec_storeWF wf (Layered.Terms.intern_binary_spec (.inl rfl) wf call)
  | Bind lambda a b =>
    cases lambda
    · exact nodeSpec_storeWF wf (Layered.Terms.intern_binary_spec (.inr (.inr rfl)) wf call)
    · exact nodeSpec_storeWF wf (Layered.Terms.intern_binary_spec (.inr (.inl rfl)) wf call)
  | Let a v b =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
    simp only [scope_backend.make_node, bind_ok] at call
    exact nodeSpec_storeWF wf (Layered.Terms.storage_node_spec wf call)
  | Proj n i a =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
    simp only [scope_backend.make_node, bind_ok] at call
    exact nodeSpec_storeWF wf (Layered.Terms.storage_node_spec wf call)


private theorem sourceBindInv {A B : Type} {step : Result A} {next : A → Result B}
    {a : A} {b : B} {P : A → Prop} {Q : B → Prop}
    (hStep : step = Result.ok a ∧ P a) (hNext : P a → next a = Result.ok b ∧ Q b) :
    Aeneas.Std.bind step next = Result.ok b ∧ Q b := by
  rw [hStep.1, bind_ok]
  exact hNext hStep.2

private abbrev CloseOut := Option U32 × scope_backend.Storage
private abbrev CloseRoute := Sum (scope_backend.Storage × scope_store.Shape) CloseOut

private def CloseRoute.storage : CloseRoute → scope_backend.Storage
  | .inl p => p.1
  | .inr p => p.2

set_option hygiene false in
local macro "closeCall " result:ident next:ident : tactic => `(tactic| (
  obtain ⟨⟨$result, $next⟩, _, call, run⟩ := bind_call_ok run
  have ⟨cursorPrefix, transfer⟩ := ih () _ _ _ _ call
  obtain ⟨_, preCall⟩ := cursorPrefix
  dsimp only at transfer
  have ⟨source, nextInv⟩ := transfer pre legal
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  replace legal := allReplies_suffix (preCall ▸ legal)
  clear pre
  have pre := nextInv
))

set_option hygiene false in
local macro "closeLift" : tactic => `(tactic| (
  have finish := (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective finish
  exact ⟨rfl, pre⟩
))

#decompose Twin.Body.Kernel.verified_scope_engine.close_atom.i931303122.LeapRefinement.Host.Twin.Bodies.L012_1
    CloseT.split
  argArg 4 (lam 2 (argArg 7 (lam 1 (argArg 3 (lam 1 (argArg 7 (lam 1 (argArg 3 (argArg 7 (lam 1
    (argArg 7 (lam 1 (full))))))))))))) => CloseT.write
  argArg 4 (lam 2 (full)) => CloseT.member

/-- `close_atom` from a store satisfying `Inv`, as the twin group runs it: the cursor only
shrinks, and the source run agrees and keeps `Inv`. -/
private def CloseSpec (Inv : scope_backend.Storage → Prop) (owner : Option InputId) (_ : Unit)
    (p : scope_backend.Storage × U32 × U32 × U32) (q : Cursor pureSignature) (out : CloseOut)
    (rest : Cursor pureSignature) : Prop :=
  (∃ front, q = front ++ rest) ∧
    (Inv p.1 → AllReplies (LegalReply pureSessionProgram.closures owner) q →
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
        p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok out ∧ Inv out.2)

/-- The write after `close_atom` rebuilt a shape: intern it and record the abstraction. -/
private theorem close_write {owner : Option InputId} {Inv : scope_backend.Storage → Prop}
    (intern : ∀ {s : scope_backend.Storage} {shape : scope_store.Shape} {x : CloseOut}
        {q rest : Cursor pureSignature}, Inv s →
      AllReplies (LegalReply pureSessionProgram.closures owner) q →
      (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).eval
        (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).entry q =
          Result.ok (x, rest) →
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok x ∧ Inv x.2)
    (memo : ∀ {s s' : scope_backend.Storage} {e target depth x : U32}, Inv s →
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth x = Result.ok s' →
      Inv s')
    {calls : ∀ i, (fun _ : Unit => scope_backend.Storage × U32 × U32 × U32) i →
      Core pureSignature ((fun _ : Unit => Option U32 × scope_backend.Storage) i)}
    {store : scope_backend.Storage} {e target depth : U32} {next : scope_backend.Storage}
    {shape : scope_store.Shape} {out : CloseOut} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (preRoute : Inv next)
    (run : (CloseT.write (store, e, target, depth) (.inl (next, shape))).evalWith calls
      (CloseT.write (store, e, target, depth) (.inl (next, shape))).entry q = Result.ok (out, rest)) :
    (do
      let (o1, store2) ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern next shape
      match o1 with
      | some val => do
        let store3 ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract store2 e
          target depth val
        Result.ok (o1, store3)
      | none => Result.ok (none, store2)) = Result.ok out ∧ Inv out.2 := by
  unfold CloseT.write at run
  dsimp only at run ⊢
  obtain ⟨⟨x, written⟩, _, write, run⟩ := bind_body_ok run
  have ⟨source, post⟩ := intern preRoute legal write
  change (Aeneas.Std.bind (scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern next shape) _) = _ ∧ _
  erw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  dsimp only at run
  cases x with
  | none =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨rfl, post⟩
  | some x =>
    obtain ⟨store3, saved, run⟩ := bind_lift_ok run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨by simp only [saved, bind_ok], memo post saved⟩

/-- One `close_atom` step of the twin group, given its recursive calls. -/
private theorem close_atom_member {owner : Option InputId} {Inv : scope_backend.Storage → Prop}
    (reads : ∀ s, Inv s → ArenaWF s.packed ∧ ArenaWF s.extra ∧ ArenaWF s.free_bounds)
    (intern : ∀ {s : scope_backend.Storage} {shape : scope_store.Shape} {x : CloseOut}
        {q rest : Cursor pureSignature}, Inv s →
      AllReplies (LegalReply pureSessionProgram.closures owner) q →
      (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).eval
        (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).entry q =
          Result.ok (x, rest) →
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok x ∧ Inv x.2)
    (memo : ∀ {s s' : scope_backend.Storage} {e target depth x : U32}, Inv s →
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth x = Result.ok s' →
      Inv s')
    (p : scope_backend.Storage × U32 × U32 × U32) :
    MBodySpec (CloseSpec Inv owner) (CloseSpec Inv owner () p) (CloseT.member p) := by
  rcases p with ⟨store, e, target, depth⟩
  intro _ ih q out rest run
  unfold CloseT.member at run
  refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
  intro pre legal
  dsimp only at run pre ⊢
  rw [verified_scope_engine.close_atom.eq_def]
  simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore]
  obtain ⟨yes, _, test, run⟩ := bind_body_ok run
  have facts := reads store pre
  change (Aeneas.Std.bind (scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom store e target) _) = _ ∧ _
  erw [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom_src
    facts.1.base facts.2.2.base legal test, bind_ok]
  by_cases keep : yes = true
  · rw [ite_eq_left keep]
    replace run := (evalWith_dite_pos keep).symm.trans run
    obtain ⟨_, before⟩ := body_prefix _ _ test
    replace legal := allReplies_suffix (before ▸ legal)
    obtain ⟨cached, hit, run⟩ := bind_lift_ok run
    erw [hit, bind_ok]
    cases cached with
    | some x => closeLift
    | none =>
      dsimp only at run ⊢
      obtain ⟨shape, _, inspect, run⟩ := bind_body_ok run
      erw [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape_src
        facts.1.base facts.2.1.base legal inspect, bind_ok]
      obtain ⟨_, before⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (before ▸ legal)
      obtain ⟨route, _, rebuild, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, before⟩ := member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ rebuild
      refine sourceBindInv (a := route) (P := fun route => Inv (CloseRoute.storage route)) (Q := fun result : CloseOut => Inv result.2) ?_ ?_
      · clear facts
        have run := rebuild
        cases shape with
        | Bound _ => closeLift
        | Rigid token =>
          dsimp only at run ⊢
          have finish := (MBody.evalWith_lift_ok run).1
          by_cases different : (token != target) = true
          · simp only [different, ↓reduceIte] at finish ⊢
            cases Result.ok_injective finish
            exact ⟨rfl, pre⟩
          · simp only [different] at finish ⊢
            cases Result.ok_injective finish
            exact ⟨rfl, pre⟩
        | App _ _ =>
          dsimp only at run ⊢
          closeCall l store1
          cases l
          · closeLift
          · dsimp only at run ⊢
            closeCall r store2
            cases r <;> closeLift
        | Bind _ _ _ =>
          dsimp only at run ⊢
          obtain ⟨raised, increase, run⟩ := bind_lift_ok run
          rw [increase, bind_ok]
          cases raised
          · closeLift
          · dsimp only at run ⊢
            closeCall l store1
            cases l
            · closeLift
            · dsimp only at run ⊢
              closeCall r store2
              cases r <;> closeLift
        | Let _ _ _ =>
          dsimp only at run ⊢
          obtain ⟨raised, increase, run⟩ := bind_lift_ok run
          rw [increase, bind_ok]
          cases raised
          · closeLift
          · dsimp only at run ⊢
            closeCall l store1
            cases l
            · closeLift
            · dsimp only at run ⊢
              closeCall v store2
              cases v
              · closeLift
              · dsimp only at run ⊢
                closeCall r store3
                cases r <;> closeLift
        | Proj _ _ _ =>
          dsimp only at run ⊢
          closeCall r store1
          cases r <;> closeLift
      · intro preRoute
        replace legal := allReplies_suffix (before ▸ legal)
        cases route with
        | inr p =>
          have pre := preRoute
          closeLift
        | inl p =>
          rcases p with ⟨next, shape⟩
          exact close_write intern memo legal preRoute run
  · rw [ite_eq_right keep]
    replace run := (evalWith_dite_neg keep).symm.trans run
    closeLift

theorem close_atom_of_intern_src {store : scope_backend.Storage} {e target depth : U32}
    {out : CloseOut} {owner : Option InputId} {q rest : Cursor pureSignature}
    {Inv : scope_backend.Storage → Prop}
    (reads : ∀ s, Inv s → ArenaWF s.packed ∧ ArenaWF s.extra ∧ ArenaWF s.free_bounds)
    (intern : ∀ {s : scope_backend.Storage} {shape : scope_store.Shape} {x : CloseOut}
        {q rest : Cursor pureSignature}, Inv s →
      AllReplies (LegalReply pureSessionProgram.closures owner) q →
      (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).eval
        (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).entry q =
          Result.ok (x, rest) →
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok x ∧ Inv x.2)
    (memo : ∀ {s s' : scope_backend.Storage} {e target depth x : U32}, Inv s →
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth x = Result.ok s' →
      Inv s')
    (pre : Inv store) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.close store e target depth).eval
      (Twin.Body.Kernel.scope_backend.Storage.close store e target depth).entry q = Result.ok (out, rest)) :
    scope_backend.Storage.close store e target depth = Result.ok out ∧ Inv out.2 := by
  rw [Twin.Body.Kernel.scope_backend.Storage.close.eq_body, CloseT.split] at run
  rw [scope_backend.Storage.close.eq_def]
  exact (Body.mutual_spec (spec := CloseSpec Inv owner) _
    (fun _ p => close_atom_member reads intern memo p) () (store, e, target, depth) q out rest run).2 pre
    legal

private theorem scope_intern_wf_replay {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : CloseOut} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).eval
      (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok out ∧
      TermStoreWF out.2 := by
  have source := scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern_src pre legal run
  exact ⟨source, (scope_intern_storeWF pre source).1⟩

private theorem scope_save_abstract_wf {s s' : scope_backend.Storage} {e target depth x : U32}
    (pre : TermStoreWF s)
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth x =
      Result.ok s') : TermStoreWF s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at call
  obtain ⟨_, _, returns⟩ := bind_eq_ok call
  cases Result.ok_injective returns
  exact { pre with }

/-- Replay `verified_scope_engine.close_atom` on a well-formed store, keeping `TermStoreWF`. -/
theorem verified_scope_engine.close_atom_src {store : scope_backend.Storage} {e target depth : U32}
    {out : Option U32 × scope_backend.Storage} {owner : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF store)
    (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.close_atom.i931303122.LeapRefinement.Host.Twin.Bodies.L012_1
        store e target depth).eval
      (Twin.Body.Kernel.verified_scope_engine.close_atom.i931303122.LeapRefinement.Host.Twin.Bodies.L012_1
        store e target depth).entry q = Result.ok (out, rest)) :
    verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      store e target depth = Result.ok out ∧ TermStoreWF out.2 := by
  rw [CloseT.split] at run
  exact (Body.mutual_spec (spec := CloseSpec TermStoreWF owner) _
    (fun _ p => close_atom_member (fun _ h => ⟨h.packed, h.extra, h.free_bounds⟩)
      scope_intern_wf_replay scope_save_abstract_wf p) () (store, e, target, depth) q out rest run).2 wf legal

/-- Replay `Storage.close` on a well-formed store, keeping `TermStoreWF`. -/
theorem close_unpacked_src {store : scope_backend.Storage} {e target depth : U32}
    {out : Option U32 × scope_backend.Storage} {owner : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF store)
    (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.close store e target depth).eval
      (Twin.Body.Kernel.scope_backend.Storage.close store e target depth).entry q = Result.ok (out, rest)) :
    scope_backend.Storage.close store e target depth = Result.ok out ∧
      TermStoreWF out.2 := by
  rw [Twin.Body.Kernel.scope_backend.Storage.close.eq_body] at run
  rw [scope_backend.Storage.close.eq_def]
  exact verified_scope_engine.close_atom_src wf legal run

/-- Replay `term.Terms.app` under direct term-store and level-arena invariants. -/
theorem term.Terms.app_src {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = Result.ok (out, rest)) :
    t.app f a = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact term.Terms.node_src hstore hlevels legal run

/-- Replay `term.Terms.apps_loop` under direct term-store and level-arena invariants. -/
theorem term.Terms.apps_loop_src {t : term.Terms} {f : U32}
    {iter : core.slice.iter.Iter U32} {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps_loop iter t f).eval
      (Twin.Body.Kernel.term.Terms.apps_loop iter t f).entry q = Result.ok (out, rest)) :
    term.Terms.apps_loop iter t f = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.apps_loop.eq_body] at run
  let spec : (i : Unit) → (core.slice.iter.Iter U32 × term.Terms × U32) →
      Cursor pureSignature → U32 × term.Terms → Cursor pureSignature → Prop :=
    fun _ p q out _ => TermStoreWF p.2.1.scope → ArenaWF p.2.1.u.levels →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      term.Terms.apps_loop p.1 p.2.1 p.2.2 = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, t, f) q out rest run hstore hlevels legal
  intro _ ⟨iter, t, f⟩ calls ih q out rest run hstore hlevels legal
  dsimp only at run ⊢
  rw [term.Terms.apps_loop.eq_def]
  obtain ⟨⟨next, tail⟩, nextRun, run⟩ := bind_lift_ok run
  rw [nextRun, bind_ok]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some arg =>
    obtain ⟨⟨f', t'⟩, mid, applyRun, run⟩ := bind_body_ok run
    have source := term.Terms.app_src hstore hlevels legal applyRun
    obtain ⟨hu, post⟩ := Layered.Terms.terms_node_spec hstore source
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, preApply⟩ := body_prefix _ _ applyRun
    exact ih () (tail, t', f') mid out rest (MBody.evalWith_call_ok run)
      post.1 (hu.symm ▸ hlevels) (allReplies_suffix (preApply ▸ legal))

/-- Replay `term.Terms.apps` under direct term-store and level-arena invariants. -/
theorem term.Terms.apps_src {t : term.Terms} {f : U32} {args : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = Result.ok (out, rest)) :
    t.apps f args = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.apps.eq_body] at run
  rw [term.Terms.apps.eq_def]
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  rw [iter, bind_ok]
  exact term.Terms.apps_loop_src hstore hlevels legal run

/-- Any invariant and reflexive, transitive relation preserved by `term.Terms.node (.App _ _)` are preserved by `term.Terms.apps_loop`. -/
private theorem term.Terms.apps_loop_preserve {Inv : term.Terms → Prop} {Rel : term.Terms → term.Terms → Prop}
    (hRefl : ∀ t, Rel t t) (hTrans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (hStep : ∀ {t : term.Terms} {f a f' : U32} {t' : term.Terms},
      Inv t → t.node (.App f a) = Result.ok (f', t') → Inv t' ∧ Rel t t') :
    ∀ iter t f out, Inv t → term.Terms.apps_loop iter t f = Result.ok out →
      Inv out.2 ∧ Rel t out.2 := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out pre call
  obtain ⟨⟨next, tail⟩, _, call⟩ := bind_eq_ok call
  cases next with
  | none =>
    cases Result.ok_injective call
    exact ⟨pre, hRefl t⟩
  | some arg =>
    obtain ⟨⟨f', t'⟩, app, call⟩ := bind_eq_ok call
    obtain ⟨post, r1⟩ := hStep pre app
    obtain ⟨fin, r2⟩ := ih tail t' f' out post call
    exact ⟨fin, hTrans r1 r2⟩

/-- Any invariant and reflexive, transitive relation preserved by `term.Terms.node (.App _ _)` are preserved by `term.Terms.apps`. -/
theorem term.Terms.apps_preserve {Inv : term.Terms → Prop} {Rel : term.Terms → term.Terms → Prop}
    (hRefl : ∀ t, Rel t t) (hTrans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (hStep : ∀ {t : term.Terms} {f a f' : U32} {t' : term.Terms},
      Inv t → t.node (.App f a) = Result.ok (f', t') → Inv t' ∧ Rel t t')
    {t : term.Terms} {f : U32} {args : Slice U32} {out : U32 × term.Terms}
    (pre : Inv t) (hsrc : t.apps f args = Result.ok out) :
    Inv out.2 ∧ Rel t out.2 := by
  rw [term.Terms.apps.eq_def] at hsrc
  obtain ⟨iter, _, call⟩ := bind_eq_ok hsrc
  exact term.Terms.apps_loop_preserve hRefl hTrans hStep iter t f out pre call

/-- Replay `term.scope_adapter.close` under direct term-store and level-arena invariants. -/
theorem term.scope_adapter.close_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.scope_adapter.close t e var depth).eval
      (Twin.Body.Kernel.term.scope_adapter.close t e var depth).entry q = Result.ok (out, rest)) :
    term.scope_adapter.close t e var depth = Result.ok out := by
  rw [Twin.Body.Kernel.term.scope_adapter.close.eq_body] at run
  rw [term.scope_adapter.close.eq_def]
  obtain ⟨⟨_, _⟩, _, node, run⟩ := body_bind_ok run
  have source := term.Terms.node_src hstore hlevels legal node
  obtain ⟨_, post⟩ := Layered.Terms.terms_node_spec hstore source
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, before⟩ := body_prefix _ _ node
  replace legal := allReplies_suffix (before ▸ legal)
  obtain ⟨⟨_, _⟩, _, abstract, run⟩ := body_bind_ok run
  have closeSrc := (close_unpacked_src post.1 legal abstract).1
  simp only [closeSrc, bind_ok, Aeneas.Std.uncurry_apply_pair]
  exact (body_lift_ok run).1

/-- Replay `term.Terms.abstract_free` under direct term-store and level-arena invariants. -/
theorem term.Terms.abstract_free_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).entry q = Result.ok (out, rest)) :
    t.abstract_free e var depth = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.abstract_free.eq_body] at run
  rw [term.Terms.abstract_free.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨bound, _, probe, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.free_at_flat_src hstore.packed.base hstore.free_bounds.base legal probe,
    bind_ok]
  by_cases absent : bound ≤ var
  · rw [ite_eq_left absent]
    have finish := (body_lift_ok ((body_dite_pos absent).symm.trans run)).1
    cases Result.ok_injective finish
    rfl
  rw [ite_eq_right absent]
  replace run := (body_dite_neg absent).symm.trans run
  obtain ⟨_, before⟩ := body_prefix _ _ probe
  exact term.scope_adapter.close_src hstore hlevels (allReplies_suffix (before ▸ legal)) run


end Leap.Host.Transfer
