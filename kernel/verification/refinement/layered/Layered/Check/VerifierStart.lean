import Layered.Check.VerifierBinders
import Layered.Check.EnvOKSteps

/-! The engine, universe handles and operation selected after native dependency verification. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem VerifierState.terms {rows G Δ en t} (state : VerifierState rows G Δ en)
    (growth : TermsPrivExt en.t t) :
    VerifierState rows G Δ {en with t} ∧ WorldExtends (natFree (engineWorld en)) (natFree (engineWorld {en with t})) := by
  have nodes : NodeOverlayOK en :=
    ⟨fun k x h => (by rw [state.noNodes.1] at h; cases h), fun k x h => (by rw [state.noNodes.2] at h; cases h)⟩
  obtain ⟨inv, ext⟩ := verifier_term_step state.inv state.store state.levels state.envOK state.known nodes state.declMeta
    growth.1 growth.2.1 growth.nodesExt growth.levelsExt state.inst growth.2.2.1
  exact ⟨⟨inv, growth.1, growth.2.1, growth.2.2.1,
    state.envOK.grow growth.nodesExt state.levels.mem growth.2.1.mem growth.levelsExt, state.known, state.declMeta,
    state.noNodes, state.noLocals⟩, ext⟩

theorem verifier_one {rows G Δ en t one} (state : VerifierState rows G Δ en)
    (call : term.Terms.succ en.t 0#u32 = Result.ok (one, t)) :
    VerifierState rows G Δ {en with t} ∧ TermsPrivExt en.t t ∧ t.scope = en.t.scope ∧
    arenaCell t.u.levels 0 = some .Zero ∧ arenaCell t.u.levels one.val = some (.Succ 0#u32) ∧
    WorldExtends (natFree (engineWorld en)) (natFree (engineWorld {en with t})) := by
  have growth := terms_succ_priv_ext (TermsPrivExt.of_base state.store state.levels state.inst) call
  obtain ⟨st, ext⟩ := state.terms growth
  obtain ⟨frame, _, _, _, _, h⟩ := terms_level_ok state.store state.levels state.inst
    (show term.Terms.level en.t (.Succ 0#u32) = Result.ok (one, t) from call)
  exact ⟨st, growth, by rw [frame], st.levels.zeroAt0, h, ext⟩

private abbrev Verdicts := std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global

theorem verify_loop_op_calls {t out : term.Terms} {env : env.Environment} {ctx : synthetic.Context}
    {before after : Verdicts} {declName i op closure deps answer}
    (done_ : ¬ i < Slice.len deps)
    (call : native.verify_loop t env ctx before declName op closure deps i = Result.ok (Sum.inr (answer, out, after))) :
    ∃ kn nat zero succ mark hb en one built boolean r v,
      nbe.Known.new env ctx = Result.ok kn ∧ kn.nat = some nat ∧ kn.nat_zero = some zero ∧ kn.nat_succ = some succ ∧
      term.Terms.checkpoint t = Result.ok mark ∧ native.HEARTBEATS = Result.ok hb ∧
      nbe.Engine.without_native t env { ctx with «opaque» := none } hb native.DEPTH = Result.ok en ∧ term.Terms.succ en.t 0#u32 = Result.ok (one, built) ∧
      native.boolean env kn = Result.ok boolean ∧
      native.Verifier.op ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ op declName env closure = Result.ok (r, v) ∧
      answer = r.isSome ∧ term.Terms.rewind v.en.t mark = Result.ok out ∧ after = before := by
  rw [native.verify_loop.eq_def] at call
  simp only [done_, ↓reduceIte] at call
  obtain ⟨kn, known, call⟩ := bind_eq_ok call
  cases hn : kn.nat with
  | none => simp [hn] at call
  | some nat =>
    cases hz : kn.nat_zero with
    | none => simp [hn, hz] at call
    | some zero =>
      cases hs : kn.nat_succ with
      | none => simp [hn, hz, hs] at call
      | some succ =>
        simp only [hn, hz, hs] at call
        obtain ⟨mark, checkpoint, call⟩ := bind_eq_ok call
        simp only [synthetic.Context.without_opaque, bind_ok] at call
        obtain ⟨⟨_, _⟩, taken, call⟩ := bind_eq_ok call
        cases take_terms taken
        obtain ⟨hb, heartbeat, call⟩ := bind_eq_ok call
        obtain ⟨en, engine, call⟩ := bind_eq_ok call
        obtain ⟨⟨one, built⟩, levelCall, call⟩ := bind_eq_ok call
        obtain ⟨boolean, booleanCall, call⟩ := bind_eq_ok call
        obtain ⟨⟨r, v⟩, checked, call⟩ := bind_eq_ok call
        simp only [nbe.Engine.into_parts, bind_ok] at call
        obtain ⟨_, restored, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, known, hn, hz, hs, checkpoint, heartbeat, engine, levelCall,
          booleanCall, checked, rfl, restored, rfl⟩

end Layered.Check
