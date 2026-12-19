import Layered.Check.HoldsRefusal

/-! Public checker verdicts and the engines returned by diagnostic readback. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Layered.Session

namespace Layered.Check

variable {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}

theorem worker_type_verdict {ty r}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (call : nbe.Engine.check_decl_type en ty = Result.ok (r, out)) :
    ∃ G', ReadbackPost rows G Δ en out G' ∧
      ∀ l, r = .Ok l → ∃ u, (EngineRd out).LvlReads l u := by
  unfold nbe.Engine.check_decl_type at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨G1, pre, levels, failure⟩ := check_telescope_sound _ inv run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn (outer.toIn true) pre failure diag
  refine ⟨G', post, fun l accepted => ?_⟩
  obtain ⟨hi, rfl, _⟩ := success l accepted
  obtain ⟨_, u, reads, _⟩ := levels l hi
  exact ⟨u, reads⟩

theorem worker_infer_verdict {e r}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (call : nbe.Engine.infer_term en true e = Result.ok (r, out)) :
    ∃ G', ReadbackPost rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_infer_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn (outer.toIn true) pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allows)⟩

theorem worker_readback_verdict {v r}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (val : ValAt G Δ (EngineRd en) en.d v) (call : nbe.Engine.read_back en v = Result.ok (r, out)) :
    ∃ G', ReadbackPost rows G Δ en out G' := by
  unfold nbe.Engine.read_back at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨_, pre, _, failure⟩ := quote_val inv outer val run
  obtain ⟨G', post, _⟩ := read_verdictIn pre.inv pre.outer failure diag
  exact ⟨G', pre.trans post⟩

/-- Every public exit of the typed checker carries the state returned by the last engine operation. -/
theorem worker_check_typed_frame {d value thm result}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (call : check.check_typed en d value thm = Result.ok (result, out)) : ∃ G', ReadbackPost rows G Δ en out G' := by
  unfold check.check_typed at call
  obtain ⟨⟨r₁, e₁⟩, ht, call⟩ := bind_eq_ok call
  obtain ⟨G₁, typePost, levels⟩ := worker_type_verdict inv outer ht
  obtain ⟨mapped, mapErr, call⟩ := bind_eq_ok call
  unfold core.result.Result.map_err at mapErr
  cases r₁ with
  | Err err =>
    obtain ⟨_, _, mapErr⟩ := bind_eq_ok mapErr
    cases Result.ok_injective mapErr
    cases Result.ok_injective call
    exact ⟨G₁, typePost⟩
  | Ok l =>
    cases Result.ok_injective mapErr
    obtain ⟨mode, hm, call⟩ := bind_eq_ok call
    have checked : ∃ G₂, ReadbackPost rows G Δ en (mode.elim id Prod.snd) G₂ := by
      cases thm with
      | false => cases Result.ok_injective hm; exact ⟨G₁, typePost⟩
      | true =>
        simp only [↓reduceIte] at hm
        obtain ⟨⟨b, e₂⟩, hz, hm⟩ := bind_eq_ok hm
        obtain ⟨u, reads⟩ := levels l rfl
        obtain ⟨ep, _, _⟩ := Inv.of_level_eq typePost.inv reads (LvlEval.zero_of_wf typePost.inv.levels) hz
        have next := typePost.trans (ReadbackPostIn.of_engine typePost.outer ep)
        cases b with
        | true => cases Result.ok_injective hm; exact ⟨_, next⟩
        | false =>
          obtain ⟨_, _, hm⟩ := bind_eq_ok hm
          cases Result.ok_injective hm
          exact ⟨_, next⟩
    obtain ⟨G₂, p₂⟩ := checked
    cases mode with
    | inr pair => cases Result.ok_injective call; exact ⟨_, p₂⟩
    | inl e₂ =>
      cases value with
      | none => cases Result.ok_injective call; exact ⟨_, p₂⟩
      | some v =>
        obtain ⟨⟨r₂, e₃⟩, hv, call⟩ := bind_eq_ok call
        obtain ⟨_, pv⟩ := check_decl_value_frameIn p₂.inv p₂.outer hv
        have p₃ := p₂.trans pv
        obtain ⟨branch, hb, call⟩ := bind_eq_ok call
        have next : ∃ G', ReadbackPost rows G Δ en (branch.elim id Prod.snd) G' := by
          cases r₂ with
          | Ok b => cases b <;> cases Result.ok_injective hb <;> exact ⟨_, p₃⟩
          | Err err =>
            cases err with
            | Unsupported msg | Internal msg => cases Result.ok_injective hb; exact ⟨_, p₃⟩
            | Invalid msg =>
              obtain ⟨⟨ri, ei⟩, hi, hb⟩ := bind_eq_ok hb
              obtain ⟨_, pi, values⟩ := worker_infer_verdict p₃.inv p₃.outer.toOuter hi
              have p₄ := p₃.trans pi
              cases ri with
              | Err _ => cases Result.ok_injective hb; exact ⟨_, p₄⟩
              | Ok x =>
                obtain ⟨⟨re, ee⟩, he, hb⟩ := bind_eq_ok hb
                obtain ⟨_, pe, evals⟩ := eval_term_frameIn p₄.inv p₄.outer he
                have p₅ := p₄.trans pe
                cases re with
                | Err _ => cases Result.ok_injective hb; exact ⟨_, p₅⟩
                | Ok y =>
                  obtain ⟨⟨ra, ea⟩, ha, hb⟩ := bind_eq_ok hb
                  obtain ⟨_, pa⟩ := types_agree_frameIn p₅.inv p₅.outer
                    (valAt_post pe (values x rfl)) (evals y rfl) ha
                  have p₆ := p₅.trans pa
                  cases ra with
                  | Err _ => cases Result.ok_injective hb; exact ⟨_, p₆⟩
                  | Ok b => cases b <;> cases Result.ok_injective hb <;> exact ⟨_, p₆⟩
        obtain ⟨_, pb⟩ := next
        cases branch with
        | inr pair => cases Result.ok_injective call; exact ⟨_, pb⟩
        | inl engine =>
          obtain ⟨⟨ri, ei⟩, hi, call⟩ := bind_eq_ok call
          obtain ⟨_, pi, values⟩ := worker_infer_verdict pb.inv pb.outer.toOuter hi
          have pi' := pb.trans pi
          cases ri with
          | Err _ => cases Result.ok_injective call; exact ⟨_, pi'⟩
          | Ok val =>
            obtain ⟨⟨rr, er⟩, hr, call⟩ := bind_eq_ok call
            obtain ⟨_, pr⟩ := worker_readback_verdict pi'.inv pi'.outer.toOuter (values val rfl) hr
            have pr' := pi'.trans pr
            cases rr with
            | Err _ => cases Result.ok_injective call; exact ⟨_, pr'⟩
            | Ok term =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨last, decl⟩, mkDecl, call⟩ := bind_eq_ok call
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              have same : last = er := by
                split at mkDecl
                · cases Result.ok_injective mkDecl; rfl
                · split at mkDecl
                  · obtain ⟨⟨tmp, safety⟩, hm, mkDecl⟩ := bind_eq_ok mkDecl
                    cases Result.ok_injective mkDecl
                    split at hm
                    · cases Result.ok_injective hm; rfl
                    · obtain ⟨_, _, hm⟩ := bind_eq_ok hm
                      cases Result.ok_injective hm; rfl
                  · cases Result.ok_injective mkDecl; rfl
              subst last
              cases Result.ok_injective call
              exact ⟨_, pr'⟩

end Layered.Check
