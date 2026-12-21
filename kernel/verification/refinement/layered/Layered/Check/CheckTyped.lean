import Layered.Nbe.Physical.OuterNbe

/-!
# Declaration Checking (`check.rs`: `check_typed`)

`check_typed` (`check.rs:72-137`) checks a definition, theorem, opaque constant or axiom on an
engine under the declaration's universe parameters. An accepted declaration has a certificate: its
type infers to a type whose weak head is a sort (the sort of a proposition for a theorem), and its
value, if any, checks against the type, in every frame of the engine's checking scope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Leap.EndStatement Leap.Refinement.Levels

namespace Layered.Check

/-! ### 1. `verdict` at the checking boundary -/

theorem verdict_ok {T : Type} {en en' : nbe.Engine} {v : T}
    {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en (.Ok v) = Result.ok (r, en')) : r = .Ok v ∧ en' = en := by
  unfold nbe.diagnostic.verdict at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-! ### 2. The certificate of an accepted declaration -/

/-- What `check_typed` establishes for declaration `d` in the frames of `Δ`'s scope current
under `T`: the type infers to `τ` whose weak head is the sort of `u` (`u = 0` for a theorem),
and the value, if any, checks against the type. -/
def DeclCertificate (W : World) (T : LocalTable) (Δ : Ctx) (d : env.Decl) (value : Option U32)
    (thm : Bool) : Prop :=
  ∃ τ u, (∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ' (.whnf τ (.sort u))) ∧
    (thm = true → u = Lvl.zero) ∧
    (∀ v, value = some v → ∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.checkValue true CEnv.empty v d.ty))

theorem replay_mono_and {W : World} {T T' : LocalTable} {Δ : Ctx} {f g : Form}
    (hg : LocalTable.Grows T T')
    (h : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' f ∧ Derives W Δ' g) :
    ∀ Δ', ScopeFrame T' Δ Δ' → Derives W Δ' f ∧ Derives W Δ' g := fun _ hf =>
  let ⟨hs, he⟩ := ScopeFrame.shrink hg hf
  let ⟨h1, h2⟩ := h _ hs
  ⟨h1.mono_locals he, h2.mono_locals he⟩

private theorem grows_post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (hp : EnginePost W G Δ en en' G') : LocalTable.Grows G.locals G'.locals :=
  fun c i l h => hp.ghost.locals c i l h

private theorem grows_trans {T T' T'' : LocalTable} (h1 : LocalTable.Grows T T')
    (h2 : LocalTable.Grows T' T'') : LocalTable.Grows T T'' :=
  fun c i l h => h2 c i l (h1 c i l h)

set_option hygiene false in
/-- The rejecting tail of `check_typed` after a type mismatch (`check.rs:101-133`). -/
local macro "mismatch_tail" : tactic => `(tactic| (
  obtain ⟨⟨r3, en5⟩, _, h⟩ := bind_eq_ok h
  cases r3 with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨⟨r4, en6⟩, _, h⟩ := bind_eq_ok h
    cases r4 with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h))

/-! ### 3. `check_typed` -/

theorem check_typed_sound (W : World)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hinv : Inv W G Δ en) (h : check.check_typed en d value thm = Result.ok (.Ok (), en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ DeclCertificate W G'.locals Δ d value thm := by
  unfold check.check_typed at h
  obtain ⟨⟨r0, en1⟩, hdt, h⟩ := bind_eq_ok h
  unfold nbe.Engine.check_decl_type at hdt
  obtain ⟨⟨rt, ent⟩, htel, hdt⟩ := bind_eq_ok hdt
  obtain ⟨G1, hp1, htelOut, -⟩ := check_telescope_sound W hinv htel
  obtain ⟨r1, hme, h⟩ := bind_eq_ok h
  cases rt with
  | Err f =>
    obtain ⟨e, rfl⟩ := verdict_err (f := f) hdt
    unfold core.result.Result.map_err at hme
    obtain ⟨_, _, hme⟩ := bind_eq_ok hme
    cases Result.ok_injective hme
    cases Result.ok_injective h
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := verdict_ok hdt
    unfold core.result.Result.map_err at hme
    cases Result.ok_injective hme
    obtain ⟨τ, u, hlR, hinfE, hwhE⟩ := htelOut l rfl
    have hoA : (evalOrigin W Δ G.handles nbe.ROOT d.ty).Allows Δ :=
      evalOrigin_allows_of_env (by rw [hinv.cache.substRootsOrigin.1]; trivial)
    -- The type part of the certificate, in the frames of `G1`.
    have htyD : ∀ Δ', ScopeFrame G1.locals Δ Δ' →
        Derives W Δ' (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ' (.whnf τ (.sort u)) :=
      fun Δ' hf => ⟨ScopedEvidence.replay hp1.inv.frame.scopeEntry hinfE hoA Δ' hf,
        Evidence.replay hwhE hoA Δ' hf⟩
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    -- The theorem check.
    have hS : ∀ en2, s = .inl en2 → ∃ G2, EnginePost W G Δ en en2 G2 ∧
        LocalTable.Grows G1.locals G2.locals ∧ (thm = true → u = Lvl.zero) := by
      intro en2 hsEq
      subst hsEq
      cases thm with
      | false =>
        cases Result.ok_injective hs
        exact ⟨G1, hp1, fun _ _ _ h' => h', fun hc => (by cases hc)⟩
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨⟨b, en2'⟩, hlz, hs⟩ := bind_eq_ok hs
        unfold nbe.Engine.is_level_zero at hlz
        have h0R : (EngineRd en1).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hp1.inv.levels
        obtain ⟨hp2, hbeq, _⟩ := Inv.of_level_eq hp1.inv hlR h0R hlz
        cases b with
        | true =>
          cases Result.ok_injective hs
          exact ⟨G1, hp1.trans hp2, fun _ _ _ h' => h', fun _ => hbeq rfl⟩
        | false =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
    cases s with
    | inr p =>
      have hp : p.1 ≠ .Ok () := by
        cases thm with
        | false => cases Result.ok_injective hs
        | true =>
          simp only [↓reduceIte] at hs
          obtain ⟨⟨b, _⟩, _, hs⟩ := bind_eq_ok hs
          cases b with
          | true => cases Result.ok_injective hs
          | false =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            exact fun hc => by cases hc
      cases Result.ok_injective h
      exact absurd rfl hp
    | inl en2 =>
      obtain ⟨G2, hp2, hg12, hthm⟩ := hS en2 rfl
      cases value with
      | none =>
        cases Result.ok_injective h
        exact ⟨G2, hp2, τ, u, replay_mono_and hg12 htyD, hthm, fun v hv => by cases hv⟩
      | some v =>
        obtain ⟨⟨r2, en3⟩, hcdv, h⟩ := bind_eq_ok h
        unfold nbe.Engine.check_decl_value at hcdv
        obtain ⟨⟨rv, en3'⟩, hcv, hcdv⟩ := bind_eq_ok hcdv
        obtain ⟨G3, hp3, hcvOut, -⟩ := check_value_sound W hp2.inv hcv
        have hg13 : LocalTable.Grows G1.locals G3.locals := grows_trans hg12 (grows_post hp3)
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases rv with
        | Ok b =>
          obtain ⟨rfl, rfl⟩ := verdict_ok hcdv
          cases b with
          | true =>
            cases Result.ok_injective hs1
            cases Result.ok_injective h
            refine ⟨G3, hp2.trans hp3, τ, u, replay_mono_and hg13 htyD, hthm,
              fun v' hv' => ?_⟩
            cases hv'
            exact ScopedEvidence.replay hp3.inv.frame.scopeEntry (hcvOut rfl) rfl
          | false =>
            cases Result.ok_injective hs1
            exfalso
            dsimp only at h
            mismatch_tail
        | Err f =>
          obtain ⟨e, rfl⟩ := verdict_err (f := f) hcdv
          cases e with
          | Unsupported _ | Internal _ =>
            cases Result.ok_injective hs1
            cases Result.ok_injective h
          | Invalid _ =>
            obtain ⟨⟨r3, en4⟩, _, hs1⟩ := bind_eq_ok hs1
            cases r3 with
            | Err _ =>
              cases Result.ok_injective hs1
              cases Result.ok_injective h
            | Ok _ =>
              obtain ⟨⟨r4, en5⟩, _, hs1⟩ := bind_eq_ok hs1
              cases r4 with
              | Err _ =>
                cases Result.ok_injective hs1
                cases Result.ok_injective h
              | Ok _ =>
                obtain ⟨⟨r5, en6⟩, _, hs1⟩ := bind_eq_ok hs1
                cases r5 with
                | Err _ =>
                  cases Result.ok_injective hs1
                  cases Result.ok_injective h
                | Ok val3 =>
                  cases val3 with
                  | true =>
                    cases Result.ok_injective hs1
                    cases Result.ok_injective h
                  | false =>
                    cases Result.ok_injective hs1
                    exfalso
                    dsimp only at h
                    mismatch_tail

end Layered.Check
