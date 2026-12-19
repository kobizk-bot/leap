import Layered.Check.WorkerCalls
import Layered.Check.KnownResolutions
import Layered.Check.QuotientDeclare
import Layered.Nbe.Physical.InitEngine
import Layered.Check.WorldIn
import Layered.Stateful.Reframe

/-! The default verifier engine starts in an empty frame in a world with native authorization disabled. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Switching native arithmetic off and setting the depth limit and budget keeps `Inv`. -/
private theorem inv_without_native {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv W G Δ en)
    (depth : U32) (b : limits.Budget) (threshold : Usize) :
    Inv W G Δ { en with native := nbe.Native.Off, depth_limit := depth, budget := b, region_at := threshold } := by
  have hw : WorldMatches W { en with native := nbe.Native.Off, depth_limit := depth, budget := b, region_at := threshold } :=
    { hinv.world with
      knownReserved := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields
          (en1 := { en with native := nbe.Native.Off, depth_limit := depth, budget := b, region_at := threshold }) (en2 := en) rfl rfl hk
        exact hinv.world.knownReserved k what n e1 hc he1
      knownDecl := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields
          (en1 := { en with native := nbe.Native.Off, depth_limit := depth, budget := b, region_at := threshold }) (en2 := en) rfl rfl hk
        exact hinv.world.knownDecl k what n e1 hc he1 }
  reframe hinv using [] with [hw]

theorem verifier_engine_inv {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {hb : U64} {depth : U32} {en₀ : nbe.Engine} {rows : U32 → Option env.Decl}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (_inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolutions : KnownResolutions ev ctx kn)
    (call : nbe.Engine.without_native t ev ctx hb depth = Result.ok en₀) :
    ∃ G Δ, Inv (natFree (engineWorld en₀)) G Δ en₀ ∧ Δ.params = [] ∧
      Δ.unsafe_ = false ∧ Δ.partial_ = false ∧ Δ.locals = (fun _ => none) ∧
      StoreInv (natFree (engineWorld en₀)) G en₀.s ev ∧ FrameCurrent Δ G.locals ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ Δ.scope = en₀.scope.val ∧ en₀.d = 0#u32 := by
  unfold nbe.Engine.without_native at call
  obtain ⟨s, hdef, call⟩ := bind_eq_ok call
  obtain ⟨_, -, call⟩ := bind_eq_ok call
  obtain ⟨en1, hnew, call⟩ := bind_eq_ok call
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  obtain ⟨_, started, call⟩ := bind_eq_ok call
  obtain ⟨threshold, rfl⟩ := attempt_fields started
  cases Result.ok_injective call
  obtain ⟨het, heenv, hectx, hkn, hpk, hex, -⟩ := engine_new_fields hnew
  have hkn' : en1.known = kn := Result.ok_injective (hkn.symm.trans known)
  have ho : OuterOKIn false rows en1 := by
    refine ⟨?_, ?_, ?_, ⟨fun k x h => (by rw [hpk] at h; cases h), fun k x h => (by rw [hex] at h; cases h)⟩,
      engine_new_declMetaAgrees envOK.table envOK.quotKind hnew, ?_, ?_, trivial⟩
    · rw [het]; exact store
    · rw [het]; exact levels
    · rw [het]; exact _inst
    · rw [het, heenv, hectx]; exact envOK
    · rw [heenv, hectx, hkn']; exact resolutions.knownOK
  have hW : engineWorld { en1 with native := nbe.Native.Off, depth_limit := depth, budget := b, region_at := threshold } =
      engineWorld en1 := engineWorld_congr rfl rfl rfl rfl
  obtain ⟨G, Δ, inv, sinv, fc, hdep, hctx0, hpar, hsc, hu, hpa, hloc0, hd⟩ :=
    engine_new_default_inv (W := natFree (engineWorld en1)) hdef hnew ho.world
  refine ⟨G, Δ, ?_, by rw [hpar]; rfl, hu, hpa, hloc0, ?_, fc, hdep, hctx0, hsc, hd⟩
  · rw [hW]; exact inv_without_native inv depth b threshold
  · rw [hW]; exact sinv

end Layered.Check
