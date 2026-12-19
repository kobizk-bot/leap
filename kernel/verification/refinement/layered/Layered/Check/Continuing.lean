import Layered.Check.EnvGrow
import Layered.Check.QuotientDeclare

/-!
# Resuming a Checker (`Checker::continuing`)

`Checker::continuing` builds an engine over a store that an earlier checker left, and restores that
checker's locals. The store's context still holds the earlier locals in the ghost state; the engine
invariant holds once the restored locals back them.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Checker::continuing` (`check.rs`): over a store with its invariant, an engine whose restored locals
back the ghost's locals at the store's context satisfies the engine invariant in a world it matches. -/
theorem checker_continuing_inv {cfg : limits.Config} {W : World} {G : Ghost} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    (hinv : StoreInv W G s ev)
    (hopen : ∀ (lid : Nat) (l : LocalCode), G.locals s.context.val lid = some l →
      ∃ tyExpr, locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence W G.locals (.dependent s.context.val) (.eval CEnv.empty tyExpr l.ty))
    (h : check.Checker.continuing cfg t ev ctx s params unsafe_ locals lbs = Result.ok ck)
    (hw : WorldMatches W ck.en) :
    ∃ (G' : Ghost) (Δ : Ctx), Inv W G' Δ ck.en ∧ StoreInv W G' ck.en.s ev ∧ G'.locals = G.locals ∧
      ck.en.s.context = s.context ∧ Δ.context = s.context.val ∧ Δ.locals = G.locals s.context.val ∧
      ck.en.locals = locals ∧ ck.en.local_binders = lbs ∧ ck.en.t = t ∧ ck.en.env = ev ∧
      ck.en.context = ctx ∧ ck.gadgets = none ∧ Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧
      Δ.partial_ = false := by
  unfold check.Checker.continuing at h
  obtain ⟨e, hnew, h⟩ := bind_eq_ok h
  obtain ⟨e1, hil, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨ht, hev, hctx, -, -, -, -⟩ := engine_new_fields hnew
  obtain ⟨G', hgrown, hsinv, hGloc, hctxEq, -⟩ := engine_new_of_store_inv_grown hinv hnew
  refine ⟨G', _, hgrown e.t locals lbs (fun lid l hgl => by rw [hctxEq] at hgl ⊢; exact hopen lid l hgl) hw,
    hsinv, hGloc, hctxEq, by rw [hctxEq], by rw [hctxEq], rfl, rfl, ht, hev, hctx, rfl, rfl, rfl, rfl⟩

end Layered.Check
