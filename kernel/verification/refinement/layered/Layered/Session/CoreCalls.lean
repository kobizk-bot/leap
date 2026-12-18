import Layered.Session.Core
import Layered.Check.PagesUnpacked

/-!
# The physical core across inspections, view naming and memory calls

These calls write no field the core reads: inspections have no mutable input, the two naming calls return their input on idle views, the flag getter clears one flag, and a memory release rewrites only the store pool and trims pages that an unpacked input does not have.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- The release loop rewrites only the store pool. -/
theorem release_loop_frame : ∀ (i : parse.Input) (j : Usize) (i' : parse.Input),
    parse.Input.release_checking_memory_loop i j = Result.ok i' → { i' with stores := i.stores } = i := by
  partial_induct parse.Input.release_checking_memory_loop
  intro loop ih i j i' h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact congrArg (fun x : parse.Input => { x with stores := i.stores }) (ih _ _ _ h)
  · cases Result.ok_injective h
    rfl

end Layered.Session
