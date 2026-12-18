import Layered.Check.DeclareFrames
import Layered.Session.Flush
import Layered.Session.Declare
import Layered.Check.StageTrack
import Layered.Session.Reach

/-!
# The physical frame of a declared inductive block: the route through `declare`

`Input::declare` (`declaration.rs:223-245`) on an input that is no import root and has no current view: the
transaction is ready on an unfailed input, the root check is skipped, `screen_copy_names` only reads, the
visibility loop of a repeated name only reads, and `register_installed` runs only in a module. So the returned
input is the input itself or `declare_inner`'s output, with the failure flag set exactly on an error
(`transaction_result`, `parse/transaction.rs:486-491`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `transaction_result` sets the failure flag exactly on an error. -/
def failOn (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (inp : parse.Input) : parse.Input :=
  match r with
  | .Ok _ => inp
  | .Err _ => { inp with transaction_failed := true }

theorem transaction_result_eq {inp out : parse.Input}
    {r r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.transaction_result inp r = Result.ok (r', out)) : r' = r ∧ out = failOn r inp := by
  unfold parse.transaction.Input.transaction_result core.result.Result.is_err at h
  cases r <;> simp only [bind_ok, ↓reduceIte, Bool.false_eq_true] at h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h) <;> exact ⟨rfl, rfl⟩

/-! ### What the returned input keeps of `add_typed`'s output -/

theorem spelling_congr {a b : parse.Input} (he : b.env = a.env) (hv : b.views = a.views) (text : Str) :
    parse.views.Input.spelling b text = parse.views.Input.spelling a text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  rw [he, hv]

/-- The cached context reads the environment, the context fields and the views. -/
theorem CachedContextOK.congr {a b : parse.Input} (h : CachedContextOK a) (he : b.env = a.env)
    (hc : b.context = a.context) (hg : b.generations = a.generations) (hv : b.views = a.views) :
    CachedContextOK b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [he, hc]; exact h1, by rw [hc]; exact h2, by rw [hc, hg]; exact h3,
    fun text sp o ho => ?_⟩
  rw [spelling_congr he hv] at ho
  rw [he, hc]
  exact h4 text sp o ho

theorem TermsPrefix.refl (t : term.Terms) : TermsPrefix t t := Layered.Check.TermsPrefix.refl t

theorem NamesPrefix.refl (e : env.Environment) : NamesPrefix e e := ⟨List.prefix_refl _, List.prefix_refl _⟩

end Layered.Session
