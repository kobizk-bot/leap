import Layered.Check.ModuleInstallRows
import Layered.Check.Transaction
import Layered.Check.FlushFrames
import Layered.Check.ModuleOwnerJournal
import Layered.Session.Declare
import Layered.Session.Transactions
import Layered.Check.NameTables

/-! # Declaration and registry lookups across artifact checkpoint closes -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (lookupDeclInMap arenaLen MapRecord)
open Leap.Statement (NonZeroUsize)
open Leap.Refinement.Terms

namespace Layered.Check.ModuleCodec

/-- The returned rollback either refuses at ownership or rewinds the arenas and maps
directly after clearing queued work and checking stores. -/
theorem checkpoint_rollback_frame {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : parse.transaction.Input.rollback before cp = Result.ok (status, after)) :
    (∃ error, status = .Err error ∧ after = before) ∨
      ∃ frozen, status = .Ok () ∧
        term.Terms.freeze before.t = Result.ok frozen ∧
        term.Terms.rewind frozen cp.terms = Result.ok after.t ∧
        env.Environment.rollback_transaction before.env cp.names = Result.ok after.env ∧
        parse.views.ModuleViews.rollback before.views after.t after.env cp.views = Result.ok after.views ∧
        after.transaction = cp.parent := by
  unfold parse.transaction.Input.rollback at call
  obtain ⟨owner, _, call⟩ := bind_eq_ok call
  cases owner with
  | Err error =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨error, rfl, rfl⟩
  | Ok _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨clearedInp, cleared, call⟩ := bind_eq_ok call
    unfold parse.transaction.Input.clear_checking_stores at cleared
    iterate 2 obtain ⟨_, _, cleared⟩ := bind_eq_ok cleared
    cases Result.ok_injective cleared
    obtain ⟨frozen, freezeAt, call⟩ := bind_eq_ok call
    obtain ⟨terms, rewindAt, call⟩ := bind_eq_ok call
    obtain ⟨forgotInp, forgot, call⟩ := bind_eq_ok call
    unfold declaration.identical.Input.forget_fingerprints at forgot
    obtain ⟨_, _, forgot⟩ := bind_eq_ok forgot
    cases Result.ok_injective forgot
    obtain ⟨envAfter, envAt, call⟩ := bind_eq_ok call
    iterate 10 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨viewsAfter, viewsAt, call⟩ := bind_eq_ok call
    obtain ⟨self3, hrefresh, call⟩ := bind_eq_ok call
    unfold parse.views.Input.refresh_context at hrefresh
    iterate 4 obtain ⟨_, _, hrefresh⟩ := bind_eq_ok hrefresh
    simp only [↓reduceIte] at hrefresh
    iterate 4 obtain ⟨_, _, hrefresh⟩ := bind_eq_ok hrefresh
    cases Result.ok_injective hrefresh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inr ⟨frozen, rfl, freezeAt, rewindAt, envAt, viewsAt, rfl⟩

theorem native_name_get (input : parse.Input) (i : U32) :
    parse.views.Input.native_module_name input i =
      Aeneas.Std.bind (moduleMapGet input.views.native_modules i)
        (fun found => .ok (found.map alloc.sync.Arc.as_ref)) := by
  unfold parse.views.Input.native_module_name
  apply congrArg (Aeneas.Std.bind (moduleMapGet input.views.native_modules i))
  funext found
  cases found <;>
    simp [core.option.Option.map, alloc.sync.Arc.as_ref,
      alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once]

end Layered.Check.ModuleCodec
