import Layered.Check.KnownResolutions
import Layered.Check.PooledVerdicts

/-!
# The query loop (`parse/query.rs`)

`Input::query` flushes, checks the string literals of its operands, seeds a store with the pooled native receipts of the live context and runs passes of a checker over the live context with native operations on demand. A pass that requests a native operation authorizes it, records the verdict and starts again over the returned terms; the pass that requests nothing gives the answer.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- The checker of a query pass at terms `t` and store `s`: a checker over the live context with native operations on
demand, at the configuration the query read. -/
def QueryChecker (mask : Option (alloc.sync.Arc synthetic.OpaqueMask))
    (ev : env.Environment) (params : alloc.vec.Vec U32) (t : term.Terms) (s : nbe.Store)
    (ck : check.Checker) : Prop :=
  ∃ cfg v ck0, alloc.vec.CloneVec.clone core.clone.CloneU32 params = Result.ok v ∧
    check.Checker.new cfg t ev (liveContext mask) s v = Result.ok ck0 ∧
    ck = { ck0 with en := { ck0.en with native := .OnDemand } }

/-- A query pass answers `r` with checker `ck'`, which requests `wanted`. -/
def QueryPass (mask : Option (alloc.sync.Arc synthetic.OpaqueMask))
    (ev : env.Environment) (params : alloc.vec.Vec U32) (q : parse.query.Query) (n : Usize)
    (t : term.Terms) (s : nbe.Store) (ck : check.Checker)
    (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)) (ck' : check.Checker)
    (wanted : Option U32) : Prop :=
  QueryChecker mask ev params t s ck ∧ parse.query.answer ck q n = Result.ok (r, ck') ∧ ck'.en.wanted = wanted


/-- The query's guards: its flush, then the no-free and string-literal checks of each operand, the left one first. -/
def QueryStart (inp : parse.Input) (q : parse.query.Query) (ready : parse.Input) (store : nbe.Store) : Prop :=
  ∃ flushed known hm, inp.flush = Result.ok (.Ok (), flushed) ∧
    (match q with
     | .Whnf e | .Infer e =>
         scope_backend.Storage.has_free_at flushed.t.scope e = Result.ok false ∧
         flushed.check_string_literals e = Result.ok (.Ok (), ready)
     | .DefEq a b =>
         scope_backend.Storage.has_free_at flushed.t.scope a = Result.ok false ∧
         scope_backend.Storage.has_free_at flushed.t.scope b = Result.ok false ∧
         ∃ mid, flushed.check_string_literals a = Result.ok (.Ok (), mid) ∧
           mid.check_string_literals b = Result.ok (.Ok (), ready)) ∧
    ready.live_known = Result.ok known ∧ ready.pooled_verdicts known = Result.ok hm ∧
    nbe.Store.with_verdicts known hm = Result.ok store



/-- The first pass starts from the live receipts of the post-guard input. -/
theorem QueryStart.verdicts {inp ready : parse.Input} {q : parse.query.Query} {store : nbe.Store}
    (start : QueryStart inp q ready store)
    (base : HolderOK ready.t ready.env ready.base_verdicts.1 ready.base_verdicts.2)
    (pool : ∀ s ∈ ready.stores.val, HolderOK ready.t ready.env s.verdict_known s.native) :
    VerdictsOK ready.t ready.env synthetic.Context.LIVE store.native := by
  obtain ⟨_, _, _, _, _, hk, hp, hs⟩ := start
  exact (query_store_verdicts base pool hk hp hs).2.1

end Layered.Check
