module

public import Kernel
meta import LeapRefinement.Host.DefinitionPin
meta import LeapRefinement.Host.ReadCheck

/-!
# The in-house models of `Kernel.FunsExternal`, pinned

`CancelToken`, `NEVER`, `CancelToken::never`, `CancelToken::poll`, `DECLARING` and `Limits::declaring`
(`kernel/src/limits.rs:85-95, 119-152`) and `parse::catch_worker` (`kernel/src/parse.rs:3502-3504`) are defined in
`Kernel.FunsExternal` from their Rust text, which `check-opaque-sources.py` pins. Each definition, and the `Limits: Copy`
dictionary `DECLARING.get()` takes, is checked against the reviewed Lean term here; the controls below fail on bodies
that differ.
-/

noncomputable section
open Aeneas Aeneas.Std Result Kernel

namespace Leap.Host.ExternalPins

-- `static NEVER: AtomicBool = AtomicBool::new(false);`, the host's cell 1.
check_definition_pinned limits.NEVER := ok ⟨1, false⟩

-- `pub(crate) const fn never() -> Self { CancelToken(&NEVER) }`
check_definition_pinned limits.CancelToken.never := do
  let f ← limits.NEVER
  ok ⟨f⟩

-- `pub(crate) fn poll(&mut self) -> bool { self.0.load(Ordering::Relaxed) }`
check_definition_pinned limits.CancelToken.poll := fun t => do
  let b ← core.sync.atomic.AtomicBoolAlign1U8.load t.flag core.sync.atomic.Ordering.Relaxed
  ok (b, t)

-- `thread_local! { static DECLARING: Cell<Limits> = { ...; Cell::new(Limits { config, ..Limits::none() }) }; }`, the
-- host's key 0.
check_definition_pinned limits.DECLARING := ok ⟨0⟩

-- `#[derive(Clone, Copy)] struct Limits`: a copy is the value.
check_definition_pinned limits.DECLARING.limitsCopy := { cloneInst := { clone := fun l => ok l } }

-- `pub(crate) fn declaring() -> Self { DECLARING.get() }`
check_definition_pinned limits.Limits.declaring := do
  let k ← limits.DECLARING
  std.thread.local.LocalKeyCell.get limits.DECLARING.limitsCopy k

-- `std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || f(state, out))).map_err(|_| ())`: the closure owns
-- `f` and `state`, borrows `out`, and calls `f` once.
check_definition_pinned parse.catch_worker := @fun S _ _ F inst state out f =>
  std.panic.catch_unwind ⟨fun (c : F × S) o => inst.call_once c.1 (c.2, o)⟩ (f, state) out

/-- A poll whose body reads no flag. -/
def pollWithoutLoad (t : limits.CancelToken) : Result (Bool × limits.CancelToken) := ok (false, t)

-- The control: a poll body that differs from the pinned one fails.
fails_closed "is not the pinned definition"
check_definition_pinned Leap.Host.ExternalPins.pollWithoutLoad := fun t => do
  let b ← core.sync.atomic.AtomicBoolAlign1U8.load t.flag core.sync.atomic.Ordering.Relaxed
  ok (b, t)

/-- A `catch_worker` whose closure passes the `out` it captured rather than the one `catch_unwind` lends it. -/
def catchWorkerCapturingOut {S : Type _} {O : Type _} {R : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F (S × O) (R × O)) (state : S) (out : O) (f : F) :
    Result ((core.result.Result R Unit) × O) :=
  std.panic.catch_unwind ⟨fun (c : F × S) _ => inst.call_once c.1 (c.2, out)⟩ (f, state) out

-- The control: a `catch_worker` body that differs from the pinned one fails.
fails_closed "is not the pinned definition"
check_definition_pinned Leap.Host.ExternalPins.catchWorkerCapturingOut := @fun S O R F inst state out f =>
  std.panic.catch_unwind ⟨fun (c : F × S) o => inst.call_once c.1 (c.2, o)⟩ (f, state) out

end Leap.Host.ExternalPins
