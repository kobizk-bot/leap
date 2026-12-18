module

public import LeapRefinement.EndStatement.Calls
public import LeapRefinement.Statement.PureHost

/-!
# The simple host's view of a host state

The public handles of a `HostState`, the state at which layer (A) (one simple-host step
simulates one model step) meets layer (B) (a run of the kernel refines a run of the simple host).
-/

@[expose] public section

namespace Leap.EndStatement

open Leap.Statement

/-- The simple host's view of a host state: its public handles, without the owner-ID and limit fields. -/
def _root_.Leap.Statement.HostState.toSimple (st : HostState) : SimpleState :=
  ⟨st.inputs, st.nextInputId, st.tokens, st.nextTokenEvent⟩

theorem _root_.Leap.Statement.HostState.empty_toSimple : HostState.empty.toSimple = SimpleState.empty := rfl

end Leap.EndStatement
