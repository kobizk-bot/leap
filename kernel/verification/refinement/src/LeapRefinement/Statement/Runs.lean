module

public import LeapRefinement.Statement.KernelAPI
public import LeapRefinement.Statement.BuildPremises
public import LeapRefinement.Host.WellBehaved
public import LeapRefinement.Statement.Host

/-!
# Runs of a build

The transcripts a process running build `b` can show: every run of the extracted kernel on a
well-behaved host (`WellBehavedHost`) under a well-behaved caller (`Run.WellBehavedCaller`),
projected to its normally returning public calls in return order.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Leap.EndStatement

/-- `tr` is what some run of build `b` showed: the normally returning public calls (including
concurrent overlapping spans on distinct receivers under Rust's aliasing rule), in return order. -/
def Runs (b : BuildIdentity) (tr : Transcript) : Prop :=
  ∃ (H : Host sessionABI) (_ : WellBehavedHost H) (r : Run b H),
    b.kernel = extractedImage ∧ r.WellBehavedCaller ∧ r.transcript = tr

end Leap.Statement
