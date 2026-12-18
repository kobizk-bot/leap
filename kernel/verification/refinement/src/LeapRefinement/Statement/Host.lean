module

public import LeapRefinement.Host.Occurrence

/-!
# The caller's obligations

What a program that embeds the kernel must respect at the kernel's public boundary, for any ABI: Rust's ownership
discipline on the handles it passes (`CallerBorrowing`) and the pairing of each call's entry with its return
(`CallReturnPairing`). Together they are `WellBehavedCaller`.
-/

@[expose] public section

namespace Leap.Statement

open Leap.Host.Occurrence

/-- How a call uses a handle: Rust's `&`, `&mut`, or a move into the callee. -/
inductive Use where
  | shared
  | exclusive
  | moved
  deriving DecidableEq

/-- An ABI's handles are the values its caller can drop. `uses c` lists the handles call `c` uses and how;
`returned c ret` lists the handles a return makes live: new ones, and moved ones it gives back. -/
structure HandleDiscipline (A : ABI) where
  uses : A.Call → List (A.Drop × Use)
  returned : (c : A.Call) → A.Return c → List A.Drop
  /-- Handles whose state is invalidated for subsequent public calls if `c` exits by unwinding
  (for Leap's session ABI: the call's receiver `Input`, never a borrowed `Checkpoint` token). -/
  retiredOnUnwind : A.Call → List A.Drop

variable {A : ABI} {p : Nat}

/-- The calls entered in `log` and not yet returned, each with the activation that entered it. -/
def OpenCalls (log : List (Label A p)) : List (Activation p × A.Call) :=
  log.foldl (fun acc l => match l.observation with
    | .enterABI c _ => (l.activation, c) :: acc
    | .leaveABI .. | .leaveUnwoundABI .. => acc.filter fun x => decide (x.1 ≠ l.activation)
    | _ => acc) []

/-- Handle `h` is live after `log`: a return in `log` made it live, and no later caller drop of `h` and no later entry
that moves `h` ended that. -/
def Live (D : HandleDiscipline A) (log : List (Label A p)) (h : A.Drop) : Prop :=
  ∃ pre l post, log = pre ++ l :: post ∧
    (∃ c args ret out, l.observation = .leaveABI c args ret out ∧ h ∈ D.returned c ret) ∧
    ∀ l' ∈ post, l'.observation ≠ .dropPublic h ∧
      ∀ c args, l'.observation = .enterABI c args → (h, Use.moved) ∉ D.uses c

/-- Rust's ownership discipline on the caller's handles:
- at most one open call per caller lane, counting calls that use no handle;
- every handle an entering call uses is live, and if an open call also uses it, both uses are `shared`;
- a caller drop finds its handle live and used by no open call. -/
def CallerBorrowing (D : HandleDiscipline A) (log : List (Label A p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log → ∀ c args, l.observation = .enterABI c args →
    (∀ act c', (act, c') ∈ OpenCalls pre → act.lane ≠ l.activation.lane) ∧
    ∀ h u, (h, u) ∈ D.uses c → Live D pre h ∧
      ∀ act c', (act, c') ∈ OpenCalls pre → ∀ u', (h, u') ∈ D.uses c' → u = .shared ∧ u' = .shared) ∧
  (∀ pre l, pre ++ [l] <+: log → ∀ h, l.observation = .dropPublic h →
    Live D pre h ∧ ∀ act c', (act, c') ∈ OpenCalls pre → ∀ u, (h, u) ∉ D.uses c')

/-- Each return closes an open call of its own activation, entered with the same call and operands, with no public
entry or return of that activation in between; and each invocation ticket stays on one lane. -/
def CallReturnPairing (log : List (Label A p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log → ∀ c args ret out, l.observation = .leaveABI c args ret out →
    (l.activation, c) ∈ OpenCalls pre ∧
    ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
      ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false) ∧
  (∀ pre l, pre ++ [l] <+: log → l.isABI = true →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.activation.ticket = l.activation.ticket →
      l'.activation.lane = l.activation.lane) ∧
  (∀ pre l, pre ++ [l] <+: log → ∀ c args, l.observation = .leaveUnwoundABI c args →
    (l.activation, c) ∈ OpenCalls pre ∧
    ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
      ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false)

/-- A receiver handle (`D.retiredOnUnwind c`, i.e. the affected `Input`) of a call that left
unwound is not passed to any later public call (`kernel-end-statement-leap.md`).
Other handles (such as a shared `Checkpoint` token
on `commitCheckpoint`) keep their normal discipline, caller `dropPublic` of any live handle (including the
retired `Input` or a live shared token) remains admitted, and moved handles remain non-`Live` under
`CallerBorrowing` (so neither a later call nor `dropPublic` can use them). -/
def NoReuseAfterUnwind (D : HandleDiscipline A) (log : List (Label A p)) : Prop :=
  ∀ pre l post, log = pre ++ l :: post →
    ∀ c args, l.observation = .leaveUnwoundABI c args →
      ∀ h ∈ D.retiredOnUnwind c,
        ∀ l' ∈ post,
          ∀ c' args', l'.observation = .enterABI c' args' → ∀ u', (h, u') ∉ D.uses c'

/-- The caller respects Rust's ownership discipline on its handles, enters and leaves each call as a matched pair
on one lane (whether returning normally or leaving unwound), and never passes a retired receiver handle
(`D.retiredOnUnwind c`) to a later public call after `c` left unwound. A call may still be open at the end of
the log; it then keeps what it uses, so a call that never leaves holds its `exclusive` and `moved` handles for
good. -/
def WellBehavedCaller (D : HandleDiscipline A) (log : List (Label A p)) : Prop :=
  CallerBorrowing D log ∧ CallReturnPairing log ∧ NoReuseAfterUnwind D log

end Leap.Statement
