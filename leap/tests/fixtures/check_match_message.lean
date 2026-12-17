module
public meta import Lean.Elab.Command

open Lean Elab Command

/-! `#check` elaborates its term under `withoutModifyingEnv` and renders the message afterwards in the environment
the elaboration left: the `match` the term makes shows through its matcher's info there, though going back to the
earlier environment took the matcher's record out of the module's states. -/

/--
info: fun b =>
  (match (motive := Bool → Bool → Bool) b with
    | false => fun x => x
    | true => fun x => !x)
    b : Bool → Bool
-/
#guard_msgs in
#check (fun b : Bool => (match b with | false => fun x => x | true => fun x => !x) b)

run_cmd elabCommand (← `(def runCmdMatcher (n : Nat) : Nat := match n with | 0 => 1 | _ => 2))

/--
info: fun s =>
  match s with
  | "a" => "b"
  | x => "c" : String → String
-/
#guard_msgs in
#check fun (s : String) => match s with | "a" => "b" | _ => "c"

/-! An `example` elaborates under the native elaborator's checkpoint and goes back to it at its end: the goal a
tactic traced shows the `match` the statement makes through its matcher's info, though the records the example took
left the module's log. -/

/--
trace: ⊢ (match 1, false with
    | 0, true => 1
    | x, x_1 => 2) =
    2
-/
#guard_msgs in
example : (match 1, false with | 0, true => 1 | _, _ => 2) = 2 := by
  trace_state
  rfl

/--
trace: ⊢ (match 1 - 1, false with
    | 0, true => 1
    | 0, false => 2
    | x, x_1 => 3) =
    2
-/
#guard_msgs in
example (c : Bool) (h : c = false) : (match 1 - 1, c with | 0, true => 1 | 0, false => 2 | _, _ => 3) = 2 := by
  subst h
  trace_state
  rfl

/-- info: fun b => Bool.rec 0 1 b -/
#guard_msgs in
#reduce (proofs := true) (types := true) fun (b : Bool) => (match b with | true => 1 | false => 0 : Nat)
