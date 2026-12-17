import Lean.Elab.Term

/-! An exception a term elaborator written in Lean throws reaches the native elaborator with its `MessageData` and its
reference. A runtime error, which `errToSorry` lets through, is logged where Lean's `logException` puts it: at the
command for a reference with no position, else at the reference. An error whose message has terms prints them with
Lean's formatter where it is logged: in a Lean caller the native elaborator raises it back into, and in the native
elaborator's merged error of an overloaded notation, each alternative's at its reference. -/

open Lean Elab Term Meta

elab "depthAtMissing" : term => throwMaxRecDepthAt .missing

/--
@ +1:0...25
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs (positions := true) in
#check depthAtMissing + 1

elab "depthAt " t:term : term => throwMaxRecDepthAt t

/--
@ +1:15...22
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs (positions := true) in
#check depthAt (2 + 3)

elab "typed " t:term : term => do
  let e ← elabTerm t none
  throwErrorAt t m!"the term{indentExpr e}\nhas type{indentExpr (← inferType e)}"

elab "noSorry " t:term : term => withoutErrToSorry (elabTerm t none)

/--
@ +1:22...35
error: the term
  1 + 1
has type
  Nat
-/
#guard_msgs (positions := true) in
#check noSorry (typed (1 + 1 : Nat))

syntax (name := ambA) "amb " term : term
syntax (name := ambB) "amb " term : term

@[term_elab ambA] def elabAmbA : TermElab := fun stx _ => do
  let e ← elabTerm stx[1] none
  throwErrorAt stx[1] m!"A rejects{indentExpr e}"

@[term_elab ambB] def elabAmbB : TermElab := fun _ _ =>
  throwError m!"B rejects {Lean.mkConst ``Nat.succ}"

/--
@ +1:7...18
error: overloaded, errors 
  B rejects Nat.succ
  
  68:11 A rejects
    3 * 4
-/
#guard_msgs (positions := true) in
#check amb (3 * 4)
