import Lean.Elab.Command

/-!
`Kernel.check` and `Kernel.whnf` run the kernel on the term itself: an out-of-range projection is the kernel's
`invalidProj` exception. `Q` is structure-like for the kernel without being a registered structure, so its
constructor applications print as applications.

`Expr.proj` indices are 0-based while the pretty printer numbers fields from 1.
-/

open Lean

inductive Q where
  | mk : Nat → Nat → Q

private def q : Expr := mkApp2 (mkConst ``Q.mk) (mkRawNatLit 7) (mkRawNatLit 9)

private def kcheck (idx : Nat) : CoreM Unit := do
  let t ← ofExceptKernelException (Kernel.check (← getEnv) {} (mkProj ``Q idx q))
  IO.println s!"idx {idx} : {t}"

private def kwhnf (idx : Nat) : CoreM Unit := do
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkProj ``Q idx q))
  IO.println s!"idx {idx} ==> {r}"

/-- info: idx 0 : Nat -/
#guard_msgs in
#eval kcheck 0

/-- info: idx 0 ==> 7 -/
#guard_msgs in
#eval kwhnf 0

/-- info: idx 1 ==> 9 -/
#guard_msgs in
#eval kwhnf 1

/--
error: (kernel) invalid projection
  (Q.mk 7 9).3
-/
#guard_msgs in
#eval kcheck 2

/-- info: idx 2 ==> (Q.mk 7 9).3 -/
#guard_msgs in
#eval kwhnf 2

/-! The exception prints in the kernel's view of the environment (`Environment.checked`), whose `mainOnly` extensions
are as imported: a structure of the module prints as an application, not with structure instance notation. -/

structure P where
  a : Nat
  b : Nat

private def p : Expr := mkApp2 (mkConst ``P.mk) (mkRawNatLit 7) (mkRawNatLit 9)

private def kcheckP (idx : Nat) : CoreM Unit := do
  let t ← ofExceptKernelException (Kernel.check (← getEnv) {} (mkProj ``P idx p))
  IO.println s!"idx {idx} : {t}"

/--
error: (kernel) invalid projection
  (P.mk 7 9).3
-/
#guard_msgs in
#eval kcheckP 2
