/-! `decide +kernel` gets the kernel's verdict on its lemma within the tactic (`mkAuxLemma` under `Elab.async :=
false`), though our build checks a command's declarations after it: `fail_if_success` sees the kernel refuse the proof
through a function by well-founded recursion. -/

def wfFoo : List α → Nat
  | [] => 0
  | _::xs => 1 + (wfFoo xs)
termination_by xs => (xs.length, 0)

example : wfFoo ([] : List Unit) = 0 := by
  fail_if_success decide +kernel
  simp [wfFoo]

theorem mustCatch : wfFoo ([] : List Unit) = 0 := by
  fail_if_success decide +kernel
  simp [wfFoo]

theorem afterKernelQuery : wfFoo ([] : List Unit) = 0 := mustCatch
