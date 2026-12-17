module
@[expose] public section

/-! A target whose only change under `dsimp` is the instantiation of assigned metavariables is no progress:
`replaceTargetDefEq` compares the targets instantiated and keeps the goal. `apply` leaves `?β`, `?f` and `?g` assigned
in the goal it makes (kernel-aeneas's `ProbeDispatch`, whose `try dsimp!` after `apply bind_cont_congr; intro ly` does
nothing). -/

def keep (n : Nat) : Nat := n

theorem bind_congr' {α β : Type} (x : Option α) {f g : α → Option β} (h : ∀ a, f a = g a) :
    x.bind f = x.bind g :=
  congrArg (Option.bind x) (funext h)

theorem bind_keep (x : Option Nat) : x.bind (fun n => some n) = x.bind (fun n => some (keep n)) := by
  apply bind_congr'
  intro n
  fail_if_success dsimp
  rfl
