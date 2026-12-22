namespace TaskThunkEdits

structure Box where
  value : Thunk Nat
  key : Nat

@[noinline] def delayed (n : Nat) : Thunk Nat := .mk fun _ => (List.range n).length

/- Mark an exclusive compound, change its children, and share it again. The new child
must cross the second task boundary even if the update reuses the allocation. -/
@[noinline] def edit (n : Nat) : IO (Thunk Nat × Thunk Nat × Thunk Nat) := do
  let a ← Runtime.markMultiThreaded ((Array.emptyWithCapacity 2).push (delayed n))
  let a ← Runtime.markMultiThreaded (a.push (delayed (n + 1)))
  let pushed := a[1]!
  let a ← Runtime.markMultiThreaded (a.set! 0 (delayed (n + 2)))
  let box ← Runtime.markMultiThreaded ({ value := delayed n, key := n } : Box)
  let box ← Runtime.markMultiThreaded { box with value := delayed (box.key + 3) }
  return (pushed, a[0]!, box.value)

end TaskThunkEdits
