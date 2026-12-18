/- A thunk crossing a task boundary excludes its evaluation from the forcing thread's heartbeats. -/
@[noinline] def delayedLength (n : Nat) : Thunk Nat := .mk fun _ => (List.range n).length

@[noinline] def nestedLength (n : Nat) : Thunk (Thunk Nat) := .mk fun _ => delayedLength (n + 1)

@[noinline] def cost (t : Thunk Nat) (expected : Nat) : IO Nat := do
  let before ← IO.getNumHeartbeats
  unless t.get == expected do throw <| IO.userError "unexpected length"
  return (← IO.getNumHeartbeats) - before

/-- info: (true, [true, true, true, true, true, true, true, true]) -/
#guard_msgs in
#eval show IO _ from do
  let n := (← IO.getRandomBytes 0).size + 10000
  let localValue := delayedLength n
  let localCost ← cost localValue n
  let baseline ← cost localValue n
  let ref ← IO.mkRef (delayedLength (n + 1))
  discard <| IO.wait (Task.spawn fun _ => ref)
  let captured ← cost (← ref.get) (n + 1)
  ref.set (delayedLength (n + 2))
  let written ← cost (← ref.get) (n + 2)
  let pureTask := Task.pure (delayedLength (n + 3))
  discard <| IO.wait (Task.spawn fun _ => pureTask)
  let pureResult ← cost pureTask.get (n + 3)
  let outer := nestedLength (n + 3)
  discard <| IO.wait (Task.spawn fun _ => outer)
  let nested ← cost outer.get (n + 4)
  let result ← IO.wait (Task.spawn fun _ => delayedLength (n + 5))
  let returned ← cost result (n + 5)
  let promise ← IO.Promise.new (α := Thunk Nat)
  let continuation := delayedLength (n + 6)
  let task := promise.result?.map (sync := true) fun _ => continuation
  let promised := delayedLength (n + 7)
  promise.resolve promised
  let pending ← cost (← IO.wait task) (n + 6)
  let resolved ← cost promised (n + 7)
  let explicit ← Runtime.markMultiThreaded (delayedLength (n + 9))
  let marked ← cost explicit (n + 9)
  let immediate := (Task.pure n).map (sync := true) fun k => delayedLength (k + 8)
  let eager ← cost immediate.get (n + 8)
  return (localCost > baseline && eager > baseline,
    [captured, written, pureResult, nested, returned, pending, resolved, marked].map (· == baseline))
