import CompPoly.Bivariate.Bytes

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

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval show IO _ from do
  let n := (← IO.getRandomBytes 0).size + 10000
  let ref ← IO.mkRef (delayedLength n)
  discard <| IO.wait <| Task.spawn fun _ => ref
  discard <| cost (← ref.get) n
  let prior ← ref.swap (delayedLength (n + 1))
  let swapped ← cost (← ref.get) (n + 1)
  ref.modify fun _ => delayedLength (n + 2)
  let modified ← cost (← ref.get) (n + 2)
  let chain := (Task.pure n).bind fun k => Task.pure (delayedLength (k + 3))
  let bound ← cost (← IO.wait chain) (n + 3)
  let job ← BaseIO.asTask (pure (delayedLength (n + 4)))
  let submitted ← cost (← IO.wait job) (n + 4)
  let next ← BaseIO.mapTask (fun _ => pure (delayedLength (n + 5))) job
  let mapped ← cost (← IO.wait next) (n + 5)
  discard (cost prior n)
  let baseline ← cost prior n
  return [swapped, modified, bound, submitted, mapped].map (· == baseline)

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval show IO _ from do
  let n := (← IO.getRandomBytes 0).size + 10000
  let (pushed, replaced, updated) ← TaskThunkEdits.edit n
  let forced := delayedLength n
  discard <| cost forced n
  let baseline ← cost forced n
  let unshared ← cost (TaskThunkEdits.delayed n) n
  let a ← cost pushed (n + 1)
  let b ← cost replaced (n + 2)
  let c ← cost updated (n + 3)
  return decide (unshared > baseline) :: [a, b, c].map (· == baseline)
