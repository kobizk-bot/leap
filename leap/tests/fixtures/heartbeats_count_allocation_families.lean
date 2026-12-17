/-!
Heartbeats count the objects Lean's runtime makes with `lean_alloc_small_object` (constructor objects, thunks, tasks,
promises, references, big numbers), one each, and not those made with `lean_alloc_object` (closures, arrays, scalar
arrays, strings). Each line is the count per item (the list cells holding the items included): the difference between
the counts for 2000 and for 1000 items, divided by 1000, so that the work around the loop cancels.
-/

def ctors : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => ctors n (n :: acc)

def closures : Nat → List (Nat → Nat) → List (Nat → Nat)
  | 0, acc => acc
  | n + 1, acc => closures n ((· + n) :: acc)

def pushes (n : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty n
  for i in [:n] do a := a.push i
  return a

def strings (n : Nat) : List String := (List.range n).map fun i => String.singleton (Char.ofNat (97 + i % 26))

def bigs (n : Nat) : List Nat := (List.range n).map fun i => 2 ^ 70 + i

def thunks (n : Nat) : List (Thunk Nat) := (List.range n).map fun i => Thunk.mk fun _ => i

def refs (n : Nat) : IO (List (IO.Ref Nat)) := (List.range n).mapM fun i => IO.mkRef i

def pureTasks (n : Nat) : List (Task Nat) := (List.range n).map Task.pure

def countIO (f : Nat → IO Nat) : IO Int := do
  -- The sizes are read at run time, so that the compiler cannot compute the results before the first count.
  let sizes ← IO.mkRef (1000, 2000)
  let (m, n) ← sizes.get
  -- A first run, not counted, does the work done once (the first call's).
  let w ← f m
  let h0 ← IO.getNumHeartbeats
  let a ← f m
  let h1 ← IO.getNumHeartbeats
  let b ← f n
  let h2 ← IO.getNumHeartbeats
  -- The results are used, so that the computations are not dropped.
  if w + a + b != 4000 then throw <| IO.userError "unexpected result"
  return ((h2 - h1 : Nat) - (h1 - h0 : Nat) : Int) / 1000

def count (f : Nat → Nat) : IO Int := countIO fun n => pure (f n)

#eval do
  IO.println s!"constructors {← count fun n => (ctors n []).length}"
  IO.println s!"closures {← count fun n => (closures n []).length}"
  IO.println s!"array pushes {← count fun n => (pushes n).size}"
  IO.println s!"strings {← count fun n => (strings n).length}"
  IO.println s!"big numbers {← count fun n => (bigs n).length}"
  IO.println s!"thunks {← count fun n => (thunks n).length}"
  IO.println s!"references {← countIO fun n => return (← refs n).length}"
  IO.println s!"pure tasks {← count fun n => (pureTasks n).length}"
