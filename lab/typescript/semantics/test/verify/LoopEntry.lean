import JS.Verify

open JS JS.Shallow JS.Verify.Lib

namespace LoopEntry

structure State where
  n : Int
  table : Array (Array Number)
  i : Int

def entry (weights : Array Number) (capacity : Int) : Option State :=
  (some (len weights)).bind fun n =>
    (iadd n 1).bind fun rows =>
      (iadd capacity 1).bind fun columns =>
        (fill2 rows columns (Number.ofInt 0)).map fun table => ⟨n, table, 1⟩

def measure (s : State) : Nat := (s.n - s.i + 1).toNat

def condition (_ : State) : Option Bool := some false

theorem exit (weights : Array Number) (capacity : Int) (s : State)
    (_ : entry weights capacity = some s) :
    SM.LoopExit condition SM.skip (fun _ => True)
      (SM.whileLoop [] measure (SM.lift condition) SM.skip s : Res State Unit Unit) := by
  rw [SM.whileLoop_eq]
  simp [SM.lift, condition, SM.LoopExit]

example (weights : Array Number) (capacity : Int)
    (hw : weights.size < 4294967295) (hc : 0 ≤ capacity ∧ capacity < 4294967295) :
    let s : State := ⟨weights.size,
      Array.replicate (weights.size + 1) (Array.replicate (capacity + 1).toNat (Number.ofInt 0)), 1⟩
    (SM.whileLoop [] measure (SM.lift condition) SM.skip s : Res State Unit Unit) ≠ .stuck := by
  dsimp only
  have hrows : ((weights.size : Int) + 1).natAbs ≤ 2^53 := by omega
  ts_loop measure (fun s h => exit weights capacity s h) [entry, condition, fill2]
  all_goals simp_all

end LoopEntry
