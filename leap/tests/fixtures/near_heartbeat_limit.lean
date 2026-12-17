/-!
Each declaration runs within about 15% of the heartbeats stock spends on it (`maxHeartbeats` in thousands). The first
ones read the simp, grind and instance extensions, whose imported states Lean's import builds before any command runs.
-/

-- `simp` with list lemmas: stock spends about 138 thousand.
set_option maxHeartbeats 160 in
example (xs ys zs : List Nat) : (xs ++ ys ++ zs ++ []).length = xs.length + ys.length + zs.length := by
  simp [List.length_append, Nat.add_assoc]

-- `grind` on linear arithmetic: about 87 thousand.
set_option maxHeartbeats 100 in
example (x y : Nat) (h : x + 2 = y) (h2 : y < 10) : x < 8 := by grind

-- `omega`: about 64 thousand.
set_option maxHeartbeats 74 in
example (a b c d e : Nat) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) : a + 4 ≤ e := by omega

-- Instance synthesis of a nested `DecidableEq`, not compiled: about 21 thousand.
set_option maxHeartbeats 25 in
noncomputable example : DecidableEq (List (Nat × Option (List Bool))) := inferInstance

-- Term elaboration of a definition, not compiled: about 18 thousand.
set_option maxHeartbeats 21 in
noncomputable def bigTerm : List (Nat × String) := (List.range 200).map fun i => (i * i, toString i)

-- Definitional unfolding through `rfl`: about 240 thousand.
set_option maxHeartbeats 276 in
example : (List.replicate 120 1).foldl (· + ·) 0 = 120 := rfl
