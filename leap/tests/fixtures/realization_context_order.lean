/-! A realization runs in the environment its constant enabled realizations in, which holds the realization contexts
of the constants enabled before it: `FixtureTree.val`'s unfolding equation, realized below, unfolds its body through
`FixtureTree.valList`, enabled after it, so simp's `congr_simp` for `valList` fails there (stock's
`mkCongrSimpForConst?` falls back to an unnamed theorem) and this module records no `valList.congr_simp`. -/

inductive FixtureTree where
  | leaf : Nat → FixtureTree
  | node : List FixtureTree → FixtureTree

mutual
def FixtureTree.ok : FixtureTree → Bool
  | .leaf _ => true
  | .node ts => FixtureTree.okList ts
def FixtureTree.okList : List FixtureTree → Bool
  | [] => true
  | t :: ts => t.ok && FixtureTree.okList ts
end

mutual
def FixtureTree.val (t : FixtureTree) (h : t.ok = true) : Nat :=
  match t with
  | .leaf n => n
  | .node ts =>
    have hts : FixtureTree.okList ts = true := by simpa [FixtureTree.ok] using h
    let vs := FixtureTree.valList ts hts
    vs.sum
def FixtureTree.valList (ts : List FixtureTree) (h : FixtureTree.okList ts = true) : List Nat :=
  match ts, h with
  | [], _ => []
  | t :: ts, h =>
    FixtureTree.val t (by simp_all [FixtureTree.okList]) :: FixtureTree.valList ts (by simp_all [FixtureTree.okList])
end

private theorem FixtureTree.val_realize_eqns : True := by
  have := @FixtureTree.val.eq_def
  have := @FixtureTree.val.eq_1
  trivial
