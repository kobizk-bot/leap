-- Lean 4.37 `listTreeLit` (`Init/Data/List/Notation.lean:45-62`, `Lean/Elab/Extra.lean:80-106`):
-- list/array literals with `elemsAndSeps.size >= 64` expand to `%[ ... ]` and elaborate to a
-- balanced tree of `let x : List α := ...` bindings (rather than Lean 4.36's `have y := ...`).

-- 32 elements without trailing comma (`size = 63 < 64`): plain `List.cons` chain.
def list32NoTrail : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
]

-- 32 elements WITH trailing comma (`size = 64 >= 64`): `listTreeLit` balanced `let x` tree.
def list32Trail : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
]

-- 36-element array literal (`#[ ... ]` -> `List.toArray [ ... ]` -> `listTreeLit`), plus
-- `simp only [arr36]` realizing `arr36.eq_1` whose type directly embeds the `let x` tree.
def arr36 : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
  12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35
]

theorem arr36_size : arr36.toList.length = 36 := by
  simp only [arr36]
  decide

theorem list32Trail_eq : list32Trail = list32NoTrail := by
  simp only [list32Trail, list32NoTrail]

-- Direct `%[ ... ]` syntax: empty, < 8 elements, >= 8 elements, inferred element type, and coercion.
def directEmpty : List Nat := %[]
def directSmall := %[1, 2, 3]
def directTree := %[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def directCoe (n : Nat) : List Int := %[n, 1, 2, 3, 4, 5, 6, 7, 8]

theorem directTree_len : directTree.length = 10 := by
  simp only [directTree]
  rfl
