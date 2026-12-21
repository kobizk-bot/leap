import Lean

open Lean

private def checkLeft (t : Syntax.Traverser) : Elab.Command.CommandElabM Unit := do
  let expected := if t.parents.isEmpty then t else t.up.down (t.idxs.back! - 1)
  let got := t.left
  unless got.cur == expected.cur && got.idxs == expected.idxs && got.parents == expected.parents do
    throwError "incorrect left sibling or saved parent"

run_cmd do
  let a := Syntax.atom .none "a"
  let b := Syntax.atom .none "b"
  let pair := Syntax.node .none `pair #[a, b]
  let root := Syntax.Traverser.fromSyntax (Syntax.node .none `outer #[a, pair])
  checkLeft root
  let right := (root.down 1).down 1
  let moved := (right.setCur a).left
  unless moved.cur == a && moved.idxs == #[1, 0] && moved.left.up.cur == Syntax.node .none `pair #[a, a] &&
      right.up.cur == pair && right.cur == b do
    throwError "lost an edit or changed a shared branch"
  for stx in [pair, a, Syntax.missing] do
    for i in [0, 1, 2, 3, 2^80] do
      checkLeft (((Syntax.Traverser.fromSyntax stx).down i).setCur b)
      checkLeft ⟨b, #[stx], #[i]⟩
