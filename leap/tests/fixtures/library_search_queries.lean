import Lean.Elab.BuiltinCommand
import Lean.Meta.Eqns
import Lean.Meta.Tactic.LibrarySearch

open Lean Meta LibrarySearch

namespace LibrarySearchTest

theorem starA (p : Prop) (h : p) : p := h

def addTrue (n : Name) : MetaM Unit := do
  addDecl (.thmDecl { name := n, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })

def witness (n : Nat) := n + 4

def checkStars (expected : Array Name) : MetaM Unit := do
  let before := (← getNGen).curr
  let stars ← getStarLemmas
  let after := (← getNGen).curr
  let names := stars.map Prod.fst |>.filter fun n => (`LibrarySearchTest).isPrefixOf n
  unless names == expected do throwError "unexpected local star lemmas {names}"
  unless before == after do throwError "reading cached star lemmas advanced the name generator"

run_meta do
  withoutModifyingEnv do
    addTrue `LibrarySearchTest.temporary
    let some _ ← getEqnsFor? ``witness | failure
    let before := (← getNGen).curr
    discard getStarLemmas
    guard (before != (← getNGen).curr)
  guard (!(← getEnv).contains `LibrarySearchTest.temporary)
  checkStars #[``starA]
  let eq ← mkEq (mkNatLit 0) (mkNatLit 1)
  let first ← libSearchFindDecls eq
  checkStars #[``starA, ``starA]
  discard <| libSearchFindDecls (mkApp2 (mkConst ``Iff) (mkConst ``True) (mkConst ``False))
  let second ← libSearchFindDecls eq
  guard (!first.isEmpty && first == second)
  checkStars #[``starA, ``starA, ``starA, ``starA]

theorem starB (p : Prop) (h : p) : p := h

run_meta do
  checkStars #[``starA, ``starA, ``starA, ``starA]
  discard <| libSearchFindDecls (mkConst ``True)
  checkStars #[``starA, ``starA, ``starA, ``starA, ``starA, ``starB]

run_meta do
  let t := mkConst ``True
  let before ← libSearchFindDecls t
  guard (!before.any (·.1 == `LibrarySearchTest.temporary))
  realizeConst ``witness `LibrarySearchTest.witness.checked do
    let ne ← mkEq (mkConst ``Bool.true) (mkConst ``Bool.false)
    guard (!(← libSearchFindDecls ne).isEmpty)
    addTrue `LibrarySearchTest.witness.checked
  let after ← libSearchFindDecls t
  guard (after.any (·.1 == `LibrarySearchTest.witness.checked))
  guard ((after.filter (·.1 != `LibrarySearchTest.witness.checked)) == before)

run_meta do
  let imported := #[``False.elim, ``Or.elim, ``id, ``Eq.refl, ``Eq.symm, ``Eq.trans]
  let stars := (← getStarLemmas).map Prod.fst
  guard (stars.filter imported.contains == imported)
  guard (!stars.contains ``Bool.noConfusion)
  let eq ← mkEq (mkConst ``Bool.true) (mkConst ``Bool.false)
  let before ← libSearchFindDecls eq
  guard (before.contains (``Bool.eq_false_iff, .mpr))
  let arrow ← mkEq (mkConst ``Nat.succ) (mkConst ``Nat.pred)
  guard ((← libSearchFindDecls arrow).contains (``funext, .none))
  let proof ← mkEq (mkConst ``True.intro) (mkConst ``True.intro)
  guard (← libSearchFindDecls proof).isEmpty
  guard (before == (← libSearchFindDecls eq))

run_meta do
  let parsers ← libSearchFindDecls (mkConst ``Lean.TrailingParserDescr)
  guard (!parsers.isEmpty && parsers == (← libSearchFindDecls (mkConst ``Lean.ParserDescr)))
  let io ← libSearchFindDecls (mkApp (mkConst ``IO) (mkConst ``Unit))
  guard (io.contains (``IO.FS.Handle.rewind, .none))
  let arrow ← libSearchFindDecls (mkConst ``Lean.PrettyPrinter.Unexpander)
  guard (arrow.contains (`unexpandProdMk, .none))
  guard (parsers == (← libSearchFindDecls (mkConst ``Lean.TrailingParserDescr)))

end LibrarySearchTest
