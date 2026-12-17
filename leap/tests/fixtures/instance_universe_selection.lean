module

public meta import Lean.DeclarationRange
public meta import Lean.Meta.Basic
public section

/-! A namespaced `instance` (`instance A.b.{u}`) has its whole `declId` as selection range, universe parameters
included; a namespaced `def`'s is its identifier (`Mathlib.Algebra.Category.ModuleCat.Injective`'s
`ModuleCat.ulift_injective_of_injective`). -/

namespace P

instance Foo.bar.{w} : Inhabited (ULift.{w} Nat) := ⟨⟨0⟩⟩

instance baz.{w} : Inhabited (ULift.{w} Int) := ⟨⟨0⟩⟩

def Foo.qux.{w} : ULift.{w} Nat := ⟨0⟩

end P

open Lean in
/--
info: P.Foo.bar ⟨13, 9⟩ ⟨13, 20⟩
P.baz ⟨15, 9⟩ ⟨15, 16⟩
P.Foo.qux ⟨17, 4⟩ ⟨17, 11⟩
-/
#guard_msgs in
run_meta do
  let mut out := #[]
  for n in [`P.Foo.bar, `P.baz, `P.Foo.qux] do
    if let some r ← findDeclarationRanges? n then
      out := out.push s!"{n} {r.selectionRange.pos} {r.selectionRange.endPos}"
  logInfo (String.intercalate "\n" out.toList)
