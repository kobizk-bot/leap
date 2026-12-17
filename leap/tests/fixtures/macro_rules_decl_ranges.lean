module

public meta import Lean.DeclarationRange
public meta import Lean.Meta.Basic
public section

namespace MRProbe

syntax (name := k1) "mr1" term : term
syntax (name := k2) "mr2" term : term
syntax (name := k3) "mr3" term : term
syntax (name := k4) "mr4" term : term
syntax (name := k5) "mr5" term : term
syntax (name := k6) "mr6" term : term

/-- explicit, doc -/
macro_rules (kind := k1)
  | `(mr1 $x) => `($x)

macro_rules (kind := k2)
  | `(mr2 $x) => `($x)

/-- implicit, doc -/
macro_rules
  | `(mr3 $x) => `($x)

/-- explicit, doc, attribute -/
@[simp] macro_rules (kind := k4)
  | `(mr4 $x) => `($x)

/-- explicit, doc, two alternatives -/
macro_rules (kind := k5)
  | `(mr5 $x:ident) => `($x)
  | `(mr5 $x) => `(($x))

/-- explicit, doc, one identifier alternative -/
macro_rules (kind := k6)
  | x => pure x

/-- a macro with a doc -/
macro "mr7" x:term : term => `($x)

/-- a scoped macro with a doc -/
scoped macro "mr8" x:term : term => `($x)

/-- a notation with a doc -/
notation "mr9" => (1 : Nat)

/-- an infix with a doc -/
infixl:65 " +++ " => HAppend.hAppend

/-- a macro with two arguments -/
macro "mr10" x:term "," y:term : term => do `(($x, $y))

end MRProbe

open Lean in
/--
info: ⟨17, 0⟩ ⟨18, 22⟩ sel ⟨17, 0⟩ ⟨17, 11⟩
⟨20, 0⟩ ⟨21, 22⟩ sel ⟨20, 0⟩ ⟨20, 11⟩
⟨24, 0⟩ ⟨25, 22⟩ sel ⟨24, 0⟩ ⟨25, 22⟩
⟨28, 8⟩ ⟨29, 22⟩ sel ⟨28, 8⟩ ⟨28, 19⟩
⟨32, 0⟩ ⟨34, 24⟩ sel ⟨32, 0⟩ ⟨32, 11⟩
⟨37, 0⟩ ⟨38, 15⟩ sel ⟨37, 0⟩ ⟨37, 23⟩
⟨41, 0⟩ ⟨41, 34⟩ sel ⟨41, 0⟩ ⟨41, 34⟩
⟨44, 7⟩ ⟨44, 41⟩ sel ⟨44, 7⟩ ⟨44, 41⟩
⟨46, 0⟩ ⟨47, 27⟩ sel ⟨46, 0⟩ ⟨47, 27⟩
⟨49, 0⟩ ⟨50, 36⟩ sel ⟨49, 0⟩ ⟨50, 36⟩
⟨49, 0⟩ ⟨50, 36⟩ sel ⟨49, 0⟩ ⟨50, 36⟩
⟨53, 0⟩ ⟨53, 55⟩ sel ⟨53, 0⟩ ⟨53, 55⟩
-/
#guard_msgs in
run_meta do
  let env ← getEnv
  let mut out := #[]
  for (n, _) in env.constants.map₂.toList do
    if (n.toString.splitOn "macroRules").length > 1 || (n.toString.splitOn "_aux").length > 1 then
      if let some r ← findDeclarationRanges? n then
        out := out.push s!"{r.range.pos} {r.range.endPos} sel {r.selectionRange.pos} {r.selectionRange.endPos}"
  logInfo (String.intercalate "\n" (out.qsort (· < ·)).toList)
