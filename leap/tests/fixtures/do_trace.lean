/-! `trace.Elab.do`, `trace.Elab.do.step`, and `trace.Elab.do.match` emit the same traces as stock Lean. -/

set_option trace.Elab.do true in
/--
trace: [Elab.do] pure 42
-/
#guard_msgs (trace) in
example : Id Nat := do return 42

set_option trace.Elab.do.step true in
/--
trace: [Elab.do.step] do element: let x := 1
---
trace: [Elab.do.step] do element: return x + 2
-/
#guard_msgs (trace) in
example : Id Nat := do
  let x := 1
  return x + 2

set_option trace.Elab.do.match true in
/--
trace: [Elab.do.match] discrs: [o], nondupDec.resultType: Nat, may postpone: true
[Elab.do.match] discr o : Option Nat
[Elab.do.match] result: match o with
    | none => pure 0
    | some n => pure n
---
trace: [Elab.do.match] patternVars: []
[Elab.do.match] patterns: [none]
[Elab.do.match] elabMatchAlt: failed to pretty print term (use 'set_option pp.rawOnError true' for raw representation)
[Elab.do.match] rhs: fun _ => pure 0
---
trace: [Elab.do.match] patternVars: [n]
[Elab.do.match] patterns: [some n]
[Elab.do.match] elabMatchAlt: failed to pretty print term (use 'set_option pp.rawOnError true' for raw representation)
[Elab.do.match] rhs: fun n => pure n
-/
#guard_msgs (trace) in
example (o : Option Nat) : Id Nat := do
  match o with
  | none => return 0
  | some n => return n

set_option trace.Elab.do.match true in
/--
trace: [Elab.do.match] discrs: [a, b, c, d], nondupDec.resultType: Nat, may postpone: true
[Elab.do.match] discr a : Option (Option Nat)
[Elab.do.match] discr b : Option (Option Nat)
[Elab.do.match] discr c : Option (Option Nat)
[Elab.do.match] discr d : Option (Option Nat)
[Elab.do.match] result: match a, b, c, d with
    | some (some veryLongPatternVariableNameOne), some (some veryLongPatternVariableNameTwo),
      some (some veryLongPatternVariableNameThree), some (some veryLongPatternVariableNameFour) =>
      pure
        (veryLongPatternVariableNameOne + veryLongPatternVariableNameTwo + veryLongPatternVariableNameThree +
          veryLongPatternVariableNameFour)
    | _a1, _b1, _c1, _d1 => pure 0
---
trace: [Elab.do.match] patternVars: [veryLongPatternVariableNameOne,
     veryLongPatternVariableNameTwo,
     veryLongPatternVariableNameThree,
     veryLongPatternVariableNameFour]
[Elab.do.match] patterns: [some (some veryLongPatternVariableNameOne),
     some (some veryLongPatternVariableNameTwo),
     some (some veryLongPatternVariableNameThree),
     some (some veryLongPatternVariableNameFour)]
[Elab.do.match] elabMatchAlt: failed to pretty print term (use 'set_option pp.rawOnError true' for raw representation)
[Elab.do.match] rhs: fun veryLongPatternVariableNameOne veryLongPatternVariableNameTwo veryLongPatternVariableNameThree
        veryLongPatternVariableNameFour =>
      pure
        (veryLongPatternVariableNameOne + veryLongPatternVariableNameTwo + veryLongPatternVariableNameThree +
          veryLongPatternVariableNameFour)
---
trace: [Elab.do.match] patternVars: [_a1, _b1, _c1, _d1]
[Elab.do.match] patterns: [_a1, _b1, _c1, _d1]
[Elab.do.match] elabMatchAlt: failed to pretty print term (use 'set_option pp.rawOnError true' for raw representation)
[Elab.do.match] rhs: fun _a1 _b1 _c1 _d1 => pure 0
-/
#guard_msgs (trace) in
example (a b c d : Option (Option Nat)) : Id Nat := do
  match a, b, c, d with
  | some (some veryLongPatternVariableNameOne), some (some veryLongPatternVariableNameTwo),
    some (some veryLongPatternVariableNameThree), some (some veryLongPatternVariableNameFour) =>
    return veryLongPatternVariableNameOne + veryLongPatternVariableNameTwo +
      veryLongPatternVariableNameThree + veryLongPatternVariableNameFour
  | _a1, _b1, _c1, _d1 => return 0
