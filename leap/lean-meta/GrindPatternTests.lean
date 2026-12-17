import LeapMeta
open Lean Meta

#eval show Except String Unit from do
  for e in [mkNatLit 0, mkConst ``Nat, mkApp (mkConst ``List) (mkConst ``Nat)] do
    let p := mkApp2 (mkConst `LeapPattern.f) (.bvar 0) (Grind.mkGroundPattern e)
    let p' ← Leap.exprOfJson (Leap.exprJson p)
    unless Grind.groundPattern? p'.appArg! == some e do
      throw "ground pattern annotation was lost"
    unless p' == p do throw "pattern round trip changed the term"
  let data : KVMap := ⟨[(`flag, .ofBool false), (`label, .ofString "true"), (`name, .ofName `a.b),
    (`nat, .ofNat 18446744073709551616), (`int, .ofInt (-18446744073709551617))]⟩
  let p := Expr.mdata data (mkNatLit 0)
  let p' ← Leap.exprOfJson (Leap.exprJson p)
  unless p' == p do throw "metadata key or value type changed"
  unless (Grind.groundPattern? p').isNone do throw "ordinary metadata became a ground pattern"
  let syntaxData := Expr.mdata ⟨[(`syntax, .ofSyntax Syntax.missing)]⟩ (mkNatLit 0)
  unless (Leap.exprOfJson (Leap.exprJson syntaxData)) matches .error _ do
    throw "unsupported syntax metadata was silently discarded"
