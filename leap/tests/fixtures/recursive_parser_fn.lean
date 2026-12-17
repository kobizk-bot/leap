import Lean.Parser

open Lean Parser

namespace RecursiveParserFn

def dynamicNode (p : ParserFn) : Parser where
  fn := p

/-- A parser function that refers to itself through the parser it is the function of (Lake's TOML grammar). -/
partial def recNodeFn (f : Parser → Parser) : ParserFn :=
  f (dynamicNode (recNodeFn f)) |>.fn

def recNode (f : Parser → Parser) : Parser :=
  dynamicNode (recNodeFn f)

def recNodeWithAntiquot (name : String) (kind : SyntaxNodeKind) (f : Parser → Parser) (anonymous := false) : Parser :=
  withCache kind $ withAntiquot (mkAntiquot name kind anonymous true) $ recNode go
where
  go p := withCache kind $ withAntiquot (mkAntiquot name kind anonymous true) $ f p

def itemCore (item : Parser) : Parser :=
  leadingNode `RecursiveParserFn.num maxPrec numLit <|>
  leadingNode `RecursiveParserFn.list maxPrec (symbol "[" >> sepBy item ", " >> symbol "]")

def item : Parser :=
  recNodeWithAntiquot "item" `RecursiveParserFn.item itemCore (anonymous := true)

def nested : MacroM Syntax := `(item| [1, [2, 3], []])

def depth (x : TSyntax `RecursiveParserFn.list) : Nat :=
  match x with
  | `(item| [$_,*]) => 1
  | _ => 0

end RecursiveParserFn
