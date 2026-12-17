module

public import Lean.PrettyPrinter.Formatter
public import Lean.PrettyPrinter.Parenthesizer
import Lean.Parser

namespace ParserHooksWhereHelper

open Lean Parser PrettyPrinter Formatter Parenthesizer

public def dynamicNode (p : ParserFn) : Parser where
  fn := p

@[combinator_formatter dynamicNode, expose]
public def dynamicNode.formatter (_ : ParserFn) : Formatter := do
  formatterForKind (← Syntax.MonadTraverser.getCur).getKind

@[combinator_parenthesizer dynamicNode, expose]
public def dynamicNode.parenthesizer (_ : ParserFn) : Parenthesizer := do
  parenthesizerForKind (← Syntax.MonadTraverser.getCur).getKind

partial def recNodeFn (f : Parser → Parser) : ParserFn :=
  f (dynamicNode (recNodeFn f)) |>.fn

/-- `Parser → Parser` hidden by an `abbrev`, which the formatter and parenthesizer generators leave as it is. -/
public abbrev ParserMapFn := Parser → Parser

@[run_parser_attribute_hooks]
public def recNode (f : ParserMapFn) : Parser :=
  dynamicNode (recNodeFn f)

/-- A parser whose `where` helper the parser attribute hooks' generated formatter and parenthesizer call. -/
@[run_parser_attribute_hooks]
public def recNodeWithAntiquot (name : String) (kind : SyntaxNodeKind) (f : ParserMapFn) (anonymous := false) : Parser :=
  withCache kind $ withAntiquot (mkAntiquot name kind anonymous true) $ recNode go
where
  go p := withCache kind $ withAntiquot (mkAntiquot name kind anonymous true) $ f p

end ParserHooksWhereHelper
