module

public import Lean.PrettyPrinter.Formatter
public import Lean.PrettyPrinter.Parenthesizer
public meta import Lean.Elab.Syntax

open Lean (SourceInfo Syntax SyntaxNodeKind Name format)
open Lean.Elab.Command (CommandElab CommandElabM liftTermElabM elabCommand)
open Lean.Elab.Term (addCategoryInfo)
open Lean.Parser (Parser ParserFn isParserCategory node symbol)
open Lean.Syntax (Term)
open Lean.Syntax.MonadTraverser (getCur goLeft)
open Lean.PrettyPrinter.Formatter (pushToken withMaybeTag throwBacktrack)

public section
namespace Tagged

private def parserFn (_endToken : String) : ParserFn := fun _ s => s

def mkParser (n : SyntaxNodeKind) (startToken endToken : String) : Parser :=
  node n (symbol startToken >> { fn := parserFn endToken } >> symbol endToken)

private def SourceInfo.getExprPos? : SourceInfo → Option String.Pos.Raw
  | SourceInfo.synthetic (pos := pos) .. => pos
  | _ => none

@[combinator_formatter mkParser]
def mkParser.formatter (sym : Name) := do
  let stx ← getCur
  if stx.getKind != sym then do
    throwBacktrack
  let Syntax.node info _ _ := stx
      | unreachable!
  withMaybeTag (SourceInfo.getExprPos? info) (pushToken info stx[0].getId.toString false)
  goLeft

@[combinator_parenthesizer mkParser]
def mkParser.parenthesizer (_ : Name) :=
  Lean.PrettyPrinter.Parenthesizer.symbolNoAntiquot.parenthesizer

private meta def declareParser (stx : Syntax) (cat : Name) (stxNodeKind : Name) (val : Term) : CommandElabM Unit := do
  unless (isParserCategory (← Lean.getEnv) cat) do
    throwErrorAt stx "unknown category '{cat}'"
  liftTermElabM <| addCategoryInfo stx cat
  let catParserId := Lean.mkIdentFrom stx (cat.appendAfter "_parser")
  let declName := Lean.mkIdentFrom stx stxNodeKind (canonical := true)
  let attrInstances : Syntax.TSepArray `Lean.Parser.Term.attrInstance "," := { elemsAndSeps := #[] }
  let attrInstance ← `(Lean.Parser.Term.attrInstance| $catParserId:ident $(Lean.quote 1000):num)
  let attrInstances := attrInstances.push attrInstance
  let d ← `(@[$attrInstances,*] def $declName:ident : Lean.Parser.Parser := $val)
  elabCommand d

syntax (name := declareTaggedRegion) (docComment)? "declare_tagged_region" ident ident str str : command

@[command_elab declareTaggedRegion]
meta def declareTaggedRegionImpl : CommandElab := fun stx => do
  let `(declare_tagged_region $catStx $cmdStx $startToken $endToken) := stx
    | Lean.Elab.throwUnsupportedSyntax
  let cat : Name := catStx.getId
  let cmd : Term := Lean.quote cmdStx.getId
  let cmd : Term := ⟨cmd.raw.setInfo cmdStx.raw.getHeadInfo⟩
  let decl ← `(Tagged.mkParser $cmd $startToken $endToken)
  declareParser stx cat cmdStx.getId decl

end Tagged
end
