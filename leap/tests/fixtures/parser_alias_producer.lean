import Lean.Parser
import Lean.PrettyPrinter.Formatter
import Lean.PrettyPrinter.Parenthesizer

open Lean Parser

def fixtureConst : Parser := symbolNoAntiquot "alias-token"

def fixtureUnary (p : Parser) : Parser :=
  symbolNoAntiquot "(" >> p >> symbolNoAntiquot ")"

def fixtureBinary (p q : Parser) : Parser :=
  p >> symbolNoAntiquot "+" >> q

def fixtureCaptured : Parser := symbolNoAntiquot "uncaptured-token"

initialize do
  Parser.registerAlias `fixtureConst ``fixtureConst fixtureConst
  Parser.registerAlias `fixtureUnary ``fixtureUnary fixtureUnary
  Parser.registerAlias `fixtureBinary ``fixtureBinary fixtureBinary
  Parser.registerAlias `fixtureCaptured ``fixtureCaptured (symbolNoAntiquot "captured-token")

  let fmt := PrettyPrinter.Formatter.symbolNoAntiquot.formatter
  PrettyPrinter.Formatter.registerAlias `fixtureConst (fmt "alias-token")
  PrettyPrinter.Formatter.registerAlias `fixtureUnary (.unary fun p => fmt ")" *> p *> fmt "(")
  PrettyPrinter.Formatter.registerAlias `fixtureBinary (.binary fun p q => q *> fmt "+" *> p)
  PrettyPrinter.Formatter.registerAlias `fixtureCaptured (fmt "captured-token")

  let paren := PrettyPrinter.Parenthesizer.symbolNoAntiquot.parenthesizer
  PrettyPrinter.Parenthesizer.registerAlias `fixtureConst (paren "alias-token")
  PrettyPrinter.Parenthesizer.registerAlias `fixtureUnary (.unary fun p => paren ")" *> p *> paren "(")
  PrettyPrinter.Parenthesizer.registerAlias `fixtureBinary (.binary fun p q => q *> paren "+" *> p)
  PrettyPrinter.Parenthesizer.registerAlias `fixtureCaptured (paren "captured-token")
