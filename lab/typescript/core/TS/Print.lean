import JS.Syntax
import JS.Number

/-!
# JavaScript text

Prints the syntax lowering emits as JavaScript source: declarations, assignments, `if`, `while`,
`break`, `return`, arithmetic and comparisons, member access, indexing, calls and arrow functions.
Other nodes print as `<?>`. Operands are parenthesized by precedence; statements end without
semicolons.
-/

namespace TS.Print

open JS

def binPrec : BinaryOp → Nat
  | .exp => 14
  | .mul | .div | .rem => 13
  | .add | .sub => 12
  | .shl | .sar | .shr => 11
  | .lt | .gt | .le | .ge | .instanceof | .in => 10
  | .strictEq | .strictNe | .looseEq | .looseNe => 9
  | .bitAnd => 8
  | .bitXor => 7
  | .bitOr => 6

def binText : BinaryOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%" | .exp => "**"
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .strictEq => "===" | .strictNe => "!==" | .looseEq => "==" | .looseNe => "!="
  | .bitAnd => "&" | .bitOr => "|" | .bitXor => "^" | .shl => "<<" | .sar => ">>" | .shr => ">>>"
  | .instanceof => "instanceof" | .in => "in"

def paren (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

def indent (ind : String) (s : String) : String :=
  "\n".intercalate (s.splitOn "\n" |>.map fun l => if l.isEmpty then l else ind ++ l)

mutual
/-- An expression in a context of precedence `prec`. -/
partial def expr (prec : Nat) : Expr → String
  | .num n => (Number.toJSString n).toString
  | .bool b => toString b
  | .undefined => "undefined"
  | .null => "null"
  | .ident x => x
  | .unary .neg a => paren (prec > 15) ("-" ++ expr 15 a)
  | .unary .not a => paren (prec > 15) ("!" ++ expr 15 a)
  | .binary op a b =>
    let p := binPrec op
    paren (prec > p) (expr p a ++ " " ++ binText op ++ " " ++ expr (p + 1) b)
  | .assign none t v => paren (prec > 2) (expr 3 t ++ " = " ++ expr 2 v)
  | .member o n => expr 18 o ++ "." ++ n
  | .index o k => expr 18 o ++ "[" ++ expr 0 k ++ "]"
  | .call f args => expr 18 f ++ "(" ++ ", ".intercalate (args.map elem) ++ ")"
  | .function (.mk none ps none body .arrow) =>
    paren (prec > 2) ("(" ++ ", ".intercalate (ps.map pattern) ++ ") => {\n" ++
      indent "  " (stmts body) ++ "}")
  | _ => "<?>"
partial def elem : ArrayElem → String
  | .expr e => expr 3 e
  | _ => "<?>"
partial def pattern : Pattern → String
  | .ident x => x
  | _ => "<?>"
/-- A statement after `if (…)`, `else` or `while (…)`: a block on the same line, or one statement
on the same line. -/
partial def clause (s : Stmt) : String :=
  match s with
  | .block ss => " {\n" ++ indent "  " (stmts ss) ++ "}"
  | s => " " ++ (stmt s).trimAsciiEnd.toString
partial def stmt : Stmt → String
  | .decl k ds =>
    let kw := match k with | .var => "var" | .let => "let" | .const => "const"
    kw ++ " " ++ ", ".intercalate (ds.map fun (p, i) =>
      pattern p ++ (match i with | some e => " = " ++ expr 2 e | none => "")) ++ "\n"
  | .expr e => expr 0 e ++ "\n"
  | .block ss => "{\n" ++ indent "  " (stmts ss) ++ "}\n"
  | .if c t f =>
    "if (" ++ expr 0 c ++ ")" ++ clause t ++
      (match f with
       | none => ""
       | some f =>
         (if t matches .block _ then " " else "\n") ++ "else" ++
           (match f with
            | .if .. => " " ++ (stmt f).trimAsciiEnd.toString
            | f => clause f)) ++ "\n"
  | .while c b => "while (" ++ expr 0 c ++ ")" ++ clause b ++ "\n"
  | .break none => "break\n"
  | .return none => "return\n"
  | .return (some e) => "return " ++ expr 0 e ++ "\n"
  | _ => "<?>\n"
partial def stmts (ss : List Stmt) : String := String.join (ss.map stmt)
end

/-- A module's body, with `export` before declarations it exports under their own name. -/
def module (m : Module) : String :=
  String.join <| m.body.map fun s =>
    match s with
    | .decl _ [(.ident x, _)] => (if m.exports.contains (x, x) then "export " else "") ++ stmt s
    | s => stmt s

end TS.Print
