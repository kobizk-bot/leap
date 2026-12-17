import JS.Syntax

/-!
# The fragment

The syntax of the typed language: expressions, statements and functions whose every part is of a
kind the typing judgment types. Typed code lies in the fragment; code the judgment does not
type, because it is unreachable or a function declaration outside a scope's declarations, is
required to.
-/

namespace JS

/-- Whether a pattern is a name. -/
@[simp] def Pattern.isIdent : Pattern → Bool
  | .ident _ => true
  | _ => false

/-- A value that `evalNamed` evaluates as an expression. -/
def Expr.unnamed : Expr → Bool
  | .function (.mk none _ _ _ _) | .class none _ => false
  | _ => true

mutual

/-- An expression of the fragment. The block stays structurally recursive, as proofs unfold it
definitionally (`FragmentExpr (.unary op e)` as `FragmentExpr e`): a clause calling a helper on the
same term makes it well-founded. -/
def Expr.inFragment : Expr → Bool
  | .num _ | .str _ | .bool _ | .null | .undefined | .ident _ | .this => true
  | .template _ subs => Expr.listInFragment subs
  | .unary _ e | .member e _ => e.inFragment
  | .binary _ a b | .logical _ a b | .seq a b | .index a b => a.inFragment && b.inFragment
  | .cond a b c => a.inFragment && b.inFragment && c.inFragment
  | .assign _ (.ident _) v => v.inFragment
  | .assign _ (.member o _) v => o.inFragment && v.inFragment
  | .assign _ (.index o k) v => o.inFragment && k.inFragment && v.inFragment
  | .assign none (.array elems) v => ArrayElem.targetsInFragment elems && v.inFragment
  | .assign none (.object props) v => PropDef.targetsInFragment props && v.inFragment
  | .update _ _ (.ident _) => true
  | .update _ _ (.member o _) => o.inFragment
  | .update _ _ (.index o k) => o.inFragment && k.inFragment
  | .function (.mk none ps r b k) => Function.inFragment (.mk none ps r b k)
  | .function (.mk (some x) ps r b .normal) => Function.inFragment (.mk (some x) ps r b .normal)
  | .call callee args | .new callee args => callee.inFragment && ArrayElem.elemsInFragment args
  | .array elems => ArrayElem.elemsInFragment elems
  | .object props => PropDef.initsInFragment props
  | _ => false

/-- Expressions of the fragment. -/
def Expr.listInFragment : List Expr → Bool
  | [] => true
  | e :: es => e.inFragment && Expr.listInFragment es

/-- A target of an assignment pattern of the fragment: a variable, a property or element of the
fragment, or a nested pattern. -/
def Expr.targetInFragment : Expr → Bool
  | .ident _ => true
  | .member o _ => o.inFragment
  | .index o k => o.inFragment && k.inFragment
  | .array elems => ArrayElem.targetsInFragment elems
  | .object props => PropDef.targetsInFragment props
  | _ => false

/-- An element of an assignment pattern of the fragment: a target, with a default of the fragment. -/
def Expr.elemTargetInFragment : Expr → Bool
  | .assign none t d => t.targetInFragment && d.inFragment
  | .ident _ => true
  | .member o _ => o.inFragment
  | .index o k => o.inFragment && k.inFragment
  | .array elems => ArrayElem.targetsInFragment elems
  | .object props => PropDef.targetsInFragment props
  | _ => false

/-- The elements of an array assignment pattern of the fragment: elements, holes and a last rest
target. -/
def ArrayElem.targetsInFragment : List ArrayElem → Bool
  | [] => true
  | .hole :: es => ArrayElem.targetsInFragment es
  | .expr e :: es => e.elemTargetInFragment && ArrayElem.targetsInFragment es
  | [.spread e] => e.targetInFragment
  | .spread _ :: _ => false

/-- The properties of an object assignment pattern of the fragment: literal keys with elements. -/
def PropDef.targetsInFragment : List PropDef → Bool
  | [] => true
  | .init (.lit _) e :: ps => e.elemTargetInFragment && PropDef.targetsInFragment ps
  | _ :: _ => false

/-- Array literal elements and call arguments of the fragment: expressions and spreads of
expressions. -/
def ArrayElem.elemsInFragment : List ArrayElem → Bool
  | [] => true
  | .expr e :: es | .spread e :: es => e.inFragment && ArrayElem.elemsInFragment es
  | .hole :: _ => false

/-- Properties of the fragment: literal keys initialized by expressions of the fragment, and
methods of the fragment. -/
def PropDef.initsInFragment : List PropDef → Bool
  | [] => true
  | .init (.lit _) e :: ps => e.inFragment && PropDef.initsInFragment ps
  | .method .method (.lit _) g :: ps => g.inFragment && PropDef.initsInFragment ps
  | _ :: _ => false

/-- A binding pattern of the fragment: names, defaults of the fragment, and array and object
patterns of such patterns, without an object rest. -/
def Pattern.inFragment : Pattern → Bool
  | .ident _ => true
  | .default p d => p.inFragment && d.inFragment
  | .array elems rest => Pattern.elemsInFragment elems && Pattern.optInFragment rest
  | .object props none => Pattern.propsInFragment props
  | .object _ (some _) => false

def Pattern.elemsInFragment : List (Option Pattern) → Bool
  | [] => true
  | p :: ps => Pattern.optInFragment p && Pattern.elemsInFragment ps

def Pattern.optInFragment : Option Pattern → Bool
  | none => true
  | some p => p.inFragment

def Pattern.propsInFragment : List (PropName × Pattern) → Bool
  | [] => true
  | (_, p) :: ps => p.inFragment && Pattern.propsInFragment ps

def Pattern.listInFragment : List Pattern → Bool
  | [] => true
  | p :: ps => p.inFragment && Pattern.listInFragment ps

/-- A function of the fragment: an ordinary function, arrow function or method with parameters and
a rest parameter of the fragment, whose body is of the fragment. -/
def Function.inFragment : Function → Bool
  | .mk _ params rest body kind =>
    (kind == .normal || kind == .arrow || kind == .method) && Pattern.listInFragment params &&
      Pattern.optInFragment rest &&
      Stmt.listInFragment body

/-- A statement of the fragment. -/
def Stmt.inFragment : Stmt → Bool
  | .expr e | .throw e => e.inFragment
  | .decl .let ds | .decl .const ds => Stmt.declsInFragment ds
  | .empty | .break _ | .continue _ | .return none => true
  | .return (some e) => e.inFragment
  | .block body => Stmt.listInFragment body
  | .if c a b => c.inFragment && a.inFragment && Stmt.optInFragment b
  | .while c b => c.inFragment && b.inFragment
  | .doWhile b c => b.inFragment && c.inFragment
  | .for none t u b => Stmt.optExprInFragment t && Stmt.optExprInFragment u && b.inFragment
  | .for (some (.expr e)) t u b =>
    e.inFragment && Stmt.optExprInFragment t && Stmt.optExprInFragment u && b.inFragment
  | .for (some (.decl .let ds)) t u b | .for (some (.decl .const ds)) t u b =>
    Stmt.declsInFragment ds && Stmt.optExprInFragment t && Stmt.optExprInFragment u && b.inFragment
  | .forOf (some .let) p e b | .forOf (some .const) p e b => p.inFragment && e.inFragment && b.inFragment
  | .switch d cases => d.inFragment && Stmt.casesInFragment cases
  | .labeled _ b => b.inFragment
  | .funDecl _ (.mk n ps r b .normal) => Function.inFragment (.mk n ps r b .normal)
  | .try block handler fin =>
    Stmt.listInFragment block && Stmt.handlerInFragment handler && Stmt.finInFragment fin
  | _ => false

/-- Declarators of the fragment: names, and patterns of the fragment with initializers, initialized
by expressions of the fragment. -/
def Stmt.declsInFragment : List (Pattern × Option Expr) → Bool
  | [] => true
  | (p, none) :: ds => p.isIdent && Stmt.declsInFragment ds
  | (p, some e) :: ds => p.inFragment && e.inFragment && Stmt.declsInFragment ds

def Stmt.listInFragment : List Stmt → Bool
  | [] => true
  | s :: ss => s.inFragment && Stmt.listInFragment ss

/-- Handlers of the fragment: blocks without a parameter or with a pattern of the fragment as
parameter. -/
def Stmt.handlerInFragment : Option (Option Pattern × List Stmt) → Bool
  | none => true
  | some (none, body) => Stmt.listInFragment body
  | some (some p, body) => p.inFragment && Stmt.listInFragment body

def Stmt.finInFragment : Option (List Stmt) → Bool
  | none => true
  | some body => Stmt.listInFragment body

def Stmt.optExprInFragment : Option Expr → Bool
  | none => true
  | some e => e.inFragment

def Stmt.optInFragment : Option Stmt → Bool
  | none => true
  | some s => s.inFragment

/-- Clauses of the fragment: tests and bodies of the fragment, the bodies without declarations. -/
def Stmt.casesInFragment : List (Option Expr × List Stmt) → Bool
  | [] => true
  | (t, body) :: cs => Stmt.optExprInFragment t && Stmt.listInFragment body &&
      body.all (fun st => !(st matches .decl ..)) && Stmt.casesInFragment cs

end

end JS

namespace JS.Types

/-- Expressions of the fragment. -/
def FragmentExpr (e : Expr) : Prop := e.inFragment = true

end JS.Types
