import JS.Syntax

/-!
# Syntactic summaries

What the typing rules need to know about a piece of syntax without typing it: the names it
mentions and assigns, whether it calls functions, what the functions created in it mention and
assign, and which `break` and `continue` statements escape it.
-/

namespace JS.Types

/-- A syntactic summary. Names in `reads` and `assigned` are those of the code itself; those in
`inner` and `innerAssigned` are those of the functions created in it, which may run at any later
call. -/
structure Summary where
  reads : List String := []
  assigned : List String := []
  calls : Bool := false
  inner : List String := []
  innerAssigned : List String := []
  deriving Inhabited

instance : Append Summary :=
  ⟨fun a b => ⟨a.reads ++ b.reads, a.assigned ++ b.assigned, a.calls || b.calls,
    a.inner ++ b.inner, a.innerAssigned ++ b.innerAssigned⟩⟩

theorem Summary.append_assoc (a b c : Summary) : a ++ b ++ c = a ++ (b ++ c) := by
  show Summary.mk (a.reads ++ b.reads ++ c.reads) (a.assigned ++ b.assigned ++ c.assigned)
      (a.calls || b.calls || c.calls) (a.inner ++ b.inner ++ c.inner)
      (a.innerAssigned ++ b.innerAssigned ++ c.innerAssigned) =
    Summary.mk (a.reads ++ (b.reads ++ c.reads)) (a.assigned ++ (b.assigned ++ c.assigned))
      (a.calls || (b.calls || c.calls)) (a.inner ++ (b.inner ++ c.inner))
      (a.innerAssigned ++ (b.innerAssigned ++ c.innerAssigned))
  simp only [List.append_assoc, Bool.or_assoc]

/-- The summary of a function's code, as seen from where the function is created. -/
def Summary.closure (s : Summary) : Summary :=
  { inner := s.reads ++ s.assigned ++ s.inner, innerAssigned := s.assigned ++ s.innerAssigned }

end JS.Types

namespace JS

open Types

mutual

def Expr.summary : Expr → Summary
  | .template _ subs => Expr.summaries subs
  | .ident x => { reads := [x] }
  | .array elems => ArrayElem.summaries elems
  | .object props => PropDef.summaries props
  | .function f => f.summary.closure
  | .unary _ e => e.summary
  | .binary _ a b | .logical _ a b | .seq a b | .index a b => a.summary ++ b.summary
  | .cond a b c => a.summary ++ b.summary ++ c.summary
  | .assign _ t v => t.targetSummary ++ v.summary
  | .update _ _ t => t.targetSummary
  | .member o _ => o.summary
  | .call f args | .new f args => f.summary ++ ArrayElem.summaries args ++ { calls := true }
  | _ => {}
termination_by e => 2 * sizeOf e

/-- The summary of an assignment target: an assigned name, a property reference, or an
assignment pattern, which assigns the names of its targets. -/
def Expr.targetSummary : Expr → Summary
  | .ident x => { reads := [x], assigned := [x] }
  | .array elems => ArrayElem.targetSummaries elems
  | .object props => PropDef.targetSummaries props
  | e => e.summary
termination_by e => 2 * sizeOf e + 1

/-- The summary of an element of an assignment pattern: its target and its default. -/
def Expr.elemTargetSummary : Expr → Summary
  | .assign none t d => t.targetSummary ++ d.summary
  | e => e.targetSummary
termination_by e => 2 * sizeOf e + 2

def ArrayElem.targetSummaries : List ArrayElem → Summary
  | [] => {}
  | .expr e :: es | .spread e :: es => e.elemTargetSummary ++ ArrayElem.targetSummaries es
  | .hole :: es => ArrayElem.targetSummaries es
termination_by x => 2 * sizeOf x + 1

def PropDef.targetSummaries : List PropDef → Summary
  | [] => {}
  | .init k v :: ps => k.summary ++ v.elemTargetSummary ++ PropDef.targetSummaries ps
  | .method _ k f :: ps => k.summary ++ f.summary.closure ++ PropDef.targetSummaries ps
  | .spread e :: ps => e.targetSummary ++ PropDef.targetSummaries ps
termination_by x => 2 * sizeOf x + 1

def Expr.summaries : List Expr → Summary
  | [] => {}
  | e :: es => e.summary ++ Expr.summaries es
termination_by x => 2 * sizeOf x

def ArrayElem.summaries : List ArrayElem → Summary
  | [] => {}
  | .expr e :: es | .spread e :: es => e.summary ++ ArrayElem.summaries es
  | .hole :: es => ArrayElem.summaries es
termination_by x => 2 * sizeOf x

def PropDef.summaries : List PropDef → Summary
  | [] => {}
  | .init k v :: ps => k.summary ++ v.summary ++ PropDef.summaries ps
  | .method _ k f :: ps => k.summary ++ f.summary.closure ++ PropDef.summaries ps
  | .spread e :: ps => e.summary ++ PropDef.summaries ps
termination_by x => 2 * sizeOf x

def PropName.summary : PropName → Summary
  | .lit _ => {}
  | .computed e => e.summary
termination_by x => 2 * sizeOf x

def Pattern.summary : Pattern → Summary
  | .ident x => { reads := [x] }
  | .array elems rest => Pattern.optSummaries elems ++ Pattern.optSummary rest
  | .object props _ => Pattern.propSummaries props
  | .default p d => p.summary ++ d.summary
termination_by x => 2 * sizeOf x

def Pattern.optSummary : Option Pattern → Summary
  | none => {}
  | some p => p.summary
termination_by x => 2 * sizeOf x

def Pattern.optSummaries : List (Option Pattern) → Summary
  | [] => {}
  | p :: ps => Pattern.optSummary p ++ Pattern.optSummaries ps
termination_by x => 2 * sizeOf x

def Pattern.summaries : List Pattern → Summary
  | [] => {}
  | p :: ps => p.summary ++ Pattern.summaries ps
termination_by x => 2 * sizeOf x

def Pattern.propSummaries : List (PropName × Pattern) → Summary
  | [] => {}
  | (k, p) :: ps => k.summary ++ p.summary ++ Pattern.propSummaries ps
termination_by x => 2 * sizeOf x

/-- The summary of a function's parameters and body, as code that runs when it is called. -/
def Function.summary : Function → Summary
  | .mk _ params rest body _ => Pattern.summaries params ++ Pattern.optSummary rest ++ Stmt.summaries body
termination_by x => 2 * sizeOf x

def Stmt.summary : Stmt → Summary
  | .expr e | .throw e => e.summary
  | .decl _ decls => Stmt.declSummaries decls
  | .funDecl _ f => f.summary.closure
  | .block body => Stmt.summaries body
  | .if t c a => t.summary ++ c.summary ++ Stmt.optSummary a
  | .while t b => t.summary ++ b.summary
  | .doWhile b t => b.summary ++ t.summary
  | .for init t u b => ForInit.optSummary init ++ Expr.optSummary t ++ Expr.optSummary u ++ b.summary
  | .forOf _ p e b => p.summary ++ e.summary ++ b.summary
  | .return e => Expr.optSummary e
  | .try b h f => Stmt.summaries b ++ Stmt.handlerSummary h ++ Stmt.optSummaries f
  | .labeled _ b => b.summary
  | .switch d cases => d.summary ++ Stmt.caseSummaries cases
  | _ => {}
termination_by x => 2 * sizeOf x

def Stmt.optSummary : Option Stmt → Summary
  | none => {}
  | some s => s.summary
termination_by x => 2 * sizeOf x

def Stmt.summaries : List Stmt → Summary
  | [] => {}
  | s :: ss => s.summary ++ Stmt.summaries ss
termination_by x => 2 * sizeOf x

def Stmt.optSummaries : Option (List Stmt) → Summary
  | none => {}
  | some ss => Stmt.summaries ss
termination_by x => 2 * sizeOf x

def Stmt.handlerSummary : Option (Option Pattern × List Stmt) → Summary
  | none => {}
  | some (p, ss) => Pattern.optSummary p ++ Stmt.summaries ss
termination_by x => 2 * sizeOf x

def Stmt.declSummaries : List (Pattern × Option Expr) → Summary
  | [] => {}
  | (p, e) :: ds => p.summary ++ Expr.optSummary e ++ Stmt.declSummaries ds
termination_by x => 2 * sizeOf x

def Stmt.caseSummaries : List (Option Expr × List Stmt) → Summary
  | [] => {}
  | (t, ss) :: cs => Expr.optSummary t ++ Stmt.summaries ss ++ Stmt.caseSummaries cs
termination_by x => 2 * sizeOf x

def Expr.optSummary : Option Expr → Summary
  | none => {}
  | some e => e.summary
termination_by x => 2 * sizeOf x

def ForInit.optSummary : Option ForInit → Summary
  | none => {}
  | some (.decl _ decls) => Stmt.declSummaries decls
  | some (.expr e) => e.summary
termination_by x => 2 * sizeOf x

end

/-! ## Bound names -/

mutual

/-- The names a pattern binds (BoundNames, §8.2.1). -/
def Pattern.names : Pattern → List String
  | .ident x => [x]
  | .array elems rest => Pattern.optNames elems ++ Pattern.restNames rest
  | .object props rest => Pattern.propNames props ++ rest.toList
  | .default p _ => p.names

def Pattern.restNames : Option Pattern → List String
  | none => []
  | some p => p.names

def Pattern.optNames : List (Option Pattern) → List String
  | [] => []
  | p :: ps => Pattern.restNames p ++ Pattern.optNames ps

def Pattern.propNames : List (PropName × Pattern) → List String
  | [] => []
  | (_, p) :: ps => p.names ++ Pattern.propNames ps

end

def Pattern.listNames : List Pattern → List String
  | [] => []
  | p :: ps => p.names ++ Pattern.listNames ps

/-- The names a declaration list binds. -/
def declNames (decls : List (Pattern × Option Expr)) : List String :=
  Pattern.listNames (decls.map (·.1))

/-- The `let` and `const` names directly in a statement list, with whether each is mutable,
and its function declarations. -/
def scopeNames (body : List Stmt) : List (String × Bool) :=
  body.flatMap fun
    | .decl .let decls => (declNames decls).map (·, true)
    | .decl .const decls => (declNames decls).map (·, false)
    | .funDecl x _ => [(x, false)]
    | _ => []

/-- A `break` (`true`) or `continue` (`false`) with its label. -/
abbrev JumpRef := Bool × Option String

end JS
