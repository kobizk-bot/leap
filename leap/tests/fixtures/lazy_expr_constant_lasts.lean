module

public meta import Lean.Elab.Command

open Lean Elab Command

private meta def lazyExpr : Expr :=
  Expr.instantiate1 (.app (.bvar 0) (.bvar 0)) (.fvar ⟨`lazyExprFVar⟩)

private meta def lazyTask : Task Expr :=
  Task.pure <| Expr.instantiate1 (.app (.bvar 0) (.bvar 0)) (.fvar ⟨`lazyTaskFVar⟩)

elab "#check_lazy_expr" : command => do
  let expected := Expr.app (.fvar ⟨`lazyExprFVar⟩) (.fvar ⟨`lazyExprFVar⟩)
  unless lazyExpr == expected do
    throwError "a lazily computed expression changed across commands"

#check_lazy_expr
#check_lazy_expr

elab "#check_lazy_task" : command => do
  let expected := Expr.app (.fvar ⟨`lazyTaskFVar⟩) (.fvar ⟨`lazyTaskFVar⟩)
  unless lazyTask.get == expected do
    throwError "a task result changed across commands"

#check_lazy_task
#check_lazy_task
