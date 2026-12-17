import Lean.Elab.Command

open Lean Elab Command Meta Term

set_option linter.unusedVariables true

#guard_msgs in
elab "test_elab_let_rec_do " root:ident : command => do
  let _ ← liftTermElabM do
    lambdaTelescope (Expr.const `Nat []) fun xs _body => do
      withLocalDeclD `bw0 (Expr.const `Nat []) fun bw0 => do
        let rec bindHyps (i : Nat) (hyps : Array Expr) (facts : Array (Expr × Expr)) :
            TermElabM (Expr × Expr) := do
          if h : i < xs.size then
            let x := xs[i]
            let xTy ← inferType x
            if xTy == bw0 then
              withLocalDeclD `hx xTy fun hx => do
                let facts' := facts ++ #[(x, hx)]
                bindHyps (i + 1) (hyps.push hx) facts'
            else
              bindHyps (i + 1) hyps facts
          else
            let allVars := (xs.push bw0) ++ hyps
            return (allVars[0]!, facts[0]!.1)
        bindHyps 0 #[] #[]
  logInfo m!"{root}"

syntax "test_elab_rules_let_rec_do" : command

#guard_msgs in
elab_rules : command
  | `(test_elab_rules_let_rec_do) => do
    let _ ← liftTermElabM do
      let xs : Array Expr := #[]
      let rec go (i : Nat) (hyps : Array Expr) : TermElabM Expr := do
        if h : i < xs.size then
          let x := xs[i]
          go (i + 1) (hyps.push x)
        else
          return hyps[0]!
      go 0 #[]
    pure ()

/--
warning: Variable name `unusedNoTac` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _unusedNoTac

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
elab "test_elab_unused_without_tactic " x:ident : command => do
  let unusedNoTac := 1
  logInfo m!"{x}"
