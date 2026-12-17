import Lean.Elab.Command

/-! A fixture's header decides whether it is a `module` file, as stock's export of its source would: `#print` of a
definition in a file that is not a module shows no `@[expose]`. -/

def f (x : Nat) := x + x

#print f
