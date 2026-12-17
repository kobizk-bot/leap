import JS.Verify.Lib.Simp

/-- The unfolding lemmas of the shallow models' statements and partial operations, which run a model on a known state. -/
register_simp_attr ts_model

/-- The measures of recursive models, unfolded in side conditions only: unfolded in a model, they would change the tests of its recursion guards but not their `Decidable` instances. -/
register_simp_attr ts_measure

namespace JS.Contract

/-- A contract tag's index, retained for stable names during symbolic execution. -/
@[simp, ts_simp] abbrev Tag (_index : Nat) (fact : Prop) : Prop := fact

open Lean Elab

register_option ts.traceObligations : Bool := {
  defValue := false
  descr := "report why `verify_ts` fails to prove a contract obligation automatically"
}

/-- An obligation of a contract, or a generated theorem built from obligations, waiting for its dependencies. -/
structure Obligation where
  name : Name
  /-- The statement, closed over its `arity` leading binders. -/
  type : Expr
  arity : Nat
  /-- The TypeScript module, its position of the contract, and what the obligation states. -/
  file : String
  pos : String
  what : String
  deps : Array Name
  /-- The automatic proof, a tactic sequence run after introducing the binders. -/
  proof : TSyntax ``Lean.Parser.Tactic.tacticSeq
  /-- A generated theorem rather than a user obligation: a failed proof is an error, not a residual. -/
  generated : Bool
  scope : Command.Scope
  ref : Syntax
  /-- The automatic proof failed and the obligation waits for a user proof. -/
  residual : Bool := false
  deriving Inhabited

initialize obligations : EnvExtension (Array Obligation) ← registerEnvExtension (pure #[]) (asyncMode := .local)

/-- The obligations refuted in this file: a theorem proves the negation of each. -/
initialize refuted : EnvExtension (Array Name) ← registerEnvExtension (pure #[]) (asyncMode := .local)

/-- The `verify_ts` command whose generated commands are elaborating, for messages in the Lean file. -/
initialize verifyRef : EnvExtension Syntax ← registerEnvExtension (pure .missing) (asyncMode := .local)

/-- The TypeScript modules `verify_ts` has verified, by real path, with the namespace of their
models; a module that imports one of them uses those models. -/
initialize verifiedModules : SimplePersistentEnvExtension (String × Name) (List (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun l e => e :: l
    addImportedFn := fun entries => entries.foldl (fun l es => es.toList ++ l) []
  }

end JS.Contract
