module
public section
set_option autoImplicit true

/-! A parameter of a mutual `partial def` used only in a `let rec`'s `do` block (StrataDDM.Format's
`formatArguments`) is used: the unused-variables linter finds its uses there, and warns about nothing. -/

structure Ctx where
  n : Nat
def Ctx.bump (c : Ctx) (k : Option Nat) : Ctx := ⟨c.n + k.getD 0⟩

inductive T (α : Type) where
  | leaf : α → T α
  | node : Array (T α) → T α

structure Decl where
  scope : Option (Fin 3)
  mode : Option String

mutual
private partial def T.fmt (c : Ctx) : T α → Nat
  | .leaf _ => c.n
  | .node xs => match fmtArgs c 0 (xs.map fun _ => ({ scope := none, mode := none } : Decl)) ⟨xs, by simp⟩ with
    | .ok a => a.foldl (fun x p => x + p.1) 0
    | .error _ => 0
private partial def fmtArgs (c : Ctx) (init : Nat) (decls : Array Decl) (args : Vector (T α) decls.size) : Except String (Array (Nat × Nat)) :=
  let rec aux (a : Array (Nat × Nat)) :=
        let lvl := a.size
        if h : lvl < decls.size then do
          let s ← do
                match decls[lvl].scope with
                | none =>
                  pure init
                | some ⟨alvl, aisLt⟩ =>
                  if h2 : alvl < a.size then pure a[alvl].snd else pure init
          let argMode ← (decls[lvl].mode).mapM (fun m => (pure m.length : Except String Nat))
          let c := c.bump argMode
          aux (a.push (T.fmt c args[lvl], s))
        else
          .ok a
  aux (.mkEmpty decls.size)
end
