import Layered.Nbe.Judgments

/-!
# Declaration Names of Term DAGs and Rows

The declaration names a term DAG mentions, and the dependency edges between the rows of a world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-- All declaration names in a term DAG: every `Node::Const` and every `Node::Proj` owner
 (`expr_ast.rs:11-23`). -/
inductive CTermNames (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Std.U32 → Prop where
  | const {e cname us} : node e = some (.Const cname us) → CTermNames node e cname
  | projOwner {e owner idx recv} : node e = some (.Proj owner idx recv) → CTermNames node e owner
  | projRecv {e owner idx recv c} : node e = some (.Proj owner idx recv) →
      CTermNames node recv c → CTermNames node e c
  | appL {e f a c} : node e = some (.App f a) → CTermNames node f c → CTermNames node e c
  | appR {e f a c} : node e = some (.App f a) → CTermNames node a c → CTermNames node e c
  | lamDom {e d b c} : node e = some (.Lam d b) → CTermNames node d c → CTermNames node e c
  | lamBody {e d b c} : node e = some (.Lam d b) → CTermNames node b c → CTermNames node e c
  | piDom {e d b c} : node e = some (.Pi d b) → CTermNames node d c → CTermNames node e c
  | piBody {e d b c} : node e = some (.Pi d b) → CTermNames node b c → CTermNames node e c
  | letTy {e t v b c} : node e = some (.Let t v b) → CTermNames node t c → CTermNames node e c
  | letVal {e t v b c} : node e = some (.Let t v b) → CTermNames node v c → CTermNames node e c
  | letBody {e t v b c} : node e = some (.Let t v b) → CTermNames node b c → CTermNames node e c

/-- Physical row dependency edge `n ⟶ m`:
`d.ty`; `Kind.Definition.value` **only** when `d.Safe`; `Kind.Recursor.rules` (`ctor` and `rhs`);
and inductive/constructor/recursor block metadata (`induct`, `ctors`, `all`). -/
inductive CRowEdge (W : World) : Std.U32 → Std.U32 → Prop where
  | ty {n d m} : W.decl n = some d → CTermNames W.node d.ty m → CRowEdge W n m
  | defVal {n d val hints m} : W.decl n = some d → d.Safe →
      d.kind = .Definition val hints → CTermNames W.node val m → CRowEdge W n m
  | recRuleCtor {n d p i mot min rules k ind r} :
      W.decl n = some d → d.kind = .Recursor p i mot min rules k ind → r ∈ rules.val →
      CRowEdge W n r.ctor
  | recRuleRhs {n d p i mot min rules k ind r m} :
      W.decl n = some d → d.kind = .Recursor p i mot min rules k ind → r ∈ rules.val →
      CTermNames W.node r.rhs m → CRowEdge W n m
  | ctorInduct {n d ind p f} :
      W.decl n = some d → d.kind = .Constructor ind p f → CRowEdge W n ind
  | recInduct {n d p i mot min rules k ind} :
      W.decl n = some d → d.kind = .Recursor p i mot min rules k ind → CRowEdge W n ind
  | indCtor {n d p i ctors rec refl nst all res idx c} :
      W.decl n = some d → d.kind = .Inductive p i ctors rec refl nst all res idx →
      c ∈ ctors.val → CRowEdge W n c
  | indAll {n d p i ctors rec refl nst all res idx m} :
      W.decl n = some d → d.kind = .Inductive p i ctors rec refl nst all res idx →
      m ∈ all.val → CRowEdge W n m

end Layered.Nbe
