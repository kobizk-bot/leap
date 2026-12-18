module

public import LeapRefinement.Statement.KernelAPI
public import LeapRefinement.Statement.Realizes

/-!
# Reading handles

What each handle of one input stands for (`HandleInterp`), how an interpretation reads the raw levels, nodes, name keys,
declarations and rows the kernel returns (`HandleInterp.read*`), and when a builder or inspection call agrees with it
(`BuilderAgrees`, `InspectionAgrees`).
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Leap.EndStatement
open Model (Name ULevel Term Hints Rule QuotKind Kind Row Signature Safety CtorDecl IndDecl
  MutualDef Decl)

/-- Partial interpretation mapping a kernel state's integer handles to abstract names, universe levels, and syntax trees.
What each handle of one input stands for at one point of a transcript. -/
structure HandleInterp where
  «name» : U32 → Option Name
  level : U32 → Option ULevel
  term : U32 → Option Term

/-- Extension order on `HandleInterp` (pointwise extension of all three partial maps). -/
def HandleInterp.le (m₁ m₂ : HandleInterp) : Prop :=
  (∀ h v, m₁.name h = some v → m₂.name h = some v) ∧
  (∀ h v, m₁.level h = some v → m₂.level h = some v) ∧
  (∀ h v, m₁.term h = some v → m₂.term h = some v)

/-- `LE` notation instance for pointwise handle-interpretation extension (`HandleInterp.le`). -/
instance : LE HandleInterp := ⟨HandleInterp.le⟩

/-- Decode a raw `Kernel.level_ast.Univ` in meaning `m`. -/
def HandleInterp.readUniv (m : HandleInterp) : Kernel.level_ast.Univ → Option ULevel
  | .Zero => some .zero
  | .Param n => (m.name n).map .param
  | .Succ u => (m.level u).map .succ
  | .Max u v => do pure (.max (← m.level u) (← m.level v))
  | .IMax u v => do pure (.imax (← m.level u) (← m.level v))

/-- Decode a raw `Kernel.expr_ast.Node` in meaning `m`. -/
def HandleInterp.readNode (m : HandleInterp) : Kernel.expr_ast.Node → Option Term
  | .Bound i => some (.bound i.val)
  | .Free i => some (.free i.val)
  | .«Sort» l => (m.level l).map .sort
  | .Const n us => do
      let nm ← m.name n
      let ls ← (UniverseArgs.toList us).mapM m.level
      pure (.const nm ls)
  | .App f a => do pure (.app (← m.term f) (← m.term a))
  | .Lam d b => do pure (.lam (← m.term d) (← m.term b))
  | .Pi d b => do pure (.pi (← m.term d) (← m.term b))
  | .Let ty v b => do pure (.letE (← m.term ty) (← m.term v) (← m.term b))
  | .Proj owner idx s => do pure (.proj (← m.name owner) idx.val (← m.term s))
  | .Nat k => some (.natLit k.val)
  | .Str s => some (.strLit s)

/-- Decode a raw `Kernel.env.NameKey` in meaning `m`. -/
def HandleInterp.readNameKey (m : HandleInterp) : Kernel.env.NameKey → Option Name
  | .Root => some .anonymous
  | .Str pfx s => do
      let p ← m.name pfx
      let str ← strToUTF8? s
      pure (.str p str)
  | .Num pfx k => do
      let p ← m.name pfx
      pure (.num p k.val)

/-- A builder call's returned handle stands for the tree built from its arguments' meanings in `m`
(never satisfied vacuously by `none = none`, §1.2). -/
def BuilderAgrees (m : InputId → HandleInterp) (ev : Event) (m' : InputId → HandleInterp) : Prop :=
  match ev.call, ev.ret with
  | .mkStrName iid pfx s, h =>
      ∃ p, (m iid).name pfx = some p ∧ (m' iid).name h = some (.str p s)
  | .mkNumName iid pfx k, h =>
      ∃ p, (m iid).name pfx = some p ∧ (m' iid).name h = some (.num p k.val)
  | .level iid u, h =>
      ∃ l, (m iid).readUniv u = some l ∧ (m' iid).level h = some l
  | .node iid nd, h =>
      ∃ t, (m iid).readNode nd = some t ∧ (m' iid).term h = some t
  | _, _ => True

/-- An inspection of a name, level, or node returns the key/level/node matching the handle's
meaning in `m` (§1.2). -/
def InspectionAgrees (m : InputId → HandleInterp) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .inspect iid (.nameKey h), nk =>
      ∃ nm, (m iid).readNameKey nk = some nm ∧ (m iid).name h = some nm
  | .inspect iid (.getLevel h), u =>
      ∃ l, (m iid).readUniv u = some l ∧ (m iid).level h = some l
  | .inspect iid (.getNode h), nd =>
      ∃ t, (m iid).readNode nd = some t ∧ (m iid).term h = some t
  | _, _ => True

/-! ### Decoding raw ABI declaration and row structures in a `HandleInterp` (§1.9) -/

/-- Decodes a raw declaration signature (name, universe parameters, and type) using handle interpretation `m`. -/
def HandleInterp.readSig (m : HandleInterp) (s : Kernel.declaration.Signature) : Option Signature := do
  let nm ← m.name s.«name»
  let params ← s.params.val.mapM m.name
  let type ← m.term s.ty
  pure ⟨nm, params, type⟩

/-- Decodes a raw reducibility hint (`Opaque`, `Abbrev`, or `Regular` height) into the model's `Hints`. -/
def HandleInterp.readHints : Kernel.env.Hints → Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

/-- Decodes a raw declaration safety flag (`Safe`, `Unsafe`, or `Partial`) into the model's `Safety`. -/
def HandleInterp.readSafety : Kernel.declaration.Safety → Safety
  | .Safe => .safe
  | .Unsafe => .«unsafe»
  | .Partial => .«partial»

/-- Decodes a raw quotient member kind (`Type`, `Constructor`, `Lift`, or `Induction`) into the model's `QuotKind`. -/
def HandleInterp.readQuotKind : Kernel.declaration.QuotientKind → QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

/-- Decodes a raw inductive constructor declaration using handle interpretation `m`. -/
def HandleInterp.readCtorDecl (m : HandleInterp) (c : Kernel.declaration.Constructor) : Option CtorDecl := do
  let sig ← m.readSig c.signature
  pure { sig, fields := c.fields.val, unsafeFlag := c.unsafe_ }

/-- Decodes a raw inductive type declaration and its constructors using handle interpretation `m`. -/
def HandleInterp.readIndDecl (m : HandleInterp) (ind : Kernel.declaration.Inductive) : Option IndDecl := do
  let sig ← m.readSig ind.signature
  let ctors ← ind.constructors.val.mapM m.readCtorDecl
  pure { sig, indices := ind.indices.val, ctors, unsafeFlag := ind.unsafe_ }

/-- Decodes one member of a raw mutual definition block using handle interpretation `m`. -/
def HandleInterp.readMutualDef (m : HandleInterp) (md : Kernel.declaration.MutualDefinition) :
    Option MutualDef := do
  let sig ← m.readSig md.signature
  let value ← m.term md.value
  pure { sig, value, hints := HandleInterp.readHints md.hints }

/-- Decodes a raw submitted `Declaration` into the model's abstract `Decl` using handle interpretation `m`. -/
def HandleInterp.readDecl (m : HandleInterp) : Kernel.declaration.Declaration → Option Decl
  | .Axiom s u => do pure (.axiom (← m.readSig s) u)
  | .Definition s v h sf => do
      pure (.definition (← m.readSig s) (← m.term v) (HandleInterp.readHints h) (HandleInterp.readSafety sf))
  | .Theorem s v => do pure (.theorem (← m.readSig s) (← m.term v))
  | .Opaque s v u => do pure (.opaque (← m.readSig s) (← m.term v) u)
  | .Inductive blk => do
      let types ← blk.types.val.mapM m.readIndDecl
      pure (.inductive blk.params.val types)
  | .Quotient s qk => do pure (.quotient (← m.readSig s) (HandleInterp.readQuotKind qk))
  | .MutualDefinitions defs sf => do
      let ds ← defs.val.mapM m.readMutualDef
      pure (.mutualDefs ds (HandleInterp.readSafety sf))

/-- Decodes a raw recursor computation rule (constructor name, field count, and right-hand side) using `m`. -/
def HandleInterp.readRule (m : HandleInterp) (r : Kernel.env.Rule) : Option Rule := do
  pure { ctor := ← m.name r.ctor, nfields := r.nfields.val, rhs := ← m.term r.rhs }

/-- Parses the string tag stored in an environment quotient row (`"type"`, `"ctor"`, `"lift"`, `"ind"`). -/
def HandleInterp.readQuotStr (s : String) : Option QuotKind :=
  match s with
  | "type" => some .type
  | "ctor" => some .ctor
  | "lift" => some .lift
  | "ind" => some .ind
  | _ => none

/-- Decode a raw `Kernel.env.Kind` in `m`. Note `Kernel.env.Kind.Quot` carries only the quotient
kind string (not family/`Eq` names), so `.quotient qk .anonymous .anonymous` is produced;
`RowMatchesEnv` matches only `qk`. -/
def HandleInterp.readKind (m : HandleInterp) : Kernel.env.Kind → Option Kind
  | .Axiom => some .axiom
  | .Definition v h => do pure (.definition (← m.term v) (HandleInterp.readHints h))
  | .Opaque => some .opaque
  | .Inductive np ni ctors rec refl nst all res idx => do
      pure (.former np.val ni.val (← ctors.val.mapM m.name) rec refl nst.val
        (← all.val.mapM m.name) (← m.level res) (← m.level idx))
  | .Constructor ind np nf => do pure (.ctor (← m.name ind) np.val nf.val)
  | .Recursor np ni nMot nMin rules kFlag ind => do
      pure (.recursor np.val ni.val nMot.val nMin.val (← rules.val.mapM m.readRule) kFlag
        (← m.name ind))
  | .Quot s => do pure (.quotient (← HandleInterp.readQuotStr s) .anonymous .anonymous)

/-- Decodes a raw installed environment row (`Kernel.env.Decl`) into an abstract `Row` using `m`. -/
def HandleInterp.readRow (m : HandleInterp) (d : Kernel.env.Decl) : Option Row := do
  pure ⟨← m.name d.«name», ← d.params.val.mapM m.name, ← m.term d.ty, ← m.readKind d.kind,
    d.unsafe_, d.«partial»⟩

/-- All primary names submitted by a declaration (`Declaration::names`, `declaration.rs:138-163`). -/
def Decl.primaryNames (d : Decl) : List Name :=
  (Decl.sigs d).map (·.name)


end Leap.Statement
