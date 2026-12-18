module

public import SessionTheory.DExpr

@[expose] public section

/-!
# The discovery run and the source presentation

Nested discovery and replacement run over trees with typed declaration heads and placements of a type
supplied by the instance. The occurrence guards test the heads of the submitted primary families and of
the private families already allocated, a private family being the head the instance gives its
allocation ordinal, and a literal through the guard's observation of its supporting heads. A
container's sibling types are specialized by the nested level copy, which rebuilds every level above a
substituted parameter with stock Lean's level constructors, followed by the substitution of the
parameter trees. One run gives the registry and the expanded constructor bodies, from which the source
presentation of the IH trees is computed.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

/-! ### The nested level copy -/

/-- A level below its outer successors, and their number (stock's `to_offset`). -/
def univOffset : RawUniv → RawUniv × Nat
  | .succ a => ((univOffset a).1, (univOffset a).2 + 1)
  | l => (l, 0)

/-- Stock's `is_not_zero`: a successor, a maximum with a non-zero operand, or an `imax` with a non-zero
right operand. -/
def univIsNotZero : RawUniv → Bool
  | .succ _ => true
  | .max a b => univIsNotZero a || univIsNotZero b
  | .imax _ b => univIsNotZero b
  | _ => false

/-- One operand of a maximum. -/
def univMaxHas (l x : RawUniv) : Bool :=
  match l with
  | .max a b => decide (a = x) || decide (b = x)
  | _ => false

/-- Stock Lean's `mk_max`: two numerals give the larger; equal levels the one; a zero operand the other; a
maximum that has the other operand as an operand itself; two offsets of one base the larger; else the
maximum. -/
def univMkMax (l1 l2 : RawUniv) : RawUniv :=
  if (univOffset l1).1 = RawUniv.zero ∧ (univOffset l2).1 = RawUniv.zero then
    (if (univOffset l2).2 ≤ (univOffset l1).2 then l1 else l2)
  else if l1 = l2 then l1
  else if l1 = RawUniv.zero then l2
  else if l2 = RawUniv.zero then l1
  else if univMaxHas l2 l1 then l2
  else if univMaxHas l1 l2 then l1
  else if (univOffset l1).1 = (univOffset l2).1 then
    (if (univOffset l2).2 < (univOffset l1).2 then l1 else l2)
  else .max l1 l2

/-- Stock Lean's `mk_imax`: `mk_max` when the right operand is not zero; the right operand when it is zero
or the left is zero or one; the left when the two are equal; else the `imax`. -/
def univMkImax (l1 l2 : RawUniv) : RawUniv :=
  if univIsNotZero l2 then univMkMax l1 l2
  else if l2 = RawUniv.zero then l2
  else if (univOffset l1).1 = RawUniv.zero ∧ (univOffset l1).2 ≤ 1 then l2
  else if l1 = l2 then l1
  else .imax l1 l2

/-- The nested level copy of a level: the parameters `ps` replaced by `ls`, with whether a parameter was
replaced. A replaced parameter is replaced even by itself; a subtree without one is kept; every node
above one is rebuilt with the successor, `mkMax` and `mkImax`. `none` when a parameter of `ps` has no
level in `ls`. -/
def univCopy (ps : List Lean.Name) (ls : List RawUniv) : RawUniv → Option (RawUniv × Bool)
  | .zero => some (.zero, false)
  | .param p =>
    match ps.idxOf? p with
    | some i => ls[i]?.map fun l => (l, true)
    | none => some (.param p, false)
  | .succ a => (univCopy ps ls a).map fun (a', r) => if r then (.succ a', true) else (.succ a, false)
  | .max a b => (univCopy ps ls a).bind fun (a', ra) => (univCopy ps ls b).map fun (b', rb) =>
      if ra || rb then (univMkMax a' b', true) else (.max a b, false)
  | .imax a b => (univCopy ps ls a).bind fun (a', ra) => (univCopy ps ls b).map fun (b', rb) =>
      if ra || rb then (univMkImax a' b', true) else (.imax a b, false)

/-! ### Tree operations -/

namespace DExpr

variable {Hd : Type}

/-- Peel exactly `k` leading Π binders. -/
def peelPis : Nat → DExpr Hd → Option (DExpr Hd)
  | 0, e => some e
  | k + 1, .pi _ b => peelPis k b
  | _ + 1, _ => none

/-- Some constant or projection owner of the tree satisfies `T`, or a literal one of whose supporting
heads (`lit true` for a natural-number literal, `lit false` for a string literal) satisfies it. -/
def Mentions (T : Hd → Prop) (lit : Bool → Hd → Prop) : DExpr Hd → Prop
  | .const hd _ => T hd
  | .app f a => Mentions T lit f ∨ Mentions T lit a
  | .lam t b | .pi t b => Mentions T lit t ∨ Mentions T lit b
  | .letE t v b => Mentions T lit t ∨ Mentions T lit v ∨ Mentions T lit b
  | .proj o _ s => T o ∨ Mentions T lit s
  | .natLit _ => ∃ hd, lit true hd ∧ T hd
  | .strLit _ => ∃ hd, lit false hd ∧ T hd
  | _ => False

/-- Abstract a container parameter argument over the `np` outer block parameters, below
`ctorBinders` constructor-local and `innerBinders` internal binders; `none` when it refers to a
constructor-local binder or out of scope. -/
def abstractParam (np ctorBinders innerBinders : Nat) : DExpr Hd → Option (DExpr Hd)
  | .bound idx =>
    if idx < innerBinders then some (.bound idx)
    else if idx < innerBinders + ctorBinders then none
    else if idx < innerBinders + ctorBinders + np then some (.bound (idx - ctorBinders))
    else none
  | .sort u => some (.sort u)
  | .const hd us => some (.const hd us)
  | .app f a => do
    let f' ← abstractParam np ctorBinders innerBinders f
    let a' ← abstractParam np ctorBinders innerBinders a
    some (.app f' a')
  | .lam t b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.lam t' b')
  | .pi t b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.pi t' b')
  | .letE t v b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let v' ← abstractParam np ctorBinders innerBinders v
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.letE t' v' b')
  | .proj o i s => do
    let s' ← abstractParam np ctorBinders innerBinders s
    some (.proj o i s')
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)

/-- The nested level copy of every sort and constant level argument of a tree. -/
def copyLevels (ps : List Lean.Name) (ls : List RawUniv) : DExpr Hd → Option (DExpr Hd)
  | .bound i => some (.bound i)
  | .sort u => (univCopy ps ls u).map fun (u', _) => .sort u'
  | .const hd us => (us.mapM fun u => (univCopy ps ls u).map (·.1)).map (.const hd ·)
  | .app f a => do
    let f' ← copyLevels ps ls f
    let a' ← copyLevels ps ls a
    some (.app f' a')
  | .lam t b => do
    let t' ← copyLevels ps ls t
    let b' ← copyLevels ps ls b
    some (.lam t' b')
  | .pi t b => do
    let t' ← copyLevels ps ls t
    let b' ← copyLevels ps ls b
    some (.pi t' b')
  | .letE t v b => do
    let t' ← copyLevels ps ls t
    let v' ← copyLevels ps ls v
    let b' ← copyLevels ps ls b
    some (.letE t' v' b')
  | .proj o i s => (copyLevels ps ls s).map (.proj o i ·)
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)

/-- Substitute the parameter trees `ds` for the container parameters bound just outside `depth`
constructor-local binders. -/
def instTerms (ds : List (DExpr Hd)) (depth : Nat) : DExpr Hd → DExpr Hd
  | .bound idx =>
    if h0 : idx < depth then .bound idx
    else if h : idx < depth + ds.length then lift depth 0 (ds[ds.length - 1 - (idx - depth)]'(by omega))
    else .bound idx
  | .sort u => .sort u
  | .const hd us => .const hd us
  | .app f a => .app (instTerms ds depth f) (instTerms ds depth a)
  | .lam t b => .lam (instTerms ds depth t) (instTerms ds (depth + 1) b)
  | .pi t b => .pi (instTerms ds depth t) (instTerms ds (depth + 1) b)
  | .letE t v b => .letE (instTerms ds depth t) (instTerms ds depth v) (instTerms ds (depth + 1) b)
  | .proj o i s => .proj o i (instTerms ds depth s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

end DExpr

/-! ### Containers, registry and replacement -/

/-- A predecessor container: its former placement and sort, its block's counts, sibling former
placements, ordered universe parameter names, and the sibling constructor trees. -/
structure ContainerAt (Hd Pl : Type) where
  occ : Pl
  sortIdx : Nat
  nsorts : Nat
  nlevels : Nat
  nparams : Nat
  siblingOccs : List Pl
  levelParams : List Lean.Name
  siblingCtors : List (List (DExpr Hd))

/-- The registry key of an auxiliary sort: the container's placement and sort, its raw levels and
the abstracted parameter trees. -/
structure AuxKeyAt (Hd Pl : Type) where
  containerOcc : Pl
  containerSort : Nat
  rawLevels : List RawUniv
  abstractedParams : List (DExpr Hd)

/-- An auxiliary member allocated by discovery: its key and its specialized constructor bodies. -/
structure AuxEntryAt (Hd Pl : Type) where
  key : AuxKeyAt Hd Pl
  specializedCtorBodies : List (DExpr Hd)

/-- The run of nested discovery and replacement of a block: the primary family heads, the predecessor
container catalogue, the submitted constructor bodies below the parameters, the final registry and the
expanded constructor bodies of every member. -/
structure DiscoveryAt (Hd Pl : Type) where
  primary : List Hd
  containers : Hd → Option (ContainerAt Hd Pl)
  seeds : List (List (DExpr Hd))
  registry : List (AuxEntryAt Hd Pl)
  outss : List (List (DExpr Hd))

section Replace

variable {Hd Pl : Type} (containers : Hd → Option (ContainerAt Hd Pl)) (primary : List Hd)
  (privAt : Nat → Hd) (litSupport : Bool → Hd → Prop) (np : Nat) (lsB : List RawUniv)

/-- An application whose head is a container at full level arity, with at least its parameters, some
of which mention a primary family or an allocated private family, a literal mentioning one when the
guard's observation `litSupport` of its supporting spellings gives one. -/
def ContainerHit (reg : List (AuxEntryAt Hd Pl)) (e : DExpr Hd) (hd : Hd) (ls : List RawUniv)
    (args : List (DExpr Hd)) (ci : ContainerAt Hd Pl) : Prop :=
  e.spine = (.const hd ls, args) ∧ containers hd = some ci ∧ ls.length = ci.nlevels ∧
    ci.nparams ≤ args.length ∧
    ∃ d ∈ args.take ci.nparams,
      d.Mentions (fun x => x ∈ primary ∨ ∃ a, a < reg.length ∧ privAt a = x) litSupport

/-- The siblings allocated at a new key, contiguously after the registry: each sibling's key, and its
constructor bodies specialized by the nested level copy and the parameter trees. -/
def SiblingsAt (ls : List RawUniv) (ci : ContainerAt Hd Pl) (absDs : List (DExpr Hd))
    (entries : List (AuxEntryAt Hd Pl)) : Prop :=
  ∃ (hso : ci.siblingOccs.length = ci.nsorts) (hsc : ci.siblingCtors.length = ci.nsorts)
    (hne : entries.length = ci.nsorts),
    ∀ (j : Fin ci.nsorts),
      let ent := entries[j.val]'(by omega)
      ent.key = ⟨ci.siblingOccs[j.val]'(by omega), j.val, ls, absDs⟩ ∧
      List.Forall₂ (fun ctor specBody => ∃ peeled copied, DExpr.peelPis ci.nparams ctor = some peeled ∧
          DExpr.copyLevels ci.levelParams ls peeled = some copied ∧ specBody = DExpr.instTerms absDs 0 copied)
        (ci.siblingCtors[j.val]'(by omega)) ent.specializedCtorBodies

/-- The private family of allocation ordinal `a` at the block parameters, followed by `tail`. -/
def privApp (cb a : Nat) (tail : List (DExpr Hd)) : DExpr Hd :=
  (List.ofFn (fun j : Fin np => DExpr.bound (cb + (np - 1 - j.val))) ++ tail).foldl .app
    (.const (privAt a) lsB)

/-- The registry and the queue of the run. -/
abbrev RunState (Hd Pl : Type) := List (AuxEntryAt Hd Pl) × List (List (DExpr Hd))

/-- Discovery with replacement on one tree: a hit is replaced by its private family applied to the
block parameters and the remaining arguments, allocating its siblings at a new key; a miss is rebuilt
from its children, visited left to right. -/
inductive ReplaceBodyAt : Nat → DExpr Hd → RunState Hd Pl → DExpr Hd → RunState Hd Pl → Prop where
  | existing {cb e hd ls args ci absDs σ} :
      ContainerHit containers primary privAt litSupport σ.1 e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (a : Fin σ.1.length) → σ.1[a].key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩ →
      ReplaceBodyAt cb e σ (privApp privAt np lsB cb a.val (args.drop ci.nparams)) σ
  | allocate {cb e hd ls args ci absDs σ entries} :
      ContainerHit containers primary privAt litSupport σ.1 e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (∀ ent ∈ σ.1, ent.key ≠ ⟨ci.occ, ci.sortIdx, ls, absDs⟩) →
      SiblingsAt ls ci absDs entries → ci.sortIdx < entries.length →
      ReplaceBodyAt cb e σ (privApp privAt np lsB cb (σ.1.length + ci.sortIdx) (args.drop ci.nparams))
        (σ.1 ++ entries, σ.2 ++ entries.map (·.specializedCtorBodies))
  | app {cb f a f' a' σ τ υ} :
      (¬ ∃ hd ls args ci, ContainerHit containers primary privAt litSupport σ.1 (.app f a) hd ls args ci) →
      ReplaceBodyAt cb f σ f' τ → ReplaceBodyAt cb a τ a' υ → ReplaceBodyAt cb (.app f a) σ (.app f' a') υ
  | pi {cb A B A' B' σ τ υ} : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt (cb + 1) B τ B' υ →
      ReplaceBodyAt cb (.pi A B) σ (.pi A' B') υ
  | lam {cb A B A' B' σ τ υ} : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt (cb + 1) B τ B' υ →
      ReplaceBodyAt cb (.lam A B) σ (.lam A' B') υ
  | letE {cb A v B A' v' B' σ τ υ ω} : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt cb v τ v' υ →
      ReplaceBodyAt (cb + 1) B υ B' ω → ReplaceBodyAt cb (.letE A v B) σ (.letE A' v' B') ω
  | proj {cb n i x x' σ τ} : ReplaceBodyAt cb x σ x' τ → ReplaceBodyAt cb (.proj n i x) σ (.proj n i x') τ
  | leaf {cb e σ} :
      (match e with
       | .bound _ | .sort _ | .natLit _ | .strLit _ | .const _ _ => True
       | _ => False) →
      ReplaceBodyAt cb e σ e σ

/-- Replacement over the constructor bodies of one work item. -/
inductive ReplaceCtorsAt : List (DExpr Hd) → RunState Hd Pl → List (DExpr Hd) → RunState Hd Pl → Prop where
  | nil {σ} : ReplaceCtorsAt List.nil σ List.nil σ
  | cons {c cs c' cs' σ τ υ} : ReplaceBodyAt containers primary privAt litSupport np lsB 0 c σ c' τ →
      ReplaceCtorsAt cs τ cs' υ → ReplaceCtorsAt (c :: cs) σ (c' :: cs') υ

/-- The FIFO run of replacement to an empty queue, with the expanded constructor bodies of every
popped item. -/
inductive ReplaceQueueAt : List (AuxEntryAt Hd Pl) → List (List (DExpr Hd)) → List (List (DExpr Hd)) →
    List (AuxEntryAt Hd Pl) → Prop where
  | done {reg} : ReplaceQueueAt reg List.nil List.nil reg
  | step {item rest outs outss reg₀ reg₁ q₁ regF} :
      ReplaceCtorsAt containers primary privAt litSupport np lsB item (reg₀, rest) outs (reg₁, q₁) →
      ReplaceQueueAt reg₁ q₁ outss regF → ReplaceQueueAt reg₀ (item :: rest) (outs :: outss) regF

variable {containers primary privAt litSupport np lsB}

/-- Replacement only appends to the queue. -/
theorem ReplaceBodyAt.queue_prefix {cb e σ out τ}
    (h : ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ) : σ.2 <+: τ.2 := by
  induction h with
  | existing => exact List.prefix_refl _
  | allocate => exact List.prefix_append _ _
  | app _ _ _ ih1 ih2 => exact ih1.trans ih2
  | pi _ _ ih1 ih2 => exact ih1.trans ih2
  | lam _ _ ih1 ih2 => exact ih1.trans ih2
  | letE _ _ _ ih1 ih2 ih3 => exact (ih1.trans ih2).trans ih3
  | proj _ ih => exact ih
  | leaf => exact List.prefix_refl _

/-- A constructor run has one output per input and only appends to the queue. -/
theorem ReplaceCtorsAt.length_prefix {cs σ outs τ}
    (h : ReplaceCtorsAt containers primary privAt litSupport np lsB cs σ outs τ) : outs.length = cs.length ∧ σ.2 <+: τ.2 := by
  induction h with
  | nil => exact ⟨rfl, List.prefix_refl _⟩
  | cons hb _ ih => exact ⟨by simp [ih.1], hb.queue_prefix.trans ih.2⟩

/-- Replacement only appends to the registry. -/
theorem ReplaceBodyAt.reg_le {cb e σ out τ}
    (h : ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ) : σ.1.length ≤ τ.1.length := by
  induction h with
  | existing => exact Nat.le_refl _
  | allocate => simp
  | app _ _ _ ih1 ih2 => exact ih1.trans ih2
  | pi _ _ ih1 ih2 => exact ih1.trans ih2
  | lam _ _ ih1 ih2 => exact ih1.trans ih2
  | letE _ _ _ ih1 ih2 ih3 => exact (ih1.trans ih2).trans ih3
  | proj _ ih => exact ih
  | leaf => exact Nat.le_refl _

theorem ReplaceCtorsAt.reg_le {cs σ outs τ}
    (h : ReplaceCtorsAt containers primary privAt litSupport np lsB cs σ outs τ) : σ.1.length ≤ τ.1.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hb _ ih => exact hb.reg_le.trans ih

theorem ReplaceQueueAt.reg_le {reg q outss regF}
    (h : ReplaceQueueAt containers primary privAt litSupport np lsB reg q outss regF) : reg.length ≤ regF.length := by
  induction h with
  | done => exact Nat.le_refl _
  | step hc _ ih => exact hc.reg_le.trans ih

end Replace

/-! ### The session's heads -/

/-- The session's declaration heads: a structural name, or the private family of an allocation
ordinal of the block. -/
inductive SessionHead where
  | name (n : Lean.Name)
  | priv (a : Nat)
  deriving DecidableEq

/-- Names whose rows support a natural-number literal. -/
def natLiteralNames : List Lean.Name := [`Nat, `Nat.zero, `Nat.succ]

/-- Names whose rows support a string literal. -/
def stringLiteralNames : List Lean.Name :=
  [`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons, `Nat, `Nat.zero, `Nat.succ]

/-- The session's guard observation of a literal: the structural names of its supporting spellings. -/
def sessionLitSupport : Bool → SessionHead → Prop
  | true, hd => ∃ k ∈ natLiteralNames, hd = .name k
  | false, hd => ∃ k ∈ stringLiteralNames, hd = .name k

/-! ### The source presentation -/

/-- The expanded member of a sort: the primary sorts, then the auxiliary sorts. -/
def sortMember (ι : IndSig) : ι.SortIdx → Nat
  | .inl s => s.val
  | .inr a => ι.nsorts + a.val

/-- The sort of the block at expanded member `t`: the primary sorts, then the auxiliary sorts. -/
def memberSortAt (ι : IndSig) (t : Nat) : Option ι.SortIdx :=
  if hs : t < ι.nsorts then some (.inl ⟨t, hs⟩)
  else if ha : t - ι.nsorts < ι.nnested then some (.inr ⟨t - ι.nsorts, ha⟩) else none

/-- The index arity of expanded member `t`. -/
def memberArity (ι : IndSig) (t : Nat) : Nat :=
  match memberSortAt ι t with
  | some idx => ι.allNindices idx
  | none => 0

/-- The field count of constructor `c` of expanded member `t`. -/
def memberFields (ι : IndSig) (t c : Nat) : Nat :=
  match memberSortAt ι t with
  | some idx => if hc : c < ι.allNctors idx then ι.allCtorArity idx ⟨c, hc⟩ else 0
  | none => 0

/-- The tests a source walk makes on declaration heads, supplied by the instance: the active expanded
members, the safe total definitions with their level parameters and bodies, the canonical gadget slots,
and whether a literal's supporting names include an active member. A miss is `none` or `false`. -/
structure HeadTests (Hd : Type) where
  memberOf : Hd → Option Nat
  defs : Hd → Option (List Lean.Name × DExpr Hd)
  unary : Hd → Bool
  binary : Hd → Bool
  natSupportActive : Bool
  strSupportActive : Bool

namespace HeadTests

variable {Hd : Type} (T : HeadTests Hd)

/-- An occurrence of an active member: a constant, a projection owner, or a literal whose support is
active. -/
def mentions : DExpr Hd → Bool
  | .const hd _ => (T.memberOf hd).isSome
  | .proj o _ s => (T.memberOf o).isSome || mentions s
  | .natLit _ => T.natSupportActive
  | .strLit _ => T.strSupportActive
  | .app f a => mentions f || mentions a
  | .lam t b | .pi t b => mentions t || mentions b
  | .letE t v b => mentions t || mentions v || mentions b
  | _ => false

/-- One head exposure: β with the first argument, ζ, or δ at a safe total definition with matching
level arity. -/
def Expose (x y : DExpr Hd) : Prop :=
  (∃ A b v rest, x.spine = (.lam A b, v :: rest) ∧ y = rest.foldl .app (DExpr.instAt v 0 b)) ∨
  (∃ A v b rest, x.spine = (.letE A v b, rest) ∧ y = rest.foldl .app (DExpr.instAt v 0 b)) ∨
  (∃ hd us rest ps body, x.spine = (.const hd us, rest) ∧ T.defs hd = some (ps, body) ∧
    us.length = ps.length ∧ y = rest.foldl .app (DExpr.instLevels ps us body))

/-- The argument of a canonical gadget. -/
def gadgetArg : DExpr Hd → Option (DExpr Hd)
  | .app (.const hd _) a => if T.unary hd then some a else none
  | .app (.app (.const hd _) a) _ => if T.binary hd then some a else none
  | _ => none

/-- Strip outer canonical gadgets to a fixed point. -/
inductive Unannotates : DExpr Hd → DExpr Hd → Prop where
  | done {x} : T.gadgetArg x = none → Unannotates x x
  | strip {x y z} : T.gadgetArg x = some y → Unannotates y z → Unannotates x z

end HeadTests

/-- The exit of a source field. -/
inductive SrcExit (Hd : Type) where
  | ordinary
  | recursive (target : Nat) (indices : List (DExpr Hd))

section Source

variable {Hd : Type} (T : HeadTests Hd) (np g : Nat) (isRec : Nat → Bool) (blockLevels : List RawUniv)
  (arity : Nat → Nat)

/-- A tree at `k` peeled arguments free of the active members and of the earlier recursive fields;
`isRec` reads field-context positions. -/
def srcClean (k : Nat) (e : DExpr Hd) : Prop :=
  T.mentions e = false ∧ DExpr.refs (fun i => decide (k ≤ i) && isRec (i - k)) 0 e = false

/-- The source field loop of field `g` below `np` parameters, at `k` peeled arguments, in the
priority: a clean term is ordinary; otherwise expose the head, peel a Π, or end at a recursive exit. -/
inductive SrcFieldLoop : Nat → DExpr Hd → List (DExpr Hd) → SrcExit Hd → Prop where
  | ordinary {k e} : srcClean T isRec k e → SrcFieldLoop k e List.nil .ordinary
  | expose {k e e' as x} : ¬ srcClean T isRec k e → T.Expose e e' → SrcFieldLoop k e' as x →
      SrcFieldLoop k e as x
  | peel {k A B A' as x} : ¬ srcClean T isRec k (.pi A B) → srcClean T isRec k A → T.Unannotates A A' →
      SrcFieldLoop (k + 1) B as x → SrcFieldLoop k (.pi A B) (A' :: as) x
  | recursive {k e hd us args t} : ¬ srcClean T isRec k e →
      e.spine = (.const hd us, args) → T.memberOf hd = some t → us = blockLevels →
      args.take np = List.ofFn (fun i : Fin np => DExpr.bound (k + g + (np - 1 - i.val))) →
      (args.drop np).length = arity t → (∀ i ∈ args.drop np, srcClean T isRec k i) →
      SrcFieldLoop k e List.nil (.recursive t (args.drop np))

end Source

/-- Move a tree from the context `P f[0:g] x[0:i]` to `P M m f x[0:i]` with `nf` fields, `nM` motives
and `nm` minors. -/
def closeToRule {Hd : Type} (nf g nM nm i : Nat) (e : DExpr Hd) : DExpr Hd :=
  DExpr.lift (nM + nm) (i + nf) (DExpr.lift (nf - g) i e)

/-- The source presentation of the IH trees over the expanded constructor bodies of every member read
at their occurrences: each field's source loop, the number of recursive fields, and for each recursive
field in written order its target member, its argument domains and its target indices closed into the
rule context `P M m f x`. -/
def SourceFieldPresentations {Hd : Type} (T : HeadTests Hd) (np : Nat) (blockLevels : List RawUniv)
    (arity : Nat → Nat) (nf : Nat → Nat → Nat) (bodies : List (List (DExpr Hd)))
    (pres : SourcePresentation Hd) : Prop :=
  let nM := bodies.length
  let nm := (bodies.map List.length).sum
  ∀ (j : Fin bodies.length) (c : Fin (bodies[j]).length),
    ∃ (doms : List (DExpr Hd)) (exits : List (SrcExit Hd)) (argss : List (List (DExpr Hd))),
      DExpr.piDomains (nf j c) (bodies[j])[c] = some doms ∧ exits.length = doms.length ∧
      argss.length = doms.length ∧
      (∀ (g : Fin doms.length) (hx : g.val < exits.length) (ha : g.val < argss.length),
        SrcFieldLoop T np g
          (fun i => decide (i < g.val) && match exits[g.val - 1 - i]? with
            | some (.recursive _ _) => true
            | _ => false)
          blockLevels arity 0 doms[g] argss[g.val] exits[g.val]) ∧
      let sel := (List.finRange doms.length).filter fun g => match exits[g.val]? with
        | some (.recursive _ _) => true
        | _ => false
      pres.nIhs j c = sel.length ∧
      ∀ (q : Fin sel.length), ∃ is,
        exits[(sel[q]).val]? = some (.recursive (pres.targets j c q) is) ∧
        pres.domains j c q = (List.finRange (argss[(sel[q]).val]?.getD List.nil).length).map
          (fun i => closeToRule (nf j c) (sel[q]).val nM nm i.val
            ((argss[(sel[q]).val]?.getD List.nil)[i])) ∧
        pres.indices j c q = is.map
          (closeToRule (nf j c) (sel[q]).val nM nm (argss[(sel[q]).val]?.getD List.nil).length)

end Leap.SessionTheory
