module

public import Model.Host
public import SessionTheory.DiscoverRun

/-!
# Inductive block syntax, open trees, and renamings

`BlockDecl`, `ULevel.toRaw`/`ofRaw`/`subst`, `OpenTermH`, `OpenTerm`, `GenHead`, `GenTerm`,
`UnannotatesT`, `FieldExitT`, `Registry`, `GenSortT`, `GeneratedMemberT`, `GeneratedMemberG`,
`BlockSyn`, `blockRowNames`, and structural renamings (`BlockDecl.rename`, `BlockSyn.rename`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value
open Leap.EndStatement (RawUniv)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  ReplaceBodyAt ReplaceCtorsAt ReplaceQueueAt sessionLitSupport
  natLiteralNames stringLiteralNames)

/-! ### Block declaration and safety switch -/

/-- A submitted inductive block (parameters count and type declarations). -/
structure BlockDecl where
  params : Nat
  types : List IndDecl
  deriving DecidableEq, Repr

def BlockDecl.isUnsafe (b : BlockDecl) : Bool :=
  b.types.any (·.unsafeFlag)

def BlockDecl.rename (ν : Renaming) (b : BlockDecl) : BlockDecl :=
  ⟨b.params, b.types.map (·.rename ν)⟩

theorem Decl.rename_inductive (ν : Renaming) (b : BlockDecl) :
    (Decl.inductive b.params b.types).rename ν =
      .inductive (b.rename ν).params (b.rename ν).types := rfl

theorem BlockDecl.isUnsafe_rename (ν : Renaming) (b : BlockDecl) :
    (b.rename ν).isUnsafe = b.isUnsafe := by
  simp only [BlockDecl.isUnsafe, BlockDecl.rename, List.any_map]
  rfl

/-! ### Universe conversions and substitution -/

/-- Structural injection `Model.ULevel → SessionTheory.RawUniv` (with inverse `ofRaw`). -/
def ULevel.toRaw : ULevel → RawUniv
  | .zero => .zero
  | .succ l => .succ l.toRaw
  | .max a b => .max a.toRaw b.toRaw
  | .imax a b => .imax a.toRaw b.toRaw
  | .param n => .param n

def ULevel.ofRaw : RawUniv → ULevel
  | .zero => .zero
  | .succ l => .succ (ofRaw l)
  | .max a b => .max (ofRaw a) (ofRaw b)
  | .imax a b => .imax (ofRaw a) (ofRaw b)
  | .param n => .param n

theorem ULevel.ofRaw_toRaw : ∀ l : ULevel, ULevel.ofRaw l.toRaw = l
  | .zero => rfl
  | .succ l => congrArg ULevel.succ (ofRaw_toRaw l)
  | .max a b => congrArg₂ ULevel.max (ofRaw_toRaw a) (ofRaw_toRaw b)
  | .imax a b => congrArg₂ ULevel.imax (ofRaw_toRaw a) (ofRaw_toRaw b)
  | .param _ => rfl

theorem ULevel.toRaw_ofRaw : ∀ l : RawUniv, (ULevel.ofRaw l).toRaw = l
  | .zero => rfl
  | .succ l => congrArg RawUniv.succ (toRaw_ofRaw l)
  | .max a b => congrArg₂ RawUniv.max (toRaw_ofRaw a) (toRaw_ofRaw b)
  | .imax a b => congrArg₂ RawUniv.imax (toRaw_ofRaw a) (toRaw_ofRaw b)
  | .param _ => rfl

/-- Syntactic universe substitution used as the baseline before `LvlMapEq` in δ-exposure. -/
def ULevel.subst (ps : List Name) (us : List ULevel) : ULevel → ULevel
  | .zero => .zero
  | .succ l => .succ (l.subst ps us)
  | .max a b => .max (a.subst ps us) (b.subst ps us)
  | .imax a b => .imax (a.subst ps us) (b.subst ps us)
  | .param n => match ps.idxOf? n with
    | some i => us[i]?.getD (.param n)
    | none => .param n

/-! ### Open trees parameterized by head type -/

/-- Open tree parameterized by its constant/projection head type `Hd`. -/
inductive OpenTermH (Hd : Type) where
  | bound (i : Nat)
  | free (id : Nat)
  | sort (l : ULevel)
  | const (hd : Hd) (us : List ULevel)
  | app (f a : OpenTermH Hd)
  | lam (dom body : OpenTermH Hd)
  | pi (dom body : OpenTermH Hd)
  | letE (ty val body : OpenTermH Hd)
  | proj (owner : Hd) (idx : Nat) (subject : OpenTermH Hd)
  | natLit (k : Nat)
  | strLit (s : String)
  deriving DecidableEq, Repr

abbrev OpenBinderH (Hd : Type) := Nat × OpenTermH Hd
abbrev OpenTerm := OpenTermH SessionHead
abbrev OpenBinderT := OpenBinderH SessionHead

def OpenTermH.mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) : OpenTermH Hd₁ → OpenTermH Hd₂
  | .bound i => .bound i
  | .free x => .free x
  | .sort l => .sort l
  | .const hd us => .const (f hd) us
  | .app fn a => .app (fn.mapHead f) (a.mapHead f)
  | .lam t b => .lam (t.mapHead f) (b.mapHead f)
  | .pi t b => .pi (t.mapHead f) (b.mapHead f)
  | .letE t v b => .letE (t.mapHead f) (v.mapHead f) (b.mapHead f)
  | .proj o i s => .proj (f o) i (s.mapHead f)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def Term.toOpen : Term → OpenTerm
  | .bound i => .bound i
  | .free i => .free i
  | .sort l => .sort l
  | .const n us => .const (.name n) us
  | .app f a => .app f.toOpen a.toOpen
  | .lam d b => .lam d.toOpen b.toOpen
  | .pi d b => .pi d.toOpen b.toOpen
  | .letE t v b => .letE t.toOpen v.toOpen b.toOpen
  | .proj o i s => .proj (.name o) i s.toOpen
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def OpenTerm.toClosedDExpr : OpenTerm → Option (DExpr SessionHead)
  | .bound i => some (.bound i)
  | .free _ => none
  | .sort l => some (.sort l.toRaw)
  | .const hd us => some (.const hd (us.map ULevel.toRaw))
  | .app f a => return .app (← toClosedDExpr f) (← toClosedDExpr a)
  | .lam d b => return .lam (← toClosedDExpr d) (← toClosedDExpr b)
  | .pi d b => return .pi (← toClosedDExpr d) (← toClosedDExpr b)
  | .letE t v b => return .letE (← toClosedDExpr t) (← toClosedDExpr v) (← toClosedDExpr b)
  | .proj o i s => return .proj o i (← toClosedDExpr s)
  | .natLit k => some (.natLit k)
  | .strLit s => some (.strLit s)

def OpenTerm.ofDExpr : DExpr SessionHead → OpenTerm
  | .bound i => .bound i
  | .sort u => .sort (ULevel.ofRaw u)
  | .const hd us => .const hd (us.map ULevel.ofRaw)
  | .app f a => .app (ofDExpr f) (ofDExpr a)
  | .lam d b => .lam (ofDExpr d) (ofDExpr b)
  | .pi d b => .pi (ofDExpr d) (ofDExpr b)
  | .letE t v b => .letE (ofDExpr t) (ofDExpr v) (ofDExpr b)
  | .proj o i s => .proj o i (ofDExpr s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

section OpenTermOps
variable {Hd : Type}

def OpenTermH.spine : OpenTermH Hd → OpenTermH Hd × List (OpenTermH Hd)
  | .app f a => let (h, xs) := f.spine; (h, xs ++ [a])
  | e => (e, [])

def OpenTermH.apps (f : OpenTermH Hd) (xs : List (OpenTermH Hd)) : OpenTermH Hd :=
  xs.foldl .app f

def OpenTermH.vars (bs : List (OpenBinderH Hd)) : List (OpenTermH Hd) :=
  bs.map fun b => .free b.1

def OpenTermH.mapVars (onBound : Nat → Nat → OpenTermH Hd)
    (onFree : Nat → Nat → OpenTermH Hd) : Nat → OpenTermH Hd → OpenTermH Hd
  | d, .bound i => onBound d i
  | d, .free x => onFree d x
  | _, .sort l => .sort l
  | _, .const hd us => .const hd us
  | d, .app f a => .app (mapVars onBound onFree d f) (mapVars onBound onFree d a)
  | d, .lam t b => .lam (mapVars onBound onFree d t) (mapVars onBound onFree (d + 1) b)
  | d, .pi t b => .pi (mapVars onBound onFree d t) (mapVars onBound onFree (d + 1) b)
  | d, .letE t v b =>
      .letE (mapVars onBound onFree d t) (mapVars onBound onFree d v) (mapVars onBound onFree (d + 1) b)
  | d, .proj o i s => .proj o i (mapVars onBound onFree d s)
  | _, .natLit k => .natLit k
  | _, .strLit s => .strLit s

def OpenTermH.shift (v : OpenTermH Hd) (n : Nat) : OpenTermH Hd :=
  v.mapVars (fun d i => .bound (if i < d then i else i + n)) (fun _ x => .free x) 0

def OpenTermH.substOne (body v : OpenTermH Hd) (depth : Nat) : OpenTermH Hd :=
  body.mapVars
    (fun d i => if i < d then .bound i else if i = d then v.shift d else .bound (i - 1))
    (fun _ x => .free x) depth

def OpenTermH.abstractOne (x : Nat) (body : OpenTermH Hd) : OpenTermH Hd :=
  body.mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) 0

def OpenTermH.bindRaw (isLam : Bool) (xs : List (OpenBinderH Hd)) (body : OpenTermH Hd) :
    OpenTermH Hd :=
  xs.foldr (fun b e => if isLam then .lam b.2 (e.abstractOne b.1) else .pi b.2 (e.abstractOne b.1)) body

def OpenTermH.openPis : OpenTermH Hd → List (OpenTermH Hd) → Option (OpenTermH Hd)
  | t, [] => some t
  | .pi _ body, v :: vs => (body.substOne v 0).openPis vs
  | _, _ :: _ => none

/-- Replace the loose bound index `xs.length - 1 - i` above the binders by the local `xs[i]`. -/
def OpenTermH.openAt (xs : List Nat) (t : OpenTermH Hd) : OpenTermH Hd :=
  t.mapVars
    (fun d i =>
      if h : d ≤ i ∧ i - d < xs.length then
        .free (xs[xs.length - 1 - (i - d)]'(by omega))
      else .bound i)
    (fun _ x => .free x) 0

def OpenTermH.substLevels (ps : List Name) (us : List ULevel) : OpenTermH Hd → OpenTermH Hd
  | .bound i => .bound i
  | .free x => .free x
  | .sort l => .sort (l.subst ps us)
  | .const hd ls => .const hd (ls.map (ULevel.subst ps us))
  | .app f a => .app (substLevels ps us f) (substLevels ps us a)
  | .lam t b => .lam (substLevels ps us t) (substLevels ps us b)
  | .pi t b => .pi (substLevels ps us t) (substLevels ps us b)
  | .letE t v b => .letE (substLevels ps us t) (substLevels ps us v) (substLevels ps us b)
  | .proj o i s => .proj o i (substLevels ps us s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def OpenTermH.freeIn (x : Nat) : OpenTermH Hd → Bool
  | .free y => y == x
  | .app f a => f.freeIn x || a.freeIn x
  | .lam t b | .pi t b => t.freeIn x || b.freeIn x
  | .letE t v b => t.freeIn x || v.freeIn x || b.freeIn x
  | .proj _ _ s => s.freeIn x
  | _ => false

/-- Bound-variable closure at depth `d` on open trees: every `.bound i` under `d` enclosing
binders satisfies `i < d`. Locally closed terms (`open_pis` outputs) satisfy `ClosedAt 0`. -/
def OpenTermH.ClosedAt : Nat → OpenTermH Hd → Prop
  | d, .bound i => i < d
  | _, .free _ | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => True
  | d, .app f a => f.ClosedAt d ∧ a.ClosedAt d
  | d, .lam t b | d, .pi t b => t.ClosedAt d ∧ b.ClosedAt (d + 1)
  | d, .letE t v b => t.ClosedAt d ∧ v.ClosedAt d ∧ b.ClosedAt (d + 1)
  | d, .proj _ _ s => s.ClosedAt d

/-- Structural tree equality up to semantic `ULevel.eval` equality. -/
inductive OpenTermH.LvlMapEq : OpenTermH Hd → OpenTermH Hd → Prop where
  | bound {i} : LvlMapEq (.bound i) (.bound i)
  | free {x} : LvlMapEq (.free x) (.free x)
  | sort {l l'} : (∀ φ, l.eval φ = l'.eval φ) → LvlMapEq (.sort l) (.sort l')
  | const {hd ls ls'} : List.Forall₂ (fun l l' => ∀ φ, l.eval φ = l'.eval φ) ls ls' →
      LvlMapEq (.const hd ls) (.const hd ls')
  | app {f a f' a'} : LvlMapEq f f' → LvlMapEq a a' → LvlMapEq (.app f a) (.app f' a')
  | lam {t b t' b'} : LvlMapEq t t' → LvlMapEq b b' → LvlMapEq (.lam t b) (.lam t' b')
  | pi {t b t' b'} : LvlMapEq t t' → LvlMapEq b b' → LvlMapEq (.pi t b) (.pi t' b')
  | letE {t v b t' v' b'} : LvlMapEq t t' → LvlMapEq v v' → LvlMapEq b b' →
      LvlMapEq (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : LvlMapEq s s' → LvlMapEq (.proj o i s) (.proj o i s')
  | natLit {k} : LvlMapEq (.natLit k) (.natLit k)
  | strLit {s} : LvlMapEq (.strLit s) (.strLit s)

end OpenTermOps

def OpenTerm.mentions (active : List SessionHead) : OpenTerm → Bool
  | .const hd _ => active.contains hd
  | .proj o _ s => active.contains o || OpenTerm.mentions active s
  | .natLit _ => natLiteralNames.any fun n => active.contains (.name n)
  | .strLit _ => stringLiteralNames.any fun n => active.contains (.name n)
  | .app f a => OpenTerm.mentions active f || OpenTerm.mentions active a
  | .lam t b | .pi t b => OpenTerm.mentions active t || OpenTerm.mentions active b
  | .letE t v b => OpenTerm.mentions active t || OpenTerm.mentions active v || OpenTerm.mentions active b
  | _ => false

/-- One-step outer annotation gadget strip parameterized by the active unary/binary gadget names. -/
def OpenTerm.gadgetArg (unary binary : List Name) (e : OpenTerm) : Option OpenTerm :=
  match e.spine with
  | (.const (.name n) _, a :: []) => if unary.contains n then some a else none
  | (.const (.name n) _, a :: _ :: []) => if binary.contains n then some a else none
  | _ => none

inductive UnannotatesT (unary binary : List Name) : OpenTerm → OpenTerm → Prop where
  | done {x} : OpenTerm.gadgetArg unary binary x = none → UnannotatesT unary binary x x
  | strip {x y z} : OpenTerm.gadgetArg unary binary x = some y →
      UnannotatesT unary binary y z → UnannotatesT unary binary x z

/-- Recursive/ordinary field exit over `p` primary and `r` auxiliary members. -/
inductive FieldExitT (p r : Nat) where
  | ordinary
  | recursive (target : Fin p ⊕ Fin r) (indices : List OpenTerm)
  deriving DecidableEq

/-- The nested-discovery registry, reusing `SessionTheory.DiscoverRun` directly. -/
abbrev Registry := List (AuxEntryAt SessionHead Name)

abbrev memberCountT (b : BlockDecl) (reg : Registry) : Nat :=
  b.types.length + reg.length

abbrev ctorsOfT (outss : List (List (DExpr SessionHead))) (j : Nat) : Nat :=
  (outss[j]?.getD []).length

/-! ### Generator heads, structures, and `BlockSyn` -/

/-- Heads used inside `GenerateViewsT` before `RestoreViewsT` eliminates private heads. -/
inductive GenHead where
  | name (n : Name)
  | privFam (a : Nat)
  | privCtor (a c : Nat)
  | privRec (a : Nat)
  deriving DecidableEq, Repr

def SessionHead.toGen : SessionHead → GenHead
  | .name n => .name n
  | .priv a => .privFam a

abbrev GenTerm := OpenTermH GenHead
def OpenTerm.toGen (t : OpenTerm) : GenTerm := t.mapHead SessionHead.toGen
def OpenBinderT.toGen (x : OpenBinderT) : OpenBinderH GenHead := (x.1, OpenTerm.toGen x.2)

/-- `some` exactly when every head is `.name _`. -/
def GenTerm.toTerm? : GenTerm → Option Term
  | .bound i => some (.bound i)
  | .free x => some (.free x)
  | .sort l => some (.sort l)
  | .const (.name n) us => some (.const n us)
  | .const _ _ => none
  | .app f a => return .app (← toTerm? f) (← toTerm? a)
  | .lam d b => return .lam (← toTerm? d) (← toTerm? b)
  | .pi d b => return .pi (← toTerm? d) (← toTerm? b)
  | .letE t v b => return .letE (← toTerm? t) (← toTerm? v) (← toTerm? b)
  | .proj (.name o) i s => return .proj o i (← toTerm? s)
  | .proj _ _ _ => none
  | .natLit k => some (.natLit k)
  | .strLit s => some (.strLit s)

structure GenIHT (k nf : Nat) where
  field : Fin nf
  target : Fin k
  args : List (OpenBinderH GenHead)
  indices : List (OpenTermH GenHead)
  ihId : Nat

structure GenCtorT (k : Nat) where
  name : GenHead
  fields : List (OpenBinderH GenHead)
  resultIndices : List (OpenTermH GenHead)
  ihs : List (GenIHT k fields.length)
  minorId : Nat

structure GenSortT (k : Nat) where
  family : GenHead
  recName : GenHead
  indices : List (OpenBinderH GenHead)
  majorId : Nat
  motiveId : Nat
  ctors : List (GenCtorT k)

structure GeneratedMemberT where
  name : Name
  universes : List Name
  type : Term
  owner : Name
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List Rule
  deriving DecidableEq, Repr

abbrev GeneratedPackageT := List GeneratedMemberT

/-- One generated recursor before restoration. -/
structure GeneratedMemberG where
  name : GenHead
  universes : List Name
  type : GenTerm
  owner : GenHead
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List (GenHead × Nat × GenTerm)

def GeneratedMemberG.toMemberT? (m : GeneratedMemberG) : Option GeneratedMemberT := do
  let .name nm := m.name | none
  let .name ow := m.owner | none
  let ty ← m.type.toTerm?
  let rules ← m.rules.mapM fun (hd, nf, rhs) => do
    let .name cn := hd | none
    let rhs' ← rhs.toTerm?
    pure ⟨cn, nf, rhs'⟩
  pure ⟨nm, m.universes, ty, ow, m.nparams, m.nindices, m.nmotives, m.nminors, m.k, rules⟩

/-- Pure syntactic data of a checked safe inductive block (zero row lookups). -/
structure BlockSyn (b : BlockDecl) : Type where
  universes : List Name
  onlyProp : Bool
  recUniverses : List Name
  elim : ULevel
  kFlag : Bool
  recursive : Bool
  reflexive : Bool
  resultLevel : ULevel
  indexLevels : List ULevel
  unaryGadgets : List Name
  binaryGadgets : List Name
  containers : List (Name × ContainerAt SessionHead Name)
  seeds : List (List (DExpr SessionHead))
  registry : Registry
  outss : List (List (DExpr SessionHead))
  arity : Nat → Nat
  former : Fin (memberCountT b registry) → OpenTerm
  pubRoot : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → Term
  expandedRoot : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → OpenTerm
  P : List OpenBinderT
  pubParams : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → List OpenBinderT
  pubFields : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → List OpenBinderT
  pubRet : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → OpenTerm
  ctorParams : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → List OpenBinderT
  fields : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → List OpenBinderT
  unannotated : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → List OpenTerm
  ret : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → OpenTerm
  exits : (j : Fin (memberCountT b registry)) → (c : Fin (ctorsOfT outss j.val)) →
    Fin (fields j c).length → FieldExitT b.types.length registry.length
  args : (j : Fin (memberCountT b registry)) → (c : Fin (ctorsOfT outss j.val)) →
    Fin (fields j c).length → List OpenBinderT
  tails : (j : Fin (memberCountT b registry)) → (c : Fin (ctorsOfT outss j.val)) →
    Fin (fields j c).length → OpenTerm
  genP : List (OpenBinderH GenHead)
  genSorts : Fin (memberCountT b registry) → GenSortT (memberCountT b registry)
  restored : GeneratedPackageT

def BlockSyn.containerFn {b : BlockDecl} (syn : BlockSyn b) :
    SessionHead → Option (ContainerAt SessionHead Name)
  | .name n => (syn.containers.find? (·.1 == n)).map Prod.snd
  | .priv _ => none

/-- The list of row names installed by a safe inductive block in layout order:
formers, constructors in family-major order, primary recursors, auxiliary recursors. -/
def blockRowNames (b : BlockDecl) (syn : BlockSyn b) : List Name :=
  let formers := List.ofFn fun s : Fin b.types.length => (b.types[s]).sig.name
  let ctors := (List.finRange b.types.length).flatMap fun s =>
    List.ofFn fun c : Fin ((b.types[s]).ctors.length) => ((b.types[s]).ctors[c]).sig.name
  let primRecs := List.ofFn fun s : Fin b.types.length => Lean.Name.str (b.types[s]).sig.name "rec"
  let auxRecs := match b.types[0]? with
    | some t0 => List.ofFn fun a : Fin syn.registry.length => Lean.Name.str t0.sig.name s!"rec_{a.val + 1}"
    | none => []
  formers ++ ctors ++ primRecs ++ auxRecs

/-! ### Structural renamings for `BlockSyn` -/

def SessionHead.rename (ν : Renaming) : SessionHead → SessionHead
  | .name n => .name (ν.f n)
  | .priv a => .priv a

def GenHead.rename (ν : Renaming) : GenHead → GenHead
  | .name n => .name (ν.f n)
  | .privFam a => .privFam a
  | .privCtor a c => .privCtor a c
  | .privRec a => .privRec a

def DExpr.mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) : DExpr Hd₁ → DExpr Hd₂
  | .bound i => .bound i
  | .sort u => .sort u
  | .const hd us => .const (f hd) us
  | .app fn a => .app (mapHead f fn) (mapHead f a)
  | .lam t b => .lam (mapHead f t) (mapHead f b)
  | .pi t b => .pi (mapHead f t) (mapHead f b)
  | .letE t v b => .letE (mapHead f t) (mapHead f v) (mapHead f b)
  | .proj o i s => .proj (f o) i (mapHead f s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

def DExpr.rename (ν : Renaming) : DExpr SessionHead → DExpr SessionHead :=
  DExpr.mapHead (SessionHead.rename ν)

def ContainerAt.rename (ν : Renaming) (ci : ContainerAt SessionHead Name) :
    ContainerAt SessionHead Name where
  occ := ν.f ci.occ
  sortIdx := ci.sortIdx
  nsorts := ci.nsorts
  nlevels := ci.nlevels
  nparams := ci.nparams
  siblingOccs := ci.siblingOccs.map ν.f
  levelParams := ci.levelParams
  siblingCtors := ci.siblingCtors.map (·.map (DExpr.rename ν))

def AuxKeyAt.rename (ν : Renaming) (k : AuxKeyAt SessionHead Name) : AuxKeyAt SessionHead Name where
  containerOcc := ν.f k.containerOcc
  containerSort := k.containerSort
  rawLevels := k.rawLevels
  abstractedParams := k.abstractedParams.map (DExpr.rename ν)

def AuxEntryAt.rename (ν : Renaming) (e : AuxEntryAt SessionHead Name) : AuxEntryAt SessionHead Name where
  key := AuxKeyAt.rename ν e.key
  specializedCtorBodies := e.specializedCtorBodies.map (DExpr.rename ν)

def Registry.rename (ν : Renaming) (reg : Registry) : Registry :=
  reg.map (AuxEntryAt.rename ν)

def OpenTerm.rename (ν : Renaming) : OpenTerm → OpenTerm :=
  OpenTermH.mapHead (SessionHead.rename ν)

def OpenBinderT.rename (ν : Renaming) (b : OpenBinderT) : OpenBinderT :=
  (b.1, OpenTerm.rename ν b.2)

def GenTerm.rename (ν : Renaming) : GenTerm → GenTerm :=
  OpenTermH.mapHead (GenHead.rename ν)

def OpenBinderG.rename (ν : Renaming) (b : OpenBinderH GenHead) : OpenBinderH GenHead :=
  (b.1, GenTerm.rename ν b.2)

def FieldExitT.rename {p r : Nat} (ν : Renaming) : FieldExitT p r → FieldExitT p r
  | .ordinary => .ordinary
  | .recursive t idx => .recursive t (idx.map (OpenTerm.rename ν))

def GenIHT.rename {k nf : Nat} (ν : Renaming) (ih : GenIHT k nf) : GenIHT k nf where
  field := ih.field
  target := ih.target
  args := ih.args.map (OpenBinderG.rename ν)
  indices := ih.indices.map (GenTerm.rename ν)
  ihId := ih.ihId

def GenCtorT.rename {k : Nat} (ν : Renaming) (gc : GenCtorT k) : GenCtorT k where
  name := gc.name.rename ν
  fields := gc.fields.map (OpenBinderG.rename ν)
  resultIndices := gc.resultIndices.map (GenTerm.rename ν)
  ihs := gc.ihs.map fun ih =>
    { field := ih.field.cast (by simp)
      target := ih.target
      args := ih.args.map (OpenBinderG.rename ν)
      indices := ih.indices.map (GenTerm.rename ν)
      ihId := ih.ihId }
  minorId := gc.minorId

def GenSortT.rename {k : Nat} (ν : Renaming) (gs : GenSortT k) : GenSortT k where
  family := gs.family.rename ν
  recName := gs.recName.rename ν
  indices := gs.indices.map (OpenBinderG.rename ν)
  majorId := gs.majorId
  motiveId := gs.motiveId
  ctors := gs.ctors.map (GenCtorT.rename ν)

def GeneratedMemberT.rename (ν : Renaming) (m : GeneratedMemberT) : GeneratedMemberT where
  name := ν.f m.name
  universes := m.universes
  type := m.type.rename ν
  owner := ν.f m.owner
  nparams := m.nparams
  nindices := m.nindices
  nmotives := m.nmotives
  nminors := m.nminors
  k := m.k
  rules := m.rules.map (·.rename ν)

theorem ctorsOfT_map (outss : List (List (DExpr SessionHead))) (f : DExpr SessionHead → DExpr SessionHead) (j : Nat) :
    ctorsOfT (outss.map (·.map f)) j = ctorsOfT outss j := by
  unfold ctorsOfT
  by_cases hj : j < outss.length
  · simp [hj]
  · simp [Nat.le_of_not_lt hj]

def BlockSyn.rename {b : BlockDecl} (ν : Renaming) (syn : BlockSyn b) : BlockSyn (b.rename ν) :=
  let reg' := Registry.rename ν syn.registry
  let outss' := syn.outss.map (·.map (DExpr.rename ν))
  have hm : memberCountT (b.rename ν) reg' = memberCountT b syn.registry := by
    simp [memberCountT, BlockDecl.rename, reg', Registry.rename]
  have hc : ∀ j, ctorsOfT outss' j = ctorsOfT syn.outss j := ctorsOfT_map syn.outss (DExpr.rename ν)
  have hp : (b.rename ν).types.length = b.types.length := by simp [BlockDecl.rename]
  have hr : reg'.length = syn.registry.length := by simp [reg', Registry.rename]
  have hct : ∀ s : Fin (b.rename ν).types.length,
      ((b.rename ν).types[s]).ctors.length = (b.types[s.cast hp]).ctors.length := fun s => by
    change ((b.types.map (IndDecl.rename ν))[s.val]'(by simpa [BlockDecl.rename] using s.isLt)).ctors.length =
      (b.types[s.val]'(by simpa [BlockDecl.rename] using s.isLt)).ctors.length
    simp [IndDecl.rename]
  { universes := syn.universes
    onlyProp := syn.onlyProp
    recUniverses := syn.recUniverses
    elim := syn.elim
    kFlag := syn.kFlag
    recursive := syn.recursive
    reflexive := syn.reflexive
    resultLevel := syn.resultLevel
    indexLevels := syn.indexLevels
    unaryGadgets := syn.unaryGadgets.map ν.f
    binaryGadgets := syn.binaryGadgets.map ν.f
    containers := syn.containers.map fun (n, ci) => (ν.f n, ContainerAt.rename ν ci)
    seeds := syn.seeds.map (·.map (DExpr.rename ν))
    registry := reg'
    outss := outss'
    arity := syn.arity
    former := fun j => OpenTerm.rename ν (syn.former (j.cast hm))
    pubRoot := fun s c =>
      (syn.pubRoot (s.cast hp) (c.cast (hct s))).rename ν
    expandedRoot := fun j c =>
      OpenTerm.rename ν (syn.expandedRoot (j.cast hm) (c.cast (hc j.val)))
    P := syn.P.map (OpenBinderT.rename ν)
    pubParams := fun s c =>
      (syn.pubParams (s.cast hp) (c.cast (hct s))).map (OpenBinderT.rename ν)
    pubFields := fun s c =>
      (syn.pubFields (s.cast hp) (c.cast (hct s))).map (OpenBinderT.rename ν)
    pubRet := fun s c =>
      OpenTerm.rename ν (syn.pubRet (s.cast hp) (c.cast (hct s)))
    ctorParams := fun j c =>
      (syn.ctorParams (j.cast hm) (c.cast (hc j.val))).map (OpenBinderT.rename ν)
    fields := fun j c =>
      (syn.fields (j.cast hm) (c.cast (hc j.val))).map (OpenBinderT.rename ν)
    unannotated := fun j c =>
      (syn.unannotated (j.cast hm) (c.cast (hc j.val))).map (OpenTerm.rename ν)
    ret := fun j c =>
      OpenTerm.rename ν (syn.ret (j.cast hm) (c.cast (hc j.val)))
    exits := fun j c g =>
      let e := (syn.exits (j.cast hm) (c.cast (hc j.val)) (g.cast (by simp))).rename ν
      match e with
      | .ordinary => .ordinary
      | .recursive (.inl s) idx => .recursive (.inl (s.cast hp.symm)) idx
      | .recursive (.inr a) idx => .recursive (.inr (a.cast hr.symm)) idx
    args := fun j c g =>
      (syn.args (j.cast hm) (c.cast (hc j.val)) (g.cast (by simp))).map (OpenBinderT.rename ν)
    tails := fun j c g =>
      OpenTerm.rename ν (syn.tails (j.cast hm) (c.cast (hc j.val)) (g.cast (by simp)))
    genP := syn.genP.map (OpenBinderG.rename ν)
    genSorts := fun j =>
      let gs := (syn.genSorts (j.cast hm)).rename ν
      { family := gs.family
        recName := gs.recName
        indices := gs.indices
        majorId := gs.majorId
        motiveId := gs.motiveId
        ctors := gs.ctors.map fun gc =>
          { name := gc.name
            fields := gc.fields
            resultIndices := gc.resultIndices
            ihs := gc.ihs.map fun ih =>
              { field := ih.field
                target := ih.target.cast hm.symm
                args := ih.args
                indices := ih.indices
                ihId := ih.ihId }
            minorId := gc.minorId } }
    restored := syn.restored.map (GeneratedMemberT.rename ν) }

end Model
