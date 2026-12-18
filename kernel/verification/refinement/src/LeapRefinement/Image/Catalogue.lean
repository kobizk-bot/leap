module

public import LeapRefinement.Image.Lookup
public import LeapRefinement.EndStatement.Statement

/-!
# The catalogue of an input over a base and an overlay

A catalogue description is either
the materialized list of installed entries (every session and module history) or an acquired
mapped base with its ordered local updates. The mapped base's declaration lookup is the
independent evaluator of `Lookup.lean`, read as kernel declarations; local updates are composed by
the most recent retained update per key. `CatalogueEqAt` and `CatalogueSubAt` replace
`PhysicalCatalogueEq` and `PhysicalCatalogueSub`, which they are on a materialized description.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Leap.EndStatement Leap.SessionTheory

/-- The outcome class of an extracted lookup: a value, absence, or any non-`ok` result. -/
noncomputable def observe {α : Type} (r : Result (Option α)) : Readback α :=
  match r.match with
  | .ok (some v) => .present v
  | .ok none => .absent
  | _ => .nonreturn

/-- A local update of an overlay. -/
inductive Update (α : Type) where
  | put (key : U32) (row : α)
  | erase (key : U32)

/-- The value at `k` after the updates `changes` over `base`: the latest update at `k` wins. -/
def evalOverlay {α : Type} (base : U32 → Readback α) (changes : List (Update α)) (k : U32) :
    Readback α :=
  changes.foldl (fun old change => match change with
    | .put k' row => if k' = k then .present row else old
    | .erase k' => if k' = k then .absent else old) (base k)

/-- Each update sits at its own address: a put at its row's declaration key, an erase at a key
present just before it. -/
def ValidOverlay (base : U32 → Readback Kernel.env.Decl) :
    List (Update Kernel.env.Decl) → List (Update Kernel.env.Decl) → Prop
  | _, List.nil => True
  | pre, .put k row :: rest => row.«name» = k ∧ ValidOverlay base (pre ++ [.put k row]) rest
  | pre, .erase k :: rest =>
    (∃ d, evalOverlay base pre k = .present d) ∧ ValidOverlay base (pre ++ [.erase k]) rest

def validOverlayAddresses (base : U32 → Readback Kernel.env.Decl)
    (overlay : List (Update Kernel.env.Decl)) : Prop :=
  ValidOverlay base List.nil overlay

/-! ### Decoded rows as kernel declarations -/

def u32? (n : Nat) : Option U32 :=
  if h : n < 2 ^ 32 then some (UScalar.ofNatCore (ty := .U32) n (by simpa using h)) else none

def usize? (n : Nat) : Option Usize :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then some (UScalar.ofNatCore (ty := .Usize) n h) else none

def u128? (n : Nat) : Option U128 :=
  if h : n < 2 ^ 128 then some (UScalar.ofNatCore (ty := .U128) n (by simpa using h)) else none

def vec? {α : Type} (xs : List α) : Option (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then some (alloc.vec.Vec.from xs h) else none

def u32Vec? (xs : List Nat) : Option (alloc.vec.Vec U32) := do vec? (← xs.mapM u32?)

def hintsK : Metalean.Export.Hints → Option Kernel.env.Hints
  | .opaque => some .Opaque
  | .abbrev => some .Abbrev
  | .regular h => (u32? h).map .Regular

def kindK : KindView Nat → Option Kernel.env.Kind
  | .axiomRow => some .Axiom
  | .definition v h => do pure (.Definition (← u32? v) (← hintsK h))
  | .opaqueRow => some .Opaque
  | .former np ni ctors rec refl nst all res idx => do
    pure (.Inductive (← usize? np) (← usize? ni) (← u32Vec? ctors) rec refl (← usize? nst)
      (← u32Vec? all) (← u32? res) (← u32? idx))
  | .ctor p np nf => do pure (.Constructor (← u32? p) (← usize? np) (← usize? nf))
  | .recursor np ni nm nmin rules k parent => do
    let rs ← rules.mapM fun r => do
      let c ← u32? r.ctor
      let nf ← usize? r.nfields
      let rhs ← u32? r.rhs
      pure ({ ctor := c, nfields := nf, rhs := rhs } : Kernel.env.Rule)
    pure (.Recursor (← usize? np) (← usize? ni) (← usize? nm) (← usize? nmin) (← vec? rs) k
      (← u32? parent))
  | .quotient tag => some (.Quot tag)

def identityK : IdentityView Nat → Option Kernel.env.Identity
  | .body v th => do pure (.Body (← u32? v) th)
  | .theoremHash f => do pure (.Theorem (← u128? f))
  | .former np ni ctors all nst rec refl uns => do
    pure (.Inductive (← usize? np) (← usize? ni) (← u32Vec? ctors) (← u32Vec? all) (← usize? nst)
      rec refl uns)
  | .ctor p np nf uns => do pure (.Constructor (← u32? p) (← usize? np) (← usize? nf) uns)

/-- A decoded row as the kernel declaration it denotes; `none` when a field exceeds its width. -/
def declK (r : RowView Nat) : Option Kernel.env.Decl := do
  let identity ← match r.identity with
    | none => pure none
    | some i => do pure (some (← identityK i))
  let nm ← u32? r.name
  let params ← u32Vec? r.params
  let ty ← u32? r.ty
  let kind ← kindK r.kind
  pure (Kernel.env.Decl.mk nm params ty kind r.unsafeFlag r.partialFlag identity)

/-- The base declaration lookup of a mapped image, as kernel declarations. -/
def mappedBase (b : ByteArray) (d : Directory) (k : U32) : Readback Kernel.env.Decl :=
  match baseDecl b d k.val with
  | .present row => match declK row with
    | some decl => .present decl
    | none => .nonreturn
  | .absent => .absent
  | .nonreturn => .nonreturn

/-! ### Catalogue descriptions -/

/-- The catalogue of an input: its materialized installed entries, or an acquired mapped base
(the bytes and the accepted directory) with its ordered local updates. -/
inductive CatalogueDesc where
  | materialized (entries : List InstalledEntry)
  | mapped (bytes : ByteArray) (dir : Directory) (overlay : List (Update Kernel.env.Decl))

noncomputable def CatalogueEqAt (inp : Kernel.parse.Input) : CatalogueDesc → Prop
  | .materialized entries => PhysicalCatalogueEq inp entries
  | .mapped bytes dir overlay =>
    validOverlayAddresses (mappedBase bytes dir) overlay ∧ ∀ k,
      observe (lookupDeclInMap inp.env.decls k) = evalOverlay (mappedBase bytes dir) overlay k

noncomputable def CatalogueSubAt (inp : Kernel.parse.Input) : CatalogueDesc → Prop
  | .materialized entries => PhysicalCatalogueSub inp entries
  | .mapped bytes dir overlay =>
    validOverlayAddresses (mappedBase bytes dir) overlay ∧ ∀ k,
      evalOverlay (mappedBase bytes dir) overlay k ≠ .absent →
      observe (lookupDeclInMap inp.env.decls k) = evalOverlay (mappedBase bytes dir) overlay k

/-! ### Total readback -/

theorem observe_present {α : Type} {r : Result (Option α)} {v : α} :
    observe r = .present v ↔ r = .ok (some v) := by
  unfold observe
  constructor
  · intro h
    split at h
    · rename_i hm; cases h; exact Result.match.isOk.mp hm
    · cases h
    · cases h
  · intro h; subst h; simp [Result.match.ok]

theorem observe_absent {α : Type} {r : Result (Option α)} :
    observe r = .absent ↔ r = .ok none := by
  unfold observe
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hm; exact Result.match.isOk.mp hm
    · cases h
  · intro h; subst h; simp [Result.match.ok]

/-- A mapped description whose overlay view is the materialized list `entries` gives back the
signed catalogue equation on `entries`. -/
theorem physicalCatalogueEq_of_mapped {inp : Kernel.parse.Input} {bytes : ByteArray}
    {dir : Directory} {overlay : List (Update Kernel.env.Decl)} {entries : List InstalledEntry}
    (h : CatalogueEqAt inp (.mapped bytes dir overlay))
    (hnd : (entries.map InstalledEntry.key).Nodup)
    (hview : ∀ k d, evalOverlay (mappedBase bytes dir) overlay k = .present d ↔
      ∃ e ∈ entries, e.key = k ∧ e.decl = d) :
    PhysicalCatalogueEq inp entries := by
  obtain ⟨-, hobs⟩ := h
  refine ⟨hnd, fun e he => ?_, fun k d hk => ?_⟩
  · exact observe_present.mp ((hobs e.key).trans ((hview e.key e.decl).mpr ⟨e, he, rfl, rfl⟩))
  · exact (hview k d).mp ((hobs k).symm.trans (observe_present.mpr hk))

end Leap.Image
