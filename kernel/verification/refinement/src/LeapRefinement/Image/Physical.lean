module

public import LeapRefinement.Image.Catalogue

/-!
# The physical clause over catalogue descriptions

`PhysicalAt` with its catalogue clauses read through `CatalogueEqAt` and `CatalogueSubAt`. An input
holding a mapped base at an event (`baseAt`) has the mapped description: its base, with the entries
its journal installed since the acquisition as ordered local updates; every other input has the
materialized list. With no mapped base anywhere this is exactly the signed `PhysicalAt`
(`physicalAtImage_of_noMappedBase_iff`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Leap.EndStatement

/-- The mapped base an input holds at an event, if any. -/
abbrev BaseAt := Nat → Leap.Statement.InputId → Option (ByteArray × Directory)

/-- The catalogue description of an input whose journal lists `entries`. -/
def descOf : Option (ByteArray × Directory) → List InstalledEntry → CatalogueDesc
  | none, entries => .materialized entries
  | some (b, d), entries => .mapped b d (entries.map fun e => .put e.key e.decl)

/-- `PhysicalAt` with catalogue descriptions. -/
noncomputable def PhysicalAtImage (p : RustPrefix) (baseAt : BaseAt) : Obs → Prop
  | .currentState idx iid H _ failed arenas installedKeys =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      inp.transaction_failed = failed ∧
      arenas = captureArenas inp ∧
      (if failed then CatalogueSubAt inp (descOf (baseAt idx iid) (cutInstalledEntries H))
       else CatalogueEqAt inp (descOf (baseAt idx iid) installedKeys))
  | .savedFrame idx iid fr =>
    ∃ ev inp saveEv saveInp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      fr.ownerId ∈ ev.post.activeOwnerIds iid ∧
      fr.eventIdx ≤ idx ∧
      p[fr.eventIdx]? = some saveEv ∧
      saveEv.post.inputs iid = some saveInp ∧
      (saveEv.post.activeOwnerIds iid).head? = some fr.ownerId ∧
      saveEv.post.tokenOwnerIds fr.tokenId = some fr.ownerId ∧
      drained saveInp ∧
      fr.capturedArenas = captureArenas saveInp ∧
      CatalogueEqAt saveInp (descOf (baseAt fr.eventIdx iid) fr.capturedEntries)
  | .settledState idx iid H arenas =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      drained inp ∧
      arenas = captureArenas inp ∧
      CatalogueEqAt inp (descOf (baseAt idx iid) (cutInstalledEntries H))
  | .retainedPrefix idx iid H arenas =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      arenas = captureArenas inp ∧
      CatalogueSubAt inp (descOf (baseAt idx iid) (cutInstalledEntries H))
  | .queryObs idx iid H _ _ _ _ _ _ preArenas postArenas =>
    ∃ ev preInp postInp,
      p[idx]? = some ev ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some postInp ∧
      drained postInp ∧
      CatalogueEqAt postInp (descOf (baseAt idx iid) (cutInstalledEntries H)) ∧
      preArenas = captureArenas preInp ∧
      postArenas = captureArenas postInp ∧
      (∀ i n, preArenas.nodes i = some n → postArenas.nodes i = some n) ∧
      (∀ i u, preArenas.levels i = some u → postArenas.levels i = some u) ∧
      (∀ i k, preArenas.keys i = some k → postArenas.keys i = some k)
  | o => PhysicalAt p o

/-- A history with no mapped base has exactly its signed physical proposition. -/
theorem physicalAtImage_of_noMappedBase_iff (p : RustPrefix) (baseAt : BaseAt)
    (h : ∀ i iid, baseAt i iid = none) (o : Obs) :
    PhysicalAtImage p baseAt o ↔ PhysicalAt p o := by
  cases o <;> simp only [PhysicalAtImage, PhysicalAt, h, descOf, CatalogueEqAt, CatalogueSubAt]

end Leap.Image
