module

public import Model.Module.Rename
public import Model.Module.Corresp

/-!
# End-to-end module import soundness: assembling M1 + M2 + M3 + D + D′

Composes M6a's five pillars (`Cone`, `Rename`, `Corresp`, `Section`, `Step`) into the single
certified import theorem `importModule_sound`: given a certified writer `kW` with `KM.Inv kW` and
`SectionOf kW M_W σ`, and a receiver `kR` with `KM.Inv kR`, `RefsInstalled kR.flushed M_R σ`, and
`Realized kR.flushed M_R σ ν_R new_R`, constructs the renaming `φ : Renaming` and imported entries
`new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)` whose per-entry rows equal `new_R`'s
and proves that the resulting `KM` state preserves `KM.Inv` via `KM.inv_importModule`.
-/

@[expose] public section

namespace Model

/-- Rename one writer `MEntry` by `φ` for installation into receiver module `modIdx`. -/
def MEntry.renameForImport (φ : Renaming) (modIdx : ModIdx) (e : MEntry) : MEntry :=
  ⟨⟨e.decl.rename φ, e.rows.map (·.rename φ), true, e.spelled⟩, some modIdx, true⟩

theorem MEntry.wireRows_renameForImport (φ : Renaming) (modIdx : ModIdx) (e : MEntry) :
    (e.renameForImport φ modIdx).wireRows = e.wireRows.map (·.rename φ) :=
  Model.wireRows_rename φ e.decl e.rows

theorem flatMap_wireRows_perm (L : List MEntry) :
    List.Perm (L.flatMap (·.wireRows)) (L.flatMap (·.rows)) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons e es ih => exact e.wireRows_perm.append ih

/-! ### Proof helpers -/

theorem filter_index_canon {α : Type} (q : α → Bool) : ∀ (L : List α) (i : Nat)
    (hi : i < (L.filter q).length),
    ∃ (idx : Nat) (h : idx < L.length), L[idx]'h = (L.filter q)[i]'hi ∧
      (L.take idx).filter q = (L.filter q).take i
  | [], i, hi => by simp at hi
  | x :: L, i, hi => by
    by_cases hx : q x = true
    · have hf : (x :: L).filter q = x :: L.filter q := by simp [hx]
      cases i with
      | zero => exact ⟨0, by simp, by simp [hf], by simp⟩
      | succ i =>
        have hi' : i < (L.filter q).length := by rw [hf] at hi; simpa using hi
        obtain ⟨idx, h, h1, h2⟩ := filter_index_canon q L i hi'
        refine ⟨idx + 1, by simp; omega, ?_, ?_⟩
        · simp only [List.getElem_cons_succ, h1]
          simp [hf]
        · rw [List.take_succ_cons, List.filter_cons_of_pos hx, h2, hf, List.take_succ_cons]
    · have hf : (x :: L).filter q = L.filter q := by simp [hx]
      have hi' : i < (L.filter q).length := by rw [hf] at hi; exact hi
      obtain ⟨idx, h, h1, h2⟩ := filter_index_canon q L i hi'
      refine ⟨idx + 1, by simp; omega, ?_, ?_⟩
      · simp only [List.getElem_cons_succ, h1]
        simp [hf]
      · rw [List.take_succ_cons, List.filter_cons_of_neg hx, h2, hf]

theorem allRows_flushed (k : KM) : allRows k.flushed.toK.entries = allRows k.toK.entries := by
  simp [allRows, KM.toK, KM.flushed, List.flatMap_map]

theorem logical_flushed_append (k : KM) (X : List Entry) :
    logical (k.flushed.toK.entries ++ X) = logical (k.toK.entries ++ X) := by
  rw [logical_append, logical_append]
  congr 1
  simp [logical, KM.toK, KM.flushed, List.flatMap_map]

theorem Realized.of_flushed {k : KM} {M : ModuleArg} {σ : ASection} {ν : Nat → Name}
    {new : List MEntry} (h : Realized k.flushed M σ ν new) : Realized k M σ ν new := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, fun i hi => ?_, h4, h5, h6, h7, h8, fun i e he r hr qk fam eqName hk hne => ?_⟩
  · have := h3 i hi
    unfold FreshName at this ⊢
    rwa [allRows_flushed] at this
  · have := h9 i e he r hr qk fam eqName hk hne
    rwa [logical_flushed_append] at this

/-- `logical` of an entry list depends only on the rows. -/
theorem logical_map_toEntry_eq {L₁ L₂ : List MEntry} (h : L₁.map (·.rows) = L₂.map (·.rows)) :
    logical (L₁.map (·.toEntry)) = logical (L₂.map (·.toEntry)) := by
  have : L₁.flatMap (·.rows) = L₂.flatMap (·.rows) := by
    rw [List.flatMap_def, List.flatMap_def, h]
  simp only [logical, List.flatMap_map]
  exact congrArg _ this

theorem logical_map_toEntry_perm {L₁ L₂ : List MEntry}
    (h : L₁.map (·.wireRows) = L₂.map (·.wireRows)) :
    List.Perm (logical (L₁.map (·.toEntry))) (logical (L₂.map (·.toEntry))) := by
  have hflatW : L₁.flatMap (·.wireRows) = L₂.flatMap (·.wireRows) := by
    rw [List.flatMap_def, List.flatMap_def, h]
  have hflat : List.Perm (L₁.flatMap (·.rows)) (L₂.flatMap (·.rows)) :=
    (flatMap_wireRows_perm L₁).symm.trans (hflatW ▸ flatMap_wireRows_perm L₂)
  unfold logical
  have h1 : (L₁.map (·.toEntry)).flatMap (·.rows) = L₁.flatMap (·.rows) := by
    simp [List.flatMap_map]
  have h2 : (L₂.map (·.toEntry)).flatMap (·.rows) = L₂.flatMap (·.rows) := by
    simp [List.flatMap_map]
  rw [h1, h2]
  exact hflat.filter _

/-! ### List-partitioning and `Realized` transfer helpers -/

/-- Two lists of lists with equal element lengths and equal flattenings are equal.
Proof idea: induction on `ls₁` generalizing `ls₂`; `List.append_inj` using equal head lengths. -/
theorem list_eq_of_flatten_eq_and_lengths_eq {α : Type} :
    ∀ {ls₁ ls₂ : List (List α)},
      ls₁.map List.length = ls₂.map List.length →
      ls₁.flatten = ls₂.flatten →
      ls₁ = ls₂ 
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, hl, hf => by
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [List.flatten_cons] at hf
    obtain ⟨h1, h2⟩ := List.append_inj hf hl.1
    rw [h1, list_eq_of_flatten_eq_and_lengths_eq hl.2 h2]

/-- Each renamed writer entry `new[i]` has the exact same row list as `new_R[i]`.
Proof idea: `SectionOf` gives `σ_M.blocks.map length = ownEntriesW.map (·.rows.length) = new.map (·.rows.length)`;
`Realized` gives `σ_M.blocks.map length = new_R.map (·.rows.length)`; apply
`list_eq_of_flatten_eq_and_lengths_eq` to `hflat : new.flatMap (·.rows) = new_R.flatMap (·.rows)`. -/
theorem import_entry_rows_eq {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection}
    {ν_R : Nat → Name} {new_R : List MEntry} {φ : Renaming}
    (hSec : SectionOf kW M_W σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hflat : ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).map (·.rename φ) =
      new_R.flatMap (·.wireRows)) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    new.map (·.wireRows) = new_R.map (·.wireRows) := by
  intro ownEntriesW new
  have hnew : new.map (·.wireRows) = ownEntriesW.map fun e => e.wireRows.map (·.rename φ) := by
    simp [new, MEntry.wireRows_renameForImport, Function.comp_def]
  rw [hnew]
  refine list_eq_of_flatten_eq_and_lengths_eq ?_ ?_
  · rw [List.map_map, List.map_map]
    have h1 := hSec.2.2.2.1
    have h2 := hReal.2.2.2.2.2.2.1
    simp only [Function.comp_def, List.length_map, MEntry.wireRows_length]
    exact h1.symm.trans h2
  · rw [← List.flatMap_def, ← List.flatMap_def]
    rw [← hflat, List.map_flatMap]

/-- The writer certificate transfers the duplicate-check identities to the imported entries.
The section's reference bounds include identity-only operands. -/
theorem import_identities_agree {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ : ASection} {ν : Nat → Name} {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ) (hRefs : RefsInstalled kR M_R σ)
    (hφ : ∀ p ∈ correspPairs kW kR M_W σ ν, φ.f p.1 = p.2) :
    σ.IdentitiesAgree ν (depRowOf kR σ)
      ((kW.entries.filter (·.owner == some M_W.index)).map (MEntry.renameForImport φ M_R.index)) := by
  have own i hi := hφ _ (mem_correspPairs_own (kR := kR) hSec (i := i) hi)
  refine hSec.identities_agree.rename φ (fun _ => rfl) own
    (fun i used => own i (hSec.2.1.1 i used)) ?_
  refine deps_transport hW hR hCertW hCertR hSec.1 hRefs φ hφ hSec.2.1 ?_
  refine closure_ref_mem hW (seeds := M_W.imports.map Prod.fst) (fun x hx => hx) (fun p hp => ?_)
  obtain ⟨idx, art, h1, h2, h3, _⟩ := hSec.1.2.2.2.2.2 p hp
  exact ⟨idx, art, h1, h2, h3⟩

/-- `Realized` transfers from `new_R` to `new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)`
because every entry of `new` has the same `rows` as `new_R` and satisfies
`checked = true ∧ owner = some M_R.index ∧ imported = true`.
Proof idea: use `import_entry_rows_eq`; every clause of `Realized` depends on `new` only via
`new.map (·.rows)` and the three metadata fields of `MEntry.renameForImport`. -/
theorem import_realized_transfer {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection}
    {ν_R : Nat → Name} {new_R : List MEntry} {φ : Renaming}
    (hSec : SectionOf kW M_W σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hflat : ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).map (·.rename φ) =
      new_R.flatMap (·.wireRows)) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    Realized kR.flushed M_R σ_M ν_R new := by
  intro ownEntriesW new
  have hrows : new.map (·.wireRows) = new_R.map (·.wireRows) := import_entry_rows_eq hSec hReal hflat
  have hflat' : new.flatMap (·.wireRows) = new_R.flatMap (·.wireRows) := by
    rw [List.flatMap_def, List.flatMap_def, hrows]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ := hReal
  refine ⟨h1, h2, h3, h4, h5, hflat' ▸ h6, ?_, ?_, ?_⟩
  · rw [h7]
    have := congrArg (List.map List.length) hrows
    simpa [List.map_map, Function.comp_def, MEntry.wireRows_length] using this.symm
  · intro e he
    simp only [new, List.mem_map] at he
    obtain ⟨e₀, _, rfl⟩ := he
    exact ⟨rfl, rfl, rfl⟩
  · intro i e he r hr qk fam eqName hk hne
    have hi : i < new.length := (List.getElem?_eq_some_iff.mp he).1
    have hlen : new.length = new_R.length := by
      simpa using congrArg List.length hrows
    have hiR : i < new_R.length := hlen ▸ hi
    have heR : new_R[i]? = some new_R[i] := List.getElem?_eq_getElem hiR
    have hrowsI : new_R[i].wireRows = e.wireRows := by
      have := congrArg (fun l => l[i]?) hrows
      simp only [List.getElem?_map, he, heR, Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hrR : r ∈ new_R[i].rows :=
      (new_R[i].wireRows_mem_iff r).mp (hrowsI ▸ (e.wireRows_mem_iff r).mpr hr)
    have hlog : List.Perm (logical (kR.flushed.toK.entries ++ (new.take i).map (·.toEntry)))
        (logical (kR.flushed.toK.entries ++ (new_R.take i).map (·.toEntry))) := by
      rw [logical_append, logical_append]
      exact (List.Perm.refl _).append (logical_map_toEntry_perm (L₁ := new.take i)
        (L₂ := new_R.take i) (by rw [List.map_take, List.map_take, hrows]))
    rintro ⟨r', hr', eq', hk'⟩
    exact h9 i new_R[i] heR r hrR qk fam eqName hk hne ⟨r', hlog.mem_iff.mp hr', eq', hk'⟩

/-- Non-copy of `fixedNames` transfers from `new_R` to `new`.
Proof idea: `import_entry_rows_eq` gives equal flat row sets `new.flatMap (·.rows) = new_R.flatMap (·.rows)`. -/
theorem import_noncopy_transfer {kW : KM} {M_W M_R : ModuleArg} {new_R : List MEntry}
    {φ : Renaming}
    (hflat : ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).map (·.rename φ) =
      new_R.flatMap (·.wireRows))
    (hnoncopy : ∀ e ∈ new_R, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name := by
  intro ownEntriesW new e he r hr fn hfn
  have hmem : r ∈ new.flatMap (·.wireRows) := List.mem_flatMap.mpr ⟨e, he, (e.wireRows_mem_iff r).mpr hr⟩
  have hnf : new.flatMap (·.wireRows) = (ownEntriesW.flatMap (·.wireRows)).map (·.rename φ) := by
    simp [new, MEntry.wireRows_renameForImport, List.flatMap_map, List.map_flatMap]
  rw [hnf, hflat] at hmem
  obtain ⟨e', he', hr'⟩ := List.mem_flatMap.mp hmem
  exact hnoncopy e' he' r ((e'.wireRows_mem_iff r).mp hr') fn hfn

/-! ### Index embedding, visibility transport, cone transport, and quotient prerequisite -/

/-- Each own entry `ownEntriesW[i]` sits at an index `idxW < kW.entries.length` before which the own
entries are exactly `ownEntriesW.take i`. -/
theorem ownEntries_index_embed {kW : KM} {modIdx : ModIdx} :
    let ownEntriesW := kW.entries.filter (·.owner == some modIdx)
    ∀ i (hi : i < ownEntriesW.length),
      ∃ (idxW : Nat) (hidx : idxW < kW.entries.length),
        kW.entries[idxW]'hidx = ownEntriesW[i]'hi ∧
        (kW.entries.take idxW).filter (·.owner == some modIdx) = ownEntriesW.take i := by
  intro ownEntriesW i hi
  exact filter_index_canon (·.owner == some modIdx) kW.entries i hi

/-- Under `deps_correspond`, any writer row owned by a module `o` in `M_W`'s strict import closure
maps under `φ` to a row in `kR.flushed` that is visible in `M_R`'s closure in `kExt`, and lies in
`logical kR.flushed.toK.entries` whenever `r` is safe.
Proof idea: `deps_correspond` conjunct 2 aligns `o` with `mR ∈ closureOf' kR (M_R.imports.map Prod.fst)`
and pairs `aW.rows[j]` with `aR.rows[j]`, so `φ.f r.name ∈ aR.rows` (hence owned by `mR` in `kR.flushed`
by `hR.artifactRows`), and `deps_correspond` conjunct 3 puts `r.rename φ ∈ allRows kR.flushed.toK.entries`. -/
theorem import_strict_closure_visible {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    let kExt := { kR.flushed with entries := kR.flushed.entries ++ new }
    ∀ e ∈ kW.entries, ∀ o, e.owner = some o → o ∈ closureOf' kW (M_W.imports.map Prod.fst) →
      ∀ r ∈ e.rows,
        r.rename φ ∈ allRows kR.flushed.toK.entries ∧
        (r.unsafeFlag = false → r.partialFlag = false →
          r.rename φ ∈ logical kR.flushed.toK.entries) ∧
        VisibleInClosure kExt M_R (φ.f r.name) := by
  intro ownEntriesW new kExt e he o ho hoc r hr
  have hRealK := Realized.of_flushed hReal
  have hRefsK : RefsInstalled kR M_R σ_M := hRefs
  have hφK : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2 := hφ
  obtain ⟨hA, _⟩ := deps_rename hW hR hCertW hCertR hSec hRefsK hRealK φ hφK
  have hAll : r.rename φ ∈ allRows kR.flushed.toK.entries := by
    rw [allRows_flushed]
    exact hA e he o ho hoc r hr
  refine ⟨hAll, fun hu hp => List.mem_filter.mpr ⟨hAll, by simp [Row.rename, hu, hp]⟩, ?_⟩
  obtain ⟨tsW, aW, mR, tsR, aR, hmemW, hmemR, hbyR, hmR, _, _, hl⟩ :=
    closure_match hW hR hCertW hCertR hSec.1 hRefsK o hoc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hit : i < tsW := by
    by_contra hge
    exact (hW.artifactRows _ hmemW).2 i e (show tsW ≤ i by omega) hi ho
  have hrn : r.name ∈ aW.rows := by
    rw [(hW.artifactRows _ hmemW).1]
    unfold rowNamesOf
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr
      ⟨List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt hit]; exact hi⟩,
        by simp [ho]⟩, (e.wireRows_mem_iff r).mpr hr⟩)
  obtain ⟨j, hj, hjn⟩ := List.mem_iff_getElem.mp hrn
  have hjR : j < aR.rows.length := by omega
  have hφr : φ.f r.name = aR.rows[j] := by
    rw [← hjn]
    exact hφK _ (mem_correspPairs_dep hmemW hoc hbyR hj hjR)
  have hownR : kR.ownerOf (φ.f r.name) = some mR := by
    rw [hφr]
    exact KM.artifact_rows_ownerOf hR hmemR _ (List.getElem_mem _)
  have hmemNames : φ.f r.name ∈ (allRows kR.flushed.toK.entries).map (·.name) :=
    List.mem_map_of_mem (f := (·.name)) hAll
  unfold VisibleInClosure
  rw [KM.ownerOf_append_of_mem (k := kR.flushed) (k' := kExt) rfl hmemNames, KM.ownerOf_flushed,
    hownR]
  exact List.mem_cons_of_mem _ hmR

/-- Under `deps_correspond`, the writer's `cone` for own entry `i` maps under `φ` into the
receiver's `logical` prefix `kR.flushed.entries ++ new.take i`.
Proof idea: apply M1 (`cone_in_closure`) to locate each cone row's owner in
`closureOf kW M_W = M_W.index :: closureOf' kW (M_W.imports.map Prod.fst)`. Own rows before `idxW`
lie in `ownEntriesW.take i` (hence in `new.take i` by `ownEntries_index_embed`); strict-closure
rows land in `logical kR.flushed.toK.entries` by `import_strict_closure_visible`. -/
theorem import_cone_in_prefix {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ i (hi : i < ownEntriesW.length) (idxW : Nat) (hidx : idxW < kW.entries.length),
      kW.entries[idxW]'hidx = ownEntriesW[i]'hi →
      (kW.entries.take idxW).filter (·.owner == some M_W.index) = ownEntriesW.take i →
      let eW := ownEntriesW[i]'hi
      let preR := (kR.flushed.entries ++ new.take i).map (·.toEntry)
      ∀ r ∈ cone eW.spelled (kW.toK.entries.take idxW) eW.decl eW.rows,
        r.rename φ ∈ logical preR := by
  intro ownEntriesW new i hi idxW hidx heq hpre eW preR r hr
  have he : kW.entries[idxW]? = some eW := by rw [List.getElem?_eq_getElem hidx, heq]
  have heW : eW ∈ ownEntriesW := List.getElem_mem _
  have hown : eW.owner = some M_W.index := by
    have := (List.mem_filter.mp heW).2
    simpa using this
  have hvis := cone_in_closure hW he hown r hr
  have hrL : r ∈ logical (kW.toK.entries.take idxW) := (cone_sublist _ _ _ _).subset hr
  obtain ⟨hrA, hsafe⟩ := List.mem_filter.mp hrL
  obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hrA
  obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp
    (hW.ownedPrefix idxW eW he (by rw [hown]; rfl) j hji me hj)
  have hownR := KM.ownerOf_of_mem hW hme hre'
  rw [how] at hownR
  have hcl := VisibleAt_some_iff.mp hvis ow hownR
  rw [hclosW] at hcl
  have hu : r.unsafeFlag = false := by simp at hsafe; exact hsafe.1
  have hp : r.partialFlag = false := by simp at hsafe; exact hsafe.2
  change r.rename φ ∈ logical ((kR.flushed.entries ++ new.take i).map (·.toEntry))
  rw [List.map_append, logical_append]
  rcases List.mem_cons.mp hcl with rfl | hcl'
  · have hmeT : me ∈ (kW.entries.take idxW).filter (·.owner == some M_W.index) :=
      List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
        ⟨j, by rw [List.getElem?_take_of_lt hji]; exact hj⟩, by simp [how]⟩
    rw [hpre] at hmeT
    have hnew : me.renameForImport φ M_R.index ∈ new.take i := by
      rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
        simp [new, List.map_take]]
      exact List.mem_map_of_mem hmeT
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp [Row.rename, hu, hp]⟩)
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hnew, List.mem_map_of_mem hre'⟩
  · obtain ⟨_, hlog, _⟩ := import_strict_closure_visible hW hR hCertW hCertR hSec hRefs hReal hφ
      me hme ow how hcl' r hre'
    exact List.mem_append_left _ (hlog hu hp)

/-- Every own row of the writer maps under `φ` to a name fresh in the receiver. -/
theorem own_row_fresh {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name}
    {new_R : List MEntry} {φ : Renaming}
    (hSec : SectionOf kW M_W σ_M) (hReal : Realized kR M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2) :
    ∀ r ∈ (kW.entries.filter (·.owner == some M_W.index)).flatMap (·.rows),
      φ.f r.name ∉ (allRows kR.toK.entries).map (·.name) := by
  intro r hr
  have hrW : r ∈ (kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows) :=
    (flatMap_wireRows_perm _).mem_iff.mpr hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrW
  have hk' : k < σ_M.rowCount := by rw [← sectionOf_own_len hSec]; exact hk
  have hpair := hφ _ (mem_correspPairs_own (kR := kR) (ν_R := ν_R) hSec hk')
  simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] at hpair
  rw [hpair]
  exact (hReal.2.2.1 k hk').2.1

/-- A name of an imported row that is fresh in the receiver is owned by `M_R` in `kExt`. -/
theorem visibleInClosure_of_new {kR : KM} {M_R : ModuleArg} {new : List MEntry}
    (hown : ∀ e ∈ new, e.owner = some M_R.index) {n : Name}
    (hn : n ∉ (allRows kR.toK.entries).map (·.name)) (hex : ∃ e ∈ new, ∃ r ∈ e.rows, r.name = n) :
    VisibleInClosure { kR with entries := kR.entries ++ new } M_R n := by
  unfold VisibleInClosure
  rw [KM.ownerOf_append_of_not_mem (k := kR) rfl hn]
  cases hf : new.find? (fun e => e.rows.any (·.name == n)) with
  | none =>
    exfalso
    obtain ⟨e, he, r, hr, hrn⟩ := hex
    have := List.find?_eq_none.mp hf e he
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
    exact this r hr hrn
  | some e' =>
    simp only [Option.bind_some]
    rw [hown e' (List.mem_of_find?_eq_some hf)]
    exact List.mem_cons_self ..

/-- A row of kind former, constructor or recursor comes from an inductive block. -/
theorem rowsOf_inductive_of_kind {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) {r : Row} (hr : r ∈ rs)
    (hk : (∃ np ni ctors rec refl nst all res idx,
        r.kind = .former np ni ctors rec refl nst all res idx) ∨
      (∃ ind np nf, r.kind = .ctor ind np nf) ∨
      (∃ p i m mi rules kk T, r.kind = .recursor p i m mi rules kk T)) :
    ∃ np types, d = .inductive np types := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
        cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
        cases hk
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
        cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
        cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
        cases hk
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
      cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
        cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
        cases hk
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
    cases hk
  | «inductive» np types => exact ⟨np, types, rfl⟩
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    rcases hk with ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩ <;>
    cases hk

/-- Every own row of the writer maps under `φ` to a name fresh in the receiver. -/
theorem own_row_freshName {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name}
    {new_R : List MEntry} {φ : Renaming}
    (hSec : SectionOf kW M_W σ_M) (hReal : Realized kR M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2) :
    ∀ r ∈ (kW.entries.filter (·.owner == some M_W.index)).flatMap (·.rows),
      FreshName kR.toK.entries (φ.f r.name) := by
  intro r hr
  have hrW : r ∈ (kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows) :=
    (flatMap_wireRows_perm _).mem_iff.mpr hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrW
  have hk' : k < σ_M.rowCount := by rw [← sectionOf_own_len hSec]; exact hk
  have hpair := hφ _ (mem_correspPairs_own (kR := kR) (ν_R := ν_R) hSec hk')
  simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] at hpair
  rw [hpair]
  exact hReal.2.2.1 k hk'

/-- Spelled-name and dependency visibility transport from writer `kW` to receiver `kExt` for each
renamed own entry `new[i]`.
Proof idea: `hW.spelledVisible` and `hW.depsVisible` at `idxW` locate each referenced name in
`closureOfAt kW M_W.index ↔ closureOf kW M_W`. Own names before `idxW` map into `new.take i`
(owned by `M_R.index ∈ closureOf kExt M_R`); strict-closure names are handled by
`import_strict_closure_visible` (and spelled names are fixed by `φ.fixed`). -/
theorem import_spelled_and_deps_visible {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    let kExt := { kR.flushed with entries := kR.flushed.entries ++ new }
    ∀ i (hi : i < new.length),
      let e := new[i]'hi
      let pre := (kR.flushed.entries ++ new.take i).map (·.toEntry)
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∧
      (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∨ n ∈ e.rows.map (·.name)) := by
  intro ownEntriesW new kExt i hi e pre
  have hiW : i < ownEntriesW.length := by simpa [new] using hi
  obtain ⟨idxW, hidx, heq, hpre⟩ :=
    ownEntries_index_embed (kW := kW) (modIdx := M_W.index) i hiW
  have he : kW.entries[idxW]? = some (ownEntriesW[i]'hiW) := by
    rw [List.getElem?_eq_getElem hidx, heq]
  have heW : ownEntriesW[i]'hiW ∈ ownEntriesW := List.getElem_mem _
  have hown : (ownEntriesW[i]'hiW).owner = some M_W.index := by
    have := (List.mem_filter.mp heW).2
    simpa using this
  have he_def : e = (ownEntriesW[i]'hiW).renameForImport φ M_R.index := by
    simp [e, new]
  have hnewOwn : ∀ e ∈ new, e.owner = some M_R.index := by
    intro e he
    simp only [new, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    rfl
  have hφ' : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2 := hφ
  have hpreAll : allRows pre = allRows kR.flushed.toK.entries ++
      allRows ((new.take i).map (·.toEntry)) := by
    simp [pre, allRows, List.flatMap_append, KM.toK]
  -- transport of the name of a row installed before `idxW`
  have hname : ∀ n, n ∈ (allRows (kW.toK.entries.take idxW)).map (·.name) →
      VisibleAt kW (some M_W.index) n →
      φ.f n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R (φ.f n) := by
    intro n hn hv
    obtain ⟨r, hrA, rfl⟩ := List.mem_map.mp hn
    obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hrA
    obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
    obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp
      (hW.ownedPrefix idxW _ he (by rw [hown]; rfl) j hji me hj)
    have hownR := KM.ownerOf_of_mem hW hme hre'
    rw [how] at hownR
    have hcl := VisibleAt_some_iff.mp hv ow hownR
    rw [hclosW] at hcl
    rcases List.mem_cons.mp hcl with rfl | hcl'
    · have hmeT : me ∈ (kW.entries.take idxW).filter (·.owner == some M_W.index) :=
        List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
          ⟨j, by rw [List.getElem?_take_of_lt hji]; exact hj⟩, by simp [how]⟩
      rw [hpre] at hmeT
      have hnew : me.renameForImport φ M_R.index ∈ new.take i := by
        rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
          simp [new, List.map_take]]
        exact List.mem_map_of_mem hmeT
      have hrow : r.rename φ ∈ allRows ((new.take i).map (·.toEntry)) :=
        List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hnew, List.mem_map_of_mem hre'⟩
      refine ⟨?_, ?_⟩
      · rw [hpreAll]
        exact List.mem_map_of_mem (f := (·.name)) (List.mem_append_right _ hrow)
      · have hrOwn : r ∈ ownEntriesW.flatMap (·.rows) :=
          List.mem_flatMap.mpr ⟨me, List.mem_filter.mpr ⟨hme, by simp [how]⟩, hre'⟩
        refine visibleInClosure_of_new (kR := kR.flushed) hnewOwn
          (own_row_fresh hSec hReal hφ' r hrOwn) ⟨me.renameForImport φ M_R.index,
            List.mem_of_mem_take hnew, r.rename φ, List.mem_map_of_mem hre', rfl⟩
    · obtain ⟨hAll, _, hvic⟩ := import_strict_closure_visible hW hR hCertW hCertR hSec hRefs hReal
        hφ me hme ow how hcl' r hre'
      refine ⟨?_, hvic⟩
      rw [hpreAll]
      exact List.mem_map_of_mem (f := (·.name)) (List.mem_append_left _ hAll)
  have hspW := hW.spelledVisible idxW _ he
  have hdepW := hW.depsVisible idxW _ he
  rw [hown] at hspW hdepW
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [he_def] at hn
    obtain ⟨hf, hs, hmem, hv⟩ := hspW n hn
    obtain ⟨h1, h2⟩ := hname n hmem hv
    rw [φ.fixed n hf] at h1 h2
    exact ⟨hf, hs, h1, h2⟩
  · rw [he_def] at hn ⊢
    simp only [MEntry.renameForImport, Decl.mentions_rename, List.flatMap_map, Row.refs_rename,
      ← List.map_flatMap, ← List.map_append, List.mem_map] at hn
    obtain ⟨n₀, hn₀, rfl⟩ := hn
    obtain ⟨hmem, hv⟩ := hdepW n₀ hn₀
    rcases hmem with hmem | hmem
    · exact Or.inl (hname n₀ hmem hv)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
      exact Or.inr (List.mem_map.mpr ⟨r.rename φ, List.mem_map_of_mem hr, rfl⟩)

/-- For any non-type quotient row in `new[i]`, its `.type` row appears in some earlier `new[j]`
(`j < i`).
Proof idea: invert `r = rW.rename φ` in `ownEntriesW[i]` (at `idxW`), apply `hW.quotUnique` to
locate the `.type` row `rQ` in some earlier own entry `kW.entries[idxQ]` (`idxQ < idxW`,
`owner = some M_W.index`), recover `j < i` via `ownEntries_index_embed`, and rename `rQ` by `φ`. -/
theorem import_quot_prereq {kW : KM} {M_W M_R : ModuleArg} {φ : Renaming}
    (hW : KM.Inv kW) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ i (hi : i < new.length),
      let e := new[i]'hi
      ∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
        ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
          ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName := by
  intro ownEntriesW new i hi e r hr qk fam eqName hk hne
  have hiW : i < ownEntriesW.length := by simpa [new] using hi
  obtain ⟨idxW, hidx, heq, hpre⟩ :=
    ownEntries_index_embed (kW := kW) (modIdx := M_W.index) i hiW
  have he : kW.entries[idxW]? = some (ownEntriesW[i]'hiW) := by
    rw [List.getElem?_eq_getElem hidx, heq]
  have heW : ownEntriesW[i]'hiW ∈ ownEntriesW := List.getElem_mem _
  have hown : (ownEntriesW[i]'hiW).owner = some M_W.index := by
    have := (List.mem_filter.mp heW).2
    simpa using this
  have he_def : e = (ownEntriesW[i]'hiW).renameForImport φ M_R.index := by simp [e, new]
  rw [he_def] at hr
  simp only [MEntry.renameForImport, List.mem_map] at hr
  obtain ⟨rW, hrW, rfl⟩ := hr
  -- the writer row is a quotient row of the same kind
  obtain ⟨fam₀, eq₀, hkW, rfl, rfl⟩ : ∃ fam₀ eq₀, rW.kind = .quotient qk fam₀ eq₀ ∧
      fam = φ.f fam₀ ∧ eqName = φ.f eq₀ := by
    cases hkr : rW.kind <;> simp [Row.rename, Kind.rename, hkr] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, hex⟩ := rowsOf_quot (hW.base.rows idxW _ (KM.toK_getElem? he)) hrW hkW
  obtain ⟨⟨rQ, hrQ, hrQn, hrQk⟩, _⟩ := hex hne
  obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hrQ).1
  obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
  obtain ⟨⟨eQ, heQ, rQ', hrQ', hn', _, how⟩, _⟩ :=
    hW.quotUnique idxW _ he rW hrW qk fam₀ eq₀ hkW hne
  have hnd : ((kW.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    simpa [allRows_toK] using KM.allRows_names_nodup hW
  have hmeQ : me = eQ := entry_eq_of_names_nodup hnd hme heQ hre' hrQ' (hrQn.trans hn'.symm)
  subst hmeQ
  rw [hown] at how
  have hmeT : me ∈ (kW.entries.take idxW).filter (·.owner == some M_W.index) :=
    List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
      ⟨j, by rw [List.getElem?_take_of_lt hji]; exact hj⟩, by simp [← how]⟩
  rw [hpre] at hmeT
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hmeT
  have hpi : p < i := by simp at hp; omega
  have hpW : p < ownEntriesW.length := by omega
  refine ⟨p, hpi, me.renameForImport φ M_R.index, ?_, rQ.rename φ, List.mem_map_of_mem hre',
    by simp [Row.rename, hrQn], by simp [Row.rename, hrQk, Kind.rename]⟩
  have : ownEntriesW[p]'hpW = me := by rw [← hpe, List.getElem_take]
  simp [new, List.getElem?_map, List.getElem?_eq_getElem hpW, this]

/-! ### Per-entry validity and end-to-end `importModule_sound` -/

/-- Each renamed writer entry `new[i]` satisfies all five per-entry obligations of
`KM.inv_importModule` (`RowsOf`, `Checks`, `spelled` visibility, `mentions + Row.refs` visibility,
and same-module `.type` prerequisite for non-type quotient rows).
Proof idea:
- `RowsOf`: M3 (`rowsOf_rename`) using `hW.base.rows idxW`, `import_cone_in_prefix`, `RecStable`
  from `deps_correspond` + `renaming_of_partial`, freshness and non-duplicate quotient from
  `import_realized_transfer`, and `inv_safe_reserved_prereqs hW.base`.
- `Checks`: M2 (`checks_rename`) using `hW.base.checks idxW`, `import_cone_in_prefix`, and `RecStable`.
- `spelled` and `mentions + Row.refs` visibility: `import_spelled_and_deps_visible`.
- Non-type quotient prerequisite: `import_quot_prereq`. -/
theorem import_entries_valid {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hWMod : ∀ e ∈ kW.entries, e.owner = some M_W.index → e.checked = true)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ i (hi : i < new.length),
      let e := new[i]'hi
      let pre := (kR.flushed.entries ++ new.take i).map (·.toEntry)
      let kExt := { kR.flushed with entries := kR.flushed.entries ++ new }
      RowsOf pre e.decl e.rows ∧
      Checks e.spelled pre e.decl e.rows ∧
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∧
      (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∨ n ∈ e.rows.map (·.name)) ∧
      (∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
        ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
          ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) ∧
      (∀ np types, e.decl = .inductive np types →
        (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        RefsInCone e.spelled pre e.decl e.rows) ∧
      ((∃ r ∈ e.rows, r.safe = true ∧ RowHasNatTree r) →
        ∀ nm ∈ natLitNames, nm ∈ (logical pre).map (·.name) ∧ VisibleInClosure kExt M_R nm) ∧
      ((∃ r ∈ e.rows, r.safe = true ∧ RowHasStrTree r) →
        ∀ nm ∈ strLitNames, nm ∈ (logical pre).map (·.name) ∧ VisibleInClosure kExt M_R nm) := by
  intro ownEntriesW new i hi e pre kExt
  have hiW : i < ownEntriesW.length := by simpa [new] using hi
  obtain ⟨idxW, hidx, heq, hpre⟩ :=
    ownEntries_index_embed (kW := kW) (modIdx := M_W.index) i hiW
  have he : kW.entries[idxW]? = some (ownEntriesW[i]'hiW) := by
    rw [List.getElem?_eq_getElem hidx, heq]
  have heW : ownEntriesW[i]'hiW ∈ ownEntriesW := List.getElem_mem _
  have hown : (ownEntriesW[i]'hiW).owner = some M_W.index := by
    have := (List.mem_filter.mp heW).2
    simpa using this
  have he_def : e = (ownEntriesW[i]'hiW).renameForImport φ M_R.index := by simp [e, new]
  have hφ' : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2 := hφ
  have hRefsK : RefsInstalled kR M_R σ_M := hRefs
  have hRealK := Realized.of_flushed hReal
  have hnd : ((kW.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    simpa [allRows_toK] using KM.allRows_names_nodup hW
  -- every writer row of an own entry is an own row
  have hOwnRow : ∀ me ∈ ownEntriesW, ∀ r ∈ me.rows,
      r ∈ ownEntriesW.flatMap (·.rows) := fun me hme r hr => List.mem_flatMap.mpr ⟨me, hme, hr⟩
  -- `φ` is recursor-stable on own rows
  have hrecOwn : RecStable φ (ownEntriesW.flatMap (·.rows)) := by
    intro r hr hrec base s hn
    obtain ⟨r', base', h1, h2, rfl⟩ := deps_recParents hSec hReal r ((flatMap_wireRows_perm _).mem_iff.mpr hr) hrec base s hn
    rw [hφ _ h1, hφ _ h2]
  have hrecE : RecStable φ (ownEntriesW[i]'hiW).rows :=
    fun r hr => hrecOwn r (hOwnRow _ heW r hr)
  -- the predecessor splits into the receiver and the earlier imported entries
  have hpreEq : pre = kR.flushed.toK.entries ++ (new.take i).map (·.toEntry) := by
    simp [pre, KM.toK]
  -- names of imported rows are pairwise distinct
  have hnewNames : ((new.flatMap (·.rows)).map (·.name)).Nodup := by
    have hpermN : List.Perm ((new.flatMap (·.wireRows)).map (·.name)) ((new.flatMap (·.rows)).map (·.name)) :=
      (flatMap_wireRows_perm new).map (·.name)
    rw [← hpermN.nodup_iff]
    have hflatNew : new.flatMap (·.wireRows) = (ownEntriesW.flatMap (·.wireRows)).map (·.rename φ) := by
      simp [new, MEntry.wireRows_renameForImport, List.flatMap_map, List.map_flatMap]
    rw [hflatNew, List.map_map]
    have := (hSec.2.2.2.2.1).map φ.inj
    simpa [List.map_map, Function.comp_def, Row.rename] using this
  have hdisj : ∀ r' ∈ allRows ((new.take i).map (·.toEntry)), ∀ r'' ∈ e.rows,
      r'.name ≠ r''.name := by
    intro r' hr' r'' hr'' hn
    have hsplit : new = new.take i ++ (new[i]'hi :: new.drop (i + 1)) := by
      rw [List.getElem_cons_drop hi, List.take_append_drop]
    rw [hsplit, List.flatMap_append, List.map_append] at hnewNames
    have h1 : r'.name ∈ ((new.take i).flatMap (·.rows)).map (·.name) := by
      simp only [allRows, List.flatMap_map] at hr'
      exact List.mem_map_of_mem hr'
    have h2 : r''.name ∈ ((new[i]'hi :: new.drop (i + 1)).flatMap (·.rows)).map (·.name) :=
      List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., hr''⟩)
    exact (List.nodup_append.mp hnewNames).2.2 _ h1 _ h2 hn
  -- freshness of every renamed own row in the predecessor
  have hfresh : ∀ r ∈ (ownEntriesW[i]'hiW).rows, FreshName pre (φ.f r.name) := by
    intro r hr
    have hFK := own_row_freshName hSec hReal hφ r (hOwnRow _ heW r hr)
    have hrE : r.rename φ ∈ e.rows := by
      rw [he_def]
      exact List.mem_map_of_mem hr
    have hnot : φ.f r.name ∉ (allRows pre).map (·.name) := by
      intro hmem
      rw [hpreEq] at hmem
      simp only [allRows, List.flatMap_append, List.map_append, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hFK.2.1 hmem
      · obtain ⟨r', hr', hr'n⟩ := List.mem_map.mp hmem
        exact hdisj r' hr' _ hrE hr'n
    refine ⟨hFK.1, hnot, ?_⟩
    rintro ⟨f, hf, np, ni, ctors, rc, rf, nst, all, res, idx, hkf, hnf⟩
    apply hnot
    rw [hpreEq] at hf ⊢
    simp only [allRows, List.flatMap_append, List.mem_append] at hf
    simp only [allRows, List.flatMap_append, List.map_append, List.mem_append]
    rcases hf with hf | hf
    · -- `f` is a receiver row
      left
      have hf' : f ∈ allRows kR.toK.entries := by rw [← allRows_flushed]; exact hf
      rw [allRows_toK] at hf'
      obtain ⟨ef, hef, hfe⟩ := List.mem_flatMap.mp hf'
      obtain ⟨jf, hjf⟩ := List.mem_iff_getElem?.mp hef
      have hrowsF := hR.base.rows jf _ (KM.toK_getElem? hjf)
      obtain ⟨np', types', hd⟩ := rowsOf_inductive_of_kind hrowsF hfe (Or.inl ⟨_, _, _, _, _, _, _, _, _, hkf⟩)
      change RowsOf _ ef.decl ef.rows at hrowsF
      rw [hd] at hrowsF
      obtain ⟨r', hr', hr'n, _⟩ := BlockRows.recRows hrowsF f hfe _ _ _ _ _ _ _ _ _ _ hkf hnf
      rw [← hr'n]
      have : r' ∈ allRows kR.flushed.toK.entries := by
        rw [allRows_flushed, allRows_toK]
        exact List.mem_flatMap.mpr ⟨ef, hef, hr'⟩
      exact List.mem_map_of_mem (f := fun x : Row => x.name) (by simpa [allRows] using this)
    · -- `f` is a row of an earlier imported entry
      right
      simp only [List.flatMap_map] at hf
      obtain ⟨eN, heN, hfe⟩ := List.mem_flatMap.mp hf
      rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
        simp [new, List.map_take]] at heN
      obtain ⟨me, hme, rfl⟩ := List.mem_map.mp heN
      simp only [MEntry.renameForImport, List.mem_map] at hfe
      obtain ⟨fW, hfW, rfl⟩ := hfe
      have hmeO : me ∈ ownEntriesW := List.mem_of_mem_take hme
      have hmeK : me ∈ kW.entries := (List.mem_filter.mp hmeO).1
      obtain ⟨jm, hjm⟩ := List.mem_iff_getElem?.mp hmeK
      -- the writer former and its kind
      obtain ⟨ctors₀, all₀, hkW, rfl, rfl⟩ : ∃ ctors₀ all₀,
          fW.kind = .former np ni ctors₀ rc rf nst all₀ res idx ∧
          ctors = ctors₀.map φ.f ∧ all = all₀.map φ.f := by
        cases hk : fW.kind <;> simp [Row.rename, Kind.rename, hk] at hkf
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hkf
        exact ⟨_, _, rfl, rfl, rfl⟩
      have hrowsM := hW.base.rows jm _ (KM.toK_getElem? hjm)
      obtain ⟨np', types', hd⟩ := rowsOf_inductive_of_kind hrowsM hfW
        (Or.inl ⟨_, _, _, _, _, _, _, _, _, hkW⟩)
      change RowsOf _ me.decl me.rows at hrowsM
      rw [hd] at hrowsM
      -- the generated name in the writer
      obtain ⟨suf, hsuf, hnW⟩ : ∃ suf : String, (∃ n₀ : Name, (n₀ = .str fW.name "rec" ∨
          (all₀.head? = some fW.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n₀ = .str fW.name s!"rec_{k}")) ∧
          n₀ = .str fW.name suf) ∧ φ.f r.name = .str (φ.f fW.name) suf := by
        rcases hnf with hn | ⟨hhead, k, hk1, hk2, hn⟩
        · exact ⟨"rec", ⟨_, Or.inl rfl, rfl⟩, hn⟩
        · refine ⟨s!"rec_{k}", ⟨_, Or.inr ⟨?_, k, hk1, hk2, rfl⟩, rfl⟩, hn⟩
          simp only [List.head?_map, Option.map_eq_some_iff] at hhead
          obtain ⟨a, ha, haf⟩ := hhead
          rw [ha, φ.inj haf]
      obtain ⟨n₀, hn₀, rfl⟩ := hsuf
      obtain ⟨rW', hrW', hrW'n, hrW'k⟩ :=
        BlockRows.recRows hrowsM fW hfW _ _ _ _ _ _ _ _ _ _ hkW hn₀
      have hφr := hrecOwn rW' (hOwnRow me hmeO rW' hrW') hrW'k fW.name suf hrW'n
      rw [hnW, ← hφr]
      refine List.mem_map.mpr ⟨rW'.rename φ, ?_, rfl⟩
      simp only [List.flatMap_map]
      exact List.mem_flatMap.mpr ⟨me.renameForImport φ M_R.index,
        by rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
          simp [new, List.map_take]]; exact List.mem_map_of_mem hme,
        List.mem_map_of_mem hrW'⟩
  -- the writer's checks and layout at `idxW`
  have hWck : (ownEntriesW[i]'hiW).checked = true := hWMod _ (List.mem_of_getElem? he) hown
  have hrowsW := hW.base.rows idxW _ (KM.toK_getElem? he)
  have hchkW := hW.base.checks idxW _ (KM.toK_getElem? he) hWck
  have hcone := import_cone_in_prefix hW hR hCertW hCertR hclosW hSec hRefs hReal hφ i hiW
    idxW hidx heq hpre
  have hSafeRes : ∀ r ∈ allRows (kW.toK.entries.take idxW), r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false := fun r hr hn =>
    inv_safe_reserved_prereqs hW.base r
      (by
        obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hr
        exact List.mem_flatMap.mpr ⟨e', List.mem_of_mem_take he', hre'⟩) hn
  -- receiver per-family quotient uniqueness, from `Realized`
  have hRealNew := import_realized_transfer hSec hReal (deps_rename hW hR hCertW hCertR hSec hRefsK
    hRealK φ hφ').2
  have hquot : ∀ r ∈ (ownEntriesW[i]'hiW).rows, ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → qk ≠ .type →
      ¬ ∃ r' ∈ logical pre, ∃ eq', r'.kind = .quotient qk (φ.f fam) eq' := by
    intro r hr qk fam eqName hk hne
    have hgi : new[i]? = some e := List.getElem?_eq_getElem hi
    have hrE : r.rename φ ∈ e.rows := by rw [he_def]; exact List.mem_map_of_mem hr
    have := hRealNew.2.2.2.2.2.2.2.2 i e hgi (r.rename φ) hrE qk (φ.f fam) (φ.f eqName)
      (by simp [Row.rename, hk, Kind.rename]) hne
    rwa [hpreEq]
  -- sibling transport for the writer cone
  have hsibs : ∀ r ∈ cone (ownEntriesW[i]'hiW).spelled (kW.toK.entries.take idxW)
      (ownEntriesW[i]'hiW).decl (ownEntriesW[i]'hiW).rows,
      ∀ n ∈ indBlockSiblings (kW.toK.entries.take idxW) r.name,
        φ.f n ∈ indBlockSiblings pre (φ.f r.name) := by
    intro r hr n hn
    unfold indBlockSiblings at hn
    obtain ⟨e', he', hn'⟩ := List.mem_flatMap.mp hn
    obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
    split at hn'
    · rename_i np types hdecl
      split at hn'
      · rename_i hany
        obtain ⟨rr, hrr, hrrn⟩ := List.any_eq_true.mp hany
        have hrrn' : rr.name = r.name := by simpa using hrrn
        obtain ⟨rn, hrn, rfl⟩ := List.mem_map.mp hn'
        obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp
          (hW.ownedPrefix idxW _ he (by rw [hown]; rfl) j hji me hj)
        have hvis := cone_in_closure hW he hown r hr
        have hownR : kW.ownerOf r.name = some ow := by
          rw [← hrrn', KM.ownerOf_of_mem hW hme hrr, how]
        have hcl := VisibleAt_some_iff.mp hvis ow hownR
        rw [hclosW] at hcl
        -- target entry in `pre` with the renamed rows and an inductive declaration
        suffices hex : ∃ eT ∈ pre, (∃ np' types', eT.decl = .inductive np' types') ∧
            rr.rename φ ∈ eT.rows ∧ rn.rename φ ∈ eT.rows by
          obtain ⟨eT, heT, ⟨np', types', hdT⟩, hrrT, hrnT⟩ := hex
          refine List.mem_flatMap.mpr ⟨eT, heT, ?_⟩
          rw [hdT]
          simp only
          rw [ite_eq_left (List.any_eq_true.mpr ⟨rr.rename φ, hrrT, by simp [Row.rename, hrrn']⟩)]
          exact List.mem_map_of_mem (f := (·.name)) hrnT
        rcases List.mem_cons.mp hcl with rfl | hcl'
        · -- an own entry before `idxW`
          have hmeT : me ∈ (kW.entries.take idxW).filter (·.owner == some M_W.index) :=
            List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
              ⟨j, by rw [List.getElem?_take_of_lt hji]; exact hj⟩, by simp [how]⟩
          rw [hpre] at hmeT
          have hnew : me.renameForImport φ M_R.index ∈ new.take i := by
            rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
              simp [new, List.map_take]]
            exact List.mem_map_of_mem hmeT
          refine ⟨(me.renameForImport φ M_R.index).toEntry, ?_, ⟨np, types.map (·.rename φ), ?_⟩,
            List.mem_map_of_mem hrr, List.mem_map_of_mem hrn⟩
          · rw [hpreEq]
            exact List.mem_append_right _ (List.mem_map_of_mem hnew)
          · change me.decl.rename φ = _
            change me.decl = _ at hdecl
            rw [hdecl]
            rfl
        · -- an entry of an artifact in the strict import closure
          obtain ⟨tsW, aW, mR, tsR, aR, hmemW, hmemR, _, hflat, hlens⟩ :=
            artifact_flat_transport hW hR hCertW hCertR hSec.1 hRefsK φ hφ' hcl'
          have hEq : ((kW.entries.take tsW).filter (·.owner == some ow)).map
              (fun e => e.wireRows.map (·.rename φ)) =
              ((kR.entries.take tsR).filter (·.owner == some mR)).map (·.wireRows) := by
            refine list_eq_of_flatten_eq_and_lengths_eq ?_ ?_
            · simpa [List.map_map, Function.comp_def, MEntry.wireRows_length] using hlens
            · rw [← List.flatMap_def, ← List.flatMap_def, ← hflat, List.map_flatMap]
          have hjt : j < tsW := by
            by_contra hge
            exact (hW.artifactRows _ hmemW).2 j me (show tsW ≤ j by omega) hj how
          have hmeL : me ∈ (kW.entries.take tsW).filter (·.owner == some ow) :=
            List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
              ⟨j, by rw [List.getElem?_take_of_lt hjt]; exact hj⟩, by simp [how]⟩
          obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hmeL
          have hqR : q < ((kR.entries.take tsR).filter (·.owner == some mR)).length := by
            have := congrArg List.length hEq
            simp only [List.length_map] at this
            omega
          set eR := ((kR.entries.take tsR).filter (·.owner == some mR))[q]'hqR with heR
          have heRrows : eR.wireRows = me.wireRows.map (·.rename φ) := by
            have := congrArg (fun l => l[q]?) hEq
            simp only [List.getElem?_map, List.getElem?_eq_getElem hq,
              List.getElem?_eq_getElem hqR, Option.map_some, Option.some.injEq] at this
            rw [heR, ← this, hqe]
          have heRK : eR ∈ kR.entries :=
            List.mem_of_mem_take (List.mem_filter.mp (List.getElem_mem hqR)).1
          obtain ⟨jR, hjR⟩ := List.mem_iff_getElem?.mp heRK
          -- the receiver entry is an inductive block
          have hrowsMe := hW.base.rows j _ (KM.toK_getElem? hj)
          change RowsOf _ me.decl me.rows at hrowsMe
          change me.decl = _ at hdecl
          rw [hdecl] at hrowsMe
          have hkind := BlockRows.kinds hrowsMe rr hrr
          have hrrR : rr.rename φ ∈ eR.rows :=
            (eR.wireRows_mem_iff _).mp (by rw [heRrows]; exact List.mem_map_of_mem ((me.wireRows_mem_iff _).mpr hrr))
          obtain ⟨np', types', hdR⟩ := rowsOf_inductive_of_kind
            (hR.base.rows jR _ (KM.toK_getElem? hjR)) hrrR (by
              rcases hkind with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hk⟩ | ⟨a1, a2, a3, hk⟩ |
                ⟨a1, a2, a3, a4, a5, a6, a7, hk⟩
              · exact Or.inl ⟨a1, a2, a3.map φ.f, a4, a5, a6, a7.map φ.f, a8, a9,
                  by simp [Row.rename, hk, Kind.rename]⟩
              · exact Or.inr (Or.inl ⟨φ.f a1, a2, a3, by simp [Row.rename, hk, Kind.rename]⟩)
              · exact Or.inr (Or.inr ⟨a1, a2, a3, a4, a5.map (·.rename φ), a6, φ.f a7,
                  by simp [Row.rename, hk, Kind.rename]⟩))
          refine ⟨({ eR with checked := true } : MEntry).toEntry, ?_, ⟨np', types', hdR⟩,
            hrrR, (eR.wireRows_mem_iff _).mp (by rw [heRrows]; exact List.mem_map_of_mem ((me.wireRows_mem_iff _).mpr hrn))⟩
          rw [hpreEq]
          refine List.mem_append_left _ ?_
          change _ ∈ (kR.entries.map fun e => { e with checked := true }).map (·.toEntry)
          exact List.mem_map_of_mem (List.mem_map_of_mem heRK)
      · cases hn'
    · cases hn'
  have hvis := import_spelled_and_deps_visible hW hR hCertW hCertR hclosW hSec hRefs hReal hφ i hi
  have hqp := import_quot_prereq (M_R := M_R) (φ := φ) hW i hi
  have hlitTransfer : ∀ (nm : Name), nm ∈ fixedNames →
      nm ∈ (logical (kW.toK.entries.take idxW)).map (·.name) →
      VisibleAt kW (some M_W.index) nm →
      nm ∈ (logical pre).map (·.name) ∧ VisibleInClosure kExt M_R nm := by
    intro nm hnmFix hmemLog hvW
    obtain ⟨r, hrLog, hrNm⟩ := List.mem_map.mp hmemLog
    have hrAll := (List.mem_filter.mp hrLog).1
    have hrSafe := (List.mem_filter.mp hrLog).2
    have hru : r.unsafeFlag = false := by
      simp at hrSafe; exact hrSafe.1
    have hrp : r.partialFlag = false := by
      simp at hrSafe; exact hrSafe.2
    obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hrAll
    obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
    obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp
      (hW.ownedPrefix idxW _ he (by rw [hown]; rfl) j hji me hj)
    have hownR := KM.ownerOf_of_mem hW hme hre'
    rw [how] at hownR
    have hcl := VisibleAt_some_iff.mp hvW ow (hrNm ▸ hownR)
    rw [hclosW] at hcl
    have hfix : φ.f nm = nm := φ.fixed nm hnmFix
    have hpreLog : logical pre = logical kR.flushed.toK.entries ++
        logical ((new.take i).map (·.toEntry)) := by
      simp [pre, logical, List.flatMap_append, List.filter_append, KM.toK]
    have hnewOwn : ∀ e' ∈ new, e'.owner = some M_R.index := by
      intro e' he'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he'
      rfl
    rcases List.mem_cons.mp hcl with rfl | hcl'
    · have hmeT : me ∈ (kW.entries.take idxW).filter (·.owner == some M_W.index) :=
        List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
          ⟨j, by rw [List.getElem?_take_of_lt hji]; exact hj⟩, by simp [how]⟩
      rw [hpre] at hmeT
      have hnewT : me.renameForImport φ M_R.index ∈ new.take i := by
        rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
          simp [new, List.map_take]]
        exact List.mem_map_of_mem hmeT
      have hrowLog : r.rename φ ∈ logical ((new.take i).map (·.toEntry)) :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr
          ⟨_, List.mem_map_of_mem hnewT, List.mem_map_of_mem hre'⟩, hrSafe⟩
      have hnameEq : (r.rename φ).name = nm := by
        simp [Row.rename, hrNm, hfix]
      refine ⟨?_, ?_⟩
      · rw [hpreLog]
        exact List.mem_map.mpr ⟨r.rename φ, List.mem_append_right _ hrowLog, hnameEq⟩
      · have hrOwn : r ∈ ownEntriesW.flatMap (·.rows) :=
          List.mem_flatMap.mpr ⟨me, List.mem_filter.mpr ⟨hme, by simp [how]⟩, hre'⟩
        have hv1 := visibleInClosure_of_new (kR := kR.flushed) hnewOwn
          (own_row_fresh hSec hReal hφ' r hrOwn) ⟨me.renameForImport φ M_R.index,
            List.mem_of_mem_take hnewT, r.rename φ, List.mem_map_of_mem hre', rfl⟩
        simpa [hrNm, hfix] using hv1
    · obtain ⟨_, hLogR, hvic⟩ := import_strict_closure_visible hW hR hCertW hCertR hSec hRefs hReal
        hφ me hme ow how hcl' r hre'
      have hrowLogR := hLogR hru hrp
      have hnameEq : (r.rename φ).name = nm := by
        simp [Row.rename, hrNm, hfix]
      refine ⟨?_, by simpa [hrNm, hfix] using hvic⟩
      rw [hpreLog]
      exact List.mem_map.mpr ⟨r.rename φ, List.mem_append_left _ hrowLogR, hnameEq⟩
  refine ⟨?_, ?_, hvis.1, hvis.2, hqp, ?_, ?_, ?_⟩
  · rw [he_def]
    exact rowsOf_rename (sp := (ownEntriesW[i]'hiW).spelled) hrowsW hcone hrecE hfresh hSafeRes hquot
  · rw [he_def]
    refine checks_rename hchkW hrecE
      (cone_rename_subset (fun n hn => (hW.spelledVisible idxW _ he n hn).1) hcone hsibs) ?_
    have hndPre : ((allRows pre).map (·.name)).Nodup := by
      rw [hpreEq, allRows, List.flatMap_append, List.map_append, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · have hndR := KM.allRows_names_nodup hR
        rwa [← allRows_flushed] at hndR
      · have hsub : List.Sublist (((new.take i).map (·.toEntry)).flatMap (·.rows))
            (new.flatMap (·.rows)) := by
          rw [List.flatMap_map]
          exact (List.take_sublist i new).flatMap (·.rows)
        exact hnewNames.sublist (hsub.map (·.name))
      · intro a ha b hb hab
        subst hab
        simp only [List.flatMap_map, List.mem_map, List.mem_flatMap] at hb
        obtain ⟨r', ⟨eN, heN, hr'⟩, rfl⟩ := hb
        have heN' : eN ∈ new := List.mem_of_mem_take heN
        obtain ⟨me, hmeO, rfl⟩ := List.mem_map.mp heN'
        obtain ⟨rW, hrW, rfl⟩ := List.mem_map.mp hr'
        exact (own_row_freshName hSec hReal hφ rW (hOwnRow me hmeO rW hrW)).2.1 ha
    have hrowEq : ∀ {x y : Row}, x ∈ allRows pre → y ∈ allRows pre → x.name = y.name → x = y := by
      intro x y hx hy hn
      suffices H : ∀ {L : List Row}, (L.map (·.name)).Nodup → x ∈ L → y ∈ L → x = y from
        H hndPre hx hy
      intro L hndL hxL hyL
      induction L with
      | nil => cases hxL
      | cons a L ih =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hndL
        rcases List.mem_cons.mp hxL with rfl | hxL' <;> rcases List.mem_cons.mp hyL with rfl | hyL'
        · rfl
        · exact absurd (List.mem_map.mpr ⟨y, hyL', hn.symm⟩) hnot
        · exact absurd (List.mem_map.mpr ⟨x, hxL', hn⟩) hnot
        · exact ih hnd' hxL' hyL'
    intro r hr n hn ⟨r', hr'Cone, hr'Name⟩
    have hrL : r ∈ logical (kW.toK.entries.take idxW) := (cone_sublist _ _ _ _).subset hr
    obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hrL).1
    obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
    obtain ⟨hmemN, hvisN⟩ := hW.depsVisible j me hj n
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hre', hn⟩))
    obtain ⟨me_n, hme_n, j_n, hj_n, hjn_lt, r_n, hr_n, hr_n_name⟩ :
        ∃ me_n ∈ kW.entries, ∃ j_n, kW.entries[j_n]? = some me_n ∧ j_n < idxW ∧
          ∃ r_n ∈ me_n.rows, r_n.name = n := by
      rcases hmemN with hmemN | hmemN
      · obtain ⟨r_n, hr_nA, hr_n_name⟩ := List.mem_map.mp hmemN
        obtain ⟨e_n, he_n, hr_n⟩ := List.mem_flatMap.mp hr_nA
        obtain ⟨me_n, hme_n, j_n, hj_n, hj_n_lt, rfl⟩ := mem_toK_take he_n
        exact ⟨me_n, hme_n, j_n, hj_n, Nat.lt_trans hj_n_lt hji, r_n, hr_n, hr_n_name⟩
      · obtain ⟨r_n, hr_n, hr_n_name⟩ := List.mem_map.mp hmemN
        exact ⟨me, hme, j, hj, hji, r_n, hr_n, hr_n_name⟩
    obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp
      (hW.ownedPrefix idxW _ he (by rw [hown]; rfl) j hji me hj)
    obtain ⟨ow_n, how_n⟩ := Option.isSome_iff_exists.mp
      (hW.ownedPrefix idxW _ he (by rw [hown]; rfl) j_n hjn_lt me_n hj_n)
    have hownR : kW.ownerOf r.name = some ow := by
      rw [KM.ownerOf_of_mem hW hme hre', how]
    have hownRn : kW.ownerOf n = some ow_n := by
      rw [← hr_n_name, KM.ownerOf_of_mem hW hme_n hr_n, how_n]
    have hclR : ow ∈ closureOfAt kW M_W.index :=
      VisibleAt_some_iff.mp (cone_in_closure hW he hown r hr) ow hownR
    have hclRn : ow_n ∈ closureOf kW M_W :=
      (hclosW ow_n).mp (closureOfAt_trans hW hclR
        (VisibleAt_some_iff.mp (how ▸ hvisN) ow_n hownRn))
    have hrnPre : r_n.rename φ ∈ allRows pre := by
      rcases List.mem_cons.mp hclRn with rfl | hcl'
      · have hmeT : me_n ∈ (kW.entries.take idxW).filter (·.owner == some M_W.index) :=
          List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
            ⟨j_n, by rw [List.getElem?_take_of_lt hjn_lt]; exact hj_n⟩, by simp [how_n]⟩
        rw [hpre] at hmeT
        have hnew : me_n.renameForImport φ M_R.index ∈ new.take i := by
          rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
            simp [new, List.map_take]]
          exact List.mem_map_of_mem hmeT
        rw [hpreEq]
        exact List.mem_flatMap.mpr ⟨(me_n.renameForImport φ M_R.index).toEntry,
          List.mem_append_right _ (List.mem_map_of_mem hnew), List.mem_map_of_mem hr_n⟩
      · have hAll := (import_strict_closure_visible hW hR hCertW hCertR hSec hRefs hReal hφ
          me_n hme_n ow_n how_n hcl' r_n hr_n).1
        rw [hpreEq, allRows, List.flatMap_append]
        exact List.mem_append_left _ hAll
    have hr'L : r' ∈ logical pre := (cone_sublist _ _ _ _).subset hr'Cone
    obtain ⟨hr'A, hr'Safe⟩ := List.mem_filter.mp hr'L
    have heqRow : r_n.rename φ = r' :=
      hrowEq hrnPre hr'A (by simp [Row.rename, hr_n_name, hr'Name])
    have hrnSafe : (!r_n.unsafeFlag && !r_n.partialFlag) = true := by
      have h' : (!(r_n.rename φ).unsafeFlag && !(r_n.rename φ).partialFlag) = true :=
        heqRow ▸ hr'Safe
      simpa [Row.rename] using h'
    have hrnLog : r_n ∈ logical (kW.toK.entries.take idxW) := by
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨me_n.toEntry, ?_, hr_n⟩, hrnSafe⟩
      refine List.mem_iff_getElem?.mpr ⟨j_n, ?_⟩
      rw [List.getElem?_take_of_lt hjn_lt]
      exact KM.toK_getElem? hj_n
    exact ⟨r_n, cone_closed_refs hr (hr_n_name ▸ hn) hrnLog, hr_n_name⟩
  · intro np types hd hsafe
    rw [he_def] at hd ⊢
    cases hdw : (ownEntriesW[i]'hiW).decl <;> simp [MEntry.renameForImport, Decl.rename, hdw] at hd
    rename_i npW typesW
    obtain ⟨rfl, rfl⟩ := hd
    have hsafeW : (typesW.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true := by
      simpa [List.all_map, IndDecl.rename, CtorDecl.rename, Function.comp_def] using hsafe
    have hrefsW := hW.base.refsInCone idxW _ (KM.toK_getElem? he) npW typesW hdw hsafeW
    have hspFixed : (ownEntriesW[i]'hiW).spelled ⊆ fixedNames :=
      fun n hn => (hW.spelledVisible idxW _ he n hn).1
    have hconeNil : ∀ r ∈ cone (ownEntriesW[i]'hiW).spelled (kW.toK.entries.take idxW)
        (ownEntriesW[i]'hiW).decl List.nil,
        r.rename φ ∈ cone (ownEntriesW[i]'hiW).spelled pre
          ((ownEntriesW[i]'hiW).decl.rename φ) List.nil := by
      have := cone_rename_subset (rs := List.nil) hspFixed
        (fun r hr => hcone r (cone_nil_subset r hr))
        (fun r hr => hsibs r (cone_nil_subset r hr))
      simpa only [List.map_nil] using this
    intro r' hr' n' hn'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    rw [Row.refs_rename] at hn'
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hn'
    rcases hrefsW r hr n hn with h1 | h2 | h3 | ⟨row, hrow, rfl⟩
    · left
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp h1
      exact List.mem_map.mpr ⟨r₀.rename φ, List.mem_map_of_mem hr₀, rfl⟩
    · right; left
      change φ.f n ∈ ((ownEntriesW[i]'hiW).decl.rename φ).mentions
      rw [Decl.mentions_rename]
      exact List.mem_map_of_mem h2
    · right; right; left
      rw [φ.fixed n (hspFixed h3)]
      exact h3
    · right; right; right
      exact ⟨row.rename φ, hconeNil row hrow, rfl⟩
  · intro hnat nm hnm
    have hnatW : ∃ r ∈ (ownEntriesW[i]'hiW).rows, r.safe = true ∧ RowHasNatTree r := by
      rw [he_def] at hnat
      obtain ⟨r', hr', hsafe', h2⟩ := hnat
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      exact ⟨r, hr, hsafe', (RowHasNatTree_rename φ r).mp h2⟩
    have hst := hW.natLitSafe idxW _ he hnatW nm hnm
    rw [hown] at hst
    exact hlitTransfer nm (natLitNames_subset_fixedNames nm hnm) hst.1 hst.2
  · intro hstr nm hnm
    have hstrW : ∃ r ∈ (ownEntriesW[i]'hiW).rows, r.safe = true ∧ RowHasStrTree r := by
      rw [he_def] at hstr
      obtain ⟨r', hr', hsafe', h2⟩ := hstr
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      exact ⟨r, hr, hsafe', (RowHasStrTree_rename φ r).mp h2⟩
    have hst := hW.strLitSafe idxW _ he hstrW nm hnm
    rw [hown] at hst
    exact hlitTransfer nm (strLitNames_subset_fixedNames nm hnm) hst.1 hst.2

/-- Every reserved-name row (`isReservedName r.name = true`) in the renamed imported entries
`new := (kW.entries.filter (·.owner == some M_W.index)).map (MEntry.renameForImport φ M_R.index)` is
safe (`r.unsafeFlag = false ∧ r.partialFlag = false`).
Proof idea: every reserved name lies in `fixedNames` (`isReservedName_mem_fixedNames`), so `φ.fixed`
and `φ.inj` force `rW.name = r.name`; `hW.base.rows` and `rowsOf_reservedOK` give `ReservedOK` on
`rW`, and `ReservedOK.safe_of_isReservedName` yields safety, which `Row.rename` preserves. -/
theorem import_reserved_safe {kW : KM} {M_W M_R : ModuleArg} {φ : Renaming}
    (hW : KM.Inv kW) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ e ∈ new, ∀ r ∈ e.rows, isReservedName r.name = true →
      r.unsafeFlag = false ∧ r.partialFlag = false := by
  intro ownEntriesW new e he r hr hres
  obtain ⟨eW, heW, rfl⟩ := List.mem_map.mp he
  obtain ⟨rW, hrW, rfl⟩ := List.mem_map.mp hr
  have hmemW : eW ∈ kW.entries := (List.mem_filter.mp heW).1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmemW
  have hnameEq : rW.name = φ.f rW.name := by
    have hfix : φ.f (φ.f rW.name) = φ.f rW.name := φ.fixed _ (isReservedName_mem_fixedNames hres)
    exact (φ.inj hfix).symm
  have hresW : isReservedName rW.name = true := by rw [hnameEq]; exact hres
  obtain ⟨_, hok⟩ := rowsOf_reservedOK (hW.base.rows i _ (KM.toK_getElem? hi)) rW hrW
  exact hok.safe_of_isReservedName hresW

/-- End-to-end certified module import theorem:
from a certified writer `kW` and receiver `kR` realizing the same `ASection`, produces the total
injective renaming `φ : Renaming` and imported entries `new` whose rows match `new_R` and whose
installation preserves `KM.Inv`.
Proof idea: obtain `φ` from `deps_correspond` + `renaming_of_partial`, apply `import_realized_transfer`,
`import_noncopy_transfer`, `import_entries_valid`, and `KM.inv_importModule`. -/
theorem importModule_sound {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {hhash : Digest} {σ_M : ASection} {ν_R : Nat → Name}
    {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR) (hviewR : kR.view = none) (hnoR : NoUnowned kR)
    (hfR : kR.toK.FlushOK)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hWMod : ∀ e ∈ kW.entries, e.owner = some M_W.index → e.checked = true)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hnoncopy : ∀ e ∈ new_R, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    ∃ φ : Renaming,
      let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
      new.flatMap (·.wireRows) = new_R.flatMap (·.wireRows) ∧
      KM.Inv { kR.flushed with
        entries := kR.flushed.entries ++ new
        artifacts := (M_R.index, kR.flushed.entries.length + new.length,
          ⟨M_R.name, hhash, M_R.toolchain, σ_M.provenance, M_R.imports.map Prod.fst,
            rowNamesOf new⟩) :: kR.artifacts } := by
  intro ownEntriesW
  have hRefsK : RefsInstalled kR M_R σ_M := hRefs
  have hRealK := Realized.of_flushed hReal
  obtain ⟨hpb, _, hφ3, hrec4⟩ := deps_correspond hW hR hCertW hCertR hSec hRefsK hRealK
  obtain ⟨φ, hext, _⟩ := renaming_of_partial hpb (rs := ownEntriesW.flatMap (·.wireRows)) hrec4
  have hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2 := hext
  have hflat := (hφ3 φ hext).2
  refine ⟨φ, ?_, ?_⟩
  · rw [← hflat]
    simp [MEntry.wireRows_renameForImport, List.flatMap_map, List.map_flatMap, ownEntriesW]
  · exact KM.inv_importModule hR hviewR hnoR hfR hRefs
      (import_realized_transfer hSec hReal hflat)
      (import_noncopy_transfer hflat hnoncopy)
      (import_entries_valid hW hR hCertW hCertR hWMod hclosW hSec hRefs hReal hφ)

end Model
