module

public import Model.Module.Cone

/-!
# Artifact closure correspondence and partial-bijection extension: Lemmas D and D′

- **Lemma D′ (`renaming_of_partial`):** Any finite partial bijection `pairs : List (Name × Name)`
  that fixes `dom ∩ fixedNames` and maps no non-fixed name into `fixedNames` extends constructively
  to a total injective `φ : Renaming` (in fact a finite-support permutation), preserving `RecStable`
  on any row list whose recursor rows and base types lie in `pairs` with matching suffixes.
- **Lemma D (`deps_correspond`):** Given writer `k_W`, receiver `k_R`, a deterministic section
  registry `secOfHash : Digest → Option ASection` (supplied under `¬ HasBlake3Collision` in M6d),
  `SectionOf k_W M_W σ_M`, `RefsInstalled k_R M_R σ_M`, and `Realized k_R M_R σ_M ν_R new_R`,
  constructs a single injective finite partial bijection `pairs` aligning every module in `M_W`'s
  import closure with its matching module in `M_R`'s closure (consistent across overlapping
  diamonds) plus `M_W`'s own rows with `ν_R`, so that every `φ : Renaming` extending `pairs`
  transports every row in the closure and every row of `M_W` on the nose with `RecStable`.
-/

@[expose] public section

namespace Model

/-! ### Finite partial bijections and Lemma D′ (`renaming_of_partial`) -/

/-- A finite partial bijection on `Name` that fixes `fixedNames` on its domain and maps no non-fixed
name into `fixedNames`. -/
structure PartialBij (pairs : List (Name × Name)) : Prop where
  domNodup : (pairs.map Prod.fst).Nodup
  ranNodup : (pairs.map Prod.snd).Nodup
  fixesFixed : ∀ p ∈ pairs, p.1 ∈ fixedNames → p.2 = p.1
  avoidsFixed : ∀ p ∈ pairs, p.1 ∉ fixedNames → p.2 ∉ fixedNames

/-- Look up the image of `n` in an association list `pairs`. -/
def assocLookup (pairs : List (Name × Name)) (n : Name) : Option Name :=
  (pairs.find? (fun p => p.1 == n)).map Prod.snd

/-- Constructive finite-support permutation extending `pairs`: maps `D` to `R` via `pairs`, maps
`R \ D` bijectively to `D \ R` via `rOnly.zip dOnly`, and fixes everything else. -/
def extendPartialFn (pairs : List (Name × Name)) (n : Name) : Name :=
  match assocLookup pairs n with
  | some y => y
  | none =>
      let dom := (pairs.map Prod.fst).filter (fun x => !fixedNames.contains x)
      let ran := (pairs.map Prod.snd).filter (fun y => !fixedNames.contains y)
      let dOnly := dom.filter (fun x => !ran.contains x)
      let rOnly := ran.filter (fun y => !dom.contains y)
      match assocLookup (rOnly.zip dOnly) n with
      | some y => y
      | none => n

theorem assocLookup_of_mem {pairs : List (Name × Name)} (hnd : (pairs.map Prod.fst).Nodup)
    {x y : Name} (hmem : (x, y) ∈ pairs) :
    assocLookup pairs x = some y := by
  unfold assocLookup
  cases hf : pairs.find? (·.1 == x) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf _ hmem
    simp at this
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hpx : p.1 = x := by
      simpa using List.find?_some (p := fun p : Name × Name => p.1 == x) hf
    have := List.inj_on_of_nodup_map hnd hp hmem hpx
    subst this
    rfl

theorem assocLookup_eq_some_iff {pairs : List (Name × Name)} (hnd : (pairs.map Prod.fst).Nodup)
    {x y : Name} :
    assocLookup pairs x = some y ↔ (x, y) ∈ pairs := by
  refine ⟨fun h => ?_, assocLookup_of_mem hnd⟩
  unfold assocLookup at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hpx : p.1 = x := by
    simpa using List.find?_some (p := fun p : Name × Name => p.1 == x) hp
  have hmem := List.mem_of_find?_eq_some hp
  rw [← hpx]
  exact hmem

/-- `dOnly` and `rOnly` have equal length because `dom` and `ran` are `Nodup` lists of equal length.
Proof idea: both `|dom \ ran| + |dom ∩ ran| = |dom|` and `|ran \ dom| + |ran ∩ dom| = |ran|`, and
the intersection filters have equal length (same membership, both `Nodup`). -/
theorem filter_diff_length_eq {dom ran : List Name}
    (hd : dom.Nodup) (hr : ran.Nodup) (hlen : dom.length = ran.length) :
    (dom.filter fun x => !ran.contains x).length =
      (ran.filter fun y => !dom.contains y).length := by
  classical
  have e1 : (dom.filter fun x => !ran.contains x).length = (dom.toFinset \ ran.toFinset).card := by
    rw [← List.toFinset_card_of_nodup (hd.filter _)]
    congr 1
    ext x
    simp
  have e2 : (ran.filter fun y => !dom.contains y).length = (ran.toFinset \ dom.toFinset).card := by
    rw [← List.toFinset_card_of_nodup (hr.filter _)]
    congr 1
    ext x
    simp
  have h1 := Finset.card_sdiff_add_card_inter dom.toFinset ran.toFinset
  have h2 := Finset.card_sdiff_add_card_inter ran.toFinset dom.toFinset
  rw [Finset.inter_comm] at h2
  rw [List.toFinset_card_of_nodup hd] at h1
  rw [List.toFinset_card_of_nodup hr] at h2
  rw [e1, e2]
  omega

/-! ### Proof helpers for `extendPartialFn` -/

/-- Non-fixed domain names of `pairs`. -/
def pbDom (pairs : List (Name × Name)) : List Name :=
  (pairs.map Prod.fst).filter (fun x => !fixedNames.contains x)

/-- Non-fixed range names of `pairs`. -/
def pbRan (pairs : List (Name × Name)) : List Name :=
  (pairs.map Prod.snd).filter (fun y => !fixedNames.contains y)

def pbDOnly (pairs : List (Name × Name)) : List Name :=
  (pbDom pairs).filter (fun x => !(pbRan pairs).contains x)

def pbROnly (pairs : List (Name × Name)) : List Name :=
  (pbRan pairs).filter (fun y => !(pbDom pairs).contains y)

theorem extendPartialFn_eq (pairs : List (Name × Name)) (n : Name) :
    extendPartialFn pairs n =
      match assocLookup pairs n with
      | some y => y
      | none =>
        match assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) n with
        | some y => y
        | none => n := rfl

theorem assocLookup_eq_none_iff {pairs : List (Name × Name)} {x : Name} :
    assocLookup pairs x = none ↔ x ∉ pairs.map Prod.fst := by
  unfold assocLookup
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp only [beq_iff_eq, List.mem_map]
  constructor
  · rintro h ⟨p, hp, rfl⟩
    exact h p hp rfl
  · intro h p hp hpx
    exact h ⟨p, hp, hpx⟩

theorem PartialBij.fixed_iff {pairs : List (Name × Name)} (hp : PartialBij pairs)
    {p : Name × Name} (hmem : p ∈ pairs) : p.1 ∈ fixedNames ↔ p.2 ∈ fixedNames := by
  constructor
  · intro h
    rw [hp.fixesFixed p hmem h]
    exact h
  · intro h
    by_contra hn
    exact hp.avoidsFixed p hmem hn h

theorem PartialBij.dom_ran_length {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    (pbDom pairs).length = (pbRan pairs).length := by
  unfold pbDom pbRan
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 1
  refine List.filter_congr fun p hmem => ?_
  simp only [Function.comp_apply]
  have := hp.fixed_iff hmem
  by_cases h1 : p.1 ∈ fixedNames
  · simp [h1, this.mp h1]
  · have h2 : p.2 ∉ fixedNames := fun h => h1 (this.mpr h)
    simp [h1, h2]

theorem PartialBij.only_length {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    (pbROnly pairs).length = (pbDOnly pairs).length :=
  (filter_diff_length_eq (hp.domNodup.filter _) (hp.ranNodup.filter _) hp.dom_ran_length).symm

theorem pbROnly_nodup {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    (pbROnly pairs).Nodup := (hp.ranNodup.filter _).filter _

theorem pbDOnly_nodup {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    (pbDOnly pairs).Nodup := (hp.domNodup.filter _).filter _

theorem mem_pbDOnly {pairs : List (Name × Name)} {x : Name} :
    x ∈ pbDOnly pairs ↔ x ∈ pairs.map Prod.fst ∧ x ∉ fixedNames ∧ x ∉ pbRan pairs := by
  simp [pbDOnly, pbDom]
  tauto

theorem mem_pbROnly {pairs : List (Name × Name)} {y : Name} :
    y ∈ pbROnly pairs ↔ y ∈ pairs.map Prod.snd ∧ y ∉ fixedNames ∧ y ∉ pbDom pairs := by
  simp [pbROnly, pbRan]
  tauto

theorem mem_pbRan {pairs : List (Name × Name)} {y : Name} :
    y ∈ pbRan pairs ↔ y ∈ pairs.map Prod.snd ∧ y ∉ fixedNames := by
  simp [pbRan]

theorem mem_pbDom {pairs : List (Name × Name)} {x : Name} :
    x ∈ pbDom pairs ↔ x ∈ pairs.map Prod.fst ∧ x ∉ fixedNames := by
  simp [pbDom]

/-- Lookup in the complementary zip lands in `pbDOnly` from `pbROnly`. -/
theorem zipLookup_some {pairs : List (Name × Name)} (hp : PartialBij pairs) {n y : Name}
    (h : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) n = some y) :
    (n, y) ∈ (pbROnly pairs).zip (pbDOnly pairs) ∧ n ∈ pbROnly pairs ∧ y ∈ pbDOnly pairs := by
  have hnd : (((pbROnly pairs).zip (pbDOnly pairs)).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by rw [hp.only_length])]
    exact pbROnly_nodup hp
  have hmem := (assocLookup_eq_some_iff hnd).mp h
  exact ⟨hmem, List.of_mem_zip hmem⟩

theorem zipLookup_none {pairs : List (Name × Name)} (hp : PartialBij pairs) {n : Name}
    (h : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) n = none) : n ∉ pbROnly pairs := by
  rw [assocLookup_eq_none_iff, List.map_fst_zip (by rw [hp.only_length])] at h
  exact h

/-- `extendPartialFn pairs` is injective whenever `PartialBij pairs`.
Proof idea: case split on the three branches (`assocLookup pairs`, `assocLookup (rOnly.zip dOnly)`,
and identity). Their images are `ran ∪ (dom ∩ fixed)`, `dOnly = dom \ ran`, and the complement of
`dom ∪ ran`, which are pairwise disjoint, and each branch is injective (`ranNodup` on the first,
`dOnly.Nodup` on the second via `filter_diff_length_eq`, identity on the third). -/
theorem extendPartialFn_inj {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    Function.Injective (extendPartialFn pairs) := by
  intro a b hab
  rw [extendPartialFn_eq, extendPartialFn_eq] at hab
  have hsndInj : ∀ {a b y : Name}, (a, y) ∈ pairs → (b, y) ∈ pairs → a = b := by
    intro a b y ha hb
    have := List.inj_on_of_nodup_map hp.ranNodup ha hb rfl
    simp only [Prod.mk.injEq] at this
    exact this.1
  have hzsnd : (((pbROnly pairs).zip (pbDOnly pairs)).map Prod.snd).Nodup := by
    rw [List.map_snd_zip (by rw [hp.only_length])]
    exact pbDOnly_nodup hp
  -- image of the first branch is not in `pbDOnly`
  have h12 : ∀ {a y : Name}, (a, y) ∈ pairs → y ∉ pbDOnly pairs := by
    intro a y ha hy
    obtain ⟨_, hyf, hyR⟩ := mem_pbDOnly.mp hy
    exact hyR (mem_pbRan.mpr ⟨List.mem_map_of_mem (f := Prod.snd) ha, hyf⟩)
  -- image of the first branch is not a fixed point outside the domain and `pbROnly`
  have h13 : ∀ {a b : Name}, (a, b) ∈ pairs → b ∉ pairs.map Prod.fst → b ∉ pbROnly pairs →
      False := by
    intro a b hab hbD hbR
    by_cases hbf : b ∈ fixedNames
    · have haf : a ∈ fixedNames := (hp.fixed_iff hab).mpr hbf
      have := hp.fixesFixed _ hab haf
      simp only at this
      subst this
      exact hbD (List.mem_map_of_mem (f := Prod.fst) hab)
    · exact hbR (mem_pbROnly.mpr ⟨List.mem_map_of_mem (f := Prod.snd) hab, hbf,
        fun h => hbD (mem_pbDom.mp h).1⟩)
  -- image of the second branch is in the domain
  have h23 : ∀ {y : Name}, y ∈ pbDOnly pairs → y ∈ pairs.map Prod.fst :=
    fun hy => (mem_pbDOnly.mp hy).1
  cases ha : assocLookup pairs a with
  | some ya =>
    have hamem := (assocLookup_eq_some_iff hp.domNodup).mp ha
    cases hb : assocLookup pairs b with
    | some yb =>
      have hbmem := (assocLookup_eq_some_iff hp.domNodup).mp hb
      simp only [ha, hb] at hab
      subst hab
      exact hsndInj hamem hbmem
    | none =>
      have hbD := assocLookup_eq_none_iff.mp hb
      cases hzb : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) b with
      | some yb =>
        simp only [ha, hb, hzb] at hab
        subst hab
        exact absurd (zipLookup_some hp hzb).2.2 (h12 hamem)
      | none =>
        simp only [ha, hb, hzb] at hab
        subst hab
        exact (h13 hamem hbD (zipLookup_none hp hzb)).elim
  | none =>
    have haD := assocLookup_eq_none_iff.mp ha
    cases hb : assocLookup pairs b with
    | some yb =>
      have hbmem := (assocLookup_eq_some_iff hp.domNodup).mp hb
      cases hza : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) a with
      | some ya =>
        simp only [ha, hb, hza] at hab
        subst hab
        exact absurd (zipLookup_some hp hza).2.2 (h12 hbmem)
      | none =>
        simp only [ha, hb, hza] at hab
        subst hab
        exact (h13 hbmem haD (zipLookup_none hp hza)).elim
    | none =>
      have hbD := assocLookup_eq_none_iff.mp hb
      cases hza : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) a with
      | some ya =>
        have hza' := zipLookup_some hp hza
        cases hzb : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) b with
        | some yb =>
          have hzb' := zipLookup_some hp hzb
          simp only [ha, hb, hza, hzb] at hab
          subst hab
          have := List.inj_on_of_nodup_map hzsnd hza'.1 hzb'.1 rfl
          simp only [Prod.mk.injEq] at this
          exact this.1
        | none =>
          simp only [ha, hb, hza, hzb] at hab
          subst hab
          exact absurd (h23 hza'.2.2) hbD
      | none =>
        cases hzb : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) b with
        | some yb =>
          have hzb' := zipLookup_some hp hzb
          simp only [ha, hb, hza, hzb] at hab
          subst hab
          exact absurd (h23 hzb'.2.2) haD
        | none =>
          simp only [ha, hb, hza, hzb] at hab
          exact hab

/-- `extendPartialFn pairs` fixes every `n ∈ fixedNames`.
Proof idea: if `assocLookup pairs n = some y`, `hp.fixesFixed` gives `y = n`; otherwise `n ∉ rOnly`
because `ran` excludes `fixedNames`, so `extendPartialFn` returns `n`. -/
theorem extendPartialFn_fixed {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    ∀ n ∈ fixedNames, extendPartialFn pairs n = n := by
  intro n hn
  rw [extendPartialFn_eq]
  cases ha : assocLookup pairs n with
  | some y =>
    have hmem := (assocLookup_eq_some_iff hp.domNodup).mp ha
    exact hp.fixesFixed _ hmem hn
  | none =>
    cases hz : assocLookup ((pbROnly pairs).zip (pbDOnly pairs)) n with
    | some y => exact absurd hn (mem_pbROnly.mp (zipLookup_some hp hz).2.1).2.1
    | none => rfl

/-- **Lemma D′ (`renaming_of_partial`).** Every finite partial bijection `pairs` preserving
`fixedNames` extends to a total injective `φ : Renaming`, and satisfies `RecStable φ rs` whenever
every recursor row of `rs` and its generating base name lie in `pairs` with matching suffix.
Proof idea: build `φ := ⟨extendPartialFn pairs, extendPartialFn_inj hp, extendPartialFn_fixed hp⟩`;
extension follows from `assocLookup_of_mem`, and `RecStable` follows immediately from `hrec`. -/
theorem renaming_of_partial {pairs : List (Name × Name)} (hp : PartialBij pairs)
    {rs : List Row}
    (hrec : ∀ r ∈ rs,
      (∃ p i m mi rules k T, r.kind = .recursor p i m mi rules k T) →
      ∀ base s, r.name = .str base s →
        ∃ r' base', (r.name, r') ∈ pairs ∧ (base, base') ∈ pairs ∧ r' = .str base' s) :
    ∃ φ : Renaming, (∀ p ∈ pairs, φ.f p.1 = p.2) ∧ RecStable φ rs := by
  refine ⟨⟨extendPartialFn pairs, extendPartialFn_inj hp, extendPartialFn_fixed hp⟩, ?_, ?_⟩
  · intro p hpm
    change extendPartialFn pairs p.1 = p.2
    rw [extendPartialFn_eq, assocLookup_of_mem hp.domNodup hpm]
  · intro r hr hrec' base s hn
    obtain ⟨r', base', hr', hbase, rfl⟩ := hrec r hr hrec' base s hn
    change extendPartialFn pairs r.name = .str (extendPartialFn pairs base) s
    rw [extendPartialFn_eq, assocLookup_of_mem hp.domNodup hr', extendPartialFn_eq,
      assocLookup_of_mem hp.domNodup hbase]

/-! ### Certified installed-artifact registry and Lemma D (`deps_correspond`) -/

/-- Every installed artifact in `k` corresponds to its abstract section in `secOfHash`:
manifest metadata, direct/referenced imports, row instantiation, `FixedPreserving`, and
`RefsInBounds` all match `σ`. (Discharged by `CertReg` under `¬ HasBlake3Collision` in M6d.) -/
def ArtifactsCertified (secOfHash : Digest → Option ASection) (k : KM) : Prop :=
  ∀ idx ts art, (idx, ts, art) ∈ k.artifacts →
    ∃ σ : ASection,
      secOfHash art.hash = some σ ∧
      art.name = σ.name ∧
      List.Forall₂
        (fun (d : ModIdx) (dir : String × Digest) =>
          ∃ dart, k.artifactOf d = some dart ∧ dart.name = dir.1 ∧ dart.hash = dir.2)
        art.direct σ.direct ∧
      (σ.referenced.map Prod.fst).Nodup ∧
      (∀ p ∈ σ.referenced,
        ∃ ridx rart, ridx ∈ closureReach k.artifacts art.direct ∧
          k.artifactOf ridx = some rart ∧ rart.name = p.1 ∧ rart.hash = p.2) ∧
      RefsInBounds k σ ∧
      let ownEntries := (k.entries.take ts).filter (·.owner == some idx)
      let ownRows := ownEntries.flatMap (·.wireRows)
      let ownFn : Nat → Name := fun i => (art.rows[i]?).getD .anonymous
      ownRows = σ.inst ownFn (depRowOf k σ) ∧
      σ.blocks.map (·.length) = ownEntries.map (·.rows.length) ∧
      art.rows.length = σ.rowCount ∧
      FixedPreserving σ ownFn

/-! ### Proof helpers for Lemma D -/

theorem KM.artifactOf_some {k : KM} {idx : ModIdx} {art : Installed}
    (h : k.artifactOf idx = some art) : ∃ ts, (idx, ts, art) ∈ k.artifacts := by
  unfold KM.artifactOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hp1 : p.1 = idx := by
    simpa using List.find?_some (p := fun p : ModIdx × Nat × Installed => p.1 == idx) hp
  obtain ⟨a, b, c⟩ := p
  simp only at hp1
  subst hp1
  exact ⟨b, List.mem_of_find?_eq_some hp⟩

theorem KM.artifactOf_of_mem {k : KM} (hnd : (k.artifacts.map Prod.fst).Nodup) {idx : ModIdx}
    {ts : Nat} {art : Installed} (hp : (idx, ts, art) ∈ k.artifacts) :
    k.artifactOf idx = some art := by
  unfold KM.artifactOf
  cases hf : k.artifacts.find? (fun p => p.1 == idx) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf _ hp
    simp at this
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hq1 : q.1 = idx := by
      simpa using List.find?_some (p := fun p : ModIdx × Nat × Installed => p.1 == idx) hf
    have := List.inj_on_of_nodup_map hnd hq hp hq1
    subst this
    rfl

theorem forall₂_align {α β γ : Type} {R : α → γ → Prop} {S : β → γ → Prop} :
    ∀ {l₁ : List α} {l₃ : List γ} {l₂ : List β}, List.Forall₂ R l₁ l₃ → List.Forall₂ S l₂ l₃ →
      ∀ x ∈ l₁, ∃ z y, R x z ∧ y ∈ l₂ ∧ S y z
  | _, _, _, .nil, _, x, hx => by cases hx
  | _, _, _, .cons hxz hrest, .cons hyz hrest2, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, _, hxz, List.mem_cons_self .., hyz⟩
    · obtain ⟨z, y, h1, h2, h3⟩ := forall₂_align hrest hrest2 x hx
      exact ⟨z, y, h1, List.mem_cons_of_mem _ h2, h3⟩

/-- For a matched module `(idxW, artW)` in `k_W` and `(idxR, artR)` in `k_R` with the same hash,
every module in `artW`'s transitive closure matches a unique module in `artR`'s transitive closure
with the same `(name, hash)` and equal row counts.
Proof idea: structural induction on the topological suffix of `k_W.artifacts` (`hW.artifactsClosed`).
Equal hashes give equal `ASection` via `secOfHash`, so `σ.direct` aligns direct imports pairwise by
`List.Forall₂`, and `hR.artifactsNodup` makes the matched `idxR` unique by module name. -/
theorem closure_modules_correspond {secOfHash : Digest → Option ASection} {kW kR : KM}
    (hW : KM.Inv kW)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    {idxW idxR : ModIdx} {artW artR : Installed}
    (hArtW : kW.artifactOf idxW = some artW) (hArtR : kR.artifactOf idxR = some artR)
    (hHash : artW.hash = artR.hash) :
    ∀ mW ∈ closureReach kW.artifacts ([idxW]),
      ∃ mR aW aR,
        mR ∈ closureReach kR.artifacts ([idxR]) ∧
        kW.artifactOf mW = some aW ∧
        kR.artifactOf mR = some aR ∧
        aW.name = aR.name ∧
        aW.hash = aR.hash ∧
        aW.rows.length = aR.rows.length := by
  intro mW hmW
  refine closureReach_ind (P := fun mW => ∃ mR aW aR,
      mR ∈ closureReach kR.artifacts ([idxR]) ∧ kW.artifactOf mW = some aW ∧
      kR.artifactOf mR = some aR ∧ aW.name = aR.name ∧ aW.hash = aR.hash ∧
      aW.rows.length = aR.rows.length) ?_ ?_ mW hmW
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    obtain ⟨tsW, hmemW⟩ := KM.artifactOf_some hArtW
    obtain ⟨tsR, hmemR⟩ := KM.artifactOf_some hArtR
    obtain ⟨σW, hσW, hnW, _, _, _, _, _, _, hlW, _⟩ := hCertW _ _ _ hmemW
    obtain ⟨σR, hσR, hnR, _, _, _, _, _, _, hlR, _⟩ := hCertR _ _ _ hmemR
    rw [hHash, hσR] at hσW
    cases hσW
    exact ⟨idxR, artW, artR, closureReach_self _ _ (List.mem_singleton_self _), hArtW, hArtR,
      hnW.trans hnR.symm, hHash, hlW.trans hlR.symm⟩
  · rintro m ts art d hart ⟨mR, aW, aR, hmR, haW, haR, _, hh, _⟩ hd
    rw [KM.artifactOf_of_mem hW.artifactsNodup.1 hart] at haW
    cases haW
    obtain ⟨tsR, hmemR⟩ := KM.artifactOf_some haR
    obtain ⟨σW, hσW, _, hdirW, _, _, _, _, _, _, _⟩ := hCertW _ _ _ hart
    obtain ⟨σR, hσR, _, hdirR, _, _, _, _, _, _, _⟩ := hCertR _ _ _ hmemR
    rw [hh, hσR] at hσW
    cases hσW
    obtain ⟨z, dR, ⟨dart, hdart, hdn, hdh⟩, hdR, ⟨dartR, hdartR, hdnR, hdhR⟩⟩ :=
      forall₂_align hdirW hdirR d hd
    obtain ⟨tsd, hmemd⟩ := KM.artifactOf_some hdart
    obtain ⟨tsdR, hmemdR⟩ := KM.artifactOf_some hdartR
    obtain ⟨σd, hσd, _, _, _, _, _, _, _, hld, _⟩ := hCertW _ _ _ hmemd
    obtain ⟨σdR, hσdR, _, _, _, _, _, _, _, hldR, _⟩ := hCertR _ _ _ hmemdR
    have hhash : dart.hash = dartR.hash := hdh.trans hdhR.symm
    rw [hhash, hσdR] at hσd
    cases hσd
    exact ⟨dR, dart, dartR, closureReach_closed hmR hmemR hdR, hdart, hdartR,
      hdn.trans hdnR.symm, hhash, hld.trans hldR.symm⟩

/-- For any two matched closures (e.g., from `RefsInstalled` on `σ_M`'s direct imports), matching
modules by logical name yields a canonical list of matched artifact pairs with distinct indices on
both sides.
Proof idea: filter `kW.artifacts` to modules in `closureOf' kW (M_W.imports.map Prod.fst)` and pair
each with its unique name-matched artifact in `kR.artifacts` (guaranteed in `closureOf' kR ...` by
`closure_modules_correspond` applied to each direct import pair in `M_W.imports` / `M_R.imports`). -/
def matchedClosurePairs (kW kR : KM) (importsW : List ModIdx) : List (Installed × Installed) :=
  (kW.artifacts.filter fun p => (closureOf' kW importsW).contains p.1).filterMap fun p =>
    (kR.artifactByName p.2.2.name).map fun (_, aR) => (p.2.2, aR)

/-- Concrete partial-map pair list built by Lemma D: all zipped row-name pairs across matched
artifacts in the import closure, followed by `M_W`'s own row names zipped with `ν_R`. -/
def correspPairs (kW kR : KM) (M_W : ModuleArg) (σ_M : ASection) (ν_R : Nat → Name) :
    List (Name × Name) :=
  let depPairs := (matchedClosurePairs kW kR (M_W.imports.map Prod.fst)).flatMap fun (aW, aR) =>
    aW.rows.zip aR.rows
  let ownRowsW := (kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)
  let ownNamesW := ownRowsW.map (·.name)
  let ownNamesR := (List.finRange σ_M.rowCount).map fun i => ν_R i.val
  depPairs ++ ownNamesW.zip ownNamesR

/-! ### Proof helpers for Lemma D: matching closures -/

theorem closureReach_seed_split {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    {m : ModIdx} (hm : m ∈ closureReach arts seeds) : ∃ s ∈ seeds, m ∈ closureReach arts ([s]) :=
  closureReach_ind (P := fun m => ∃ s ∈ seeds, m ∈ closureReach arts ([s]))
    (fun x hx => ⟨x, hx, closureReach_self _ _ (List.mem_singleton_self _)⟩)
    (fun _ _ _ _ hart ⟨s, hs, hm⟩ hd => ⟨s, hs, closureReach_closed hm hart hd⟩) m hm

theorem KM.artifactByName_of_mem {k : KM} (hnd : (k.artifacts.map fun p => p.2.2.name).Nodup)
    {idx : ModIdx} {ts : Nat} {art : Installed} (hp : (idx, ts, art) ∈ k.artifacts) :
    k.artifactByName art.name = some (idx, art) := by
  unfold KM.artifactByName
  cases hf : k.artifacts.find? (fun p => p.2.2.name == art.name) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf _ hp
    simp at this
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hqn : q.2.2.name = art.name := by
      simpa using List.find?_some (p := fun p : ModIdx × Nat × Installed => p.2.2.name == art.name) hf
    have := List.inj_on_of_nodup_map hnd hq hp hqn
    subst this
    rfl

theorem KM.artifactByName_some {k : KM} {name : String} {idx : ModIdx} {art : Installed}
    (h : k.artifactByName name = some (idx, art)) :
    ∃ ts, (idx, ts, art) ∈ k.artifacts ∧ art.name = name := by
  unfold KM.artifactByName at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, hpe⟩ := h
  have hpn : p.2.2.name = name := by
    simpa using List.find?_some (p := fun p : ModIdx × Nat × Installed => p.2.2.name == name) hp
  obtain ⟨a, b, c⟩ := p
  simp only [Prod.mk.injEq] at hpe
  obtain ⟨rfl, rfl⟩ := hpe
  exact ⟨b, List.mem_of_find?_eq_some hp, hpn⟩

/-- The rows an installed artifact records are names of entries its module owns. -/
theorem KM.artifact_rows_owner {k : KM} (h : KM.Inv k) {idx : ModIdx} {ts : Nat}
    {art : Installed} (hp : (idx, ts, art) ∈ k.artifacts) :
    ∀ n ∈ art.rows, ∃ e ∈ k.entries, ∃ r ∈ e.rows, r.name = n ∧ e.owner = some idx := by
  intro n hn
  rw [(h.artifactRows _ hp).1] at hn
  unfold rowNamesOf at hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
  obtain ⟨he', heo⟩ := List.mem_filter.mp he
  exact ⟨e, List.mem_of_mem_take he', r, (e.wireRows_mem_iff r).mp hre, rfl, by simpa using heo⟩

theorem KM.artifact_rows_ownerOf {k : KM} (h : KM.Inv k) {idx : ModIdx} {ts : Nat}
    {art : Installed} (hp : (idx, ts, art) ∈ k.artifacts) :
    ∀ n ∈ art.rows, k.ownerOf n = some idx := by
  intro n hn
  obtain ⟨e, he, r, hr, rfl, ho⟩ := KM.artifact_rows_owner h hp n hn
  rw [KM.ownerOf_of_mem h he hr, ho]

theorem KM.artifact_rows_mem {k : KM} (h : KM.Inv k) {idx : ModIdx} {ts : Nat}
    {art : Installed} (hp : (idx, ts, art) ∈ k.artifacts) :
    ∀ n ∈ art.rows, n ∈ (allRows k.toK.entries).map (·.name) := by
  intro n hn
  obtain ⟨e, he, r, hr, rfl, _⟩ := KM.artifact_rows_owner h hp n hn
  rw [allRows_toK]
  exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, he, hr⟩)

theorem KM.artifact_rows_nodup {k : KM} (h : KM.Inv k) {idx : ModIdx} {ts : Nat}
    {art : Installed} (hp : (idx, ts, art) ∈ k.artifacts) : art.rows.Nodup := by
  rw [(h.artifactRows _ hp).1]
  unfold rowNamesOf
  have hnd : ((k.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    simpa [allRows_toK] using KM.allRows_names_nodup h
  have hsub : List.Sublist ((((k.entries.take ts).filter (·.owner == some idx)).flatMap (·.rows)).map (·.name))
      ((k.entries.flatMap (·.rows)).map (·.name)) :=
    List.Sublist.map _ (List.Sublist.flatMap ((List.filter_sublist).trans (List.take_sublist _ _)) _)
  have hperm : List.Perm (((k.entries.take ts).filter (·.owner == some idx)).flatMap (·.wireRows))
      (((k.entries.take ts).filter (·.owner == some idx)).flatMap (·.rows)) := by
    induction ((k.entries.take ts).filter (·.owner == some idx)) with
    | nil => exact List.Perm.refl _
    | cons e es ih => exact e.wireRows_perm.append ih
  exact (hperm.map (·.name)).nodup_iff.mpr (hnd.sublist hsub)

/-- Certificate components of an installed artifact. -/
theorem ArtifactsCertified.unpack {secOfHash : Digest → Option ASection} {k : KM}
    (hc : ArtifactsCertified secOfHash k) {idx : ModIdx} {ts : Nat} {art : Installed}
    (hp : (idx, ts, art) ∈ k.artifacts) :
    ∃ σ : ASection, secOfHash art.hash = some σ ∧ art.name = σ.name ∧
      List.Forall₂ (fun (d : ModIdx) (dir : String × Digest) =>
        ∃ dart, k.artifactOf d = some dart ∧ dart.name = dir.1 ∧ dart.hash = dir.2)
        art.direct σ.direct ∧
      (∀ p ∈ σ.referenced, ∃ ridx rart, ridx ∈ closureReach k.artifacts art.direct ∧
        k.artifactOf ridx = some rart ∧ rart.name = p.1 ∧ rart.hash = p.2) ∧
      RefsInBounds k σ ∧
      ((k.entries.take ts).filter (·.owner == some idx)).flatMap (·.wireRows) =
        σ.inst (fun i => (art.rows[i]?).getD .anonymous) (depRowOf k σ) ∧
      σ.blocks.map (·.length) =
        ((k.entries.take ts).filter (·.owner == some idx)).map (·.rows.length) ∧
      art.rows.length = σ.rowCount ∧
      FixedPreserving σ (fun i => (art.rows[i]?).getD .anonymous) := by
  obtain ⟨σ, h1, h2, h3, _, h5, h6, h7, hb, h8, h9⟩ := hc idx ts art hp
  exact ⟨σ, h1, h2, h3, h5, h6, h7, hb, h8, h9⟩

/-- Every module in `M_W`'s import closure matches, by name, a module in `M_R`'s import closure
with the same hash and row count. -/
theorem closure_match {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hRefsW : RefsInstalled kW M_W σ_M) (hRefs : RefsInstalled kR M_R σ_M) :
    ∀ mW ∈ closureOf' kW (M_W.imports.map Prod.fst), ∃ tsW aW mR tsR aR,
      (mW, tsW, aW) ∈ kW.artifacts ∧ (mR, tsR, aR) ∈ kR.artifacts ∧
      kR.artifactByName aW.name = some (mR, aR) ∧
      mR ∈ closureOf' kR (M_R.imports.map Prod.fst) ∧
      aW.name = aR.name ∧ aW.hash = aR.hash ∧ aW.rows.length = aR.rows.length := by
  intro mW hmW
  obtain ⟨s, hs, hmWs⟩ := closureReach_seed_split hmW
  obtain ⟨imp, himp, rfl⟩ := List.mem_map.mp hs
  obtain ⟨dir, impR, ⟨artW, hartW, _, hhW, hhd, _⟩, himpR, ⟨artR, hartR, _, hhR, hhdR, _⟩⟩ :=
    forall₂_align hRefsW.2.2.2.1 hRefs.2.2.2.1 imp himp
  have hhash : artW.hash = artR.hash := by rw [hhW, hhd, hhR, hhdR]
  obtain ⟨mR, aW, aR, hmR, haW, haR, hn, hh, hl⟩ :=
    closure_modules_correspond hW hCertW hCertR hartW hartR hhash mW hmWs
  obtain ⟨tsW, hmemW⟩ := KM.artifactOf_some haW
  obtain ⟨tsR, hmemR⟩ := KM.artifactOf_some haR
  refine ⟨tsW, aW, mR, tsR, aR, hmemW, hmemR, ?_, ?_, hn, hh, hl⟩
  · rw [hn]
    exact KM.artifactByName_of_mem hR.artifactsNodup.2.1 hmemR
  · exact closureReach_trans (closureReach_self _ _ (List.mem_map_of_mem himpR)) hmR

/-! ### Proof helpers for Lemma D: the pair list -/

theorem mem_correspPairs_dep {kW kR : KM} {M_W : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name}
    {mW : ModIdx} {tsW : Nat} {aW : Installed} {mR : ModIdx} {aR : Installed}
    (hp : (mW, tsW, aW) ∈ kW.artifacts) (hmW : mW ∈ closureOf' kW (M_W.imports.map Prod.fst))
    (hby : kR.artifactByName aW.name = some (mR, aR)) {j : Nat} (hj : j < aW.rows.length)
    (hj' : j < aR.rows.length) :
    (aW.rows[j], aR.rows[j]) ∈ correspPairs kW kR M_W σ_M ν_R := by
  unfold correspPairs
  dsimp only
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨(aW, aR), ?_, ?_⟩
  · unfold matchedClosurePairs
    refine List.mem_filterMap.mpr ⟨(mW, tsW, aW), List.mem_filter.mpr ⟨hp, ?_⟩, ?_⟩
    · simpa [List.contains_iff_mem] using hmW
    · simp [hby]
  · exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩

theorem sectionOf_ownRows {k : KM} {M : ModuleArg} {σ : ASection} (hsec : SectionOf k M σ) :
    (k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows) =
      σ.inst (fun i => ((((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows))[i]?).map
        (·.name)).getD .anonymous) (depRowOf k σ) :=
  hsec.2.2.1

theorem sectionOf_own_len {k : KM} {M : ModuleArg} {σ : ASection} (hsec : SectionOf k M σ) :
    ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)).length = σ.rowCount := by
  rw [sectionOf_ownRows hsec, ASection.inst_length]

theorem mem_correspPairs_own {kW kR : KM} {M_W : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name}
    (hsec : SectionOf kW M_W σ_M) {i : Nat} (hi : i < σ_M.rowCount) :
    (((((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows))[i]?).map (·.name)).getD
        .anonymous, ν_R i) ∈ correspPairs kW kR M_W σ_M ν_R := by
  have hlen := sectionOf_own_len hsec
  unfold correspPairs
  dsimp only
  apply List.mem_append_right
  have hi' : i < ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).length := by
    omega
  refine List.mem_iff_getElem.mpr ⟨i, by
    rw [List.length_zip, List.length_map, List.length_map, List.length_finRange]; omega, ?_⟩
  simp [List.getElem?_eq_getElem hi']

/-- Dependency rows of a section whose references resolve inside `M_W`'s closure transport along
any `φ` extending the pair list. -/
theorem deps_transport {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hRefsW : RefsInstalled kW M_W σ_M) (hRefs : RefsInstalled kR M_R σ_M)
    (φ : Renaming) (hφ : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2)
    {σ : ASection} (hb : RefsInBounds kW σ)
    (hcl : ∀ (s : Nat) (refName : String) (refHash : Digest) (idx : ModIdx) (art : Installed),
      σ.referenced[s]? = some (refName, refHash) →
      kW.artifactByName refName = some (idx, art) → idx ∈ closureOf' kW (M_W.imports.map Prod.fst)) :
    ∀ s i, DRef.dep s i ∈ σ.refs → φ.f (depRowOf kW σ s i) = depRowOf kR σ s i := by
  intro s i hdep
  obtain ⟨refName, refHash, idx, art, hs, hby, hi⟩ := hb.2 s i hdep
  have hidx := hcl s refName refHash idx art hs hby
  obtain ⟨tsW, aW, mR, tsR, aR, hmemW, _, hbyR, _, hn, _, hl⟩ :=
    closure_match hW hR hCertW hCertR hRefsW hRefs idx hidx
  obtain ⟨ts', hmem', hname⟩ := KM.artifactByName_some hby
  have heq := eq_of_mem_of_key_nodup hW.artifactsNodup.1 hmem' hmemW rfl
  simp only [Prod.mk.injEq] at heq
  obtain ⟨_, _, rfl⟩ := heq
  have hiR : i < aR.rows.length := by omega
  have hpair := hφ _ (mem_correspPairs_dep (σ_M := σ_M) (ν_R := ν_R) hmemW hidx hbyR hi hiR)
  simp only at hpair
  unfold depRowOf
  rw [hs]
  simp only
  rw [hby, ← hname, hbyR]
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiR, Option.getD_some]
  exact hpair

/-- A section reference that resolves by name in `kW` lies in `M_W`'s import closure, given that its
certified resolution does. -/
theorem closure_ref_mem {kW : KM} (hW : KM.Inv kW) {M_W : ModuleArg} {σ : ASection}
    {seeds : List ModIdx}
    (hsub : ∀ x ∈ closureReach kW.artifacts seeds, x ∈ closureOf' kW (M_W.imports.map Prod.fst))
    (href : ∀ p ∈ σ.referenced, ∃ ridx rart, ridx ∈ closureReach kW.artifacts seeds ∧
      kW.artifactOf ridx = some rart ∧ rart.name = p.1) :
    ∀ (s : Nat) (refName : String) (refHash : Digest) (idx : ModIdx) (art : Installed),
      σ.referenced[s]? = some (refName, refHash) →
      kW.artifactByName refName = some (idx, art) →
      idx ∈ closureOf' kW (M_W.imports.map Prod.fst) := by
  intro s refName refHash idx art hs hby
  obtain ⟨ridx, rart, hridx, hrart, hrn⟩ := href _ (List.mem_of_getElem? hs)
  obtain ⟨tsr, hmemr⟩ := KM.artifactOf_some hrart
  have := KM.artifactByName_of_mem hW.artifactsNodup.2.1 hmemr
  simp only at hrn
  rw [hrn, hby] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  rw [this.1]
  exact hsub ridx hridx

/-- The own rows of an artifact in `M_W`'s closure transport under `φ` onto the own rows of the
matched receiver artifact, block by block in length. -/
theorem artifact_flat_transport {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hRefsW : RefsInstalled kW M_W σ_M) (hRefs : RefsInstalled kR M_R σ_M)
    (φ : Renaming) (hφ : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2)
    {o : ModIdx} (hoc : o ∈ closureOf' kW (M_W.imports.map Prod.fst)) :
    ∃ tsW aW mR tsR aR, (o, tsW, aW) ∈ kW.artifacts ∧ (mR, tsR, aR) ∈ kR.artifacts ∧
      mR ∈ closureOf' kR (M_R.imports.map Prod.fst) ∧
      (((kW.entries.take tsW).filter (·.owner == some o)).flatMap (·.wireRows)).map (·.rename φ) =
        ((kR.entries.take tsR).filter (·.owner == some mR)).flatMap (·.wireRows) ∧
      ((kW.entries.take tsW).filter (·.owner == some o)).map (·.rows.length) =
        ((kR.entries.take tsR).filter (·.owner == some mR)).map (·.rows.length) := by
  obtain ⟨tsW, aW, mR, tsR, aR, hmemW, hmemR, hbyR, hmR, _, hh, hl⟩ :=
    closure_match hW hR hCertW hCertR hRefsW hRefs o hoc
  obtain ⟨σ, hσ, _, _, hrefsσ, hbσ, hrowsW, hblkW, hlenW, _⟩ := hCertW.unpack hmemW
  obtain ⟨σR, hσR, _, _, _, _, hrowsR, hblkR, hlenR, _⟩ := hCertR.unpack hmemR
  have hσeq : σR = σ := by
    rw [hh] at hσ
    exact Option.some.inj (hσR.symm.trans hσ)
  rw [hσeq] at hrowsR hlenR hblkR
  refine ⟨tsW, aW, mR, tsR, aR, hmemW, hmemR, hmR, ?_, hblkW.symm.trans hblkR⟩
  have hownEq : ∀ i, i < σ.rowCount →
      (φ.f ∘ fun i => (aW.rows[i]?).getD .anonymous) i = (aR.rows[i]?).getD .anonymous := by
    intro i hi
    have hiW : i < aW.rows.length := by omega
    have hiR : i < aR.rows.length := by omega
    simp only [Function.comp_apply, List.getElem?_eq_getElem hiW,
      List.getElem?_eq_getElem hiR, Option.getD_some]
    exact hφ _ (mem_correspPairs_dep (σ_M := σ_M) (ν_R := ν_R) hmemW hoc hbyR hiW hiR)
  rw [hrowsW, ASection.inst_rename, hrowsR]
  refine ASection.inst_congr hownEq (fun i hs => hownEq i (hbσ.1 i hs)) ?_
  refine deps_transport hW hR hCertW hCertR hRefsW hRefs φ hφ hbσ ?_
  refine closure_ref_mem hW (seeds := aW.direct) ?_ (fun p hp => ?_)
  · intro x hx
    refine closureReach_trans hoc ?_
    refine closureReach_ind (P := fun x => x ∈ closureReach kW.artifacts ([o])) ?_ ?_ x hx
    · intro y hy
      exact closureReach_closed (closureReach_self _ _ (List.mem_singleton_self _)) hmemW hy
    · intro m ts art d hart hP hd
      exact closureReach_closed hP hart hd
  · obtain ⟨ridx, rart, h1, h2, h3, _⟩ := hrefsσ p hp
    exact ⟨ridx, rart, h1, h2, h3⟩

/-- Lemma D, transport of the closure's rows and `M_W`'s own rows. -/
theorem deps_rename {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M) (hRefs : RefsInstalled kR M_R σ_M)
    (hReal : Realized kR M_R σ_M ν_R new_R)
    (φ : Renaming) (hφ : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2) :
    (∀ e ∈ kW.entries, ∀ o, e.owner = some o → o ∈ closureOf' kW (M_W.imports.map Prod.fst) →
      ∀ r ∈ e.rows, r.rename φ ∈ allRows kR.toK.entries) ∧
    ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).map (·.rename φ) =
      new_R.flatMap (·.wireRows) := by
  have hRefsW := hSec.1
  refine ⟨?_, ?_⟩
  · intro e he o ho hoc r hr
    obtain ⟨tsW, aW, mR, tsR, aR, hmemW, _, _, hflat, _⟩ :=
      artifact_flat_transport hW hR hCertW hCertR hRefsW hRefs φ hφ hoc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    have hit : i < tsW := by
      by_contra hge
      exact (hW.artifactRows _ hmemW).2 i e (show tsW ≤ i by omega) hi ho
    have hrOwn : r ∈ ((kW.entries.take tsW).filter (·.owner == some o)).flatMap (·.wireRows) :=
      List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr
        ⟨List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt hit]; exact hi⟩,
          by simp [ho]⟩, (e.wireRows_mem_iff r).mpr hr⟩
    have hmap := List.mem_map_of_mem (f := (·.rename φ)) hrOwn
    rw [hflat] at hmap
    rw [allRows_toK]
    obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hmap
    exact List.mem_flatMap.mpr ⟨e', List.mem_of_mem_take (List.mem_filter.mp he').1, (e'.wireRows_mem_iff _).mp hre'⟩
  · have hS := hSec
    obtain ⟨_, hbW, hrowsW, _, _, _, _, _⟩ := hS
    have hRl := hReal
    obtain ⟨_, _, _, _, _, hrowsR, _, _, _⟩ := hRl
    rw [hrowsW, ASection.inst_rename, hrowsR]
    have hownEq : ∀ i, i < σ_M.rowCount →
        (φ.f ∘ fun i => ((((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows))[i]?).map
          (·.name)).getD .anonymous) i = ν_R i :=
      fun i hi => hφ _ (mem_correspPairs_own (kR := kR) hSec hi)
    refine ASection.inst_congr hownEq (fun i hs => hownEq i (hbW.1 i hs)) ?_
    refine deps_transport hW hR hCertW hCertR hRefsW hRefs φ hφ hbW ?_
    refine closure_ref_mem hW (seeds := M_W.imports.map Prod.fst) (fun x hx => hx) (fun p hp => ?_)
    obtain ⟨idx, art, h1, h2, h3, _⟩ := hRefsW.2.2.2.2.2 p hp
    exact ⟨idx, art, h1, h2, h3⟩

/-! ### Proof helpers for Lemma D: bijectivity and recursor parents -/

theorem mem_matchedClosurePairs {kW kR : KM} {imports : List ModIdx} {aW aR : Installed}
    (h : (aW, aR) ∈ matchedClosurePairs kW kR imports) :
    ∃ mW tsW mR, (mW, tsW, aW) ∈ kW.artifacts ∧ mW ∈ closureOf' kW imports ∧
      kR.artifactByName aW.name = some (mR, aR) := by
  unfold matchedClosurePairs at h
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp h
  obtain ⟨hp, hpc⟩ := List.mem_filter.mp hp
  simp only [Option.map_eq_some_iff] at hpe
  obtain ⟨⟨mR, aR'⟩, hby, hpe⟩ := hpe
  simp only [Prod.mk.injEq] at hpe
  obtain ⟨rfl, rfl⟩ := hpe
  obtain ⟨mW, tsW, aW⟩ := p
  exact ⟨mW, tsW, mR, hp, by simpa [List.contains_iff_mem] using hpc, hby⟩

theorem fixedPreserving_pair {σ : ASection} {f g : Nat → Name} {i : Nat} (hi : i < σ.rowCount)
    (hf : FixedPreserving σ f) (hg : FixedPreserving σ g) :
    (f i ∈ fixedNames → g i = f i) ∧ (f i ∉ fixedNames → g i ∉ fixedNames) := by
  obtain ⟨hf1, hf2⟩ := hf i hi
  obtain ⟨hg1, hg2⟩ := hg i hi
  by_cases hd : (σ.flatRows[i]'hi).display ∈ fixedNames
  · refine ⟨fun _ => (hg1 hd).trans (hf1 hd).symm, fun hn => absurd (by rw [hf1 hd]; exact hd) hn⟩
  · exact ⟨fun hfi => absurd hfi (hf2 hd), fun _ => hg2 hd⟩

theorem flatten_getElem_split {α : Type} : ∀ (bs : List (List α)) (i : Nat)
    (hi : i < bs.flatten.length),
    ∃ b blk j, bs[b]? = some blk ∧ blk[j]? = some (bs.flatten[i]'hi) ∧
      ((bs.take b).map List.length).sum + j = i
  | [], i, hi => by simp at hi
  | blk :: bs, i, hi => by
    by_cases h : i < blk.length
    · refine ⟨0, blk, i, rfl, ?_, by simp⟩
      simp only [List.flatten_cons]
      rw [List.getElem_append_left h]
      exact List.getElem?_eq_getElem h
    · have hi' : i - blk.length < bs.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hi
        omega
      obtain ⟨b, blk', j, h1, h2, h3⟩ := flatten_getElem_split bs (i - blk.length) hi'
      refine ⟨b + 1, blk', j, by simpa using h1, ?_, ?_⟩
      · rw [h2]
        simp only [List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

/-- Lemma D, bijectivity of the pair list. -/
theorem deps_partialBij {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M) (hRefs : RefsInstalled kR M_R σ_M)
    (hReal : Realized kR M_R σ_M ν_R new_R) :
    PartialBij (correspPairs kW kR M_W σ_M ν_R) := by
  have hRefsW := hSec.1
  -- each matched pair has equal hashes and row counts
  have hmatch : ∀ aW aR, (aW, aR) ∈ matchedClosurePairs kW kR (M_W.imports.map Prod.fst) →
      ∃ mW tsW mR tsR, (mW, tsW, aW) ∈ kW.artifacts ∧
        mW ∈ closureOf' kW (M_W.imports.map Prod.fst) ∧ (mR, tsR, aR) ∈ kR.artifacts ∧
        aW.name = aR.name ∧ aW.hash = aR.hash ∧ aW.rows.length = aR.rows.length := by
    intro aW aR hm
    obtain ⟨mW, tsW, mR, hmemW, hmW, hby⟩ := mem_matchedClosurePairs hm
    obtain ⟨tsW', aW', mR', tsR', aR', hmemW', hmemR', hby', _, hn, hh, hl⟩ :=
      closure_match hW hR hCertW hCertR hRefsW hRefs mW hmW
    have heq := eq_of_mem_of_key_nodup hW.artifactsNodup.1 hmemW hmemW' rfl
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, rfl, rfl⟩ := heq
    rw [hby] at hby'
    simp only [Option.some.injEq, Prod.mk.injEq] at hby'
    obtain ⟨rfl, rfl⟩ := hby'
    exact ⟨mW, tsW, mR, tsR', hmemW, hmW, hmemR', hn, hh, hl⟩
  have hownLen := sectionOf_own_len hSec
  have hlenOwnZip : (((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).map
      (·.name)).length = ((List.finRange σ_M.rowCount).map fun i => ν_R i.val).length := by
    simp [hownLen]
  -- projections of the pair list
  have hfst : (correspPairs kW kR M_W σ_M ν_R).map Prod.fst =
      (matchedClosurePairs kW kR (M_W.imports.map Prod.fst)).flatMap (fun q => q.1.rows) ++
        ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).map (·.name) := by
    unfold correspPairs
    dsimp only
    rw [List.map_append, List.map_flatMap, List.map_fst_zip (le_of_eq hlenOwnZip)]
    congr 1
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨aW, aR⟩ := q
    obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := hmatch aW aR hq
    exact List.map_fst_zip (le_of_eq hl)
  have hsnd : (correspPairs kW kR M_W σ_M ν_R).map Prod.snd =
      (matchedClosurePairs kW kR (M_W.imports.map Prod.fst)).flatMap (fun q => q.2.rows) ++
        (List.finRange σ_M.rowCount).map (fun i => ν_R i.val) := by
    unfold correspPairs
    dsimp only
    rw [List.map_append, List.map_flatMap, List.map_snd_zip (le_of_eq hlenOwnZip.symm)]
    congr 1
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨aW, aR⟩ := q
    obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := hmatch aW aR hq
    exact List.map_snd_zip (le_of_eq hl.symm)
  -- the matched list is pairwise distinct in its writer key and its receiver name
  have hpw : (matchedClosurePairs kW kR (M_W.imports.map Prod.fst)).Pairwise
      (fun q q' => q.1.name ≠ q'.1.name) := by
    unfold matchedClosurePairs
    have hn : kW.artifacts.Pairwise (fun p p' => p.2.2.name ≠ p'.2.2.name) :=
      List.pairwise_map.mp hW.artifactsNodup.2.1
    refine List.Pairwise.filterMap _ ?_ (hn.filter _)
    intro p p' hpp' q hq q' hq'
    simp only [Option.map_eq_some_iff] at hq hq'
    obtain ⟨_, _, rfl⟩ := hq
    obtain ⟨_, _, rfl⟩ := hq'
    exact hpp'
  -- owners of matched rows
  have hownW : ∀ q ∈ matchedClosurePairs kW kR (M_W.imports.map Prod.fst), ∃ mW,
      (∀ n ∈ q.1.rows, kW.ownerOf n = some mW) ∧ mW ≠ M_W.index := by
    rintro ⟨aW, aR⟩ hq
    obtain ⟨mW, tsW, _, _, hmemW, _, _, _, _, _⟩ := hmatch aW aR hq
    refine ⟨mW, KM.artifact_rows_ownerOf hW hmemW, fun heq => ?_⟩
    have := hRefsW.2.2.1
    rw [← heq, KM.artifactOf_of_mem hW.artifactsNodup.1 hmemW] at this
    cases this
  have hownR : ∀ q ∈ matchedClosurePairs kW kR (M_W.imports.map Prod.fst), ∃ mR tsR,
      (mR, tsR, q.2) ∈ kR.artifacts ∧ q.2.name = q.1.name := by
    rintro ⟨aW, aR⟩ hq
    obtain ⟨_, _, mR, tsR, _, _, hmemR, hn, _, _⟩ := hmatch aW aR hq
    exact ⟨mR, tsR, hmemR, hn.symm⟩
  have hownNames : ∀ n ∈ ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).map
      (·.name), kW.ownerOf n = some M_W.index := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
    obtain ⟨he, heo⟩ := List.mem_filter.mp he
    rw [KM.ownerOf_of_mem hW he ((e.wireRows_mem_iff r).mp hre)]
    simpa using heo
  obtain ⟨_, hinj, hfresh, hfixR, _, _, _, _, _⟩ := hReal
  have hfixW := hSec.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- domain
    rw [hfst]
    refine List.nodup_append.mpr ⟨?_, hSec.2.2.2.2.1, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun q hq => ?_, ?_⟩
      · obtain ⟨aW, aR⟩ := q
        obtain ⟨_, _, _, _, hmemW, _, _, _, _, _⟩ := hmatch aW aR hq
        exact KM.artifact_rows_nodup hW hmemW
      · refine hpw.imp_of_mem fun {q q'} hq hq' hne => ?_
        change List.Disjoint q.1.rows q'.1.rows
        rw [List.disjoint_left]
        intro n hn hn'
        obtain ⟨m, hm, _⟩ := hownW q hq
        obtain ⟨m', hm', _⟩ := hownW q' hq'
        obtain ⟨aW, aR⟩ := q
        obtain ⟨aW', aR'⟩ := q'
        obtain ⟨mW, tsW, _, _, hmemW, _, _, _, _, _⟩ := hmatch aW aR hq
        obtain ⟨mW', tsW', _, _, hmemW', _, _, _, _, _⟩ := hmatch aW' aR' hq'
        have h1 := KM.artifact_rows_ownerOf hW hmemW n hn
        have h2 := KM.artifact_rows_ownerOf hW hmemW' n hn'
        rw [h1] at h2
        simp only [Option.some.injEq] at h2
        subst h2
        have := eq_of_mem_of_key_nodup hW.artifactsNodup.1 hmemW hmemW' rfl
        simp only [Prod.mk.injEq] at this
        exact hne (by rw [this.2.2])
    · intro a ha b hb hab
      subst hab
      obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨m, hm, hne⟩ := hownW q hq
      have h2 := hownNames a hb
      rw [hm a ha] at h2
      exact hne (Option.some.inj h2)
  · -- range
    rw [hsnd]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun q hq => ?_, ?_⟩
      · obtain ⟨mR, tsR, hmemR, _⟩ := hownR q hq
        exact KM.artifact_rows_nodup hR hmemR
      · refine hpw.imp_of_mem fun {q q'} hq hq' hne => ?_
        change List.Disjoint q.2.rows q'.2.rows
        rw [List.disjoint_left]
        intro n hn hn'
        obtain ⟨mR, tsR, hmemR, hnR⟩ := hownR q hq
        obtain ⟨mR', tsR', hmemR', hnR'⟩ := hownR q' hq'
        have h1 := KM.artifact_rows_ownerOf hR hmemR n hn
        have h2 := KM.artifact_rows_ownerOf hR hmemR' n hn'
        rw [h1] at h2
        simp only [Option.some.injEq] at h2
        subst h2
        have := eq_of_mem_of_key_nodup hR.artifactsNodup.1 hmemR hmemR' rfl
        simp only [Prod.mk.injEq] at this
        exact hne (by rw [← hnR, ← hnR', this.2.2])
    · refine List.Nodup.map_on (fun x _ y _ hxy => ?_) (List.nodup_finRange _)
      exact Fin.ext (hinj _ _ x.isLt y.isLt hxy)
    · intro a ha b hb hab
      subst hab
      obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨mR, tsR, hmemR, _⟩ := hownR q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      exact (hfresh i.val i.isLt).2.1 (KM.artifact_rows_mem hR hmemR _ ha)
  · -- fixed names are fixed
    intro p hp hfix
    unfold correspPairs at hp
    dsimp only at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨aW, aR⟩, hq, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨mW, tsW, mR, tsR, hmemW, _, hmemR, _, hh, hl⟩ := hmatch aW aR hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip] at hfix ⊢
      obtain ⟨σ, hσ, _, _, _, _, _, _, hlenW, hfW⟩ := hCertW.unpack hmemW
      obtain ⟨σR, hσR, _, _, _, _, _, _, hlenR, hfR⟩ := hCertR.unpack hmemR
      have hσeq : σR = σ := by rw [hh] at hσ; exact Option.some.inj (hσR.symm.trans hσ)
      subst hσeq
      have hjW : j < aW.rows.length := by simp at hj; omega
      have hjR : j < aR.rows.length := by simp at hj; omega
      have := (fixedPreserving_pair (hf := hfW) (hg := hfR) (i := j) (by omega)).1
      simp only [List.getElem?_eq_getElem hjW, List.getElem?_eq_getElem hjR, Option.getD_some]
        at this
      exact this hfix
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange] at hfix ⊢
      have hi' : i < σ_M.rowCount := by
        rw [List.length_zip, List.length_map, List.length_map, List.length_finRange] at hi
        omega
      have hiW : i < ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).length := by
        omega
      have := (fixedPreserving_pair hi' hfixW hfixR).1
      simp only [List.getElem?_eq_getElem hiW, Option.map_some, Option.getD_some] at this
      exact this hfix
  · -- non-fixed names avoid fixed names
    intro p hp hfix
    unfold correspPairs at hp
    dsimp only at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨aW, aR⟩, hq, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨mW, tsW, mR, tsR, hmemW, _, hmemR, _, hh, hl⟩ := hmatch aW aR hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip] at hfix ⊢
      obtain ⟨σ, hσ, _, _, _, _, _, _, hlenW, hfW⟩ := hCertW.unpack hmemW
      obtain ⟨σR, hσR, _, _, _, _, _, _, hlenR, hfR⟩ := hCertR.unpack hmemR
      have hσeq : σR = σ := by rw [hh] at hσ; exact Option.some.inj (hσR.symm.trans hσ)
      subst hσeq
      have hjW : j < aW.rows.length := by simp at hj; omega
      have hjR : j < aR.rows.length := by simp at hj; omega
      have := (fixedPreserving_pair (hf := hfW) (hg := hfR) (i := j) (by omega)).2
      simp only [List.getElem?_eq_getElem hjW, List.getElem?_eq_getElem hjR, Option.getD_some]
        at this
      exact this hfix
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange] at hfix ⊢
      have hi' : i < σ_M.rowCount := by
        rw [List.length_zip, List.length_map, List.length_map, List.length_finRange] at hi
        omega
      have hiW : i < ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows)).length := by
        omega
      have := (fixedPreserving_pair hi' hfixW hfixR).2
      simp only [List.getElem?_eq_getElem hiW, Option.map_some, Option.getD_some] at this
      exact this hfix

/-- Lemma D, recursor parents of `M_W`'s own rows are paired with matching suffixes. -/
theorem deps_recParents {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection}
    {ν_R : Nat → Name} {new_R : List MEntry}
    (hSec : SectionOf kW M_W σ_M) (hReal : Realized kR M_R σ_M ν_R new_R) :
    ∀ r ∈ (kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows),
      (∃ p i m mi rules k T, r.kind = .recursor p i m mi rules k T) →
      ∀ base s, r.name = .str base s →
        ∃ r' base', (r.name, r') ∈ correspPairs kW kR M_W σ_M ν_R ∧
          (base, base') ∈ correspPairs kW kR M_W σ_M ν_R ∧ r' = .str base' s := by
  intro r hr hrec base s hn
  have hrows := sectionOf_ownRows hSec
  have hpar := hSec.2.2.2.2.2.2.2.1
  have hsufW := hSec.2.2.2.2.2.2.1
  have hsufR := hReal.2.2.2.2.1
  rw [hrows] at hr
  unfold ASection.inst at hr
  obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hr
  simp only [SRow.inst] at hn hrec ⊢
  obtain ⟨b, blk, j, hb, hj, hoff⟩ := flatten_getElem_split σ_M.blocks i hi
  have hrecS : ∃ np ni nm nmin rules kf ind,
      (σ_M.flatRows[i]'hi).kind = .recursor np ni nm nmin rules kf ind := by
    obtain ⟨p, i', m, mi, rules, k, T, hk⟩ := hrec
    revert hk
    cases (σ_M.flatRows[i]'hi).kind <;> simp [SKind.inst]
  have hoff' : σ_M.blockOffset b + j = i := hoff
  have hnb : (fun i => ((((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.wireRows))[i]?).map
      (·.name)).getD .anonymous) (σ_M.blockOffset b + j) = .str base s := by rw [hoff']; exact hn
  obtain ⟨p, hpp, hpj, hpb⟩ := hpar b blk hb j _ hj hrecS base s hnb
  obtain ⟨_, pr, suf, hpr, hdisp, hνj⟩ := hsufR b blk hb j _ hj p hpp
  obtain ⟨_, pr', suf', hpr', hdisp', hwj⟩ := hsufW b blk hb j _ hj p hpp
  rw [hpr] at hpr'
  cases hpr'
  rw [hdisp] at hdisp'
  simp only [Lean.Name.str.injEq, true_and] at hdisp'
  subst hdisp'
  rw [hnb] at hwj
  simp only [Lean.Name.str.injEq] at hwj
  obtain ⟨_, rfl⟩ := hwj
  have hiP : σ_M.blockOffset b + p < σ_M.rowCount := by
    have : σ_M.blockOffset b + j < σ_M.rowCount := by rw [hoff']; exact hi
    omega
  refine ⟨ν_R (σ_M.blockOffset b + j), ν_R (σ_M.blockOffset b + p), ?_, ?_, hνj⟩
  · have := mem_correspPairs_own (kR := kR) (ν_R := ν_R) hSec (i := σ_M.blockOffset b + j)
      (by rw [hoff']; exact hi)
    rw [hoff'] at this ⊢
    exact this
  · rw [← hpb]
    exact mem_correspPairs_own (kR := kR) (ν_R := ν_R) hSec hiP

/-- **Lemma D (`deps_correspond`).** Under `KM.Inv` on writer `kW` and receiver `kR`,
certified installed artifacts via `secOfHash`, `SectionOf kW M_W σ_M`, `RefsInstalled kR M_R σ_M`,
and `Realized kR M_R σ_M ν_R new_R`, the concrete list `pairs := correspPairs kW kR M_W σ_M ν_R`:
1. is a valid `PartialBij pairs` (injective, fixes `fixedNames`, maps no non-fixed name into
   `fixedNames`),
2. maps every row of every module in `M_W`'s strict import closure to the corresponding row in
   `M_R`'s strict import closure, so any `φ : Renaming` extending `pairs` sends every writer row in
   `M_W`'s strict closure to an installed row of `kR` (with `r.rename φ ∈ logical kR.toK.entries`
   whenever `r` is safe),
3. maps every own row `j < σ_M.rowCount` of `M_W` to `ν_R j`, so any `φ : Renaming` extending
   `pairs` sends `M_W`'s writer rows to `new_R.flatMap (·.wireRows)` (via `ASection.inst_rename`),
4. satisfies the `RecStable` premise of Lemma D′ for every recursor row of `M_W`.

Proof idea:
- `closure_modules_correspond` across each direct import in `σ_M.direct` matches every module in
  `closureOf' kW (M_W.imports.map Prod.fst)` to a unique module in `closureOf' kR (M_R.imports.map Prod.fst)`
  with equal `(name, hash)` and equal `ASection`.
- Distinct modules have pairwise disjoint row names on both sides (`KM.allRows_names_nodup` +
  `h.artifactRows`), and `ν_R` is fresh in `kR` and injective (`Realized`), giving `domNodup` and
  `ranNodup`.
- `FixedPreserving` on every certified module and on `SectionOf`/`Realized` gives `fixesFixed` and
  `avoidsFixed`.
- For any `φ` extending `pairs`, `ASection.inst_rename` + `ASection.inst_congr` shows each matched
  artifact's rows (and `M_W`'s own rows) rename to the receiver's rows.
- `RecParentsRecorded` (from `SectionOf`) + `RecSuffixPreserving` (from `Realized`) gives the
  recursor-parent premise of `renaming_of_partial`. -/
theorem deps_correspond {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR M_R σ_M)
    (hReal : Realized kR M_R σ_M ν_R new_R) :
    let pairs := correspPairs kW kR M_W σ_M ν_R
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let ownRowsW := ownEntriesW.flatMap (·.wireRows)
    PartialBij pairs ∧
    (∀ mW ∈ closureOf' kW (M_W.imports.map Prod.fst),
      ∃ mR aW aR,
        mR ∈ closureOf' kR (M_R.imports.map Prod.fst) ∧
        kW.artifactOf mW = some aW ∧ kR.artifactOf mR = some aR ∧
        aW.name = aR.name ∧ aW.hash = aR.hash ∧
        ∃ hlen : aW.rows.length = aR.rows.length,
          ∀ j (hj : j < aW.rows.length),
            (aW.rows[j]'hj, aR.rows[j]'(hlen ▸ hj)) ∈ pairs) ∧
    (∀ (φ : Renaming), (∀ p ∈ pairs, φ.f p.1 = p.2) →
      (∀ e ∈ kW.entries, ∀ o, e.owner = some o → o ∈ closureOf' kW (M_W.imports.map Prod.fst) →
        ∀ r ∈ e.rows, r.rename φ ∈ allRows kR.toK.entries) ∧
      ownRowsW.map (·.rename φ) = new_R.flatMap (·.wireRows)) ∧
    (∀ r ∈ ownRowsW,
      (∃ p i m mi rules k T, r.kind = .recursor p i m mi rules k T) →
      ∀ base s, r.name = .str base s →
        ∃ r' base', (r.name, r') ∈ pairs ∧ (base, base') ∈ pairs ∧ r' = .str base' s) := by
  intro pairs ownEntriesW ownRowsW
  refine ⟨deps_partialBij hW hR hCertW hCertR hSec hRefs hReal, ?_,
    fun φ hφ => deps_rename hW hR hCertW hCertR hSec hRefs hReal φ hφ,
    deps_recParents hSec hReal⟩
  intro mW hmW
  obtain ⟨tsW, aW, mR, tsR, aR, hmemW, hmemR, hby, hmR, hn, hh, hl⟩ :=
    closure_match hW hR hCertW hCertR hSec.1 hRefs mW hmW
  exact ⟨mR, aW, aR, hmR, KM.artifactOf_of_mem hW.artifactsNodup.1 hmemW,
    KM.artifactOf_of_mem hR.artifactsNodup.1 hmemR, hn, hh, hl,
    fun j hj => mem_correspPairs_dep hmemW hmW hby hj (hl ▸ hj)⟩

/-- Combined corollary of Lemma D and Lemma D′: obtains the total injective `φ : Renaming` used
at `importModule` (`importRen ⟨k, i⟩ := φ`).
Proof idea: compose `deps_correspond` with `renaming_of_partial`. -/
theorem import_renaming_exists {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR M_R σ_M)
    (hReal : Realized kR M_R σ_M ν_R new_R) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let ownRowsW := ownEntriesW.flatMap (·.wireRows)
    ∃ φ : Renaming,
      (∀ e ∈ kW.entries, ∀ o, e.owner = some o → o ∈ closureOf' kW (M_W.imports.map Prod.fst) →
        ∀ r ∈ e.rows, r.rename φ ∈ allRows kR.toK.entries) ∧
      ownRowsW.map (·.rename φ) = new_R.flatMap (·.wireRows) ∧
      (∀ e ∈ ownEntriesW, RecStable φ e.rows) := by
  intro ownEntriesW ownRowsW
  obtain ⟨hpb, _, hφ, hrec⟩ := deps_correspond hW hR hCertW hCertR hSec hRefs hReal
  obtain ⟨φ, hext, hrs⟩ := renaming_of_partial hpb (rs := ownRowsW) hrec
  obtain ⟨h1, h2⟩ := hφ φ hext
  refine ⟨φ, h1, h2, fun e he r hr => hrs r (List.mem_flatMap.mpr ⟨e, he, (e.wireRows_mem_iff r).mpr hr⟩)⟩

end Model
