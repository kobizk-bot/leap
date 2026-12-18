module

public import Model.Module.ImportSound

/-!
# Multi-process pure-model DAG soundness theorem

Proves unconditional pure-model soundness for any acyclic multi-process family of `KM` runs
connected by certified module artifacts (`commitModule` → `importModule`), snapshots
(`loadBootstrap`), and frozen states (`thaw`): either the family's emitted section bytes exhibit an
explicit BLAKE3 collision, or every state in every run satisfies `KM.Inv` (hence `Model.Sound`) and
`ArtifactsCertified` under the collision-free hash registry `secOfHashFrom`.
-/

@[expose] public section

namespace Model

/-! ### Collision-free hash registry from emitted section bytes -/

/-- No two distinct emitted byte buffers share a BLAKE3 digest. -/
def NoHashCollision (blake3 : List UInt8 → Digest) (emitted : List (List UInt8)) : Prop :=
  ∀ s₁ ∈ emitted, ∀ s₂ ∈ emitted, blake3 s₁ = blake3 s₂ → s₁ = s₂

/-- Abstract section decoded from a unique emitted byte buffer with digest `h`, if one exists. -/
noncomputable def secOfHashFrom (blake3 : List UInt8 → Digest) (emitted : List (List UInt8))
    (h : Digest) : Option ASection :=
  open Classical in
  if hex : ∃ bytes ∈ emitted, blake3 bytes = h ∧ ∃ σ : ASection, Encodes σ bytes then
    some (Classical.choose (Classical.choose_spec hex).2.2)
  else
    none

/-- Under `NoHashCollision` and `Encodes_inj`, every emitted byte buffer `bytes` encoding `σ`
registers `secOfHashFrom blake3 emitted (blake3 bytes) = some σ`.
Proof idea: `hex` holds by `(bytes, hmem, rfl, σ, henc)`; collision-freeness equates the chosen
buffer to `bytes`, and `Encodes_inj` equates the chosen `ASection` to `σ`. -/
theorem secOfHashFrom_of_encodes {blake3 : List UInt8 → Digest} {emitted : List (List UInt8)}
    (hnc : NoHashCollision blake3 emitted)
    {bytes : List UInt8} {σ : ASection}
    (hmem : bytes ∈ emitted) (henc : Encodes σ bytes) :
    secOfHashFrom blake3 emitted (blake3 bytes) = some σ := by
  have hex : ∃ b ∈ emitted, blake3 b = blake3 bytes ∧ ∃ σ : ASection, Encodes σ b :=
    ⟨bytes, hmem, rfl, σ, henc⟩
  unfold secOfHashFrom
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hb : Classical.choose hex = bytes := hnc _ hspec.1 _ hmem hspec.2.1
  have henc' : Encodes σ (Classical.choose hex) := by rw [hb]; exact henc
  exact congrArg some (Encodes.unique (Classical.choose_spec hspec.2.2) henc')

/-! ### Artifact freshness and non-shadowing helpers for `ArtifactsCertified` -/

/-- Under `KM.Inv k`, `RefsInstalled k M σ` guarantees that `M.index` and `M.name` are absent from
all already-installed artifacts in `k.artifacts`.
Proof idea: `hrefs.2.2.1 : k.artifactOf M.index = none` gives `p.1 ≠ M.index`; `hrefs.2.1 :
k.nativeNameOf M.index = some M.name` combined with `hinv.nativesNodup` and `hinv.artifactsNamed`
gives `p.2.2.name ≠ M.name`. -/
theorem refsInstalled_fresh_artifact {k : KM} {M : ModuleArg} {σ : ASection}
    (hinv : KM.Inv k) (hrefs : RefsInstalled k M σ) :
    ∀ p ∈ k.artifacts, p.1 ≠ M.index ∧ p.2.2.name ≠ M.name := by
  intro p hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs : (k.artifactOf M.index).isSome := KM.artifactOf_isSome_iff.mpr ⟨p, hp, h⟩
    rw [hrefs.2.2.1] at hs
    cases hs
  · have h1 := hinv.artifactsNodup.2.2 p hp
    rw [h] at h1
    have hidx := KM.nativeNameOf_inj hinv.nativesNodup.2.1 h1 hrefs.2.1
    have hs : (k.artifactOf M.index).isSome := KM.artifactOf_isSome_iff.mpr ⟨p, hp, hidx⟩
    rw [hrefs.2.2.1] at hs
    cases hs

/-- Prepending a fresh artifact `(idx, ts, art)` to `k.artifacts` leaves `k.artifactOf d` unchanged
for every `d ≠ idx` and leaves `k.artifactByName nm` unchanged for every `nm ≠ art.name`.
Proof idea: unfold `KM.artifactOf` and `KM.artifactByName` on `List.find?` of a `cons`. -/
theorem artifact_lookup_cons_ne {k : KM} {idx : ModIdx} {ts : Nat} {art : Installed} :
    let k' := { k with artifacts := (idx, ts, art) :: k.artifacts }
    (∀ d, d ≠ idx → k'.artifactOf d = k.artifactOf d) ∧
    (∀ nm, nm ≠ art.name → k'.artifactByName nm = k.artifactByName nm) := by
  refine ⟨fun d hd => ?_, fun nm hnm => ?_⟩
  · simp [KM.artifactOf, Ne.symm hd]
  · simp [KM.artifactByName, Ne.symm hnm]

/-- Prepending a fresh artifact `(idx, ts, art)` whose `art.name` does not occur in `σ₀.referenced`
leaves `depRowOf k σ₀` unchanged.
Proof idea: `depRowOf` looks up only names in `σ₀.referenced`; apply `artifact_lookup_cons_ne`. -/
theorem depRowOf_cons_fresh {k : KM} {idx : ModIdx} {ts : Nat} {art : Installed}
    {σ₀ : ASection} (hfresh : ∀ p ∈ σ₀.referenced, p.1 ≠ art.name) :
    depRowOf { k with artifacts := (idx, ts, art) :: k.artifacts } σ₀ = depRowOf k σ₀ := by
  funext s i
  unfold depRowOf
  cases hs : σ₀.referenced[s]? with
  | none => rfl
  | some p =>
    obtain ⟨n, h⟩ := p
    simp only
    rw [(artifact_lookup_cons_ne (k := k) (idx := idx) (ts := ts) (art := art)).2 n
      (hfresh _ (List.mem_of_getElem? hs))]

/-- Prepending a fresh artifact `(idx, ts, art)` (`∀ p ∈ k.artifacts, p.1 ≠ idx`) preserves
membership in `closureReach` for every seed list of installed artifacts.
Proof idea: `closureReach_ind` + `hinv.artifactsClosed`; the prepended head is never matched. -/
theorem closureReach_cons_fresh {k : KM} {idx : ModIdx} {ts : Nat} {art : Installed}
    (hinv : KM.Inv k) (hfresh : ∀ p ∈ k.artifacts, p.1 ≠ idx) {seeds : List ModIdx}
    (hseeds : ∀ d ∈ seeds, ∃ p ∈ k.artifacts, p.1 = d) :
    ∀ m, m ∈ closureReach ((idx, ts, art) :: k.artifacts) seeds ↔
      m ∈ closureReach k.artifacts seeds := by
  refine closureReach_cons_of_not_mem fun hidx => ?_
  rcases mem_closureReach_seeds hinv.artifactsClosed hidx with h | ⟨p, hp, hp1⟩
  · obtain ⟨p, hp, hp1⟩ := hseeds idx h
    exact hfresh p hp hp1
  · exact hfresh p hp hp1

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ a ∈ l₁, ∀ b, R a b → S a b) →
      List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | _, _, _, .nil => .nil
  | _, _, h, .cons hab hrest =>
    .cons (h _ (List.mem_cons_self ..) _ hab)
      (forall₂_imp_mem (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb) hrest)

/-- Every artifact reachable from an installed artifact's direct imports is reachable from it. -/
theorem closureReach_direct_sub {k : KM} {idx : ModIdx} {ts : Nat} {art : Installed}
    (hp : (idx, ts, art) ∈ k.artifacts) :
    ∀ m ∈ closureReach k.artifacts art.direct, m ∈ closureReach k.artifacts ([idx]) := by
  intro m hm
  exact closureReach_ind (P := fun x => x ∈ closureReach k.artifacts ([idx]))
    (fun x hx => closureReach_closed (closureReach_self _ _ (List.mem_singleton_self _)) hp hx)
    (fun _ _ _ _ hart hP hd => closureReach_closed hP hart hd) m hm

/-- The certificate of one artifact `(idx, ts, art)` in `k` (the body of `ArtifactsCertified`). -/
def ArtCert (secOfHash : Digest → Option ASection) (k : KM) (idx : ModIdx) (ts : Nat)
    (art : Installed) : Prop :=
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
    ((k.entries.take ts).filter (·.owner == some idx)).flatMap (·.wireRows) =
      σ.inst (fun i => (art.rows[i]?).getD .anonymous) (depRowOf k σ) ∧
    σ.blocks.map (·.length) = ((k.entries.take ts).filter (·.owner == some idx)).map (·.rows.length) ∧
    art.rows.length = σ.rowCount ∧
    FixedPreserving σ (fun i => (art.rows[i]?).getD .anonymous)

theorem artifactsCertified_iff {secOfHash : Digest → Option ASection} {k : KM} :
    ArtifactsCertified secOfHash k ↔ ∀ idx ts art, (idx, ts, art) ∈ k.artifacts →
      ArtCert secOfHash k idx ts art := Iff.rfl

theorem KM.artifactOf_cons_ne {k k' : KM} {a : ModIdx × Nat × Installed}
    (harts : k'.artifacts = a :: k.artifacts) {d : ModIdx} (hd : d ≠ a.1) :
    k'.artifactOf d = k.artifactOf d := by
  unfold KM.artifactOf
  rw [harts, List.find?_cons]
  have : (a.1 == d) = false := by simpa using Ne.symm hd
  rw [this]

theorem KM.artifactByName_cons_ne {k k' : KM} {a : ModIdx × Nat × Installed}
    (harts : k'.artifacts = a :: k.artifacts) {nm : String} (hnm : nm ≠ a.2.2.name) :
    k'.artifactByName nm = k.artifactByName nm := by
  unfold KM.artifactByName
  rw [harts, List.find?_cons]
  have : (a.2.2.name == nm) = false := by simpa using Ne.symm hnm
  rw [this]

theorem closureReach_cons_head_fresh {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {a : ModIdx × Nat × Installed} (hfresh : ∀ p ∈ arts, p.1 ≠ a.1)
    {seeds : List ModIdx} (hseeds : ∀ d ∈ seeds, ∃ p ∈ arts, p.1 = d) :
    ∀ m, m ∈ closureReach (a :: arts) seeds ↔ m ∈ closureReach arts seeds := by
  refine closureReach_cons_of_not_mem fun ha => ?_
  rcases mem_closureReach_seeds hcl ha with h | ⟨p, hp, hp1⟩
  · obtain ⟨p, hp, hp1⟩ := hseeds _ h
    exact hfresh p hp hp1
  · exact hfresh p hp hp1

/-- A section's dependency rows are unchanged by an artifact list whose lookups agree on the section's
referenced names. -/
theorem depRowOf_congr {k k' : KM} {σ : ASection}
    (h : ∀ p ∈ σ.referenced, k'.artifactByName p.1 = k.artifactByName p.1) :
    depRowOf k' σ = depRowOf k σ := by
  funext s i
  unfold depRowOf
  cases hs : σ.referenced[s]? with
  | none => rfl
  | some p =>
    simp only
    rw [h p (List.mem_of_getElem? hs)]

/-- Certificates of the artifacts of `k` survive prepending a fresh artifact and extending entries. -/
theorem ArtCert.extend {secOfHash : Digest → Option ASection} {k k' : KM}
    (hcl : ArtifactsClosed k.artifacts) (hlen : ∀ p ∈ k.artifacts, p.2.1 ≤ k.entries.length)
    {a : ModIdx × Nat × Installed} (harts : k'.artifacts = a :: k.artifacts)
    (hfresh : ∀ p ∈ k.artifacts, p.1 ≠ a.1 ∧ p.2.2.name ≠ a.2.2.name)
    (hent : ∀ ts, ts ≤ k.entries.length → k'.entries.take ts = k.entries.take ts)
    {idx : ModIdx} {ts : Nat} {art : Installed} (hp : (idx, ts, art) ∈ k.artifacts)
    (hc : ArtCert secOfHash k idx ts art) : ArtCert secOfHash k' idx ts art := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc
  have hOf : ∀ d, (∃ q ∈ k.artifacts, q.1 = d) → k'.artifactOf d = k.artifactOf d := by
    rintro d ⟨q, hq, rfl⟩
    exact KM.artifactOf_cons_ne harts (hfresh q hq).1
  have hdirKey : ∀ d ∈ art.direct, ∃ q ∈ k.artifacts, q.1 = d := fun d hd => hcl.direct_mem hp hd
  have hreach : ∀ m, m ∈ closureReach k'.artifacts art.direct ↔ m ∈ closureReach k.artifacts art.direct := by
    rw [harts]
    exact closureReach_cons_head_fresh hcl (fun q hq => (hfresh q hq).1) hdirKey
  have hbyName : ∀ p ∈ σ.referenced, k'.artifactByName p.1 = k.artifactByName p.1 := by
    intro p hpr
    obtain ⟨ridx, rart, _, hrart, hrn, _⟩ := h5 p hpr
    obtain ⟨tsr, hmr⟩ := KM.artifactOf_some hrart
    rw [← hrn]
    exact KM.artifactByName_cons_ne harts (hfresh _ hmr).2
  have hts := hlen _ hp
  refine ⟨σ, h1, h2, ?_, h4, ?_, ⟨h6.1, ?_⟩, ?_, ?_, h9, h10⟩
  · refine forall₂_imp_mem (fun d hd dir hdir => ?_) h3
    obtain ⟨dart, hdart, h1', h2'⟩ := hdir
    exact ⟨dart, by rw [hOf d (hdirKey d hd)]; exact hdart, h1', h2'⟩
  · intro p hpr
    obtain ⟨ridx, rart, hridx, hrart, hrn, hrh⟩ := h5 p hpr
    obtain ⟨tsr, hmr⟩ := KM.artifactOf_some hrart
    exact ⟨ridx, rart, (hreach ridx).mpr hridx, by rw [hOf ridx ⟨_, hmr, rfl⟩]; exact hrart, hrn, hrh⟩
  · intro s i hdepS
    obtain ⟨refName, refHash, idx', art', hs, hby, hi⟩ := h6.2 s i hdepS
    refine ⟨refName, refHash, idx', art', hs, ?_, hi⟩
    rw [show refName = (refName, refHash).1 from rfl, hbyName _ (List.mem_of_getElem? hs)]
    exact hby
  · rw [hent ts hts, depRowOf_congr hbyName]
    exact h7
  · rw [hent ts hts]
    exact h8

theorem FixedPreserving.congr {σ : ASection} {f g : Nat → Name}
    (h : ∀ i, i < σ.rowCount → f i = g i) (hf : FixedPreserving σ f) : FixedPreserving σ g := by
  intro i hi
  rw [← h i hi]
  exact hf i hi

/-! ### Preservation of `ArtifactsCertified` across all `KM` operations -/

/-- `ArtifactsCertified` holds vacuously at `KM.init isRoot` (empty artifact list).
Proof idea: `(KM.init isRoot).artifacts = []`. -/
theorem ArtifactsCertified.of_init (secOfHash : Digest → Option ASection) (isRoot : Bool) :
    ArtifactsCertified secOfHash (KM.init isRoot) := by
  intro idx ts art h
  cases h

/-- `ArtifactsCertified` is monotone in `secOfHash`.
Proof idea: transport `sec₁ art.hash = some σ` via `hmono`. -/
theorem ArtifactsCertified.mono {sec₁ sec₂ : Digest → Option ASection} {k : KM}
    (hmono : ∀ h σ, sec₁ h = some σ → sec₂ h = some σ)
    (hcert : ArtifactsCertified sec₁ k) : ArtifactsCertified sec₂ k := by
  intro idx ts art hp
  obtain ⟨σ, hσ, rest⟩ := hcert idx ts art hp
  exact ⟨σ, hmono _ _ hσ, rest⟩

/-- `ArtifactsCertified` is preserved by `k.flushed` and by appending entries (`declareNow`/
`declareDeferred`).
Proof idea: neither changes `k.artifacts`, and `k.entries.take ts` for `ts ≤ k.entries.length`
only flips `checked` or is unaffected by trailing entries. -/
theorem ArtifactsCertified.of_flushed {secOfHash : Digest → Option ASection} {k : KM}
    (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash k.flushed := by
  intro idx ts art hp
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcert idx ts art hp
  have hf : (k.flushed.entries.take ts).filter (·.owner == some idx) =
      ((k.entries.take ts).filter (·.owner == some idx)).map (fun e => { e with checked := true }) := by
    simp [KM.flushed, ← List.map_take, List.filter_map, Function.comp_def]
  refine ⟨σ, h1, h2, h3, h4, h5, h6, ?_, ?_, h9, h10⟩
  · change ((k.flushed.entries.take ts).filter (·.owner == some idx)).flatMap (·.wireRows) = _
    rw [hf, List.flatMap_map]
    exact h7
  · change σ.blocks.map (·.length) = ((k.flushed.entries.take ts).filter (·.owner == some idx)).map
      (·.rows.length)
    rw [hf, List.map_map]
    exact h8

theorem ArtifactsCertified.of_append_entry {secOfHash : Digest → Option ASection} {k : KM}
    {e : MEntry} (hinv : KM.Inv k) (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash { k with entries := k.entries ++ [e] } := by
  intro idx ts art hp
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcert idx ts art hp
  have hts : ts ≤ k.entries.length := hinv.artifactsMono.2 _ hp
  have ht : (k.entries ++ [e]).take ts = k.entries.take ts := List.take_append_of_le_length hts
  refine ⟨σ, h1, h2, h3, h4, h5, h6, ?_, ?_, h9, h10⟩
  · change (((k.entries ++ [e]).take ts).filter (·.owner == some idx)).flatMap (·.wireRows) = _
    rw [ht]
    exact h7
  · change σ.blocks.map (·.length) = (((k.entries ++ [e]).take ts).filter (·.owner == some idx)).map
      (·.rows.length)
    rw [ht]
    exact h8

/-- `ArtifactsCertified` is preserved by truncating artifacts to a saved mark (`rollback`,
`rollbackModule`, `commitModuleRefused`).
Proof idea: `k.artifactsAt mk.artLen` is a suffix of `k.artifacts`, so `hinv.artifactsClosed.drop`
and key uniqueness keep every retained artifact's direct and transitive dependencies in the suffix
(without relying on entry timestamps), while `hinv.marksArtLen` supplies `ts ≤ mk.len`. -/
theorem ArtifactsCertified.of_truncate {secOfHash : Digest → Option ASection} {k : KM}
    {mk : Mark} {ms : List Mark}
    (hinv : KM.Inv k) (hmk : mk ∈ k.marks) (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash { k with
      entries := k.entries.take mk.len
      marks := ms
      artifacts := k.artifactsAt mk.artLen
      view := mk.view
      masked := mk.masked
      failed := false } := by
  set K' : KM := { k with entries := k.entries.take mk.len, marks := ms, artifacts := k.artifactsAt mk.artLen, view := mk.view, masked := mk.masked, failed := false } with hK'
  intro idx ts art hp
  have hsub : ∀ q ∈ k.artifactsAt mk.artLen, q ∈ k.artifacts :=
    fun q hq => (KM.artifactsAt_sublist k mk.artLen).subset hq
  have hp' : (idx, ts, art) ∈ k.artifacts := hsub _ hp
  have htsL : ts ≤ mk.len := (hinv.marksArtLen.2 mk hmk).2 _ hp
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcert idx ts art hp'
  have hnd' : ((k.artifactsAt mk.artLen).map Prod.fst).Nodup :=
    ((KM.artifactsAt_sublist k mk.artLen).map _).nodup hinv.artifactsNodup.1
  have hndn' : ((k.artifactsAt mk.artLen).map fun p => p.2.2.name).Nodup :=
    ((KM.artifactsAt_sublist k mk.artLen).map _).nodup hinv.artifactsNodup.2.1
  have hcl' : ArtifactsClosed (k.artifactsAt mk.artLen) := hinv.artifactsClosed.drop _
  -- every artifact reachable from `art.direct` is retained in the suffix
  have hkeep : ∀ m ∈ closureReach k.artifacts art.direct, ∀ ts' a', (m, ts', a') ∈ k.artifacts →
      (m, ts', a') ∈ k.artifactsAt mk.artLen := by
    intro m hm ts' a' hma
    have hdir : ∀ d ∈ art.direct, ∃ q ∈ k.artifactsAt mk.artLen, q.1 = d := fun d hd =>
      hcl'.direct_mem hp hd
    have hreach : ∃ q ∈ k.artifactsAt mk.artLen, q.1 = m :=
      closureReach_ind (P := fun x => ∃ q ∈ k.artifactsAt mk.artLen, q.1 = x) hdir
        (fun x tsx ax d hax ⟨q, hq, hq1⟩ hd => by
          have hpeq : q = (x, tsx, ax) := eq_of_mem_of_key_nodup hinv.artifactsNodup.1 (hsub q hq) hax hq1
          subst hpeq
          exact hcl'.direct_mem hq hd)
        m hm
    obtain ⟨q, hq, hq1⟩ := hreach
    have hpeq : q = (m, ts', a') := eq_of_mem_of_key_nodup hinv.artifactsNodup.1 (hsub q hq) hma hq1
    rwa [← hpeq]
  have hOf : ∀ d a, k.artifactOf d = some a → d ∈ closureReach k.artifacts art.direct →
      KM.artifactOf K' d = some a := by
    intro d a hda hd
    obtain ⟨tsd, hmd⟩ := KM.artifactOf_some hda
    exact KM.artifactOf_of_mem (k := K') hnd' (hkeep d hd tsd a hmd)
  -- referenced names resolve to retained artifacts
  have hbyName : ∀ p ∈ σ.referenced,
      KM.artifactByName K' p.1 = k.artifactByName p.1 := by
    intro p hpr
    obtain ⟨ridx, rart, hridx, hrart, hrn, _⟩ := h5 p hpr
    obtain ⟨tsr, hmr⟩ := KM.artifactOf_some hrart
    rw [← hrn, KM.artifactByName_of_mem hinv.artifactsNodup.2.1 hmr]
    exact KM.artifactByName_of_mem (k := K') hndn' (hkeep ridx hridx tsr rart hmr)
  have hdep : depRowOf K' σ = depRowOf k σ := by
    funext s i
    unfold depRowOf
    cases hs : σ.referenced[s]? with
    | none => rfl
    | some p =>
      simp only
      rw [hbyName p (List.mem_of_getElem? hs)]
  have htake : (k.entries.take mk.len).take ts = k.entries.take ts := by
    rw [List.take_take, Nat.min_eq_left htsL]
  refine ⟨σ, h1, h2, ?_, h4, ?_, ⟨h6.1, ?_⟩, ?_, ?_, h9, h10⟩
  · refine forall₂_imp_mem (fun d hd dir hdir => ?_) h3
    obtain ⟨dart, hdart, h1', h2'⟩ := hdir
    exact ⟨dart, hOf d dart hdart (closureReach_self _ _ hd), h1', h2'⟩
  · intro p hpr
    obtain ⟨ridx, rart, hridx, hrart, hrn, hrh⟩ := h5 p hpr
    refine ⟨ridx, rart, ?_, hOf ridx rart hrart hridx, hrn, hrh⟩
    exact (closureReach_sublist_closed hsub
      (fun m hm ts' a' hma => hkeep m (closureReach_mono_arts hsub
        m hm) ts' a' hma) ridx).mp hridx
  · intro s i hdepS
    obtain ⟨refName, refHash, idx', art', hs, hby, hi⟩ := h6.2 s i hdepS
    refine ⟨refName, refHash, idx', art', hs, ?_, hi⟩
    rw [show refName = (refName, refHash).1 from rfl, hbyName _ (List.mem_of_getElem? hs)]
    exact hby
  · change (((k.entries.take mk.len).take ts).filter (·.owner == some idx)).flatMap (·.wireRows) = _
    rw [htake, hdep]
    exact h7
  · change σ.blocks.map (·.length) = (((k.entries.take mk.len).take ts).filter
      (·.owner == some idx)).map (·.rows.length)
    rw [htake]
    exact h8

/-- `ArtifactsCertified` is preserved by `commitModule` when `secOfHash hhash = some σ`.
Proof idea: `refsInstalled_fresh_artifact` (from `hsec.1`) gives freshness of `M.index` and `M.name`;
existing artifacts keep their entries, `closureReach` (`closureReach_cons_fresh`), and `depRowOf`
(`depRowOf_cons_fresh`) unchanged; the new artifact satisfies `ArtifactsCertified` directly from `hsec`. -/
theorem ArtifactsCertified.of_commitModule {secOfHash : Digest → Option ASection}
    {k : KM} {M : ModuleArg} {hhash : Digest} {prov : Provenance} {σ : ASection}
    {ms' : List Mark} {v' : Option View} {msk' : List MaskedDef}
    (hinv : KM.Inv k) (hcert : ArtifactsCertified secOfHash k) (hsec : SectionOf k.flushed M σ)
    (hreg : secOfHash hhash = some σ) :
    ArtifactsCertified secOfHash { k.flushed with
      marks := ms'
      view := v'
      masked := msk'
      artifacts := (M.index, k.entries.length,
        ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst,
          rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } := by
  have hcf := hcert.of_flushed
  have hrefs := hsec.1
  have hfr := refsInstalled_fresh_artifact hinv hrefs
  set A : ModIdx × Nat × Installed := (M.index, k.entries.length,
    ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst,
      rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) with hA
  set K' : KM := { k.flushed with marks := ms', view := v', masked := msk', artifacts := A :: k.artifacts } with hK'
  have harts : K'.artifacts = A :: k.flushed.artifacts := rfl
  have hlenF : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hfresh : ∀ p ∈ k.flushed.artifacts, p.1 ≠ A.1 ∧ p.2.2.name ≠ A.2.2.name :=
    fun p hp => hfr p hp
  rw [artifactsCertified_iff]
  intro idx ts art hp
  rcases List.mem_cons.mp hp with heq | hp
  · -- the new artifact
    simp only [hA, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hdep : depRowOf K' σ = depRowOf k.flushed σ := by
      refine depRowOf_congr fun p hpr => KM.artifactByName_cons_ne harts ?_
      obtain ⟨idx', art', _, hart', hn', _⟩ := hrefs.2.2.2.2.2 p hpr
      obtain ⟨ts', hm'⟩ := KM.artifactOf_some hart'
      rw [← hn']
      exact (hfresh _ hm').2
    have hall : (K'.entries.take k.entries.length) = k.flushed.entries := by
      change k.flushed.entries.take k.entries.length = _
      rw [List.take_of_length_le (by rw [hlenF])]
    have hown := hsec.2.2.1
    have hrowsEq : (fun i : Nat => (((rowNamesOf (k.flushed.entries.filter
        (·.owner == some M.index)))[i]?).getD (Lean.Name.anonymous : Name))) =
        (fun i : Nat => ((((k.flushed.entries.filter (·.owner == some M.index)).flatMap
          (·.wireRows))[i]?).map (fun r : Row => r.name)).getD (Lean.Name.anonymous : Name)) := by
      funext i
      simp [rowNamesOf, List.getElem?_map]
    refine ⟨σ, hreg, hrefs.1.symm, ?_, hrefs.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.forall₂_map_left_iff]
      refine forall₂_imp_mem (fun imp himp dir hdir => ?_) hrefs.2.2.2.1
      obtain ⟨art', hart', hn', hh', hh'', _⟩ := hdir
      obtain ⟨ts', hm'⟩ := KM.artifactOf_some hart'
      exact ⟨art', by rw [KM.artifactOf_cons_ne harts (hfresh _ hm').1]; exact hart', hn',
        hh'.trans hh''⟩
    · intro p hpr
      obtain ⟨ridx, rart, hridx, hrart, hrn, hrh, _⟩ := hrefs.2.2.2.2.2 p hpr
      obtain ⟨tsr, hmr⟩ := KM.artifactOf_some hrart
      refine ⟨ridx, rart, ?_, by rw [KM.artifactOf_cons_ne harts (hfresh _ hmr).1]; exact hrart,
        hrn, hrh⟩
      rw [harts]
      refine (closureReach_cons_head_fresh hinv.artifactsClosed (fun q hq => (hfresh q hq).1)
        ?_ ridx).mpr hridx
      intro d hd
      obtain ⟨imp, himp, rfl⟩ := List.mem_map.mp hd
      obtain ⟨dir, art', hart', _⟩ := forall₂_exists_left hrefs.2.2.2.1 imp himp
      exact (KM.artifactOf_isSome_iff (k := k.flushed)).mp (by rw [hart']; rfl)
    · refine ⟨hsec.2.1.1, fun s i hdepS => ?_⟩
      obtain ⟨refName, refHash, idx', art', hs, hby, hi⟩ := hsec.2.1.2 s i hdepS
      refine ⟨refName, refHash, idx', art', hs, ?_, hi⟩
      obtain ⟨ts', hm', hn'⟩ := KM.artifactByName_some hby
      rw [KM.artifactByName_cons_ne harts (by rw [← hn']; exact (hfresh _ hm').2)]
      exact hby
    · rw [hall, hdep, hrowsEq]
      exact hown
    · rw [hall]
      exact hsec.2.2.2.1
    · change (rowNamesOf _).length = _
      unfold rowNamesOf
      rw [List.length_map, hown, ASection.inst_length]
    · rw [hrowsEq]
      exact hsec.2.2.2.2.2.1
  · -- an old artifact
    exact ArtCert.extend (k := k.flushed) hinv.artifactsClosed
      (fun p hp => by rw [hlenF]; exact hinv.artifactsMono.2 p hp) harts hfresh
      (fun ts' _ => rfl) hp (hcf idx ts art hp)

/-- `ArtifactsCertified` is preserved by `importModule` when `secOfHash hhash = some σ` and `new`
realizes `σ`.
Proof idea: `refsInstalled_fresh_artifact` (from `hrefs`) gives freshness of `M.index` and `M.name`;
existing artifacts' entry prefixes (`ts ≤ k.entries.length`), `closureReach`, and `depRowOf` are
unchanged; the new artifact satisfies `ArtifactsCertified` from `hrefs` + `hreal`. -/
theorem ArtifactsCertified.of_importModule {secOfHash : Digest → Option ASection}
    {k : KM} {M : ModuleArg} {hhash : Digest} {σ : ASection} {ν : Nat → Name} {new : List MEntry}
    (hinv : KM.Inv k) (hview : k.view = none) (hcert : ArtifactsCertified secOfHash k)
    (hrefs : RefsInstalled k.flushed M σ) (hreal : Realized k.flushed M σ ν new)
    (hreg : secOfHash hhash = some σ) :
    ArtifactsCertified secOfHash { k.flushed with
      entries := k.flushed.entries ++ new
      artifacts := (M.index, k.flushed.entries.length + new.length,
        ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) ::
        k.artifacts } := by
  have hcf := hcert.of_flushed
  have hfr := refsInstalled_fresh_artifact hinv hrefs
  obtain ⟨hbR, _, _, hfixR, _, hrowsR, hblkR, hownR, _⟩ := hreal
  set A : ModIdx × Nat × Installed := (M.index, k.flushed.entries.length + new.length,
    ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) with hA
  set K' : KM := { k.flushed with entries := k.flushed.entries ++ new, artifacts := A :: k.artifacts } with hK'
  have harts : K'.artifacts = A :: k.flushed.artifacts := rfl
  have hlenF : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hfresh : ∀ p ∈ k.flushed.artifacts, p.1 ≠ A.1 ∧ p.2.2.name ≠ A.2.2.name :=
    fun p hp => hfr p hp
  rw [artifactsCertified_iff]
  intro idx ts art hp
  rcases List.mem_cons.mp hp with heq | hp
  · simp only [hA, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hdep : depRowOf K' σ = depRowOf k.flushed σ := by
      refine depRowOf_congr fun p hpr => KM.artifactByName_cons_ne harts ?_
      obtain ⟨idx', art', _, hart', hn', _⟩ := hrefs.2.2.2.2.2 p hpr
      obtain ⟨ts', hm'⟩ := KM.artifactOf_some hart'
      rw [← hn']
      exact (hfresh _ hm').2
    -- the module's own entries in the extended state are exactly `new`
    have hold : k.flushed.entries.filter (·.owner == some M.index) = [] := by
      refine List.filter_eq_nil_iff.mpr fun e he heq => ?_
      simp only [KM.flushed, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      cases ho : e₀.owner with
      | none => simp [ho] at heq
      | some o =>
        simp only [ho, beq_iff_eq, Option.some.injEq] at heq
        rcases hinv.ownersClosed e₀ he₀ o ho with h1 | h1
        · obtain ⟨p, hp, hp1⟩ := KM.artifactOf_isSome_iff.mp h1
          exact (hfresh p hp).1 (hp1.trans heq)
        · rw [hview] at h1
          cases h1
    have hnewF : new.filter (·.owner == some M.index) = new :=
      List.filter_eq_self.mpr fun e he => by rw [(hownR e he).2.1]; simp
    have hall : (K'.entries.take (k.flushed.entries.length + new.length)).filter
        (·.owner == some M.index) = new := by
      change ((k.flushed.entries ++ new).take _).filter _ = new
      rw [List.take_of_length_le (by simp), List.filter_append, hold, hnewF, List.nil_append]
    have hnames : rowNamesOf new = (List.finRange σ.rowCount).map fun i => ν i.val := by
      unfold rowNamesOf
      rw [hrowsR, ASection.inst_map_name]
    have hlenNames : (rowNamesOf new).length = σ.rowCount := by rw [hnames]; simp
    have hown : ∀ i, i < σ.rowCount → ν i = ((rowNamesOf new)[i]?).getD .anonymous := by
      intro i hi
      rw [hnames]
      simp [hi]
    refine ⟨σ, hreg, hrefs.1.symm, ?_, hrefs.2.2.2.2.1, ?_, ?_, ?_, ?_, hlenNames,
      FixedPreserving.congr hown hfixR⟩
    · rw [List.forall₂_map_left_iff]
      refine forall₂_imp_mem (fun imp himp dir hdir => ?_) hrefs.2.2.2.1
      obtain ⟨art', hart', hn', hh', hh'', _⟩ := hdir
      obtain ⟨ts', hm'⟩ := KM.artifactOf_some hart'
      exact ⟨art', by rw [KM.artifactOf_cons_ne harts (hfresh _ hm').1]; exact hart', hn',
        hh'.trans hh''⟩
    · intro p hpr
      obtain ⟨ridx, rart, hridx, hrart, hrn, hrh, _⟩ := hrefs.2.2.2.2.2 p hpr
      obtain ⟨tsr, hmr⟩ := KM.artifactOf_some hrart
      refine ⟨ridx, rart, ?_, by rw [KM.artifactOf_cons_ne harts (hfresh _ hmr).1]; exact hrart,
        hrn, hrh⟩
      rw [harts]
      refine (closureReach_cons_head_fresh hinv.artifactsClosed (fun q hq => (hfresh q hq).1)
        ?_ ridx).mpr hridx
      intro d hd
      obtain ⟨imp, himp, rfl⟩ := List.mem_map.mp hd
      obtain ⟨dir, art', hart', _⟩ := forall₂_exists_left hrefs.2.2.2.1 imp himp
      exact (KM.artifactOf_isSome_iff (k := k.flushed)).mp (by rw [hart']; rfl)
    · refine ⟨hbR.1, fun s i hdepS => ?_⟩
      obtain ⟨refName, refHash, idx', art', hs, hby, hi⟩ := hbR.2 s i hdepS
      refine ⟨refName, refHash, idx', art', hs, ?_, hi⟩
      obtain ⟨ts', hm', hn'⟩ := KM.artifactByName_some hby
      rw [KM.artifactByName_cons_ne harts (by rw [← hn']; exact (hfresh _ hm').2)]
      exact hby
    · rw [hall, hdep, hrowsR]
      exact ASection.inst_congr hown (fun i hs => hown i (hbR.1 i hs)) (fun _ _ _ => rfl)
    · rw [hall]
      exact hblkR
  · have hlenA : ∀ p ∈ k.flushed.artifacts, p.2.1 ≤ k.flushed.entries.length := fun p hp => by
      rw [hlenF]; exact hinv.artifactsMono.2 p hp
    exact ArtCert.extend (k := k.flushed) hinv.artifactsClosed hlenA harts hfresh
      (fun ts' hts' => List.take_append_of_le_length hts') hp (hcf idx ts art hp)

/-- `ArtifactsCertified` is preserved by `loadBootstrap` and `thaw`.
Proof idea: neither changes `entries` or `artifacts`. -/
theorem ArtifactsCertified.of_loadBootstrap {secOfHash : Digest → Option ASection}
    {k : KM} (isRoot : Bool) (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash (k.loadBootstrap isRoot) := by
  exact hcert

theorem ArtifactsCertified.of_thaw {secOfHash : Digest → Option ASection}
    {fr : FrozenK} (hcert : ArtifactsCertified secOfHash fr) :
    ArtifactsCertified secOfHash fr.thaw := by
  exact hcert

/-- `ArtifactsCertified` is preserved by every non-import `KM.Step` under `NoHashCollision` when
committed section bytes lie in `emitted`.
Proof idea: case split on `KM.Step`; dispatch to `of_flushed`, `of_append_entry`, `of_truncate`,
and `of_commitModule` (using `secOfHashFrom_of_encodes`). -/
theorem ArtifactsCertified.of_localStep {blake3 : List UInt8 → Digest} {emitted : List (List UInt8)}
    {k k' : KM} {c : MCall} {o : MOutcome}
    (hnc : NoHashCollision blake3 emitted)
    (hinv : KM.Inv k) (hcert : ArtifactsCertified (secOfHashFrom blake3 emitted) k)
    (hstep : KM.Step blake3 k c o k')
    (hnoImp : ∀ M bytes h, c = .importModule M bytes h → o ≠ .ok)
    (hemit : ∀ M prov bytes h, c = .commitModule M prov → o = .section bytes h → bytes ∈ emitted) :
    ArtifactsCertified (secOfHashFrom blake3 emitted) k' := by
  cases hstep with
  | other => exact hcert
  | declareIdentical _ _ => exact hcert
  | declareNow _ _ _ _ _ _ => exact hcert.of_append_entry hinv
  | declareDeferred _ _ _ _ => exact hcert.of_append_entry hinv
  | declareRefused => exact hcert
  | flush _ _ => exact hcert.of_flushed
  | flushRefused => exact hcert
  | query _ _ _ => exact hcert.of_flushed
  | checkpoint _ _ => exact hcert.of_flushed
  | commit _ _ _ _ _ => exact hcert.of_flushed
  | rollback hm _ => exact hcert.of_truncate hinv (by rw [hm]; exact List.mem_cons_self ..)
  | sessionRefusedBefore _ => exact hcert
  | sessionRefusedInFlush _ => exact hcert
  | sessionRefusedAfter _ _ _ => exact hcert.of_flushed
  | nameNative _ _ _ => exact hcert
  | nameNativeRefused => exact hcert
  | beginModule _ _ _ _ _ _ _ => exact hcert.of_flushed
  | beginModuleRefusedBefore => exact hcert
  | beginModuleRefusedInFlush => exact hcert
  | beginModuleRefusedAfter _ _ => exact hcert.of_flushed
  | @commitModule M prov v mIn mOut ms σ bytes h _ _ _ _ _ _ _ _ _ hsec henc hblake =>
    have hreg : secOfHashFrom blake3 emitted h = some σ := by
      rw [← hblake]
      exact secOfHashFrom_of_encodes hnc (hemit M prov bytes h rfl rfl) henc
    exact hcert.of_commitModule hinv hsec hreg
  | commitModuleRefused hm _ _ => exact hcert.of_truncate hinv (by rw [hm]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | commitModuleUnowned => exact hcert
  | @importModule M bytes h _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd rfl (hnoImp M bytes h rfl)
  | importModuleRefusedBefore => exact hcert
  | importModuleRefusedInFlush => exact hcert
  | importModuleRefusedAfter _ _ => exact hcert.of_flushed
  | rollbackModule hm _ _ => exact hcert.of_truncate hinv (by rw [hm]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | rollbackModuleRefused => exact hcert
  | enterRootView _ _ _ _ _ _ => exact hcert
  | enterRootViewRefused => exact hcert
  | writeBootstrap _ _ _ _ _ _ _ => exact hcert
  | writeBootstrapRefused => exact hcert

/-! ### Acyclic multi-process DAG soundness theorem -/

/-- A site `(run, step)` in a finite family of `KM` runs. -/
structure EventPos where
  run : Nat
  step : Nat
  deriving DecidableEq, Repr

/-- Lexicographic order on `DagSite`: `(r₁, s₁) < (r₂, s₂)` iff `r₁ < r₂ ∨ (r₁ = r₂ ∧ s₁ < s₂)`. -/
def EventPos.lt (a b : EventPos) : Prop :=
  a.run < b.run ∨ (a.run = b.run ∧ a.step < b.step)

/-- `DagSite.lt` is well-founded (enabling strong induction over acyclic families).
Proof idea: inverse image of `Prod.Lex Nat.lt Nat.lt` under `fun s => (s.run, s.step)`. -/
theorem EventPos.lt_wf : WellFounded EventPos.lt := by
  refine Subrelation.wf
    (r := InvImage (Prod.Lex (· < ·) (· < ·)) (fun s : EventPos => (s.run, s.step))) ?_
    (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
  intro a b hab
  exact Prod.lex_def.mpr hab

/-- Each run's steps increase in `DagSite.lt`. -/
theorem EventPos.lt_step (r s : Nat) : EventPos.lt ⟨r, s⟩ ⟨r, s + 1⟩ :=
  Or.inr ⟨rfl, Nat.lt_succ_self s⟩

/-- One transition in a multi-process `KM` DAG, with sites ordered by `lt`: either a local `KM.Step`
(non-import), a certified module import referencing an earlier site's emitted bytes, a bootstrap
load referencing an earlier site's quiescent snapshot, or a thaw referencing an earlier site's
frozen state. -/
inductive DagTransition (blake3 : List UInt8 → Digest)
    (emitted : List (List UInt8))
    (lt : EventPos → EventPos → Prop)
    (stateAt : EventPos → KM)
    (cur : EventPos) : KM → KM → Prop where
  | localStep {k k' : KM} {c : MCall} {o : MOutcome} :
      KM.Step blake3 k c o k' →
      (∀ M bytes h, c = .importModule M bytes h → o ≠ .ok) →
      (∀ M prov bytes h, c = .commitModule M prov → o = .section bytes h → bytes ∈ emitted) →
      DagTransition blake3 emitted lt stateAt cur k k'
  | importFrom {src : EventPos} {k k' : KM}
      {M_W M_R : ModuleArg} {bytes : List UInt8} {hhash : Digest}
      {σ : ASection} {ν_R : Nat → Name} {new_R : List MEntry} :
      lt src cur →
      bytes ∈ emitted →
      (stateAt src).toK.FlushOK →
      (∀ o, o ∈ closureOfAt (stateAt src) M_W.index ↔ o ∈ closureOf (stateAt src) M_W) →
      SectionOf (stateAt src).flushed M_W σ →
      Encodes σ bytes →
      blake3 bytes = hhash →
      k.view = none →
      NoUnowned k →
      k.toK.FlushOK →
      RefsInstalled k.flushed M_R σ →
      Realized k.flushed M_R σ ν_R new_R →
      (∀ e ∈ new_R, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) →
      (∃ φ : Renaming,
        (∀ p ∈ correspPairs (stateAt src).flushed k.flushed M_W σ ν_R, φ.f p.1 = p.2) ∧
        let new := ((stateAt src).flushed.entries.filter (·.owner == some M_W.index)).map
          (MEntry.renameForImport φ M_R.index)
        k' = { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M_R.index, k.flushed.entries.length + new.length,
            ⟨M_R.name, hhash, M_R.toolchain, σ.provenance, M_R.imports.map Prod.fst,
              rowNamesOf new⟩) :: k.artifacts }) →
      DagTransition blake3 emitted lt stateAt cur k k'
  | loadBootstrapFrom {src : EventPos} {k : KM} (isRoot : Bool) :
      lt src cur →
      (stateAt src).Quiescent →
      NoUnowned (stateAt src) →
      DagTransition blake3 emitted lt stateAt cur k ((stateAt src).loadBootstrap isRoot)
  | thawFrom {src : EventPos} {k : KM} :
      lt src cur →
      (stateAt src).Quiescent →
      DagTransition blake3 emitted lt stateAt cur k (stateAt src).thaw

/-- Single-step preservation of `KM.Inv` and `ArtifactsCertified` across any `DagTransition`
under `NoHashCollision`, assuming the invariant holds at all strictly earlier sites `s < cur`.
Proof idea: case split on `htr`:
- `localStep`: `KM.inv_step` + `ArtifactsCertified.of_localStep`.
- `importFrom`: `import_realized_transfer` + `import_noncopy_transfer` + `import_entries_valid` +
  `KM.inv_importModule` + `ArtifactsCertified.of_importModule` + `secOfHashFrom_of_encodes`.
- `loadBootstrapFrom`: `KM.inv_loadBootstrap` + `ArtifactsCertified.of_loadBootstrap`.
- `thawFrom`: `KM.inv_thaw` + `ArtifactsCertified.of_thaw`. -/
theorem dag_transition_preserves {blake3 : List UInt8 → Digest} {emitted : List (List UInt8)}
    {lt : EventPos → EventPos → Prop} {stateAt : EventPos → KM} {cur : EventPos} {k k' : KM}
    (hnc : NoHashCollision blake3 emitted)
    (hprev : ∀ s : EventPos, lt s cur →
      KM.Inv (stateAt s) ∧ ArtifactsCertified (secOfHashFrom blake3 emitted) (stateAt s))
    (hk : KM.Inv k ∧ ArtifactsCertified (secOfHashFrom blake3 emitted) k)
    (htr : DagTransition blake3 emitted lt stateAt cur k k') :
    KM.Inv k' ∧ ArtifactsCertified (secOfHashFrom blake3 emitted) k' := by
  cases htr with
  | localStep hs hnoImp hemit =>
    exact ⟨KM.inv_step hk.1 hs, ArtifactsCertified.of_localStep hnc hk.1 hk.2 hs hnoImp hemit⟩
  | @importFrom src _ _ M_W M_R bytes hhash σ ν_R new_R hlt hbytes hfW hclosW hsec henc hblake
      hview hno hf hrefs hreal hnoncopy hex =>
    obtain ⟨φ, hφ, rfl⟩ := hex
    obtain ⟨hW₀, hCW₀⟩ := hprev src hlt
    have hW := KM.inv_flushed hW₀ hfW
    have hCW := hCW₀.of_flushed
    have hWMod : ∀ e ∈ (stateAt src).flushed.entries, e.owner = some M_W.index →
        e.checked = true := by
      intro e he _
      obtain ⟨e₀, -, rfl⟩ := List.mem_map.mp he
      rfl
    have hclosW' : ∀ o, o ∈ closureOfAt (stateAt src).flushed M_W.index ↔
        o ∈ closureOf (stateAt src).flushed M_W := hclosW
    have hRefsK : RefsInstalled k M_R σ := hrefs
    have hφK : ∀ p ∈ correspPairs (stateAt src).flushed k M_W σ ν_R, φ.f p.1 = p.2 := hφ
    have hflat := (deps_rename hW hk.1 hCW hk.2 hsec hRefsK (Realized.of_flushed hreal) φ hφK).2
    have hreg : secOfHashFrom blake3 emitted hhash = some σ := by
      rw [← hblake]
      exact secOfHashFrom_of_encodes hnc hbytes henc
    have hrealNew := import_realized_transfer hsec hreal hflat
    exact ⟨KM.inv_importModule hk.1 hview hno hf hrefs hrealNew
        (import_noncopy_transfer hflat hnoncopy)
        (import_entries_valid hW hk.1 hCW hk.2 hWMod hclosW' hsec hrefs hreal hφ),
      ArtifactsCertified.of_importModule hk.1 hview hk.2 hrefs hrealNew hreg⟩
  | loadBootstrapFrom isRoot hlt hq hno =>
    exact ⟨KM.inv_loadBootstrap (hprev _ hlt).1 hq hno isRoot,
      (hprev _ hlt).2.of_loadBootstrap isRoot⟩
  | thawFrom hlt hq =>
    exact ⟨KM.inv_thaw (hprev _ hlt).1 hq, (hprev _ hlt).2.of_thaw⟩

/-- Unconditional pure-model multi-process DAG soundness:
for any family of `KM` traces starting from `KM.init` and evolving by `DagTransition` along a
well-founded site order `lt` in which each run's steps increase (`DagSite.lt` is one), either
`emitted` contains an explicit BLAKE3 collision, or every state at every site satisfies `KM.Inv`
(and hence `Model.Sound (stateAt s).toK`) and `ArtifactsCertified (secOfHashFrom blake3 emitted)`.
Proof idea: excluded middle on `NoHashCollision blake3 emitted`; in the collision-free branch,
well-founded induction on `hwf` calling `KM.inv_init` / `ArtifactsCertified.of_init` at
`step = 0` and `dag_transition_preserves` at `step + 1`, then `sound_of_inv h.base`. -/
theorem dag_model_sound {blake3 : List UInt8 → Digest} {emitted : List (List UInt8)}
    {stateAt : EventPos → KM} (lt : EventPos → EventPos → Prop) (hwf : WellFounded lt)
    (hrunLt : ∀ r s, lt ⟨r, s⟩ ⟨r, s + 1⟩)
    (hinit : ∀ r, ∃ isRoot, stateAt ⟨r, 0⟩ = KM.init isRoot)
    (hstep : ∀ r s, DagTransition blake3 emitted lt stateAt ⟨r, s + 1⟩
      (stateAt ⟨r, s⟩) (stateAt ⟨r, s + 1⟩)) :
    (∃ s₁ ∈ emitted, ∃ s₂ ∈ emitted, s₁ ≠ s₂ ∧ blake3 s₁ = blake3 s₂) ∨
    (∀ site : EventPos,
      KM.Inv (stateAt site) ∧
      ArtifactsCertified (secOfHashFrom blake3 emitted) (stateAt site) ∧
      Sound (stateAt site).toK) := by
  by_cases hnc : NoHashCollision blake3 emitted
  · right
    have key : ∀ site, KM.Inv (stateAt site) ∧
        ArtifactsCertified (secOfHashFrom blake3 emitted) (stateAt site) := by
      intro site
      refine hwf.induction (C := fun site => KM.Inv (stateAt site) ∧
        ArtifactsCertified (secOfHashFrom blake3 emitted) (stateAt site)) site ?_
      intro site ih
      obtain ⟨r, st⟩ := site
      cases st with
      | zero =>
        obtain ⟨isRoot, h0⟩ := hinit r
        rw [h0]
        exact ⟨KM.inv_init isRoot, ArtifactsCertified.of_init _ isRoot⟩
      | succ st =>
        exact dag_transition_preserves hnc (fun s hs => ih s hs)
          (ih ⟨r, st⟩ (hrunLt r st)) (hstep r st)
    intro site
    obtain ⟨h1, h2⟩ := key site
    exact ⟨h1, h2, KM.sound_of_inv h1⟩
  · left
    unfold NoHashCollision at hnc
    push Not at hnc
    obtain ⟨s₁, h1, s₂, h2, hh, hne⟩ := hnc
    exact ⟨s₁, h1, s₂, h2, hne, hh⟩

end Model
