module

public import LeapRefinement.Statement.ConsistencyBridge

/-!
# Trace-level model-to-statement simulation

Factors the pure model-to-`Transcript` lockstep proof out of M5 so that M2–M4 need only supply
per-call `Model.Step` simulation (`ModelEventSim`):
- `not_allPresent_of_rowsOf` / `allPresent_of_identical`: equates `Model.Identical` vs fresh
  `RowsOf` with `stepAccepted`'s primary-name presence check;
- `PredChain`: monotone chain of `Model.Pred`s over `checkedPrefix k.entries` satisfying
  `Realizes` and `EnvExtends` at every prefix;
- `AcceptedSync` + per-event step lemmas (`acceptedSync_{init,noop,flushed_only,declare_fresh,
  settle,checkpoint,commit,rollback}`): lockstep between `Model.K` and `acceptedState`;
- `traceInv_step`, `trace_sim_core`, and `envAt_of_trace_sim`.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv Step Call Outcome RowsOf Identical
  logical allRows checkedPrefix extendPred inv_init inv_step)

/-! ### `Identical` vs `RowsOf` against `stepAccepted`'s primary-name check -/

/-- Fresh `RowsOf` declarations fail `stepAccepted`'s all-present test: none of their primary
names appeared in any earlier declaration of `es`.
Proof idea: pick `n ∈ Decl.primaryNames d` (`primaryNames_nonempty_of_rowsOf`); `RowsOf` gives
`FreshName es n`, contradicting membership in `es.flatMap (fun e => Decl.primaryNames e.decl)` via
`primaryNames_subset_rowsOf` on earlier entries. -/
theorem not_allPresent_of_rowsOf {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) :
    (Decl.primaryNames d).all
      (· ∈ es.flatMap (fun e => Decl.primaryNames e.decl)) = false := by
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ (primaryNames_nonempty_of_rowsOf hrows)
  rw [List.all_eq_false]
  refine ⟨n, hn, fun hmem => ?_⟩
  obtain ⟨E, hE, hnE⟩ := List.mem_flatMap.mp (of_decide_eq_true hmem)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
  obtain ⟨r, hr, hrn⟩ :=
    List.mem_map.mp (primaryNames_subset_rowsOf (h.rows j _ (List.getElem?_eq_getElem hj)) n hnE)
  obtain ⟨r', hr', hr'n⟩ := List.mem_map.mp (primaryNames_subset_rowsOf hrows n hn)
  exact (Model.rowsOf_names hrows).2 r' hr'
    (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨_, hE, hr⟩, hrn.trans hr'n.symm⟩)

/-- A non-recursor row installed by `RowsOf` carries a primary name of its declaration. -/
theorem rowsOf_nonRec_primary {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) {r : Row} (hr : r ∈ rs)
    (hk : ∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T) :
    r.name ∈ Decl.primaryNames d := by
  unfold Decl.primaryNames
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | «inductive» np types =>
    obtain ⟨t, ht, hn⟩ := Model.BlockRows.nonRec_primary h r hr hk
    simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    rcases hn with hn | ⟨c, hc, hn⟩
    · simp [hn]
    · simp only [List.map_cons, List.mem_cons, List.map_map]
      exact Or.inr (List.mem_map.mpr ⟨c, hc, hn.symm⟩)
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    simp only [Decl.sigs, List.map_map]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩

/-- Identical redeclarations pass `stepAccepted`'s all-present test: every primary name of `d`
was already declared as a primary name of an earlier entry in `es` (never a recursor row, because
`Identical` matches `Row.kind` against non-recursor kinds).
Proof idea: case split on `d` in `Model.Identical`, using `Inv.rows` + `row_name_shape_of_rowsOf`
on the owning entry of each matched row to recover `n ∈ Decl.primaryNames e.decl`. -/
theorem allPresent_of_identical {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {d : Decl} (hid : Identical es d) :
    (Decl.primaryNames d).all
      (· ∈ es.flatMap (fun e => Decl.primaryNames e.decl)) = true := by
  have found : ∀ n r, Model.findRow es n = some r →
      (∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T) →
      n ∈ es.flatMap (fun e => Decl.primaryNames e.decl) := by
    intro n r hf hk
    have hmem := List.mem_of_find?_eq_some hf
    have hname : r.name = n := by simpa using List.find?_some hf
    obtain ⟨E, hE, hrE⟩ := List.mem_flatMap.mp hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
    have hp := rowsOf_nonRec_primary (h.rows j _ (List.getElem?_eq_getElem hj)) hrE hk
    rw [hname] at hp
    exact List.mem_flatMap.mpr ⟨_, hE, hp⟩
  rw [List.all_eq_true]
  intro n hn
  apply decide_eq_true
  unfold Decl.primaryNames at hn
  cases d with
  | mutualDefs defs sf =>
    obtain ⟨-, -, hall⟩ := hid
    simp only [Decl.sigs, List.map_map, List.mem_map] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    obtain ⟨r, hf, hsi⟩ := hall m hm
    obtain ⟨-, hk, -⟩ := hsi
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | «inductive» np types =>
    obtain ⟨-, -, hall⟩ := hid
    simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap, List.map_cons, List.mem_cons,
      List.map_map] at hn
    obtain ⟨t, ht, hn⟩ := hn
    obtain ⟨r, hf, -, -, -, ⟨rec, refl, nst, res, idx, hk⟩, hctors⟩ := hall t ht
    rcases hn with rfl | hn
    · exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      obtain ⟨rc, hfc, -, -, -, hkc⟩ := hctors c hc
      exact found _ rc hfc fun _ _ _ _ _ _ _ h => by rw [hkc] at h; cases h
  | «axiom» sig u =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | definition sig v hs sf =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | «theorem» sig v =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | «opaque» sig v u =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | quotient sig qk =>
    obtain ⟨n', r, hn', hf, -, ⟨fam, eqName, hk⟩, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h

/-! ### Monotone `PredChain` over `checkedPrefix` -/

/-- A monotone chain of `Model.Pred`s witnessing `Realizes` and `EnvExtends` at every prefix
`0 ≤ r ≤ (checkedPrefix es).length`. -/
structure PredChain (es : List Entry) (chain : List Pred) : Prop where
  lenEq : chain.length = (checkedPrefix es).length + 1
  headSeed : chain[0]? = some Pred.seed
  rowsAt : ∀ r (hr : r < chain.length), (chain[r]'hr).rows = logical (es.take r)
  provenanceAt : ∀ r (hr : r < chain.length), (chain[r]'hr).Provenance
  realizesAt : ∀ r (hr : r < chain.length),
    Realizes (chain[r]'hr).E (Roles.ofModel (chain[r]'hr).ρ) ((es.take r).map (·.decl))
  extendsStep : ∀ r (hr : r + 1 < chain.length),
    EnvExtends (chain[r]'(Nat.lt_of_succ_lt hr)).E
      (Roles.ofModel (chain[r]'(Nat.lt_of_succ_lt hr)).ρ)
      (chain[r + 1]'hr).E (Roles.ofModel (chain[r + 1]'hr).ρ)

/-- `PredChain` transitivity: any `r₁ ≤ r₂ < chain.length` satisfies `EnvExtends`.
Proof idea: induction on `r₂ - r₁` using `EnvExtends.refl`, `EnvExtends.trans`, and
`hc.extendsStep`. -/
theorem PredChain.extends_le {es : List Entry} {chain : List Pred}
    (hc : PredChain es chain) {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (hr₂ : r₂ < chain.length) :
    EnvExtends (chain[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).E
      (Roles.ofModel (chain[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).ρ)
      (chain[r₂]'hr₂).E (Roles.ofModel (chain[r₂]'hr₂).ρ) := by
  induction r₂, hle using Nat.le_induction with
  | base => exact EnvExtends.refl _ _
  | succ r₂ hle ih =>
    exact EnvExtends.trans (ih (Nat.lt_of_succ_lt hr₂)) (hc.extendsStep r₂ hr₂)

/-- Initial `PredChain` at `K.init`.
Proof idea: `realizes_seed`. -/
theorem predChain_init : PredChain List.nil ([Pred.seed]) where
  lenEq := rfl
  headSeed := rfl
  rowsAt r hr := by
    obtain rfl : r = 0 := by simpa using hr
    rfl
  provenanceAt r hr := by
    obtain rfl : r = 0 := by simpa using hr
    exact Model.provenance_seed
  realizesAt r hr := by
    obtain rfl : r = 0 := by simpa using hr
    exact realizes_pred_seed
  extendsStep r hr := by simp at hr

theorem checkedPrefix_length_le (es : List Entry) : (checkedPrefix es).length ≤ es.length :=
  (List.takeWhile_sublist _).length_le

/-- Below the checked-prefix length, cutting `es` keeps every entry checked. -/
theorem checkedPrefix_take {es : List Entry} {cut : Nat} (hcut : cut ≤ (checkedPrefix es).length) :
    checkedPrefix (es.take cut) = es.take cut := by
  have hpre : es.take cut = (checkedPrefix es).take cut := by
    unfold checkedPrefix at hcut ⊢
    rw [List.prefix_iff_eq_take.mp (List.takeWhile_prefix (·.checked) (l := es)), List.take_take,
      Nat.min_eq_left hcut]
  unfold checkedPrefix
  refine takeWhile_eq_self_of_all fun x hx => ?_
  rw [hpre] at hx
  exact pred_of_mem_takeWhile (List.mem_of_mem_take hx)

theorem checkedPrefix_take_length {es : List Entry} {cut : Nat}
    (hcut : cut ≤ (checkedPrefix es).length) : (checkedPrefix (es.take cut)).length = cut := by
  rw [checkedPrefix_take hcut, List.length_take]
  exact Nat.min_eq_left (hcut.trans (checkedPrefix_length_le es))

theorem flushed_map_decl (k : K) : k.flushed.entries.map (·.decl) = k.entries.map (·.decl) := by
  simp [K.flushed, List.map_map, Function.comp_def]

theorem flushed_take_map_decl (k : K) (n : Nat) :
    (k.flushed.entries.take n).map (·.decl) = (k.entries.take n).map (·.decl) := by
  rw [List.map_take, flushed_map_decl, ← List.map_take]

theorem checkedPrefix_flushed_length (k : K) :
    (checkedPrefix k.flushed.entries).length = k.entries.length := by
  have : checkedPrefix k.flushed.entries = k.flushed.entries := by
    unfold checkedPrefix
    refine takeWhile_eq_self_of_all fun x hx => ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    rfl
  rw [this]; simp [K.flushed]

theorem checkedPrefix_le_flushed (k : K) :
    (checkedPrefix k.entries).length ≤ (checkedPrefix k.flushed.entries).length := by
  rw [checkedPrefix_flushed_length]; exact checkedPrefix_length_le _

/-- `PredChain` without its length clause. -/
structure ChainOK (es : List Entry) (chain : List Pred) : Prop where
  headSeed : chain[0]? = some Pred.seed
  rowsAt : ∀ r (hr : r < chain.length), (chain[r]'hr).rows = logical (es.take r)
  provenanceAt : ∀ r (hr : r < chain.length), (chain[r]'hr).Provenance
  realizesAt : ∀ r (hr : r < chain.length),
    Realizes (chain[r]'hr).E (Roles.ofModel (chain[r]'hr).ρ) ((es.take r).map (·.decl))
  extendsStep : ∀ r (hr : r + 1 < chain.length),
    EnvExtends (chain[r]'(Nat.lt_of_succ_lt hr)).E
      (Roles.ofModel (chain[r]'(Nat.lt_of_succ_lt hr)).ρ)
      (chain[r + 1]'hr).E (Roles.ofModel (chain[r + 1]'hr).ρ)

theorem PredChain.chainOK {es : List Entry} {chain : List Pred} (hc : PredChain es chain) :
    ChainOK es chain :=
  ⟨hc.headSeed, hc.rowsAt, hc.provenanceAt, hc.realizesAt, hc.extendsStep⟩

theorem ChainOK.predChain {es : List Entry} {chain : List Pred} (hc : ChainOK es chain)
    (hl : chain.length = (checkedPrefix es).length + 1) : PredChain es chain :=
  ⟨hl, hc.headSeed, hc.rowsAt, hc.provenanceAt, hc.realizesAt, hc.extendsStep⟩

/-- `ChainOK` only reads `logical` and the declarations of the prefixes it covers. -/
theorem ChainOK.congr {es es' : List Entry} {chain : List Pred} (hc : ChainOK es chain)
    (h : ∀ r, r < chain.length → logical (es'.take r) = logical (es.take r) ∧
      (es'.take r).map (·.decl) = (es.take r).map (·.decl)) :
    ChainOK es' chain where
  headSeed := hc.headSeed
  rowsAt r hr := by rw [(h r hr).1]; exact hc.rowsAt r hr
  provenanceAt := hc.provenanceAt
  realizesAt r hr := by rw [(h r hr).2]; exact hc.realizesAt r hr
  extendsStep := hc.extendsStep

theorem inv_entries {k : K} (h : Inv k) : Inv ⟨k.entries, List.nil, false⟩ :=
  ⟨h.rows, h.checks, h.spelled, h.refsInCone, ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩

/-- Append one predecessor to a `ChainOK` covering `es.take j`, along the checked entry `es[j]`. -/
theorem ChainOK.extend {es : List Entry} {chain : List Pred} {j : Nat}
    (hc : ChainOK es chain) (hlen : chain.length = j + 1) (hj : j < es.length)
    (hinv : Inv ⟨es, List.nil, false⟩)
    (hchk : Model.Checks es[j].spelled (es.take j) es[j].decl es[j].rows) :
    ∃ P', ChainOK es (chain ++ [P']) := by
  have hjc : j < chain.length := by omega
  have hP : (chain[j]'hjc).rows = logical (es.take j) := hc.rowsAt j hjc
  have hrows : RowsOf (es.take j) es[j].decl es[j].rows :=
    hinv.rows j _ (List.getElem?_eq_getElem hj)
  have hhosts : Model.Hosts (chain[j]'hjc) .id
      (Model.cone es[j].spelled (es.take j) es[j].decl es[j].rows) := by
    intro r hr
    rw [Model.Row.rename_id, hP]
    exact (Model.cone_sublist _ _ _ _).subset hr
  have hclosed : Model.RowRefsClosed
      (Model.cone es[j].spelled (es.take j) es[j].decl es[j].rows) :=
    Model.rowRefsClosed_cone_of_pred (chain[j]'hjc) hP (hinv.rows_take j)
  obtain ⟨ev'⟩ := hchk hclosed _ .id hhosts (Model.RecStable.id _)
  have ev : Model.CheckEv (chain[j]'hjc) es[j].decl es[j].rows := by
    rw [Model.Decl.rename_id, Model.rows_rename_id] at ev'
    exact ev'
  have hprov : (chain[j]'hjc).Provenance := hc.provenanceAt j hjc
  obtain ⟨hext, hreal⟩ := realizes_step _ (inv_take hinv j) hP hrows ev hprov (hc.realizesAt j hjc)
  refine ⟨extendPred _ hP hrows ev hprov, ?_⟩
  have htake : es.take (j + 1) = es.take j ++ [es[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have hlast : ∀ (r : Nat) (hr : r < (chain ++ [extendPred _ hP hrows ev hprov]).length),
      ¬ r < chain.length → (chain ++ [extendPred _ hP hrows ev hprov])[r]'hr =
        extendPred _ hP hrows ev hprov := by
    intro r hr hlt
    simp only [List.length_append, List.length_singleton] at hr
    rw [List.getElem_append_right (by omega)]
    simp
  have hleft : ∀ (r : Nat) (hr : r < (chain ++ [extendPred _ hP hrows ev hprov]).length)
      (hlt : r < chain.length), (chain ++ [extendPred _ hP hrows ev hprov])[r]'hr = chain[r] :=
    fun r _ hlt => List.getElem_append_left hlt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by omega)]; exact hc.headSeed
  · intro r hr
    by_cases hlt : r < chain.length
    · rw [hleft r hr hlt]; exact hc.rowsAt r hlt
    · have hrj : r = j + 1 := by simp only [List.length_append, List.length_singleton] at hr; omega
      subst hrj
      rw [hlast _ hr hlt, Model.extendPred_rows (sp := es[j].spelled), htake, Model.logical_append, ← hP]
      rfl
  · intro r hr
    by_cases hlt : r < chain.length
    · rw [hleft r hr hlt]; exact hc.provenanceAt r hlt
    · rw [hlast _ hr hlt]; exact Model.extendPred_provenance _ _ _ _ _
  · intro r hr
    by_cases hlt : r < chain.length
    · rw [hleft r hr hlt]; exact hc.realizesAt r hlt
    · have hrj : r = j + 1 := by simp only [List.length_append, List.length_singleton] at hr; omega
      subst hrj
      rw [hlast _ hr hlt, htake, List.map_append]
      exact hreal
  · intro r hr
    by_cases hlt : r + 1 < chain.length
    · rw [hleft (r + 1) hr hlt, hleft r _ (by omega)]; exact hc.extendsStep r hlt
    · have hrj : r = j := by simp only [List.length_append, List.length_singleton] at hr; omega
      subst hrj
      rw [hlast _ hr hlt, hleft r _ (by omega)]
      exact hext

theorem checkedPrefix_append_length (es : List Entry) (e : Entry) :
    (checkedPrefix (es ++ [e])).length =
      if (checkedPrefix es).length = es.length ∧ e.checked = true then es.length + 1
      else (checkedPrefix es).length := by
  unfold checkedPrefix
  induction es with
  | nil => cases h : e.checked <;> simp [h]
  | cons a t ih =>
    cases ha : a.checked
    · simp [ha]
    · simp only [List.cons_append, List.takeWhile_cons, ha, ↓reduceIte, List.length_cons, ih]
      split <;> split <;> simp_all

theorem take_append_single_of_le {es : List Entry} {e : Entry} {r : Nat} (hr : r ≤ es.length) :
    (es ++ [e]).take r = es.take r :=
  List.take_append_of_le_length hr

/-- Extending a `PredChain` when appending one entry (checked or deferred), preserving the entire
existing prefix `chain` verbatim.
Proof idea: if `checkedPrefix` did not grow (e.g. deferred or preceded by a deferred entry), keep
`chain`; otherwise append `extendPred` via `realizes_step`. -/
theorem predChain_append_entry {es : List Entry} {e : Entry} {chain : List Pred}
    (h : Inv ⟨es ++ [e], List.nil, false⟩) (hc : PredChain es chain) :
    ∃ chain', PredChain (es ++ [e]) chain' ∧
      chain'.take chain.length = chain := by
  have hcl := checkedPrefix_length_le es
  have hlen := hc.lenEq
  have hcong : ChainOK (es ++ [e]) chain := hc.chainOK.congr fun r hr => by
    rw [take_append_single_of_le (by omega)]; exact ⟨rfl, rfl⟩
  have hcp := checkedPrefix_append_length es e
  by_cases hfull : (checkedPrefix es).length = es.length ∧ e.checked = true
  · simp only [hfull, and_self, ↓reduceIte] at hcp
    have he : (es ++ [e])[es.length]? = some e := by simp
    have hchk := h.checks es.length e he hfull.2
    have hj : es.length < (es ++ [e]).length := by simp
    have hget : (es ++ [e])[es.length] = e := by simp
    obtain ⟨P', hP'⟩ := hcong.extend (j := es.length) (by omega) hj h (by
      rw [hget]
      have : (es ++ [e]).take es.length = es := by simp
      change Model.Checks e.spelled ((⟨es ++ [e], List.nil, false⟩ : K).entries.take es.length)
        e.decl e.rows at hchk
      exact hchk)
    exact ⟨chain ++ [P'], hP'.predChain (by simp [hcp]; omega), List.take_left' rfl⟩
  · simp only [hfull, ↓reduceIte] at hcp
    exact ⟨chain, hcong.predChain (by rw [hcp]; exact hlen), List.take_length⟩

/-- Extending a `PredChain` across a flush (`k.flushed`), preserving the existing prefix `chain`
verbatim.
Proof idea: induct from `chain.length - 1` up to `es.length`, appending `extendPred` via
`realizes_step` at each newly checked entry. -/
theorem predChain_flush {k : K} {chain : List Pred}
    (h : Inv k) (hf : k.FlushOK) (hc : PredChain k.entries chain) :
    ∃ chain', PredChain k.flushed.entries chain' ∧
      chain'.take chain.length = chain := by
  have hinv := inv_entries h
  have hcl := checkedPrefix_length_le k.entries
  have hlen := hc.lenEq
  have build : ∀ n, (checkedPrefix k.entries).length ≤ n → n ≤ k.entries.length →
      ∃ chain', ChainOK k.entries chain' ∧ chain'.length = n + 1 ∧ chain'.take chain.length = chain := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; exact ⟨chain, hc.chainOK, hlen, List.take_length⟩
    | succ n hn ih =>
      intro hle
      obtain ⟨c, hc', hcl', htk⟩ := ih (by omega)
      have hj : n < k.entries.length := by omega
      have he : k.entries[n]? = some k.entries[n] := List.getElem?_eq_getElem hj
      have hchk : Model.Checks k.entries[n].spelled (k.entries.take n) k.entries[n].decl
          k.entries[n].rows := by
        cases hck : k.entries[n].checked
        · exact hf n _ he hck
        · exact h.checks n _ he hck
      obtain ⟨P', hP'⟩ := hc'.extend hcl' hj hinv hchk
      refine ⟨c ++ [P'], hP', by simp [hcl'], ?_⟩
      rw [List.take_append_of_le_length (by omega), htk]
  obtain ⟨c, hc', hcl', htk⟩ := build k.entries.length (by omega) le_rfl
  refine ⟨c, (hc'.congr fun r _ => ?_).predChain (by rw [hcl', checkedPrefix_flushed_length]), htk⟩
  constructor
  · simp [K.flushed, logical, List.flatMap_map, ← List.map_take]
  · rw [flushed_take_map_decl]

/-- Truncating a `PredChain` on rollback to `cut ≤ (checkedPrefix es).length`.
Proof idea: `chain.take (cut + 1)` inherits `headSeed`, `rowsAt`, `realizesAt`, `extendsStep`
since `cut ≤ (checkedPrefix es).length` implies `checkedPrefix (es.take cut) = es.take cut`. -/
theorem predChain_rollback {es : List Entry} {chain : List Pred} {cut : Nat}
    (hc : PredChain es chain) (hcut : cut ≤ (checkedPrefix es).length) :
    PredChain (es.take cut) (chain.take (cut + 1)) := by
  have hlen : cut + 1 ≤ chain.length := by rw [hc.lenEq]; omega
  have htk : ∀ r, r < (chain.take (cut + 1)).length → r ≤ cut ∧ r < chain.length := by
    intro r hr; simp only [List.length_take] at hr; omega
  have hes : ∀ r, r ≤ cut → (es.take cut).take r = es.take r := by
    intro r hr; rw [List.take_take, Nat.min_eq_left hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_take, Nat.min_eq_left hlen, checkedPrefix_take_length hcut]
  · rw [List.getElem?_take]; simp only [Nat.zero_lt_succ, ↓reduceIte]; exact hc.headSeed
  · intro r hr
    obtain ⟨hr₁, hr₂⟩ := htk r hr
    rw [List.getElem_take, hes r hr₁]; exact hc.rowsAt r hr₂
  · intro r hr
    rw [List.getElem_take]; exact hc.provenanceAt r (htk r hr).2
  · intro r hr
    obtain ⟨hr₁, hr₂⟩ := htk r hr
    rw [List.getElem_take, hes r hr₁]; exact hc.realizesAt r hr₂
  · intro r hr
    rw [List.getElem_take, List.getElem_take]
    exact hc.extendsStep r (htk (r + 1) hr).2

/-! ### Lockstep between `Model.K` and `AcceptedState` -/

/-- Number of leading settled entries in `st.decls` (`·.2 = true`). -/
def settledCount (decls : List (Decl × Bool)) : Nat :=
  (decls.takeWhile (·.2)).length

/-- Lockstep invariant between model state `k`, open checkpoint token IDs `tids`, and
`st = acceptedState (tr.take i) ms iid`. -/
structure AcceptedSync (k : K) (tids : List TokenId) (st : SettledState) : Prop where
  declsEq : st.decls.map Prod.fst = k.entries.map (·.decl)
  settledPrefix : ∀ (j : Nat) (p : Decl × Bool), st.decls[j]? = some p →
    (p.2 = true ↔ j < settledCount st.decls)
  settledLeChecked : settledCount st.decls ≤ (checkedPrefix k.entries).length
  marksLen : k.marks.length = tids.length
  savedLen : st.saved.length = tids.length
  savedAt : ∀ (r : Nat) (hr : r < tids.length),
    let tid := tids[r]'hr
    let cut := k.marks[r]'(marksLen ▸ hr)
    let sv := st.saved[r]'(savedLen ▸ hr)
    sv.1 = tid ∧
    sv.2.map Prod.fst = (k.entries.take cut).map (·.decl) ∧
    (∀ p ∈ sv.2, p.2 = true) ∧
    cut ≤ (checkedPrefix k.entries).length

/-- Under `AcceptedSync`, `accepted` equals the first `settledCount` declarations of `k.entries`.
Proof idea: `settledPrefix` turns `st.decls.filter (·.2)` into `st.decls.take (settledCount st.decls)`. -/
theorem AcceptedSync.accepted_eq {k : K} {tids : List TokenId} {st : SettledState}
    (hs : AcceptedSync k tids st) :
    (st.decls.filter (·.2)).map Prod.fst =
      (k.entries.take (settledCount st.decls)).map (·.decl) := by
  have key : ∀ l : List (Decl × Bool), (∀ (j : Nat) (p : Decl × Bool), l[j]? = some p →
      (p.2 = true ↔ j < settledCount l)) → l.filter (·.2) = l.takeWhile (·.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hl
      cases ha : a.2
      · have hz : settledCount (a :: t) = 0 := by simp [settledCount, ha]
        have hall : ∀ x ∈ t, x.2 = false := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have := hl (j + 1) t[j] (by simp [hj])
          rw [hz] at this
          simpa using this
        simp only [List.filter_cons, ha, List.takeWhile_cons]
        simpa [List.filter_eq_nil_iff] using hall
      · have hs : settledCount (a :: t) = settledCount t + 1 := by
          simp [settledCount, ha]
        simp only [List.filter_cons, ha, ↓reduceIte, List.takeWhile_cons]
        congr 1
        exact ih fun j p hp => by
          have := hl (j + 1) p (by simpa using hp)
          rw [hs] at this
          simpa using this
  rw [key _ hs.settledPrefix, List.prefix_iff_eq_take.mp (List.takeWhile_prefix (·.2) (l := st.decls))]
  change (st.decls.take (settledCount st.decls)).map Prod.fst = _
  rw [List.map_take, hs.declsEq, ← List.map_take]

/-! ### Per-event `AcceptedSync` step lemmas -/

/-- `AcceptedSync` at `K.init`, `tids = []`, `⟨List.nil, List.nil⟩`.
Proof idea: every list is empty. -/
theorem acceptedSync_init : AcceptedSync K.init List.nil ⟨List.nil, List.nil⟩ where
  declsEq := rfl
  settledPrefix _ _ h := by simp at h
  settledLeChecked := Nat.zero_le _
  marksLen := rfl
  savedLen := rfl
  savedAt _ hr := absurd hr (Nat.not_lt_zero _)

/-- `AcceptedSync` is preserved by any no-op or `failed := true` step that leaves `entries` and
`marks` unchanged.
Proof idea: `AcceptedSync` depends only on `k.entries` and `k.marks`. -/
theorem acceptedSync_noop {k k' : K} {tids : List TokenId} {st : SettledState}
    (hs : AcceptedSync k tids st)
    (he : k'.entries = k.entries) (hm : k'.marks = k.marks) :
    AcceptedSync k' tids st := by
  obtain ⟨es', ms', f'⟩ := k'
  obtain ⟨es, ms, f⟩ := k
  simp only at he hm
  subst he hm
  obtain ⟨a, b, c, d, e, g⟩ := hs
  exact ⟨a, b, c, d, e, g⟩

/-- `AcceptedSync` is preserved by `refusedAfter` (`k' = k.flushed`, `st` unchanged).
Proof idea: `k.flushed.entries` has the same `decl`s and a longer `checkedPrefix` (`k.entries.length`). -/
theorem acceptedSync_flushed_only {k : K} {tids : List TokenId} {st : SettledState}
    (hs : AcceptedSync k tids st) :
    AcceptedSync k.flushed tids st where
  declsEq := by rw [flushed_map_decl]; exact hs.declsEq
  settledPrefix := hs.settledPrefix
  settledLeChecked := hs.settledLeChecked.trans (checkedPrefix_le_flushed k)
  marksLen := hs.marksLen
  savedLen := hs.savedLen
  savedAt r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := hs.savedAt r hr
    exact ⟨h1, by rw [flushed_take_map_decl]; exact h2, h3, h4.trans (checkedPrefix_le_flushed k)⟩

/-- `AcceptedSync` is preserved when a fresh declaration `d` is appended (`declareNow` or
`declareDeferred`) as pending `(d, false)` in `st.decls`.
Proof idea: `settledCount (st.decls ++ [(d, false)]) = settledCount st.decls` (since `false` stops
`takeWhile` if all prior were `true`, or lies after an earlier `false`), and `(checkedPrefix)` can
only grow; `k.entries.take cut` is unchanged since `cut ≤ k.entries.length`. -/
theorem acceptedSync_declare_fresh {k : K} {tids : List TokenId} {st : SettledState}
    (hs : AcceptedSync k tids st) (e : Entry) :
    AcceptedSync { k with entries := k.entries ++ [e] } tids
      { st with decls := st.decls ++ [(e.decl, false)] } := by
  have hcount : ∀ l : List (Decl × Bool), settledCount (l ++ [(e.decl, false)]) = settledCount l := by
    intro l
    induction l with
    | nil => simp [settledCount]
    | cons a t ih =>
      cases ha : a.2 <;> simp_all [settledCount]
  have hcle : settledCount st.decls ≤ st.decls.length := (List.takeWhile_sublist _).length_le
  have hck : (checkedPrefix k.entries).length ≤ (checkedPrefix (k.entries ++ [e])).length := by
    have key : ∀ l : List Entry, (l.takeWhile (·.checked)).length ≤
        ((l ++ [e]).takeWhile (·.checked)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => cases h : a.checked <;> simp [h, ih]
    exact key k.entries
  have hlenk : (checkedPrefix k.entries).length ≤ k.entries.length := checkedPrefix_length_le _
  refine ⟨?_, ?_, ?_, hs.marksLen, hs.savedLen, ?_⟩
  · simp only [List.map_append, hs.declsEq]; rfl
  · intro j p hp
    rw [hcount]
    rcases Model.getElem?_append_singleton hp with ⟨hj, hp'⟩ | ⟨rfl, rfl⟩
    · exact hs.settledPrefix j p hp'
    · simp only [Bool.false_eq_true, false_iff]; omega
  · rw [hcount]; exact hs.settledLeChecked.trans hck
  · intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hs.savedAt r hr
    refine ⟨h1, ?_, h3, h4.trans hck⟩
    simp only
    rw [List.take_append_of_le_length (h4.trans hlenk)]
    exact h2

/-- `AcceptedSync` is preserved when `k` flushes (`k.flushed`) and `st` marks all declarations
settled (`flush .ok`, `query .answer`).
Proof idea: every entry in `st.decls.map (·.1, true)` has `.2 = true`, so `settledCount = length`,
matching `(checkedPrefix k.flushed.entries).length = k.entries.length`. -/
theorem acceptedSync_settle {k : K} {tids : List TokenId} {st : SettledState}
    (hs : AcceptedSync k tids st) :
    AcceptedSync k.flushed tids
      { st with decls := st.decls.map fun p => (p.1, true) } := by
  have hdl : st.decls.length = k.entries.length := by
    simpa using congrArg List.length hs.declsEq
  have hsc : settledCount (st.decls.map fun p => (p.1, true)) = st.decls.length := by
    unfold settledCount
    rw [takeWhile_eq_self_of_all fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; rfl]
    simp
  refine ⟨?_, ?_, ?_, hs.marksLen, hs.savedLen, ?_⟩
  · rw [flushed_map_decl, ← hs.declsEq]; simp [List.map_map, Function.comp_def]
  · intro j p hp
    rw [hsc]
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    simp only [List.length_map] at hj
    simp [hj]
  · rw [hsc, hdl, checkedPrefix_flushed_length]
  · intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hs.savedAt r hr
    exact ⟨h1, by rw [flushed_take_map_decl]; exact h2, h3, h4.trans (checkedPrefix_le_flushed k)⟩

/-- `AcceptedSync` is preserved on `checkpoint .ok tid` (flush + push mark `k.entries.length` and
saved snapshot `(tid, settled)`).
Proof idea: combine `acceptedSync_settle` with the new head entry at `r = 0` (`cut = k.entries.length`). -/
theorem acceptedSync_checkpoint {k : K} {tids : List TokenId} {st : SettledState}
    (hs : AcceptedSync k tids st) (tid : TokenId) :
    let settled := st.decls.map fun p => (p.1, true)
    AcceptedSync { k.flushed with marks := k.entries.length :: k.marks } (tid :: tids)
      ⟨settled, (tid, settled) :: st.saved⟩ := by
  intro settled
  have hset := acceptedSync_settle hs
  refine ⟨hset.declsEq, hset.settledPrefix, hset.settledLeChecked, ?_, ?_, ?_⟩
  · simp [hs.marksLen]
  · simp [hs.savedLen]
  · intro r hr
    cases r with
    | zero =>
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change settled.map Prod.fst = (k.flushed.entries.take k.entries.length).map (·.decl)
        rw [flushed_take_map_decl, List.take_length, ← hs.declsEq]
        simp [settled, List.map_map, Function.comp_def]
      · intro p hp
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hp
        rfl
      · change k.entries.length ≤ (checkedPrefix k.flushed.entries).length
        rw [checkedPrefix_flushed_length]
    | succ r => exact hset.savedAt r (by simpa using hr)

/-- `AcceptedSync` is preserved on `commitCp .ok tid` (flush + pop matching top mark/saved entry).
Proof idea: `acceptedSync_settle` + `hs.savedAt (r + 1)` after popping head `(tid, _)`. -/
theorem acceptedSync_commit {k : K} {m : Nat} {ms : List Nat}
    {tid : TokenId} {rest : List TokenId} {st : SettledState}
    (hs : AcceptedSync k (tid :: rest) st) (hmarks : k.marks = m :: ms) :
    AcceptedSync { k.flushed with marks := ms } rest
      { decls := st.decls.map fun p => (p.1, true), saved := st.saved.tail } := by
  have hset := acceptedSync_settle hs
  obtain ⟨es, mk, f⟩ := k
  simp only at hmarks
  subst hmarks
  obtain ⟨decls, saved⟩ := st
  cases saved with
  | nil => have := hs.savedLen; simp at this
  | cons sv tail =>
    refine ⟨hset.declsEq, hset.settledPrefix, hset.settledLeChecked, ?_, ?_, ?_⟩
    · have := hs.marksLen; simpa using this
    · have := hs.savedLen; simpa using this
    · intro r hr
      exact hset.savedAt (r + 1) (by simpa using hr)

/-- `AcceptedSync` is preserved on `rollbackCp .ok tid` (truncate `k.entries` to top mark `m`,
restore top saved snapshot `sv.2`, pop both stacks).
Proof idea: `hs.savedAt 0` gives `sv.1 = tid`, `sv.2.map Prod.fst = (k.entries.take m).map (·.decl)`,
all settled, and `m ≤ (checkedPrefix k.entries).length`; remaining marks are `≤ m` by `Inv.marks`. -/
theorem acceptedSync_rollback {k : K} {m : Nat} {ms : List Nat}
    {tid : TokenId} {rest : List TokenId} {st : SettledState}
    (hinv : Inv k) (hs : AcceptedSync k (tid :: rest) st) (hmarks : k.marks = m :: ms) :
    ∃ sv tail, st.saved = (tid, sv) :: tail ∧
      AcceptedSync ⟨k.entries.take m, ms, false⟩ rest ⟨sv, tail⟩ := by
  obtain ⟨es, mk, f⟩ := k
  simp only at hmarks
  subst hmarks
  have hpair := hinv.marks.1
  obtain ⟨decls, saved⟩ := st
  cases saved with
  | nil => have := hs.savedLen; simp at this
  | cons sv0 tail =>
    obtain ⟨h1, h2, h3, h4⟩ := hs.savedAt 0 (by simp)
    obtain ⟨tid', sv⟩ := sv0
    change tid' = tid at h1
    change sv.map Prod.fst = (es.take m).map (·.decl) at h2
    change ∀ p ∈ sv, p.2 = true at h3
    change m ≤ (checkedPrefix es).length at h4
    subst h1
    refine ⟨sv, tail, rfl, ?_⟩
    have hsc : settledCount sv = sv.length := by
      unfold settledCount; rw [takeWhile_eq_self_of_all h3]
    have hlen : sv.length = m := by
      have := congrArg List.length h2
      simp only [List.length_map, List.length_take] at this
      rw [this]; exact Nat.min_eq_left (h4.trans (checkedPrefix_length_le es))
    refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
    · intro j p hp
      rw [hsc]
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
      exact ⟨fun _ => hj, fun _ => h3 _ (List.getElem_mem _)⟩
    · change settledCount sv ≤ (checkedPrefix (es.take m)).length
      rw [hsc, hlen, checkedPrefix_take_length h4]
    · have := hs.marksLen; simpa using this
    · have := hs.savedLen; simpa using this
    · intro r hr
      obtain ⟨g1, g2, g3, g4⟩ := hs.savedAt (r + 1) (by simpa using hr)
      have hle : ms[r]'(by have := hs.marksLen; simp at this; omega) ≤ m :=
        List.rel_of_pairwise_cons hpair (List.getElem_mem _)
      refine ⟨g1, ?_, g3, ?_⟩
      · change (tail[r]'_).2.map Prod.fst = ((es.take m).take (ms[r]'_)).map (·.decl)
        rw [List.take_take, Nat.min_eq_left hle]
        exact g2
      · change ms[r]'_ ≤ (checkedPrefix (es.take m)).length
        rw [checkedPrefix_take_length h4]
        exact hle

/-! ### Abstract per-event model simulation interface and `trace_sim_core` -/

/-- Forget the ghost family and equality names of a quotient kind, which the physical row does not
store. -/
def eraseQuotMetaKind : Model.Kind → Model.Kind
  | .quotient qk _ _ => .quotient qk .anonymous .anonymous
  | k => k

def eraseQuotMetaRow (r : Row) : Row :=
  { r with kind := eraseQuotMetaKind r.kind }

/-- Per-event agreement between a transcript event `ev` at index `i` (targeting `iid`) and a
model step `k → k'` with checkpoint token stack `tids → tids'`. -/
def ModelEventSim (ms : Nat → InputId → HandleInterp) (iid : InputId)
    (i : Nat) (ev : Event) (k k' : K) (tids tids' : List TokenId) : Prop :=
  if Call.targetInput ev.call ≠ some iid then
    k' = k ∧ tids' = tids
  else match ev.call, ev.ret with
  | .declare _ raw, .Ok () =>
      ∃ d, (ms i iid).readDecl raw = some d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Step k (.declare d) .ok k' ∧ tids' = tids
  | .declare _ _raw, .Err _ =>
      (∃ d, Step k (.declare d) .err k') ∧ tids' = tids
  | .flush _, .Ok () =>
      Step k .flush .ok k' ∧ tids' = tids
  | .flush _, .Err _ =>
      Step k .flush .err k' ∧ tids' = tids
  | .whnfUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM (ms (i + 1) iid).name = some ps ∧
        (ms (i + 1) iid).term e = some eTree ∧
        (ms (i + 1) iid).term res = some resTree ∧
        Step k (.query (.whnf ps eTree n.val)) (.answer (.term resTree)) k' ∧
        tids' = tids
  | .inferUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM (ms (i + 1) iid).name = some ps ∧
        (ms (i + 1) iid).term e = some eTree ∧
        (ms (i + 1) iid).term res = some resTree ∧
        Step k (.query (.infer ps eTree n.val)) (.answer (.term resTree)) k' ∧
        tids' = tids
  | .defEqUnder _ rawPs a b n, .Ok eqFlag =>
      ∃ ps aTree bTree,
        rawPs.mapM (ms (i + 1) iid).name = some ps ∧
        (ms (i + 1) iid).term a = some aTree ∧
        (ms (i + 1) iid).term b = some bTree ∧
        Step k (.query (.defEq ps aTree bTree n.val)) (.answer (.flag eqFlag)) k' ∧
        tids' = tids
  | .whnfUnder _ _ _ _, .Err _
  | .inferUnder _ _ _ _, .Err _
  | .defEqUnder _ _ _ _ _, .Err _ =>
      (∃ q, Step k (.query q) .err k') ∧ tids' = tids
  | .checkpoint _, .Ok tid =>
      Step k .checkpoint .ok k' ∧ tids' = tid :: tids
  | .checkpoint _, .Err _ =>
      Step k .checkpoint .err k' ∧ tids' = tids
  | .commitCheckpoint _ tid, .Ok () =>
      ∃ rest, tids = tid :: rest ∧ Step k .commit .ok k' ∧ tids' = rest
  | .commitCheckpoint _ _, .Err _ =>
      Step k .commit .err k' ∧ tids' = tids
  | .rollbackCheckpoint _ tid, .Ok () =>
      ∃ rest, tids = tid :: rest ∧ Step k .rollback .ok k' ∧ tids' = rest
  | .rollbackCheckpoint _ _, .Err _ =>
      Step k .rollback .err k' ∧ tids' = tids
  | .inspect _ (.getDecl rawName), .Ok rawRow =>
      k' = k ∧ tids' = tids ∧
      ∃ nm row,
        (ms (i + 1) iid).name rawName = some nm ∧
        (ms (i + 1) iid).readRow rawRow = some row ∧
        row.name = nm ∧
        (∀ r ∈ allRows k.entries, r.name = nm → row = eraseQuotMetaRow r) ∧
        (k.failed = false → ∃ r ∈ allRows k.entries, r.name = nm)
  | _, _ =>
      k' = k ∧ tids' = tids

/-- Trace-level lockstep invariant at prefix index `i` for input `iid`. -/
structure TraceInv (tr : Transcript) (ms : Nat → InputId → HandleInterp)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (chain : Nat → InputId → List Pred) (i : Nat) (iid : InputId) : Prop where
  inv : Inv (k i iid)
  stdQuots : StandardQuots (k i iid).entries
  chainOK : PredChain (k i iid).entries (chain i iid)
  sync : AcceptedSync (k i iid) (tids i iid) (settledDeclsState (tr.take i) ms iid)

/-- `StandardQuots` holds vacuously at `K.init` (`entries = []`).
Proof idea: `List.not_mem_nil`. -/
theorem standardQuots_init : StandardQuots K.init.entries :=
  fun _ he => by cases he

/-- `StandardQuots` is preserved by every `Model.Step` whose declarations, if any, are standard
quotients. -/
theorem standardQuots_of_step {k k' : K} {c : Model.Call} {o : Model.Outcome}
    (hsq : StandardQuots k.entries) (hs : Step k c o k')
    (hq : ∀ d, c = .declare d → o = .ok → ∀ sig qk, d = .quotient sig qk →
      sig.name = Model.quotName qk) :
    StandardQuots k'.entries := by
  have hfl : StandardQuots k.flushed.entries := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact hsq e₀ he₀
  cases hs with
  | other | declareIdentical | rollbackRefused | refusedBefore => exact hsq
  | declareRefused | flushRefused | refusedInFlush => exact hsq
  | flush | query | refusedAfter | checkpoint | commit => exact hfl
  | declareNow _ _ _ _ _ | declareDeferred _ _ _ _ =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hsq e he
    · simp only [List.mem_singleton] at he
      subst he
      exact hq _ rfl rfl
  | rollback _ =>
    intro e he
    exact hsq e (List.mem_of_mem_take he)

/-- `StandardQuots` is derived inductively across every `ModelEventSim` step: single-process
`declare` (`kernel/src/quotient.rs:17-25, 46-50`) accepts `.quotient sig qk` only when
`sig.name = Model.quotName qk`, and every other `Model.Step` either keeps, flushes, or truncates
`k.entries`.
Proof idea: case split on `ModelEventSim` and `Model.Step`; `declareNow`/`declareDeferred` append
one entry discharged by the quotient-name clause of `ModelEventSim`, `flushed` preserves `decl`,
and `rollback` takes a prefix. -/
theorem standardQuots_step {ms : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId}
    (hsq : StandardQuots k.entries)
    (hsim : ModelEventSim ms iid i ev k k' tids tids') :
    StandardQuots k'.entries := by
  unfold ModelEventSim at hsim
  split at hsim
  · obtain ⟨rfl, -⟩ := hsim; exact hsq
  split at hsim
  all_goals first
    | (obtain ⟨rfl, -⟩ := hsim; exact hsq)
    | (obtain ⟨hst, -⟩ := hsim
       exact standardQuots_of_step hsq hst (by intro _ hc; cases hc))
    | (obtain ⟨⟨_, hst⟩, -⟩ := hsim
       exact standardQuots_of_step hsq hst (by intro _ _ ho; cases ho))
    | (obtain ⟨_, _, _, -, -, -, hst, -⟩ := hsim
       exact standardQuots_of_step hsq hst (by intro _ hc; cases hc))
    | (obtain ⟨_, -, hst, -⟩ := hsim
       exact standardQuots_of_step hsq hst (by intro _ hc; cases hc))
    | (obtain ⟨d, -, hq, hst, -⟩ := hsim
       exact standardQuots_of_step hsq hst (by intro d' hc _; cases hc; exact hq))

/-! ### Per-outcome packages for `traceInv_step` -/

/-- `PredChain`, `AcceptedSync`, and full prefix preservation of the old chain across one step. -/
def StepOut (k k' : K) (tids' : List TokenId) (st st' : SettledState) (chain : List Pred) : Prop :=
  ∃ chain', PredChain k'.entries chain' ∧ AcceptedSync k' tids' st' ∧
    settledCount st.decls ≤ settledCount st'.decls ∧
    k.entries.take (settledCount st.decls) = k'.entries.take (settledCount st.decls) ∧
    chain'.take chain.length = chain

/-- Below the checked prefix, flushing leaves the entries unchanged. -/
theorem flushed_take_of_le {k : K} {m : Nat} (hm : m ≤ (checkedPrefix k.entries).length) :
    k.flushed.entries.take m = k.entries.take m := by
  have hall : ∀ e ∈ k.entries.take m, e.checked = true := by
    intro e he
    rw [← checkedPrefix_take hm] at he
    exact pred_of_mem_takeWhile he
  simp only [K.flushed]
  rw [← List.map_take]
  conv_rhs => rw [← List.map_id (k.entries.take m)]
  exact List.map_congr_left fun e he => by
    have hc : e.checked = true := hall e he
    obtain ⟨d, rs, c, sp⟩ := e
    simp only at hc
    subst hc
    rfl

theorem settledCount_le_length (l : List (Decl × Bool)) : settledCount l ≤ l.length :=
  (List.takeWhile_sublist _).length_le

theorem stepOut_same {k k' : K} {tids : List TokenId} {st : SettledState} {chain : List Pred}
    (hc : PredChain k.entries chain) (hs : AcceptedSync k tids st)
    (he : k'.entries = k.entries) (hm : k'.marks = k.marks) : StepOut k k' tids st st chain :=
  ⟨chain, he ▸ hc, acceptedSync_noop hs he hm, le_rfl, by rw [he], List.take_length⟩

theorem stepOut_flushedOnly {k : K} {tids : List TokenId} {st : SettledState} {chain : List Pred}
    (hinv : Inv k) (hf : k.FlushOK) (hc : PredChain k.entries chain) (hs : AcceptedSync k tids st) :
    StepOut k k.flushed tids st st chain := by
  obtain ⟨c', hc', htk⟩ := predChain_flush hinv hf hc
  exact ⟨c', hc', acceptedSync_flushed_only hs, le_rfl,
    (flushed_take_of_le hs.settledLeChecked).symm, htk⟩

theorem stepOut_settle {k : K} {tids : List TokenId} {st : SettledState} {chain : List Pred}
    (hinv : Inv k) (hf : k.FlushOK) (hc : PredChain k.entries chain) (hs : AcceptedSync k tids st) :
    StepOut k k.flushed tids st { st with decls := st.decls.map fun p => (p.1, true) } chain := by
  obtain ⟨c', hc', htk⟩ := predChain_flush hinv hf hc
  have hsync := acceptedSync_settle hs
  refine ⟨c', hc', hsync, ?_, (flushed_take_of_le hs.settledLeChecked).symm, htk⟩
  have h1 := settledCount_le_length st.decls
  have h2 : settledCount (st.decls.map fun p => (p.1, true)) = st.decls.length := by
    unfold settledCount
    rw [takeWhile_eq_self_of_all fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; rfl]
    simp
  change settledCount st.decls ≤ settledCount (st.decls.map fun p => (p.1, true))
  omega

theorem stepOut_checkpoint {k : K} {tids : List TokenId} {st : SettledState} {chain : List Pred}
    (hinv : Inv k) (hf : k.FlushOK) (hc : PredChain k.entries chain) (hs : AcceptedSync k tids st)
    (tid : TokenId) :
    StepOut k { k.flushed with marks := k.entries.length :: k.marks } (tid :: tids) st
      ⟨st.decls.map (fun p => (p.1, true)), (tid, st.decls.map (fun p => (p.1, true))) :: st.saved⟩
      chain := by
  obtain ⟨c', hc', hsync, hle, htake, htk⟩ := stepOut_settle hinv hf hc hs
  exact ⟨c', hc', acceptedSync_checkpoint hs tid, hle, htake, htk⟩

theorem stepOut_commit {k : K} {m : Nat} {ms : List Nat} {tid : TokenId} {rest : List TokenId}
    {st : SettledState} {chain : List Pred}
    (hinv : Inv k) (hf : k.FlushOK) (hc : PredChain k.entries chain)
    (hs : AcceptedSync k (tid :: rest) st) (hmarks : k.marks = m :: ms) :
    StepOut k { k.flushed with marks := ms } rest st
      { decls := st.decls.map fun p => (p.1, true), saved := st.saved.tail } chain := by
  obtain ⟨c', hc', hsync, hle, htake, htk⟩ := stepOut_settle hinv hf hc hs
  exact ⟨c', hc', acceptedSync_commit hs hmarks, hle, htake, htk⟩

theorem stepOut_declare {k : K} {e : Entry} {tids : List TokenId} {st : SettledState}
    {chain : List Pred} (hinv' : Inv { k with entries := k.entries ++ [e] })
    (hc : PredChain k.entries chain) (hs : AcceptedSync k tids st) :
    StepOut k { k with entries := k.entries ++ [e] } tids st
      { st with decls := st.decls ++ [(e.decl, false)] } chain := by
  obtain ⟨c', hc', htk⟩ := predChain_append_entry (inv_entries hinv') hc
  have hcount : settledCount (st.decls ++ [(e.decl, false)]) = settledCount st.decls := by
    have : ∀ l : List (Decl × Bool),
        settledCount (l ++ [(e.decl, false)]) = settledCount l := by
      intro l
      induction l with
      | nil => simp [settledCount]
      | cons a t ih => cases ha : a.2 <;> simp_all [settledCount]
    exact this _
  have hm : settledCount st.decls ≤ k.entries.length :=
    hs.settledLeChecked.trans (checkedPrefix_length_le _)
  refine ⟨c', hc', acceptedSync_declare_fresh hs e, by change _ ≤ settledCount (_ ++ _); omega,
    ?_, htk⟩
  exact (List.take_append_of_le_length hm).symm

theorem primaryNames_flatMap_decls {k : K} {tids : List TokenId} {st : SettledState}
    (hs : AcceptedSync k tids st) :
    (st.decls.flatMap fun (d', _) => Decl.primaryNames d') =
      k.entries.flatMap (fun e => Decl.primaryNames e.decl) := by
  have h1 : (st.decls.flatMap fun (d', _) => Decl.primaryNames d') =
      (st.decls.map Prod.fst).flatMap Decl.primaryNames := by
    simp [List.flatMap_map]
  rw [h1, hs.declsEq]
  simp [List.flatMap_map]

theorem AcceptedSync.saved_head {k : K} {tid : TokenId} {rest : List TokenId} {st : SettledState}
    (hs : AcceptedSync k (tid :: rest) st) : ∃ sv tail, st.saved = (tid, sv) :: tail := by
  obtain ⟨decls, saved⟩ := st
  cases saved with
  | nil => have := hs.savedLen; simp at this
  | cons sv0 tail =>
    obtain ⟨h1, -⟩ := hs.savedAt 0 (by simp)
    obtain ⟨tid', sv⟩ := sv0
    change tid' = tid at h1
    subst h1
    exact ⟨sv, tail, rfl⟩

/-- `Inv` is preserved by every `ModelEventSim` step. -/
theorem modelEventSim_inv {ms : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId} (hinv : Inv k)
    (hsim : ModelEventSim ms iid i ev k k' tids tids') : Inv k' := by
  unfold ModelEventSim at hsim
  split at hsim
  · obtain ⟨rfl, -⟩ := hsim; exact hinv
  split at hsim
  all_goals first
    | (obtain ⟨rfl, -⟩ := hsim; exact hinv)
    | (obtain ⟨hst, -⟩ := hsim; exact Model.inv_step hinv hst)
    | (obtain ⟨⟨_, hst⟩, -⟩ := hsim; exact Model.inv_step hinv hst)
    | (obtain ⟨_, _, _, -, -, -, hst, -⟩ := hsim; exact Model.inv_step hinv hst)
    | (obtain ⟨_, -, hst, -⟩ := hsim; exact Model.inv_step hinv hst)
    | (obtain ⟨_, -, -, hst, -⟩ := hsim; exact Model.inv_step hinv hst)

/-- Refused queries, checkpoints, and commits leave the entries and marks, or flush. -/
theorem stepOut_refused {k k' : K} {c : Model.Call} {tids : List TokenId} {st : SettledState}
    {chain : List Pred} (hinv : Inv k) (hc : PredChain k.entries chain) (hs : AcceptedSync k tids st)
    (hst : Step k c .err k') (hc' : ∀ d, c ≠ .declare d) (hfl : c ≠ .flush) (hrb : c ≠ .rollback) :
    StepOut k k' tids st st chain := by
  cases hst with
  | declareRefused => exact absurd rfl (hc' _)
  | flushRefused => exact absurd rfl hfl
  | rollbackRefused => exact absurd rfl hrb
  | other => exact stepOut_same hc hs rfl rfl
  | refusedBefore _ _ => exact stepOut_same hc hs rfl rfl
  | refusedInFlush _ _ => exact stepOut_same hc hs rfl rfl
  | refusedAfter _ _ _ hf => exact stepOut_flushedOnly hinv hf hc hs

/-- `traceInv_step` with the whole old chain kept as a prefix of the new one. -/
theorem traceInv_step_strong {ms : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId} {st : SettledState} {chain : List Pred}
    (hinv : Inv k) (hc : PredChain k.entries chain) (hsync : AcceptedSync k tids st)
    (hsim : ModelEventSim ms iid i ev k k' tids tids') :
    StepOut k k' tids' st (stepSettled ms iid i ev st) chain ∨
      ((∃ tid, ev = ⟨.rollbackCheckpoint iid tid, .Ok ()⟩) ∧
        ∃ chain', PredChain k'.entries chain' ∧
          AcceptedSync k' tids' (stepSettled ms iid i ev st)) := by
  obtain ⟨c, r⟩ := ev
  by_cases hT : Call.targetInput c = some iid
  swap
  · left
    simp only [ModelEventSim, ne_eq, hT, not_false_eq_true, ↓reduceIte] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    simp only [stepSettled, ne_eq, hT, not_false_eq_true, ↓reduceIte]
    exact stepOut_same hc hsync rfl rfl
  have hsame : k' = k → tids' = tids → stepSettled ms iid i ⟨c, r⟩ st = st →
      StepOut k k' tids' st (stepSettled ms iid i ⟨c, r⟩ st) chain := by
    rintro rfl rfl hst
    rw [hst]; exact stepOut_same hc hsync rfl rfl
  cases c with
  | newInput t => simp [Call.targetInput] at hT
  | mkStrName iid' p str | mkNumName iid' p n | level iid' u | node iid' e | viewOp iid' op
  | releaseCheckingMemory iid' | takeRelease iid' =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    exact Or.inl (hsame rfl rfl (by simp [stepSettled, Call.targetInput]))
  | inspect iid' op =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    have hst : stepSettled ms iid i ⟨.inspect iid op, r⟩ st = st := by
      simp [stepSettled, Call.targetInput]
    have hkk : k' = k ∧ tids' = tids := by
      unfold ModelEventSim at hsim
      simp only [Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      split at hsim
      all_goals first
        | exact ⟨hsim.1, hsim.2.1⟩
        | exact hsim
        | simp_all
    obtain ⟨rfl, rfl⟩ := hkk
    exact Or.inl (hsame rfl rfl hst)
  | declare iid' raw =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases r with
    | Ok u =>
      left
      cases u
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨d, hrd, -, hst, rfl⟩ := hsim
      have hinv' := Model.inv_step hinv hst
      have hex : (st.decls.flatMap fun p => Decl.primaryNames p.1) =
          k.entries.flatMap (fun e => Decl.primaryNames e.decl) := by
        have := congrArg (List.flatMap Decl.primaryNames) hsync.declsEq
        simpa [List.flatMap_map] using this
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, hrd]
      cases hst with
      | declareIdentical _ hid =>
        have hall := allPresent_of_identical (inv_entries hinv) hid
        rw [← hex] at hall
        split
        · exact stepOut_same hc hsync rfl rfl
        · rename_i hne; exact absurd hall hne
      | declareNow _ _ _ hrows _ _ =>
        have hall := not_allPresent_of_rowsOf (inv_entries hinv) hrows
        rw [← hex] at hall
        split
        · rename_i hpos; exact absurd (hall.symm.trans hpos) (by decide)
        · exact stepOut_declare hinv' hc hsync
      | declareDeferred _ _ _ hrows =>
        have hall := not_allPresent_of_rowsOf (inv_entries hinv) hrows
        rw [← hex] at hall
        split
        · rename_i hpos; exact absurd (hall.symm.trans hpos) (by decide)
        · exact stepOut_declare hinv' hc hsync
    | Err e =>
      left
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨⟨d, hst⟩, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases hst with
      | declareRefused => exact stepOut_same hc hsync rfl rfl
      | refusedBefore _ h | refusedInFlush _ h | refusedAfter _ h _ _ =>
        rcases h with ⟨_, h⟩ | h | h <;> cases h
  | flush iid' =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    left
    cases r with
    | Ok u =>
      cases u
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases hst with
      | flush _ hf => exact stepOut_settle hinv hf hc hsync
    | Err e =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases hst with
      | flushRefused => exact stepOut_same hc hsync rfl rfl
      | refusedBefore _ h | refusedInFlush _ h | refusedAfter _ h _ _ =>
        rcases h with ⟨_, h⟩ | h | h <;> cases h
  | whnfUnder iid' ps e n | inferUnder iid' ps e n | defEqUnder iid' ps e₁ e₂ n =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    left
    cases r with
    | Ok res =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨_, _, _, -, -, -, hst, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases hst with
      | query _ hf _ => exact stepOut_settle hinv hf hc hsync
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨⟨q, hst⟩, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      exact stepOut_refused hinv hc hsync hst (fun _ h => by cases h) (by intro h; cases h)
        (by intro h; cases h)
  | checkpoint iid' =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    left
    cases r with
    | Ok tid =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases hst with
      | checkpoint _ hf => exact stepOut_checkpoint hinv hf hc hsync tid
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      exact stepOut_refused hinv hc hsync hst (fun _ h => by cases h) (by intro h; cases h)
        (by intro h; cases h)
  | commitCheckpoint iid' tid =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    left
    cases r with
    | Ok u =>
      cases u
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨rest, rfl, hst, rfl⟩ := hsim
      obtain ⟨sv, tail, hsv⟩ := hsync.saved_head
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, hsv]
      cases hst with
      | commit _ hf hm =>
        have := stepOut_commit hinv hf hc hsync hm
        rw [hsv] at this
        exact this
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      exact stepOut_refused hinv hc hsync hst (fun _ h => by cases h) (by intro h; cases h)
        (by intro h; cases h)
  | rollbackCheckpoint iid' tid =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases r with
    | Ok u =>
      cases u
      right
      refine ⟨⟨tid, rfl⟩, ?_⟩
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨rest, rfl, hst, rfl⟩ := hsim
      cases hst with
      | @rollback m ms' hm =>
        obtain ⟨sv, tail, hsv, hsync'⟩ := acceptedSync_rollback hinv hsync hm
        have hlen : 0 < k.marks.length := by rw [hm]; simp
        have hcut : k.marks[0]'hlen ≤ (checkedPrefix k.entries).length :=
          (hsync.savedAt 0 (by simp)).2.2.2
        have hm0 : k.marks[0]'hlen = m := by simp [hm]
        rw [hm0] at hcut
        simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, hsv]
        exact ⟨_, predChain_rollback hc hcut, hsync'⟩
    | Err err =>
      left
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, rfl⟩ := hsim
      simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases hst with
      | rollbackRefused => exact stepOut_same hc hsync rfl rfl
      | refusedBefore _ h | refusedInFlush _ h | refusedAfter _ h _ _ =>
        rcases h with ⟨_, h⟩ | h | h <;> cases h

/-- Single-step preservation of `Inv`, `StandardQuots`, `PredChain`, and `AcceptedSync` across one
event `ev` simulated by `ModelEventSim`, plus prefix preservation whenever `ev` is not an `Ok`
rollback on `iid`.
Proof idea: case split on `ModelEventSim`; dispatch each arm to `inv_step`, `predChain_{append_entry,
flush,rollback}`, `not_allPresent_of_rowsOf` / `allPresent_of_identical`, and the corresponding
`acceptedSync_*` lemma. -/
theorem traceInv_step {ms : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId} {st : SettledState} {chain : List Pred}
    (hinv : Inv k) (hsq : StandardQuots k.entries)
    (hc : PredChain k.entries chain) (hsync : AcceptedSync k tids st)
    (hsim : ModelEventSim ms iid i ev k k' tids tids') :
    let st' := stepSettled ms iid i ev st
    ∃ chain',
      Inv k' ∧
      StandardQuots k'.entries ∧
      PredChain k'.entries chain' ∧
      AcceptedSync k' tids' st' ∧
      ((¬ ∃ tid, ev = ⟨.rollbackCheckpoint iid tid, .Ok ()⟩) →
        let m := settledCount st.decls
        let m' := settledCount st'.decls
        m ≤ m' ∧
        k.entries.take m = k'.entries.take m ∧
        chain[m]? = chain'[m]?) := by
  intro st'
  have hm : settledCount st.decls < chain.length := by
    rw [hc.lenEq]; exact Nat.lt_succ_of_le hsync.settledLeChecked
  rcases traceInv_step_strong hinv hc hsync hsim with
    ⟨chain', hc', hs', hle, htake, htk⟩ | ⟨hrb, chain', hc', hs'⟩
  · refine ⟨chain', modelEventSim_inv hinv hsim, standardQuots_step hsq hsim, hc', hs',
      fun _ => ⟨hle, htake, ?_⟩⟩
    rw [← htk, List.getElem?_take]; simp [hm]
  · exact ⟨chain', modelEventSim_inv hinv hsim, standardQuots_step hsq hsim, hc', hs',
      fun hn => absurd hrb hn⟩

/-- The transcript pass after one more event. -/
theorem acceptedState_succ {tr : Transcript} {ms : Nat → InputId → HandleInterp} {iid : InputId}
    {i : Nat} {ev : Event} (h : tr[i]? = some ev) :
    settledDeclsState (tr.take (i + 1)) ms iid =
      stepSettled ms iid i ev (settledDeclsState (tr.take i) ms iid) := by
  have hi : i < tr.length := (List.getElem?_eq_some_iff.mp h).1
  have htake : tr.take (i + 1) = tr.take i ++ [ev] := by rw [List.take_add_one, h]; rfl
  have hlen : (tr.take i).length = i := by simp only [List.length_take]; omega
  unfold settledDeclsState
  rw [htake, List.zipIdx_append, List.foldl_append, hlen]
  simp

/-- Core trace simulation: given a per-event model trace satisfying
`ModelEventSim` from `K.init`, produces `chain` satisfying `TraceInv` at every prefix `i ≤ tr.length`,
together with no-rollback monotonicity of `chain` and prefix preservation of settled entries.
Proof idea: build `chain` inductively on `i ≤ tr.length` via `Classical.choose` on `traceInv_step`
starting from `inv_init` / `predChain_init` / `acceptedSync_init`; derive multi-step no-rollback
monotonicity by induction on `i - i₀`. -/
theorem trace_sim_core (tr : Transcript) (ms : Nat → InputId → HandleInterp)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (hinit : ∀ iid, k 0 iid = K.init ∧ tids 0 iid = [])
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) :
    ∃ chain : Nat → InputId → List Pred,
      (∀ i, i ≤ tr.length → ∀ iid, TraceInv tr ms k tids chain i iid) ∧
      (∀ i₀ i iid, i₀ ≤ i → i ≤ tr.length → NoRollbackBetween tr iid i₀ i →
        let m₀ := settledCount (settledDeclsState (tr.take i₀) ms iid).decls
        let m := settledCount (settledDeclsState (tr.take i) ms iid).decls
        m₀ ≤ m ∧
        (k i₀ iid).entries.take m₀ = (k i iid).entries.take m₀ ∧
        (chain i₀ iid)[m₀]? = (chain i iid)[m₀]?) := by
  classical
  let Good : Nat → InputId → List Pred → List Pred → Prop := fun j iid c c' =>
    PredChain (k (j + 1) iid).entries c' ∧
      ((¬ ∃ tid, tr[j]? = some ⟨.rollbackCheckpoint iid tid, .Ok ()⟩) → c'.take c.length = c)
  let next : Nat → InputId → List Pred → List Pred := fun j iid c =>
    if h : ∃ c', Good j iid c c' then Classical.choose h else c
  let chain : Nat → InputId → List Pred := fun i iid =>
    Nat.rec (motive := fun _ => List Pred) [Pred.seed] (fun j c => next j iid c) i
  have hchainS : ∀ j iid, chain (j + 1) iid = next j iid (chain j iid) := fun _ _ => rfl
  -- one step of the construction, from `TraceInv` at `j`
  have hstepGood : ∀ j iid, j < tr.length → TraceInv tr ms k tids chain j iid →
      Good j iid (chain j iid) (chain (j + 1) iid) := by
    intro j iid hj hti
    obtain ⟨hinv, -, hc, hsync⟩ := hti
    have hev : tr[j]? = some tr[j] := List.getElem?_eq_getElem hj
    have hsim := hstep j tr[j] iid hev
    have hGood : ∃ c', Good j iid (chain j iid) c' := by
      rcases traceInv_step_strong hinv hc hsync hsim with
        ⟨c', hc', -, -, -, htk⟩ | ⟨⟨tid, hrb⟩, c', hc', -⟩
      · exact ⟨c', hc', fun _ => htk⟩
      · exact ⟨c', hc', fun hn => absurd ⟨tid, by rw [hev, hrb]⟩ hn⟩
    rw [hchainS]
    simp only [next, hGood, ↓reduceDIte]
    exact Classical.choose_spec hGood
  have hTI : ∀ i, i ≤ tr.length → ∀ iid, TraceInv tr ms k tids chain i iid := by
    intro i
    induction i with
    | zero =>
      intro _ iid
      obtain ⟨hk0, ht0⟩ := hinit iid
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hk0]; exact inv_init
      · rw [hk0]; exact standardQuots_init
      · rw [hk0]; exact predChain_init
      · rw [hk0, ht0]; exact acceptedSync_init
    | succ j ih =>
      intro hj iid
      have hjl : j < tr.length := hj
      have hti := ih (by omega) iid
      obtain ⟨hinv, hsq, hc, hsync⟩ := hti
      have hev : tr[j]? = some tr[j] := List.getElem?_eq_getElem hjl
      have hsim := hstep j tr[j] iid hev
      refine ⟨modelEventSim_inv hinv hsim, standardQuots_step hsq hsim,
        (hstepGood j iid hjl ⟨hinv, hsq, hc, hsync⟩).1, ?_⟩
      rw [acceptedState_succ hev]
      rcases traceInv_step_strong hinv hc hsync hsim with ⟨_, -, hs', -⟩ | ⟨-, _, -, hs'⟩
      · exact hs'
      · exact hs'
  refine ⟨chain, hTI, ?_⟩
  intro i₀ i iid hle hi hnr
  have key : ∀ i, i₀ ≤ i → i ≤ tr.length → NoRollbackBetween tr iid i₀ i →
      settledCount (settledDeclsState (tr.take i₀) ms iid).decls ≤
        settledCount (settledDeclsState (tr.take i) ms iid).decls ∧
      (k i₀ iid).entries.take (settledCount (settledDeclsState (tr.take i₀) ms iid).decls) =
        (k i iid).entries.take (settledCount (settledDeclsState (tr.take i₀) ms iid).decls) ∧
      (chain i iid).take (chain i₀ iid).length = chain i₀ iid := by
    intro i hle
    induction i, hle using Nat.le_induction with
    | base => intro _ _; exact ⟨le_rfl, rfl, List.take_length⟩
    | succ j hle ih =>
      intro hj hnr
      have hjl : j < tr.length := by omega
      obtain ⟨h1, h2, h3⟩ := ih (by omega) (fun kk ev hk1 hk2 => hnr kk ev hk1 (by omega))
      have hti := hTI j (by omega) iid
      obtain ⟨hinv, hsq, hc, hsync⟩ := hti
      have hev : tr[j]? = some tr[j] := List.getElem?_eq_getElem hjl
      have hsim := hstep j tr[j] iid hev
      have hnot : ¬ ∃ tid, tr[j] = ⟨.rollbackCheckpoint iid tid, .Ok ()⟩ := by
        rintro ⟨tid, htid⟩
        exact hnr j tr[j] hle (by omega) hev (by rw [htid]; rfl) (by rw [htid]; trivial)
      have htk := (hstepGood j iid hjl ⟨hinv, hsq, hc, hsync⟩).2 fun ⟨tid, h⟩ =>
        hnot ⟨tid, Option.some.inj (hev.symm.trans h)⟩
      have hlen : (chain i₀ iid).length ≤ (chain j iid).length := by
        have := congrArg List.length h3
        simp only [List.length_take] at this
        omega
      rcases traceInv_step_strong hinv hc hsync hsim with ⟨_, -, -, hle', htake', -⟩ | ⟨hrb, -⟩
      · rw [acceptedState_succ hev]
        refine ⟨h1.trans hle', ?_, ?_⟩
        · have hcut : ∀ l : List Entry,
              l.take (settledCount (settledDeclsState (tr.take i₀) ms iid).decls) =
                (l.take (settledCount (settledDeclsState (tr.take j) ms iid).decls)).take
                  (settledCount (settledDeclsState (tr.take i₀) ms iid).decls) := by
            intro l; rw [List.take_take, Nat.min_eq_left h1]
          rw [h2, hcut (k j iid).entries, htake', ← hcut]
        · calc (chain (j + 1) iid).take (chain i₀ iid).length
              = ((chain (j + 1) iid).take (chain j iid).length).take (chain i₀ iid).length := by
                rw [List.take_take, Nat.min_eq_left hlen]
            _ = chain i₀ iid := by rw [htk, h3]
      · exact absurd hrb hnot
  obtain ⟨h1, h2, h3⟩ := key i hle hi hnr
  refine ⟨h1, h2, ?_⟩
  have hm₀ : settledCount (settledDeclsState (tr.take i₀) ms iid).decls < (chain i₀ iid).length := by
    obtain ⟨-, -, hc, hsync⟩ := hTI i₀ (hle.trans hi) iid
    rw [hc.lenEq]; exact Nat.lt_succ_of_le hsync.settledLeChecked
  rw [← h3, List.getElem?_take]
  simp [hm₀]

/-- From `TraceInv` and no-rollback monotonicity, assemble `envAt` satisfying `EnvWF`, `Realizes`,
clause 4 per-part `Consistent` (via `consistent_of_part`), and no-rollback `EnvExtends`.
Proof idea: take `P_i := (chain i iid)[m_i]`; `EnvWF` is `P_i.wf`, `Realizes` is `chainOK.realizesAt`
+ `sync.accepted_eq`, `EnvExtends` is `PredChain.extends_le` + `(chain i₀ iid)[m₀]? = (chain i iid)[m₀]?`,
and clause 4 is `consistent_of_part` on `(k i iid).entries.take m_i` using `TraceInv.stdQuots`. -/
theorem envAt_of_trace_sim (tr : Transcript) (ms : Nat → InputId → HandleInterp)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (hinit : ∀ iid, k 0 iid = K.init ∧ tids 0 iid = [])
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) :
    ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
      (∀ i (hi : i ≤ tr.length) iid,
        let E := (envAt i hi iid).2.1
        let ρ := (envAt i hi iid).2.2
        EnvWF E ∧
        Realizes E ρ (settledDecls (tr.take i) ms iid) ∧
        (∀ ds', ds'.Sublist (settledDecls (tr.take i) ms iid) →
          DependencyClosed (settledDecls (tr.take i) ms iid) ds' → StandardAxioms ds' →
          ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
            EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
      (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
        i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
        EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
          (envAt i hi iid).2.1 (envAt i hi iid).2.2) := by
  obtain ⟨chain, hTI, hmono⟩ := trace_sim_core tr ms k tids hinit hstep
  have hbound : ∀ i, i ≤ tr.length → ∀ iid,
      settledCount (settledDeclsState (tr.take i) ms iid).decls < (chain i iid).length := by
    intro i hi iid
    obtain ⟨-, -, hc, hs⟩ := hTI i hi iid
    rw [hc.lenEq]; exact Nat.lt_succ_of_le hs.settledLeChecked
  let P : (i : Nat) → i ≤ tr.length → InputId → Pred := fun i hi iid =>
    (chain i iid)[settledCount (settledDeclsState (tr.take i) ms iid).decls]'(hbound i hi iid)
  refine ⟨fun i hi iid => ⟨(P i hi iid).ζ, (P i hi iid).E, Roles.ofModel (P i hi iid).ρ⟩, ?_, ?_⟩
  · intro i hi iid
    obtain ⟨hinv, hsq, hc, hs⟩ := hTI i hi iid
    have hacc : settledDecls (tr.take i) ms iid =
        ((k i iid).entries.take (settledCount (settledDeclsState (tr.take i) ms iid).decls)).map
          (·.decl) := hs.accepted_eq
    refine ⟨(P i hi iid).wf, ?_, ?_⟩
    · change Realizes (P i hi iid).E (Roles.ofModel (P i hi iid).ρ) (settledDecls (tr.take i) ms iid)
      rw [hacc]
      exact hc.realizesAt _ (hbound i hi iid)
    · intro ds' hsub hdep hax
      rw [hacc] at hsub hdep
      refine consistent_of_part (inv_take (inv_entries hinv) _)
        (fun e he => hsq e (List.mem_of_mem_take he)) (fun e he => ?_) hsub hdep hax
      rw [← checkedPrefix_take hs.settledLeChecked] at he
      exact pred_of_mem_takeWhile he
  · intro i₀ i hi₀ hi iid hle hnr
    obtain ⟨h1, -, h3⟩ := hmono i₀ i iid hle hi hnr
    obtain ⟨-, -, hc, -⟩ := hTI i hi iid
    have hm₀i : settledCount (settledDeclsState (tr.take i₀) ms iid).decls < (chain i iid).length :=
      lt_of_le_of_lt h1 (hbound i hi iid)
    have heq : P i₀ hi₀ iid =
        (chain i iid)[settledCount (settledDeclsState (tr.take i₀) ms iid).decls]'hm₀i := by
      rw [List.getElem?_eq_getElem (hbound i₀ hi₀ iid), List.getElem?_eq_getElem hm₀i] at h3
      exact Option.some.inj h3
    change EnvExtends (P i₀ hi₀ iid).E (Roles.ofModel (P i₀ hi₀ iid).ρ)
      (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
    rw [heq]
    exact hc.extends_le h1 (hbound i hi iid)

/-- From `TraceInv`, at every prefix and on every input whose settled declarations use only the standard axioms,
those declarations are realized by a well-formed, consistent environment (`consistent_of_whole`). -/
theorem consistent_of_trace_sim (tr : Transcript) (ms : Nat → InputId → HandleInterp)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (hinit : ∀ iid, k 0 iid = K.init ∧ tids 0 iid = [])
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) :
    ∀ (i : Nat), i ≤ tr.length → ∀ (iid : InputId),
      let ds := settledDecls (tr.take i) ms iid
      StandardAxioms ds →
      ∃ e : InterpretedEnv,
        EnvWF e.env ∧ Realizes e.env e.roles ds ∧ Consistent e.env ∧ HasSetModel e.env := by
  obtain ⟨chain, hTI, -⟩ := trace_sim_core tr ms k tids hinit hstep
  intro i hi iid
  dsimp only
  intro hax
  obtain ⟨hinv, -, -, hs⟩ := hTI i hi iid
  have hacc : settledDecls (tr.take i) ms iid =
      ((k i iid).entries.take (settledCount (settledDeclsState (tr.take i) ms iid).decls)).map
        (·.decl) := hs.accepted_eq
  rw [hacc] at hax ⊢
  obtain ⟨ζ, E, ρ, hwf, hreal, hcon, hmod⟩ :=
    consistent_of_whole (inv_take (inv_entries hinv) _)
      (fun e he => by
        rw [← checkedPrefix_take hs.settledLeChecked] at he
        exact pred_of_mem_takeWhile he)
      hax
  exact ⟨⟨ζ, E, ρ⟩, hwf, hreal, hcon, hmod⟩

end Leap.Statement
