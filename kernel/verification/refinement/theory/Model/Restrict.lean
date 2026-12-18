module

public import Model.Module.Rename

/-!
# Dependency-closed restriction of `RowsOf` and predecessor folding

Specializes M6a's `rowsOf_rename` at `φ = Renaming.id` to obtain `rowsOf_restrict`, defines
`DepClosedSublist` for dependency-closed entry sublists of a checked history `es`, drills
`cone_subset_of_depClosedSublist` via `cone_ind` + `indBlockSiblings_subset_of_depClosedSublist`,
and folds `extendPred` over any `DepClosedSublist` using `Inv.checks` directly at `ν = Renaming.id`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value Leap.EndStatement

/-- Proof idea: `Renaming.id.f` is the identity, so every `RecStable` equation holds by `rfl`. -/
theorem recStable_id (rs : List Row) : RecStable Renaming.id rs :=
  RecStable.id rs

theorem rows_rename_id (rs : List Row) : rs.map (·.rename .id) = rs :=
  (List.map_congr_left fun r _ => r.rename_id).trans (List.map_id rs)

/-- Every row list installed by `RowsOf` has pairwise distinct row names.
Proof idea: case split on `d`; single-row kinds have length 1, `.mutualDefs` gives
`(defs.map (·.sig.name)).Nodup`, and `.inductive` gives `BlockRows.fresh.1`. -/
theorem rowsOf_rows_nodup {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) : (rs.map (·.name)).Nodup :=
  (rowsOf_names hrows).1

/-- Every row name installed by `RowsOf` is not `.anonymous`. -/
theorem rowsOf_ne_anonymous {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) : ∀ r ∈ rs, r.name ≠ .anonymous := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, hfr, _, rfl⟩ := h
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, hfr, _, rfl⟩ := h
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
  | «theorem» sig v =>
    obtain ⟨_, hfr, _, rfl⟩ := h
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, hfr, _, rfl⟩ := h
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hfr.1
  | «inductive» np types => exact fun r hr => ((BlockRows.fresh h).2 r hr).1
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, hall, rfl⟩ := h
    intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    exact (hall m hm).2.1.1

/-- A former row installed by `RowsOf` comes from an inductive block, which also installs a
recursor row under each generated recursor name `IsGeneratedRecName` reserves for it: `T.rec`, and
`T.rec_k` for `1 ≤ k ≤ nst` on the block's head former (`BlockRows.recRows`). -/
theorem rowsOf_former_recRows {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) {f : Row} (hf : f ∈ rs) {np ni ctors rec refl nst all res idx}
    (hk : f.kind = .former np ni ctors rec refl nst all res idx) {n : Name}
    (hn : n = .str f.name "rec" ∨
      (all.head? = some f.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n = .str f.name s! "rec_{k}")) :
    ∃ r' ∈ rs, r'.name = n := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hf; subst hf; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hf; subst hf; cases hk
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hf; subst hf; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hf; subst hf; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hf; subst hf; cases hk
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hf; subst hf; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hf; subst hf; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hf; subst hf; cases hk
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hf; subst hf; cases hk
  | «inductive» np' types =>
    obtain ⟨r', hr', hr'n, -⟩ := BlockRows.recRows h f hf _ _ _ _ _ _ _ _ _ n hk hn
    exact ⟨r', hr', hr'n⟩
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hf
    cases hk

/-- Every row name installed at position `i` of an invariant history is fresh in `es.take i`.
The rows avoid every name of `allRows (es.take i)` (`rowsOf_names`), and every generated recursor
name of a former in `allRows (es.take i)` is itself such a name (`rowsOf_former_recRows`). -/
theorem Inv.rowsOf_fresh {es : List Entry} (h : Inv ⟨es, List.nil, false⟩) {i : Nat} {e : Entry}
    (he : es[i]? = some e) : ∀ r ∈ e.rows, FreshName (es.take i) r.name := by
  have hrows := h.rows i e he
  have hout := (rowsOf_names hrows).2
  have hgen : ∀ n, IsGeneratedRecName (allRows (es.take i)) n →
      n ∈ (allRows (es.take i)).map (·.name) := by
    rintro n ⟨f, hf, np, ni, ctors, rec, refl, nst, all, res, idx, hk, hn⟩
    obtain ⟨E, hE, hfE⟩ := List.mem_flatMap.mp hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
    have hj' : j < i ∧ j < es.length := by simp only [List.length_take] at hj; omega
    have hEj : es[j]? = some (es.take i)[j] := by
      rw [List.getElem_take]; exact List.getElem?_eq_getElem hj'.2
    obtain ⟨r', hr', hr'n⟩ := rowsOf_former_recRows (h.rows j _ hEj) hfE hk hn
    exact List.mem_map.mpr ⟨r', List.mem_flatMap.mpr ⟨_, hE, hr'⟩, hr'n⟩
  intro r hr
  exact ⟨rowsOf_ne_anonymous hrows r hr, hout r hr, fun hg => hout r hr (hgen _ hg)⟩

/-- Row names across `allRows es` are pairwise distinct in any invariant history `es`.
Proof idea: induction on the prefix length using `rowsOf_names` at each `h.rows i e`. -/
theorem Inv.allRows_names_nodup {es : List Entry} (h : Inv ⟨es, List.nil, false⟩) :
    ((allRows es).map (·.name)).Nodup := by
  suffices H : ∀ n, ((allRows (es.take n)).map (·.name)).Nodup by
    simpa using H es.length
  intro n
  induction n with
  | zero => simp [allRows]
  | succ n ih =>
    by_cases hn : n < es.length
    · have he : es[n]? = some es[n] := List.getElem?_eq_getElem hn
      have htake : es.take (n + 1) = es.take n ++ [es[n]] := by
        rw [List.take_add_one, he]; rfl
      obtain ⟨hnd, hfr⟩ := rowsOf_names (h.rows n _ he)
      have hall : allRows (es.take n ++ [es[n]]) = allRows (es.take n) ++ es[n].rows := by
        rw [allRows, allRows, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [htake, hall, List.map_append, List.nodup_append]
      refine ⟨ih, hnd, ?_⟩
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact hfr x hx (hab ▸ ha)
    · have : es.take (n + 1) = es.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [this]; exact ih

/-! ### `rowsOf_restrict` (`φ = Renaming.id` specialization of `rowsOf_rename`) -/

/-- `RowsOf` restricts from `before` to any `before'` whose `logical` rows contain
`cone sp before d rs`, keeping `rs` fresh and avoiding duplicate non-type quotient rows.
Proof idea: apply `rowsOf_rename` at `φ = Renaming.id` and simplify with `Decl.rename_id`,
`Row.rename_id`, and `recStable_id`. -/
theorem rowsOf_restrict {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs)
    (hcone : ∀ r ∈ cone sp before d rs, r ∈ logical before')
    (hfresh : ∀ r ∈ rs, FreshName before' r.name)
    (hSafeRes : ∀ r ∈ allRows before, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false)
    (hquot : ∀ r ∈ rs, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
      ¬ ∃ r' ∈ logical before', ∃ eq', r'.kind = .quotient qk fam eq') :
    RowsOf before' d rs := by
  have h := rowsOf_rename (φ := Renaming.id) hrows
    (fun r hr => by rw [Row.rename_id]; exact hcone r hr) (RecStable.id rs) hfresh hSafeRes hquot
  rwa [Decl.rename_id, rows_rename_id] at h

/-- `Checks` transfers across any `before'` whose cone contains `cone sp before d rs` and pulls
reference closure back. -/
theorem checks_restrict {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row}
    (hchk : Checks sp before d rs)
    (hsub : ∀ r ∈ cone sp before d rs, r ∈ cone sp before' d rs)
    (hclosed : RowRefsClosed (cone sp before' d rs) → RowRefsClosed (cone sp before d rs)) :
    Checks sp before' d rs :=
  fun hcl' P ν hH hR => hchk (hclosed hcl') P ν (fun r hr => hH r (hsub r hr)) hR

/-! ### Dependency-closed entry sublists -/

/-- `es'` is a dependency-closed sublist of `es`, witnessed by a strictly increasing index
embedding `idx : Fin es'.length → Fin es.length` whose every entry `es'[r] = es[idx r]` has its
entire `cone` in `es.take (idx r)` already present in `logical (es'.take r)`. -/
structure DepClosedSublist (es es' : List Entry) : Type where
  idx : Fin es'.length → Fin es.length
  strictMono : StrictMono idx
  entryEq : ∀ r : Fin es'.length, es'[r] = es[idx r]
  coneIn : ∀ r : Fin es'.length,
    let e := es'[r]
    ∀ row ∈ cone e.spelled (es.take (idx r).val) e.decl e.rows, row ∈ logical (es'.take r.val)

theorem getElem_mem_take {α : Type} {l : List α} {i n : Nat} (hi : i < l.length) (hn : i < n) :
    l[i] ∈ l.take n := by
  have h : i < (l.take n).length := by simp only [List.length_take]; omega
  have := List.getElem_mem h
  rwa [List.getElem_take] at this

/-- Every entry of `es'.take r` is `es[hsub.idx J]` for some `J < r`. -/
theorem DepClosedSublist.mem_take {es es' : List Entry} (hsub : DepClosedSublist es es')
    (r : Fin es'.length) {e : Entry} (he : e ∈ es'.take r.val) :
    ∃ J : Fin es'.length, J < r ∧ e = es[(hsub.idx J).val] := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hj' : j < r.val ∧ j < es'.length := by simp only [List.length_take] at hj; omega
  refine ⟨⟨j, hj'.2⟩, hj'.1, ?_⟩
  rw [List.getElem_take]
  exact hsub.entryEq ⟨j, hj'.2⟩

theorem DepClosedSublist.mem_take_idx {es es' : List Entry} (hsub : DepClosedSublist es es')
    {J r : Fin es'.length} (hJ : J < r) : es[(hsub.idx J).val] ∈ es.take (hsub.idx r).val :=
  getElem_mem_take _ (hsub.strictMono hJ)

/-- Every row of `allRows (es'.take r)` belongs to `allRows (es.take (hsub.idx r))`.
Proof idea: for any `j < r`, `hsub.strictMono` gives `hsub.idx j < hsub.idx r` and `hsub.entryEq`
equates `es'[j] = es[hsub.idx j]`. -/
theorem DepClosedSublist.allRows_take_subset {es es' : List Entry}
    (hsub : DepClosedSublist es es') (r : Fin es'.length) :
    ∀ row ∈ allRows (es'.take r.val), row ∈ allRows (es.take (hsub.idx r).val) := by
  intro row hrow
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hrow
  obtain ⟨J, hJ, rfl⟩ := hsub.mem_take r he
  exact List.mem_flatMap.mpr ⟨_, hsub.mem_take_idx hJ, hre⟩

/-- Every row of `logical (es'.take r)` belongs to `logical (es.take (hsub.idx r))`.
Proof idea: same as `allRows_take_subset`, filtering safe rows. -/
theorem DepClosedSublist.logical_take_subset {es es' : List Entry}
    (hsub : DepClosedSublist es es') (r : Fin es'.length) :
    ∀ row ∈ logical (es'.take r.val), row ∈ logical (es.take (hsub.idx r).val) := by
  intro row hrow
  simp only [logical, List.mem_filter] at hrow ⊢
  exact ⟨hsub.allRows_take_subset r row hrow.1, hrow.2⟩

/-- `RowsOf` holds at every position `r` of a dependency-closed sublist `es'` of an invariant
state `⟨es, [], false⟩`.
Proof idea: apply `rowsOf_restrict` to `h.rows (hsub.idx r)`: `hcone` is `hsub.coneIn r`,
`hfresh` and `hquot` weaken along `allRows_take_subset`/`logical_take_subset` (using
`Inv.rowsOf_fresh` and `rowsOf_quot` on `es.take (hsub.idx r)`), and `hSafeRes` comes from
`inv_safe_reserved_prereqs`. -/
theorem rowsOf_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) :
    RowsOf (es'.take r.val) (es'[r]).decl (es'[r]).rows := by
  have he : es[(hsub.idx r).val]? = some es'[r] := by
    rw [hsub.entryEq r]; exact List.getElem?_eq_getElem _
  have hfresh := h.rowsOf_fresh he
  refine rowsOf_restrict (h.rows _ _ he) (hsub.coneIn r) ?_
    (fun x hx hn => inv_safe_reserved_prereqs h x
      (List.mem_flatMap.mpr (by
        obtain ⟨E, hE, hxE⟩ := List.mem_flatMap.mp hx
        exact ⟨E, List.mem_of_mem_take hE, hxE⟩)) hn) ?_
  · intro x hx
    obtain ⟨hne, hnm, hgen⟩ := hfresh x hx
    refine ⟨hne, fun hm => hnm ?_, fun hg => hgen ?_⟩
    · obtain ⟨y, hy, hyn⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨y, hsub.allRows_take_subset r y hy, hyn⟩
    · obtain ⟨f, hf, rest⟩ := hg
      exact ⟨f, hsub.allRows_take_subset r f hf, rest⟩
  · intro x hx qk fam eqName hk hq ⟨r', hr', eq', hk'⟩
    have hQ := (rowsOf_quot (h.rows _ _ he) hx hk).2.2.2 hq
    exact hQ.2 ⟨r', hsub.logical_take_subset r r' hr', eq', hk'⟩

/-- `CheckEv` holds at every checked position `r` of a dependency-closed sublist `es'`, for any
predecessor `P` with `P.rows = logical (es'.take r)`.
Proof idea: instantiate `h.checks (hsub.idx r)` at `P` and `ν = Renaming.id`, discharging `Hosts`
from `hP` + `hsub.coneIn r` and `RecStable` from `recStable_id`, then simplify with
`Decl.rename_id` and `Row.rename_id`. -/
theorem checkEv_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) (hck : (es'[r]).checked = true)
    (P : Pred) (hP : P.rows = logical (es'.take r.val)) :
    Nonempty (CheckEv P (es'[r]).decl (es'[r]).rows) := by
  have he : es[(hsub.idx r).val]? = some es'[r] := by
    rw [hsub.entryEq r]; exact List.getElem?_eq_getElem _
  have hhosts : Hosts P .id
      (cone (es'[r]).spelled (es.take (hsub.idx r).val) (es'[r]).decl (es'[r]).rows) := by
    intro row hrow
    rw [Row.rename_id, hP]
    exact hsub.coneIn r row hrow
  have hrowsTake : ∀ (j : Nat) (e : Entry), (es'.take r.val)[j]? = some e →
      RowsOf ((es'.take r.val).take j) e.decl e.rows := by
    intro j e hj
    have hjLt : j < (es'.take r.val).length := (List.getElem?_eq_some_iff.mp hj).1
    have hjr : j < r.val := by simp only [List.length_take] at hjLt; omega
    have hjLen : j < es'.length := Nat.lt_trans hjr r.isLt
    rw [List.getElem?_take_of_lt hjr, List.getElem?_eq_getElem hjLen] at hj
    injection hj with heq
    subst heq
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjr)]
    exact rowsOf_of_depClosedSublist h hsub ⟨j, hjLen⟩
  have hclosed : RowRefsClosed
      (cone (es'[r]).spelled (es.take (hsub.idx r).val) (es'[r]).decl (es'[r]).rows) := by
    intro row hrow n hn
    obtain ⟨y, hyL', hyn⟩ :=
      rowRefsClosed_of_pred P hP hrowsTake row (hsub.coneIn r row hrow) n hn
    exact ⟨y, cone_closed_refs hrow (hyn ▸ hn) (hsub.logical_take_subset r y hyL'), hyn⟩
  obtain ⟨ev⟩ := h.checks _ _ he hck hclosed P .id hhosts (RecStable.id _)
  rw [Decl.rename_id, rows_rename_id] at ev
  exact ⟨ev⟩

/-- Folding `extendPred` over a checked `DepClosedSublist` produces a well-formed `Pred` denoting
`logical es'`.
Proof idea: induction on `j ≤ es'.length` using `Pred.seed`, `rowsOf_of_depClosedSublist`,
`checkEv_of_depClosedSublist`, and `extendPred_rows`. -/
theorem pred_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (hck : ∀ e ∈ es', e.checked = true) :
    ∃ P : Pred, P.rows = logical es' := by
  suffices H : ∀ i, i ≤ es'.length → ∃ P : Pred, P.rows = logical (es'.take i) ∧ P.Provenance by
    obtain ⟨P, hP, _⟩ := H es'.length (Nat.le_refl _)
    exact ⟨P, by rw [hP, List.take_length]⟩
  intro i
  induction i with
  | zero => intro _; exact ⟨Pred.seed, rfl, provenance_seed⟩
  | succ i ih =>
    intro hi
    obtain ⟨P, hP, hprov⟩ := ih (by omega)
    let r : Fin es'.length := ⟨i, hi⟩
    have hrows := rowsOf_of_depClosedSublist h hsub r
    obtain ⟨ev⟩ := checkEv_of_depClosedSublist h hsub r (hck _ (List.getElem_mem _)) P hP
    have htake : es'.take (i + 1) = es'.take i ++ [es'[r]] := by
      simp [List.take_add_one, r]
    refine ⟨extendPred P hP hrows ev hprov, ?_, extendPred_provenance P hP hrows ev hprov⟩
    rw [htake, logical_append, ← hP]
    exact extendPred_rows (sp := (es'[r]).spelled) P hP hrows ev hprov

/-! ### Drilling `cone_subset_of_depClosedSublist` via `cone_ind` -/

/-- In an invariant history `es`, if `row` lies in `logical (es'.take r)` of a `DepClosedSublist`,
then every inductive-block sibling of `row.name` in `es.take (hsub.idx r)` also belongs to
`indBlockSiblings (es'.take r) row.name`.
Proof idea: locate `j < r` with `row ∈ es'[j].rows`; `es'[j] = es[hsub.idx j]` (`hsub.idx j < hsub.idx r`).
By `Inv.allRows_names_nodup h`, `es[hsub.idx j]` is the unique entry in `es.take (hsub.idx r)`
containing a row named `row.name`, so any entry matched by `indBlockSiblings (es.take (hsub.idx r))`
equals `es'[j] ∈ es'.take r`. -/
theorem indBlockSiblings_subset_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) {row : Row} (hrow : row ∈ logical (es'.take r.val)) :
    ∀ n ∈ indBlockSiblings (es.take (hsub.idx r).val) row.name,
      n ∈ indBlockSiblings (es'.take r.val) row.name := by
  intro n hn
  have hnd := Inv.allRows_names_nodup h
  obtain ⟨E, hE, hnE⟩ := List.mem_flatMap.mp hn
  have hnameE : row.name ∈ E.rows.map (·.name) := by
    revert hnE
    split
    · split
      · rename_i hany
        intro _
        obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hany
        exact List.mem_map.mpr ⟨x, hx, (beq_iff_eq.mp hxn)⟩
      · simp
    · simp
  obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hrow).1
  obtain ⟨J, hJ, rfl⟩ := hsub.mem_take r he'
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hE
  have hp' : p < es.length := by simp only [List.length_take] at hp; omega
  have hpE : (es.take (hsub.idx r).val)[p] = es[p] := List.getElem_take ..
  rw [hpE] at hnE hnameE
  have hpJ : p = (hsub.idx J).val := by
    rw [allRows, List.map_flatMap] at hnd
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.nodup_flatMap.mp hnd).2.rel_get_of_lt (a := ⟨p, hp'⟩)
        (b := ⟨(hsub.idx J).val, (hsub.idx J).isLt⟩) hlt hnameE
        (List.mem_map_of_mem hre')
    · exact (List.nodup_flatMap.mp hnd).2.rel_get_of_lt (a := ⟨(hsub.idx J).val, (hsub.idx J).isLt⟩)
        (b := ⟨p, hp'⟩) hlt (List.mem_map_of_mem hre') hnameE
  subst hpJ
  have hJe : es'[J.val] = es[(hsub.idx J).val] := hsub.entryEq J
  rw [← hJe] at hnE
  exact List.mem_flatMap.mpr ⟨_, getElem_mem_take J.isLt hJ, hnE⟩

/-- For a dependency-closed sublist `es'` of an invariant history `es`, every row in
`cone e.spelled (es.take (hsub.idx r)) e.decl e.rows` also belongs to
`cone e.spelled (es'.take r) e.decl e.rows`.
Proof idea: apply `cone_ind` on `cone₁ := cone e.spelled (es.take (hsub.idx r)) e.decl e.rows` with
`P n := (∀ r₀ ∈ logical before₁, r₀.name = n → r₀ ∈ cone₁) ∧ (∀ r₀ ∈ logical before₂, r₀.name = n → r₀ ∈ cone₂)`:
- `hbase`: `mem_cone_of_seed` on both sides;
- `hrefs`: `P.1` gives `r₀ ∈ cone₁`, `hsub.coneIn r` gives `r₀ ∈ logical before₂`, `P.2` gives
  `r₀ ∈ cone₂`, and `cone_closed_refs` closes both conjuncts;
- `hsibs`: same, using `indBlockSiblings_subset_of_depClosedSublist` + `cone_closed_indBlockSiblings`.
Finally, for any `row ∈ cone₁`, `cone_ind` gives `P row.name`, `hsub.coneIn r` puts `row ∈ logical before₂`,
and `P.2 row` yields `row ∈ cone₂`. -/
theorem cone_subset_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) :
    let e := es'[r]
    ∀ row ∈ cone e.spelled (es.take (hsub.idx r).val) e.decl e.rows,
      row ∈ cone e.spelled (es'.take r.val) e.decl e.rows := by
  intro e row hrow
  have key := cone_ind (sp := e.spelled) (before := es.take (hsub.idx r).val) (d := e.decl)
    (rs := e.rows)
    (P := fun n => ∀ r₀ ∈ logical (es.take (hsub.idx r).val), r₀.name = n →
      r₀ ∈ cone e.spelled (es.take (hsub.idx r).val) e.decl e.rows ∧
      r₀ ∈ cone e.spelled (es'.take r.val) e.decl e.rows)
    (fun n hn r₀ hr₀ hname => by
      subst hname
      have h1 := mem_cone_of_seed hr₀ hn
      exact ⟨h1, mem_cone_of_seed (hsub.coneIn r r₀ h1) hn⟩)
    (fun x hx hPx n hn r₀ hr₀ hname => by
      subst hname
      obtain ⟨hx1, hx2⟩ := hPx x hx rfl
      have h1 := cone_closed_refs hx1 hn hr₀
      exact ⟨h1, cone_closed_refs hx2 hn (hsub.coneIn r r₀ h1)⟩)
    (fun x hx hPx n hn r₀ hr₀ hname => by
      subst hname
      obtain ⟨hx1, hx2⟩ := hPx x hx rfl
      have h1 := cone_closed_indBlockSiblings hx1 hn hr₀
      exact ⟨h1, cone_closed_indBlockSiblings hx2
        (indBlockSiblings_subset_of_depClosedSublist h hsub r (hsub.coneIn r x hx1) _ hn)
        (hsub.coneIn r r₀ h1)⟩)
  exact (key row hrow row ((cone_sublist _ _ _ _).subset hrow) rfl).2

/-- A dependency-closed sublist `es'` of an invariant state `⟨es, [], false⟩` itself satisfies
`Model.Inv ⟨es', [], false⟩`.
Proof idea: `rows` from `rowsOf_of_depClosedSublist`, `checks` from `checks_restrict` +
`cone_subset_of_depClosedSublist`, `spelled` inherited from `h.spelled`, `marks` trivial. -/
theorem inv_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es') :
    Inv ⟨es', List.nil, false⟩ := by
  have he : ∀ (i : Nat) (e : Entry), es'[i]? = some e → ∃ r : Fin es'.length, r.val = i ∧
      es'[r] = e ∧ es[(hsub.idx r).val]? = some e := by
    intro i e hi
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨⟨i, hlt⟩, rfl, rfl, ?_⟩
    rw [List.getElem?_eq_getElem (hsub.idx _).isLt]
    exact congrArg some (hsub.entryEq ⟨i, hlt⟩).symm
  refine ⟨?_, ?_, ?_, ?_, ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  · intro i e hi
    obtain ⟨r, rfl, rfl, -⟩ := he i e hi
    exact rowsOf_of_depClosedSublist h hsub r
  · intro i e hi hck
    obtain ⟨r, rfl, rfl, he'⟩ := he i e hi
    exact checks_restrict (h.checks _ _ he' hck) (cone_subset_of_depClosedSublist h hsub r)
      (fun hcl' x hx n hn => by
        obtain ⟨y, hy, hyn⟩ := hcl' x (cone_subset_of_depClosedSublist h hsub r x hx) n hn
        exact ⟨y, cone_closed_refs hx (hyn ▸ hn)
          (hsub.logical_take_subset r y ((cone_sublist _ _ _ _).subset hy)), hyn⟩)
  · intro i e hi
    obtain ⟨r, rfl, -, he'⟩ := he i e hi
    exact h.spelled _ _ he'
  · intro i e hi np types hd hsafe
    obtain ⟨r, rfl, rfl, he'⟩ := he i e hi
    have hconeNil : ∀ row ∈ cone (es'[r]).spelled (es.take (hsub.idx r).val) (es'[r]).decl List.nil,
        row ∈ cone (es'[r]).spelled (es'.take r.val) (es'[r]).decl List.nil := by
      intro row hrow
      have key := cone_ind (sp := (es'[r]).spelled) (before := es.take (hsub.idx r).val)
        (d := (es'[r]).decl) (rs := List.nil)
        (P := fun n => ∀ r₀ ∈ logical (es.take (hsub.idx r).val), r₀.name = n →
          r₀ ∈ cone (es'[r]).spelled (es.take (hsub.idx r).val) (es'[r]).decl List.nil ∧
          r₀ ∈ cone (es'[r]).spelled (es'.take r.val) (es'[r]).decl List.nil)
        (fun n hn r₀ hr₀ hname => by
          subst hname
          have h1 := mem_cone_of_seed hr₀ hn
          exact ⟨h1, mem_cone_of_seed (hsub.coneIn r r₀ (cone_nil_subset r₀ h1)) hn⟩)
        (fun x hx hPx n hn r₀ hr₀ hname => by
          subst hname
          obtain ⟨hx1, hx2⟩ := hPx x hx rfl
          have h1 := cone_closed_refs hx1 hn hr₀
          exact ⟨h1, cone_closed_refs hx2 hn (hsub.coneIn r r₀ (cone_nil_subset r₀ h1))⟩)
        (fun x hx hPx n hn r₀ hr₀ hname => by
          subst hname
          obtain ⟨hx1, hx2⟩ := hPx x hx rfl
          have h1 := cone_closed_indBlockSiblings hx1 hn hr₀
          exact ⟨h1, cone_closed_indBlockSiblings hx2
            (indBlockSiblings_subset_of_depClosedSublist h hsub r
              (hsub.coneIn r x (cone_nil_subset x hx1)) _ hn)
            (hsub.coneIn r r₀ (cone_nil_subset r₀ h1))⟩)
      exact (key row hrow row ((cone_sublist _ _ _ _).subset hrow) rfl).2
    intro row hrow n hn
    rcases h.refsInCone _ _ he' np types hd hsafe row hrow n hn with h1 | h2 | h3 | ⟨rw₀, hrw₀, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨rw₀, hconeNil rw₀ hrw₀, rfl⟩))

end Model
