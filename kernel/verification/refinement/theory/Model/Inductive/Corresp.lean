module

public import Model.Inductive.RecFinal
public import Model.Inductive.PropProjNew
public import Model.Inductive.FlatSupport
public import Metalean.Builtin.Env

/-!
# Inductive block correspondence and `RowsDenote`

Assembles:
1. Row-layout classification lemmas (`blockLayoutPos_rowNames`, `blockLayoutPos_ctorRow_at`,
   `blockLayoutPos_ctorRow_of`, `blockLayoutPos_classify_row`).
2. `RowReadsT` for formers (`blockOf_former_rowReadsT`), constructors (`blockOf_ctor_rowReadsT`),
   and all rows of `P.rows ++ rs` (`blockOf_reads_all`).
3. Structural clauses of `RowsDenote`: `nodup`, `safe`, `dom`, `bound`, `ctorKind`, `quotName`,
   `quotOne`, `quotEq`, `propProj`, `axioms`.
4. Canonical-former normalization (`BlockEv.withCanonFormers`) and `canonicalEq` / `ReservedRows`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (EnvMap head_map_trans head_position_lt roleCoord_entryIndex_map
  roleCoord_entryIndex_lt roleCoord_map_step_inj)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  PropProjMotiveOKStable envMap_step decor_map_mapHead
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)
open Leap.SessionTheory (ctxEquiv_toRight ctxEquiv_symm)

/-! ### 1. Row-layout classification helpers -/

private theorem foldl_ctors_eq_add_flatMap :
    ∀ (ts : List IndDecl) (acc : Nat),
      ts.foldl (fun a t => a + t.ctors.length) acc =
        acc + (ts.flatMap fun i => i.ctors.map (i, ·)).length
  | [], acc => by simp
  | t :: ts, acc => by
    simp only [List.foldl_cons, List.flatMap_cons, List.length_append, List.length_map]
    rw [foldl_ctors_eq_add_flatMap ts (acc + t.ctors.length), Nat.add_assoc]

/-- Exact length of the flattened constructor list `b.types.flatMap fun i => i.ctors.map (i, ·)`. -/
private theorem flatMap_ctors_length (b : BlockDecl) :
    (b.types.flatMap fun i => i.ctors.map (i, ·)).length = totalCtorsT b := by
  dsimp only [totalCtorsT]
  have h := foldl_ctors_eq_add_flatMap b.types 0
  omega

private theorem list_map_flatMap_corresp {α β γ : Type _} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, list_map_flatMap_corresp f g l]

/-- The first `b.types.length` rows of a layout carry the former names in declaration order. -/
private theorem formerNames_rowNames {b : BlockDecl} {rs : List Row}
    (hlen : b.types.length ≤ rs.length)
    (hname : ∀ s : Fin b.types.length, ∃ r, rs[s.val]? = some r ∧ (b.types[s]).sig.name = r.name) :
    (rs.take b.types.length).map (·.name) =
      List.ofFn (fun s : Fin b.types.length => (b.types[s]).sig.name) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_take, List.length_ofFn]; omega
  · intro i _ hi2
    have hi : i < b.types.length := by rw [List.length_ofFn] at hi2; exact hi2
    obtain ⟨r, hr, hn⟩ := hname ⟨i, hi⟩
    rw [List.getElem?_eq_getElem (by omega)] at hr
    rw [List.getElem_map, List.getElem_take, Option.some.inj hr, List.getElem_ofFn, hn]

private theorem forall₂_names_rowNames : ∀ {l₁ : List (IndDecl × CtorDecl)} {l₂ : List Row},
    List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) => ic.2.sig.name = r.name) l₁ l₂ →
      l₂.map (·.name) = l₁.map (fun ic => ic.2.sig.name)
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, List.map_cons, h, forall₂_names_rowNames t]

private theorem ctorNamesOfFn_rowNames : ∀ (ts : List IndDecl),
    ts.flatMap (fun i => i.ctors.map (·.sig.name)) =
      (List.finRange ts.length).flatMap fun s =>
        List.ofFn fun c : Fin (ts[s]).ctors.length => ((ts[s]).ctors[c]).sig.name
  | [] => rfl
  | t :: ts => by
    rw [List.flatMap_cons]
    change List.map (fun x => x.sig.name) t.ctors ++
        List.flatMap (fun i => List.map (fun x => x.sig.name) i.ctors) ts =
      List.flatMap (fun s : Fin (ts.length + 1) =>
        List.ofFn fun c => ((t :: ts)[s]).ctors[c].sig.name) (List.finRange (ts.length + 1))
    rw [List.finRange_succ, List.flatMap_cons]
    congr 1
    · apply List.ext_getElem
      · simp; rfl
      · intro i h1 h2; simp
    · rw [List.flatMap_map]; exact ctorNamesOfFn_rowNames ts

/-- The constructor rows of a layout carry the constructor names in family-major order. -/
private theorem ctorNames_rowNames {ts : List IndDecl} {l : List Row}
    (h : List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) => ic.2.sig.name = r.name)
      (ts.flatMap fun i => i.ctors.map (i, ·)) l) :
    l.map (·.name) = (List.finRange ts.length).flatMap fun s =>
      List.ofFn fun c : Fin (ts[s]).ctors.length => ((ts[s]).ctors[c]).sig.name := by
  rw [forall₂_names_rowNames h, ← ctorNamesOfFn_rowNames, list_map_flatMap_corresp]
  congr 1; funext i; rw [List.map_map]; rfl

private theorem generateViewsT_length_rowNames {k : Nat} (P : List (OpenBinderH GenHead))
    (sorts : Fin k → GenSortT k) (bl rl : List ULevel) (rn : List Name) (elim : ULevel) (kf : Bool) :
    (GenerateViewsT P sorts bl rl rn elim kf).length = k := by
  simp only [GenerateViewsT, List.length_map, List.length_ofFn]

private theorem generateViewsT_name_rowNames {k : Nat} (P : List (OpenBinderH GenHead))
    (sorts : Fin k → GenSortT k) (bl rl : List ULevel) (rn : List Name) (elim : ULevel) (kf : Bool)
    (i : Nat) (h : i < (GenerateViewsT P sorts bl rl rn elim kf).length) (hk : i < k) :
    ((GenerateViewsT P sorts bl rl rn elim kf)[i]).name = (sorts ⟨i, hk⟩).recName := by
  simp only [GenerateViewsT, List.getElem_map, List.getElem_ofFn]

private theorem restoreViewsT_name_rowNames {e : Bool} {P : List (OpenBinderH GenHead)}
    {template : GenHead → Option GenTerm} {recName ownerName ctorLabel : GenHead → Option GenHead}
    {G pkg : List GeneratedMemberG}
    (h : RestoreViewsT e P template recName ownerName ctorLabel G = some pkg)
    (i : Nat) (hG : i < G.length) (hp : i < pkg.length) :
    (pkg[i]).name = if e then (G[i]).name else (recName (G[i]).name).getD (G[i]).name := by
  cases e
  · simp only [RestoreViewsT, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hmapI := (list_mapM_getElem h).2 i hG hp
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hmapI
    obtain ⟨_, _, _, _, hpmEq⟩ := hmapI
    rw [← hpmEq]
  · simp only [RestoreViewsT, ↓reduceIte, Option.some.injEq] at h
    subst h
    rfl

private theorem toMemberT_name_rowNames {pm : GeneratedMemberG} {rm : GeneratedMemberT}
    (h : pm.toMemberT? = some rm) : pm.name = GenHead.name rm.name := by
  cases hpn : pm.name with
  | name nm =>
    cases hpo : pm.owner with
    | name ow =>
      simp only [GeneratedMemberG.toMemberT?, hpn, hpo, Bind.bind, Option.bind_eq_some_iff,
        pure] at h
      obtain ⟨_, _, _, _, hEqMem⟩ := h
      rw [← Option.some.inj hEqMem]
    | _ => simp [GeneratedMemberG.toMemberT?, hpn, hpo] at h
  | _ => simp [GeneratedMemberG.toMemberT?, hpn] at h

/-- The restored package member `i` carries the name of the `i`-th recursor row. -/
private theorem pkgRecName_rowNames {b : BlockDecl} {syn : BlockSyn b}
    {ctorNames : Fin syn.registry.length → List Name} {pkg : List GeneratedMemberG}
    (h0lt : 0 < b.types.length)
    (hrecHead : ∀ j : Fin (memberCountT b syn.registry),
      some (syn.genSorts j).recName = recHead b syn j.val)
    (hrestPkg : RestoreViewsT syn.registry.isEmpty syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (restoreMaps b syn ctorNames).ownerName
      (restoreMaps b syn ctorNames).ctorLabel
      (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag) = some pkg)
    (i : Nat) (hi : i < memberCountT b syn.registry) (hp : i < pkg.length) :
    (pkg[i]).name =
      if hlt : i < b.types.length then .name (.str (b.types[i]).sig.name "rec")
      else .name (.str (b.types[0]'h0lt).sig.name s!"rec_{i - b.types.length + 1}") := by
  have hG : i < (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
      (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag).length := by
    rw [generateViewsT_length_rowNames]; exact hi
  rw [restoreViewsT_name_rowNames hrestPkg i hG hp, generateViewsT_name_rowNames _ _ _ _ _ _ _ i hG hi]
  have hgsI := hrecHead ⟨i, hi⟩
  by_cases hilt : i < b.types.length
  · rw [recHead, dite_eq_left hilt, Option.some.injEq] at hgsI
    rw [dite_eq_left hilt, hgsI]
    split <;> rfl
  · have haLt : i - b.types.length < syn.registry.length := by
      dsimp only [memberCountT] at hi; omega
    rw [recHead, dite_eq_right hilt, ite_eq_left haLt, Option.some.injEq] at hgsI
    have hne : syn.registry.isEmpty = false := by
      cases hreg : syn.registry with
      | nil => rw [hreg] at haLt; exact absurd haLt (Nat.not_lt_zero _)
      | cons _ _ => rfl
    rw [dite_eq_right hilt, hgsI, hne, ite_eq_right Bool.false_ne_true]
    change ((b.types[0]?).map fun t => GenHead.name (.str t.sig.name s!"rec_{i - b.types.length + 1}")).getD _ = _
    rw [List.getElem?_eq_getElem h0lt]
    rfl

/-- The recursor rows of a layout carry the primary and auxiliary recursor names. -/
private theorem recNames_rowNames {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    {ctorNames : Fin syn.registry.length → List Name} {pkg : List GeneratedMemberG}
    (hlen : rs.length = b.types.length + totalCtorsT b + memberCountT b syn.registry)
    (h0lt : 0 < b.types.length)
    (hrecHead : ∀ j : Fin (memberCountT b syn.registry),
      some (syn.genSorts j).recName = recHead b syn j.val)
    (hrestPkg : RestoreViewsT syn.registry.isEmpty syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (restoreMaps b syn ctorNames).ownerName
      (restoreMaps b syn ctorNames).ctorLabel
      (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag) = some pkg)
    (htoMem : pkg.mapM GeneratedMemberG.toMemberT? = some syn.restored)
    (hinst : ∀ j : Fin syn.restored.length, ∃ r,
      rs[b.types.length + totalCtorsT b + j.val]? = some r ∧ r.name = (syn.restored[j]).name) :
    (rs.drop (b.types.length + totalCtorsT b)).map (·.name) =
      List.ofFn (fun s : Fin b.types.length => Lean.Name.str (b.types[s]).sig.name "rec") ++
      List.ofFn fun a : Fin syn.registry.length =>
        Lean.Name.str (b.types[0]'h0lt).sig.name s!"rec_{a.val + 1}" := by
  have hrestLen : pkg.length = memberCountT b syn.registry := by
    rw [← generateViewsT_length_rowNames syn.genP syn.genSorts (syn.universes.map ULevel.param)
      (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag]
    cases hemp : syn.registry.isEmpty
    · rw [hemp] at hrestPkg
      simp only [RestoreViewsT, Bool.false_eq_true, ↓reduceIte] at hrestPkg
      exact (list_mapM_getElem hrestPkg).1.symm
    · rw [hemp] at hrestPkg
      simp only [RestoreViewsT, ↓reduceIte, Option.some.injEq] at hrestPkg
      rw [hrestPkg]
  have htoMemLen : syn.restored.length = pkg.length := (list_mapM_getElem htoMem).1.symm
  have hRlen : (rs.drop (b.types.length + totalCtorsT b)).length = memberCountT b syn.registry := by
    rw [List.length_drop, hlen]; omega
  apply List.ext_getElem
  · rw [List.length_map, List.length_append, List.length_ofFn, List.length_ofFn, hRlen]
  · intro i hi1 _
    have hi : i < memberCountT b syn.registry := by
      rw [List.length_map, hRlen] at hi1; exact hi1
    have hiRest : i < syn.restored.length := by omega
    obtain ⟨r, hr, hrName⟩ := hinst ⟨i, hiRest⟩
    rw [List.getElem?_eq_getElem (by omega)] at hr
    rw [List.getElem_map, List.getElem_drop, Option.some.inj hr, hrName]
    have hnameEq := toMemberT_name_rowNames
      ((list_mapM_getElem htoMem).2 i (by omega) hiRest)
    rw [pkgRecName_rowNames h0lt hrecHead hrestPkg i hi (by omega)] at hnameEq
    by_cases hilt : i < b.types.length
    · rw [dite_eq_left hilt] at hnameEq
      rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hilt), List.getElem_ofFn]
      exact (GenHead.name.inj hnameEq).symm
    · rw [dite_eq_right hilt] at hnameEq
      rw [List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
      simp only [List.length_ofFn]
      exact (GenHead.name.inj hnameEq).symm

/-- `rs.map (·.name) = blockRowNames b syn` for any safe block satisfying `BlockLayoutPos`. -/
theorem blockLayoutPos_rowNames {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) :
    rs.map (·.name) = blockRowNames b syn := by
  have hlen : rs.length = b.types.length + totalCtorsT b + memberCountT b syn.registry :=
    hlay.2.2.2.2.2.2.2.2.2.1
  have hform := hlay.2.2.2.2.2.2.2.2.2.2.1
  have hctor := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hgen : GenRestoreOK rows₀ b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, _, _, hrestPkg, htoMem, hinst⟩ := hgen
  have h0lt : 0 < b.types.length := List.length_pos_of_ne_nil hlay.1
  have hrs_split : rs = rs.take b.types.length ++
      (rs.drop b.types.length).take (totalCtorsT b) ++
      rs.drop (b.types.length + totalCtorsT b) := by
    have h1 := (List.take_append_drop b.types.length rs).symm
    have h2 := (List.take_append_drop (totalCtorsT b) (rs.drop b.types.length)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc, ← h2, ← h1]
  have hF := formerNames_rowNames (by omega) fun s => (hform s).imp fun _ h => ⟨h.1, h.2.1.1⟩
  have hC := ctorNames_rowNames (hctor.imp fun _ _ h => h.1.1)
  have hR := recNames_rowNames hlen h0lt (fun j => (hgenSorts j).2.1) hrestPkg htoMem
    fun j => (hinst.2 j).imp fun _ h => ⟨h.1, h.2.1⟩
  conv_lhs => rw [hrs_split]
  rw [List.map_append, List.map_append, hF, hC, hR]
  simp only [blockRowNames, List.getElem?_eq_getElem h0lt, List.append_assoc]

/-- Extract `(s, c)` and row metadata for any constructor index `k < totalCtorsT b` in `rs`. -/
theorem blockLayoutPos_ctorRow_at {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) {k : Nat} (hk : k < totalCtorsT b)
    {r : Row} (hr : rs[b.types.length + k]? = some r) :
    ∃ (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length),
      SigEq ((b.types[s]).ctors[c]).sig r ∧
      r.kind = .ctor (b.types[s]).sig.name b.params ((b.types[s]).ctors[c]).fields := by
  have hlen := hlay.2.2.2.2.2.2.2.2.2.1
  have hctor := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hflatLen : (b.types.flatMap fun i => i.ctors.map (i, ·)).length = totalCtorsT b :=
    flatMap_ctors_length b
  have htakeLen : ((rs.drop b.types.length).take (totalCtorsT b)).length = totalCtorsT b := by
    simp only [List.length_take, List.length_drop, hlen]; omega
  have hpair := (List.forall₂_iff_get.mp hctor).2 k (by omega) (by omega)
  simp only [List.get_eq_getElem] at hpair
  have hrGet : ((rs.drop b.types.length).take (totalCtorsT b))[k]'(by omega) = r := by
    rw [List.getElem_take, List.getElem_drop]
    rw [List.getElem?_eq_getElem (by omega)] at hr
    exact Option.some.inj hr
  rw [hrGet] at hpair
  have hmem : (b.types.flatMap fun i => i.ctors.map (i, ·))[k]'(by omega) ∈
      b.types.flatMap fun i => i.ctors.map (i, ·) := List.getElem_mem _
  rw [List.mem_flatMap] at hmem
  obtain ⟨ind, hindMem, hpairMem⟩ := hmem
  rw [List.mem_map] at hpairMem
  obtain ⟨ct, hctMem, hpairEq⟩ := hpairMem
  obtain ⟨sIdx, hsLt, hsEq⟩ := List.getElem_of_mem hindMem
  subst hsEq
  obtain ⟨cIdx, hcLt, hcEq⟩ := List.getElem_of_mem hctMem
  subst hcEq
  rw [← hpairEq] at hpair
  exact ⟨⟨sIdx, hsLt⟩, ⟨cIdx, hcLt⟩, hpair.1, hpair.2⟩

/-- Reverse lookup: for every `(s, c)`, there is a constructor row in `rs` matching `(s, c)`. -/
theorem blockLayoutPos_ctorRow_of {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    ∃ (k : Nat) (_ : k < totalCtorsT b) (r : Row),
      rs[b.types.length + k]? = some r ∧
      SigEq ((b.types[s]).ctors[c]).sig r ∧
      r.kind = .ctor (b.types[s]).sig.name b.params ((b.types[s]).ctors[c]).fields := by
  have hlen := hlay.2.2.2.2.2.2.2.2.2.1
  have hctor := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hflatLen := flatMap_ctors_length b
  have htakeLen : ((rs.drop b.types.length).take (totalCtorsT b)).length = totalCtorsT b := by
    simp only [List.length_take, List.length_drop, hlen]; omega
  have hmem : (b.types[s], (b.types[s]).ctors[c]) ∈ b.types.flatMap fun i => i.ctors.map (i, ·) :=
    List.mem_flatMap.mpr ⟨b.types[s], List.getElem_mem _,
      List.mem_map.mpr ⟨(b.types[s]).ctors[c], List.getElem_mem _, rfl⟩⟩
  obtain ⟨k, hkFlat, hkEq⟩ := List.getElem_of_mem hmem
  have hk : k < totalCtorsT b := hflatLen ▸ hkFlat
  have hpair := (List.forall₂_iff_get.mp hctor).2 k hkFlat (by omega)
  simp only [List.get_eq_getElem] at hpair
  rw [hkEq] at hpair
  have hget : ((rs.drop b.types.length).take (totalCtorsT b))[k]'(by omega) =
      rs[b.types.length + k]'(by omega) := by simp [List.getElem_take, List.getElem_drop]
  rw [hget] at hpair
  exact ⟨k, hk, rs[b.types.length + k]'(by omega), List.getElem?_eq_getElem (by omega), hpair.1, hpair.2⟩

/-- Every row `r ∈ rs` sits in either the former slice, the constructor slice, or the recursor slice. -/
theorem blockLayoutPos_classify_row {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) {r : Row} (hr : r ∈ rs) :
    (∃ s : Fin b.types.length, rs[s.val]? = some r) ∨
    (∃ (k : Nat), k < totalCtorsT b ∧ rs[b.types.length + k]? = some r) ∨
    (∃ j : Fin (memberCountT b syn.registry), rs[b.types.length + totalCtorsT b + j.val]? = some r) := by
  have hlen := hlay.2.2.2.2.2.2.2.2.2.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  by_cases h1 : i < b.types.length
  · exact Or.inl ⟨⟨i, h1⟩, List.getElem?_eq_getElem hi⟩
  · by_cases h2 : i < b.types.length + totalCtorsT b
    · refine Or.inr (Or.inl ⟨i - b.types.length, by omega, ?_⟩)
      rw [show b.types.length + (i - b.types.length) = i by omega]
      exact List.getElem?_eq_getElem hi
    · refine Or.inr (Or.inr ⟨⟨i - (b.types.length + totalCtorsT b), by omega⟩, ?_⟩)
      rw [show b.types.length + totalCtorsT b + (i - (b.types.length + totalCtorsT b)) = i by omega]
      exact List.getElem?_eq_getElem hi

/-! ### 2. `RowReadsT` for formers, constructors, and all rows -/

/-- `ULevel.Denotes` implies `LvlDenotes`. -/
theorem ulevel_denotes_lvlDenotes {ps : List Name} {u : ULevel} {lv : Level ps.length}
    (h : ULevel.Denotes ps u lv) : LvlDenotes ps u lv := by
  induction h with
  | zero => intro _ _ _; rfl
  | succ _ ih => intro ν φ hφ; simp [ULevel.eval, Level.eval_succ, ih ν φ hφ]
  | max _ _ ih₁ ih₂ => intro ν φ hφ; simp [ULevel.eval, Level.eval_max, ih₁ ν φ hφ, ih₂ ν φ hφ]
  | imax _ _ ih₁ ih₂ =>
    intro ν φ hφ
    simp only [ULevel.eval, Level.eval_imax, ih₁ ν φ hφ, ih₂ ν φ hφ, Nat.imax]
  | param i => intro ν φ hφ; simp only [ULevel.eval, Level.eval_param]; exact hφ i

/-- Helper: if `Δ` is a telescope whose domains all satisfy `Level.imax v L ≤ L`, and `B` has sort
`w` with `w ≤ L`, then `Δ.pi B` has some sort `u_r ≤ L`. -/
private theorem tele_pi_sort_le_level {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} {L : Level ℓ} :
    ∀ {b : Nat} {Γ : Ctx ζ ℓ 0 a} (Δ : Ctx ζ ℓ a b) {B : Expr ζ ℓ b} {w : Level ℓ},
      TeleWF E (fun v => Level.imax v L ≤ L) Γ Δ →
      (E[Γ ++ Δ] ⊢ B : .sort w) →
      w ≤ L →
      ∃ u_r : Level ℓ, (E[Γ] ⊢ Δ.pi B : .sort u_r) ∧ u_r ≤ L
  | _, _, .nil, _, w, _, hB, hw => ⟨w, hB, hw⟩
  | _, _, .snoc Δ₀ A, B, w, hΔ, hB, hw => by
    cases hΔ with
    | snoc hΔ₀ hA =>
      obtain ⟨v, hv, hATy⟩ := hA
      have hpi : E[_ ++ Δ₀] ⊢ .forallE A B : .sort (Level.imax v w) :=
        .forallEDF hATy hB hB
      have himax_le : Level.imax v w ≤ L := by
        intro ν
        rw [Level.eval_imax]
        by_cases hw0 : w.eval ν = 0
        · simp [hw0]
        · have hLpos : L.eval ν ≠ 0 := by have := hw ν; omega
          have hvL : v.eval ν ≤ L.eval ν := Level.eval_le_of_imax_le hv hLpos
          rw [Nat.imax_eq_max hw0]
          exact Nat.max_le.mpr ⟨hvL, hw ν⟩
      exact tele_pi_sort_le_level Δ₀ hΔ₀ hpi himax_le

/-- Every primary recursive field's `recFieldBaseType` in `E₁` has a sort `u_r ≤ I.level`. -/
theorem blockOf_recFieldBaseType_sort (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (r : Fin ((blockSig P b syn bev).ctors s c).nrecFields) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    ∃ u_r : Level syn.universes.length,
      (E₁[(E₁.get .here).block.params ++ ((E₁.get .here).block.ctors s c).ordinaryTele] ⊢
        recFieldBaseType E₁ .here s c r : .sort u_r) ∧
      u_r ≤ (E₁.get .here).block.level := by
  intro I E₁
  let ι := blockSig P b syn bev
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB : InductiveWF E₁ .here := hE₁.inductiveWF .here
  have hblk : (E₁.get .here).block = I.map preStep.sigs := Entry.block_map (.inductive I) preStep.sigs
  have hLvlEq : (E₁.get .here).block.level = I.level := by
    simp [hblk, Inductive.map]
  -- 1. `TeleWF` with `LevelOK` mapped to `E₁`:
  have hTele0 : TeleWF P.E I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
      (((I.ctors s c).recursive r).tele) :=
    primary_recursive_teleWF_levelOK P b syn bev s c r
  let Γ₀ := (E₁.get .here).block.params ++ ((E₁.get .here).block.ctors s c).ordinaryTele
  let fd := ((E₁.get .here).block.ctors s c).recursive r
  have hTele1 : TeleWF E₁ (fun v => Level.imax v (E₁.get .here).block.level ≤ (E₁.get .here).block.level)
      Γ₀ fd.tele := by
    have hm := hTele0.map preStep
    have hΓeq : Γ₀ = Ctx.map preStep.sigs (I.params ++ (I.ctors s c).ordinaryTele) := by
      rw [Ctx.map_append]; dsimp only [Γ₀]; rw [hblk]
      change I.params.map preStep.sigs ++ ((I.ctors s c).map preStep.sigs).ordinaryTele =
        I.params.map preStep.sigs ++ (I.ctors s c).ordinaryTele.map preStep.sigs
      rw [Ctor.ordinaryTele_map]
    have hFdeq : fd.tele = Ctx.map preStep.sigs (((I.ctors s c).recursive r).tele) := by
      dsimp only [fd]; rw [hblk]; rfl
    rw [hLvlEq, hΓeq, hFdeq]
    exact hm
  have hSubstNId : ∀ {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)),
      Ctx.substN Subst.id k Δ = Δ := by
    intro ζ ℓ a k
    have hle : ∀ {m n} (Δ : Ctx ζ ℓ m n), m ≤ n := by
      intro m n Δ; induction Δ with
      | nil => exact le_rfl
      | snoc _ _ ih => exact Nat.le_succ_of_le ih
    induction k with
    | zero =>
      intro Δ
      have h0 : ∀ {m : Nat} (Δ' : Ctx ζ ℓ m m), Ctx.substN Subst.id 0 Δ' = Δ' := by
        intro m Δ'
        cases Δ' with
        | nil => rfl
        | snoc Δ'' _ => exact absurd (hle Δ'') (Nat.not_succ_le_self _)
      exact h0 Δ
    | succ k ih =>
      intro Δ; cases Δ with
      | snoc Δ' A =>
        change (Ctx.substN Subst.id k Δ').snoc (A.subst (Subst.liftN Subst.id k)) = Δ'.snoc A
        rw [ih Δ', Subst.liftN_id, Expr.subst_id]
  have hInstTeleEq : fd.instantiatedTelescope Level.param Subst.id = fd.tele := by
    unfold RecField.instantiatedTelescope
    rw [Ctx.instL_param, hSubstNId]
  -- 2. Context WF and `SubstWF` for `Subst.id` into `Γ₀{Level.param}`:
  have hΓ₀_wf : E₁[Γ₀] ⊢ ok := by
    have hbwf := blockOf_wf P b syn bev hlay
    have hP0 : P.E[I.params] ⊢ ok := by simpa [Tele.nil_append] using hbwf.params.appendCtxWF .nil
    have hOrd0 : P.E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok := by
      have h0 : TeleWF P.E (fun _ => True) I.params (I.ctors s c).ordinaryTele := by
        have hct := (hbwf.ctors s c).ordinary
        clear hTele0 hTele1 hInstTeleEq
        have hgo : ∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
            TeleWF P.E (fun _ => True) I.params (Ctor.ordinaryTeleAux (I.ctors s c) k hk) := by
          intro k; induction k with
          | zero => intro _; exact .nil
          | succ k ih =>
            intro hk
            exact .snoc (ih (Nat.le_of_succ_le hk)) ⟨((I.ctors s c).ordinary ⟨k, hk⟩).level, trivial, (hct ⟨k, hk⟩).1⟩
        exact hgo _ le_rfl
      exact h0.appendCtxWF hP0
    have h1 := hOrd0.map preStep
    have hΓeq : Γ₀ = Ctx.map preStep.sigs (I.params ++ (I.ctors s c).ordinaryTele) := by
      rw [Ctx.map_append]; dsimp only [Γ₀]; rw [hblk]
      change I.params.map preStep.sigs ++ ((I.ctors s c).map preStep.sigs).ordinaryTele =
        I.params.map preStep.sigs ++ (I.ctors s c).ordinaryTele.map preStep.sigs
      rw [Ctor.ordinaryTele_map]
    rw [hΓeq]; exact h1
  have hΓ₁_wf : E₁[Γ₀ ++ fd.instantiatedTelescope Level.param Subst.id] ⊢ ok := by
    rw [hInstTeleEq]; exact hTele1.appendCtxWF hΓ₀_wf
  have hσ_id : E₁[Γ₀] ⊢ (Subst.id : Subst _ _ (ι.nparams + (ι.ctors s c).nfields) _) ⊣
      Γ₀{(Level.param : Param ι.nlevels → Level ι.nlevels)} := by
    rw [Ctx.instL_param]
    intro v
    change E₁[Γ₀] ⊢ .var v : (Γ₀.get v).subst Subst.id
    rw [Expr.subst_id]
    exact hΓ₀_wf.var v
  have hps₀ : ∀ p : Fin ι.nparams,
      E₁[Γ₀] ⊢ (.var (p.castAdd (ι.ctors s c).nfields) : Expr _ _ _) :
        (E₁.get .here).block.paramType Level.param (fun q => .var (q.castAdd (ι.ctors s c).nfields)) p := by
    intro p
    have hv := hΓ₀_wf.var (p.castAdd (ι.ctors s c).nfields)
    have hget : Γ₀.get (p.castAdd (ι.ctors s c).nfields) =
        (E₁.get .here).block.paramType Level.param (fun q => .var (q.castAdd (ι.ctors s c).nfields)) p := by
      unfold Inductive.paramType
      have h1 := Ctx.get_eq_entry_rename Γ₀ (p.castAdd (ι.ctors s c).nfields) p.val
        (Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)) rfl
      rw [h1, Expr.instL_param, ← Expr.subst_vars]
      dsimp only [Γ₀]
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) p.isLt]
      congr 1
    rwa [hget] at hv
  have hpsWk : ∀ p : Fin ι.nparams,
      E₁[Γ₀ ++ fd.instantiatedTelescope Level.param Subst.id] ⊢
        ((.var (p.castAdd (ι.ctors s c).nfields) : Expr _ _ _).wkN ((ι.ctors s c).recursiveArity r)) :
        (E₁.get .here).block.paramType Level.param
          (fun q => (.var (q.castAdd (ι.ctors s c).nfields) : Expr _ _ _).wkN ((ι.ctors s c).recursiveArity r)) p := by
    intro p
    have hwk := (hps₀ p).wkN (Δ := fd.instantiatedTelescope Level.param Subst.id)
    have hpt : ((E₁.get .here).block.paramType Level.param
        (fun q => .var (q.castAdd (ι.ctors s c).nfields)) p).wkN ((ι.ctors s c).recursiveArity r) =
        (E₁.get .here).block.paramType Level.param
          (fun q => (.var (q.castAdd (ι.ctors s c).nfields) : Expr _ _ _).wkN ((ι.ctors s c).recursiveArity r)) p := by
      simp [Inductive.paramType, Expr.wkN_eq_rename, Expr.rename_rename]; rfl
    rwa [hpt] at hwk
  have his : ∀ i,
      E₁[Γ₀ ++ fd.instantiatedTelescope Level.param Subst.id] ⊢
        fd.instantiatedIndices .here Level.param Subst.id i :
        E₁.allIndexType .here Level.param ((ι.ctors s c).recursiveTarget r)
          (fun p => (.var (p.castAdd (ι.ctors s c).nfields) : Expr _ _ _).wkN ((ι.ctors s c).recursiveArity r))
          (fd.instantiatedIndices .here Level.param Subst.id) i :=
    fun i => hB.recField_instantiatedIndices s c r
      (ps := fun p => .var (p.castAdd (ι.ctors s c).nfields)) (fun _ => rfl) i hσ_id
  have hBody : E₁[Γ₀ ++ fd.instantiatedTelescope Level.param Subst.id] ⊢
      (E₁.get .here).block.sortType .here ((ι.ctors s c).recursiveTarget r) Level.param
        (fun p => (.var (p.castAdd (ι.ctors s c).nfields) : Expr _ _ _).wkN ((ι.ctors s c).recursiveArity r))
        (fd.instantiatedIndices .here Level.param Subst.id) :
      .sort (E₁.viewLevel .here Level.param ((ι.ctors s c).recursiveTarget r)) :=
    hB.sortType_congr _ hpsWk his
  have hViewLe : E₁.viewLevel .here Level.param ((ι.ctors s c).recursiveTarget r) ≤
      (E₁.get .here).block.level := by
    cases ht : ((ι.ctors s c).recursiveTarget r) with
    | inl s₀ =>
      simp only [Env.viewLevel]
      intro ν
      change Level.eval ν (Level.inst Level.param (E₁.get .here).block.level) ≤
        Level.eval ν (E₁.get .here).block.level
      rw [Expr.sort.inj (Expr.instL_param (ζ := P.ζ) (n := 0) (.sort (E₁.get .here).block.level))]
    | inr a =>
      simp only [Env.viewLevel]
      have hauxL : (E₁.get .here).block.auxLevels a Level.param = (bev.entry a).us := by
        funext q
        change Level.inst Level.param ((bev.entry a).us q) = (bev.entry a).us q
        exact Expr.sort.inj (Expr.instL_param (ζ := P.ζ) (n := 0) (.sort ((bev.entry a).us q)))
      have hblkL : (E₁.get ((E₁.get .here).block.auxSorts a).head).block.level =
          (P.E.get (bev.entry a).η).block.level := by
        change (E₁.get ((bev.entry a).η.map preStep.sigs)).block.level = _
        rw [show (E₁.get ((bev.entry a).η.map preStep.sigs)).block =
            (P.E.get (bev.entry a).η).block.map preStep.sigs from Entry.block_map _ preStep.sigs]
        rfl
      rw [hblkL, hauxL]
      change (P.E.get (bev.entry a).η).block.level{(bev.entry a).us} ≤ bev.fe.level
      rw [(bev.entry a).level_eq]
  rw [hInstTeleEq] at hBody
  change ∃ u_r, (E₁[Γ₀] ⊢ (fd.instantiatedTelescope Level.param Subst.id).pi _ : .sort u_r) ∧ _
  rw [hInstTeleEq]
  exact tele_pi_sort_le_level fd.tele hTele1 hBody hViewLe

/-- A non-recursive block installs constructors without recursive fields. -/
private theorem blockOf_nrecFields_zero (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (hexOrd : ∀ j c g, syn.exits j c g = .ordinary)
    (s' : Fin (blockSig P b syn bev).nsorts) (c' : Fin ((blockSig P b syn bev).nctors s')) :
    ((blockSig P b syn bev).ctors s' c').nrecFields = 0 := by
  let j' := Fin.castAdd syn.registry.length s'
  let cExp := c'.cast (bev.dims_prim_ctors s')
  let ev := bev.ctor j' cExp
  change ev.recFields.length = 0
  have hallFalse : ∀ g : Fin ev.nf, ev.isRec g = false := by
    have hBySyn : ∀ gSyn : Fin (syn.fields j' cExp).length,
        ev.isRec ⟨gSyn.val, by rw [bev.dims_ctor]; exact gSyn.isLt⟩ = false := by
      intro gSyn
      have hge := bev.reads.2.2.1 j' cExp gSyn
      have hord := hexOrd j' cExp gSyn
      dsimp only at hge
      have hord' : syn.exits j' cExp gSyn = .ordinary := hord
      generalize hEx : ev.exit ⟨gSyn.val, by rw [bev.dims_ctor]; exact gSyn.isLt⟩ = ex at hge
      rw [hord'] at hge
      cases ex with
      | ordinary _ _ => simp [CtorEv.isRec, hEx]
      | recursive _ _ _ _ _ _ => exact False.elim hge
    intro g
    have h := hBySyn ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
    exact h
  have hfil : ev.recFields = [] := by
    dsimp only [CtorEv.recFields]
    rw [List.filter_eq_nil_iff]
    intro g _
    simp [hallFalse g]
  simp [hfil]

/-- Ordinary field levels of the installed block are bounded by the block level. -/
private theorem blockOf_ordinaryLevel_le (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (hne0 : ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.level ≠ .zero)
    (s' : Fin (blockSig P b syn bev).nsorts) (c' : Fin ((blockSig P b syn bev).nctors s'))
    (f' : Fin ((blockSig P b syn bev).ctors s' c').nfields) :
    ((((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.ctors s' c').ordinary f').level ≤
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.level := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hblk : (E₁.get .here).block = I.map preStep.sigs := Entry.block_map (.inductive I) preStep.sigs
  have hlvlEq : (E₁.get .here).block.level = bev.fe.level := by rw [hblk]; rfl
  have hlvlNe : bev.fe.level ≠ .zero := hlvlEq ▸ hne0
  let ev := bev.ctor (Fin.castAdd syn.registry.length s') (c'.cast (bev.dims_prim_ctors s'))
  have hb := ev.bound (ev.ordFields[f'])
  rcases hb with h0 | hle
  · exact absurd h0 hlvlNe
  · have hordEq : (((E₁.get .here).block.ctors s' c').ordinary f').level = ev.u (ev.ordFields[f']) := by
      rw [hblk]; rfl
    change (((E₁.get .here).block.ctors s' c').ordinary f').level ≤ (E₁.get .here).block.level
    rw [hordEq, hlvlEq]; exact hle

/-- Every installed former row `rs[s]` satisfies `RowReadsT` in `(E₁, blockRoles)`. -/
theorem blockOf_former_rowReadsT (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) {r : Row} (hr : rs[s.val]? = some r) :
    RowReadsT (P.E.snoc (.inductive (blockOf P b syn bev))) (blockRoles P b syn bev) r := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let ρ₁ := blockRoles P b syn bev
  let dec := blockDecor P b syn bev
  let ι := blockSig P b syn bev
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hext := blockRoles_extends P b syn bev
  obtain ⟨r', hr', hsig, idxL, _, hrKind⟩ := hlay.2.2.2.2.2.2.2.2.2.2.1 s
  rw [hr] at hr'; cases hr'
  have hpsEq : r.params = syn.universes :=
    hsig.2.1.symm.trans (hlay.2.1 (b.types[s]) (List.getElem_mem _)).2.1
  have hnd : r.params.Nodup := hpsEq ▸ bev.universes_nodup
  have hlenEq : r.params.length = syn.universes.length := congrArg List.length hpsEq
  let j : Fin (b.types.length + syn.registry.length) := Fin.castAdd syn.registry.length s
  let ty₀_syn : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length 0 :=
    (bev.fe.A j).map preStep.sigs
  let ty₀ : Expr (P.ζ.snoc (.inductive ι)) r.params.length 0 := hlenEq.symm ▸ ty₀_syn
  let u : Level r.params.length := hlenEq.symm ▸ bev.fe.uA j
  have hformSyn : syn.former j = (b.types[s]).sig.type.toOpen :=
    (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s).2.1
  have hRd0 : Reads P.E .all P.ρ syn.universes bev.universes_nodup .nil (fun _ => none)
      r.type (bev.fe.A j) := by
    have h1 := (bev.reads.1.1 j).1
    rw [hformSyn, OpenTerm.close_toOpen, hsig.2.2] at h1
    exact h1
  have hRd1_syn : Reads E₁ .all ρ₁ syn.universes bev.universes_nodup .nil (fun _ => none)
      r.type ty₀_syn := Reads.map hext hRd0
  have hTy1_syn : E₁[.nil] ⊢ ty₀_syn : .sort (bev.fe.uA j) := by
    simpa [ty₀_syn] using (bev.fe.A_typed j).map preStep
  have hConv1_syn : E₁[.nil] ⊢ ty₀_syn ≡
      ((E₁.get .here).block.params ++ (E₁.get .here).block.indices s).pi
        (.sort (E₁.get .here).block.level) : .sort (bev.fe.uA j) := by
    have hblk : (E₁.get .here).block = I.map preStep.sigs := Entry.block_map (.inductive I) preStep.sigs
    have h1 := (bev.fe.A_conv j).map preStep
    simpa [ty₀_syn, hblk, Inductive.map, I, blockOf, Ctx.map_pi, Ctx.map_append] using h1
  have hcoord : ρ₁.coord r.name = some (.ind .here s) := by
    rw [← hsig.1]; exact blockRoles_coord_former P b syn bev hlay s
  have hMain :
      Reads E₁ .all ρ₁ r.params hnd .nil (fun _ => none) r.type ty₀ ∧
      ProjTeleOK E₁ ρ₁ r.type ty₀ ∧
      (E₁[.nil] ⊢ ty₀ : .sort u) ∧
      (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = r.params.length),
        let lsFun : Param r.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
        ∃ t : Expr _ ℓ 0, ρ₁.denote (.ind .here s) ls = some t ∧ (E₁[.nil] ⊢ t : ty₀{lsFun})) ∧
      (∃ (hEq : ι.nlevels = r.params.length),
        LvlDenotes r.params syn.resultLevel (hEq ▸ (E₁.get .here).block.level)) := by
    have hAux : ∀ (ps : List Name) (hps : ps = syn.universes) (hnd' : ps.Nodup),
        let hlen' : ps.length = syn.universes.length := congrArg List.length hps
        let ty' : Expr (P.ζ.snoc (.inductive ι)) ps.length 0 := hlen'.symm ▸ ty₀_syn
        let u' : Level ps.length := hlen'.symm ▸ bev.fe.uA j
        Reads E₁ .all ρ₁ ps hnd' .nil (fun _ => none) r.type ty' ∧
        ProjTeleOK E₁ ρ₁ r.type ty' ∧
        (E₁[.nil] ⊢ ty' : .sort u') ∧
        (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = ps.length),
          let lsFun : Param ps.length → Level ℓ := fun i => ls[i.val]'(by omega)
          ∃ t : Expr _ ℓ 0, ρ₁.denote (.ind .here s) ls = some t ∧ (E₁[.nil] ⊢ t : ty'{lsFun})) ∧
        (∃ (hEq : ι.nlevels = ps.length),
          LvlDenotes ps syn.resultLevel (hEq ▸ (E₁.get .here).block.level)) := by
      intro ps hps hnd'
      subst hps
      refine ⟨hRd1_syn, hRd1_syn.projTeleOK, hTy1_syn, ?_, ?_⟩
      · intro ℓ ls hlen
        let lsFun : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; dsimp [ι, blockSig] at this; omega)
        refine ⟨(indHeadSpec E₁ .here s lsFun).term, ?_, ?_⟩
        · simp only [Roles.denote, listToFinFun, hlen, ↓reduceDIte, Option.map_some]
          rfl
        · have ⟨hHtele, hHbody⟩ := indHeadSpec_wf (η := .here) (s := s) (ls := lsFun) hE₁
          have hSpec : E₁[.nil] ⊢ (indHeadSpec E₁ .here s lsFun).term : (indHeadSpec E₁ .here s lsFun).type :=
            (indHeadSpec E₁ .here s lsFun).term_hasType hHtele hHbody
          have hConvInst := hConv1_syn.instLevel lsFun
          have hSpecTy : (indHeadSpec E₁ .here s lsFun).type =
              (((E₁.get .here).block.params ++ (E₁.get .here).block.indices s).pi
                (.sort (E₁.get .here).block.level)){lsFun} := by
            unfold indHeadSpec HeadSpec.type
            rw [Ctx.pi_instL]
            rfl
          rw [hSpecTy] at hSpec
          exact .defeqDF hConvInst.symm hSpec
      · refine ⟨rfl, ?_⟩
        have hblk : (E₁.get .here).block = I.map preStep.sigs := Entry.block_map (.inductive I) preStep.sigs
        have hlvl : (E₁.get .here).block.level = bev.fe.level := by
          simp [hblk, Inductive.map, I, blockOf]
        rw [hlvl]
        exact ulevel_denotes_lvlDenotes bev.reads.1.2.1
    exact hAux r.params hpsEq hnd
  refine ⟨.ind .here s, hnd, ty₀, u, hcoord, hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hk; rw [hrKind] at hk; cases hk
  · intro np ni ctors rec refl nst all res idx hk
    rw [hrKind] at hk; cases hk
    refine ⟨ι, .here, s, dec, rfl, blockRoles_indDecor_here P b syn bev, bev.np_eq.symm, ?_,
      by dsimp only [ι, blockSig]; simp, ?_, ?_, ?_, ?_, hMain.2.2.2.2⟩
    · have ha := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s).1
      have hd := bev.dims_idx j
      change (b.types[s]).indices = bev.fe.nidx j
      have hjv : j.val = s.val := rfl
      rw [hjv] at hd; omega
    · refine ⟨by dsimp only [ι, blockSig]; simp, fun k hk => ?_⟩
      simp only [List.getElem_map]
      exact blockRoles_coord_ctor P b syn bev hlay s ⟨k, by simpa using hk⟩
    · intro hrecFalse
      have ⟨hreg0, hexOrd⟩ := hlay.2.2.2.2.2.1 hrecFalse
      exact ⟨by dsimp only [ι, blockSig]; simp [hreg0], blockOf_nrecFields_zero P b syn bev hexOrd⟩
    · intro c'
      exact blockOf_primary_rowFieldExchange P b syn bev hlay s c'
    · intro hne0
      exact ⟨blockOf_ordinaryLevel_le P b syn bev hne0,
        fun s' c' r' => blockOf_recFieldBaseType_sort P b syn bev hlay s' c' r'⟩
  · intro _ _ _ hk; rw [hrKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hrKind] at hk; cases hk
  · intro _ _ _ hk; rw [hrKind] at hk; cases hk

/-- The `fields` count of a primary constructor equals its arity in `blockSig`. -/
private theorem blockOf_ctor_fields_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    ((b.types[s]).ctors[c]).fields = (blockSig P b syn bev).allCtorArity (.inl s) c := by
  have hpubF := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c).2.2.1
  have hdp := bev.dims_pub s c
  have hnf := bev.nf_eq s c
  have har := (bev.ctor (Fin.castAdd syn.registry.length s)
    (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields
  change ((b.types[s]).ctors[c]).fields =
    (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields.length +
    (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length
  omega

/-- Every installed constructor row `rs[b.types.length + k]` (`k < totalCtorsT b`) satisfies
`RowReadsT` in `(E₁, blockRoles)`. -/
theorem blockOf_ctor_rowReadsT (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {k : Nat} (hk : k < totalCtorsT b) {r : Row} (hr : rs[b.types.length + k]? = some r) :
    RowReadsT (P.E.snoc (.inductive (blockOf P b syn bev))) (blockRoles P b syn bev) r := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let ρ₁ := blockRoles P b syn bev
  let dec := blockDecor P b syn bev
  let ι := blockSig P b syn bev
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  obtain ⟨s, c, hsig, hrKind⟩ := blockLayoutPos_ctorRow_at hlay hk hr
  have hpsEq : r.params = syn.universes :=
    hsig.2.1.symm.trans ((hlay.2.1 (b.types[s]) (List.getElem_mem _)).2.2
      ((b.types[s]).ctors[c]) (List.getElem_mem _)).2
  have hnd : r.params.Nodup := hpsEq ▸ bev.universes_nodup
  have hlenEq : r.params.length = syn.universes.length := congrArg List.length hpsEq
  let pubEv := bev.pubCtor s c
  let ty₀_syn : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length 0 :=
    primMap P b syn bev pubEv.ty
  let ty₀ : Expr (P.ζ.snoc (.inductive ι)) r.params.length 0 := hlenEq.symm ▸ ty₀_syn
  let u : Level r.params.length := hlenEq.symm ▸ pubEv.uTy
  have hpubRootEq : syn.pubRoot s c = r.type :=
    (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c).trans hsig.2.2
  have hRd1_syn : Reads E₁ .all ρ₁ syn.universes bev.universes_nodup .nil (fun _ => none)
      r.type ty₀_syn := by
    have h0 := (bev.reads.1.2.2.1 s c).1
    rw [hpubRootEq] at h0
    simpa [localTeleAxMap] using reads_primMap P b syn bev hlay h0
  have hTy1_syn : E₁[.nil] ⊢ ty₀_syn : .sort pubEv.uTy :=
    (primMap_defeq P b syn bev pubEv.ty_typed).mono (K₂ := .all) (fun _ _ _ => trivial)
  have hConvCtor : E₁[.nil] ⊢
      (ctorHeadSpec E₁ .here s c Level.param (dec.ctorPerm (.inl s) c) (dec.srcFields (.inl s) c)).type ≡
      ty₀_syn typ :=
    blockOf_pubCtor_typeEq P b syn bev hlay s c
  have hcoord : ρ₁.coord r.name = some (.ctor .here s c) := by
    rw [← hsig.1]; exact blockRoles_coord_ctor P b syn bev hlay s c
  have hcoordInd : ρ₁.coord (b.types[s]).sig.name = some (.ind .here s) :=
    blockRoles_coord_former P b syn bev hlay s
  have hMain :
      Reads E₁ .all ρ₁ r.params hnd .nil (fun _ => none) r.type ty₀ ∧
      ProjTeleOK E₁ ρ₁ r.type ty₀ ∧
      (E₁[.nil] ⊢ ty₀ : .sort u) ∧
      (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = r.params.length),
        let lsFun : Param r.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
        ∃ t : Expr _ ℓ 0, ρ₁.denote (.ctor .here s c) ls = some t ∧ (E₁[.nil] ⊢ t : ty₀{lsFun})) ∧
      ((E₁.get .here).block.level = .zero →
        (∀ c' : Fin (ι.nctors s), c' = c) →
        (hi : IsEmpty (Fin (ι.nindices s))) →
        ∀ d, ρ₁.indDecor .here = some d →
          ∃ (hEq : ι.nlevels = r.params.length),
            WrittenCtorTeleT E₁ .here ρ₁ r.type s c hi d (hEq ▸ ty₀)) := by
    have hAux : ∀ (ps : List Name) (hps : ps = syn.universes) (hnd' : ps.Nodup),
        let hlen' : ps.length = syn.universes.length := congrArg List.length hps
        let ty' : Expr (P.ζ.snoc (.inductive ι)) ps.length 0 := hlen'.symm ▸ ty₀_syn
        let u' : Level ps.length := hlen'.symm ▸ pubEv.uTy
        Reads E₁ .all ρ₁ ps hnd' .nil (fun _ => none) r.type ty' ∧
        ProjTeleOK E₁ ρ₁ r.type ty' ∧
        (E₁[.nil] ⊢ ty' : .sort u') ∧
        (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = ps.length),
          let lsFun : Param ps.length → Level ℓ := fun i => ls[i.val]'(by omega)
          ∃ t : Expr _ ℓ 0, ρ₁.denote (.ctor .here s c) ls = some t ∧ (E₁[.nil] ⊢ t : ty'{lsFun})) ∧
        ((E₁.get .here).block.level = .zero →
          (∀ c' : Fin (ι.nctors s), c' = c) →
          (hi : IsEmpty (Fin (ι.nindices s))) →
          ∀ d, ρ₁.indDecor .here = some d →
            ∃ (hEq : ι.nlevels = ps.length),
              WrittenCtorTeleT E₁ .here ρ₁ r.type s c hi d (hEq ▸ ty')) := by
      intro ps hps hnd'
      subst hps
      refine ⟨hRd1_syn, hRd1_syn.projTeleOK, hTy1_syn, ?_, ?_⟩
      · intro ℓ ls hlen
        let lsFun : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; dsimp [ι, blockSig] at this; omega)
        let H := ctorHeadSpec E₁ .here s c lsFun (dec.ctorPerm (.inl s) c)
          ((dec.srcFields (.inl s) c){lsFun})
        refine ⟨H.term, ?_, ?_⟩
        · simp only [Roles.denote, Bind.bind, Option.bind_some, listToFinFun, hlen, ↓reduceDIte, pure]
          rfl
        · have hrfe := blockOf_primary_rowFieldExchange P b syn bev hlay s c
          have ⟨hHtele, hHbody⟩ := ctorHeadSpec_wf_of_rfe hE₁ .here dec s c lsFun hrfe
          have hHty : E₁[.nil] ⊢ H.term : H.type := H.term_hasType hHtele hHbody
          have hTypeInst : H.type =
              (ctorHeadSpec E₁ .here s c Level.param (dec.ctorPerm (.inl s) c)
                (dec.srcFields (.inl s) c)).type{lsFun} := by
            have hInstE : ∀ {m : Nat} (e : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length m),
                e{lsFun} = Expr.instL lsFun e := fun _ => rfl
            unfold H HeadSpec.type ctorHeadSpec
            dsimp only
            rw [Ctx.pi_instL, Ctx.instL_append, Ctx.instL_instL]
            congr 1
            · rw [hInstE]
              dsimp only [Expr.instL]
              congr 1
              funext i
              rw [← hInstE]
              simp only [Ctor.targetIndex, Expr.instL_subst, Expr.instL_param]
              congr 1
              funext v; cases v using Fin.addCases <;>
                simp only [InstLevel.inst_tuple, Fin.append_left, Fin.append_right] <;> rfl
          rw [hTypeInst] at hHty
          exact (hConvCtor.instLevel lsFun).conv hHty
      · intro hlvl0 huniq hi d hd
        have hdEq : d = dec := by
          change some dec = some d at hd; exact (Option.some.inj hd).symm
        subst hdEq
        refine ⟨rfl, ?_⟩
        rw [← hsig.2.2]
        exact blockOf_writtenCtorTeleT P b syn bev hlay ρ₁ s c hi hlvl0 huniq
    exact hAux r.params hpsEq hnd
  refine ⟨.ctor .here s c, hnd, ty₀, u, hcoord, hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hk; rw [hrKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hrKind] at hk; cases hk
  · intro ind np nf hk
    rw [hrKind] at hk; cases hk
    exact ⟨ι, .here, s, c, rfl, hcoordInd, bev.np_eq.symm,
      blockOf_ctor_fields_eq P b syn bev hlay s c, hMain.2.2.2.2⟩
  · intro _ _ _ _ _ _ _ hk; rw [hrKind] at hk; cases hk
  · intro _ _ _ hk; rw [hrKind] at hk; cases hk

/-- Every row of `P.rows ++ rs` satisfies `RowReadsT` in `(E₁, blockRoles)`. -/
theorem blockOf_reads_all (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ r ∈ P.rows ++ rs,
      RowReadsT (P.E.snoc (.inductive (blockOf P b syn bev))) (blockRoles P b syn bev) r := by
  intro r hr
  rcases List.mem_append.mp hr with hrOld | hrNew
  · refine rowReadsT_lift (blockRoles_extends P b syn bev) ?_ (P.denotes.reads r hrOld)
    intro ι₀ η₀ dec₁ hdec₁
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (P.ρ.indDecor η₀) = some dec₁ at hdec₁
    obtain ⟨dec₀, hdec₀, hEq⟩ := Option.map_eq_some_iff.mp hdec₁
    exact ⟨dec₀, hdec₀, hEq.symm⟩
  · rcases blockLayoutPos_classify_row hlay hrNew with ⟨s, hs⟩ | ⟨k, hk, hkr⟩ | ⟨j, hj⟩
    · exact blockOf_former_rowReadsT P b syn bev hlay s hs
    · exact blockOf_ctor_rowReadsT P b syn bev hlay hk hkr
    · exact blockOf_recursor_rowReadsT P b syn bev hlay j hj

/-! ### 3. Structural clauses of `RowsDenote` -/

theorem blockOf_nodup (P : Pred) {flagged : List Name} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) :
    ((P.rows ++ rs).map (·.name)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨P.denotes.nodup, hfresh.1, fun n hnOld n' hnNew heq => ?_⟩
  subst heq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hnNew
  exact (hfresh.2 r hr).2.1 hnOld

theorem blockOf_safe (P : Pred) {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ r ∈ P.rows ++ rs, r.unsafeFlag = false ∧ r.partialFlag = false := by
  intro r hr
  rcases List.mem_append.mp hr with h1 | h2
  · exact P.denotes.safe r h1
  · exact hlay.2.2.2.2.2.2.2.2.1 r h2

private theorem list_lookup_mem_corresp {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp hk
      subst hka; subst h; exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (list_lookup_mem_corresp h)

theorem blockOf_dom (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ n, (∃ rc, (blockRoles P b syn bev).coord n = some rc) ↔ n ∈ (P.rows ++ rs).map (·.name) := by
  intro n
  rw [List.map_append, List.mem_append, blockLayoutPos_rowNames hlay]
  constructor
  · rintro ⟨rc, hrc⟩
    simp only [blockRoles, Roles.snocInd] at hrc
    cases hb : blockBind P b syn bev n with
    | some rc' =>
      rw [hb] at hrc
      have hmem : n ∈ (blockCoords P b syn bev).map Prod.fst := by
        have hm := list_lookup_mem_corresp hb
        exact List.mem_map.mpr ⟨(n, rc'), hm, rfl⟩
      rw [blockCoords_map_fst] at hmem
      exact Or.inr hmem
    | none =>
      simp only [hb, Option.orElse, Option.map_eq_some_iff] at hrc
      obtain ⟨rc₀, hrc₀, _⟩ := hrc
      exact Or.inl ((P.denotes.dom n).mp ⟨rc₀, hrc₀⟩)
  · rintro (hnOld | hnNew)
    · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom n).mpr hnOld
      exact ⟨rc₀.map (.step .refl), (blockRoles_extends P b syn bev).coord_mono n rc₀ hrc₀⟩
    · rw [← blockCoords_map_fst P b syn bev] at hnNew
      obtain ⟨⟨n', rc⟩, hmem, rfl⟩ := List.mem_map.mp hnNew
      exact ⟨rc, blockRoles_coord_of_mem P b syn bev hlay hmem⟩

theorem blockOf_bound (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ (sig : Sig) (η : Head (P.ζ.snoc (.inductive (blockSig P b syn bev))) sig),
      RolesBound (P.E.snoc (.inductive (blockOf P b syn bev))) P.pre.step
        (blockRoles P b syn bev) sig η := by
  intro sig η
  let hext := blockRoles_extends P b syn bev
  cases η with
  | here =>
    have hneSeed :
        (Head.here : Head (P.ζ.snoc (.inductive (blockSig P b syn bev)))
          (.inductive (blockSig P b syn bev))).position ≠
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
          (P.pre.step (entry := .inductive (blockOf P b syn bev))).sigs).position := by
      have hlt : (Head.here.map P.pre.sigs).position < P.ζ.length := head_position_lt _
      have h1 : (Head.here : Head (P.ζ.snoc (.inductive (blockSig P b syn bev)))
          (.inductive (blockSig P b syn bev))).position = P.ζ.length := rfl
      have h2 : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
          (P.pre.step (entry := .inductive (blockOf P b syn bev))).sigs).position =
          (Head.here.map P.pre.sigs).position := rfl
      omega
    simp only [RolesBound, hneSeed, ↓reduceIte]
    refine ⟨⟨blockDecor P b syn bev, blockRoles_indDecor_here P b syn bev⟩,
      fun s => ⟨(b.types[s]).sig.name, blockRoles_coord_former P b syn bev hlay s⟩,
      fun s c => ⟨((b.types[s]).ctors[c]).sig.name, blockRoles_coord_ctor P b syn bev hlay s c⟩,
      fun s => ?_⟩
    cases s with
    | inl s₀ => exact ⟨.str (b.types[s₀]).sig.name "rec", blockRoles_coord_primRec P b syn bev hlay s₀⟩
    | inr a =>
      have h0lt : 0 < b.types.length := List.length_pos_of_ne_nil hlay.1
      exact ⟨.str (b.types[0]'h0lt).sig.name s!"rec_{a.val + 1}",
        blockRoles_coord_auxRec P b syn bev hlay h0lt a⟩
  | there η₀ =>
    have hb₀ := P.denotes.bound sig η₀
    cases sig with
    | const kind nl =>
      obtain ⟨n, hn⟩ := hb₀
      exact ⟨n, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono n (.const kind nl η₀) hn⟩
    | quot =>
      obtain ⟨n, hn⟩ := hb₀
      exact ⟨n, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono n (.quotTy η₀) hn⟩
    | «inductive» ι' =>
      have hpos : (Head.there η₀ : Head (P.ζ.snoc (.inductive (blockSig P b syn bev))) (.inductive ι')).position =
          η₀.position := rfl
      have hseedPos : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
          (P.pre.step (entry := .inductive (blockOf P b syn bev))).sigs).position =
          ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position := rfl
      simp only [RolesBound, hpos, hseedPos] at hb₀ ⊢
      split at hb₀ <;> rename_i hsp
      · simp only [hsp, ↓reduceIte]
        change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (P.ρ.indDecor η₀) = none
        rw [hb₀]; rfl
      · simp only [hsp, ↓reduceIte]
        obtain ⟨⟨d, hd⟩, hInd, hCtor, hRec⟩ := hb₀
        refine ⟨⟨d.map (Env.Prefix.step .refl), hext.indDecor_mono η₀ d hd⟩,
          fun s => let ⟨n, hn⟩ := hInd s; ⟨n, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono n _ hn⟩,
          fun s c => let ⟨n, hn⟩ := hCtor s c; ⟨n, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono n _ hn⟩,
          fun s => let ⟨n, hn⟩ := hRec s; ⟨n, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono n _ hn⟩⟩

theorem blockOf_ctorKind (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ r ∈ P.rows ++ rs, ∀ {ι} (η : Head (P.ζ.snoc (.inductive (blockSig P b syn bev))) (.inductive ι)) s c,
      (blockRoles P b syn bev).coord r.name = some (.ctor η s c) →
      ∃ parent np nf, r.kind = .ctor parent np nf := by
  intro r hr ι η s c hco
  rcases List.mem_append.mp hr with hrOld | hrNew
  · have hnone : blockBind P b syn bev r.name = none := by
      cases hb : blockBind P b syn bev r.name with
      | none => rfl
      | some rc =>
        have hfr := blockBind_fresh P b syn bev r.name (by simp [hb])
        obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom r.name).mpr (List.mem_map_of_mem hrOld)
        rw [hfr] at hrc₀; cases hrc₀
    simp only [blockRoles, Roles.snocInd, hnone, Option.orElse, Option.map_eq_some_iff] at hco
    obtain ⟨rc₀, hrc₀, hmap⟩ := hco
    cases rc₀ <;> simp [RoleCoord.map] at hmap
    rename_i ι₀ η₀ s₀ c₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hmap
    exact P.denotes.ctorKind r hrOld η₀ s₀ c₀ hrc₀
  · rcases blockLayoutPos_classify_row hlay hrNew with ⟨s', hs'⟩ | ⟨k, hk, hkr⟩ | ⟨j, hj⟩
    · obtain ⟨r', hr', hsig, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.1 s'
      rw [hs'] at hr'; cases hr'
      have hco' := blockRoles_coord_former P b syn bev hlay s'
      rw [hsig.1] at hco'; rw [hco'] at hco; cases hco
    · obtain ⟨s', c', _, hk'⟩ := blockLayoutPos_ctorRow_at hlay hk hkr
      exact ⟨_, _, _, hk'⟩
    · have hrec := blockOf_recursor_rowReadsT P b syn bev hlay j hj
      obtain ⟨rc', _, _, _, hco', _, _, _, _, _, _, _, hrecC, _⟩ := hrec
      have hgen : GenRestoreOK P.rows b syn rs :=
        hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, _, pkg, hrestPkg, htoMem, hinst⟩ := hgen
      have hGlen : (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
          (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag).length =
          memberCountT b syn.registry := by simp [GenerateViewsT]
      have hpkgLen : pkg.length = memberCountT b syn.registry := by
        simp only [RestoreViewsT] at hrestPkg
        split at hrestPkg
        · cases hrestPkg; exact hGlen
        · exact (list_mapM_getElem hrestPkg).1.symm.trans hGlen
      have hrestLen : syn.restored.length = memberCountT b syn.registry :=
        (list_mapM_getElem htoMem).1.symm.trans hpkgLen
      obtain ⟨r', hr', _, _, _, _, _, _, rules, hrKind, _⟩ := hinst.2 ⟨j.val, by omega⟩
      rw [hj] at hr'; cases hr'
      obtain ⟨_, _, _, _, _, rfl, _⟩ := hrecC _ _ _ _ _ _ _ hrKind
      rw [hco'] at hco; cases hco

theorem blockOf_quotName (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ r ∈ P.rows ++ rs, ∀ (η : Head (P.ζ.snoc (.inductive (blockSig P b syn bev))) .quot),
      ((blockRoles P b syn bev).coord r.name = some (.quotTy η) → ∃ eqName, r.kind = .quotient .type r.name eqName) ∧
      ((blockRoles P b syn bev).coord r.name = some (.quotMk η) →
        ∃ fam eqName, r.kind = .quotient .ctor fam eqName ∧ (blockRoles P b syn bev).coord fam = some (.quotTy η)) ∧
      ((blockRoles P b syn bev).coord r.name = some (.quotLift η) →
        ∃ fam eqName, r.kind = .quotient .lift fam eqName ∧ (blockRoles P b syn bev).coord fam = some (.quotTy η)) ∧
      ((blockRoles P b syn bev).coord r.name = some (.quotInd η) →
        ∃ fam eqName, r.kind = .quotient .ind fam eqName ∧ (blockRoles P b syn bev).coord fam = some (.quotTy η)) := by
  intro r hr η
  cases η with
  | there η₀ =>
    have hext := blockRoles_extends P b syn bev
    rcases List.mem_append.mp hr with hrOld | hrNew
    · have hnone : blockBind P b syn bev r.name = none := by
        cases hb : blockBind P b syn bev r.name with
        | none => rfl
        | some _ =>
          have hfr := blockBind_fresh P b syn bev r.name (by simp [hb])
          obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom r.name).mpr (List.mem_map_of_mem hrOld)
          rw [hfr] at hrc₀; cases hrc₀
      have hq := P.denotes.quotName r hrOld η₀
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hco
        simp only [blockRoles, Roles.snocInd, hnone, Option.orElse, Option.map_eq_some_iff] at hco
        obtain ⟨rc₀, hrc₀, hmap⟩ := hco
        cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap
        subst hmap; exact hq.1 hrc₀
      · intro hco
        simp only [blockRoles, Roles.snocInd, hnone, Option.orElse, Option.map_eq_some_iff] at hco
        obtain ⟨rc₀, hrc₀, hmap⟩ := hco
        cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap
        subst hmap
        obtain ⟨fam, eqN, hk, hfam⟩ := hq.2.1 hrc₀
        exact ⟨fam, eqN, hk, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono fam _ hfam⟩
      · intro hco
        simp only [blockRoles, Roles.snocInd, hnone, Option.orElse, Option.map_eq_some_iff] at hco
        obtain ⟨rc₀, hrc₀, hmap⟩ := hco
        cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap
        subst hmap
        obtain ⟨fam, eqN, hk, hfam⟩ := hq.2.2.1 hrc₀
        exact ⟨fam, eqN, hk, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono fam _ hfam⟩
      · intro hco
        simp only [blockRoles, Roles.snocInd, hnone, Option.orElse, Option.map_eq_some_iff] at hco
        obtain ⟨rc₀, hrc₀, hmap⟩ := hco
        cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap
        subst hmap
        obtain ⟨fam, eqN, hk, hfam⟩ := hq.2.2.2 hrc₀
        exact ⟨fam, eqN, hk, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hext.coord_mono fam _ hfam⟩
    · have hmemNames : r.name ∈ blockRowNames b syn := by
        rw [← blockLayoutPos_rowNames hlay]; exact List.mem_map_of_mem hrNew
      rw [← blockCoords_map_fst P b syn bev] at hmemNames
      obtain ⟨⟨_, rc⟩, hmem, rfl⟩ := List.mem_map.mp hmemNames
      have hco : (blockRoles P b syn bev).coord r.name = some rc :=
        blockRoles_coord_of_mem P b syn bev hlay hmem
      have hidx : rc.entryIndex = P.ζ.length := by
        have h1 : blockBind P b syn bev r.name = some rc := by
          simp only [blockRoles, Roles.snocInd] at hco
          cases hb : blockBind P b syn bev r.name with
          | some rc' => rw [hb] at hco; cases hco; rfl
          | none =>
            have hfr := bev.names_fresh r.name (by rw [← blockLayoutPos_rowNames hlay]; exact List.mem_map_of_mem hrNew)
            have hcn := coord_none_of_not_mem_rows P hfr
            simp [hb, hcn] at hco
        exact blockBind_here P b syn bev r.name rc h1
      have hlt : η₀.position < P.ζ.length := head_position_lt η₀
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        (rw [hco] at h; cases h; simp [RoleCoord.entryIndex, Head.position] at hidx; omega)

private theorem blockLayoutPos_not_quot {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) {r : Row} (hr : r ∈ rs) (qk : QuotKind) (fam eqN : Name) :
    r.kind ≠ .quotient qk fam eqN := by
  intro hk
  rcases blockLayoutPos_classify_row hlay hr with ⟨s, hs⟩ | ⟨k, hkl, hkr⟩ | ⟨j, hj⟩
  · obtain ⟨r', hr', _, _, _, hrk⟩ := hlay.2.2.2.2.2.2.2.2.2.2.1 s
    rw [hs] at hr'; cases hr'; rw [hrk] at hk; cases hk
  · obtain ⟨_, _, _, hrk⟩ := blockLayoutPos_ctorRow_at hlay hkl hkr
    rw [hrk] at hk; cases hk
  · have hgen : GenRestoreOK rows₀ b syn rs :=
      hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, pkg, hrestPkg, htoMem, hinst⟩ := hgen
    have hGlen : (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag).length =
        memberCountT b syn.registry := by simp [GenerateViewsT]
    have hpkgLen : pkg.length = memberCountT b syn.registry := by
      simp only [RestoreViewsT] at hrestPkg
      split at hrestPkg
      · cases hrestPkg; exact hGlen
      · exact (list_mapM_getElem hrestPkg).1.symm.trans hGlen
    have hrestLen : syn.restored.length = memberCountT b syn.registry :=
      (list_mapM_getElem htoMem).1.symm.trans hpkgLen
    obtain ⟨r', hr', _, _, _, _, _, _, _, hrk, _⟩ := hinst.2 ⟨j.val, by omega⟩
    rw [hj] at hr'; cases hr'; rw [hrk] at hk; cases hk

theorem blockOf_quotOne (P : Pred) {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ r₁ ∈ P.rows ++ rs, ∀ r₂ ∈ P.rows ++ rs, ∀ qk fam eq₁ eq₂,
      r₁.kind = .quotient qk fam eq₁ → r₂.kind = .quotient qk fam eq₂ → r₁.name = r₂.name := by
  intro r₁ hr₁ r₂ hr₂ qk fam eq₁ eq₂ hk₁ hk₂
  rcases List.mem_append.mp hr₁ with h1 | h1
  · rcases List.mem_append.mp hr₂ with h2 | h2
    · exact P.denotes.quotOne r₁ h1 r₂ h2 qk fam eq₁ eq₂ hk₁ hk₂
    · exact absurd hk₂ (blockLayoutPos_not_quot hlay h2 qk fam eq₂)
  · exact absurd hk₁ (blockLayoutPos_not_quot hlay h1 qk fam eq₁)

theorem blockOf_quotEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ r ∈ P.rows ++ rs, ∀ fam eqName
      (ηQ : Head (P.ζ.snoc (.inductive (blockSig P b syn bev))) .quot),
      r.kind = .quotient .type fam eqName →
      (blockRoles P b syn bev).coord r.name = some (.quotTy ηQ) →
      (blockRoles P b syn bev).coord eqName =
        some (.ind ((P.E.snoc (.inductive (blockOf P b syn bev))).get ηQ).eqHead ⟨0, by decide⟩) := by
  intro r hr fam eqName ηQ hk hcoQ
  rcases List.mem_append.mp hr with hrOld | hrNew
  · cases ηQ with
    | there ηQ₀ =>
      have hnone : blockBind P b syn bev r.name = none := by
        cases hb : blockBind P b syn bev r.name with
        | none => rfl
        | some _ =>
          have hfr := blockBind_fresh P b syn bev r.name (by simp [hb])
          obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom r.name).mpr (List.mem_map_of_mem hrOld)
          rw [hfr] at hrc₀; cases hrc₀
      simp only [blockRoles, Roles.snocInd, hnone, Option.orElse, Option.map_eq_some_iff] at hcoQ
      obtain ⟨rcQ₀, hrcQ₀, hmapQ⟩ := hcoQ
      cases rcQ₀ <;> simp [RoleCoord.map, Head.map] at hmapQ
      subst hmapQ
      have hcoEq₀ := P.denotes.quotEq r hrOld fam eqName _ hk hrcQ₀
      have hcoEq₁ := (blockRoles_extends P b syn bev).coord_mono eqName _ hcoEq₀
      simp only [Env.get]
      cases hget : P.E.get _ with
      | quot η' =>
        simp only [hget, Metalean.Entry.eqHead] at hcoEq₁
        simpa [RoleCoord.map, Env.Prefix.sigs, Metalean.Entry.map, Metalean.Entry.eqHead, Head.map] using hcoEq₁
  · exact absurd hk (blockLayoutPos_not_quot hlay hrNew .type fam eqName)

theorem blockOf_propProj (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    PropProjMotiveOKStable (P.E.snoc (.inductive (blockOf P b syn bev))) P.pre.step
      (blockRoles P b syn bev).indDecor := by
  intro ι η dec hdec
  cases η with
  | here =>
    have hdEq : dec = blockDecor P b syn bev := by
      change some (blockDecor P b syn bev) = some dec at hdec
      exact (Option.some.inj hdec).symm
    subst hdEq
    intro ζ₂ E₂ hE₂ pre₂ r hM hseed
    exact blockOf_propProj_here P b syn bev hlay hE₂ pre₂ r hM hseed
  | there η₀ =>
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (P.ρ.indDecor η₀) = some dec at hdec
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hdec
    intro ζ₂ E₂ hE₂ pre₂ r hM hseed
    have hM' : EnvMap P.E E₂ (r.comp (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl).toHeadRen) :=
      hM.comp (envMap_step P.E (.inductive (blockOf P b syn bev)))
    have hseed' : (r.comp (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl).toHeadRen).apply
        (Head.here.map P.pre.sigs) = Head.here.map pre₂.sigs := by
      refine Eq.trans ?_ hseed
      exact congrArg r.apply ((head_map_trans _ _ _).trans
        (congrArg (fun p => Head.map p Head.here) (sigsPrefix_eq _ _)))
    have h0 := P.denotes.propProj η₀ d₀ hd₀ hE₂ pre₂ _ hM' hseed'
    have hmap := decor_map_mapHead (E₂ := E₂)
      (Env.Prefix.step (E₁ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl) r d₀
    exact hmap.symm ▸ h0

theorem blockOf_axioms (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (rs : List Row) :
    ∀ {ℓ : Nat} (η : Head (P.ζ.snoc (.inductive (blockSig P b syn bev))) (.const .axiom ℓ)),
      ∃ r ∈ P.rows ++ rs, r.kind = .axiom ∧
        (blockRoles P b syn bev).coord r.name = some (.const .axiom ℓ η) ∧
        ∃ (hnd : r.params.Nodup) (hlen : r.params.length = ℓ),
          Reads (P.E.snoc (.inductive (blockOf P b syn bev))) .all (blockRoles P b syn bev)
            r.params hnd .nil (fun _ => none) r.type
            (hlen.symm ▸ ((P.E.snoc (.inductive (blockOf P b syn bev))).get η).constType) := by
  intro ℓ η
  cases η with
  | there η₀ =>
    obtain ⟨r, hr, hk, hco, hnd, hlen, hRd⟩ := P.denotes.axioms η₀
    let preStep : P.E.as ⟶ (P.E.snoc (.inductive (blockOf P b syn bev))).as := Env.Prefix.step .refl
    refine ⟨r, List.mem_append_left rs hr, hk,
      by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using (blockRoles_extends P b syn bev).coord_mono r.name _ hco,
      hnd, hlen, ?_⟩
    have hRd' := Reads.map (blockRoles_extends P b syn bev) hRd
    have hct : ∀ {n : Nat} (h : n = ℓ) (e : Expr P.ζ ℓ 0),
        (h.symm ▸ e : Expr P.ζ n 0).map preStep.sigs = (h.symm ▸ (e.map preStep.sigs) : Expr _ n 0) := by
      intro n h e; subst h; rfl
    rw [hct hlen ((P.E.get η₀).constType)] at hRd'
    have hgetMap : ((P.E.snoc (.inductive (blockOf P b syn bev))).get η₀.there).constType =
        (P.E.get η₀).constType.map preStep.sigs := by
      simp only [Env.get]
      cases hget : P.E.get η₀ with
      | «axiom» _ => rfl
    rw [hgetMap]
    exact hRd'

/-! ### 4. Canonical-former normalization, `canonicalEq`, `ReservedRows`, and `block_wf` -/

section CanonFormers

private theorem nil_append_ctx {ζ : Sigs} {ℓ m : Nat} (Γ : Ctx ζ ℓ 0 m) :
    (Ctx.nil : Ctx ζ ℓ 0 0) ++ Γ = Γ := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => exact congrArg (Ctx.snoc · _) ih

private theorem typeEq_to_defeq_sort {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hA : E[Γ] ⊢ A : .sort u) (hAB : E[Γ] ⊢ A ≡ B typ) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  induction hAB using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨v, h⟩ := h
    have huv : u = v := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hA h.left)
    exact huv ▸ h
  | trans _ _ ih₁ ih₂ =>
    have h1 := ih₁ hA
    exact h1.trans (ih₂ h1.right)

private theorem teleWF_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Q : Level ℓ → Prop} {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hΓ₁ : E[Γ₁] ⊢ ok) (hΔ : TeleWF E Q Γ₁ Δ) :
    TeleWF E Q Γ₂ Δ := by
  induction hΔ with
  | nil => exact .nil
  | snoc hΔ' hA ih =>
    obtain ⟨u, hQ, hA⟩ := hA
    have hwf' : E[Γ₁ ++ _] ⊢ ok := (teleWF_mono (fun _ _ => trivial) hΔ').appendCtxWF hΓ₁
    exact .snoc ih ⟨u, hQ, ctxEquiv_toRight (ctxEquiv_append_same_right hEq hwf') hA⟩

private theorem ctxWF_teleTake {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + n)}
    (hwf : E[Γ ++ Δ] ⊢ ok) (k : Nat) (hk : k ≤ n) :
    E[Γ ++ teleTake Δ k hk] ⊢ ok := by
  have hgo : ∀ d, ∀ (k : Nat) (hk : k ≤ n), n - k = d → E[Γ ++ teleTake Δ k hk] ⊢ ok := by
    intro d
    induction d with
    | zero =>
      intro k hk hnk
      have hkn : k = n := by omega
      subst hkn
      simpa only [teleTake_full] using hwf
    | succ d ih =>
      intro k hk hnk
      have hklt : k < n := by omega
      have hnext := ih (k + 1) hklt (by omega)
      rw [teleTake_succ Δ ⟨k, hklt⟩] at hnext
      cases hnext with
      | snoc hprev _ => exact hprev
  exact hgo (n - k) k hk rfl

private theorem ctxWF_pubCtor_Wu {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {s : Fin p} (pc : PubCtorEv fe s)
    (hPwf : fe.pubEnv[fe.paramsUp p] ⊢ ok) :
    ∀ (k : Nat) (hk : k ≤ pc.nf), fe.pubEnv[fe.paramsUp p ++ teleTake pc.Wu k hk] ⊢ ok := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [teleTake_zero]
    exact hPwf
  | succ k ih =>
    intro hk
    rw [teleTake_succ pc.Wu ⟨k, hk⟩]
    exact .snoc (ih (Nat.le_of_succ_le hk)) ⟨pc.uW ⟨k, hk⟩, (pc.ann_conv ⟨k, hk⟩).right⟩

private theorem ctxEquiv_teleTake_append {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a (a + n)}
    (hEq : CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂)) :
    ∀ (k : Nat) (hk : k ≤ n),
      CtxEquiv E (Γ₁ ++ teleTake Δ₁ k hk) (Γ₂ ++ teleTake Δ₂ k hk) := by
  intro k hk
  have hgo : ∀ d, ∀ (k : Nat) (hk : k ≤ n), n - k = d →
      CtxEquiv E (Γ₁ ++ teleTake Δ₁ k hk) (Γ₂ ++ teleTake Δ₂ k hk) := by
    intro d
    induction d with
    | zero =>
      intro k hk hnk
      have hkn : k = n := by omega
      subst hkn
      simpa only [teleTake_full] using hEq
    | succ d ih =>
      intro k hk hnk
      have hklt : k < n := by omega
      have hnext := ih (k + 1) hklt (by omega)
      rw [teleTake_succ Δ₁ ⟨k, hklt⟩, teleTake_succ Δ₂ ⟨k, hklt⟩] at hnext
      cases hnext with
      | snoc hprev _ => exact hprev
  exact hgo (n - k) k hk rfl

private theorem ctxEquiv_teleAt_append {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a (a + n)}
    (hEq : CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂)) (i : Fin n) :
    E[Γ₁ ++ teleTake Δ₁ i.val i.isLt.le] ⊢ teleAt Δ₁ i ≡ teleAt Δ₂ i typ := by
  have hnext := ctxEquiv_teleTake_append hEq (i.val + 1) i.isLt
  rw [teleTake_succ Δ₁ i, teleTake_succ Δ₂ i] at hnext
  cases hnext with
  | snoc _ ht => exact ht

private theorem ctxEquiv_closedTele_cast {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂) :
    CtxEquiv E ((Ctx.nil : Ctx ζ ℓ 0 0) ++ closedTele Γ₁)
      ((Ctx.nil : Ctx ζ ℓ 0 0) ++ closedTele Γ₂) := by
  rw [nil_append_ctx, nil_append_ctx]
  have hcast : ∀ {a b : Nat} (h : a = b) (Δ₁ Δ₂ : Ctx ζ ℓ 0 a),
      CtxEquiv E Δ₁ Δ₂ → CtxEquiv E (Δ₁.castEnd h) (Δ₂.castEnd h) := by
    intro a b h Δ₁ Δ₂ heq; subst h; exact heq
  exact hcast (Nat.zero_add n).symm Γ₁ Γ₂ hEq

/-- Entrywise conversion of closed contexts restricts to any common prefix. -/
theorem ctxEquiv_teleTake_closed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂) (k : Nat) (hk : k ≤ n) :
    CtxEquiv E (teleTake (closedTele Γ₁) k hk) (teleTake (closedTele Γ₂) k hk) := by
  have h := ctxEquiv_teleTake_append (ctxEquiv_closedTele_cast hEq) k hk
  rwa [nil_append_ctx, nil_append_ctx] at h

private theorem ctxEquiv_teleAt_closed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂) (i : Fin n) :
    E[teleTake (closedTele Γ₁) i.val i.isLt.le] ⊢
      teleAt (closedTele Γ₁) i ≡ teleAt (closedTele Γ₂) i typ := by
  have h := ctxEquiv_teleAt_append (ctxEquiv_closedTele_cast hEq) i
  rwa [nil_append_ctx] at h

/-- A `Term` containing no `.proj` nodes. -/
private def Term.ProjFree : Term → Prop
  | .proj _ _ _ => False
  | .app f a => f.ProjFree ∧ a.ProjFree
  | .lam d b | .pi d b => d.ProjFree ∧ b.ProjFree
  | .letE t v b => t.ProjFree ∧ v.ProjFree ∧ b.ProjFree
  | _ => True

/-- On a `.proj`-free tree, `Reads` does not depend on the local telescope `Ξ` at all. -/
private theorem reads_projFree_ctx_indep {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m₁ : Nat} {Ξ₁ : LocalContext ζ ps.length n m₁} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n}
    (hrd : Reads E R ρ ps hnd Ξ₁ φ t e) :
    ∀ {m₂ : Nat} (Ξ₂ : LocalContext ζ ps.length n m₂),
      t.ProjFree → Reads E R ρ ps hnd Ξ₂ φ t e := by
  induction hrd with
  | bound h => intro _ _ _; exact .bound h
  | free h => intro _ _ _; exact .free h
  | sort h => intro _ _ _; exact .sort h
  | const h1 h2 => intro _ _ _; exact .const h1 h2
  | natLit h => intro _ _ _; exact .natLit h
  | strLit h => intro _ _ _; exact .strLit h
  | app _ _ ihf iha =>
    intro _ Ξ₂ ⟨hf, ha⟩; exact .app (ihf Ξ₂ hf) (iha Ξ₂ ha)
  | lam _ _ ihd ihb =>
    intro _ Ξ₂ ⟨hd, hb⟩; exact .lam (ihd Ξ₂ hd) (ihb (Ξ₂.snocVar _) hb)
  | pi _ _ ihd ihb =>
    intro _ Ξ₂ ⟨hd, hb⟩; exact .pi (ihd Ξ₂ hd) (ihb (Ξ₂.snocVar _) hb)
  | letE _ _ _ iht ihv ihb =>
    intro _ Ξ₂ ⟨ht, hv, hb⟩; exact .letE (iht Ξ₂ ht) (ihv Ξ₂ hv) (ihb (Ξ₂.snocLet _ _) hb)
  | proj => intro _ _ hpf; exact False.elim hpf

private theorem certReads_projFree_ctx_indep {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m₁ m₂ : Nat} {Ξ₁ : LocalContext ζ ps.length n m₁} {Ξ₂ : LocalContext ζ ps.length n m₂}
    {φ : Nat → Option (Var n)} {t : Term} {e : Expr ζ ps.length n}
    (hpf : t.ProjFree) (hrd : CertReads E ρ ps hnd Ξ₁ φ t e) :
    CertReads E ρ ps hnd Ξ₂ φ t e :=
  ⟨reads_projFree_ctx_indep hrd.1 Ξ₂ hpf, hrd.2⟩

/-- Projection-freedom of all trees occurring in a `BlockSyn`'s reading predicates. -/
private structure SynProjFree {b : BlockDecl} (syn : BlockSyn b) (priv : Nat → Name) : Prop where
  fields : ∀ j c (g : Fin (syn.fields j c).length), (OpenTerm.close priv ((syn.fields j c)[g]).2).ProjFree
  unannotated : ∀ j c g (hu : g < (syn.unannotated j c).length),
    (OpenTerm.close priv ((syn.unannotated j c)[g]'hu)).ProjFree
  exits : ∀ j c g,
    match syn.exits j c g with
    | .ordinary =>
      (OpenTerm.close priv (OpenTermH.bindRaw false (syn.args j c g) (syn.tails j c g))).ProjFree
    | .recursive _ idx =>
      (∀ (i : Nat) (hi : i < (syn.args j c g).length),
        (OpenTerm.close priv ((syn.args j c g)[i]'hi).2).ProjFree) ∧
      (∀ (i : Nat) (hi : i < idx.length), (OpenTerm.close priv (idx[i]'hi)).ProjFree)
  ret : ∀ j c (i : Nat) (hi : i < ((syn.ret j c).spine.2.drop b.params).length),
    (OpenTerm.close priv (((syn.ret j c).spine.2.drop b.params)[i]'hi)).ProjFree
  pubUnann : ∀ s c doms, openPiDoms (b.params + (syn.pubFields s c).length) (syn.pubRoot s c).toOpen = some doms →
    ∀ g (hg : b.params + g < doms.length) u,
      UnannotatesT syn.unaryGadgets syn.binaryGadgets (doms[b.params + g]'hg) u →
      (OpenTerm.close priv u).ProjFree
  genP : ∀ i (hi : i < syn.genP.length), (GenTerm.close priv (syn.genP[i]'hi).2).ProjFree
  genIdx : ∀ j i (hi : i < (syn.genSorts j).indices.length),
    (GenTerm.close priv ((syn.genSorts j).indices[i]'hi).2).ProjFree
  pubFields : ∀ s c (g : Nat) x dom, (syn.pubFields s c)[g]? = some (x, dom) →
    (OpenTerm.close priv dom).ProjFree

private def exitEv_transportCtx {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r g : Nat}
    {fe₁ fe₂ : FormerEv E₀ ℓ₀ (p + r)}
    (hA : fe₁.A = fe₂.A) (hnp : fe₁.np = fe₂.np) (hnidx : fe₁.nidx = fe₂.nidx)
    {Γ₁ Γ₂ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 (fe₁.np + g)}
    {dom : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe₁.np + g)} {u : Level ℓ₀}
    (hEq : CtxEquiv fe₁.expEnv Γ₁ Γ₂) (hΓ₁ : fe₁.expEnv[Γ₁] ⊢ ok)
    (ex : ExitEv fe₁ Γ₁ dom u) :
    ExitEv fe₂ (hnp ▸ Γ₂) (hnp ▸ dom) u := by
  cases fe₁; cases fe₂; dsimp only at hA hnp hnidx; subst hA; subst hnp; subst hnidx
  cases ex with
  | ordinary O hconv =>
    exact .ordinary O (ctxEquiv_toRight hEq hconv)
  | recursive arity Δ t κ hΔ hconv =>
    exact .recursive arity Δ t κ
      (teleWF_ctxEquiv hEq hΓ₁ hΔ)
      (ctxEquiv_toRight hEq hconv)

private theorem exitRenames_transportCtx {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r g g' : Nat}
    {fe₁ fe₂ : FormerEv E₀ ℓ₀ (p + r)}
    (hA : fe₁.A = fe₂.A) (hnp : fe₁.np = fe₂.np) (hnidx : fe₁.nidx = fe₂.nidx)
    {Γ₁ Γ₂ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 (fe₁.np + g)}
    {Γ₁' Γ₂' : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 (fe₁.np + g')}
    {dom : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe₁.np + g)}
    {dom' : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe₁.np + g')} {u : Level ℓ₀}
    (hEq : CtxEquiv fe₁.expEnv Γ₁ Γ₂) (hΓ₁ : fe₁.expEnv[Γ₁] ⊢ ok)
    (hEq' : CtxEquiv fe₁.expEnv Γ₁' Γ₂') (hΓ₁' : fe₁.expEnv[Γ₁'] ⊢ ok)
    {ρ : Fin (fe₁.np + g) → Fin (fe₁.np + g')}
    {ex : ExitEv fe₁ Γ₁ dom u} {ex' : ExitEv fe₁ Γ₁' dom' u}
    (hren : Leap.SessionTheory.ExitRenames fe₁ ρ ex ex') :
    Leap.SessionTheory.ExitRenames fe₂ (hnp ▸ ρ)
      (exitEv_transportCtx hA hnp hnidx hEq hΓ₁ ex)
      (exitEv_transportCtx hA hnp hnidx hEq' hΓ₁' ex') := by
  cases fe₁; cases fe₂; dsimp only at hA hnp hnidx; subst hA; subst hnp; subst hnidx
  cases ex <;> cases ex' <;> exact hren

/-- A former's type converts to its telescope form over any `CtxEquiv`-equivalent telescope. -/
private theorem formerEv_A_conv_of_ctxEquiv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    (hE : EnvWF E₀) (fe : FormerEv E₀ ℓ₀ k) {params' : Ctx ζ₀ ℓ₀ 0 fe.np} {j : Fin k}
    {indices' : Ctx ζ₀ ℓ₀ fe.np (fe.np + fe.nidx j)}
    (hIEq : CtxEquiv E₀ (fe.params ++ fe.indices j) (params' ++ indices')) :
    E₀[.nil] ⊢ fe.A j ≡ (params' ++ indices').pi (.sort fe.level) : .sort (fe.uA j) := by
  have hPwf0 : E₀[fe.params] ⊢ ok := nil_append_ctx fe.params ▸ fe.params_wf.appendCtxWF .nil
  have hconv := fe.A_conv j
  have hwf : E₀[(Ctx.nil : Ctx ζ₀ ℓ₀ 0 0) ++ (fe.params ++ fe.indices j)] ⊢ ok := by
    rw [nil_append_ctx]
    exact (fe.indices_wf j).appendCtxWF hPwf0
  have hpi : E₀[.nil] ⊢ (fe.params ++ fe.indices j).pi (.sort fe.level) ≡
      (params' ++ indices').pi (.sort fe.level) typ :=
    ctxEquiv_pi_congr (Γ₀ := (Ctx.nil : Ctx ζ₀ ℓ₀ 0 0))
      (by rw [nil_append_ctx, nil_append_ctx]; exact hIEq) hwf
      (.ofDefEq (Defeq.sortDF (E := E₀) (Γ := (Ctx.nil : Ctx ζ₀ ℓ₀ 0 0) ++
        (fe.params ++ fe.indices j)) (l := fe.level)))
  exact hconv.trans (typeEq_to_defeq_sort hE .nil hconv.right hpi)

/-- A constructor's type converts to its telescope form over any `CtxEquiv`-equivalent parameter
telescope. -/
private theorem ctorEv_ty_conv_of_ctxEquiv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    {params' : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 fe.np} (hEnvExp : EnvWF fe.expEnv)
    (hPEqExp : CtxEquiv fe.expEnv (fe.paramsUp (p + r)) params')
    (hwf : fe.expEnv[fe.paramsUp (p + r) ++ ev.Φ] ⊢ ok) :
    fe.expEnv[.nil] ⊢ ev.ty ≡
      (params' ++ ev.Φ).pi ((Leap.SessionTheory.famAxConst ζ₀ ℓ₀ (p + r) j).apps
        (Fin.append (Leap.SessionTheory.paramVars fe.np (Nat.le_add_right _ _)) ev.is)) :
      .sort ev.uTy := by
  have hconv := ev.ty_conv
  have hEqFull : CtxEquiv fe.expEnv (fe.paramsUp (p + r) ++ ev.Φ) (params' ++ ev.Φ) :=
    ctxEquiv_append_same_right hPEqExp hwf
  have hR := (Ctx.pi_isType_inv _ .nil hconv.right).2
  have hpi : fe.expEnv[.nil] ⊢ (fe.paramsUp (p + r) ++ ev.Φ).pi _ ≡ (params' ++ ev.Φ).pi _ typ :=
    ctxEquiv_pi_congr (Γ₀ := (Ctx.nil : Ctx _ ℓ₀ 0 0))
      (by rw [nil_append_ctx, nil_append_ctx]; exact hEqFull)
      (by rw [nil_append_ctx]; exact hwf)
      hR.typeEq
  exact hconv.trans (typeEq_to_defeq_sort hEnvExp .nil hconv.right hpi)

/-- Replace `bev.fe.params` and `bev.fe.indices` with `CtxEquiv`-equivalent canonical telescopes
on a flat, projection-free, empty-support block (such as `Eq`, `Iff`, `Nonempty`), keeping `A`,
`level`, and all constructor payloads identical. -/
private noncomputable def BlockEv.withCanonFormers {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (hreg : syn.registry = [])
    (hpf : SynProjFree syn bev.priv)
    (hsuppNil : ∀ s c, Leap.SessionTheory.Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s →
      ∀ g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf,
        supportFinsT (syn.pubFields s c) g.val = [])
    (params' : Ctx P.ζ syn.universes.length 0 bev.fe.np)
    (hP'_wf : TeleWF P.E (fun _ => True) .nil params')
    (hPEq : CtxEquiv P.E bev.fe.params params')
    (indices' : ∀ j : Fin (b.types.length + syn.registry.length),
      Ctx P.ζ syn.universes.length bev.fe.np (bev.fe.np + bev.fe.nidx j))
    (hI'_wf : ∀ j, TeleWF P.E (fun _ => True) params' (indices' j))
    (hIEq : ∀ j, CtxEquiv P.E (bev.fe.params ++ bev.fe.indices j) (params' ++ indices' j)) :
    BlockEv P b syn :=
  let fe := bev.fe
  have hPwf0 : P.E[fe.params] ⊢ ok := nil_append_ctx fe.params ▸ fe.params_wf.appendCtxWF .nil
  let fe' : FormerEv P.E syn.universes.length (b.types.length + syn.registry.length) := {
    np := fe.np
    params := params'
    nidx := fe.nidx
    indices := indices'
    level := fe.level
    A := fe.A
    uA := fe.uA
    params_wf := hP'_wf
    indices_wf := hI'_wf
    A_typed := fe.A_typed
    A_conv := fun j => formerEv_A_conv_of_ctxEquiv P.wf fe (hIEq j)
  }
  have hPEqPub : CtxEquiv fe.pubEnv (fe.paramsUp b.types.length) (fe'.paramsUp b.types.length) := by
    have hm := ctxEquiv_map (axEnvPrefix P.E (fun s : Fin b.types.length => fe.A (Fin.castAdd syn.registry.length s))
      b.types.length (Nat.le_refl _)) hPEq
    simpa only [axEnvPrefix_sigs] using hm
  have hPEqExp : CtxEquiv fe.expEnv (fe.paramsUp (b.types.length + syn.registry.length))
      (fe'.paramsUp (b.types.length + syn.registry.length)) := by
    have hm := ctxEquiv_map (axEnvPrefix P.E fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)) hPEq
    simpa only [axEnvPrefix_sigs] using hm
  have hEnvPub : EnvWF fe.pubEnv := fe.pubEnv_envWF P.wf
  have hEnvExp : EnvWF fe.expEnv := fe.expEnv_envWF P.wf
  have hPwfPub : fe.pubEnv[fe.paramsUp b.types.length] ⊢ ok := by
    have h1 := hPwf0.map
      (axEnvPrefix P.E (fun s : Fin b.types.length => fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _))
    simpa only [axEnvPrefix_sigs] using h1
  have hPwfExp : fe.expEnv[fe.paramsUp (b.types.length + syn.registry.length)] ⊢ ok := by
    have h1 := hPwf0.map
      (axEnvPrefix P.E fe.A (b.types.length + syn.registry.length) (Nat.le_refl _))
    simpa only [axEnvPrefix_sigs] using h1
  have hCtorWF : ∀ j c, fe.expEnv[fe.paramsUp (b.types.length + syn.registry.length) ++ (bev.ctor j c).Φ] ⊢ ok := by
    intro j c
    have h1 := (Ctx.pi_isType_inv _ .nil (bev.ctor j c).ty_conv.right).1
    rwa [nil_append_ctx] at h1
  let ctor' : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe' j :=
    fun j c =>
      let ev := bev.ctor j c
      { nf := ev.nf
        Φ := ev.Φ
        u := ev.u
        is := ev.is
        ty := ev.ty
        uTy := ev.uTy
        ty_typed := ev.ty_typed
        ty_conv := ctorEv_ty_conv_of_ctxEquiv ev hEnvExp hPEqExp (hCtorWF j c)
        Φw := ev.Φw
        dom_typed := fun g =>
          ctxEquiv_toRight (ctxEquiv_append_same_right hPEqExp (ctxWF_teleTake (hCtorWF j c) g g.isLt.le))
            (ev.dom_typed g)
        ann_conv := fun g =>
          ctxEquiv_toRight (ctxEquiv_append_same_right hPEqExp (ctxWF_teleTake (hCtorWF j c) g g.isLt.le))
            (ev.ann_conv g)
        bound := ev.bound
        exit := fun g =>
          let hΓg := ctxWF_teleTake (hCtorWF j c) g g.isLt.le
          exitEv_transportCtx (fe₁ := fe) (fe₂ := fe') rfl rfl rfl
            (ctxEquiv_append_same_right hPEqExp hΓg) hΓg (ev.exit g) }
  let pubCtor' : (s : Fin b.types.length) → Fin ((b.types[s]).ctors.length) → PubCtorEv fe' s :=
    fun s c =>
      let pc := bev.pubCtor s c
      { nf := pc.nf
        cparams := pc.cparams
        W := pc.W
        isW := pc.isW
        ty := pc.ty
        uTy := pc.uTy
        ty_typed := pc.ty_typed
        ty_shape := pc.ty_shape
        uP := pc.uP
        cparams_conv := fun q => by
          have h1 := pc.cparams_conv q
          have h2 := ctxEquiv_teleAt_closed hPEqPub q
          have hΓq : fe.pubEnv[teleTake (closedTele (fe.paramsUp b.types.length)) q.val q.isLt.le] ⊢ ok := by
            have h0 : fe.pubEnv[(Ctx.nil : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0 0) ++
                closedTele (fe.paramsUp b.types.length)] ⊢ ok := by
              rw [nil_append_ctx]
              have hcast : ∀ {a b : Nat} (h : a = b) (Δ : Ctx _ syn.universes.length 0 a),
                  fe.pubEnv[Δ] ⊢ ok → fe.pubEnv[Δ.castEnd h] ⊢ ok := by
                intro a b h Δ hok; subst h; exact hok
              exact hcast (Nat.zero_add _).symm _ hPwfPub
            simpa only [nil_append_ctx] using ctxWF_teleTake h0 q.val q.isLt.le
          have h3 := typeEq_to_defeq_sort hEnvPub hΓq h1.right h2
          exact ctxEquiv_toRight (ctxEquiv_teleTake_closed hPEqPub q.val q.isLt.le) (h1.trans h3)
        Wu := pc.Wu
        uW := pc.uW
        W_typed := fun g =>
          ctxEquiv_toRight (ctxEquiv_append_same_right hPEqPub (ctxWF_pubCtor_Wu pc hPwfPub g g.isLt.le))
            (pc.W_typed g)
        ann_conv := fun g =>
          ctxEquiv_toRight (ctxEquiv_append_same_right hPEqPub (ctxWF_pubCtor_Wu pc hPwfPub g g.isLt.le))
            (pc.ann_conv g) }
  have hteleOfFn0 : ∀ {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} {Γ : Ctx ζ ℓ 0 a}
      (_ : E[Γ] ⊢ ok) {n : Nat} (_ : n = 0) (f : (i : Fin n) → Expr ζ ℓ (a + i)),
      E[Γ ++ Leap.SessionTheory.teleOfFn n f] ⊢ ok := by
    intro ζ E ℓ a Γ hΓ n hn f; subst hn; exact hΓ
  have hSuppWF_exp : ∀ s c hq g,
      fe.expEnv[fe.paramsUp (b.types.length + syn.registry.length) ++
        Leap.SessionTheory.supportTele fe (bev.support s c hq) (bev.inc s c hq) g] ⊢ ok :=
    fun s c hq g => hteleOfFn0 hPwfExp (by dsimp only; rw [hsuppNil s c hq g]; rfl) _
  have hSuppWF_pub : ∀ s c hq g,
      fe.pubEnv[fe.paramsUp b.types.length ++
        Leap.SessionTheory.supportTeleW fe (bev.support s c hq) (bev.inc s c hq) g] ⊢ ok :=
    fun s c hq g => hteleOfFn0 hPwfPub (by dsimp only; rw [hsuppNil s c hq g]; rfl) _
  { universes_nodup := bev.universes_nodup
    primNames_nodup := bev.primNames_nodup
    priv := bev.priv
    priv_inj := bev.priv_inj
    priv_fresh := bev.priv_fresh
    names_fresh := bev.names_fresh
    fe := fe'
    np_eq := bev.np_eq
    entry := fun a => Fin.elim0 (a.cast (by rw [hreg]; rfl))
    entryDecor := fun a => Fin.elim0 (a.cast (by rw [hreg]; rfl))
    entryDecor_eq := fun a => Fin.elim0 (a.cast (by rw [hreg]; rfl))
    ctor := ctor'
    pubCtor := pubCtor'
    dims_idx := bev.dims_idx
    dims_ctor := bev.dims_ctor
    dims_pub := bev.dims_pub
    dims_prim_ctors := bev.dims_prim_ctors
    dims_aux_ctors := fun a => Fin.elim0 (a.cast (by rw [hreg]; rfl))
    dims_aux_nf := fun a => Fin.elim0 (a.cast (by rw [hreg]; rfl))
    nf_eq := bev.nf_eq
    support := fun s c hq g =>
      { dom := (bev.support s c hq g).dom
        domW := (bev.support s c hq g).domW
        uW := (bev.support s c hq g).uW
        dom_ren := (bev.support s c hq g).dom_ren
        domW_ren := (bev.support s c hq g).domW_ren }
    inc := bev.inc
    inc_eq := bev.inc_eq
    supported := fun s c hq g =>
      let st := bev.supported s c hq g
      let hΓs := hSuppWF_exp s c hq g
      let hΓg := ctxWF_teleTake (hCtorWF (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))
        g g.isLt.le
      { dom_typed := ctxEquiv_toRight (ctxEquiv_append_same_right hPEqExp hΓs) st.dom_typed
        domW_typed := ctxEquiv_toRight (ctxEquiv_append_same_right hPEqPub (hSuppWF_pub s c hq g)) st.domW_typed
        exit := exitEv_transportCtx (fe₁ := fe) (fe₂ := fe') rfl rfl rfl
          (ctxEquiv_append_same_right hPEqExp hΓs) hΓs st.exit
        exit_ren := exitRenames_transportCtx (fe₁ := fe) (fe₂ := fe') rfl rfl rfl
          (ctxEquiv_append_same_right hPEqExp hΓs) hΓs
          (ctxEquiv_append_same_right hPEqExp hΓg) hΓg st.exit_ren }
    reads := by
      refine ⟨bev.reads.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- FieldReadsT
        intro j c g
        have ⟨h1, hu, h2⟩ := bev.reads.2.1 j c g
        exact ⟨certReads_projFree_ctx_indep (hpf.fields j c g) h1,
          hu, certReads_projFree_ctx_indep (hpf.unannotated j c g hu) h2⟩
      · -- ExitReadsT
        intro j c g
        have h := bev.reads.2.2.1 j c g
        have hpfE := hpf.exits j c g
        dsimp only [ctor', exitEv_transportCtx] at h ⊢
        cases hs : syn.exits j c g with
        | ordinary =>
          cases he : (bev.ctor j c).exit ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ with
          | ordinary O hconv =>
            simp only [hs, he] at h hpfE ⊢
            exact certReads_projFree_ctx_indep hpfE h
          | recursive => simp only [hs, he] at h
        | recursive t idx =>
          cases he : (bev.ctor j c).exit ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ with
          | ordinary => simp only [hs, he] at h
          | recursive arity Δ t' κ hΔ hconv =>
            simp only [hs, he] at h hpfE ⊢
            obtain ⟨h1, h2, h3, h4⟩ := h
            exact ⟨h1, h2,
              fun i hi => certReads_projFree_ctx_indep (hpfE.1 i hi) (h3 i hi),
              fun i hi => certReads_projFree_ctx_indep (hpfE.2 i hi) (h4 i hi)⟩
      · -- ReturnReadsT
        intro j c i
        obtain ⟨hi, h⟩ := bev.reads.2.2.2.1 j c i
        exact ⟨hi, certReads_projFree_ctx_indep (hpf.ret j c i hi) h⟩
      · -- PublicReadsT
        intro s c
        obtain ⟨doms, hdoms, hf⟩ := bev.reads.2.2.2.2.1 s c
        have hdoms' : openPiDoms (b.params + (syn.pubFields s c).length) (syn.pubRoot s c).toOpen = some doms := by
          rwa [bev.dims_pub s c] at hdoms
        refine ⟨doms, hdoms, fun g => ?_⟩
        obtain ⟨hg, u, hu, h⟩ := hf g
        exact ⟨hg, u, hu, certReads_projFree_ctx_indep (hpf.pubUnann s c doms hdoms' g hg u hu) h⟩
      · -- EntryReadsT
        intro a; exact Fin.elim0 (a.cast (by rw [hreg]; rfl))
      · -- FormerReadsT
        have ctxEquivInst : ∀ {ℓ₁ ℓ₂ n : Nat} (ls : Param ℓ₁ → Level ℓ₂)
            {Γ Δ : Ctx P.ζ ℓ₁ 0 n}, CtxEquiv P.E Γ Δ → CtxEquiv P.E (Γ{ls}) (Δ{ls}) := by
          intro ℓ₁ ℓ₂ n ls Γ Δ h; induction h with
          | nil => exact .nil
          | snoc _ hty ih => exact .snoc ih (hty.instLevel ls)
        refine ⟨?_, ?_⟩
        · obtain ⟨hP, hf⟩ := bev.reads.2.2.2.2.2.2.1
          refine ⟨hP, fun i hndRec rLs hrLs => ?_⟩
          obtain ⟨D, u, hRd, hconv⟩ := hf i hndRec rLs hrLs
          have hEqTake := ctxEquivInst rLs (ctxEquiv_teleTake_closed hPEq i.val i.isLt.le)
          have hΓi : P.E[(teleTake (closedTele fe.params) i.val i.isLt.le){rLs}] ⊢ ok := by
            have h0 : P.E[(Ctx.nil : Ctx P.ζ syn.universes.length 0 0) ++ closedTele fe.params] ⊢ ok := by
              rw [nil_append_ctx]
              have hcast : ∀ {a b : Nat} (h : a = b) (Δ : Ctx P.ζ syn.universes.length 0 a),
                  P.E[Δ] ⊢ ok → P.E[Δ.castEnd h] ⊢ ok := by
                intro a b h Δ hok; subst h; exact hok
              exact hcast (Nat.zero_add _).symm _ hPwf0
            have h1 : P.E[teleTake (closedTele fe.params) i.val i.isLt.le] ⊢ ok := by
              simpa only [nil_append_ctx] using ctxWF_teleTake h0 i.val i.isLt.le
            exact h1.instLevel rLs
          have hEqAt := typeEq_to_defeq_sort P.wf hΓi hconv.right
            ((ctxEquiv_teleAt_closed hPEq i).instLevel rLs)
          exact ⟨D, u, certReads_projFree_ctx_indep (hpf.genP i (by rw [hP]; exact i.isLt)) hRd,
            ctxEquiv_toRight hEqTake (hconv.trans hEqAt)⟩
        · intro j
          obtain ⟨hI, hf⟩ := bev.reads.2.2.2.2.2.2.2 j
          refine ⟨hI, fun i hndRec rLs hrLs => ?_⟩
          obtain ⟨D, u, hRd, hconv⟩ := hf i hndRec rLs hrLs
          have hEqTake := ctxEquivInst rLs (ctxEquiv_teleTake_append (hIEq j) i.val i.isLt.le)
          have hΓi : P.E[(fe.params ++ teleTake (fe.indices j) i.val i.isLt.le){rLs}] ⊢ ok :=
            (ctxWF_teleTake ((fe.indices_wf j).appendCtxWF hPwf0) i.val i.isLt.le).instLevel rLs
          have hEqAt := typeEq_to_defeq_sort P.wf hΓi hconv.right
            ((ctxEquiv_teleAt_append (hIEq j) i).instLevel rLs)
          exact ⟨D, u, certReads_projFree_ctx_indep (hpf.genIdx j i (by rw [hI]; exact i.isLt)) hRd,
            ctxEquiv_toRight hEqTake (hconv.trans hEqAt)⟩
    restrictedReads := by
      intro s c hq g
      obtain ⟨⟨x1, dom1, h1, hr1⟩, ⟨x2, dom2, h2, hr2⟩⟩ := bev.restrictedReads s c hq g
      have hpf1 : (OpenTerm.close bev.priv dom1).ProjFree := by
        have hlt : g.val < (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length := by
          rw [← bev.dims_ctor]; exact g.isLt
        rw [List.getElem?_eq_getElem hlt] at h1
        have heq : (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))[g.val].2 = dom1 :=
          congrArg Prod.snd (Option.some.inj h1)
        exact heq ▸ hpf.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) ⟨g.val, hlt⟩
      exact ⟨⟨x1, dom1, h1, certReads_projFree_ctx_indep hpf1 hr1⟩,
        ⟨x2, dom2, h2, certReads_projFree_ctx_indep (hpf.pubFields s c g x2 dom2 h2) hr2⟩⟩
    elimination := bev.elimination }

/-! #### Syntax inversion helpers for canonical blocks (`Eq`, `Iff`, `Nonempty`) -/

private theorem exposeStepT_not_simple {rows₀ : List Row} {x y : OpenTerm}
    (hx : x.Simple) (hstep : ExposeStepT rows₀ x y) : False := by
  have hsp : x.spine = (x, []) := by cases x <;> first | rfl | cases hx
  rcases hstep with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ <;>
    (rw [hsp] at h; cases x <;> cases hx <;> cases h)

private theorem openTerm_simple_isWhnfShape {Hd : Type} {x : OpenTermH Hd}
    (hx : x.Simple) : x.isWhnfShape = true := by
  cases x <;> first | rfl | cases hx

private theorem formerOpensT_simple_binders {e : OpenTerm} {bs : List OpenBinderT}
    {z : OpenTerm} (h : FormerOpensT e bs z) (he : e.Simple) :
    ∀ b ∈ bs, b.2.Simple := by
  induction h with
  | done => intro _ hm; cases hm
  | reduce hnw _ _ =>
    rw [openTerm_simple_isWhnfShape he] at hnw; cases hnw
  | @peel A A' B i bs z hA hrest ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · rw [hA he.1]; exact he.1
    · have hsub : (B.substOne (.free i) 0).Simple := by
        unfold OpenTermH.substOne
        refine OpenTermH.simple_mapVars
          (fun d k => if k < d then .bound k else if k = d then (OpenTermH.free (Hd := SessionHead) i).shift d else .bound (k - 1))
          (fun _ x => .free x)
          (fun d k => ?_) (fun _ _ => trivial) 0 he.2
        by_cases h1 : k < d
        · simp [h1, OpenTermH.Simple]
        · by_cases h2 : k = d
          · simp [h2, OpenTermH.shift, OpenTermH.mapVars, OpenTermH.Simple]
          · simp [h1, h2, OpenTermH.Simple]
      exact ih hsub b hmem

private theorem openTerm_simple_toGen_close_projFree (priv : Nat → Name) :
    ∀ {e : OpenTerm}, e.Simple → (GenTerm.close priv e.toGen).ProjFree
  | .bound _, _ | .free _, _ | .sort _, _ => trivial
  | .pi _ _, ⟨hd, hb⟩ =>
    ⟨openTerm_simple_toGen_close_projFree priv hd, openTerm_simple_toGen_close_projFree priv hb⟩
  | .const _ _, h | .app _ _, h | .lam _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .strLit _, h => False.elim h

private abbrev abstractAt {Hd : Type} (x d : Nat) (e : OpenTermH Hd) : OpenTermH Hd :=
  e.mapVars (fun _ i => .bound i) (fun k j => if j = x then .bound k else .free j) d

private theorem abstractAt_closedAt {Hd : Type} (x : Nat) (d : Nat) {e : OpenTermH Hd}
    (hcl : e.ClosedAt d) : (abstractAt x d e).ClosedAt (d + 1) := by
  induction e generalizing d with
  | bound i => exact Nat.lt_succ_of_lt hcl
  | free j =>
    unfold abstractAt OpenTermH.mapVars
    by_cases h : j = x <;> simp [h, OpenTermH.ClosedAt]
  | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf d hcl.1, iha d hcl.2⟩
  | lam _ _ iht ihb => exact ⟨iht d hcl.1, ihb (d + 1) hcl.2⟩
  | pi _ _ iht ihb => exact ⟨iht d hcl.1, ihb (d + 1) hcl.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht d hcl.1, ihv d hcl.2.1, ihb (d + 1) hcl.2.2⟩
  | proj _ _ _ ihs => exact ihs d hcl

private theorem abstractAt_eq_bound_eq {Hd : Type} {x d : Nat} {e : OpenTermH Hd}
    (hcl : e.ClosedAt d) (h : abstractAt x d e = .bound d) : e = .free x := by
  cases e with
  | bound i =>
    simp [abstractAt, OpenTermH.mapVars] at h
    exact absurd h (Nat.ne_of_lt hcl)
  | free j =>
    simp only [abstractAt, OpenTermH.mapVars] at h
    by_cases hj : j = x
    · subst hj; rfl
    · simp [hj] at h
  | _ => cases h

private theorem abstractAt_eq_bound_lt {Hd : Type} {x d k : Nat} {e : OpenTermH Hd}
    (hk : k < d) (h : abstractAt x d e = .bound k) : e = .bound k := by
  cases e with
  | bound i => simpa [abstractAt, OpenTermH.mapVars] using h
  | free j =>
    simp only [abstractAt, OpenTermH.mapVars] at h
    by_cases hj : j = x
    · simp [hj] at h; omega
    · simp [hj] at h
  | _ => cases h

private theorem abstractAt_eq_free {Hd : Type} {x d y : Nat} {e : OpenTermH Hd}
    (h : abstractAt x d e = .free y) : e = .free y := by
  cases e with
  | free j =>
    simp only [abstractAt, OpenTermH.mapVars] at h
    by_cases hj : j = x
    · simp [hj] at h
    · simpa [hj] using h
  | _ => cases h

private theorem abstractAt_eq_pi {Hd : Type} {x d : Nat} {e A B : OpenTermH Hd}
    (h : abstractAt x d e = .pi A B) :
    ∃ A₀ B₀, e = .pi A₀ B₀ ∧ abstractAt x d A₀ = A ∧ abstractAt x (d + 1) B₀ = B := by
  cases e with
  | free j => simp only [abstractAt, OpenTermH.mapVars] at h; split at h <;> cases h
  | pi A₀ B₀ =>
    simp only [abstractAt, OpenTermH.mapVars, OpenTermH.pi.injEq] at h
    exact ⟨A₀, B₀, rfl, h.1, h.2⟩
  | _ => cases h

private theorem abstractAt_eq_app {Hd : Type} {x d : Nat} {e f a : OpenTermH Hd}
    (h : abstractAt x d e = .app f a) :
    ∃ f₀ a₀, e = .app f₀ a₀ ∧ abstractAt x d f₀ = f ∧ abstractAt x d a₀ = a := by
  cases e with
  | free j => simp only [abstractAt, OpenTermH.mapVars] at h; split at h <;> cases h
  | app f₀ a₀ =>
    simp only [abstractAt, OpenTermH.mapVars, OpenTermH.app.injEq] at h
    exact ⟨f₀, a₀, rfl, h.1, h.2⟩
  | _ => cases h

private theorem abstractAt_eq_const {Hd : Type} {x d : Nat} {e : OpenTermH Hd} {hd : Hd} {us : List ULevel}
    (h : abstractAt x d e = .const hd us) : e = .const hd us := by
  cases e with
  | free j => simp only [abstractAt, OpenTermH.mapVars] at h; split at h <;> cases h
  | const hd' us' =>
    simp only [abstractAt, OpenTermH.mapVars] at h; exact h
  | _ => cases h

private theorem unannotatesT_free_inv {u b : List Name} {x : Nat} {z : OpenTerm}
    (h : UnannotatesT u b (.free x) z) : z = .free x := by
  cases h with
  | done => rfl
  | strip hga _ => simp [OpenTerm.gadgetArg, OpenTermH.spine] at hga

private theorem unannotatesT_pi_inv {u b : List Name} {A B z : OpenTerm}
    (h : UnannotatesT u b (.pi A B) z) : z = .pi A B := by
  cases h with
  | done => rfl
  | strip hga _ => simp [OpenTerm.gadgetArg, OpenTermH.spine] at hga

private theorem fieldWalkT_free_inv {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {u b : List Name} {x : Nat} {args : List OpenBinderT} {z : OpenTerm}
    (h : FieldWalkT rows₀ Avoid Indep u b (.free x) args z) :
    args = [] ∧ z = .free x := by
  cases h with
  | done => exact ⟨rfl, rfl⟩
  | expose hstep _ =>
    exact False.elim (exposeStepT_not_simple (show (OpenTermH.free (Hd := SessionHead) x).Simple from trivial) hstep)

private theorem fieldWalkT_pi_free_free_inv {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {u b : List Name} {x y : Nat} {args : List OpenBinderT} {z : OpenTerm}
    (h : FieldWalkT rows₀ Avoid Indep u b (.pi (.free x) (.free y)) args z)
    (hne : ∀ p ∈ args, p.1 ≠ y) :
    OpenTermH.bindRaw false args z = .pi (.free x) (.free y) ∧
    (z = .pi (.free x) (.free y) ∨ z = .free y) := by
  cases h with
  | done => exact ⟨rfl, Or.inl rfl⟩
  | expose hstep _ =>
    exact False.elim (exposeStepT_not_simple
      (show (OpenTermH.pi (Hd := SessionHead) (.free x) (.free y)).Simple from ⟨trivial, trivial⟩) hstep)
  | @peel A A' B i bs z hun _ _ hrest =>
    have hA' : A' = .free x := unannotatesT_free_inv hun
    subst hA'
    have hsub : (OpenTermH.free (Hd := SessionHead) y).substOne (.free i) 0 = .free y := rfl
    rw [hsub] at hrest
    obtain ⟨rfl, rfl⟩ := fieldWalkT_free_inv hrest
    have hiy : i ≠ y := hne (i, .free x) (List.mem_cons_self ..)
    refine ⟨?_, Or.inr rfl⟩
    simp [OpenTermH.bindRaw, OpenTermH.abstractOne, OpenTermH.mapVars, Ne.symm hiy]

private theorem ctorSig_eq_of_flat {ns nn : Nat} {c₁ c₂ : CtorSig ns nn}
    (hnf : c₁.nfields = c₂.nfields) (hr1 : c₁.nrecFields = 0) (hr2 : c₂.nrecFields = 0) :
    c₁ = c₂ := by
  cases c₁; cases c₂
  dsimp only at hnf hr1 hr2
  subst hnf; subst hr1; subst hr2
  congr 1 <;> (funext f; exact Fin.elim0 f)

private theorem indSig_eq_of_flat' {ι₁ ι₂ : IndSig}
    (hnl : ι₁.nlevels = ι₂.nlevels) (hnp : ι₁.nparams = ι₂.nparams)
    (hns : ι₁.nsorts = ι₂.nsorts) (hnn₁ : ι₁.nnested = 0) (hnn₂ : ι₂.nnested = 0)
    (hni : ∀ (s₁ : Fin ι₁.nsorts) (s₂ : Fin ι₂.nsorts), s₁.val = s₂.val → ι₁.nindices s₁ = ι₂.nindices s₂)
    (hnc : ∀ (s₁ : Fin ι₁.nsorts) (s₂ : Fin ι₂.nsorts), s₁.val = s₂.val → ι₁.nctors s₁ = ι₂.nctors s₂)
    (hct : ∀ (s₁ : Fin ι₁.nsorts) (s₂ : Fin ι₂.nsorts) (_ : s₁.val = s₂.val)
             (c₁ : Fin (ι₁.nctors s₁)) (c₂ : Fin (ι₂.nctors s₂)), c₁.val = c₂.val →
             (ι₁.ctors s₁ c₁).nfields = (ι₂.ctors s₂ c₂).nfields ∧
             (ι₁.ctors s₁ c₁).nrecFields = 0 ∧ (ι₂.ctors s₂ c₂).nrecFields = 0) :
    ι₁ = ι₂ := by
  cases ι₁ with
  | mk nl1 np1 ns1 nn1 ni1 nc1 ct1 ani1 anc1 act1 =>
  cases ι₂ with
  | mk nl2 np2 ns2 nn2 ni2 nc2 ct2 ani2 anc2 act2 =>
  dsimp only at hnl hnp hns hnn₁ hnn₂ hni hnc hct
  subst hnl; subst hnp; subst hns; subst hnn₁; subst hnn₂
  have hni' : ni1 = ni2 := funext fun s => hni s s rfl
  have hnc' : nc1 = nc2 := funext fun s => hnc s s rfl
  have hani : ani1 = ani2 := funext fun a => Fin.elim0 a
  have hanc : anc1 = anc2 := funext fun a => Fin.elim0 a
  subst hni'; subst hnc'; subst hani; subst hanc
  congr 1
  · funext s c
    obtain ⟨hnf, hr1, hr2⟩ := hct s s rfl c c rfl
    exact ctorSig_eq_of_flat hnf hr1 hr2
  · funext a; exact Fin.elim0 a

private theorem ctor_eq_of_flat {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts ι.nnested}
    (hrec : cs.nrecFields = 0) {c₁ c₂ : Ctor ζ ι s cs}
    (hord : ∀ f, c₁.ordinary f = c₂.ordinary f)
    (htarg : ∀ i, c₁.targetIndices i = c₂.targetIndices i) : c₁ = c₂ := by
  cases c₁; cases c₂
  dsimp only at hord htarg
  congr 1
  · funext f; exact hord f
  · funext f; exact Fin.elim0 (f.cast hrec)
  · funext i; exact htarg i

private theorem inductive_eq_of_flat_single {ζ : Sigs} {ι : IndSig}
    (hns : ι.nsorts = 1) (hnn : ι.nnested = 0)
    (hnc : ι.nctors ⟨0, by omega⟩ = 1) (hrec : (ι.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).nrecFields = 0)
    {I₁ I₂ : Inductive ζ ι}
    (hp : I₁.params = I₂.params)
    (hi : I₁.indices ⟨0, by omega⟩ = I₂.indices ⟨0, by omega⟩)
    (hl : I₁.level = I₂.level)
    (hord : ∀ f : Fin ((ι.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).nfields),
              (I₁.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).ordinary f =
              (I₂.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).ordinary f)
    (htarg : ∀ idx : Fin (ι.nindices ⟨0, by omega⟩),
               (I₁.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).targetIndices idx =
               (I₂.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).targetIndices idx) :
    I₁ = I₂ := by
  cases I₁ with | mk p1 i1 l1 c1 a1 =>
  cases I₂ with | mk p2 i2 l2 c2 a2 =>
  dsimp only at hp hi hl hord htarg
  subst hp; subst hl
  congr 1
  · funext s
    have hs : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
    subst hs; exact hi
  · funext s c
    have hs : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
    subst hs
    have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.isLt; omega)
    subst hc
    exact ctor_eq_of_flat hrec hord htarg
  · funext a; exact Fin.elim0 (a.cast hnn)

private theorem inductive_heq_of_flat_single {ζ : Sigs} {ι₁ ι₂ : IndSig}
    (hsig : ι₁ = ι₂)
    (hns₁ : ι₁.nsorts = 1) (hnc₁ : ι₁.nctors ⟨0, by omega⟩ = 1)
    (hns₂ : ι₂.nsorts = 1) (hnn₂ : ι₂.nnested = 0)
    (hnc₂ : ι₂.nctors ⟨0, by omega⟩ = 1) (hrec₂ : (ι₂.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).nrecFields = 0)
    {I₁ : Inductive ζ ι₁} {I₂ : Inductive ζ ι₂}
    (hp : HEq I₁.params I₂.params)
    (hi : HEq (I₁.indices ⟨0, by omega⟩) (I₂.indices ⟨0, by omega⟩))
    (hl : HEq I₁.level I₂.level)
    (hord : ∀ (f₁ : Fin ((ι₁.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).nfields))
              (f₂ : Fin ((ι₂.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).nfields)), f₁.val = f₂.val →
              HEq ((I₁.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).ordinary f₁)
                  ((I₂.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).ordinary f₂))
    (htarg : ∀ (i₁ : Fin (ι₁.nindices ⟨0, by omega⟩))
               (i₂ : Fin (ι₂.nindices ⟨0, by omega⟩)), i₁.val = i₂.val →
               HEq ((I₁.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).targetIndices i₁)
                   ((I₂.ctors ⟨0, by omega⟩ ⟨0, by omega⟩).targetIndices i₂)) :
    hsig ▸ I₁ = I₂ := by
  subst hsig
  exact inductive_eq_of_flat_single hns₂ hnn₂ hnc₂ hrec₂ (eq_of_heq hp) (eq_of_heq hi) (eq_of_heq hl)
    (fun f => eq_of_heq (hord f f rfl)) (fun i => eq_of_heq (htarg i i rfl))

private theorem exists_here_of_block_eq_gen {P : Pred} {ι ι₀ : IndSig} (I : Inductive P.ζ ι)
    (ρ : Roles (P.E.snoc (.inductive I)) P.pre.step)
    (B₀ : ∀ {ζ}, Inductive ζ ι₀)
    (hmap : ∀ {ζ₁ ζ₂} (p : ζ₁ ⟶ ζ₂), (@B₀ ζ₁).map p = @B₀ ζ₂)
    (hsig : ι = ι₀) (hblk : hsig ▸ I = @B₀ P.ζ)
    {n : Name} {s : Fin ι.nsorts} (hns : s.val = 0)
    (hco : ρ.coord n = some (.ind .here s)) :
    ∃ η : Head (P.ζ.snoc (.inductive ι)) (.inductive ι₀),
      ρ.coord n = some (.ind η ⟨0, by rw [← hsig, ← hns]; exact s.isLt⟩) ∧
      ((P.E.snoc (.inductive I)).get η).block = @B₀ _ := by
  subst hsig; subst hblk
  have hs0 : s = ⟨0, hns ▸ s.isLt⟩ := Fin.ext hns
  exact ⟨.here, hs0 ▸ hco, hmap _⟩

private theorem exists_here_of_block_eq {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) {ι₀ : IndSig} (B₀ : ∀ {ζ}, Inductive ζ ι₀)
    (hmap : ∀ {ζ₁ ζ₂} (p : ζ₁ ⟶ ζ₂), (@B₀ ζ₁).map p = @B₀ ζ₂)
    (hsig : blockSig P b syn bev = ι₀)
    (hblk : hsig ▸ blockOf P b syn bev = @B₀ P.ζ)
    {n : Name} {s : Fin (blockSig P b syn bev).nsorts} (hns : s.val = 0)
    (hco : (blockRoles P b syn bev).coord n = some (.ind .here s)) :
    ∃ η : Head (P.ζ.snoc (.inductive (blockSig P b syn bev))) (.inductive ι₀),
      (blockRoles P b syn bev).coord n = some (.ind η ⟨0, by rw [← hsig, ← hns]; exact s.isLt⟩) ∧
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get η).block = @B₀ _ :=
  exists_here_of_block_eq_gen (blockOf P b syn bev) (blockRoles P b syn bev) B₀ hmap hsig hblk hns hco

private theorem collapseExpr_var_param {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {j : Fin (memberCountT b syn.registry)} {c : Fin (ctorsOfT syn.outss j.val)}
    {g : Nat} (hg : g ≤ (bev.ctor j c).nf) (v : Var (bev.fe.np + g)) (hv : v.val < bev.fe.np) :
    collapseExpr P (bev.ctor j c) g hg (.var v) = .var ⟨v.val, by omega⟩ := by
  unfold collapseExpr
  exact collapseSubst_param P (bev.ctor j c) g hg ⟨v.val, hv⟩

private theorem collapseExpr_forallE_var_var {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {j : Fin (memberCountT b syn.registry)}
    {c : Fin (ctorsOfT syn.outss j.val)} {g : Nat} (hg : g ≤ (bev.ctor j c).nf)
    (v₁ : Var (bev.fe.np + g)) (v₂ : Var (bev.fe.np + g + 1))
    (hv₁ : v₁.val < bev.fe.np) (hv₂ : v₂.val < bev.fe.np) :
    collapseExpr P (bev.ctor j c) g hg (.forallE (.var v₁) (.var v₂)) =
      .forallE (.var ⟨v₁.val, by omega⟩) (.var ⟨v₂.val, by omega⟩) := by
  unfold collapseExpr
  change Expr.forallE (collapseSubst P (bev.ctor j c) g hg v₁)
      (Subst.lift (collapseSubst P (bev.ctor j c) g hg) v₂) = _
  congr 1
  · exact collapseSubst_param P (bev.ctor j c) g hg ⟨v₁.val, hv₁⟩
  · cases v₂ using Fin.lastCases with
    | last => dsimp at hv₂; omega
    | cast w =>
      dsimp at hv₂
      rw [Subst.lift_castSucc, collapseSubst_param P (bev.ctor j c) g hg ⟨w.val, hv₂⟩]
      simp [Expr.wk, Fin.val_castSucc]
      omega

private theorem ulevel_denotes_param_singleton {u : Name} {lv : Level ([u].length)}
    (h : ULevel.Denotes ([u]) (.param u) lv) : lv = .param ⟨0, by simp⟩ := by
  have hgo : ∀ {l : ULevel}, l = .param u → ULevel.Denotes ([u]) l lv → lv = .param ⟨0, by simp⟩ := by
    intro l hl hd
    cases hd with
    | param i =>
      have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; rfl
    | _ => cases hl
  exact hgo rfl h

private theorem ulevel_denotes_zero {ps : List Name} {lv : Level ps.length}
    (h : ULevel.Denotes ps .zero lv) : lv = .zero := by
  cases h; rfl

private theorem list_len_one_eq {α : Type _} {l : List α} (h : l.length = 1) :
    ∃ a, l = [a] := by
  cases l with
  | nil => cases h
  | cons a t =>
    cases t with
    | nil => exact ⟨a, rfl⟩
    | cons _ _ => cases h

private theorem list_len_two_eq {α : Type _} {l : List α} (h : l.length = 2) :
    ∃ a b, l = [a, b] := by
  cases l with
  | nil => cases h
  | cons a t =>
    cases t with
    | nil => cases h
    | cons b t' =>
      cases t' with
      | nil => exact ⟨a, b, rfl⟩
      | cons _ _ => cases h

/-- Classify a row `r ∈ rs` of `BlockLayoutPos` with its exact `SigEq` and `Kind`. -/
private theorem blockLayoutPos_row_shape {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos rows₀ b syn rs) {r : Row} (hr : r ∈ rs) :
    (∃ (s : Fin b.types.length) (idxL : ULevel),
      SigEq (b.types[s]).sig r ∧
      r.kind = .former b.params (b.types[s]).indices ((b.types[s]).ctors.map (·.sig.name))
        syn.recursive syn.reflexive syn.registry.length (b.types.map (·.sig.name))
        syn.resultLevel idxL) ∨
    (∃ (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length),
      SigEq ((b.types[s]).ctors[c]).sig r ∧
      r.kind = .ctor (b.types[s]).sig.name b.params ((b.types[s]).ctors[c]).fields) ∨
    (∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind) := by
  rcases blockLayoutPos_classify_row hlay hr with ⟨s, hs⟩ | ⟨k, hk, hget⟩ | ⟨j, hj⟩
  · obtain ⟨r', hr', hsig, idxL, _, hkind⟩ := hlay.2.2.2.2.2.2.2.2.2.2.1 s
    rw [hs] at hr'; cases hr'
    exact Or.inl ⟨s, idxL, hsig, hkind⟩
  · obtain ⟨s, c, hsig, hkind⟩ := blockLayoutPos_ctorRow_at hlay hk hget
    exact Or.inr (Or.inl ⟨s, c, hsig, hkind⟩)
  · obtain ⟨_, _, _, _, _, _, _, hinst⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hmemLen, hrestRows⟩ := hinst
    have hjl : j.val < syn.restored.length := by
      have h1 := hlay.2.2.2.2.2.2.2.2.2.1
      have := j.isLt; omega
    obtain ⟨r', hr', _, _, _, _, _, _, rules, hkind, _⟩ := hrestRows ⟨j.val, hjl⟩
    rw [hj] at hr'; cases hr'
    exact Or.inr (Or.inr ⟨_, _, _, _, rules, _, _, hkind⟩)

/-- Canonical `Eq` former inversion over arbitrary `(nl, np, ni)`. -/
private theorem eq_former_canon_aux {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {nl np ni : Nat} (hnl : nl = 1) (hnp : np = 2) (hni : ni = 1)
    {Ps : Ctx ζ nl 0 np} {Is : Ctx ζ nl np (np + ni)} {L uA : Level nl}
    (hconv : E[.nil] ⊢ (hnl.symm ▸ (.forallE (.sort (.param ⟨0, by decide⟩))
      (.forallE (.var ⟨0, by decide⟩) (.forallE (.var ⟨0, by decide⟩) (.sort .zero))) :
      Expr ζ 1 0)) ≡ (Ps ++ Is).pi (.sort L) : .sort uA) :
    let Ps' : Ctx ζ nl 0 np := hnp.symm ▸ (hnl.symm ▸ (@Eq.block ζ).params)
    let Is' : Ctx ζ nl np (np + ni) := hni.symm ▸ (hnp.symm ▸ (hnl.symm ▸ (@Eq.block ζ).indices ⟨0, by decide⟩))
    TeleWF E (fun _ => True) .nil Ps' ∧ TeleWF E (fun _ => True) Ps' Is' ∧
    CtxEquiv E Ps Ps' ∧ CtxEquiv E (Ps ++ Is) (Ps' ++ Is') ∧ L = .zero := by
  subst hnl; subst hnp; subst hni
  have hle : ∀ {a b : Nat}, Ctx ζ 1 a b → a ≤ b := by
    intro a b Δ; induction Δ with | nil => exact le_rfl | snoc _ _ ih => omega
  cases Ps with | snoc Ps1 P1 =>
  cases Ps1 with | snoc Ps0 P0 =>
  cases Ps0 with
  | nil =>
  cases Is with | snoc Is0 I0 =>
  cases Is0 with
  | snoc _ _ => exact absurd (hle ‹_›) (by omega)
  | nil =>
  dsimp only [Ctx.pi] at hconv
  have h0 : E[.nil] ⊢ .forallE (.sort (.param ⟨0, by decide⟩))
      (.forallE (.var ⟨0, by decide⟩) (.forallE (.var ⟨0, by decide⟩) (.sort .zero))) ≡
      .forallE P0 (.forallE P1 (.forallE I0 (.sort L))) typ := .ofDefEq hconv
  have ⟨hP0, hR1⟩ := TypeEq.forallE_inj hE .nil h0
  have hwf1 : E[Ctx.nil.snoc (.sort (.param ⟨0, by decide⟩) : Expr ζ 1 0)] ⊢ ok :=
    .snoc .nil ⟨_, .sortDF⟩
  have ⟨hP1, hR2⟩ := TypeEq.forallE_inj hE hwf1 hR1
  have hwf2 : E[(Eq.block (ζ := ζ)).params] ⊢ ok :=
    TeleWF.appendCtxWF (Eq.wf E).params .nil
  have ⟨hI0, hR3⟩ := TypeEq.forallE_inj hE hwf2 hR2
  have hwf3 : E[(Eq.block (ζ := ζ)).params ++ (Eq.block (ζ := ζ)).indices ⟨0, by decide⟩] ⊢ ok :=
    TeleWF.appendCtxWF ((Eq.wf E).indices ⟨0, by decide⟩) hwf2
  have hLvl : Level.zero = L := TypeEq.sort_inj hE hwf3 hR3
  have hEqP : CtxEquiv E (Eq.block (ζ := ζ)).params ((Ctx.nil.snoc P0).snoc P1) :=
    .snoc (.snoc .nil hP0) hP1
  have hEqPI : CtxEquiv E ((Eq.block (ζ := ζ)).params ++ (Eq.block (ζ := ζ)).indices ⟨0, by decide⟩)
      (((Ctx.nil.snoc P0).snoc P1).snoc I0) := .snoc hEqP hI0
  exact ⟨(Eq.wf E).params, (Eq.wf E).indices ⟨0, by decide⟩,
    ctxEquiv_symm hEqP, ctxEquiv_symm hEqPI, hLvl.symm⟩

/-- Casting a parameter telescope along level-count and length equalities is `HEq` to the original. -/
private theorem ctx_params_cast_heq {ζ : Sigs} {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Γ : Ctx ζ a₂ 0 b₂) : HEq (hb.symm ▸ (ha.symm ▸ Γ) : Ctx ζ a₁ 0 b₁) Γ := by
  subst ha; subst hb; exact HEq.rfl

/-- Casting an index telescope along level-count, parameter-count and index-count equalities is
`HEq` to the original. -/
private theorem ctx_indices_cast_heq {ζ : Sigs} {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} (ha : a₁ = a₂)
    (hb : b₁ = b₂) (hc : c₁ = c₂) (Γ : Ctx ζ a₂ b₂ (b₂ + c₂)) :
    HEq (hc.symm ▸ (hb.symm ▸ (ha.symm ▸ Γ)) : Ctx ζ a₁ b₁ (b₁ + c₁)) Γ := by
  subst ha; subst hb; subst hc; exact HEq.rfl

/-- `Level.zero` at equal level counts. -/
private theorem level_zero_heq {a₁ a₂ : Nat} (ha : a₁ = a₂) :
    HEq (Level.zero : Level a₁) (Level.zero : Level a₂) := by
  subst ha; exact HEq.rfl

/-- A variable at equal level counts and context lengths. -/
private theorem expr_var_heq {ζ : Sigs} {a₁ a₂ n₁ n₂ : Nat} (ha : a₁ = a₂) (hn : n₁ = n₂) (k : Nat)
    (h1 : k < n₁) (h2 : k < n₂) :
    HEq (Expr.var (ζ := ζ) (ℓ := a₁) (n := n₁) ⟨k, h1⟩) (Expr.var (ζ := ζ) (ℓ := a₂) (n := n₂) ⟨k, h2⟩) := by
  subst ha; subst hn; exact HEq.rfl

/-- `openPiDoms k` returns exactly `k` domains. -/
private theorem openPiDoms_length : ∀ (k : Nat) (e : OpenTerm) (ds : List OpenTerm),
    openPiDoms k e = some ds → ds.length = k := by
  intro k; induction k with
  | zero => intro _ _ h; cases h; rfl
  | succ k ih =>
    intro e ds h; cases e <;> simp [openPiDoms] at h
    obtain ⟨ds', h', rfl⟩ := h; simp [ih _ _ h']

/-- Reading `Eq`'s former type `Sort u → α → α → Prop` over the universe list `[u]`. -/
private theorem eq_reads_former_inv {P : Pred} {u : Name} {ps : List Name} {hnd : ps.Nodup}
    (hps : ps = [u]) (hlen : ps.length = 1) {e : Expr P.ζ ps.length 0}
    (hRd : Reads P.E .all P.ρ ps hnd .nil (fun _ => none)
      (.pi (.sort (.param u)) (.pi (.bound 0) (.pi (.bound 1) (.sort .zero)))) e) :
    e = hlen.symm ▸ (.forallE (.sort (.param ⟨0, by decide⟩))
      (.forallE (.var ⟨0, by decide⟩) (.forallE (.var ⟨0, by decide⟩) (.sort .zero))) :
      Expr P.ζ 1 0) := by
  subst hps
  cases hRd with
  | pi h1 h2 =>
    cases h1 with
    | sort hu1 =>
      cases h2 with
      | pi h3 h4 =>
        cases h3 with
        | bound =>
          cases h4 with
          | pi h5 h6 =>
            cases h5 with
            | bound =>
              cases h6 with
              | sort hu0 =>
                have hlu0 := ulevel_denotes_zero hu0
                have hlu1 := ulevel_denotes_param_singleton hu1
                subst hlu0; subst hlu1; rfl

/-- Invert a double `abstractAt` producing `Eq.refl`'s return type `C #1 #0 #0`. -/
private theorem abstractAt_two_eq_refl_ret {Hd : Type} {y0 y1 : Nat} {t : OpenTermH Hd} {hd : Hd}
    {us : List ULevel} (hretCl : t.ClosedAt 0)
    (hretAbs : abstractAt y0 1 (abstractAt y1 0 t) =
      .app (.app (.app (.const hd us) (.bound 1)) (.bound 0)) (.bound 0)) :
    t = .app (.app (.app (.const hd us) (.free y0)) (.free y1)) (.free y1) := by
  have hret1Cl : (abstractAt y1 0 t).ClosedAt 1 := abstractAt_closedAt y1 0 hretCl
  obtain ⟨f2, a2, hret1_eq, hf2, ha2⟩ := abstractAt_eq_app hretAbs
  obtain ⟨f1, a1, hf2_eq, hf1, ha1⟩ := abstractAt_eq_app hf2
  obtain ⟨f0, a0, hf1_eq, hf0, ha0⟩ := abstractAt_eq_app hf1
  have ha2_1 : a2 = .bound 0 := abstractAt_eq_bound_lt (by omega) ha2
  have ha1_1 : a1 = .bound 0 := abstractAt_eq_bound_lt (by omega) ha1
  have ha0_1 : a0 = .free y0 := abstractAt_eq_bound_eq
    (by rw [hret1_eq, hf2_eq, hf1_eq] at hret1Cl; exact hret1Cl.1.1.2) ha0
  have hf0_1 : f0 = .const hd us := abstractAt_eq_const hf0
  have hret0_abs : abstractAt y1 0 t =
      .app (.app (.app (.const hd us) (.free y0)) (.bound 0)) (.bound 0) := by
    rw [hret1_eq, hf2_eq, hf1_eq, hf0_1, ha0_1, ha1_1, ha2_1]
  obtain ⟨g2, b2, hret0_eq, hg2, hb2⟩ := abstractAt_eq_app hret0_abs
  obtain ⟨g1, b1, hg2_eq, hg1, hb1⟩ := abstractAt_eq_app hg2
  obtain ⟨g0, b0, hg1_eq, hg0, hb0⟩ := abstractAt_eq_app hg1
  have hb2_0 : b2 = .free y1 := abstractAt_eq_bound_eq
    (by rw [hret0_eq] at hretCl; exact hretCl.2) hb2
  have hb1_0 : b1 = .free y1 := abstractAt_eq_bound_eq
    (by rw [hret0_eq, hg2_eq] at hretCl; exact hretCl.1.2) hb1
  have hb0_0 : b0 = .free y0 := abstractAt_eq_free hb0
  have hg0_0 : g0 = .const hd us := abstractAt_eq_const hg0
  rw [hret0_eq, hg2_eq, hg1_eq, hg0_0, hb0_0, hb1_0, hb2_0]

/-- The return indices of the single constructor of an `Eq`-shaped block are the second parameter. -/
private theorem eq_ret_spine {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (hbLen : b.types.length = 1) (hreg : syn.registry = [])
    (hmc : memberCountT b syn.registry = 1)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1) (hout0 : ctorsOfT syn.outss 0 = 1)
    (hnp_eq : b.params = 2) {eqName u : Name}
    (hReflType0 : ((b.types[0]'(by omega)).ctors[0]'(by omega)).sig.type =
      .pi (.sort (.param u)) (.pi (.bound 0)
        (.app (.app (.app (.const eqName ([.param u])) (.bound 1)) (.bound 0)) (.bound 0))))
    (hfields0_nil : syn.fields ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩ = [])
    {p0 p1 : OpenBinderT} (hPeq : syn.P = [p0, p1]) :
    (syn.ret ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).spine.2.drop b.params =
      [.free p1.1] := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  have hOp := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩
  have hexp := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩).1 hreg
  have hexp0 : syn.expandedRoot ⟨0, by omega⟩ ⟨0, hc0_out⟩ =
      ((b.types[0]'(by omega)).ctors[0]'(by omega)).sig.type.toOpen := by
    simp [hbLen, hctLen] at hexp; exact hexp.symm
  obtain ⟨hpmap, hrootEq, _, _, _, _, _, hretCl⟩ := hOp
  rw [hexp0, hReflType0, hfields0_nil] at hrootEq
  have hcpLen : (syn.ctorParams ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 2 := by
    have := congrArg List.length hpmap
    rwa [List.length_map, List.length_map, hPeq] at this
  obtain ⟨⟨y0, B0⟩, ⟨y1, B1⟩, hcpEq⟩ := list_len_two_eq hcpLen
  obtain ⟨x0, A0⟩ := p0
  obtain ⟨x1, A1⟩ := p1
  rw [hPeq, hcpEq] at hpmap
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpmap
  rcases hpmap with ⟨rfl, rfl⟩
  rw [hcpEq] at hrootEq
  simp only [OpenTermH.bindRaw, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ↓reduceIte,
    Term.toOpen, OpenTermH.abstractOne, OpenTermH.mapVars, OpenTermH.pi.injEq] at hrootEq
  rw [abstractAt_two_eq_refl_ret hretCl hrootEq.2.2.symm, hnp_eq]
  rfl

/-- Projection-freedom of the syntax of an `Eq`-shaped block: one sort with a simple former and
one field-free constructor whose return indices are a single free variable. -/
private theorem eq_synProjFree {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (priv : Nat → Name)
    (hbLen : b.types.length = 1) (hreg : syn.registry = []) (hmc : memberCountT b syn.registry = 1)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1) (hout0 : ctorsOfT syn.outss 0 = 1)
    (hsimT : (b.types[0]'(by omega)).sig.type.toOpen.Simple)
    (hfields0_nil : syn.fields ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩ = [])
    (hpubFields0_nil : syn.pubFields ⟨0, by omega⟩
      ⟨0, by change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩ = [])
    {x : Nat}
    (hret_eq : (syn.ret ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).spine.2.drop
      b.params = [.free x]) :
    SynProjFree syn priv := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := by omega
  have hj0 : ∀ j : Fin (b.types.length + syn.registry.length), j = ⟨0, by omega⟩ :=
    fun j => Fin.ext (by have := j.isLt; simp [hbLen, hreg] at this; omega)
  have hfields0_len : (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 0 := by
    rw [hfields0_nil]; rfl
  have hsimF : (syn.former ⟨0, by omega⟩).Simple := by
    have hf := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).2.1
    have hcast : (⟨0, by omega⟩ : Fin (memberCountT b syn.registry)) =
        Fin.castAdd syn.registry.length ⟨0, by omega⟩ := Fin.ext rfl
    rw [hcast, hf]
    exact hsimT
  exact {
    fields := fun j c g => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      exact absurd g.isLt (by omega)
    unannotated := fun j c g hu => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      have hunLen := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩).2.2.1
      rw [hfields0_len] at hunLen; omega
    exits := fun j c g => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      exact absurd g.isLt (by omega)
    ret := fun j c i hi => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      generalize hl : List.drop b.params (OpenTermH.spine (syn.ret ⟨0, by omega⟩ ⟨0, hc0_out⟩)).2 = l at hi ⊢
      rw [hret_eq] at hl; subst hl
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; trivial
    pubUnann := fun s c doms hdoms g hg u hu => by
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
      subst hs0
      have hc0 : c = ⟨0, hc0_b⟩ := Fin.ext (by have := c.isLt; change c.val < (b.types[0]'(by omega)).ctors.length at this; change c.val = 0; omega)
      subst hc0
      have hlen := openPiDoms_length _ _ _ hdoms
      rw [hpubFields0_nil] at hlen; simp only [List.length_nil] at hlen; omega
    genP := fun i hi => by
      obtain ⟨_, _, hgsAll, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgs := (hgsAll ⟨0, by omega⟩).2.2.1
      obtain ⟨P', idx', l', _, hP'eq, _, hto⟩ := hgs
      have hP'eq := hP'eq rfl
      have hmem : syn.genP[i] ∈ P'.map OpenBinderT.toGen := by rw [hP'eq]; exact List.getElem_mem hi
      obtain ⟨b0, hb0, hbe⟩ := List.mem_map.mp hmem
      rw [← hbe]
      exact openTerm_simple_toGen_close_projFree priv
        (formerOpensT_simple_binders hto hsimF b0 (List.mem_append_left _ hb0))
    genIdx := fun j i hi => by
      have := hj0 j; subst this
      obtain ⟨_, _, hgsAll, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgs := (hgsAll ⟨0, by omega⟩).2.2.1
      obtain ⟨P', idx', l', _, _, hI'eq, hto⟩ := hgs
      have hmem : (syn.genSorts ⟨0, by omega⟩).indices[i] ∈ idx'.map OpenBinderT.toGen := by
        rw [hI'eq]; exact List.getElem_mem hi
      obtain ⟨b0, hb0, hbe⟩ := List.mem_map.mp hmem
      rw [← hbe]
      exact openTerm_simple_toGen_close_projFree priv
        (formerOpensT_simple_binders hto hsimF b0 (List.mem_append_right _ hb0))
    pubFields := fun s c g x dom hget => by
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
      subst hs0
      have hc0 : c = ⟨0, hc0_b⟩ := Fin.ext (by have := c.isLt; change c.val < (b.types[0]'(by omega)).ctors.length at this; change c.val = 0; omega)
      subst hc0
      rw [hpubFields0_nil] at hget; cases hget
  }

/-- The return index of the single constructor of an `Eq`-shaped block evidence is `#1`. -/
private theorem eq_ctor_is_zero {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (bev : BlockEv P b syn) (hlay : BlockLayoutPos P.rows b syn rs)
    (hbLen : b.types.length = 1) (hmc : memberCountT b syn.registry = 1)
    (hout0 : ctorsOfT syn.outss 0 = 1) (hnp : bev.fe.np = 2) (hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 1)
    (hfields0_nil : syn.fields ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩ = [])
    {p0 p1 : OpenBinderT} (hPeq : syn.P = [p0, p1])
    (hret_eq : (syn.ret ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).spine.2.drop
      b.params = [.free p1.1]) :
    (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).is
        ⟨0, by change 0 < bev.fe.nidx ⟨0, by omega⟩; omega⟩ =
      .var ⟨1, by omega⟩ := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  obtain ⟨hi, hRd⟩ := bev.reads.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩
    ⟨0, by change 0 < bev.fe.nidx ⟨0, by omega⟩; omega⟩
  have hRd1 := hRd.1
  generalize hl : List.drop b.params (OpenTermH.spine (syn.ret ⟨0, by omega⟩ ⟨0, hc0_out⟩)).2 = l at hi hRd1
  rw [hret_eq] at hl; subst hl
  simp only [List.getElem_cons_zero, OpenTerm.close] at hRd1
  generalize he : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).is ⟨0, by change 0 < bev.fe.nidx ⟨0, by omega⟩; omega⟩ = e at hRd1 ⊢
  cases hRd1 with
  | free hmap =>
    have hPnd : (syn.P.map Prod.fst).Nodup := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨x0, A0⟩ := p0
    obtain ⟨x1, A1⟩ := p1
    simp only [hPeq, hfields0_nil] at hmap hPnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.nodup_nil, and_true] at hPnd
    simp only [localMapT, List.map_cons, List.map_nil, List.append_nil, List.idxOf?,
      List.findIdx?_cons, beq_iff_eq, hPnd.1, ↓reduceIte, beq_self_eq_true, Option.map_some] at hmap
    rw [dite_eq_left (by change 1 < bev.fe.np + (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).nf; omega)] at hmap
    cases hmap; rfl

/-- `blockSig = Eq.sig` for an `Eq`-shaped block evidence: one sort with one index and one
field-free constructor over two parameters. -/
private theorem eq_blockSig {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (huLen : syn.universes.length = 1) (hbLen : b.types.length = 1) (hreg : syn.registry = [])
    (hmc : memberCountT b syn.registry = 1)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1) (hout0 : ctorsOfT syn.outss 0 = 1)
    (hnp : bev.fe.np = 2) (hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 1)
    (hnf0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).nf = 0) :
    blockSig P b syn bev = Eq.sig := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  refine indSig_eq_of_flat' huLen hnp hbLen (by simp [hreg]) rfl
    (fun s₁ s₂ _ => by
      have hs1 : s₁ = ⟨0, by omega⟩ := Fin.ext (by have := s₁.isLt; dsimp [blockSig] at this; change s₁.val = 0; omega)
      rw [hs1]
      change bev.fe.nidx (Fin.castAdd syn.registry.length ⟨0, by omega⟩) = 1
      have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
        Fin.ext rfl
      rw [hcast]; exact hnidx0)
    (fun s₁ s₂ _ => by
      have hs1 : s₁ = ⟨0, by omega⟩ := Fin.ext (by have := s₁.isLt; dsimp [blockSig] at this; change s₁.val = 0; omega)
      rw [hs1]; exact hctLen)
    (fun s₁ s₂ _ c₁ c₂ _ => by
      have hs1 : s₁ = ⟨0, by omega⟩ := Fin.ext (by have := s₁.isLt; dsimp [blockSig] at this; change s₁.val = 0; omega)
      have hc1 : c₁.val = 0 := by
        have := c₁.isLt; dsimp [blockSig] at this
        have hEqB : b.types[s₁.val] = b.types[0] := by congr 1; exact congrArg Fin.val hs1
        have : (b.types[s₁.val]).ctors.length = 1 := by rw [hEqB]; exact hctLen
        omega
      have hcast : Fin.castAdd syn.registry.length s₁ = ⟨0, by omega⟩ := Fin.ext (by simp [hs1])
      have hord0 : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields.length = 0 := by
        have := (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields_add_recFields; omega
      have hrec0 : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).recFields.length = 0 := by
        have := (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields_add_recFields; omega
      change (bev.ctor (Fin.castAdd syn.registry.length s₁) (c₁.cast (bev.dims_prim_ctors s₁))).ordFields.length = 0 ∧
        (bev.ctor (Fin.castAdd syn.registry.length s₁) (c₁.cast (bev.dims_prim_ctors s₁))).recFields.length = 0 ∧ 0 = 0
      have hord_c : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
          {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)}
          (hc : c₁.val = c₂.val),
          (bev.ctor j₁ c₁).ordFields.length = (bev.ctor j₂ c₂).ordFields.length ∧
          (bev.ctor j₁ c₁).recFields.length = (bev.ctor j₂ c₂).recFields.length := by
        intro j₁ j₂ hj c₁ c₂ hc; subst hj; have : c₁ = c₂ := Fin.ext hc; subst this; exact ⟨rfl, rfl⟩
      have ⟨h1, h2⟩ := hord_c hcast (c₁ := c₁.cast (bev.dims_prim_ctors s₁)) (c₂ := ⟨0, hc0_out⟩) hc1
      exact ⟨h1.trans hord0, h2.trans hrec0, rfl⟩)

/-- Assemble `blockSig = Eq.sig` and `blockOf = Eq.block` for an `Eq`-shaped block evidence whose
former telescopes, level and constructor return index match `Eq`. -/
private theorem eq_blockOf_canon {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (huLen : syn.universes.length = 1) (hbLen : b.types.length = 1) (hreg : syn.registry = [])
    (hmc : memberCountT b syn.registry = 1)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1) (hout0 : ctorsOfT syn.outss 0 = 1)
    (hnp : bev.fe.np = 2) (hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 1)
    (hnf0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).nf = 0)
    (hP : HEq bev.fe.params (@Eq.block P.ζ).params)
    (hI : HEq (bev.fe.indices ⟨0, by omega⟩) ((@Eq.block P.ζ).indices ⟨0, by decide⟩))
    (hL : bev.fe.level = .zero)
    (his0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).is
        ⟨0, by change 0 < bev.fe.nidx ⟨0, by omega⟩; omega⟩ =
      .var ⟨1, by omega⟩) :
    ∃ hsig : blockSig P b syn bev = Eq.sig, hsig ▸ blockOf P b syn bev = @Eq.block P.ζ := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := by omega
  have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
    Fin.ext rfl
  have hsig := eq_blockSig bev huLen hbLen hreg hmc hctLen hout0 hnp hnidx0 hnf0
  refine ⟨hsig, inductive_heq_of_flat_single hsig hbLen hctLen rfl rfl rfl rfl hP ?_ ?_ ?_ ?_⟩
  · -- indices 0 HEq
    change HEq (bev.fe.indices (Fin.castAdd syn.registry.length ⟨0, by omega⟩))
      ((@Eq.block P.ζ).indices ⟨0, by decide⟩)
    rw [hcast]
    exact hI
  · -- level HEq
    change HEq bev.fe.level (Level.zero : Level 1)
    rw [hL]
    exact level_zero_heq huLen
  · -- ordinary fields (empty: Fin 0)
    intro _ f₂ _; exact Fin.elim0 f₂
  · -- targetIndices 0 = #1
    intro i₁ i₂ hival
    have hi1 : i₁.val = 0 := by
      have := i₂.isLt; change i₂.val < 1 at this; omega
    have htarget : ((blockOf P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, hc0_b⟩).targetIndices i₁ =
        .var ⟨1, by dsimp [blockSig]; omega⟩ := by
      dsimp only [blockOf]
      have his' : (bev.ctor (Fin.castAdd syn.registry.length ⟨0, by omega⟩)
          ((⟨0, hc0_b⟩ : Fin (b.types[0]'(by omega)).ctors.length).cast
            (bev.dims_prim_ctors ⟨0, by omega⟩))).is i₁ =
          .var ⟨1, by omega⟩ := by
        have hpair : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
            {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)}
            (hc : c₁.val = c₂.val) {k₁ : Fin (bev.fe.nidx j₁)} {k₂ : Fin (bev.fe.nidx j₂)}
            (hk : k₁.val = k₂.val),
            HEq ((bev.ctor j₁ c₁).is k₁) ((bev.ctor j₂ c₂).is k₂) := by
          intro j₁ j₂ hj c₁ c₂ hc k₁ k₂ hk; subst hj
          have : c₁ = c₂ := Fin.ext hc; subst this
          have : k₁ = k₂ := Fin.ext hk; subst this; exact HEq.rfl
        have h1 := eq_of_heq (hpair hcast (c₂ := ⟨0, hc0_out⟩) (by rfl)
          (k₂ := ⟨0, by change 0 < bev.fe.nidx ⟨0, by omega⟩; omega⟩) hi1)
        exact h1.trans his0
      rw [his', collapseExpr_var_param le_rfl _ (by change 1 < bev.fe.np; omega)]
      rfl
    rw [htarget]
    have hnf_eq0 : ((blockSig P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, hc0_b⟩).nfields = 0 := by
      have hord_c : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
          {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)}
          (hc : c₁.val = c₂.val),
          (bev.ctor j₁ c₁).ordFields.length = (bev.ctor j₂ c₂).ordFields.length := by
        intro j₁ j₂ hj c₁ c₂ hc; subst hj; have : c₁ = c₂ := Fin.ext hc; subst this; rfl
      have h1 := hord_c hcast (c₂ := ⟨0, hc0_out⟩) (by rfl : ((⟨0, hc0_b⟩ : Fin (b.types[0]'(by omega)).ctors.length).cast
        (bev.dims_prim_ctors ⟨0, by omega⟩)).val = 0)
      have h2 := (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields_add_recFields
      change (bev.ctor (Fin.castAdd syn.registry.length ⟨0, by omega⟩) _).ordFields.length = 0
      omega
    exact expr_var_heq huLen (by change bev.fe.np + _ = 2 + 0; omega) 1 _ _

/-- Canonicalization for any canonical `Eq`-shaped block installed in `rs`. -/
theorem eq_block_canon {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {eqName : Name} (heq : HasCanonicalEqAt eqName rs) :
    ∃ bev' : BlockEv P b syn,
      ∃ hsig : blockSig P b syn bev' = Eq.sig,
        hsig ▸ blockOf P b syn bev' = @Eq.block P.ζ := by
  obtain ⟨rEq, rRefl, hrEq, hrRefl, hEqNm, hEqPLen, ⟨recF, reflF, resF, idxF, hEqK⟩,
    hReflPLen, hReflK, hEqTy, hReflTy⟩ := heq
  -- Classify `rEq` and `rRefl` inside `rs`.
  have hclEq := blockLayoutPos_row_shape hlay hrEq
  rcases hclEq with ⟨sEq, idxL, hEqSig, hEqK2⟩ | ⟨_, _, _, hK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
  · rw [hEqK] at hEqK2
    injection hEqK2 with hnp_eq hni_eq hctors_eq _ _ hreg0 hall_eq _ _
    have hbLen : b.types.length = 1 := by
      have := congrArg List.length hall_eq.symm; simpa using this
    have hreg : syn.registry = [] := List.eq_nil_of_length_eq_zero hreg0.symm
    have hsEq0 : sEq = ⟨0, by omega⟩ := Fin.ext (by have := sEq.isLt; omega)
    rw [hsEq0] at hEqSig hni_eq hctors_eq
    have hctLen : (b.types[0]'(by omega)).ctors.length = 1 := by
      have := congrArg List.length hctors_eq.symm; simpa using this
    have huLen : syn.universes.length = 1 := by
      have h1 := (hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.1
      have h2 : (b.types[0]'(by omega)).sig.params = rEq.params := hEqSig.2.1
      rw [← h1, h2]; exact hEqPLen
    obtain ⟨u, huEq⟩ := list_len_one_eq huLen
    have hEqType0 : (b.types[0]'(by omega)).sig.type =
        .pi (.sort (.param u)) (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) := by
      have h1 := (hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.1
      have h2 : (b.types[0]'(by omega)).sig.params = rEq.params := hEqSig.2.1
      have h3 : (b.types[0]'(by omega)).sig.type = rEq.type := hEqSig.2.2
      rw [h3, hEqTy, ← h2, h1, huEq]
      rfl
    -- Classify `rRefl`: must be ctor `(0, 0)`.
    have hclRefl := blockLayoutPos_row_shape hlay hrRefl
    have hReflType0 : ((b.types[0]'(by omega)).ctors[0]'(by omega)).sig.type =
        .pi (.sort (.param u)) (.pi (.bound 0)
          (.app (.app (.app (.const eqName ([.param u])) (.bound 1)) (.bound 0)) (.bound 0))) := by
      rcases hclRefl with ⟨_, _, _, hK⟩ | ⟨sR, cR, hRSig, hRK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
      · rw [hReflK] at hK; cases hK
      · have hsR0 : sR = ⟨0, by omega⟩ := Fin.ext (by have := sR.isLt; omega)
        subst hsR0
        have hcR0 : cR = ⟨0, by change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩ :=
          Fin.ext (by have := cR.isLt; change cR.val < (b.types[0]'(by omega)).ctors.length at this; omega)
        subst hcR0
        have h1 := ((hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.2 _
          (List.getElem_mem (by omega : 0 < (b.types[0]'(by omega)).ctors.length))).2
        have h2 : ((b.types[0]'(by omega)).ctors[0]'(by omega)).sig.params = rRefl.params := hRSig.2.1
        have h3 : ((b.types[0]'(by omega)).ctors[0]'(by omega)).sig.type = rRefl.type := hRSig.2.2
        rw [h3, hReflTy, ← h2, h1, huEq]
        rfl
      · rw [hReflK] at hK; cases hK
    have hReflFields0 : ((b.types[0]'(by omega)).ctors[0]'(by omega)).fields = 0 := by
      rcases hclRefl with ⟨_, _, _, hK⟩ | ⟨sR, cR, _, hRK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
      · rw [hReflK] at hK; cases hK
      · have hsR0 : sR = ⟨0, by omega⟩ := Fin.ext (by have := sR.isLt; omega)
        subst hsR0
        have hcR0 : cR = ⟨0, by change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩ :=
          Fin.ext (by have := cR.isLt; change cR.val < (b.types[0]'(by omega)).ctors.length at this; omega)
        subst hcR0
        rw [hReflK] at hRK; injection hRK with _ _ hf; exact hf.symm
      · rw [hReflK] at hK; cases hK
    -- Dimensions of `bev.fe` and `bev.ctor`.
    have hnp : bev.fe.np = 2 := by rw [bev.np_eq, ← hnp_eq]
    have hmc : memberCountT b syn.registry = 1 := by simp [memberCountT, hbLen, hreg]
    have hj0 : ∀ j : Fin (b.types.length + syn.registry.length), j = ⟨0, by omega⟩ :=
      fun j => Fin.ext (by have := j.isLt; simp [hbLen, hreg] at this; omega)
    have hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 1 := by
      rw [bev.dims_idx]
      have h1 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
      simpa [hni_eq] using h1
    have hout0 : ctorsOfT syn.outss 0 = 1 := by
      rw [← bev.dims_prim_ctors ⟨0, by omega⟩]; exact hctLen
    have hnf_c : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
        {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)}
        (hc : c₁.val = c₂.val), (bev.ctor j₁ c₁).nf = (bev.ctor j₂ c₂).nf := by
      intro j₁ j₂ hj c₁ c₂ hc; subst hj; cases Fin.ext hc; rfl
    have hnf0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).nf = 0 := by
      have h1 := bev.nf_eq ⟨0, by omega⟩ ⟨0, by change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩
      have h2 := bev.dims_pub ⟨0, by omega⟩ ⟨0, by change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩
      have h3 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩
        ⟨0, by change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩).2.2.1
      have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
        Fin.ext rfl
      have h1' : (bev.pubCtor ⟨0, by omega⟩ ⟨0, by change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩).nf =
          (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).nf :=
        h1.trans (hnf_c hcast rfl)
      change ((b.types[0]'(by omega)).ctors[0]'(by omega)).fields = _ at h3
      omega
    -- Invert `bev.fe.A 0` from `RootReadsT` + `hEqType0`, then get `CtxEquiv` to `Eq.block.{params, indices}` and `fe.level = .zero`.
    have hformer0 : OpenTerm.close bev.priv (syn.former ⟨0, by omega⟩) =
        .pi (.sort (.param u)) (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) := by
      have hf := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).2.1
      have hcast : (⟨0, by omega⟩ : Fin (memberCountT b syn.registry)) =
          Fin.castAdd syn.registry.length ⟨0, by omega⟩ := Fin.ext rfl
      rw [hcast, hf, OpenTerm.close_toOpen]
      exact hEqType0
    have hA0_rd := (bev.reads.1.1 ⟨0, by omega⟩).1
    rw [hformer0] at hA0_rd
    have hA0_eq : bev.fe.A ⟨0, by omega⟩ =
        (huLen.symm ▸ (.forallE (.sort (.param ⟨0, by decide⟩))
          (.forallE (.var ⟨0, by decide⟩) (.forallE (.var ⟨0, by decide⟩) (.sort .zero))) :
          Expr P.ζ 1 0)) :=
      eq_reads_former_inv huEq huLen hA0_rd
    -- Build canonical `params'` and `indices'` matching `Eq.block`.
    let params' : Ctx P.ζ syn.universes.length 0 bev.fe.np :=
      hnp.symm ▸ (huLen.symm ▸ (@Eq.block P.ζ).params)
    let indices' : ∀ j : Fin (b.types.length + syn.registry.length),
        Ctx P.ζ syn.universes.length bev.fe.np (bev.fe.np + bev.fe.nidx j) := fun j =>
      have hj := hj0 j
      have hni_j : bev.fe.nidx j = 1 := hj ▸ hnidx0
      hni_j.symm ▸ (hnp.symm ▸ (huLen.symm ▸ (@Eq.block P.ζ).indices ⟨0, by decide⟩))
    have hconv0 := bev.fe.A_conv ⟨0, by omega⟩
    rw [hA0_eq] at hconv0
    have ⟨hP'_wf, hI'_wf0, hPEq, hIEq0, hLvl0⟩ :=
      eq_former_canon_aux P.wf huLen hnp hnidx0 hconv0
    have hI'_wf : ∀ j, TeleWF P.E (fun _ => True) params' (indices' j) := by
      intro j; rw [hj0 j]; exact hI'_wf0
    have hIEq : ∀ j, CtxEquiv P.E (bev.fe.params ++ bev.fe.indices j) (params' ++ indices' j) := by
      intro j; rw [hj0 j]; exact hIEq0
    -- Prove `SynProjFree syn bev.priv` for `Eq`.
    have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
    have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := hctLen ▸ Nat.zero_lt_one
    have hfields0_nil : syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩ = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← bev.dims_ctor]; exact hnf0)
    have hpubFields0_nil : syn.pubFields ⟨0, by omega⟩ ⟨0, hc0_b⟩ = [] := by
      have h1 := bev.nf_eq ⟨0, by omega⟩ ⟨0, hc0_b⟩
      have h2 := bev.dims_pub ⟨0, by omega⟩ ⟨0, hc0_b⟩
      have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
        Fin.ext rfl
      have h1' : (bev.pubCtor ⟨0, by omega⟩ ⟨0, hc0_b⟩).nf = (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).nf :=
        h1.trans (hnf_c hcast rfl)
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hPlen : syn.P.length = 2 := by
      rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hnp_eq]
    obtain ⟨p0, p1, hPeq⟩ := list_len_two_eq hPlen
    have hret_eq := eq_ret_spine hlay hbLen hreg hmc hctLen hout0 hnp_eq.symm hReflType0 hfields0_nil hPeq
    have hpf : SynProjFree syn bev.priv :=
      eq_synProjFree hlay bev.priv hbLen hreg hmc hctLen hout0
        (by rw [hEqType0]; exact ⟨trivial, trivial, trivial, trivial⟩) hfields0_nil hpubFields0_nil hret_eq
    have hsuppNil : ∀ s c, Leap.SessionTheory.Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s →
        ∀ g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf,
          supportFinsT (syn.pubFields s c) g.val = [] := by
      intro s c hq
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
      subst hs0
      have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
        Fin.ext rfl
      have := hq.2.2; rw [hcast, hnidx0] at this; omega
    let bev' := bev.withCanonFormers hreg hpf hsuppNil params' hP'_wf hPEq indices' hI'_wf hIEq
    have hI : HEq (bev'.fe.indices ⟨0, by omega⟩) ((@Eq.block P.ζ).indices ⟨0, by decide⟩) := by
      change HEq (indices' ⟨0, by omega⟩) ((@Eq.block P.ζ).indices ⟨0, by decide⟩)
      dsimp only [indices']
      exact ctx_indices_cast_heq huLen hnp hnidx0 ((@Eq.block P.ζ).indices ⟨0, by decide⟩)
    exact ⟨bev', eq_blockOf_canon bev' huLen hbLen hreg hmc hctLen hout0 hnp hnidx0 hnf0
      (ctx_params_cast_heq huLen hnp (@Eq.block P.ζ).params) hI hLvl0
      (eq_ctor_is_zero bev' hlay hbLen hmc hout0 hnp hnidx0 hfields0_nil hPeq hret_eq)⟩
  · rw [hEqK] at hK; cases hK
  · rw [hEqK] at hK; cases hK

/-- Helper: `Field` HEq when types are HEq and both are typed in `E` at their respective levels
over the same well-formed context (using `Defeq.uniqTy` + `TypeEq.sort_inj`). -/
private theorem field_heq_of_typed {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ι₁ ι₂ : IndSig} {n₁ n₂ : Nat} (hι : ι₁ = ι₂) (hn : n₁ = n₂)
    {Γ : Ctx ζ ι₂.nlevels 0 (ι₂.nparams + n₂)} (hΓ : E[Γ] ⊢ ok)
    {f₁ : Field ζ ι₁ n₁} {f₂ : Field ζ ι₂ n₂}
    (hty : HEq f₁.type f₂.type)
    (ht₁ : E[Γ] ⊢ (hn ▸ (hι ▸ f₁.type) : Expr ζ ι₂.nlevels (ι₂.nparams + n₂)) : .sort (hι ▸ f₁.level))
    (ht₂ : E[Γ] ⊢ f₂.type : .sort f₂.level) :
    HEq f₁ f₂ := by
  subst hι; subst hn
  have hteq : f₁.type = f₂.type := eq_of_heq hty
  cases f₁; cases f₂; dsimp only at hteq ht₁ ht₂; subst hteq
  have hu := Defeq.uniqTy hE hΓ ht₁ ht₂
  have hl : _ = _ := TypeEq.sort_inj hE hΓ hu
  subst hl; exact HEq.rfl

/-- Canonical `Iff` former inversion over arbitrary `(nl, np, ni)`. -/
private theorem iff_former_canon_aux {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {nl np ni : Nat} (hnl : nl = 0) (hnp : np = 2) (hni : ni = 0)
    {Ps : Ctx ζ nl 0 np} {Is : Ctx ζ nl np (np + ni)} {L uA : Level nl}
    (hconv : E[.nil] ⊢ (hnl.symm ▸ (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)) :
      Expr ζ 0 0)) ≡ (Ps ++ Is).pi (.sort L) : .sort uA) :
    let Ps' : Ctx ζ nl 0 np := hnp.symm ▸ (hnl.symm ▸ (@Iff.block ζ).params)
    let Is' : Ctx ζ nl np (np + ni) := hni.symm ▸ (hnp.symm ▸ (hnl.symm ▸ (@Iff.block ζ).indices ⟨0, by decide⟩))
    TeleWF E (fun _ => True) .nil Ps' ∧ TeleWF E (fun _ => True) Ps' Is' ∧
    CtxEquiv E Ps Ps' ∧ CtxEquiv E (Ps ++ Is) (Ps' ++ Is') ∧ L = .zero := by
  subst hnl; subst hnp; subst hni
  have hle : ∀ {a b : Nat}, Ctx ζ 0 a b → a ≤ b := by
    intro a b Δ; induction Δ with | nil => exact le_rfl | snoc _ _ ih => omega
  cases Ps with | snoc Ps1 P1 =>
  cases Ps1 with | snoc Ps0 P0 =>
  cases Ps0 with
  | nil =>
  cases Is with
  | snoc _ _ => exact absurd (hle ‹_›) (by omega)
  | nil =>
  dsimp only [Ctx.pi] at hconv
  have h0 : E[.nil] ⊢ .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)) ≡
      .forallE P0 (.forallE P1 (.sort L)) typ := .ofDefEq hconv
  have ⟨hP0, hR1⟩ := TypeEq.forallE_inj hE .nil h0
  have hwf1 : E[Ctx.nil.snoc (.sort .zero : Expr ζ 0 0)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have ⟨hP1, hR2⟩ := TypeEq.forallE_inj hE hwf1 hR1
  have hwf2 : E[(Iff.block (ζ := ζ)).params] ⊢ ok := TeleWF.appendCtxWF (Iff.wf E).params .nil
  have hLvl : Level.zero = L := TypeEq.sort_inj hE hwf2 hR2
  have hEqP : CtxEquiv E (Iff.block (ζ := ζ)).params ((Ctx.nil.snoc P0).snoc P1) :=
    .snoc (.snoc .nil hP0) hP1
  exact ⟨(Iff.wf E).params, (Iff.wf E).indices ⟨0, by decide⟩,
    ctxEquiv_symm hEqP, ctxEquiv_symm hEqP, hLvl.symm⟩

/-- Invert `bindRaw` on `Iff.intro`'s canonical type: extracts the two fields `.pi (.free x0) (.free x1)`
and `.pi (.free x1) (.free x0)`. -/
private theorem iff_open_fields_inv {P params fields : List OpenBinderT} {ret : OpenTerm}
    (hPlen : P.length = 2) (hflen : fields.length = 2)
    (hpmap : params.map Prod.fst = P.map Prod.fst)
    (hrootEq : (.pi (.sort .zero) (.pi (.sort .zero)
        (.pi (.pi (.bound 1) (.bound 1))
          (.pi (.pi (.bound 1) (.bound 3))
            (.app (.app (.const (.name `Iff) List.nil) (.bound 3)) (.bound 2)))))) =
      OpenTermH.bindRaw false params (OpenTermH.bindRaw false fields ret))
    (hfCl : ∀ f ∈ fields, f.2.ClosedAt 0) :
    ∃ x0 x1 f0 f1,
      P.map Prod.fst = [x0, x1] ∧
      fields = [(f0, .pi (.free x0) (.free x1)), (f1, .pi (.free x1) (.free x0))] := by
  obtain ⟨⟨x0, A0⟩, ⟨x1, A1⟩, hPeq⟩ := list_len_two_eq hPlen
  have hcpLen : params.length = 2 := by
    have := congrArg List.length hpmap; simpa [hPlen] using this
  obtain ⟨⟨y0, B0⟩, ⟨y1, B1⟩, hcpEq⟩ := list_len_two_eq hcpLen
  obtain ⟨⟨f0, D0⟩, ⟨f1, D1⟩, hfeq⟩ := list_len_two_eq hflen
  rw [hPeq, hcpEq] at hpmap
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpmap
  rcases hpmap with ⟨rfl, rfl⟩
  rw [hcpEq, hfeq] at hrootEq
  simp only [OpenTermH.bindRaw, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ↓reduceIte,
    OpenTermH.abstractOne, OpenTermH.mapVars, OpenTermH.pi.injEq] at hrootEq
  have hD0Cl : D0.ClosedAt 0 := hfCl (f0, D0) (by rw [hfeq]; exact List.mem_cons_self ..)
  have hD1Cl : D1.ClosedAt 0 := hfCl (f1, D1) (by rw [hfeq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  -- Invert `D0`: `abstractAt y0 1 (abstractAt y1 0 D0) = .pi (.bound 1) (.bound 1)`.
  have hD0_abs : abstractAt y0 1 (abstractAt y1 0 D0) = .pi (.bound 1) (.bound 1) := hrootEq.2.2.1.symm
  have hD0_1Cl : (abstractAt y1 0 D0).ClosedAt 1 := abstractAt_closedAt y1 0 hD0Cl
  obtain ⟨d0a, d0b, hD0_1, hd0a, hd0b⟩ := abstractAt_eq_pi hD0_abs
  have hd0a_1 : d0a = .free y0 := abstractAt_eq_bound_eq (by rw [hD0_1] at hD0_1Cl; exact hD0_1Cl.1) hd0a
  have hd0b_1 : d0b = .bound 1 := abstractAt_eq_bound_lt (by omega) hd0b
  have hD0_0abs : abstractAt y1 0 D0 = .pi (.free y0) (.bound 1) := by rw [hD0_1, hd0a_1, hd0b_1]
  obtain ⟨e0a, e0b, hD0_0, he0a, he0b⟩ := abstractAt_eq_pi hD0_0abs
  have he0a_0 : e0a = .free y0 := abstractAt_eq_free he0a
  have he0b_0 : e0b = .free y1 := abstractAt_eq_bound_eq (by rw [hD0_0] at hD0Cl; exact hD0Cl.2) he0b
  have hD0_eq : D0 = .pi (.free y0) (.free y1) := by rw [hD0_0, he0a_0, he0b_0]
  -- Invert `D1`: `abstractAt y0 2 (abstractAt y1 1 (abstractAt f0 0 D1)) = .pi (.bound 1) (.bound 3)`.
  have hD1_abs : abstractAt y0 2 (abstractAt y1 1 (abstractAt f0 0 D1)) = .pi (.bound 1) (.bound 3) :=
    hrootEq.2.2.2.1.symm
  have hD1_1Cl : (abstractAt f0 0 D1).ClosedAt 1 := abstractAt_closedAt f0 0 hD1Cl
  have hD1_2Cl : (abstractAt y1 1 (abstractAt f0 0 D1)).ClosedAt 2 := abstractAt_closedAt y1 1 hD1_1Cl
  obtain ⟨d1a, d1b, hD1_2, hd1a, hd1b⟩ := abstractAt_eq_pi hD1_abs
  have hd1a_2 : d1a = .bound 1 := abstractAt_eq_bound_lt (by omega) hd1a
  have hd1b_2 : d1b = .free y0 := abstractAt_eq_bound_eq (by rw [hD1_2] at hD1_2Cl; exact hD1_2Cl.2) hd1b
  have hD1_1abs : abstractAt y1 1 (abstractAt f0 0 D1) = .pi (.bound 1) (.free y0) := by
    rw [hD1_2, hd1a_2, hd1b_2]
  obtain ⟨e1a, e1b, hD1_1, he1a, he1b⟩ := abstractAt_eq_pi hD1_1abs
  have he1a_1 : e1a = .free y1 := abstractAt_eq_bound_eq (by rw [hD1_1] at hD1_1Cl; exact hD1_1Cl.1) he1a
  have he1b_1 : e1b = .free y0 := abstractAt_eq_free he1b
  have hD1_0abs : abstractAt f0 0 D1 = .pi (.free y1) (.free y0) := by rw [hD1_1, he1a_1, he1b_1]
  obtain ⟨g1a, g1b, hD1_0, hg1a, hg1b⟩ := abstractAt_eq_pi hD1_0abs
  have hg1a_0 : g1a = .free y1 := abstractAt_eq_free hg1a
  have hg1b_0 : g1b = .free y0 := abstractAt_eq_free hg1b
  have hD1_eq : D1 = .pi (.free y1) (.free y0) := by rw [hD1_0, hg1a_0, hg1b_0]
  exact ⟨y0, y1, f0, f1, by rw [hPeq]; rfl, by rw [hfeq, hD0_eq, hD1_eq]⟩

private theorem ctorEv_all_ordinary {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev' : BlockEv P b syn) (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    (hall : ∀ g : Fin (syn.fields j c).length, syn.exits j c g = .ordinary) :
    (bev'.ctor j c).recFields = [] ∧
    (bev'.ctor j c).ordFields = List.finRange (bev'.ctor j c).nf ∧
    ∀ (g : Fin (syn.fields j c).length) (f : Fin (bev'.ctor j c).ordFields.length), f.val = g.val →
      ((bev'.ctor j c).ordFields[f]).val = g.val ∧
      Reads bev'.fe.expEnv .all
        (expAxRoles P bev'.fe bev'.primNames_nodup bev'.priv bev'.priv_inj bev'.priv_fresh bev'.names_fresh)
        syn.universes bev'.universes_nodup
        (LocalContext.ofCtx (bev'.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake (bev'.ctor j c).Φ ((bev'.ctor j c).ordFields[f]).val ((bev'.ctor j c).ordFields[f]).isLt.le))
        (localMapT (syn.P.map Prod.fst ++ ((syn.fields j c).take ((bev'.ctor j c).ordFields[f]).val).map Prod.fst)
          (bev'.fe.np + ((bev'.ctor j c).ordFields[f]).val))
        (OpenTerm.close bev'.priv (OpenTermH.bindRaw false (syn.args j c g) (syn.tails j c g)))
        ((bev'.ctor j c).ordVal f) := by
  have hisRecFalse : ∀ gc : Fin (bev'.ctor j c).nf, (bev'.ctor j c).isRec gc = false := by
    intro gc
    have hEx := bev'.reads.2.2.1 j c ⟨gc.val, by rw [← bev'.dims_ctor]; exact gc.isLt⟩
    rw [hall] at hEx
    dsimp only at hEx
    cases hce : (bev'.ctor j c).exit gc with
    | ordinary _ _ => simp [CtorEv.isRec, hce]
    | recursive _ _ _ _ _ _ => rw [hce] at hEx; exact False.elim hEx
  have hrec : (bev'.ctor j c).recFields = [] := by
    unfold CtorEv.recFields
    rw [List.filter_eq_nil_iff]
    intro gc _; simp [hisRecFalse gc]
  have hord : (bev'.ctor j c).ordFields = List.finRange (bev'.ctor j c).nf := by
    unfold CtorEv.ordFields
    rw [List.filter_eq_self]
    intro gc _; simp [hisRecFalse gc]
  refine ⟨hrec, hord, fun g f hfg => ?_⟩
  have hget : ((bev'.ctor j c).ordFields[f]).val = g.val := by
    have hlen : (bev'.ctor j c).ordFields.length = (bev'.ctor j c).nf := by
      rw [hord, List.length_finRange]
    have hflt : f.val < (bev'.ctor j c).nf := by have := f.isLt; omega
    have h1 : (bev'.ctor j c).ordFields[f.val]'(f.isLt) = ⟨f.val, hflt⟩ := by
      simp [hord]
    exact (congrArg Fin.val h1).trans hfg
  refine ⟨hget, ?_⟩
  have hEx := bev'.reads.2.2.1 j c g
  rw [hall g] at hEx
  dsimp only at hEx
  have hgo : ∀ (gc : Fin (bev'.ctor j c).nf) (hordGc : (bev'.ctor j c).isRec gc = false), gc.val = g.val →
      Reads bev'.fe.expEnv .all
        (expAxRoles P bev'.fe bev'.primNames_nodup bev'.priv bev'.priv_inj bev'.priv_fresh bev'.names_fresh)
        syn.universes bev'.universes_nodup
        (LocalContext.ofCtx (bev'.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake (bev'.ctor j c).Φ gc.val gc.isLt.le))
        (localMapT (syn.P.map Prod.fst ++ ((syn.fields j c).take gc.val).map Prod.fst)
          (bev'.fe.np + gc.val))
        (OpenTerm.close bev'.priv (OpenTermH.bindRaw false (syn.args j c g) (syn.tails j c g)))
        ((bev'.ctor j c).ordValAux gc hordGc) := by
    intro gc hordGc hgc
    have hEq : gc = ⟨g.val, by rw [bev'.dims_ctor]; exact g.isLt⟩ := Fin.ext hgc
    subst hEq
    unfold CtorEv.ordValAux
    split
    next O hO hce =>
      rw [hce] at hEx
      exact hEx.1
    next _ _ _ _ _ _ hce =>
      rw [hce] at hEx
      exact False.elim hEx
  exact hgo (bev'.ctor j c).ordFields[f] (hisRecFalse ((bev'.ctor j c).ordFields[f])) hget

private theorem ordinaryTeleAux_zero {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {cs : CtorSig ι.nsorts ι.nnested} (ct : Ctor ζ ι s cs)
    {k : Nat} (hk : k ≤ cs.nfields) (hk0 : k = 0) :
    ct.ordinaryTeleAux k hk = (by omega : ι.nparams = ι.nparams + k) ▸ .nil := by
  subst hk0; rfl

private theorem ordinaryTeleAux_one {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {cs : CtorSig ι.nsorts ι.nnested} (ct : Ctor ζ ι s cs)
    {k : Nat} (hk : k ≤ cs.nfields) (hk1 : k = 1) :
    ct.ordinaryTeleAux k hk =
      (by omega : ι.nparams + 1 = ι.nparams + k) ▸ (Ctx.nil.snoc (ct.ordinary ⟨0, by omega⟩).type) := by
  subst hk1; rfl

private theorem reservedOK_iff_intro {rows : List Row} {r : Row}
    (h : ReservedOK rows r) (hn : r.name = `Iff.intro) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Iff 2 2 ∧ r.type = expectedType `Iff.intro r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

private theorem reservedOK_nonempty_intro {rows : List Row} {r : Row}
    (h : ReservedOK rows r) (hn : r.name = `Nonempty.intro) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    r.kind = .ctor `Nonempty 1 1 ∧ r.type = expectedType `Nonempty.intro r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

private theorem rename_finCast_forallE_var_var {ζ : Sigs} {ℓ m n : Nat} (h : m = n)
    {u v : Nat} (hu : u < m) (hv : v < m) :
    ((Expr.forallE (ζ := ζ) (ℓ := ℓ) (.var ⟨u, hu⟩) (.var ⟨v, Nat.lt_succ_of_lt hv⟩)).rename (Fin.cast h)) =
      Expr.forallE (.var ⟨u, h ▸ hu⟩) (.var ⟨v, Nat.lt_succ_of_lt (h ▸ hv)⟩) := by
  subst h
  have hid : (Fin.cast rfl : Ren m m) = Ren.id := funext fun _ => rfl
  rw [hid, Expr.rename_id]

private theorem blockOf_ord_type_cast {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev' : BlockEv P b syn)
    {s : Fin b.types.length} {c : Fin (b.types[s]).ctors.length}
    {j₂ : Fin (memberCountT b syn.registry)} (hj : Fin.castAdd syn.registry.length s = j₂)
    {c₂ : Fin (ctorsOfT syn.outss j₂.val)} (hc : c.val = c₂.val)
    {f : Fin ((blockSig P b syn bev').ctors s c).nfields}
    {f₂ : Fin (bev'.ctor j₂ c₂).ordFields.length} (hf : f.val = f₂.val) :
    (((blockOf P b syn bev').ctors s c).ordinary f).type =
      (by rw [hf] : bev'.fe.np + f₂.val = bev'.fe.np + f.val) ▸
      ((collapseExpr P (bev'.ctor j₂ c₂) _ ((bev'.ctor j₂ c₂).ordFields[f₂]).isLt.le
          ((bev'.ctor j₂ c₂).ordVal f₂)).rename
        (Fin.cast (congrArg (bev'.fe.np + ·) ((bev'.ctor j₂ c₂).ordBefore_ordFields_get f₂)))) := by
  dsimp only [blockOf]
  have hgo : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
      {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)} (hc : c₁.val = c₂.val)
      {f₁ : Fin (bev'.ctor j₁ c₁).ordFields.length} {f₂ : Fin (bev'.ctor j₂ c₂).ordFields.length}
      (hf : f₁.val = f₂.val),
      ((collapseExpr P (bev'.ctor j₁ c₁) _ ((bev'.ctor j₁ c₁).ordFields[f₁]).isLt.le
          ((bev'.ctor j₁ c₁).ordVal f₁)).rename
        (Fin.cast (congrArg (bev'.fe.np + ·) ((bev'.ctor j₁ c₁).ordBefore_ordFields_get f₁)))) =
      (by rw [hf] : bev'.fe.np + f₂.val = bev'.fe.np + f₁.val) ▸
      ((collapseExpr P (bev'.ctor j₂ c₂) _ ((bev'.ctor j₂ c₂).ordFields[f₂]).isLt.le
          ((bev'.ctor j₂ c₂).ordVal f₂)).rename
        (Fin.cast (congrArg (bev'.fe.np + ·) ((bev'.ctor j₂ c₂).ordBefore_ordFields_get f₂)))) := by
    intro j₁ j₂ hj c₁ c₂ hc f₁ f₂ hf; subst hj; cases Fin.ext hc; cases Fin.ext hf; rfl
  exact hgo hj hc hf

/-- Equates the two ordinary fields of an `Iff`-shaped block `I₁` with `@Iff.block P.ζ` given
their syntactic types and well-formedness. -/
private theorem iff_block_ord_heq {P : Pred} {ι₁ : IndSig} {I₁ : Inductive P.ζ ι₁}
    (hwf₁ : InductiveBlockWF P.E I₁) (hsig : ι₁ = Iff.sig)
    (hs1 : 0 < ι₁.nsorts) (hc1 : 0 < ι₁.nctors ⟨0, hs1⟩)
    (hheqP : HEq I₁.params (@Iff.block P.ζ).params)
    (hordTy : ∀ (f : Fin (ι₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nfields),
      ((I₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).ordinary f).type =
        .forallE (.var ⟨if f.val = 0 then 0 else 1, by
            have hnp : ι₁.nparams = 2 := congrArg IndSig.nparams hsig
            split <;> omega⟩)
                 (.var ⟨if f.val = 0 then 1 else 0, by
            have hnp : ι₁.nparams = 2 := congrArg IndSig.nparams hsig
            split <;> omega⟩))
    (f₁ : Fin (ι₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nfields)
    (f₂ : Fin (Iff.sig.ctors ⟨0, by decide⟩ ⟨0, by decide⟩).nfields)
    (hfval : f₁.val = f₂.val) :
    HEq ((I₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).ordinary f₁)
        (((@Iff.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinary f₂) := by
  have huLen : ι₁.nlevels = 0 := congrArg IndSig.nlevels hsig
  have hnp : ι₁.nparams = 2 := congrArg IndSig.nparams hsig
  have hctWF := hwf₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩
  have hwfIff := (Iff.wf P.E).ctors ⟨0, by decide⟩ ⟨0, by decide⟩
  have hfl2 : f₂.val = 0 ∨ f₂.val = 1 := by have := f₂.isLt; change f₂.val < 2 at this; omega
  have htyHEq : HEq ((I₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).ordinary f₁).type
      (((@Iff.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinary f₂).type := by
    rw [hordTy f₁]
    have hheq : ∀ {a₁ a₂ n₁ n₂ : Nat} (ha : a₁ = a₂) (hn : n₁ = n₂) {u v : Nat}
        (h1 : u < n₁) (h2 : v < n₁ + 1) (h3 : u < n₂) (h4 : v < n₂ + 1),
        HEq (Expr.forallE (ζ := P.ζ) (ℓ := a₁) (n := n₁) (.var ⟨u, h1⟩) (.var ⟨v, h2⟩))
            (Expr.forallE (ζ := P.ζ) (ℓ := a₂) (n := n₂) (.var ⟨u, h3⟩) (.var ⟨v, h4⟩)) := by
      intro a₁ a₂ n₁ n₂ ha hn _ _ _ _ _ _; subst ha; subst hn; exact HEq.rfl
    rcases hfl2 with hf20 | hf21
    · have hf10 : f₁.val = 0 := hfval.trans hf20
      have hf2e : f₂ = ⟨0, by decide⟩ := Fin.ext hf20
      subst hf2e; simp only [hf10, ↓reduceIte]
      exact hheq huLen (by omega : ι₁.nparams + f₁.val = 2 + 0) _ _ _ _
    · have hf11 : f₁.val = 1 := hfval.trans hf21
      have hf2e : f₂ = ⟨1, by decide⟩ := Fin.ext hf21
      subst hf2e; simp only [hf11, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact hheq huLen (by omega : ι₁.nparams + f₁.val = 2 + 1) _ _ _ _
  have hOrdWF1 := (hctWF.ordinary f₁).1
  have hctxHEq : HEq (I₁.params ++ (I₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).ordinaryTeleAux f₁.val f₁.isLt.le)
      ((@Iff.block P.ζ).params ++
        ((@Iff.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinaryTeleAux f₂.val f₂.isLt.le) := by
    rcases hfl2 with hf20 | hf21
    · have hf10 : f₁.val = 0 := hfval.trans hf20
      have hf2e : f₂ = ⟨0, by change 0 < 2; decide⟩ := Fin.ext hf20
      subst hf2e
      have h1 := ordinaryTeleAux_zero (I₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩) f₁.isLt.le hf10
      have haux : ∀ {a₁ a₂ b₁ b₂ c₁ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = 0)
          (Γ₁ : Ctx P.ζ a₁ 0 b₁) (Γ₂ : Ctx P.ζ a₂ 0 b₂)
          (Δ₁ : Ctx P.ζ a₁ b₁ (b₁ + c₁)), HEq Γ₁ Γ₂ →
          Δ₁ = (by omega : b₁ = b₁ + c₁) ▸ .nil → HEq (Γ₁ ++ Δ₁) Γ₂ := by
        intro _ _ _ _ _ ha hb hc _ _ _ hG hD; subst ha; subst hb; subst hc; subst hD; exact hG
      exact haux huLen hnp hf10 _ _ _ hheqP h1
    · have hf11 : f₁.val = 1 := hfval.trans hf21
      have hf2e : f₂ = ⟨1, by change 1 < 2; decide⟩ := Fin.ext hf21
      subst hf2e
      have h0lt : 0 < (ι₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nfields := by have := f₁.isLt; omega
      have h0ty := hordTy ⟨0, h0lt⟩
      have haux : ∀ {a₁ a₂ b₁ b₂ c₁ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = 1)
          (Γ₁ : Ctx P.ζ a₁ 0 b₁) (Γ₂ : Ctx P.ζ a₂ 0 b₂)
          (Δ₁ : Ctx P.ζ a₁ b₁ (b₁ + c₁)) (A₁ : Expr P.ζ a₁ b₁) (A₂ : Expr P.ζ a₂ b₂),
          HEq Γ₁ Γ₂ → HEq A₁ A₂ →
          Δ₁ = (by omega : b₁ + 1 = b₁ + c₁) ▸ (Ctx.nil.snoc A₁) →
          HEq (Γ₁ ++ Δ₁) (Γ₂.snoc A₂) := by
        intro _ _ _ _ _ ha hb hc _ _ _ _ _ hG hA hD
        subst ha; subst hb; subst hc; subst hD; cases eq_of_heq hG; cases eq_of_heq hA; exact HEq.rfl
      have h1 := ordinaryTeleAux_one (I₁.ctors ⟨0, hs1⟩ ⟨0, hc1⟩) f₁.isLt.le hf11
      refine haux huLen hnp hf11 _ _ _ _ _ hheqP ?_ h1
      rw [h0ty]; simp only [↓reduceIte]
      have : ∀ {a₁ a₂ n₁ n₂ : Nat} (ha : a₁ = a₂) (hn : n₁ = n₂) (h1 : 0 < n₁) (h2 : 1 < n₁ + 1) (h3 : 0 < n₂) (h4 : 1 < n₂ + 1),
          HEq (Expr.forallE (ζ := P.ζ) (ℓ := a₁) (n := n₁) (.var ⟨0, h1⟩) (.var ⟨1, h2⟩))
              (Expr.forallE (ζ := P.ζ) (ℓ := a₂) (n := n₂) (.var ⟨0, h3⟩) (.var ⟨1, h4⟩)) := by
        intro _ _ _ _ ha hn _ _ _ _; subst ha; subst hn; exact HEq.rfl
      exact this huLen hnp _ _ _ _
  have hwfCtx2 : P.E[(@Iff.block P.ζ).params ++
      ((@Iff.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinaryTeleAux f₂.val f₂.isLt.le] ⊢ ok := by
    have hP2 := TeleWF.appendCtxWF (Iff.wf P.E).params .nil
    rcases hfl2 with hf20 | hf21
    · have hf2e : f₂ = ⟨0, by decide⟩ := Fin.ext hf20; subst hf2e; exact hP2
    · have hf2e : f₂ = ⟨1, by decide⟩ := Fin.ext hf21; subst hf2e
      exact .snoc hP2 ⟨_, (hwfIff.ordinary ⟨0, by decide⟩).1⟩
  have htrans : ∀ {ι₁ ι₂ : IndSig} {n₁ n₂ : Nat} (hι : ι₁ = ι₂) (hn : n₁ = n₂)
      {Γ₁ : Ctx P.ζ ι₁.nlevels 0 (ι₁.nparams + n₁)} {Γ₂ : Ctx P.ζ ι₂.nlevels 0 (ι₂.nparams + n₂)}
      {e₁ : Expr P.ζ ι₁.nlevels (ι₁.nparams + n₁)} {u₁ : Level ι₁.nlevels},
      HEq Γ₁ Γ₂ → (P.E[Γ₁] ⊢ e₁ : .sort u₁) →
      (P.E[Γ₂] ⊢ (hn ▸ (hι ▸ e₁) : Expr P.ζ ι₂.nlevels (ι₂.nparams + n₂)) : .sort (hι ▸ u₁)) := by
    intro _ _ _ _ hι hn _ _ _ _ hG ht; subst hι; subst hn; cases eq_of_heq hG; exact ht
  exact field_heq_of_typed P.wf hsig hfval
    hwfCtx2 htyHEq (htrans hsig hfval hctxHEq hOrdWF1) (hwfIff.ordinary f₂).1

/-- Shape of a safe block whose layout contains the reserved `Iff` former row. -/
private theorem iff_block_shape {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (hres : ∀ r ∈ rs, ReservedOK rows₀ r)
    {rIff : Row} (hrIff : rIff ∈ rs) (hIffNm : rIff.name = `Iff) :
    ∃ hbLen : b.types.length = 1, syn.registry = [] ∧ b.params = 2 ∧ syn.universes = [] ∧
      (b.types[0]'(by omega)).indices = 0 ∧
      ∃ hctLen : (b.types[0]'(by omega)).ctors.length = 1,
        (b.types[0]'(by omega)).sig.type = .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero)) ∧
        ((b.types[0]'(by omega)).ctors[0]'(by omega)).sig.type =
          .pi (.sort .zero) (.pi (.sort .zero)
            (.pi (.pi (.bound 1) (.bound 1))
              (.pi (.pi (.bound 1) (.bound 3))
                (.app (.app (.const `Iff List.nil) (.bound 3)) (.bound 2))))) ∧
        ((b.types[0]'(by omega)).ctors[0]'(by omega)).fields = 2 := by
  have hokIff := hres rIff hrIff
  simp [-Bool.exists_bool, -List.length_eq_zero_iff, ReservedOK, hIffNm] at hokIff
  obtain ⟨_, _, hIffPLen, ⟨_, _, _, _, hIffK⟩, hIffTy⟩ := hokIff
  rcases blockLayoutPos_row_shape hlay hrIff with ⟨sIff, _, hIffSig, hIffK2⟩ | ⟨_, _, _, hK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
  · rw [hIffK] at hIffK2
    injection hIffK2 with hnp_eq hni_eq hctors_eq _ _ hreg0 hall_eq _ _
    have hbLen : b.types.length = 1 := by
      have := congrArg List.length hall_eq.symm; simpa using this
    have hreg : syn.registry = [] := List.eq_nil_of_length_eq_zero hreg0.symm
    have hs0 : sIff = ⟨0, by omega⟩ := Fin.ext (by have := sIff.isLt; omega)
    rw [hs0] at hIffSig hni_eq hctors_eq
    have hctLen : (b.types[0]'(by omega)).ctors.length = 1 := by
      have := congrArg List.length hctors_eq.symm; simpa using this
    have huLen : syn.universes.length = 0 := by
      have h1 := (hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.1
      have h2 : (b.types[0]'(by omega)).sig.params = rIff.params := hIffSig.2.1
      rw [← h1, h2]; exact hIffPLen
    have huEq : syn.universes = [] := List.eq_nil_of_length_eq_zero huLen
    have hIffType0 : (b.types[0]'(by omega)).sig.type =
        .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero)) := by
      have h1 := (hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.1
      have h2 : (b.types[0]'(by omega)).sig.params = rIff.params := hIffSig.2.1
      have h3 : (b.types[0]'(by omega)).sig.type = rIff.type := hIffSig.2.2
      rw [h3, hIffTy, ← h2, h1, huEq]; rfl
    have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := hctLen ▸ Nat.zero_lt_one
    obtain ⟨_, _, rIntro, hrIntroGet, hIntroSig, hIntroK⟩ :=
      blockLayoutPos_ctorRow_of hlay ⟨0, by omega⟩ ⟨0, hc0_b⟩
    have hrIntroMem : rIntro ∈ rs := List.mem_of_getElem? hrIntroGet
    have hIntroNm : rIntro.name = `Iff.intro := by
      have h1 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.name = rIntro.name := hIntroSig.1
      have h2 : (b.types[0]'(by omega)).ctors.map (·.sig.name) = [`Iff.intro] := hctors_eq.symm
      have h3 := congrArg (fun l => l[0]?) h2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hc0_b, Option.map_some,
        List.getElem?_cons_zero, Option.some.injEq] at h3
      exact h1.symm.trans h3
    have ⟨_, _, _, hIntroK2, hIntroTy⟩ := reservedOK_iff_intro (hres rIntro hrIntroMem) hIntroNm
    have hIntroFields0 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).fields = 2 := by
      rw [hIntroK] at hIntroK2; injection hIntroK2
    have hIntroType0 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type =
        .pi (.sort .zero) (.pi (.sort .zero)
          (.pi (.pi (.bound 1) (.bound 1))
            (.pi (.pi (.bound 1) (.bound 3))
              (.app (.app (.const `Iff List.nil) (.bound 3)) (.bound 2))))) := by
      have h1 := ((hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.2 _
        (List.getElem_mem hc0_b)).2
      have h2 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.params = rIntro.params := hIntroSig.2.1
      have h3 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type = rIntro.type := hIntroSig.2.2
      rw [h3, hIntroTy, ← h2, h1, huEq]; rfl
    exact ⟨hbLen, hreg, hnp_eq.symm, huEq, hni_eq.symm, hctLen, hIffType0, hIntroType0, hIntroFields0⟩
  · rw [hIffK] at hK; cases hK
  · rw [hIffK] at hK; cases hK

/-- Reading the canonical `Iff` former type `Prop → Prop → Prop` at empty universe parameters. -/
private theorem iff_former_reads_inv {P : Pred} {ps : List Name} {hnd : ps.Nodup} (hps : ps = [])
    (hlen : ps.length = 0) {e : Expr P.ζ ps.length 0}
    (hRd : Reads P.E .all P.ρ ps hnd .nil (fun _ => none)
      (.pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))) e) :
    e = hlen.symm ▸ (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)) : Expr P.ζ 0 0) := by
  subst hps
  cases hRd with
  | pi h1 h2 =>
    cases h1 with
    | sort hu1 =>
      cases h2 with
      | pi h3 h4 =>
        cases h3 with
        | sort hu2 =>
          cases h4 with
          | sort hu3 =>
            rw [ulevel_denotes_zero hu1, ulevel_denotes_zero hu2, ulevel_denotes_zero hu3]

/-- A written field `.pi (.free a) (.free x)` with `x` a block parameter walks to an ordinary exit
whose bound body is the field domain itself. -/
private theorem iff_field_bind {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (j : Fin (memberCountT b syn.registry))
    (c : Fin (ctorsOfT syn.outss j.val)) (g : Fin (syn.fields j c).length) {a x : Nat}
    (hdom : ((syn.fields j c)[g]).2 = .pi (.free a) (.free x)) (hx : x ∈ syn.P.map Prod.fst) :
    OpenTermH.bindRaw false (syn.args j c g) (syn.tails j c g) = .pi (.free a) (.free x) ∧
      syn.exits j c g = .ordinary := by
  obtain ⟨hw, hex, hnd, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c g
  rw [hdom] at hw
  have hne : ∀ p ∈ syn.args j c g, p.1 ≠ x := by
    intro p hp heq
    exact (List.nodup_append.mp hnd).2.2 x (List.mem_append_left _ hx) x
      (heq ▸ List.mem_map_of_mem hp) rfl
  obtain ⟨hbr, hz⟩ := fieldWalkT_pi_free_free_inv hw hne
  refine ⟨hbr, ?_⟩
  cases hEx : syn.exits j c g with
  | ordinary => rfl
  | recursive t idx =>
    rw [hEx] at hex
    obtain ⟨_, _, hsp, _, _⟩ := hex
    rcases hz with hz | hz <;> rw [hz] at hsp <;> simp [OpenTermH.spine] at hsp

/-- Both fields of an `Iff.intro`-shaped constructor walk to ordinary exits whose bound bodies are
the field domains. -/
private theorem iff_fields_bind {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) {j : Fin (memberCountT b syn.registry)}
    {c : Fin (ctorsOfT syn.outss j.val)} {x0 x1 f0 f1 : Nat}
    (hPmap : syn.P.map Prod.fst = [x0, x1])
    (hfieldsEq : syn.fields j c = [(f0, .pi (.free x0) (.free x1)), (f1, .pi (.free x1) (.free x0))])
    (g : Fin (syn.fields j c).length) :
    OpenTermH.bindRaw false (syn.args j c g) (syn.tails j c g) = ((syn.fields j c)[g]).2 ∧
      syn.exits j c g = .ordinary := by
  have hmem : (syn.fields j c)[g] ∈ syn.fields j c := List.getElem_mem g.isLt
  have hdom : ((syn.fields j c)[g]).2 = .pi (.free x0) (.free x1) ∧ x1 ∈ syn.P.map Prod.fst ∨
      ((syn.fields j c)[g]).2 = .pi (.free x1) (.free x0) ∧ x0 ∈ syn.P.map Prod.fst := by
    rw [hPmap]
    generalize (syn.fields j c)[g] = p at hmem ⊢
    rw [hfieldsEq] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Or.inr ⟨rfl, List.mem_cons_self ..⟩
    nomatch hmem
  rcases hdom with ⟨hd, hx⟩ | ⟨hd, hx⟩ <;> rw [hd] <;> exact iff_field_bind hlay j c g hd hx

/-- Projection-freedom of an `Iff`-shaped block's syntax. -/
private theorem iff_synProjFree {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (priv : Nat → Name)
    {j0 : Fin (memberCountT b syn.registry)} (hj0 : ∀ j, j = j0) (hj0val : j0.val = 0)
    {c0 : Fin (ctorsOfT syn.outss j0.val)} (hc0 : ∀ c, c = c0)
    {s0 : Fin b.types.length} (hs0 : ∀ s, s = s0)
    {k0 : Fin (b.types[s0]).ctors.length} (hk0 : ∀ k, k = k0)
    (hbp : b.params = 2) (har : syn.arity j0.val = 0) (hsimF : (syn.former j0).Simple)
    (hIntroTy : ((b.types[s0]).ctors[k0]).sig.type =
      .pi (.sort .zero) (.pi (.sort .zero)
        (.pi (.pi (.bound 1) (.bound 1))
          (.pi (.pi (.bound 1) (.bound 3))
            (.app (.app (.const `Iff List.nil) (.bound 3)) (.bound 2))))))
    {x0 x1 f0 f1 pf0 pf1 : Nat}
    (hfieldsEq : syn.fields j0 c0 = [(f0, .pi (.free x0) (.free x1)), (f1, .pi (.free x1) (.free x0))])
    (hpubFieldsEq : syn.pubFields s0 k0 =
      [(pf0, .pi (.free x0) (.free x1)), (pf1, .pi (.free x1) (.free x0))])
    (hbind : ∀ g, OpenTermH.bindRaw false (syn.args j0 c0 g) (syn.tails j0 c0 g) =
      ((syn.fields j0 c0)[g]).2 ∧ syn.exits j0 c0 g = .ordinary) :
    SynProjFree syn priv := by
  have hdomPi : ∀ p ∈ syn.fields j0 c0, ∃ a a', p.2 = .pi (.free a) (.free a') := by
    intro p hp
    rw [hfieldsEq] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, _, rfl⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, _, rfl⟩
    nomatch hp
  have hpd : ∀ p ∈ syn.fields j0 c0, (OpenTerm.close priv p.2).ProjFree := by
    intro p hp
    obtain ⟨_, _, h⟩ := hdomPi p hp
    rw [h]; exact ⟨trivial, trivial⟩
  have hOp := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j0 c0
  have hun0 : ∀ g (hu : g < (syn.unannotated j0 c0).length),
      (OpenTerm.close priv ((syn.unannotated j0 c0)[g]'hu)).ProjFree := by
    intro g hu
    have hgF : g < (syn.fields j0 c0).length := hOp.2.2.1 ▸ hu
    have hun := hOp.2.2.2.1 ⟨g, hgF⟩ hu
    change UnannotatesT _ _ ((syn.fields j0 c0)[g]'hgF).2 _ at hun
    obtain ⟨_, _, h⟩ := hdomPi _ (List.getElem_mem hgF)
    rw [h] at hun
    rw [unannotatesT_pi_inv hun]; exact ⟨trivial, trivial⟩
  have hret : ((syn.ret j0 c0).spine.2.drop b.params).length = 0 := by
    obtain ⟨_, idx, _, hsp, hlen, _⟩ :=
      hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j0 c0
    rw [hsp]
    dsimp only
    rw [List.drop_left' (by simp [OpenTermH.vars, hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])]
    omega
  have hpu : ∀ doms, openPiDoms (b.params + (syn.pubFields s0 k0).length) (syn.pubRoot s0 k0).toOpen =
        some doms →
      ∀ g (hg : b.params + g < doms.length) u,
        UnannotatesT syn.unaryGadgets syn.binaryGadgets (doms[b.params + g]'hg) u →
        (OpenTerm.close priv u).ProjFree := by
    intro doms hdoms g hg u hu
    rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s0 k0, hIntroTy] at hdoms
    have hpl : (syn.pubFields s0 k0).length = 2 := congrArg List.length hpubFieldsEq
    have hsum : b.params + (syn.pubFields s0 k0).length = 4 := by omega
    rw [hsum] at hdoms
    simp only [openPiDoms, Term.toOpen, Option.map_some] at hdoms
    injection hdoms with hdeq
    subst hdeq
    simp only [List.length_cons, List.length_nil] at hg
    rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · simp only [hbp, List.getElem_cons_succ, List.getElem_cons_zero] at hu
      rw [unannotatesT_pi_inv hu]; exact ⟨trivial, trivial⟩
    · simp only [hbp, List.getElem_cons_succ, List.getElem_cons_zero] at hu
      rw [unannotatesT_pi_inv hu]; exact ⟨trivial, trivial⟩
  obtain ⟨_, _, hgsAll, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P', idx', _, _, hP'eq, hI'eq, hto⟩ := (hgsAll j0).2.2.1
  have hP'eq := hP'eq (beq_iff_eq.mpr hj0val)
  have hgi : ∀ i (hi : i < (syn.genSorts j0).indices.length),
      (GenTerm.close priv ((syn.genSorts j0).indices[i]'hi).2).ProjFree := by
    intro i hi
    have hmem : (syn.genSorts j0).indices[i] ∈ idx'.map OpenBinderT.toGen := by
      rw [hI'eq]; exact List.getElem_mem hi
    obtain ⟨b0, hb0, hbe⟩ := List.mem_map.mp hmem
    rw [← hbe]
    exact openTerm_simple_toGen_close_projFree priv
      (formerOpensT_simple_binders hto hsimF b0 (List.mem_append_right _ hb0))
  have hpfd : ∀ (g : Nat) x dom, (syn.pubFields s0 k0)[g]? = some (x, dom) →
      (OpenTerm.close priv dom).ProjFree := by
    intro g x dom hget
    have hmem := List.mem_of_getElem? hget
    rw [hpubFieldsEq] at hmem
    rcases List.mem_cons.mp hmem with h | hmem
    · cases h; exact ⟨trivial, trivial⟩
    rcases List.mem_cons.mp hmem with h | hmem
    · cases h; exact ⟨trivial, trivial⟩
    nomatch hmem
  exact {
    fields := fun j c g => by
      obtain rfl := hj0 j; obtain rfl := hc0 c
      exact hpd _ (List.getElem_mem g.isLt)
    unannotated := fun j c => by
      obtain rfl := hj0 j; obtain rfl := hc0 c
      exact hun0
    exits := fun j c g => by
      obtain rfl := hj0 j; obtain rfl := hc0 c
      rw [(hbind g).2, (hbind g).1]
      exact hpd _ (List.getElem_mem g.isLt)
    ret := fun j c i hi => by
      obtain rfl := hj0 j; obtain rfl := hc0 c
      omega
    pubUnann := fun s c => by
      obtain rfl := hs0 s; obtain rfl := hk0 c
      exact hpu
    genP := fun i hi => by
      have hmem : syn.genP[i] ∈ P'.map OpenBinderT.toGen := by rw [hP'eq]; exact List.getElem_mem hi
      obtain ⟨b0, hb0, hbe⟩ := List.mem_map.mp hmem
      rw [← hbe]
      exact openTerm_simple_toGen_close_projFree priv
        (formerOpensT_simple_binders hto hsimF b0 (List.mem_append_left _ hb0))
    genIdx := fun j => by
      obtain rfl := hj0 j
      exact hgi
    pubFields := fun s c => by
      obtain rfl := hs0 s; obtain rfl := hk0 c
      exact hpfd
  }

/-- The public fields of `Iff.intro` have empty support. -/
private theorem iff_suppNil {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    {s0 : Fin b.types.length} (hs0 : ∀ s, s = s0)
    {k0 : Fin (b.types[s0]).ctors.length} (hk0 : ∀ k, k = k0)
    {x0 x1 pf0 pf1 : Nat}
    (hpubFieldsEq : syn.pubFields s0 k0 =
      [(pf0, .pi (.free x0) (.free x1)), (pf1, .pi (.free x1) (.free x0))])
    (hndPub : (syn.P.map Prod.fst ++ (syn.pubFields s0 k0).map Prod.fst).Nodup)
    (hPmap : syn.P.map Prod.fst = [x0, x1]) :
    ∀ s c, Leap.SessionTheory.Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s →
      ∀ g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf,
        supportFinsT (syn.pubFields s c) g.val = [] := by
  rw [hPmap, hpubFieldsEq] at hndPub
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndPub
  have hpf0_ne_x0 : pf0 ≠ x0 := Ne.symm hndPub.1.2.1
  have hpf0_ne_x1 : pf0 ≠ x1 := Ne.symm hndPub.2.1.1
  intro s c _ g
  have hg : g.val < (syn.pubFields s c).length := by
    have h1 := g.isLt
    have h2 := bev.nf_eq s c
    have h3 := bev.dims_pub s c
    omega
  obtain rfl := hs0 s; obtain rfl := hk0 c
  rw [hpubFieldsEq] at hg ⊢
  simp only [List.length_cons, List.length_nil] at hg
  rcases (by omega : g.val = 0 ∨ g.val = 1) with hg0 | hg1
  · rw [hg0]; unfold supportFinsT; rw [supportOfT]; simp
  · rw [hg1]
    have hds : directSupportT ([(pf0, OpenTermH.pi (.free x0) (.free x1)),
        (pf1, OpenTermH.pi (.free x1) (.free x0))] : List OpenBinderT) 1 = [] := by
      unfold directSupportT
      have h0 : (x1 == pf0) = false := beq_false_of_ne (Ne.symm hpf0_ne_x1)
      have h1 : (x0 == pf0) = false := beq_false_of_ne (Ne.symm hpf0_ne_x0)
      simp [OpenTermH.freeIn, h0, h1]
    unfold supportFinsT; rw [supportOfT]; simp [hds]

/-- Reading `.pi (.free a) (.free b0)` over the two `Iff` parameters `x0`, `x1`. -/
private theorem iff_reads_pi_free {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev' : BlockEv P b syn)
    {j0 : Fin (memberCountT b syn.registry)} {c0 : Fin (ctorsOfT syn.outss j0.val)}
    (hnp : bev'.fe.np = 2) (hnf : (bev'.ctor j0 c0).nf = 2) {x0 x1 : Nat} (hPnd : x0 ≠ x1)
    (hPmap : syn.P.map Prod.fst = [x0, x1]) {k : Nat} (hk : k ≤ 2)
    {e : Expr _ syn.universes.length (bev'.fe.np + k)} {a b0 : Nat}
    (hab : a = x0 ∧ b0 = x1 ∨ a = x1 ∧ b0 = x0)
    (hRd : Reads bev'.fe.expEnv .all
      (expAxRoles P bev'.fe bev'.primNames_nodup bev'.priv bev'.priv_inj bev'.priv_fresh bev'.names_fresh)
      syn.universes bev'.universes_nodup
      (LocalContext.ofCtx (bev'.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev'.ctor j0 c0).Φ k (by omega)))
      (localMapT (syn.P.map Prod.fst ++ ((syn.fields j0 c0).take k).map Prod.fst) (bev'.fe.np + k))
      (OpenTerm.close bev'.priv (.pi (.free a) (.free b0))) e) :
    e = .forallE (.var ⟨if a = x0 then 0 else 1, by split <;> omega⟩)
                 (.var ⟨if b0 = x0 then 0 else 1, by split <;> omega⟩) := by
  simp only [OpenTerm.close] at hRd
  cases hRd with
  | pi h1 h2 =>
    cases h1 with
    | free hm1 =>
      cases h2 with
      | free hm2 =>
        have hlookup : ∀ (y : Nat), (y = x0 ∨ y = x1) →
            localMapT (syn.P.map Prod.fst ++ ((syn.fields j0 c0).take k).map Prod.fst)
              (bev'.fe.np + k) y =
            some ⟨if y = x0 then 0 else 1, by split <;> omega⟩ := by
          intro y hy
          rw [hPmap]
          rcases hy with rfl | rfl
          · simp [localMapT, List.idxOf?, List.findIdx?_cons, show (0 : Nat) < bev'.fe.np + k by omega]
          · simp [localMapT, List.idxOf?, List.findIdx?_cons, hPnd, Ne.symm hPnd,
              show (1 : Nat) < bev'.fe.np + k by omega]
        have ha_mem : a = x0 ∨ a = x1 := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have hb_mem : b0 = x0 ∨ b0 = x1 := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        rw [hlookup a ha_mem] at hm1
        injection hm1 with hv1; subst hv1
        simp only [liftFree, hlookup b0 hb_mem, Option.map_some] at hm2
        injection hm2 with hv2; subst hv2
        rfl

/-- The ordinary field values of an `Iff.intro`-shaped constructor: `x0 → x1` and `x1 → x0`. -/
private theorem iff_ordVal_eq {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev' : BlockEv P b syn)
    {j0 : Fin (memberCountT b syn.registry)} {c0 : Fin (ctorsOfT syn.outss j0.val)}
    (hnp : bev'.fe.np = 2) {x0 x1 f0 f1 : Nat} (hPnd : x0 ≠ x1)
    (hPmap : syn.P.map Prod.fst = [x0, x1])
    (hfieldsEq : syn.fields j0 c0 = [(f0, .pi (.free x0) (.free x1)), (f1, .pi (.free x1) (.free x0))])
    (hbind : ∀ g, OpenTermH.bindRaw false (syn.args j0 c0 g) (syn.tails j0 c0 g) =
      ((syn.fields j0 c0)[g]).2 ∧ syn.exits j0 c0 g = .ordinary)
    (f : Fin (bev'.ctor j0 c0).ordFields.length) :
    (f.val = 0 → (bev'.ctor j0 c0).ordVal f =
      .forallE (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) ∧
    (f.val = 1 → (bev'.ctor j0 c0).ordVal f =
      .forallE (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)) := by
  have hflen : (syn.fields j0 c0).length = 2 := congrArg List.length hfieldsEq
  have hnf : (bev'.ctor j0 c0).nf = 2 := (bev'.dims_ctor j0 c0).trans hflen
  obtain ⟨_, _, hordRd⟩ := ctorEv_all_ordinary bev' j0 c0 (fun g => (hbind g).2)
  constructor
  · intro hf0
    obtain ⟨hval0, hRd⟩ := hordRd ⟨0, by omega⟩ f hf0
    have hdom : ((syn.fields j0 c0)[(⟨0, by omega⟩ : Fin (syn.fields j0 c0).length)]).2 =
        .pi (.free x0) (.free x1) :=
      congrArg Prod.snd (List.getElem_of_eq hfieldsEq (by omega : 0 < (syn.fields j0 c0).length))
    rw [(hbind _).1, hdom] at hRd
    have hres := iff_reads_pi_free bev' hnp hnf hPnd hPmap (k := ((bev'.ctor j0 c0).ordFields[f]).val) (by omega) (Or.inl ⟨rfl, rfl⟩) hRd
    simpa [Ne.symm hPnd] using hres
  · intro hf1
    obtain ⟨hval1, hRd⟩ := hordRd ⟨1, by omega⟩ f hf1
    have hdom : ((syn.fields j0 c0)[(⟨1, by omega⟩ : Fin (syn.fields j0 c0).length)]).2 =
        .pi (.free x1) (.free x0) :=
      congrArg Prod.snd (List.getElem_of_eq hfieldsEq (by omega : 1 < (syn.fields j0 c0).length))
    rw [(hbind _).1, hdom] at hRd
    have hres := iff_reads_pi_free bev' hnp hnf hPnd hPmap (k := ((bev'.ctor j0 c0).ordFields[f]).val) (by omega) (Or.inr ⟨rfl, rfl⟩) hRd
    simpa [Ne.symm hPnd] using hres

/-- The block of an `Iff`-shaped evidence whose former telescopes and level are canonical is
`Iff.block`. -/
private theorem iff_block_canon_of_ev {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev' : BlockEv P b syn)
    (hbLen : b.types.length = 1) (hreg : syn.registry = []) (hmc : memberCountT b syn.registry = 1)
    (huLen : syn.universes.length = 0) (hnp : bev'.fe.np = 2) (hctLen : (b.types[0]'(by omega)).ctors.length = 1)
    (hc0_out : 0 < ctorsOfT syn.outss 0) (hnidx0 : bev'.fe.nidx ⟨0, by omega⟩ = 0)
    {x0 x1 f0 f1 : Nat} (hPnd : x0 ≠ x1) (hPmap : syn.P.map Prod.fst = [x0, x1])
    (hfieldsEq : syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩ =
      [(f0, .pi (.free x0) (.free x1)), (f1, .pi (.free x1) (.free x0))])
    (hbind : ∀ g : Fin (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length,
      OpenTermH.bindRaw false (syn.args ⟨0, by omega⟩ ⟨0, hc0_out⟩ g)
        (syn.tails ⟨0, by omega⟩ ⟨0, hc0_out⟩ g) = ((syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩)[g]).2 ∧
      syn.exits ⟨0, by omega⟩ ⟨0, hc0_out⟩ g = .ordinary)
    (hP : HEq (blockOf P b syn bev').params (@Iff.block P.ζ).params)
    (hI : HEq ((blockOf P b syn bev').indices ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hbLen.symm⟩)
      ((@Iff.block P.ζ).indices ⟨0, by decide⟩))
    (hL : HEq (blockOf P b syn bev').level (@Iff.block P.ζ).level) :
    ∃ hsig : blockSig P b syn bev' = Iff.sig, hsig ▸ blockOf P b syn bev' = @Iff.block P.ζ := by
  obtain ⟨hrec0, hord0, _⟩ := ctorEv_all_ordinary bev' ⟨0, by omega⟩ ⟨0, hc0_out⟩ (fun g => (hbind g).2)
  have hflen : (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 2 := congrArg List.length hfieldsEq
  have hnf0 : (bev'.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).nf = 2 := (bev'.dims_ctor _ _).trans hflen
  have hrecLen0 : (bev'.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).recFields.length = 0 := by rw [hrec0]; rfl
  have hordLen0 : (bev'.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields.length = 2 := by
    rw [hord0, List.length_finRange]; exact hnf0
  have hs0 : ∀ s : Fin b.types.length, s = ⟨0, by omega⟩ :=
    fun s => Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq s.isLt hbLen))
  have hsig : blockSig P b syn bev' = Iff.sig := by
    refine indSig_eq_of_flat' huLen hnp hbLen (by simp [hreg]) rfl
      (fun s₁ _ _ => ?_) (fun s₁ _ _ => ?_) (fun s₁ _ _ c₁ _ _ => ?_)
    · obtain rfl := hs0 s₁; exact hnidx0
    · obtain rfl := hs0 s₁; exact hctLen
    · obtain rfl := hs0 s₁
      obtain rfl : c₁ = ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hctLen.symm⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq c₁.isLt hctLen))
      exact ⟨hordLen0, hrecLen0, rfl⟩
  have hordVal_eq := iff_ordVal_eq bev' (j0 := ⟨0, by omega⟩) (c0 := ⟨0, hc0_out⟩) hnp hPnd hPmap
    hfieldsEq hbind
  refine ⟨hsig, ?_⟩
  have hwfB := blockOf_wf P b syn bev' hlay
  have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := by omega
  refine inductive_heq_of_flat_single hsig hbLen hctLen rfl rfl rfl rfl hP hI hL ?_ ?_
  · -- Ordinary fields 0 and 1
    intro f₁ f₂ hfval
    have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ := Fin.ext rfl
    refine iff_block_ord_heq hwfB hsig (Nat.lt_of_lt_of_eq Nat.zero_lt_one hbLen.symm) hc0_b hP ?_ f₁ f₂ hfval
    intro f
    have hflt : f.val < (bev'.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields.length := f.isLt
    rw [blockOf_ord_type_cast bev' hcast (c₂ := ⟨0, hc0_out⟩) rfl (f₂ := ⟨f.val, hflt⟩) rfl]
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf0 | hf1
    · rw [(hordVal_eq ⟨f.val, hflt⟩).1 hf0,
          collapseExpr_forallE_var_var _ _ _ (by change 0 < bev'.fe.np; omega) (by change 1 < bev'.fe.np; omega),
          rename_finCast_forallE_var_var _ (by change 0 < bev'.fe.np + _; omega) (by change 1 < bev'.fe.np + _; omega)]
      simp only [hf0, ↓reduceIte]
    · rw [(hordVal_eq ⟨f.val, hflt⟩).2 hf1,
          collapseExpr_forallE_var_var _ _ _ (by change 1 < bev'.fe.np; omega) (by change 0 < bev'.fe.np; omega),
          rename_finCast_forallE_var_var _ (by change 1 < bev'.fe.np + _; omega) (by change 0 < bev'.fe.np + _; omega)]
      simp only [hf1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  · -- targetIndices (empty: Fin 0)
    intro _ i₂ _; exact Fin.elim0 i₂

theorem iff_block_canon {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r)
    {rIff : Row} (hrIff : rIff ∈ rs) (hIffNm : rIff.name = `Iff) :
    ∃ bev' : BlockEv P b syn,
      ∃ hsig : blockSig P b syn bev' = Iff.sig,
        hsig ▸ blockOf P b syn bev' = @Iff.block P.ζ := by
  obtain ⟨hbLen, hreg, hbp, huEq, hni0, hctLen, hIffType0, hIntroType0, hIntroFields0⟩ :=
    iff_block_shape hlay hres hrIff hIffNm
  have huLen : syn.universes.length = 0 := congrArg List.length huEq
  have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := by omega
  -- Dimensions.
  have hnp : bev.fe.np = 2 := by rw [bev.np_eq, hbp]
  have hmc : memberCountT b syn.registry = 1 := by simp [memberCountT, hbLen, hreg]
  have hj0 : ∀ j : Fin (b.types.length + syn.registry.length), j = ⟨0, by omega⟩ :=
    fun j => Fin.ext (by have := j.isLt; simp [hbLen, hreg] at this; omega)
  have har : syn.arity 0 = 0 := by
    have h1 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
    change syn.arity 0 = (b.types[0]'(by omega)).indices at h1
    rw [h1]; exact hni0
  have hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 0 := by
    rw [bev.dims_idx]; exact har
  have hout0 : ctorsOfT syn.outss 0 = 1 := by
    rw [← bev.dims_prim_ctors ⟨0, by omega⟩]; exact hctLen
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  have hnf_c : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
      {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)}
      (hc : c₁.val = c₂.val), (bev.ctor j₁ c₁).nf = (bev.ctor j₂ c₂).nf := by
    intro j₁ j₂ hj c₁ c₂ hc; subst hj; cases Fin.ext hc; rfl
  have hnf0 : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).nf = 2 := by
    have h1 := bev.nf_eq ⟨0, by omega⟩ ⟨0, hc0_b⟩
    have h2 := bev.dims_pub ⟨0, by omega⟩ ⟨0, hc0_b⟩
    have h3 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩).2.2.1
    have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
      Fin.ext rfl
    have h1' : (bev.pubCtor ⟨0, by omega⟩ ⟨0, hc0_b⟩).nf = (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).nf :=
      h1.trans (hnf_c hcast rfl)
    change ((b.types[0]'(by omega)).ctors[0]'hc0_b).fields = _ at h3
    omega
  -- Invert former `bev.fe.A 0`.
  have hformerEq : syn.former ⟨0, by omega⟩ = (b.types[0]'(by omega)).sig.type.toOpen := by
    have hf := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).2.1
    have hcast : (⟨0, by omega⟩ : Fin (memberCountT b syn.registry)) =
        Fin.castAdd syn.registry.length ⟨0, by omega⟩ := Fin.ext rfl
    rw [hcast]; exact hf
  have hsimF : (syn.former ⟨0, by omega⟩).Simple := by
    rw [hformerEq, hIffType0]; exact ⟨trivial, trivial, trivial⟩
  have hformer0 : OpenTerm.close bev.priv (syn.former ⟨0, by omega⟩) =
      .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero)) := by
    rw [hformerEq, OpenTerm.close_toOpen]; exact hIffType0
  have hA0_rd := (bev.reads.1.1 ⟨0, by omega⟩).1
  rw [hformer0] at hA0_rd
  have hA0_eq : bev.fe.A ⟨0, by omega⟩ =
      (huLen.symm ▸ (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)) : Expr P.ζ 0 0)) :=
    iff_former_reads_inv huEq huLen hA0_rd
  let params' : Ctx P.ζ syn.universes.length 0 bev.fe.np :=
    hnp.symm ▸ (huLen.symm ▸ (@Iff.block P.ζ).params)
  let indices' : ∀ j : Fin (b.types.length + syn.registry.length),
      Ctx P.ζ syn.universes.length bev.fe.np (bev.fe.np + bev.fe.nidx j) := fun j =>
    have hj := hj0 j
    have hni_j : bev.fe.nidx j = 0 := hj ▸ hnidx0
    hni_j.symm ▸ (hnp.symm ▸ (huLen.symm ▸ (@Iff.block P.ζ).indices ⟨0, by decide⟩))
  have hconv0 := bev.fe.A_conv ⟨0, by omega⟩
  rw [hA0_eq] at hconv0
  have ⟨hP'_wf, hI'_wf0, hPEq, hIEq0, hLvl0⟩ :=
    iff_former_canon_aux P.wf huLen hnp hnidx0 hconv0
  have hI'_wf : ∀ j, TeleWF P.E (fun _ => True) params' (indices' j) := by
    intro j; rw [hj0 j]; exact hI'_wf0
  have hIEq : ∀ j, CtxEquiv P.E (bev.fe.params ++ bev.fe.indices j) (params' ++ indices' j) := by
    intro j; rw [hj0 j]; exact hIEq0
  -- Invert fields of `syn.fields 0 0` and `syn.pubFields 0 0`.
  have hPlen : syn.P.length = 2 := by
    rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbp]
  have hflen : (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 2 := by
    rw [← bev.dims_ctor]; exact hnf0
  have hOp := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩
  have hexp := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩).1 hreg
  have hexp0 : syn.expandedRoot ⟨0, by omega⟩ ⟨0, hc0_out⟩ =
      ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type.toOpen := by
    simp [hbLen, hctLen] at hexp; exact hexp.symm
  rw [hexp0, hIntroType0] at hOp
  obtain ⟨x0, x1, f0, f1, hPmap, hfieldsEq⟩ :=
    iff_open_fields_inv hPlen hflen hOp.1 hOp.2.1 hOp.2.2.2.2.2.2.1
  have hpubflen : (syn.pubFields ⟨0, by omega⟩ ⟨0, hc0_b⟩).length = 2 := by
    have h1 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩).2.2.1
    change ((b.types[0]'(by omega)).ctors[0]'hc0_b).fields = _ at h1; omega
  have hPubOp := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩
  have hPubEq := hPubOp.2.1
  rw [hPubRoot] at hPubEq
  change ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type.toOpen = _ at hPubEq
  rw [hIntroType0] at hPubEq
  obtain ⟨px0, px1, pf0, pf1, hPmap2, hpubFieldsEq⟩ :=
    iff_open_fields_inv hPlen hpubflen hPubOp.1 hPubEq hPubOp.2.2.2.2.2.1
  have hpxEq : x0 = px0 ∧ x1 = px1 := by
    rw [hPmap] at hPmap2; injection hPmap2 with h1 h2; injection h2 with h3 _; exact ⟨h1, h3⟩
  rcases hpxEq with ⟨rfl, rfl⟩
  have hbind := iff_fields_bind hlay hPmap hfieldsEq
  have hs0 : ∀ s : Fin b.types.length, s = ⟨0, by omega⟩ := fun s => Fin.ext (by have := s.isLt; omega)
  have hk0 : ∀ k : Fin (b.types[(⟨0, by omega⟩ : Fin b.types.length)]).ctors.length, k = ⟨0, hc0_b⟩ :=
    fun k => Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq k.isLt hctLen))
  have hc0 : ∀ c : Fin (ctorsOfT syn.outss (⟨0, by omega⟩ : Fin (memberCountT b syn.registry)).val),
      c = ⟨0, hc0_out⟩ :=
    fun c => Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq c.isLt hout0))
  have hpf : SynProjFree syn bev.priv :=
    iff_synProjFree hlay bev.priv hj0 rfl hc0 hs0 hk0 hbp har hsimF hIntroType0 hfieldsEq
      hpubFieldsEq hbind
  have hsuppNil := iff_suppNil bev hs0 hk0 hpubFieldsEq hPubOp.2.2.2.1 hPmap
  let bev' := bev.withCanonFormers hreg hpf hsuppNil params' hP'_wf hPEq indices' hI'_wf hIEq
  have hP : HEq (blockOf P b syn bev').params (@Iff.block P.ζ).params := by
    change HEq params' (@Iff.block P.ζ).params
    dsimp only [params']
    have hheq : ∀ {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (Γ : Ctx P.ζ a₂ 0 b₂),
        HEq (hb.symm ▸ (ha.symm ▸ Γ) : Ctx P.ζ a₁ 0 b₁) Γ := by
      intro a₁ a₂ b₁ b₂ ha hb Γ; subst ha; subst hb; exact HEq.rfl
    exact hheq huLen hnp (@Iff.block P.ζ).params
  have hI : HEq ((blockOf P b syn bev').indices ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hbLen.symm⟩)
      ((@Iff.block P.ζ).indices ⟨0, by decide⟩) := by
    have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
      Fin.ext rfl
    change HEq (indices' (Fin.castAdd syn.registry.length ⟨0, by omega⟩)) ((@Iff.block P.ζ).indices ⟨0, by decide⟩)
    rw [hcast]; dsimp only [indices']
    have hheq : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
        (Γ : Ctx P.ζ a₂ b₂ (b₂ + c₂)),
        HEq (hc.symm ▸ (hb.symm ▸ (ha.symm ▸ Γ)) : Ctx P.ζ a₁ b₁ (b₁ + c₁)) Γ := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc Γ; subst ha; subst hb; subst hc; exact HEq.rfl
    exact hheq huLen hnp hnidx0 ((@Iff.block P.ζ).indices ⟨0, by decide⟩)
  have hL : HEq (blockOf P b syn bev').level (@Iff.block P.ζ).level := by
    change HEq bev.fe.level (Level.zero : Level 0)
    rw [hLvl0]
    have hheq : ∀ {a₁ a₂ : Nat} (ha : a₁ = a₂), HEq (Level.zero : Level a₁) (Level.zero : Level a₂) := by
      intro a₁ a₂ ha; subst ha; exact HEq.rfl
    exact hheq huLen
  have hPnd : x0 ≠ x1 := by
    have hnd := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hPmap] at hnd
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
    exact hnd.1
  exact ⟨bev', iff_block_canon_of_ev hlay bev' hbLen hreg hmc huLen hnp hctLen hc0_out hnidx0 hPnd hPmap
    hfieldsEq hbind hP hI hL⟩

/-- Canonical `Nonempty` former inversion over arbitrary `(nl, np, ni)`. -/
private theorem nonempty_former_canon_aux {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {nl np ni : Nat} (hnl : nl = 1) (hnp : np = 1) (hni : ni = 0)
    {Ps : Ctx ζ nl 0 np} {Is : Ctx ζ nl np (np + ni)} {L uA : Level nl}
    (hconv : E[.nil] ⊢ (hnl.symm ▸ (.forallE (.sort (.param ⟨0, by decide⟩)) (.sort .zero) :
      Expr ζ 1 0)) ≡ (Ps ++ Is).pi (.sort L) : .sort uA) :
    let Ps' : Ctx ζ nl 0 np := hnp.symm ▸ (hnl.symm ▸ (@Nonempty.block ζ).params)
    let Is' : Ctx ζ nl np (np + ni) := hni.symm ▸ (hnp.symm ▸ (hnl.symm ▸ (@Nonempty.block ζ).indices ⟨0, by decide⟩))
    TeleWF E (fun _ => True) .nil Ps' ∧ TeleWF E (fun _ => True) Ps' Is' ∧
    CtxEquiv E Ps Ps' ∧ CtxEquiv E (Ps ++ Is) (Ps' ++ Is') ∧ L = .zero := by
  subst hnl; subst hnp; subst hni
  have hle : ∀ {a b : Nat}, Ctx ζ 1 a b → a ≤ b := by
    intro a b Δ; induction Δ with | nil => exact le_rfl | snoc _ _ ih => omega
  cases Ps with | snoc Ps0 P0 =>
  cases Ps0 with
  | nil =>
  cases Is with
  | snoc _ _ => exact absurd (hle ‹_›) (by omega)
  | nil =>
  dsimp only [Ctx.pi] at hconv
  have h0 : E[.nil] ⊢ .forallE (.sort (.param ⟨0, by decide⟩)) (.sort .zero) ≡
      .forallE P0 (.sort L) typ := .ofDefEq hconv
  have ⟨hP0, hR1⟩ := TypeEq.forallE_inj hE .nil h0
  have hwf1 : E[(Nonempty.block (ζ := ζ)).params] ⊢ ok := TeleWF.appendCtxWF (Nonempty.wf E).params .nil
  have hLvl : Level.zero = L := TypeEq.sort_inj hE hwf1 hR1
  have hEqP : CtxEquiv E (Nonempty.block (ζ := ζ)).params (Ctx.nil.snoc P0) := .snoc .nil hP0
  exact ⟨(Nonempty.wf E).params, (Nonempty.wf E).indices ⟨0, by decide⟩,
    ctxEquiv_symm hEqP, ctxEquiv_symm hEqP, hLvl.symm⟩

/-- Invert `bindRaw` on `Nonempty.intro`'s canonical type: extracts the single field `.free x0`. -/
private theorem nonempty_open_fields_inv {uLvl : Name}
    {P params fields : List OpenBinderT} {ret : OpenTerm}
    (hPlen : P.length = 1) (hflen : fields.length = 1)
    (hpmap : params.map Prod.fst = P.map Prod.fst)
    (hrootEq : (.pi (.sort (.param uLvl)) (.pi (.bound 0) (.app (.const (.name `Nonempty) ([.param uLvl])) (.bound 1)))) =
      OpenTermH.bindRaw false params (OpenTermH.bindRaw false fields ret))
    (hfCl : ∀ f ∈ fields, f.2.ClosedAt 0) :
    ∃ x0 f0, P.map Prod.fst = [x0] ∧ fields = [(f0, .free x0)] := by
  obtain ⟨⟨x0, A0⟩, hPeq⟩ := list_len_one_eq hPlen
  have hcpLen : params.length = 1 := by
    have := congrArg List.length hpmap; simpa [hPlen] using this
  obtain ⟨⟨y0, B0⟩, hcpEq⟩ := list_len_one_eq hcpLen
  obtain ⟨⟨f0, D0⟩, hfeq⟩ := list_len_one_eq hflen
  rw [hPeq, hcpEq] at hpmap
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpmap
  subst hpmap
  rw [hcpEq, hfeq] at hrootEq
  simp only [OpenTermH.bindRaw, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ↓reduceIte,
    OpenTermH.abstractOne, OpenTermH.mapVars, OpenTermH.pi.injEq] at hrootEq
  have hD0Cl : D0.ClosedAt 0 := hfCl (f0, D0) (by rw [hfeq]; exact List.mem_cons_self ..)
  have hD0_eq : D0 = .free y0 := abstractAt_eq_bound_eq hD0Cl hrootEq.2.1.symm
  exact ⟨y0, f0, by rw [hPeq]; rfl, by rw [hfeq, hD0_eq]⟩

/-- Every field of a constructor whose fields are `[(f0, .free x0)]` walks to `.free x0` and exits ordinarily. -/
private theorem nonempty_bind0 {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) {x0 f0 : Nat}
    {j : Fin (memberCountT b syn.registry)} {c : Fin (ctorsOfT syn.outss j.val)}
    (hfieldsEq : syn.fields j c = [(f0, .free x0)]) (g : Fin (syn.fields j c).length) :
    OpenTermH.bindRaw false (syn.args j c g) (syn.tails j c g) = .free x0 ∧
      syn.exits j c g = .ordinary := by
  obtain ⟨hw, hex, _, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c g
  have hdom : ((syn.fields j c)[g.val]'g.isLt).2 = .free x0 := by
    have key : ∀ l : List OpenBinderT, l = [(f0, .free x0)] → ∀ (i : Nat) (hi : i < l.length),
        (l[i]'hi).2 = .free x0 := by
      intro l hl i hi; subst hl
      cases i with
      | zero => rfl
      | succ i => simp at hi
    exact key _ hfieldsEq _ _
  change FieldWalkT _ _ _ _ _ ((syn.fields j c)[g.val]'g.isLt).2 _ _ at hw
  rw [hdom] at hw
  obtain ⟨hargs, hz⟩ := fieldWalkT_free_inv hw
  refine ⟨by rw [hargs, hz]; rfl, ?_⟩
  cases hEx : syn.exits j c g with
  | ordinary => rfl
  | recursive t idx =>
    rw [hEx] at hex; obtain ⟨_, _, hsp, _, _⟩ := hex
    rw [hz] at hsp; simp [OpenTermH.spine] at hsp

/-- The canonical `Nonempty` former type reads as `Sort u → Prop`. -/
private theorem nonempty_former_reads {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {u : Name} {ps : List Name} {hnd : ps.Nodup} (hps : ps = [u]) (hlen : ps.length = 1)
    {e : Expr ζ ps.length 0}
    (hRd : Reads E .all ρ ps hnd .nil (fun _ => none) (.pi (.sort (.param u)) (.sort .zero)) e) :
    e = hlen.symm ▸ (.forallE (.sort (.param ⟨0, by decide⟩)) (.sort .zero) : Expr ζ 1 0) := by
  subst hps
  cases hRd with
  | pi h1 h2 =>
    cases h1 with
    | sort hu1 =>
      cases h2 with
      | sort hu0 =>
        rw [ulevel_denotes_param_singleton hu1, ulevel_denotes_zero hu0]

/-- `ReservedOK` at a row named `Nonempty`. -/
private theorem nonempty_canon_reservedOK {rows : List Row} {r : Row}
    (h : ReservedOK rows r) (hn : r.name = `Nonempty) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    (∃ rec refl res idx, r.kind = .former 1 0 ([`Nonempty.intro]) rec refl 0 ([`Nonempty]) res idx) ∧
    r.type = expectedType `Nonempty r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `SynProjFree` for a block laid out as the reserved `Nonempty`. -/
private theorem nonempty_synProjFree {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (priv : Nat → Name) {u : Name} {x0 pf0 f0 : Nat}
    (hbLen : b.types.length = 1) (hreg : syn.registry = []) (hmc : memberCountT b syn.registry = 1)
    (hnp_eq : 1 = b.params) (hni_eq : 0 = (b.types[0]'(by omega)).indices)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1)
    (hout0 : ctorsOfT syn.outss 0 = 1) (hc0_out : 0 < ctorsOfT syn.outss 0) (hc0_b : 0 < (b.types[0]'(by omega)).ctors.length)
    (hNeType0 : (b.types[0]'(by omega)).sig.type = .pi (.sort (.param u)) (.sort .zero))
    (hIntroType0 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type =
      .pi (.sort (.param u)) (.pi (.bound 0) (.app (.const `Nonempty ([.param u])) (.bound 1))))
    (hflen : (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 1)
    (hfieldsEq : syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩ = [(f0, .free x0)])
    (hpubFieldsEq : syn.pubFields ⟨0, by omega⟩ ⟨0, hc0_b⟩ = [(pf0, .free x0)]) :
    SynProjFree syn priv := by
  have hj0 : ∀ j : Fin (b.types.length + syn.registry.length), j = ⟨0, by omega⟩ :=
    fun j => Fin.ext (by have := j.isLt; simp [hbLen, hreg] at this; omega)
  have hPlen : syn.P.length = 1 := by
    rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hnp_eq]
  have hOp := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩
  have hpubflen : (syn.pubFields ⟨0, by omega⟩ ⟨0, hc0_b⟩).length = 1 := by rw [hpubFieldsEq]; rfl
  exact {
    fields := fun j c g => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      have hg0 : g.val = 0 := by have := g.isLt; omega
      have : ((syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩)[g.val]'g.isLt).2 = .free x0 := by simp [hfieldsEq, hg0]
      change (OpenTerm.close priv ((syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩)[g.val]'g.isLt).2).ProjFree
      rw [this]; trivial
    unannotated := fun j c g hu => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      have hunLen : (syn.unannotated ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 1 := by
        rw [hOp.2.2.1, hflen]
      have hg0 : g = 0 := by omega
      subst hg0
      have hgLtF : 0 < (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length := by omega
      have hun := hOp.2.2.2.1 ⟨0, hgLtF⟩ hu
      have hfg : ((syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩)[0]'hgLtF).2 = .free x0 := by simp [hfieldsEq]
      change UnannotatesT _ _ ((syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩)[0]'hgLtF).2 _ at hun
      rw [hfg] at hun; rw [unannotatesT_free_inv hun]; trivial
    exits := fun j c g => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      have hb := nonempty_bind0 hlay hfieldsEq g
      rw [hb.2, hb.1]; trivial
    ret := fun j c i hi => by
      have := hj0 j; subst this
      have hc0 : c = ⟨0, hc0_out⟩ := Fin.ext (by have := c.isLt; change c.val < ctorsOfT syn.outss 0 at this; change c.val = 0; omega)
      subst hc0
      obtain ⟨_, idx, _, hsp, hlen, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩
      have har : syn.arity 0 = 0 := by
        have h1 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
        change syn.arity 0 = (b.types[0]'(by omega)).indices at h1
        rw [h1]; exact hni_eq.symm
      rw [hsp] at hi
      dsimp only at hi hlen
      rw [List.drop_left' (by simp [OpenTermH.vars, hPlen, ← hnp_eq])] at hi
      omega
    pubUnann := fun s c doms hdoms g hg u hu => by
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
      subst hs0
      have hc0 : c = ⟨0, hc0_b⟩ := Fin.ext (by have := c.isLt; change c.val < (b.types[0]'(by omega)).ctors.length at this; change c.val = 0; omega)
      subst hc0
      rw [hPubRoot] at hdoms
      change openPiDoms _ ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type.toOpen = _ at hdoms
      rw [hIntroType0] at hdoms
      have hbp1 : b.params = 1 := hnp_eq.symm
      have hsum : b.params + (syn.pubFields ⟨0, by omega⟩ ⟨0, hc0_b⟩).length = 2 := by omega
      rw [hsum] at hdoms
      simp only [openPiDoms, Term.toOpen, Option.map_some] at hdoms
      injection hdoms with hdeq
      subst hdeq
      simp only [List.length_cons, List.length_nil] at hg
      have hg0 : g = 0 := by omega
      subst hg0
      simp only [hbp1, List.getElem_cons_succ, List.getElem_cons_zero] at hu
      have hun : u = .bound 0 := by
        cases hu with
        | done => rfl
        | strip hga _ => simp [OpenTerm.gadgetArg, OpenTermH.spine] at hga
      rw [hun]; trivial
    genP := fun i hi => by
      obtain ⟨_, _, hgsAll, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgs := (hgsAll ⟨0, by omega⟩).2.2.1
      obtain ⟨P', idx', l', _, hP'eq, _, hto⟩ := hgs
      have hP'eq := hP'eq rfl
      have hsimF : (syn.former ⟨0, by omega⟩).Simple := by
        have hf := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).2.1
        have hcast : (⟨0, by omega⟩ : Fin (memberCountT b syn.registry)) =
            Fin.castAdd syn.registry.length ⟨0, by omega⟩ := Fin.ext rfl
        rw [hcast, hf]; change (b.types[0]'(by omega)).sig.type.toOpen.Simple
        rw [hNeType0]; exact ⟨trivial, trivial⟩
      have hmem : syn.genP[i] ∈ P'.map OpenBinderT.toGen := by rw [hP'eq]; exact List.getElem_mem hi
      obtain ⟨b0, hb0, hbe⟩ := List.mem_map.mp hmem
      rw [← hbe]
      exact openTerm_simple_toGen_close_projFree priv
        (formerOpensT_simple_binders hto hsimF b0 (List.mem_append_left _ hb0))
    genIdx := fun j i hi => by
      have := hj0 j; subst this
      obtain ⟨_, _, hgsAll, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgs := (hgsAll ⟨0, by omega⟩).2.2.1
      obtain ⟨P', idx', l', _, _, hI'eq, hto⟩ := hgs
      have hsimF : (syn.former ⟨0, by omega⟩).Simple := by
        have hf := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).2.1
        have hcast : (⟨0, by omega⟩ : Fin (memberCountT b syn.registry)) =
            Fin.castAdd syn.registry.length ⟨0, by omega⟩ := Fin.ext rfl
        rw [hcast, hf]; change (b.types[0]'(by omega)).sig.type.toOpen.Simple
        rw [hNeType0]; exact ⟨trivial, trivial⟩
      have hmem : (syn.genSorts ⟨0, by omega⟩).indices[i] ∈ idx'.map OpenBinderT.toGen := by
        rw [hI'eq]; exact List.getElem_mem hi
      obtain ⟨b0, hb0, hbe⟩ := List.mem_map.mp hmem
      rw [← hbe]
      exact openTerm_simple_toGen_close_projFree priv
        (formerOpensT_simple_binders hto hsimF b0 (List.mem_append_right _ hb0))
    pubFields := fun s c g x dom hget => by
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
      subst hs0
      have hc0 : c = ⟨0, hc0_b⟩ := Fin.ext (by have := c.isLt; change c.val < (b.types[0]'(by omega)).ctors.length at this; change c.val = 0; omega)
      subst hc0
      rw [hpubFieldsEq] at hget
      rcases (by omega : g = 0 ∨ g ≥ 1) with rfl | hg1
      · simp at hget; rcases hget with ⟨_, rfl⟩; trivial
      · have hnone : ([(pf0, OpenTermH.free x0)] : List OpenBinderT)[g]? = none := List.getElem?_eq_none (by simp; omega)
        rw [hnone] at hget; cases hget
  }

/-- Syntactic field facts for a block laid out as the reserved `Nonempty`. -/
private theorem nonempty_syn_fields {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) {u : Name}
    (hbLen : b.types.length = 1) (hreg : syn.registry = []) (hmc : memberCountT b syn.registry = 1)
    (hnp_eq : 1 = b.params) (hni_eq : 0 = (b.types[0]'(by omega)).indices)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1)
    (hout0 : ctorsOfT syn.outss 0 = 1) (hc0_out : 0 < ctorsOfT syn.outss 0) (hc0_b : 0 < (b.types[0]'(by omega)).ctors.length)
    (hNeType0 : (b.types[0]'(by omega)).sig.type = .pi (.sort (.param u)) (.sort .zero))
    (hIntroType0 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type =
      .pi (.sort (.param u)) (.pi (.bound 0) (.app (.const `Nonempty ([.param u])) (.bound 1))))
    (hIntroFields0 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).fields = 1)
    (hflen : (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 1) :
    ∃ x0 f0 : Nat, syn.P.map Prod.fst = [x0] ∧ syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩ = [(f0, .free x0)] ∧
      ∀ priv, SynProjFree syn priv := by
  have hPlen : syn.P.length = 1 := by
    rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hnp_eq]
  have hOp := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩
  have hexp := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_out⟩).1 hreg
  have hexp0 : syn.expandedRoot ⟨0, by omega⟩ ⟨0, hc0_out⟩ =
      ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type.toOpen := by
    simp [hbLen, hctLen] at hexp; exact hexp.symm
  rw [hexp0, hIntroType0] at hOp
  obtain ⟨x0, f0, hPmap, hfieldsEq⟩ :=
    nonempty_open_fields_inv hPlen hflen hOp.1 hOp.2.1 hOp.2.2.2.2.2.2.1
  have hpubflen : (syn.pubFields ⟨0, by omega⟩ ⟨0, hc0_b⟩).length = 1 := by
    have h1 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩).2.2.1
    change ((b.types[0]'(by omega)).ctors[0]'hc0_b).fields = _ at h1; omega
  have hPubOp := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩
  have hPubEq := hPubOp.2.1
  rw [hPubRoot] at hPubEq
  change ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type.toOpen = _ at hPubEq
  rw [hIntroType0] at hPubEq
  obtain ⟨px0, pf0, hPmap2, hpubFieldsEq⟩ :=
    nonempty_open_fields_inv hPlen hpubflen hPubOp.1 hPubEq hPubOp.2.2.2.2.2.1
  have hpxEq : x0 = px0 := by rw [hPmap] at hPmap2; injection hPmap2
  subst hpxEq
  exact ⟨x0, f0, hPmap, hfieldsEq, fun priv => nonempty_synProjFree hlay priv hbLen hreg hmc hnp_eq hni_eq
    hctLen hout0 hc0_out hc0_b hNeType0 hIntroType0 hflen hfieldsEq hpubFieldsEq⟩

/-- `blockSig = Nonempty.sig` for a `Nonempty`-shaped block evidence: one sort without indices and one
constructor with a single ordinary field over one parameter. -/
private theorem nonempty_blockSig {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (huLen : syn.universes.length = 1) (hbLen : b.types.length = 1) (hreg : syn.registry = [])
    (hmc : memberCountT b syn.registry = 1)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1) (hout0 : ctorsOfT syn.outss 0 = 1)
    (hnp : bev.fe.np = 1) (hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 0)
    (hordLen0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).ordFields.length = 1)
    (hrecLen0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).recFields.length = 0) :
    blockSig P b syn bev = Nonempty.sig := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  refine indSig_eq_of_flat' huLen hnp hbLen (by simp [hreg]) rfl
    (fun s₁ s₂ _ => by
      have hs1 : s₁ = ⟨0, by omega⟩ := Fin.ext (by have := s₁.isLt; dsimp [blockSig] at this; change s₁.val = 0; omega)
      rw [hs1]; change bev.fe.nidx (Fin.castAdd syn.registry.length ⟨0, by omega⟩) = 0
      have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [hcast]; exact hnidx0)
    (fun s₁ s₂ _ => by
      have hs1 : s₁ = ⟨0, by omega⟩ := Fin.ext (by have := s₁.isLt; dsimp [blockSig] at this; change s₁.val = 0; omega)
      rw [hs1]; exact hctLen)
    (fun s₁ s₂ _ c₁ c₂ _ => by
      have hs1 : s₁ = ⟨0, by omega⟩ := Fin.ext (by have := s₁.isLt; dsimp [blockSig] at this; change s₁.val = 0; omega)
      have hc1 : c₁.val = 0 := by
        have := c₁.isLt; dsimp [blockSig] at this
        have hEqB : b.types[s₁.val] = b.types[0] := by congr 1; exact congrArg Fin.val hs1
        have : (b.types[s₁.val]).ctors.length = 1 := by rw [hEqB]; exact hctLen
        omega
      have hcast : Fin.castAdd syn.registry.length s₁ = ⟨0, by omega⟩ := Fin.ext (by simp [hs1])
      have hord_c : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
          {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)}
          (hc : c₁.val = c₂.val),
          (bev.ctor j₁ c₁).ordFields.length = (bev.ctor j₂ c₂).ordFields.length ∧
          (bev.ctor j₁ c₁).recFields.length = (bev.ctor j₂ c₂).recFields.length := by
        intro j₁ j₂ hj c₁ c₂ hc; subst hj; have : c₁ = c₂ := Fin.ext hc; subst this; exact ⟨rfl, rfl⟩
      have ⟨h1, h2⟩ := hord_c hcast (c₁ := c₁.cast (bev.dims_prim_ctors s₁)) (c₂ := ⟨0, hc0_out⟩) hc1
      exact ⟨h1.trans hordLen0, h2.trans hrecLen0, rfl⟩)

/-- The ordinary field of a `Nonempty`-shaped block evidence is the parameter `#0`. -/
private theorem nonempty_ordVal {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (bev : BlockEv P b syn) (hlay : BlockLayoutPos P.rows b syn rs)
    (hmc : memberCountT b syn.registry = 1)
    (hout0 : ctorsOfT syn.outss 0 = 1) (hnp : bev.fe.np = 1)
    (hnf0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).nf = 1)
    {x0 f0 : Nat} (hPmap : syn.P.map Prod.fst = [x0])
    (hfieldsEq : syn.fields ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩ = [(f0, .free x0)])
    (f : Fin (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).ordFields.length) :
    (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).ordVal f =
      .var ⟨0, by omega⟩ := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  obtain ⟨_, hord0, hordRd⟩ := ctorEv_all_ordinary bev ⟨0, by omega⟩ ⟨0, hc0_out⟩
    (fun g => (nonempty_bind0 hlay hfieldsEq g).2)
  have hflen : (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 1 := by rw [hfieldsEq]; rfl
  have hf0 : f.val = 0 := by
    have hlen : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields.length = 1 := by
      rw [hord0, List.length_finRange]; exact hnf0
    have := f.isLt; omega
  obtain ⟨_, hRd⟩ := hordRd ⟨0, by omega⟩ f hf0
  rw [(nonempty_bind0 hlay hfieldsEq ⟨0, by omega⟩).1] at hRd
  simp only [OpenTerm.close] at hRd
  generalize he : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordVal f = e at hRd ⊢
  cases hRd with
  | free hmap =>
    rw [hPmap] at hmap
    simp only [localMapT, List.cons_append, List.idxOf?, List.findIdx?_cons,
      beq_self_eq_true, ↓reduceIte] at hmap
    rw [dite_eq_left (by omega)] at hmap
    cases hmap; rfl

/-- The single ordinary field of a `Nonempty`-shaped block evidence matches `Nonempty.intro`'s. -/
private theorem nonempty_ordinary_heq {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (bev : BlockEv P b syn) (hlay : BlockLayoutPos P.rows b syn rs)
    (huLen : syn.universes.length = 1) (hbLen : b.types.length = 1) (hmc : memberCountT b syn.registry = 1)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1) (hout0 : ctorsOfT syn.outss 0 = 1)
    (hnp : bev.fe.np = 1)
    (hordLen0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).ordFields.length = 1)
    (hsig : blockSig P b syn bev = Nonempty.sig)
    (hP : HEq bev.fe.params (@Nonempty.block P.ζ).params)
    (hordVal0 : ∀ f : Fin (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).ordFields.length,
      (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).ordVal f =
        .var ⟨0, by omega⟩)
    (f₁ : Fin ((blockSig P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, by
      change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩).nfields)
    (f₂ : Fin ((@Nonempty.sig).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).nfields) (hfval : f₁.val = f₂.val) :
    HEq (((blockOf P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, by
        change 0 < (b.types[0]'(by omega)).ctors.length; omega⟩).ordinary f₁)
      (((@Nonempty.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinary f₂) := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := by omega
  have hf20 : f₂.val = 0 := by have := f₂.isLt; change f₂.val < 1 at this; omega
  have hf10 : f₁.val = 0 := hfval.trans hf20
  have hf2e : f₂ = ⟨0, by change 0 < 1; decide⟩ := Fin.ext hf20
  subst hf2e
  have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ := Fin.ext rfl
  have hctWF := (blockOf_wf P b syn bev hlay).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, hc0_b⟩
  have hty1 : (((blockOf P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, hc0_b⟩).ordinary f₁).type =
      .var ⟨0, by dsimp [blockSig]; change 0 < bev.fe.np + f₁.val; omega⟩ := by
    have hflt : f₁.val < (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields.length := by omega
    rw [blockOf_ord_type_cast bev hcast (c₂ := ⟨0, hc0_out⟩) rfl (f₂ := ⟨f₁.val, hflt⟩) rfl,
        hordVal0 ⟨f₁.val, hflt⟩, collapseExpr_var_param _ _ (by change 0 < bev.fe.np; omega)]
    rfl
  have htyHEq : HEq (((blockOf P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, hc0_b⟩).ordinary f₁).type
      (((@Nonempty.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinary ⟨0, by decide⟩).type := by
    rw [hty1]
    have : ∀ {a₁ a₂ n₁ n₂ : Nat} (ha : a₁ = a₂) (hn : n₁ = n₂) (h1 : 0 < n₁) (h2 : 0 < n₂),
        HEq (Expr.var (ζ := P.ζ) (ℓ := a₁) (n := n₁) ⟨0, h1⟩)
            (Expr.var (ζ := P.ζ) (ℓ := a₂) (n := n₂) ⟨0, h2⟩) := by
      intro _ _ _ _ ha hn _ _; subst ha; subst hn; exact HEq.rfl
    exact this huLen (by change bev.fe.np + f₁.val = 1 + 0; omega) _ _
  have hctxHEq : HEq ((blockOf P b syn bev).params ++
      ((blockOf P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, hc0_b⟩).ordinaryTeleAux f₁.val f₁.isLt.le)
      (@Nonempty.block P.ζ).params := by
    have h1 := ordinaryTeleAux_zero ((blockOf P b syn bev).ctors ⟨0, by dsimp [blockSig]; omega⟩ ⟨0, hc0_b⟩)
      f₁.isLt.le hf10
    have haux : ∀ {a₁ a₂ b₁ b₂ c₁ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = 0)
        (Γ₁ : Ctx P.ζ a₁ 0 b₁) (Γ₂ : Ctx P.ζ a₂ 0 b₂)
        (Δ₁ : Ctx P.ζ a₁ b₁ (b₁ + c₁)), HEq Γ₁ Γ₂ →
        Δ₁ = (by omega : b₁ = b₁ + c₁) ▸ .nil → HEq (Γ₁ ++ Δ₁) Γ₂ := by
      intro _ _ _ _ _ ha hb hc _ _ _ hG hD; subst ha; subst hb; subst hc; subst hD; exact hG
    exact haux huLen hnp hf10 _ _ _ hP h1
  have hwfCtx2 : P.E[(@Nonempty.block P.ζ).params] ⊢ ok := TeleWF.appendCtxWF (Nonempty.wf P.E).params .nil
  have htrans : ∀ {ι₁ ι₂ : IndSig} {n₁ n₂ : Nat} (hι : ι₁ = ι₂) (hn : n₁ = n₂)
      {Γ₁ : Ctx P.ζ ι₁.nlevels 0 (ι₁.nparams + n₁)} {Γ₂ : Ctx P.ζ ι₂.nlevels 0 (ι₂.nparams + n₂)}
      {e₁ : Expr P.ζ ι₁.nlevels (ι₁.nparams + n₁)} {u₁ : Level ι₁.nlevels},
      HEq Γ₁ Γ₂ → (P.E[Γ₁] ⊢ e₁ : .sort u₁) →
      (P.E[Γ₂] ⊢ (hn ▸ (hι ▸ e₁) : Expr P.ζ ι₂.nlevels (ι₂.nparams + n₂)) : .sort (hι ▸ u₁)) := by
    intro _ _ _ _ hι hn _ _ _ _ hG ht; subst hι; subst hn; cases eq_of_heq hG; exact ht
  have hwfNe := (Nonempty.wf P.E).ctors ⟨0, by decide⟩ ⟨0, by decide⟩
  have hwfNe0 : P.E[(@Nonempty.block P.ζ).params] ⊢
      (((@Nonempty.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinary ⟨0, by decide⟩).type :
      .sort (((@Nonempty.block P.ζ).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).ordinary ⟨0, by decide⟩).level := by
    simpa [Ctor.ordinaryTeleAux] using
      (hwfNe.ordinary (⟨0, by decide⟩ : Fin ((@Nonempty.sig).ctors ⟨0, by decide⟩ ⟨0, by decide⟩).nfields)).1
  exact field_heq_of_typed P.wf hsig hf10
    hwfCtx2 htyHEq (htrans hsig hf10 hctxHEq (hctWF.ordinary f₁).1) hwfNe0

/-- Assemble `blockSig = Nonempty.sig` and `blockOf = Nonempty.block` for a `Nonempty`-shaped block
evidence whose former telescopes and level match `Nonempty`. -/
private theorem nonempty_blockOf_canon {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (bev : BlockEv P b syn) (hlay : BlockLayoutPos P.rows b syn rs)
    (huLen : syn.universes.length = 1) (hbLen : b.types.length = 1) (hreg : syn.registry = [])
    (hmc : memberCountT b syn.registry = 1)
    (hctLen : (b.types[0]'(by omega)).ctors.length = 1) (hout0 : ctorsOfT syn.outss 0 = 1)
    (hnp : bev.fe.np = 1) (hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 0)
    (hnf0 : (bev.ctor ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩).nf = 1)
    {x0 f0 : Nat} (hPmap : syn.P.map Prod.fst = [x0])
    (hfieldsEq : syn.fields ⟨0, by omega⟩ ⟨0, by change 0 < ctorsOfT syn.outss 0; omega⟩ = [(f0, .free x0)])
    (hP : HEq bev.fe.params (@Nonempty.block P.ζ).params)
    (hI : HEq (bev.fe.indices ⟨0, by omega⟩) ((@Nonempty.block P.ζ).indices ⟨0, by decide⟩))
    (hL : bev.fe.level = .zero) :
    ∃ hsig : blockSig P b syn bev = Nonempty.sig, hsig ▸ blockOf P b syn bev = @Nonempty.block P.ζ := by
  have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
  obtain ⟨hrec0, hord0, _⟩ := ctorEv_all_ordinary bev ⟨0, by omega⟩ ⟨0, hc0_out⟩
    (fun g => (nonempty_bind0 hlay hfieldsEq g).2)
  have hrecLen0 : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).recFields.length = 0 := by rw [hrec0]; rfl
  have hordLen0 : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).ordFields.length = 1 := by
    rw [hord0, List.length_finRange]; exact hnf0
  have hsig := nonempty_blockSig bev huLen hbLen hreg hmc hctLen hout0 hnp hnidx0 hordLen0 hrecLen0
  have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ :=
    Fin.ext rfl
  refine ⟨hsig, inductive_heq_of_flat_single hsig hbLen hctLen rfl rfl rfl rfl hP ?_ ?_
    (nonempty_ordinary_heq bev hlay huLen hbLen hmc hctLen hout0 hnp hordLen0 hsig hP
      (nonempty_ordVal bev hlay hmc hout0 hnp hnf0 hPmap hfieldsEq)) ?_⟩
  · change HEq (bev.fe.indices (Fin.castAdd syn.registry.length ⟨0, by omega⟩))
      ((@Nonempty.block P.ζ).indices ⟨0, by decide⟩)
    rw [hcast]; exact hI
  · change HEq bev.fe.level (Level.zero : Level 1)
    rw [hL]
    have hheq : ∀ {a₁ a₂ : Nat} (ha : a₁ = a₂), HEq (Level.zero : Level a₁) (Level.zero : Level a₂) := by
      intro _ _ ha; subst ha; exact HEq.rfl
    exact hheq huLen
  · intro _ i₂ _; exact Fin.elim0 i₂

/-- Canonicalization for reserved `Nonempty` installed in `rs`. -/
theorem nonempty_block_canon {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r)
    {rNe : Row} (hrNe : rNe ∈ rs) (hNeNm : rNe.name = `Nonempty) :
    ∃ bev' : BlockEv P b syn,
      ∃ hsig : blockSig P b syn bev' = Nonempty.sig,
        hsig ▸ blockOf P b syn bev' = @Nonempty.block P.ζ := by
  obtain ⟨_, _, hNePLen, ⟨recF, reflF, resF, idxF, hNeK⟩, hNeTy⟩ :=
    nonempty_canon_reservedOK (hres rNe hrNe) hNeNm
  rcases blockLayoutPos_row_shape hlay hrNe with ⟨sNe, idxL, hNeSig, hNeK2⟩ | ⟨_, _, _, hK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
  · rw [hNeK] at hNeK2
    injection hNeK2 with hnp_eq hni_eq hctors_eq _ _ hreg0 hall_eq _ _
    have hbLen : b.types.length = 1 := by
      have := congrArg List.length hall_eq.symm; simpa using this
    have hreg : syn.registry = [] := List.eq_nil_of_length_eq_zero hreg0.symm
    have hs0 : sNe = ⟨0, by omega⟩ := Fin.ext (by have := sNe.isLt; omega)
    rw [hs0] at hNeSig hni_eq hctors_eq
    have hctLen : (b.types[0]'(by omega)).ctors.length = 1 := by
      have := congrArg List.length hctors_eq.symm; simpa using this
    have huLen : syn.universes.length = 1 := by
      have h1 := (hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.1
      have h2 : (b.types[0]'(by omega)).sig.params = rNe.params := hNeSig.2.1
      rw [← h1, h2]; exact hNePLen
    obtain ⟨u, huEq⟩ := list_len_one_eq huLen
    have hNeType0 : (b.types[0]'(by omega)).sig.type =
        .pi (.sort (.param u)) (.sort .zero) := by
      have h1 := (hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.1
      have h2 : (b.types[0]'(by omega)).sig.params = rNe.params := hNeSig.2.1
      have h3 : (b.types[0]'(by omega)).sig.type = rNe.type := hNeSig.2.2
      rw [h3, hNeTy, ← h2, h1, huEq]; rfl
    have hc0_b : 0 < (b.types[0]'(by omega)).ctors.length := hctLen ▸ Nat.zero_lt_one
    obtain ⟨_, _, rIntro, hrIntroGet, hIntroSig, hIntroK⟩ :=
      blockLayoutPos_ctorRow_of hlay ⟨0, by omega⟩ ⟨0, hc0_b⟩
    have hrIntroMem : rIntro ∈ rs := List.mem_of_getElem? hrIntroGet
    have hIntroNm : rIntro.name = `Nonempty.intro := by
      have h1 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.name = rIntro.name := hIntroSig.1
      have h2 : (b.types[0]'(by omega)).ctors.map (·.sig.name) = [`Nonempty.intro] := hctors_eq.symm
      have h3 := congrArg (fun l => l[0]?) h2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hc0_b, Option.map_some,
        List.getElem?_cons_zero, Option.some.injEq] at h3
      exact h1.symm.trans h3
    have ⟨_, _, _, hIntroK2, hIntroTy⟩ := reservedOK_nonempty_intro (hres rIntro hrIntroMem) hIntroNm
    have hIntroFields0 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).fields = 1 := by
      rw [hIntroK] at hIntroK2; injection hIntroK2
    have hIntroType0 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type =
        .pi (.sort (.param u)) (.pi (.bound 0) (.app (.const `Nonempty ([.param u])) (.bound 1))) := by
      have h1 := ((hlay.2.1 _ (List.getElem_mem (by omega : 0 < b.types.length))).2.2 _
        (List.getElem_mem hc0_b)).2
      have h2 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.params = rIntro.params := hIntroSig.2.1
      have h3 : ((b.types[0]'(by omega)).ctors[0]'hc0_b).sig.type = rIntro.type := hIntroSig.2.2
      rw [h3, hIntroTy, ← h2, h1, huEq]; rfl
    have hnp : bev.fe.np = 1 := by rw [bev.np_eq, ← hnp_eq]
    have hmc : memberCountT b syn.registry = 1 := by simp [memberCountT, hbLen, hreg]
    have hj0 : ∀ j : Fin (b.types.length + syn.registry.length), j = ⟨0, by omega⟩ :=
      fun j => Fin.ext (by have := j.isLt; simp [hbLen, hreg] at this; omega)
    have hnidx0 : bev.fe.nidx ⟨0, by omega⟩ = 0 := by
      rw [bev.dims_idx]
      have h1 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).1
      change syn.arity 0 = (b.types[0]'(by omega)).indices at h1
      rw [h1]; exact hni_eq.symm
    have hout0 : ctorsOfT syn.outss 0 = 1 := by
      rw [← bev.dims_prim_ctors ⟨0, by omega⟩]; exact hctLen
    have hc0_out : 0 < ctorsOfT syn.outss 0 := by omega
    have hnf_c : ∀ {j₁ j₂ : Fin (memberCountT b syn.registry)} (hj : j₁ = j₂)
        {c₁ : Fin (ctorsOfT syn.outss j₁.val)} {c₂ : Fin (ctorsOfT syn.outss j₂.val)}
        (hc : c₁.val = c₂.val), (bev.ctor j₁ c₁).nf = (bev.ctor j₂ c₂).nf := by
      intro j₁ j₂ hj c₁ c₂ hc; subst hj; cases Fin.ext hc; rfl
    have hnf0 : (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).nf = 1 := by
      have h1 := bev.nf_eq ⟨0, by omega⟩ ⟨0, hc0_b⟩
      have h2 := bev.dims_pub ⟨0, by omega⟩ ⟨0, hc0_b⟩
      have h3 := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, hc0_b⟩).2.2.1
      have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ := Fin.ext rfl
      have h1' : (bev.pubCtor ⟨0, by omega⟩ ⟨0, hc0_b⟩).nf = (bev.ctor ⟨0, by omega⟩ ⟨0, hc0_out⟩).nf :=
        h1.trans (hnf_c hcast rfl)
      change ((b.types[0]'(by omega)).ctors[0]'hc0_b).fields = _ at h3
      omega
    have hformer0 : OpenTerm.close bev.priv (syn.former ⟨0, by omega⟩) =
        .pi (.sort (.param u)) (.sort .zero) := by
      have hf := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩).2.1
      have hcast : (⟨0, by omega⟩ : Fin (memberCountT b syn.registry)) =
          Fin.castAdd syn.registry.length ⟨0, by omega⟩ := Fin.ext rfl
      rw [hcast, hf, OpenTerm.close_toOpen]; exact hNeType0
    have hA0_rd := (bev.reads.1.1 ⟨0, by omega⟩).1
    rw [hformer0] at hA0_rd
    have hA0_eq : bev.fe.A ⟨0, by omega⟩ =
        (huLen.symm ▸ (.forallE (.sort (.param ⟨0, by decide⟩)) (.sort .zero) : Expr P.ζ 1 0)) :=
      nonempty_former_reads huEq huLen hA0_rd
    let params' : Ctx P.ζ syn.universes.length 0 bev.fe.np :=
      hnp.symm ▸ (huLen.symm ▸ (@Nonempty.block P.ζ).params)
    let indices' : ∀ j : Fin (b.types.length + syn.registry.length),
        Ctx P.ζ syn.universes.length bev.fe.np (bev.fe.np + bev.fe.nidx j) := fun j =>
      have hj := hj0 j
      have hni_j : bev.fe.nidx j = 0 := hj ▸ hnidx0
      hni_j.symm ▸ (hnp.symm ▸ (huLen.symm ▸ (@Nonempty.block P.ζ).indices ⟨0, by decide⟩))
    have hconv0 := bev.fe.A_conv ⟨0, by omega⟩
    rw [hA0_eq] at hconv0
    have ⟨hP'_wf, hI'_wf0, hPEq, hIEq0, hLvl0⟩ :=
      nonempty_former_canon_aux P.wf huLen hnp hnidx0 hconv0
    have hI'_wf : ∀ j, TeleWF P.E (fun _ => True) params' (indices' j) := by
      intro j; rw [hj0 j]; exact hI'_wf0
    have hIEq : ∀ j, CtxEquiv P.E (bev.fe.params ++ bev.fe.indices j) (params' ++ indices' j) := by
      intro j; rw [hj0 j]; exact hIEq0
    have hflen : (syn.fields ⟨0, by omega⟩ ⟨0, hc0_out⟩).length = 1 := by
      rw [← bev.dims_ctor]; exact hnf0
    obtain ⟨x0, f0, hPmap, hfieldsEq, hpfAll⟩ := nonempty_syn_fields hlay hbLen hreg hmc hnp_eq hni_eq
      hctLen hout0 hc0_out hc0_b hNeType0 hIntroType0 hIntroFields0 hflen
    have hpf := hpfAll bev.priv
    have hsuppNil : ∀ s c, Leap.SessionTheory.Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s →
        ∀ g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf,
          supportFinsT (syn.pubFields s c) g.val = [] := by
      intro s c _ g
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
      subst hs0
      have hc0 : c = ⟨0, hc0_b⟩ := Fin.ext (by have := c.isLt; change c.val < (b.types[0]'(by omega)).ctors.length at this; omega)
      subst hc0
      have hcast : Fin.castAdd syn.registry.length (⟨0, by omega⟩ : Fin b.types.length) = ⟨0, by omega⟩ := Fin.ext rfl
      have hnf_g : (bev.ctor (Fin.castAdd syn.registry.length ⟨0, by omega⟩)
          ((⟨0, hc0_b⟩ : Fin (b.types[0]'(by omega)).ctors.length).cast (bev.dims_prim_ctors ⟨0, by omega⟩))).nf = 1 :=
        (hnf_c hcast rfl).trans hnf0
      have hg0 : g.val = 0 := by omega
      have key : ∀ (n : Nat) (l : List (Fin n)), n = 0 → l = [] := by
        intro n l hn; subst hn
        cases l with
        | nil => rfl
        | cons a _ => exact a.elim0
      exact key _ _ hg0
    let bev' := bev.withCanonFormers hreg hpf hsuppNil params' hP'_wf hPEq indices' hI'_wf hIEq
    have hP : HEq bev'.fe.params (@Nonempty.block P.ζ).params := by
      change HEq params' (@Nonempty.block P.ζ).params; dsimp only [params']
      have hheq : ∀ {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (Γ : Ctx P.ζ a₂ 0 b₂),
          HEq (hb.symm ▸ (ha.symm ▸ Γ) : Ctx P.ζ a₁ 0 b₁) Γ := by
        intro _ _ _ _ ha hb _; subst ha; subst hb; exact HEq.rfl
      exact hheq huLen hnp (@Nonempty.block P.ζ).params
    have hI : HEq (bev'.fe.indices ⟨0, by omega⟩) ((@Nonempty.block P.ζ).indices ⟨0, by decide⟩) := by
      change HEq (indices' ⟨0, by omega⟩) ((@Nonempty.block P.ζ).indices ⟨0, by decide⟩)
      dsimp only [indices']
      have hheq : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
          (Γ : Ctx P.ζ a₂ b₂ (b₂ + c₂)),
          HEq (hc.symm ▸ (hb.symm ▸ (ha.symm ▸ Γ)) : Ctx P.ζ a₁ b₁ (b₁ + c₁)) Γ := by
        intro _ _ _ _ _ _ ha hb hc _; subst ha; subst hb; subst hc; exact HEq.rfl
      exact hheq huLen hnp hnidx0 ((@Nonempty.block P.ζ).indices ⟨0, by decide⟩)
    exact ⟨bev', nonempty_blockOf_canon bev' hlay huLen hbLen hreg hmc hctLen hout0 hnp hnidx0 hnf0
      hPmap hfieldsEq hP hI hLvl0⟩
  · rw [hNeK] at hK; cases hK
  · rw [hNeK] at hK; cases hK

open Classical in
/-- Canonicalized `BlockEv`: normalizes the former telescope on canonical `Eq`, `Iff`, and `Nonempty`
blocks, and returns `bev` unchanged on every other block (in particular every nested block). -/
noncomputable def canonBlockEv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn) : BlockEv P b syn :=
  if h1 : ∃ eqName, HasCanonicalEqAt eqName rs then
    (eq_block_canon bev hlay h1.choose_spec).choose
  else if h2 : ∃ r ∈ rs, r.name = `Iff then
    (iff_block_canon bev hlay hres h2.choose_spec.1 h2.choose_spec.2).choose
  else if h3 : ∃ r ∈ rs, r.name = `Nonempty then
    (nonempty_block_canon bev hlay hres h3.choose_spec.1 h3.choose_spec.2).choose
  else
    bev

/-- Helper: `HasCanonicalEqAt` forces `(b.params, indices 0, registry) = (2, 1, [])`. -/
private theorem canon_eq_dims {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) {eqName : Name} (heq : HasCanonicalEqAt eqName rs) :
    b.params = 2 ∧ syn.registry = [] ∧ ∃ h0 : 0 < b.types.length, (b.types[0]'h0).indices = 1 := by
  obtain ⟨rEq, _, hrEq, _, _, _, ⟨_, _, _, _, hEqK⟩, _, _, _, _⟩ := heq
  rcases blockLayoutPos_row_shape hlay hrEq with ⟨sEq, _, _, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
  · rw [hEqK] at hK2
    injection hK2 with hnp hni _ _ _ hreg hall _ _
    have hbLen : b.types.length = 1 := by have := congrArg List.length hall.symm; simpa using this
    have hs0 : sEq = ⟨0, by omega⟩ := Fin.ext (by have := sEq.isLt; omega)
    rw [hs0] at hni
    exact ⟨hnp.symm, List.eq_nil_of_length_eq_zero hreg.symm, by omega, hni.symm⟩
  · rw [hEqK] at hK2; cases hK2
  · rw [hEqK] at hK2; cases hK2

/-- Helper: reserved `Iff` forces `(b.params, indices 0, registry) = (2, 0, [])`. -/
private theorem canon_iff_dims {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (hres : ∀ r ∈ rs, ReservedOK rows₀ r)
    {r : Row} (hr : r ∈ rs) (hnm : r.name = `Iff) :
    b.params = 2 ∧ syn.registry = [] ∧ ∃ h0 : 0 < b.types.length, (b.types[0]'h0).indices = 0 := by
  have hok := hres r hr; simp [-Bool.exists_bool, -List.length_eq_zero_iff, ReservedOK, hnm] at hok
  obtain ⟨_, _, _, ⟨_, _, _, _, hK⟩, _⟩ := hok
  rcases blockLayoutPos_row_shape hlay hr with ⟨s, _, _, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
  · rw [hK] at hK2
    injection hK2 with hnp hni _ _ _ hreg hall _ _
    have hbLen : b.types.length = 1 := by have := congrArg List.length hall.symm; simpa using this
    have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
    rw [hs0] at hni
    exact ⟨hnp.symm, List.eq_nil_of_length_eq_zero hreg.symm, by omega, hni.symm⟩
  · rw [hK] at hK2; cases hK2
  · rw [hK] at hK2; cases hK2

/-- Helper: reserved `Nonempty` forces `(b.params, indices 0, registry) = (1, 0, [])`. -/
private theorem canon_nonempty_dims {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (hres : ∀ r ∈ rs, ReservedOK rows₀ r)
    {r : Row} (hr : r ∈ rs) (hnm : r.name = `Nonempty) :
    b.params = 1 ∧ syn.registry = [] ∧ ∃ h0 : 0 < b.types.length, (b.types[0]'h0).indices = 0 := by
  have hok := hres r hr; simp [-Bool.exists_bool, -List.length_eq_zero_iff, ReservedOK, hnm] at hok
  obtain ⟨_, _, _, ⟨_, _, _, _, hK⟩, _⟩ := hok
  rcases blockLayoutPos_row_shape hlay hr with ⟨s, _, _, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
  · rw [hK] at hK2
    injection hK2 with hnp hni _ _ _ hreg hall _ _
    have hbLen : b.types.length = 1 := by have := congrArg List.length hall.symm; simpa using this
    have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by have := s.isLt; omega)
    rw [hs0] at hni
    exact ⟨hnp.symm, List.eq_nil_of_length_eq_zero hreg.symm, by omega, hni.symm⟩
  · rw [hK] at hK2; cases hK2
  · rw [hK] at hK2; cases hK2

theorem canonBlockEv_of_registry_ne_nil (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn)
    (hne : syn.registry ≠ []) :
    canonBlockEv P b syn hlay hres bev = bev := by
  unfold canonBlockEv
  have h1 : ¬ ∃ eqName, HasCanonicalEqAt eqName rs := fun ⟨_, heq⟩ => hne (canon_eq_dims hlay heq).2.1
  have h2 : ¬ ∃ r ∈ rs, r.name = `Iff := fun ⟨_, hr, hnm⟩ => hne (canon_iff_dims hlay hres hr hnm).2.1
  have h3 : ¬ ∃ r ∈ rs, r.name = `Nonempty := fun ⟨_, hr, hnm⟩ => hne (canon_nonempty_dims hlay hres hr hnm).2.1
  simp [h1, h2, h3]

theorem canonBlockEv_eq_block (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn)
    {eqName : Name} (heq : HasCanonicalEqAt eqName rs) :
    let bev' := canonBlockEv P b syn hlay hres bev
    ∃ hsig : blockSig P b syn bev' = Eq.sig,
      hsig ▸ blockOf P b syn bev' = @Eq.block P.ζ := by
  have h1 : ∃ n, HasCanonicalEqAt n rs := ⟨eqName, heq⟩
  dsimp only; rw [canonBlockEv, dite_eq_left h1]
  exact (eq_block_canon bev hlay h1.choose_spec).choose_spec

theorem canonBlockEv_iff_block (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn)
    {rIff : Row} (hrIff : rIff ∈ rs) (hIffNm : rIff.name = `Iff) :
    let bev' := canonBlockEv P b syn hlay hres bev
    ∃ hsig : blockSig P b syn bev' = Iff.sig,
      hsig ▸ blockOf P b syn bev' = @Iff.block P.ζ := by
  have h1 : ¬ ∃ n, HasCanonicalEqAt n rs := by
    rintro ⟨_, heq⟩
    have ⟨_, _, _, hi1⟩ := canon_eq_dims hlay heq
    have ⟨_, _, _, hi0⟩ := canon_iff_dims hlay hres hrIff hIffNm
    omega
  have h2 : ∃ r ∈ rs, r.name = `Iff := ⟨rIff, hrIff, hIffNm⟩
  dsimp only; rw [canonBlockEv, dite_eq_right h1, dite_eq_left h2]
  exact (iff_block_canon bev hlay hres h2.choose_spec.1 h2.choose_spec.2).choose_spec

theorem canonBlockEv_nonempty_block (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn)
    {rNe : Row} (hrNe : rNe ∈ rs) (hNeNm : rNe.name = `Nonempty) :
    let bev' := canonBlockEv P b syn hlay hres bev
    ∃ hsig : blockSig P b syn bev' = Nonempty.sig,
      hsig ▸ blockOf P b syn bev' = @Nonempty.block P.ζ := by
  have h1 : ¬ ∃ n, HasCanonicalEqAt n rs := by
    rintro ⟨_, heq⟩
    have ⟨hp2, _, _, _⟩ := canon_eq_dims hlay heq
    have ⟨hp1, _, _, _⟩ := canon_nonempty_dims hlay hres hrNe hNeNm
    omega
  have h2 : ¬ ∃ r ∈ rs, r.name = `Iff := by
    rintro ⟨_, hr, hnm⟩
    have ⟨hp2, _, _, _⟩ := canon_iff_dims hlay hres hr hnm
    have ⟨hp1, _, _, _⟩ := canon_nonempty_dims hlay hres hrNe hNeNm
    omega
  have h3 : ∃ r ∈ rs, r.name = `Nonempty := ⟨rNe, hrNe, hNeNm⟩
  dsimp only; rw [canonBlockEv, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  exact (nonempty_block_canon bev hlay hres h3.choose_spec.1 h3.choose_spec.2).choose_spec

/-- `RowsDenote.canonicalEq` for `canonBlockEv`. -/
theorem blockOf_canonicalEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {flagged : List Name} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn) :
    let bev' := canonBlockEv P b syn hlay hres bev
    ∀ eqName, HasCanonicalEqAt eqName (P.rows ++ rs) →
      ∃ ηEq : Head (P.ζ.snoc (.inductive (blockSig P b syn bev'))) (.inductive Eq.sig),
        (blockRoles P b syn bev').coord eqName = some (.ind ηEq ⟨0, by decide⟩) ∧
        ((P.E.snoc (.inductive (blockOf P b syn bev'))).get ηEq).block = Eq.block := by
  intro bev' eqName heq
  obtain ⟨rEq, rRefl, hrEq, hrRefl, hEqNm, hEqPLen, ⟨recF, reflF, resF, idxF, hEqK⟩,
    hReflPLen, hReflK, hEqTy, hReflTy⟩ := heq
  rcases List.mem_append.mp hrEq with hrEqOld | hrEqNew
  · rcases List.mem_append.mp hrRefl with hrReflOld | hrReflNew
    · have heqOld : HasCanonicalEqAt eqName P.rows :=
        ⟨rEq, rRefl, hrEqOld, hrReflOld, hEqNm, hEqPLen, ⟨recF, reflF, resF, idxF, hEqK⟩,
          hReflPLen, hReflK, hEqTy, hReflTy⟩
      obtain ⟨ηEq, hco, hblk⟩ := P.denotes.canonicalEq eqName heqOld
      have hco' := (blockRoles_extends P b syn bev').coord_mono eqName _ hco
      refine ⟨ηEq.there, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hco', ?_⟩
      simp only [Env.get]
      cases hget : P.E.get ηEq with
      | «inductive» I =>
        simp only [hget, Metalean.Entry.block] at hblk
        simp only [Metalean.Entry.map, Metalean.Entry.block, hblk, Eq.block_map]
    · -- Contradiction: `rRefl ∈ rs` has parent `eqName`, so `eqName ∈ rs.map (·.name)`, clashing with `rEq ∈ P.rows`.
      rcases blockLayoutPos_row_shape hlay hrReflNew with ⟨_, _, _, hK⟩ | ⟨s, c, _, hK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
      · rw [hReflK] at hK; cases hK
      · rw [hReflK] at hK; injection hK with heqParent _ _
        obtain ⟨rF, hrFGet, hFSig, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.1 s
        have hFMem : rF ∈ rs := List.mem_of_getElem? hrFGet
        have hFNm : rF.name = eqName := hFSig.1.symm.trans heqParent.symm
        have hmem : eqName ∈ P.rows.map (·.name) := hEqNm ▸ List.mem_map_of_mem hrEqOld
        exact absurd hmem (hFNm ▸ (hfresh.2 rF hFMem).2.1)
      · rw [hReflK] at hK; cases hK
  · rcases List.mem_append.mp hrRefl with hrReflOld | hrReflNew
    · -- Contradiction: `rEq ∈ rs` has ctor `rRefl.name`, so it's in `rs`, clashing with `rRefl ∈ P.rows`.
      rcases blockLayoutPos_row_shape hlay hrEqNew with ⟨s, _, _, hK⟩ | ⟨_, _, _, hK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
      · rw [hEqK] at hK; injection hK with _ _ hctors _ _ _ _ _ _
        have hctLen : (b.types[s]).ctors.length = 1 := by
          have := congrArg List.length hctors.symm; simpa using this
        obtain ⟨_, _, rC, hrCGet, hCSig, _⟩ := blockLayoutPos_ctorRow_of hlay s ⟨0, by omega⟩
        have hCMem : rC ∈ rs := List.mem_of_getElem? hrCGet
        have hCNm : rC.name = rRefl.name := by
          have h1 : ((b.types[s]).ctors[0]'(by omega)).sig.name = rC.name := hCSig.1
          have h2 := congrArg (fun l => l[0]?) hctors.symm
          simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : 0 < (b.types[s]).ctors.length),
            Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at h2
          exact h1.symm.trans h2
        exact absurd (List.mem_map_of_mem hrReflOld) (hCNm ▸ (hfresh.2 rC hCMem).2.1)
      · rw [hEqK] at hK; cases hK
      · rw [hEqK] at hK; cases hK
    · have heqNew : HasCanonicalEqAt eqName rs :=
        ⟨rEq, rRefl, hrEqNew, hrReflNew, hEqNm, hEqPLen, ⟨recF, reflF, resF, idxF, hEqK⟩,
          hReflPLen, hReflK, hEqTy, hReflTy⟩
      obtain ⟨hsig, hblk⟩ := canonBlockEv_eq_block P b syn hlay hres bev heqNew
      rcases blockLayoutPos_row_shape hlay hrEqNew with ⟨sEq, _, hEqSig, hEqK2⟩ | ⟨_, _, _, hK⟩ | ⟨_, _, _, _, _, _, _, hK⟩
      · rw [hEqK] at hEqK2; injection hEqK2 with _ _ _ _ _ _ hall _ _
        have hbLen : b.types.length = 1 := by have := congrArg List.length hall.symm; simpa using this
        have hs0 : sEq = ⟨0, by omega⟩ := Fin.ext (by have := sEq.isLt; omega)
        have hco : (blockRoles P b syn bev').coord eqName = some (.ind .here sEq) := by
          rw [← hEqNm, ← hEqSig.1]; exact blockRoles_coord_former P b syn bev' hlay sEq
        exact exists_here_of_block_eq bev' (@Eq.block) (fun p => Eq.block_map p) hsig hblk
          (congrArg Fin.val hs0) hco
      · rw [hEqK] at hK; cases hK
      · rw [hEqK] at hK; cases hK

/-- Helper: lift `ρ.head n [] = some t` across `blockRoles_extends`. -/
private theorem blockRoles_head_nil_mono (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (n : Name) {t : Expr P.ζ 0 0}
    (h : P.ρ.head n List.nil = some t) :
    (blockRoles P b syn bev).head n List.nil =
      some (t.map (Env.Prefix.step (E₁ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl).sigs) :=
  Roles.head_map (blockRoles_extends P b syn bev) h

/-- Helper: a row in `rs` whose type is `.const hd List.nil` has `ρ₁.head r.name List.nil = some t` with
`E₁[.nil] ⊢ t : hdT` where `ρ₁.head hd List.nil = some hdT`. -/
private theorem rowReadsT_const_nil_typed {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {r : Row} (hr : RowReadsT E ρ r)
    {hd : Name} (hps : r.params = []) (hty : r.type = .const hd List.nil) :
    ∃ (t hdT : Expr ζ 0 0), ρ.head r.name List.nil = some t ∧ ρ.head hd List.nil = some hdT ∧
      (E[.nil] ⊢ t : hdT) := by
  cases r with | mk nm ps k ty u p =>
  dsimp only at hps hty hr; subst hps
  obtain ⟨rc, hnd, ty₀, _, hco, hRd, _, _, hden, _, _, _, _, _⟩ := hr
  rw [hty] at hRd
  obtain ⟨hdT, hhd, htyEq⟩ : ∃ hdT : Expr ζ 0 0, ρ.head hd List.nil = some hdT ∧ ty₀ = hdT.wkClosed := by
    cases hRd with
    | const hlu hhd => cases hlu; exact ⟨_, hhd, rfl⟩
  obtain ⟨t, htDen, htTy⟩ := hden List.nil rfl
  rw [htyEq] at htTy
  have hwk0 : (hdT.wkClosed : Expr ζ 0 0) = hdT := rfl
  have htyInst : (hdT.wkClosed : Expr ζ 0 0){fun i : Param ([] : List Name).length => ([] : List (Level 0))[i.val]} = hdT := by
    rw [hwk0]
    have hfn : (fun i : Param ([] : List Name).length => ([] : List (Level 0))[i.val]) = Level.param :=
      funext fun i => Fin.elim0 i
    rw [hfn, Expr.instL_param]
  rw [htyInst] at htTy
  exact ⟨t, hdT, by simp [Roles.head, hco, htDen], hhd, htTy⟩

/-- Helper: a row in `rs` whose type is `.pi (.const hd List.nil) (.const hd List.nil)` has `ρ₁.head r.name List.nil = some t`
with `E₁[.nil] ⊢ t : .forallE hdT hdT.wk`. -/
private theorem rowReadsT_pi_const_nil_typed {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {r : Row} (hr : RowReadsT E ρ r)
    {hd : Name} (hps : r.params = []) (hty : r.type = .pi (.const hd List.nil) (.const hd List.nil)) :
    ∃ (t hdT : Expr ζ 0 0), ρ.head r.name List.nil = some t ∧ ρ.head hd List.nil = some hdT ∧
      (E[.nil] ⊢ t : .forallE hdT hdT.wk) := by
  cases r with | mk nm ps k ty u p =>
  dsimp only at hps hty hr; subst hps
  obtain ⟨rc, hnd, ty₀, _, hco, hRd, _, _, hden, _, _, _, _, _⟩ := hr
  rw [hty] at hRd
  obtain ⟨hdT, hhd1, htyEq⟩ : ∃ hdT : Expr ζ 0 0, ρ.head hd List.nil = some hdT ∧
      ty₀ = .forallE (hdT.wkClosed : Expr ζ 0 0) (hdT.wkClosed : Expr ζ 0 1) := by
    cases hRd with
    | pi h1 h2 =>
      cases h1 with
      | const hlu1 hhd1 =>
        cases hlu1
        cases h2 with
        | const hlu2 hhd2 =>
          cases hlu2
          rw [hhd1] at hhd2
          injection hhd2 with heq
          subst heq
          exact ⟨_, hhd1, rfl⟩
  subst htyEq
  obtain ⟨t, htDen, htTy⟩ := hden List.nil rfl
  have hwk0 : (hdT.wkClosed : Expr ζ 0 0) = hdT := rfl
  have hwk1 : (hdT.wkClosed : Expr ζ 0 1) = hdT.wk := by
    simp only [Expr.wkClosed, Expr.wk, Expr.wkFrom]
  have htyInst : (Expr.forallE (hdT.wkClosed : Expr ζ 0 0) (hdT.wkClosed : Expr ζ 0 1)){fun i : Param ([] : List Name).length => ([] : List (Level 0))[i.val]} =
      Expr.forallE hdT hdT.wk := by
    rw [hwk0, hwk1]
    have hfn : (fun i : Param ([] : List Name).length => ([] : List (Level 0))[i.val]) = Level.param :=
      funext fun i => Fin.elim0 i
    rw [hfn, Expr.instL_param]
  rw [htyInst] at htTy
  exact ⟨t, hdT, by simp [Roles.head, hco, htDen], hhd1, htTy⟩

/-- `ReservedOK` at a row named `Nat`. -/
private theorem reservedRows_ok_nat {rows : List Row} {r : Row} (h : ReservedOK rows r) (hn : r.name = `Nat) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec refl res idx, r.kind = .former 0 0 ([`Nat.zero, `Nat.succ]) rec refl 0 ([`Nat]) res idx) ∧
    r.type = expectedType `Nat r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Nat.zero`. -/
private theorem reservedRows_ok_nat_zero {rows : List Row} {r : Row} (h : ReservedOK rows r)
    (hn : r.name = `Nat.zero) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Nat 0 0 ∧ r.type = expectedType `Nat.zero r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Nat.succ`. -/
private theorem reservedRows_ok_nat_succ {rows : List Row} {r : Row} (h : ReservedOK rows r)
    (hn : r.name = `Nat.succ) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Nat 0 1 ∧ r.type = expectedType `Nat.succ r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Bool`. -/
private theorem reservedRows_ok_bool {rows : List Row} {r : Row} (h : ReservedOK rows r) (hn : r.name = `Bool) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec refl res idx, r.kind = .former 0 0 ([`Bool.false, `Bool.true]) rec refl 0 ([`Bool]) res idx) ∧
    r.type = expectedType `Bool r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Bool.false`. -/
private theorem reservedRows_ok_bool_false {rows : List Row} {r : Row} (h : ReservedOK rows r)
    (hn : r.name = `Bool.false) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Bool 0 0 ∧ r.type = expectedType `Bool.false r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Bool.true`. -/
private theorem reservedRows_ok_bool_true {rows : List Row} {r : Row} (h : ReservedOK rows r)
    (hn : r.name = `Bool.true) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Bool 0 0 ∧ r.type = expectedType `Bool.true r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Eq`. -/
private theorem reservedRows_ok_eq {rows : List Row} {r : Row} (h : ReservedOK rows r) (hn : r.name = `Eq) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    (∃ rec refl res idx, r.kind = .former 2 1 ([`Eq.refl]) rec refl 0 ([`Eq]) res idx) ∧
    r.type = expectedType `Eq r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Eq.refl`. -/
private theorem reservedRows_ok_eq_refl {rows : List Row} {r : Row} (h : ReservedOK rows r)
    (hn : r.name = `Eq.refl) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    r.kind = .ctor `Eq 2 0 ∧ r.type = expectedType `Eq.refl r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Iff`. -/
private theorem reservedRows_ok_iff {rows : List Row} {r : Row} (h : ReservedOK rows r) (hn : r.name = `Iff) :
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec refl res idx, r.kind = .former 2 0 ([`Iff.intro]) rec refl 0 ([`Iff]) res idx) ∧
    r.type = expectedType `Iff r.params := by
  unfold ReservedOK at h; rw [hn] at h; simpa [-List.length_eq_zero_iff] using h

/-- `ReservedOK` at a row named `Quot` or `Quot.mk`. -/
private theorem reservedRows_ok_quot {rows : List Row} {r : Row} (h : ReservedOK rows r)
    (hn : r.name = `Quot ∨ r.name = `Quot.mk) :
    ∃ qk fam eqName, r.kind = .quotient qk fam eqName := by
  unfold ReservedOK at h
  rcases hn with hn | hn <;> rw [hn] at h <;> simp at h <;> exact h.2.2

/-- The two entries of a mapped list that equals a two-element literal. -/
private theorem map_eq_pair_getElem {α β : Type} {f : α → β} {l : List α} {x y : β}
    (h : [x, y] = l.map f) (h0 : 0 < l.length) (h1 : 1 < l.length) :
    f (l[0]'h0) = x ∧ f (l[1]'h1) = y := by
  match l, h with
  | a :: b :: _, h =>
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1.symm, h.2.1.symm⟩

/-- `ReservedRows.nat` for the block extension. -/
private theorem blockOf_reservedRows_nat (P : Pred) (b : BlockDecl) (syn : BlockSyn b) {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn)
    (hmem : `Nat ∈ (P.rows ++ rs).map (·.name)) :
    ∃ natT zeroT succT : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) 0 0,
      (blockRoles P b syn bev).head `Nat List.nil = some natT ∧
      (blockRoles P b syn bev).head `Nat.zero List.nil = some zeroT ∧
      (blockRoles P b syn bev).head `Nat.succ List.nil = some succT ∧
      Defeq (P.E.snoc (.inductive (blockOf P b syn bev))) .nil zeroT zeroT natT ∧
      Defeq (P.E.snoc (.inductive (blockOf P b syn bev))) .nil succT succT (.forallE natT natT.wk) := by
  let preStep : P.E.as ⟶ (P.E.snoc (.inductive (blockOf P b syn bev))).as := Env.Prefix.step .refl
  rw [List.map_append, List.mem_append] at hmem
  rcases hmem with hOld | hNew
  · obtain ⟨natT, zeroT, succT, hN, hZ, hS, hZt, hSt⟩ := P.denotes.reserved.nat hOld
    exact ⟨natT.map preStep.sigs, zeroT.map preStep.sigs, succT.map preStep.sigs,
      blockRoles_head_nil_mono P b syn bev `Nat hN,
      blockRoles_head_nil_mono P b syn bev `Nat.zero hZ,
      blockRoles_head_nil_mono P b syn bev `Nat.succ hS,
      by simpa [Ctx.map] using Defeq.map preStep hZt,
      by
        have h := Defeq.map preStep hSt
        rw [show (Expr.forallE natT natT.wk).map preStep.sigs =
            Expr.forallE (natT.map preStep.sigs) (natT.map preStep.sigs).wk by rw [← Expr.map_wk]; rfl] at h
        exact h⟩
  · have hreadsAll := blockOf_reads_all P b syn bev hlay
    obtain ⟨rNat, hrNat, hNatNm⟩ := List.mem_map.mp hNew
    obtain ⟨_, _, _, ⟨_, _, _, _, hNatK⟩, _⟩ := reservedRows_ok_nat (hres rNat hrNat) hNatNm
    rcases blockLayoutPos_row_shape hlay hrNat with ⟨s, _, _, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
    · rw [hNatK] at hK2; injection hK2 with _ _ hctors _ _ _ _ _ _
      have hctLen : (b.types[s]).ctors.length = 2 := by have := congrArg List.length hctors.symm; simpa using this
      obtain ⟨_, _, rZ, hrZGet, hZSig, _⟩ := blockLayoutPos_ctorRow_of hlay s ⟨0, by omega⟩
      obtain ⟨_, _, rS, hrSGet, hSSig, _⟩ := blockLayoutPos_ctorRow_of hlay s ⟨1, by omega⟩
      have hrZMem : rZ ∈ rs := List.mem_of_getElem? hrZGet
      have hrSMem : rS ∈ rs := List.mem_of_getElem? hrSGet
      have hZNm : rZ.name = `Nat.zero :=
        hZSig.1.symm.trans (map_eq_pair_getElem hctors (by omega) (by omega)).1
      have hSNm : rS.name = `Nat.succ :=
        hSSig.1.symm.trans (map_eq_pair_getElem hctors (by omega) (by omega)).2
      have hokZ := reservedRows_ok_nat_zero (hres rZ hrZMem) hZNm
      have hokS := reservedRows_ok_nat_succ (hres rS hrSMem) hSNm
      have hZps : rZ.params = [] := List.eq_nil_of_length_eq_zero hokZ.2.2.1
      have hSps : rS.params = [] := List.eq_nil_of_length_eq_zero hokS.2.2.1
      have hZty : rZ.type = .const `Nat List.nil := by rw [hokZ.2.2.2.2, hZps]; rfl
      have hSty : rS.type = .pi (.const `Nat List.nil) (.const `Nat List.nil) := by rw [hokS.2.2.2.2, hSps]; rfl
      obtain ⟨zeroT, natT, hZhd, hNhd, hZty'⟩ :=
        rowReadsT_const_nil_typed (hreadsAll rZ (List.mem_append_right _ hrZMem)) hZps hZty
      obtain ⟨succT, natT', hShd, hNhd', hSty'⟩ :=
        rowReadsT_pi_const_nil_typed (hreadsAll rS (List.mem_append_right _ hrSMem)) hSps hSty
      rw [hNhd] at hNhd'; injection hNhd' with hNeq; subst hNeq
      rw [hZNm] at hZhd; rw [hSNm] at hShd
      exact ⟨natT, zeroT, succT, hNhd, hZhd, hShd, hZty', hSty'⟩
    · rw [hNatK] at hK2; cases hK2
    · rw [hNatK] at hK2; cases hK2

/-- `ReservedRows.bool` for the block extension. -/
private theorem blockOf_reservedRows_bool (P : Pred) (b : BlockDecl) (syn : BlockSyn b) {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn)
    (hmem : `Bool ∈ (P.rows ++ rs).map (·.name)) :
    ∃ boolT bt bf : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) 0 0,
      (blockRoles P b syn bev).head `Bool List.nil = some boolT ∧
      (blockRoles P b syn bev).head `Bool.true List.nil = some bt ∧
      (blockRoles P b syn bev).head `Bool.false List.nil = some bf ∧
      Defeq (P.E.snoc (.inductive (blockOf P b syn bev))) .nil bt bt boolT ∧
      Defeq (P.E.snoc (.inductive (blockOf P b syn bev))) .nil bf bf boolT := by
  let preStep : P.E.as ⟶ (P.E.snoc (.inductive (blockOf P b syn bev))).as := Env.Prefix.step .refl
  rw [List.map_append, List.mem_append] at hmem
  rcases hmem with hOld | hNew
  · obtain ⟨boolT, bt, bf, hB, hT, hF, hTt, hFt⟩ := P.denotes.reserved.bool hOld
    exact ⟨boolT.map preStep.sigs, bt.map preStep.sigs, bf.map preStep.sigs,
      blockRoles_head_nil_mono P b syn bev `Bool hB,
      blockRoles_head_nil_mono P b syn bev `Bool.true hT,
      blockRoles_head_nil_mono P b syn bev `Bool.false hF,
      by simpa [Ctx.map] using Defeq.map preStep hTt,
      by simpa [Ctx.map] using Defeq.map preStep hFt⟩
  · have hreadsAll := blockOf_reads_all P b syn bev hlay
    obtain ⟨rB, hrB, hBNm⟩ := List.mem_map.mp hNew
    obtain ⟨_, _, _, ⟨_, _, _, _, hBK⟩, _⟩ := reservedRows_ok_bool (hres rB hrB) hBNm
    rcases blockLayoutPos_row_shape hlay hrB with ⟨s, _, _, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
    · rw [hBK] at hK2; injection hK2 with _ _ hctors _ _ _ _ _ _
      have hctLen : (b.types[s]).ctors.length = 2 := by have := congrArg List.length hctors.symm; simpa using this
      obtain ⟨_, _, rF, hrFGet, hFSig, _⟩ := blockLayoutPos_ctorRow_of hlay s ⟨0, by omega⟩
      obtain ⟨_, _, rT, hrTGet, hTSig, _⟩ := blockLayoutPos_ctorRow_of hlay s ⟨1, by omega⟩
      have hrFMem : rF ∈ rs := List.mem_of_getElem? hrFGet
      have hrTMem : rT ∈ rs := List.mem_of_getElem? hrTGet
      have hFNm : rF.name = `Bool.false :=
        hFSig.1.symm.trans (map_eq_pair_getElem hctors (by omega) (by omega)).1
      have hTNm : rT.name = `Bool.true :=
        hTSig.1.symm.trans (map_eq_pair_getElem hctors (by omega) (by omega)).2
      have hokF := reservedRows_ok_bool_false (hres rF hrFMem) hFNm
      have hokT := reservedRows_ok_bool_true (hres rT hrTMem) hTNm
      have hFps : rF.params = [] := List.eq_nil_of_length_eq_zero hokF.2.2.1
      have hTps : rT.params = [] := List.eq_nil_of_length_eq_zero hokT.2.2.1
      have hFty : rF.type = .const `Bool List.nil := by rw [hokF.2.2.2.2, hFps]; rfl
      have hTty : rT.type = .const `Bool List.nil := by rw [hokT.2.2.2.2, hTps]; rfl
      obtain ⟨bf, boolT, hFhd, hBhd, hFty'⟩ :=
        rowReadsT_const_nil_typed (hreadsAll rF (List.mem_append_right _ hrFMem)) hFps hFty
      obtain ⟨bt, boolT', hThd, hBhd', hTty'⟩ :=
        rowReadsT_const_nil_typed (hreadsAll rT (List.mem_append_right _ hrTMem)) hTps hTty
      rw [hBhd] at hBhd'; injection hBhd' with hBeq; subst hBeq
      rw [hFNm] at hFhd; rw [hTNm] at hThd
      exact ⟨boolT, bt, bf, hBhd, hThd, hFhd, hTty', hFty'⟩
    · rw [hBK] at hK2; cases hK2
    · rw [hBK] at hK2; cases hK2

/-- `ReservedRows.eq` for the canonicalized block extension. -/
private theorem blockOf_reservedRows_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {flagged : List Name} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev bev' : BlockEv P b syn)
    (hbev' : bev' = canonBlockEv P b syn hlay hres bev)
    (rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev'))))
    (hco : (blockRoles P b syn bev').coord `Eq = some rc) :
    ∃ ηEq : Head (P.ζ.snoc (.inductive (blockSig P b syn bev'))) (.inductive Eq.sig),
      rc = .ind ηEq ⟨0, by decide⟩ ∧ ((P.E.snoc (.inductive (blockOf P b syn bev'))).get ηEq).block = Eq.block := by
  have hmem := (blockOf_dom P b syn bev' hlay `Eq).mp ⟨rc, hco⟩
  rw [List.map_append, List.mem_append] at hmem
  rcases hmem with hOld | hNew
  · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom `Eq).mpr hOld
    obtain ⟨ηEq, rfl, hblk⟩ := P.denotes.reserved.eq rc₀ hrc₀
    have hco' := (blockRoles_extends P b syn bev').coord_mono `Eq _ hrc₀
    rw [hco] at hco'; injection hco' with hrcEq
    refine ⟨ηEq.there, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hrcEq, ?_⟩
    simp only [Env.get]
    cases hget : P.E.get ηEq with
    | «inductive» I =>
      simp only [hget, Metalean.Entry.block] at hblk
      simp only [Metalean.Entry.map, Metalean.Entry.block, hblk, Eq.block_map]
  · obtain ⟨rEq, hrEq, hEqNm⟩ := List.mem_map.mp hNew
    obtain ⟨_, _, hEqPLen, ⟨recF, reflF, resF, idxF, hEqK⟩, hEqTy⟩ := reservedRows_ok_eq (hres rEq hrEq) hEqNm
    rcases blockLayoutPos_row_shape hlay hrEq with ⟨s, _, _, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
    · rw [hEqK] at hK2; injection hK2 with _ _ hctors _ _ _ _ _ _
      have hctLen : (b.types[s]).ctors.length = 1 := by have := congrArg List.length hctors.symm; simpa using this
      obtain ⟨_, _, rRefl, hrRGet, hRSig, _⟩ := blockLayoutPos_ctorRow_of hlay s ⟨0, by omega⟩
      have hrRMem : rRefl ∈ rs := List.mem_of_getElem? hrRGet
      have hRNm : rRefl.name = `Eq.refl := by
        have h1 : ((b.types[s]).ctors[0]'(by omega)).sig.name = rRefl.name := hRSig.1
        have h2 := congrArg (fun l => l[0]?) hctors.symm
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : 0 < (b.types[s]).ctors.length),
          Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at h2
        exact h1.symm.trans h2
      obtain ⟨_, _, hRPLen, hRK, hRTy⟩ := reservedRows_ok_eq_refl (hres rRefl hrRMem) hRNm
      have heqAt : HasCanonicalEqAt `Eq (P.rows ++ rs) := by
        refine ⟨rEq, rRefl, List.mem_append_right _ hrEq, List.mem_append_right _ hrRMem,
          hEqNm, hEqPLen, ⟨recF, reflF, resF, idxF, hRNm ▸ hEqK⟩, hRPLen, hRK, ?_, ?_⟩
        · obtain ⟨u, hu⟩ := list_len_one_eq hEqPLen; rw [hEqTy, hu]; rfl
        · obtain ⟨u, hu⟩ := list_len_one_eq hRPLen; rw [hRTy, hu]; rfl
      subst hbev'
      obtain ⟨ηEq, hcoEq, hblk⟩ := blockOf_canonicalEq P b syn hfresh hlay hres bev `Eq heqAt
      rw [hco] at hcoEq; injection hcoEq with hrcEq
      exact ⟨ηEq, hrcEq, hblk⟩
    · rw [hEqK] at hK2; cases hK2
    · rw [hEqK] at hK2; cases hK2

/-- `ReservedRows.iff` for the canonicalized block extension. -/
private theorem blockOf_reservedRows_iff (P : Pred) (b : BlockDecl) (syn : BlockSyn b) {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev bev' : BlockEv P b syn)
    (hbev' : bev' = canonBlockEv P b syn hlay hres bev)
    (rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev'))))
    (hco : (blockRoles P b syn bev').coord `Iff = some rc) :
    ∃ ηIff : Head (P.ζ.snoc (.inductive (blockSig P b syn bev'))) (.inductive Iff.sig),
      rc = .ind ηIff ⟨0, by decide⟩ ∧
        ((P.E.snoc (.inductive (blockOf P b syn bev'))).get ηIff).block = Iff.block := by
  have hmem := (blockOf_dom P b syn bev' hlay `Iff).mp ⟨rc, hco⟩
  rw [List.map_append, List.mem_append] at hmem
  rcases hmem with hOld | hNew
  · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom `Iff).mpr hOld
    obtain ⟨ηIff, rfl, hblk⟩ := P.denotes.reserved.iff rc₀ hrc₀
    have hco' := (blockRoles_extends P b syn bev').coord_mono `Iff _ hrc₀
    rw [hco] at hco'; injection hco' with hrcEq
    refine ⟨ηIff.there, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hrcEq, ?_⟩
    simp only [Env.get]
    cases hget : P.E.get ηIff with
    | «inductive» I =>
      simp only [hget, Metalean.Entry.block] at hblk
      simp only [Metalean.Entry.map, Metalean.Entry.block, hblk, Iff.block_map]
  · obtain ⟨rIff, hrIff, hIffNm⟩ := List.mem_map.mp hNew
    subst hbev'
    obtain ⟨hsig, hblk⟩ := canonBlockEv_iff_block P b syn hlay hres bev hrIff hIffNm
    obtain ⟨_, _, _, ⟨_, _, _, _, hIffK⟩, _⟩ := reservedRows_ok_iff (hres rIff hrIff) hIffNm
    rcases blockLayoutPos_row_shape hlay hrIff with ⟨sIff, _, hIffSig, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
    · rw [hIffK] at hK2; injection hK2 with _ _ _ _ _ _ hall _ _
      have hbLen : b.types.length = 1 := by have := congrArg List.length hall.symm; simpa using this
      have hs0 : sIff = ⟨0, by omega⟩ := Fin.ext (by have := sIff.isLt; omega)
      have hcoIff : (blockRoles P b syn (canonBlockEv P b syn hlay hres bev)).coord `Iff = some (.ind .here sIff) := by
        rw [← hIffNm, ← hIffSig.1]; exact blockRoles_coord_former P b syn _ hlay sIff
      obtain ⟨ηIff, hco', hblk'⟩ :=
        exists_here_of_block_eq _ (@Iff.block) (fun p => Iff.block_map p) hsig hblk
          (congrArg Fin.val hs0) hcoIff
      rw [hco] at hco'; injection hco' with hrcEq
      exact ⟨ηIff, hrcEq, hblk'⟩
    · rw [hIffK] at hK2; cases hK2
    · rw [hIffK] at hK2; cases hK2

/-- `ReservedRows.nonempty` for the canonicalized block extension. -/
private theorem blockOf_reservedRows_nonempty (P : Pred) (b : BlockDecl) (syn : BlockSyn b) {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev bev' : BlockEv P b syn)
    (hbev' : bev' = canonBlockEv P b syn hlay hres bev)
    (rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev'))))
    (hco : (blockRoles P b syn bev').coord `Nonempty = some rc) :
    ∃ ηNe : Head (P.ζ.snoc (.inductive (blockSig P b syn bev'))) (.inductive Nonempty.sig),
      rc = .ind ηNe ⟨0, by decide⟩ ∧
        ((P.E.snoc (.inductive (blockOf P b syn bev'))).get ηNe).block = Nonempty.block := by
  have hmem := (blockOf_dom P b syn bev' hlay `Nonempty).mp ⟨rc, hco⟩
  rw [List.map_append, List.mem_append] at hmem
  rcases hmem with hOld | hNew
  · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom `Nonempty).mpr hOld
    obtain ⟨ηNe, rfl, hblk⟩ := P.denotes.reserved.nonempty rc₀ hrc₀
    have hco' := (blockRoles_extends P b syn bev').coord_mono `Nonempty _ hrc₀
    rw [hco] at hco'; injection hco' with hrcEq
    refine ⟨ηNe.there, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hrcEq, ?_⟩
    simp only [Env.get]
    cases hget : P.E.get ηNe with
    | «inductive» I =>
      simp only [hget, Metalean.Entry.block] at hblk
      simp only [Metalean.Entry.map, Metalean.Entry.block, hblk, Nonempty.block_map]
  · obtain ⟨rNe, hrNe, hNeNm⟩ := List.mem_map.mp hNew
    subst hbev'
    obtain ⟨hsig, hblk⟩ := canonBlockEv_nonempty_block P b syn hlay hres bev hrNe hNeNm
    obtain ⟨_, _, _, ⟨_, _, _, _, hNeK⟩, _⟩ := nonempty_canon_reservedOK (hres rNe hrNe) hNeNm
    rcases blockLayoutPos_row_shape hlay hrNe with ⟨sNe, _, hNeSig, hK2⟩ | ⟨_, _, _, hK2⟩ | ⟨_, _, _, _, _, _, _, hK2⟩
    · rw [hNeK] at hK2; injection hK2 with _ _ _ _ _ _ hall _ _
      have hbLen : b.types.length = 1 := by have := congrArg List.length hall.symm; simpa using this
      have hs0 : sNe = ⟨0, by omega⟩ := Fin.ext (by have := sNe.isLt; omega)
      have hcoNe : (blockRoles P b syn (canonBlockEv P b syn hlay hres bev)).coord `Nonempty = some (.ind .here sNe) := by
        rw [← hNeNm, ← hNeSig.1]; exact blockRoles_coord_former P b syn _ hlay sNe
      obtain ⟨ηNe, hco', hblk'⟩ :=
        exists_here_of_block_eq _ (@Nonempty.block) (fun p => Nonempty.block_map p) hsig hblk
          (congrArg Fin.val hs0) hcoNe
      rw [hco] at hco'; injection hco' with hrcEq
      exact ⟨ηNe, hrcEq, hblk'⟩
    · rw [hNeK] at hK2; cases hK2
    · rw [hNeK] at hK2; cases hK2

/-- `RowsDenote.reserved` for `canonBlockEv`. -/
theorem blockOf_reservedRows (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {flagged : List Name} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn) :
    let bev' := canonBlockEv P b syn hlay hres bev
    ReservedRows (P.E.snoc (.inductive (blockOf P b syn bev'))) (blockRoles P b syn bev') (P.rows ++ rs) := by
  intro bev'
  let E₁ := P.E.snoc (.inductive (blockOf P b syn bev'))
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hreadsAll := blockOf_reads_all P b syn bev' hlay
  refine {
    nat := blockOf_reservedRows_nat P b syn hlay hres bev'
    zero := fun hmem => by
      rw [List.map_append, List.mem_append] at hmem
      rcases hmem with hOld | hNew
      · obtain ⟨t, ht⟩ := P.denotes.reserved.zero hOld
        exact ⟨t.map preStep.sigs, blockRoles_head_nil_mono P b syn bev' `Nat.zero ht⟩
      · obtain ⟨rZ, hrZ, hZNm⟩ := List.mem_map.mp hNew
        have hokZ := reservedRows_ok_nat_zero (hres rZ hrZ) hZNm
        obtain ⟨rc, _, _, _, hco, _, _, _, hden, _, _, _, _, _⟩ := hreadsAll rZ (List.mem_append_right _ hrZ)
        obtain ⟨t, ht, _⟩ := hden List.nil hokZ.2.2.1.symm
        exact ⟨t, by simp [Roles.head, ← hZNm, hco, ht]⟩
    succ := fun hmem => by
      rw [List.map_append, List.mem_append] at hmem
      rcases hmem with hOld | hNew
      · obtain ⟨t, ht⟩ := P.denotes.reserved.succ hOld
        exact ⟨t.map preStep.sigs, blockRoles_head_nil_mono P b syn bev' `Nat.succ ht⟩
      · obtain ⟨rS, hrS, hSNm⟩ := List.mem_map.mp hNew
        have hokS := reservedRows_ok_nat_succ (hres rS hrS) hSNm
        obtain ⟨rc, _, _, _, hco, _, _, _, hden, _, _, _, _, _⟩ := hreadsAll rS (List.mem_append_right _ hrS)
        obtain ⟨t, ht, _⟩ := hden List.nil hokS.2.2.1.symm
        exact ⟨t, by simp [Roles.head, ← hSNm, hco, ht]⟩
    bool := blockOf_reservedRows_bool P b syn hlay hres bev'
    eq := blockOf_reservedRows_eq P b syn hfresh hlay hres bev bev' rfl
    iff := blockOf_reservedRows_iff P b syn hlay hres bev bev' rfl
    nonempty := blockOf_reservedRows_nonempty P b syn hlay hres bev bev' rfl
    quot := fun rc hco => by
      have hmem := (blockOf_dom P b syn bev' hlay `Quot).mp ⟨rc, hco⟩
      rw [List.map_append, List.mem_append] at hmem
      rcases hmem with hOld | hNew
      · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom `Quot).mpr hOld
        obtain ⟨ηQ, rfl⟩ := P.denotes.reserved.quot rc₀ hrc₀
        have hco' := (blockRoles_extends P b syn bev').coord_mono `Quot _ hrc₀
        rw [hco] at hco'; injection hco' with hrcEq
        exact ⟨ηQ.there, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hrcEq⟩
      · obtain ⟨rQ, hrQ, hQNm⟩ := List.mem_map.mp hNew
        obtain ⟨qk, fam, eqName, hk⟩ := reservedRows_ok_quot (hres rQ hrQ) (.inl hQNm)
        exact absurd hk (blockLayoutPos_not_quot hlay hrQ qk fam eqName)
    quotMk := fun rc hco => by
      have hmem := (blockOf_dom P b syn bev' hlay `Quot.mk).mp ⟨rc, hco⟩
      rw [List.map_append, List.mem_append] at hmem
      rcases hmem with hOld | hNew
      · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom `Quot.mk).mpr hOld
        obtain ⟨ηQ, rfl, hcoQ⟩ := P.denotes.reserved.quotMk rc₀ hrc₀
        have hco' := (blockRoles_extends P b syn bev').coord_mono `Quot.mk _ hrc₀
        have hcoQ' := (blockRoles_extends P b syn bev').coord_mono `Quot _ hcoQ
        rw [hco] at hco'; injection hco' with hrcEq
        exact ⟨ηQ.there, by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hrcEq,
          by simpa [RoleCoord.map, Env.Prefix.sigs, Head.map] using hcoQ'⟩
      · obtain ⟨rQ, hrQ, hQNm⟩ := List.mem_map.mp hNew
        obtain ⟨qk, fam, eqName, hk⟩ := reservedRows_ok_quot (hres rQ hrQ) (.inr hQNm)
        exact absurd hk (blockLayoutPos_not_quot hlay hrQ qk fam eqName)
  }

end CanonFormers

/-! ### 5. `block_wf` and `blockOf_rowsDenote` -/

/-- Well-formedness of the extended environment `P.E.snoc (.inductive (blockOf P b syn bev))`. -/
theorem block_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    EnvWF (P.E.snoc (.inductive (blockOf P b syn bev))) :=
  blockOf_envWF P b syn bev hlay

/-- Full `RowsDenote` for `canonBlockEv`, assembling Sections 1–4. -/
theorem blockOf_rowsDenote (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {flagged : List Name} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hlay : BlockLayoutPos P.rows b syn rs)
    (hres : ∀ r ∈ rs, ReservedOK P.rows r) (bev : BlockEv P b syn) :
    let bev' := canonBlockEv P b syn hlay hres bev
    RowsDenote (P.E.snoc (.inductive (blockOf P b syn bev'))) (blockRoles P b syn bev') (P.rows ++ rs) :=
  let bev' := canonBlockEv P b syn hlay hres bev
  { nodup := blockOf_nodup P hfresh
    safe := blockOf_safe P hlay
    dom := blockOf_dom P b syn bev' hlay
    bound := blockOf_bound P b syn bev' hlay
    reads := blockOf_reads_all P b syn bev' hlay
    ctorKind := blockOf_ctorKind P b syn bev' hlay
    quotName := blockOf_quotName P b syn bev' hlay
    quotOne := blockOf_quotOne P hlay
    quotEq := blockOf_quotEq P b syn bev' hlay
    canonicalEq := blockOf_canonicalEq P b syn hfresh hlay hres bev
    reserved := blockOf_reservedRows P b syn hfresh hlay hres bev
    propProj := blockOf_propProj P b syn bev' hlay
    axioms := blockOf_axioms P b syn bev' rs }

end Model
