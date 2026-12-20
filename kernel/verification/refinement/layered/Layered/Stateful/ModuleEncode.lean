import Layered.Stateful.Module
import Layered.Check.ModulePayloadWrites
import SessionTheory.ListLemmas

section ModuleEncodeSection
set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.EndStatement.ModuleWire Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val vec_push_val usize_wrapping_succ_val)
open Layered.Check Layered.Check.ModuleCodec Layered.Sim Layered.Session
open Layered.Stateful

/-! ## Section 1: Elementary list, model, and pre-publish helpers -/

private def hasCopyComponent : Model.Name → Bool
  | .anonymous => false
  | .str p s => s == "_leap_copy" || hasCopyComponent p
  | .num p _ => hasCopyComponent p

private theorem not_hasCopyComponent_fixed :
    ∀ n ∈ Model.fixedNames, hasCopyComponent n = false := by
  decide

private theorem viewNamePlacement_eq_or_copy {d a : Model.Name}
    (h : ViewNamePlacement d a) : d = a ∨ hasCopyComponent a = true := by
  induction h with
  | same n => exact Or.inl rfl
  | copy _ i =>
    right
    simp [hasCopyComponent]
  | str _ s ih =>
    rcases ih with rfl | hc
    · exact Or.inl rfl
    · right; simp [hasCopyComponent, hc]
  | num _ i ih =>
    rcases ih with rfl | hc
    · exact Or.inl rfl
    · right; simp [hasCopyComponent, hc]

private theorem nodup_nat_lt_length_le :
    ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro L _ hlt
    cases L with
    | nil => simp
    | cons x _ => exact absurd (hlt x (by simp)) (by omega)
  | succ n ih =>
    intro L hnd hlt
    by_cases hmem : n ∈ L
    · have hnd' : (L.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x ∈ L.erase n, x < n := by
        intro x hx
        have hmemX : x ∈ L := List.mem_of_mem_erase hx
        have hne : x ≠ n := by
          intro hEq
          have hsub := List.nodup_iff_count_le_one.mp hnd
          have hc := List.count_erase_self (a := n) (l := L)
          have h1 : 1 ≤ List.count n L := List.count_pos_iff.mpr hmem
          have hle1 : List.count n L ≤ 1 := hsub n
          have h0 : List.count n (L.erase n) = 0 := by omega
          have hpos : 0 < List.count n (L.erase n) := List.count_pos_iff.mpr (hEq ▸ hx)
          omega
        have h := hlt x hmemX
        omega
      have hlen := ih (L.erase n) hnd' hlt'
      have her := List.length_erase_of_mem hmem
      omega
    · have hlen := ih L hnd (fun x hx => by
        have h := hlt x hx
        have hne : x ≠ n := fun hEq => hmem (hEq ▸ hx)
        omega)
      omega

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hd _ ih => exact .cons hd ih

private theorem forall₂_flatMap {α β γ δ : Type} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun a b => List.Forall₂ S (f a) (g b)) xs ys) :
    List.Forall₂ S (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact forall₂_append hd ih

private theorem eq_of_nodup_map {α β : Type} {f : α → β} {L : List α}
    (hnd : (L.map f).Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hf : f a = f b) : a = b := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hf ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (hf.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem nodup_of_forall₂_functional {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hnd : ys.Nodup)
    (hfun : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) : xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    simp only [List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    obtain ⟨y', hy', hR'⟩ := List.Forall₂.mem_left tl hmem
    have hEq := hfun _ _ _ hd hR'
    exact hnd.1 (hEq ▸ hy')

private theorem prePublish_facts_full {k : Model.KM} {M : Model.ModuleArg}
    (hinv : PrePublishInv k M) :
    k.isRoot = false ∧
    ((k.entries.flatMap (·.rows)).map (·.name)).Nodup ∧
    (((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)).map (·.name)).Nodup ∧
    k.effectiveRows = k.entries.flatMap (·.rows) ∧
    (k.artifacts.map Prod.fst).Nodup ∧
    (k.artifacts.map fun p => p.2.2.name).Nodup ∧
    Model.ArtifactsClosed k.artifacts ∧
    (∀ idx art, k.artifactOf idx = some art → k.artifactByName art.name = some (idx, art)) ∧
    (∀ e ∈ k.entries, ∃ before : List Model.Entry, Model.RowsOf before e.decl e.rows) := by
  obtain ⟨kPre, v, mIn, mOut, ms, hInvPre, _, _, _, _, _, _, hMarks, hInKind, _, _, _, hkEq⟩ := hinv
  have hEntries : k.entries = kPre.entries.map (fun e => { e with checked := true }) := by
    rw [hkEq]; rfl
  have hArts : k.artifacts = kPre.artifacts := by rw [hkEq]; rfl
  have hRoot : k.isRoot = false := by
    have hPreRoot : kPre.isRoot = false := by
      cases hr : kPre.isRoot with
      | false => rfl
      | true =>
        have hSess := hInvPre.rootNoModMarks hr mIn (by rw [hMarks]; simp)
        rw [hInKind] at hSess
        cases hSess
    rw [hkEq]; exact hPreRoot
  have hFlat : k.entries.flatMap (·.rows) = kPre.entries.flatMap (·.rows) := by
    rw [hEntries, List.flatMap_map]
  have hnd : ((k.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    rw [hFlat]
    simpa [Model.allRows_toK] using Model.KM.allRows_names_nodup hInvPre
  have hOwnPerm :
      List.Perm
        ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows))
        ((k.entries.filter (·.owner == some M.index)).flatMap (·.rows)) := by
    have aux : ∀ L : List Model.MEntry,
        List.Perm (L.flatMap (·.wireRows)) (L.flatMap (·.rows)) := by
      intro L
      induction L with
      | nil => exact List.Perm.refl _
      | cons e es ih =>
        simp only [List.flatMap_cons]
        exact (Model.wireRows_perm e.decl e.rows).append ih
    exact aux _
  have hSubRows :
      List.Sublist
        ((k.entries.filter (·.owner == some M.index)).flatMap (·.rows))
        (k.entries.flatMap (·.rows)) := by
    have aux : ∀ (p : Model.MEntry → Bool) (L : List Model.MEntry),
        List.Sublist ((L.filter p).flatMap (·.rows)) (L.flatMap (·.rows)) := by
      intro p L
      induction L with
      | nil => exact List.Sublist.slnil
      | cons e es ih =>
        simp only [List.filter_cons, List.flatMap_cons]
        split
        · simp only [List.flatMap_cons]
          exact List.Sublist.append (List.Sublist.refl _) ih
        · exact List.Sublist.trans ih (List.sublist_append_right _ _)
    exact aux _ _
  have hndOwn :
      (((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)).map (·.name)).Nodup := by
    have hndFilt :
        (((k.entries.filter (·.owner == some M.index)).flatMap (·.rows)).map (·.name)).Nodup :=
      hnd.sublist (hSubRows.map (·.name))
    exact (hOwnPerm.map (·.name)).nodup_iff.mpr hndFilt
  have heff : k.effectiveRows = k.entries.flatMap (·.rows) := by
    have hmasked : k.masked = [] := by rw [hkEq]
    have hmask : Model.maskRow [] = id := funext fun _ => rfl
    unfold Model.KM.effectiveRows
    rw [hmasked, Model.allRows_toK, hmask, List.map_id]
  have hArtNd1 : (k.artifacts.map Prod.fst).Nodup := hArts ▸ hInvPre.artifactsNodup.1
  have hArtNd2 : (k.artifacts.map fun p => p.2.2.name).Nodup := hArts ▸ hInvPre.artifactsNodup.2.1
  have hArtCl : Model.ArtifactsClosed k.artifacts := hArts ▸ hInvPre.artifactsClosed
  have hByName : ∀ idx art, k.artifactOf idx = some art → k.artifactByName art.name = some (idx, art) := by
    intro idx art hof
    unfold Model.KM.artifactOf at hof
    cases hfind : k.artifacts.find? (fun p => p.1 == idx) with
    | none => rw [hfind] at hof; cases hof
    | some p =>
      rw [hfind] at hof
      have hArtEq : p.2.2 = art := Option.some.inj hof
      have hpMem : p ∈ k.artifacts := List.mem_of_find?_eq_some hfind
      have hp1 : p.1 = idx := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      unfold Model.KM.artifactByName
      have hPred : (fun q : Model.ModIdx × Nat × Model.Installed => q.2.2.name == art.name) p = true := by
        simp [hArtEq]
      cases hfind2 : k.artifacts.find? (fun q => q.2.2.name == art.name) with
      | none =>
        exact absurd hPred (by simpa using List.find?_eq_none.mp hfind2 p hpMem)
      | some q =>
        have hqMem : q ∈ k.artifacts := List.mem_of_find?_eq_some hfind2
        have hqName : q.2.2.name = art.name := beq_iff_eq.mp (by simpa using List.find?_some hfind2)
        have hpq : q = p := eq_of_nodup_map hArtNd2 hqMem hpMem (hqName.trans (congrArg (·.name) hArtEq.symm))
        subst hpq
        simp [hp1, hArtEq]
  have hRows : ∀ e ∈ k.entries, ∃ before : List Model.Entry, Model.RowsOf before e.decl e.rows := by
    intro e he
    rw [hEntries] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp he₀
    have hidxK : kPre.toK.entries[idx]? = some e₀.toEntry := by simp [Model.KM.toK, hidx]
    exact ⟨kPre.toK.entries.take idx, hInvPre.base.rows idx e₀.toEntry hidxK⟩
  exact ⟨hRoot, hnd, hndOwn, heff, hArtNd1, hArtNd2, hArtCl, hByName, hRows⟩

private theorem artifactOf_iff_mem {k : Model.KM} (hnd : (k.artifacts.map Prod.fst).Nodup)
    {idx : Model.ModIdx} {art : Model.Installed} :
    k.artifactOf idx = some art ↔ ∃ ts, (idx, ts, art) ∈ k.artifacts := by
  constructor
  · intro hof
    unfold Model.KM.artifactOf at hof
    cases hf : k.artifacts.find? (fun p => p.1 == idx) with
    | none => rw [hf] at hof; cases hof
    | some p =>
      rw [hf] at hof
      have hmem := List.mem_of_find?_eq_some hf
      have hp1 : p.1 = idx := beq_iff_eq.mp (by simpa using List.find?_some hf)
      have hp2 : p.2.2 = art := Option.some.inj hof
      rcases p with ⟨p1, ts, pa⟩
      simp only at hp1 hp2
      subst hp1; subst hp2
      exact ⟨ts, hmem⟩
  · rintro ⟨ts, hmem⟩
    unfold Model.KM.artifactOf
    cases hf : k.artifacts.find? (fun p => p.1 == idx) with
    | none =>
      have h := List.find?_eq_none.mp hf (idx, ts, art) hmem
      simp at h
    | some q =>
      have hqMem := List.mem_of_find?_eq_some hf
      have hq1 : q.1 = idx := beq_iff_eq.mp (by simpa using List.find?_some hf)
      have hEq := eq_of_nodup_map hnd hqMem hmem hq1
      simp [hEq]

private theorem closure_toolchain_eq {k : Model.KM} {M : Model.ModuleArg}
    (hinv : PrePublishInv k M)
    (himps : ∀ imp ∈ M.imports, ∃ mArt, k.artifactOf imp.1 = some mArt ∧ mArt.toolchain = M.toolchain)
    {idx : Model.ModIdx} {art : Model.Installed}
    (hclos : idx ∈ Model.closureOf' k (M.imports.map Prod.fst))
    (hart : k.artifactOf idx = some art) :
    art.toolchain = M.toolchain := by
  obtain ⟨_, _, _, _, hNd1, _, hCl, _, _⟩ := prePublish_facts_full hinv
  obtain ⟨ts, hmem⟩ := (artifactOf_iff_mem hNd1).mp hart
  have hseeds : ∀ s ∈ M.imports.map Prod.fst, ∀ p ∈ k.artifacts, p.1 = s → p.2.2.toolchain = M.toolchain := by
    intro s hs p hp hp1
    obtain ⟨imp, himp, rfl⟩ := List.mem_map.mp hs
    obtain ⟨mArt, hmArt, htc⟩ := himps imp himp
    obtain ⟨ts', hmem'⟩ := (artifactOf_iff_mem hNd1).mp hmArt
    have hEq := eq_of_nodup_map hNd1 hp hmem' hp1
    rw [hEq]
    exact htc
  exact Model.closureReach_toolchain hCl hNd1 hseeds hclos (idx, ts, art) hmem rfl

private theorem denotesName_lt_arenaLen {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) {h : U32} {nm : Model.Name}
    (hden : DenotesName s h nm) : h.val < arenaLen s.env.names := by
  rw [hp.keys.lenEq]
  have hsome : ∃ k, arenaCell s.env.name_keys h.val = some k := by
    cases hden with
    | root hc => exact ⟨_, hc⟩
    | str hc _ _ => exact ⟨_, hc⟩
    | num hc _ => exact ⟨_, hc⟩
  obtain ⟨_, hc⟩ := hsome
  exact Nat.lt_of_not_ge (fun hge => by rw [hp.keys.keys.tables.2.1.past _ hge] at hc; cases hc)

private theorem denotesLevel_lt_arenaLen {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) {l : U32} {u : Model.ULevel}
    (hden : DenotesLevel s l u) : l.val < arenaLen s.t.u.levels := by
  have hsome : ∃ c, arenaCell s.t.u.levels l.val = some c := by
    cases hden with
    | zero hc => exact ⟨_, hc⟩
    | param hc _ => exact ⟨_, hc⟩
    | succ hc _ => exact ⟨_, hc⟩
    | max hc _ _ => exact ⟨_, hc⟩
    | imax hc _ _ => exact ⟨_, hc⟩
  obtain ⟨_, hc⟩ := hsome
  exact Nat.lt_of_not_ge (fun hge => by rw [hp.terms.phys.levels.mem.past _ hge] at hc; cases hc)

private theorem strToUTF8_of_as_str {native : String} {text : Str}
    (asStr : alloc.string.String.as_str native = Result.ok text) :
    Leap.EndStatement.strToUTF8? text = some native := by
  change StdModel.strOfString native = Result.ok text at asStr
  unfold StdModel.strOfString at asStr
  dsimp only at asStr
  split at asStr
  · cases Result.ok_injective asStr
    unfold Leap.EndStatement.strToUTF8?
    have hRound : String.fromUTF8? native.toByteArray = some native := by
      simp [String.fromUTF8?, native.isValidUTF8]
    rw [← hRound]
    congr 1
    apply ByteArray.ext
    apply Array.ext'
    simp only [Slice.from_val, Array.toList_map, List.map_map]
    rw [Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
    conv_rhs => rw [← List.map_id native.toByteArray.data.toList]
    apply List.map_congr_left
    intro b _
    change UInt8.ofNat b.toNat = b
    exact UInt8.ofNat_toNat
  · simp at asStr

private theorem quotKindOfStr_canonical {native : String} {qk : Model.QuotKind}
    (hqk : quotKindOfStr? native = some qk) :
    ∃ q : ModuleWire.QuotKind, native = quotientText q := by
  unfold quotKindOfStr? at hqk
  split at hqk
  · exact ⟨.type, rfl⟩
  · exact ⟨.ctor, rfl⟩
  · exact ⟨.lift, rfl⟩
  · exact ⟨.ind, rfl⟩
  · cases hqk

private theorem canonicalQuotPayloads_of_repPacked {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) : CanonicalQuotPayloads s := by
  intro key row native text hget hk hstr
  have hrow : rows key = some row := (env_get_rows hp.envRows key row).mp hget
  have hqv := hp.quotValid key row native hrow hk
  obtain ⟨qk, hqk⟩ := Option.isSome_iff_exists.mp hqv
  obtain ⟨q, hq⟩ := quotKindOfStr_canonical hqk
  exact ⟨q, hq ▸ strToUTF8_of_as_str hstr⟩

/-! ## Section 2: Reference seeding (`append_references` + `encode_loop0`) and initial `EncoderStateOK` -/

private def SeededUpTo (refs : ReferenceMap) (names : List U32) : Prop :=
  ∀ i h, names[i]? = some h →
    KernelModel.FiniteMap.lookup refs.contents h =
      some ⟨parse.artifact.wire.SELF_SLOT, ⟨BitVec.ofNat 32 i⟩⟩

private theorem local_row_index_local {index : Usize} {row : parse.artifact.wire.Row}
    (call : parse.artifact.wire.Row.local index = Result.ok (.Ok row)) :
    row.slot = parse.artifact.wire.SELF_SLOT ∧ row.index.val = index.val := by
  unfold parse.artifact.wire.Row.local at call
  obtain ⟨status, checked, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok idx =>
    cases Result.ok_injective call
    exact ⟨rfl, index32_value checked⟩

private theorem fmLook_lookup_local {K V : Type} [DecidableEq K] (m : KernelModel.FiniteMap K V) (k : K) :
    fmLook m k = KernelModel.FiniteMap.lookup m k := by
  unfold fmLook KernelModel.FiniteMap.lookup
  congr 1; congr 1
  funext p
  simp

private theorem append_references_seeded (members : Slice U32) :
    ∀ refs names index refsOut namesOut,
      parse.artifact.append_references_loop members refs names index =
        Result.ok (.Ok (), refsOut, namesOut) →
      namesOut.val = names.val ++ members.val.drop index.val →
      namesOut.val.Nodup →
      SeededUpTo refs names.val →
      SeededUpTo refsOut namesOut.val := by
  partial_induct parse.artifact.append_references_loop
  intro rec ih refs names index refsOut namesOut call hord hnd hseed
  dsimp only at call
  split at call
  · obtain ⟨memberName, selected, call⟩ := bind_eq_ok call
    obtain ⟨status, chosenRow, call⟩ := bind_eq_ok call
    cases status with
    | Err error => cases congrArg Prod.fst (Result.ok_injective call)
    | Ok ref =>
      obtain ⟨⟨_, refs1⟩, remembered, call⟩ := bind_eq_ok call
      obtain ⟨names1, pushed, call⟩ := bind_eq_ok call
      simp only [lift, bind_ok] at call
      obtain ⟨bound, hsel⟩ := slice_index_val selected
      have nextAt : (index.wrapping_add 1#usize).val = index.val + 1 :=
        usize_wrapping_succ_val index bound (by scalar_tac)
      have hPushVal : names1.val = names.val ++ [memberName] :=
        Leap.Refinement.Models.vec_push_val pushed
      have horder : namesOut.val = names1.val ++ members.val.drop (index.wrapping_add 1#usize).val := by
        rw [hord, hPushVal, nextAt, List.drop_eq_getElem_cons bound, ← hsel,
          List.append_assoc, List.singleton_append]
      have hnd1 : names1.val.Nodup := by
        rw [horder] at hnd
        exact (List.nodup_append.mp hnd).1
      have hnotmem : memberName ∉ names.val := by
        rw [hPushVal] at hnd1
        have h := List.nodup_append.mp hnd1
        intro hm
        exact h.2.2 memberName hm memberName (by simp) rfl
      have hloc := local_row_index_local chosenRow
      obtain ⟨hupd, _⟩ := hm_insert _ core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 remembered
      have hseed1 : SeededUpTo refs1 names1.val := by
        intro i h hi
        rw [hPushVal] at hi
        have hupd' : KernelModel.FiniteMap.lookup refs1.contents h =
            Function.update (KernelModel.FiniteMap.lookup refs.contents) memberName (some ref) h := by
          have h1 := congrFun hupd h
          rw [fmLook_lookup_local] at h1
          have h2 : fmLook refs.contents = KernelModel.FiniteMap.lookup refs.contents :=
            funext fun k => fmLook_lookup_local refs.contents k
          rw [h2] at h1
          exact h1
        rw [hupd']
        by_cases hlt : i < names.val.length
        · rw [List.getElem?_append_left hlt] at hi
          have hmemH : h ∈ names.val := List.mem_of_getElem? hi
          have hne : h ≠ memberName := fun hEq => hnotmem (hEq ▸ hmemH)
          rw [Function.update_of_ne hne]
          exact hseed i h hi
        · have hge : names.val.length ≤ i := Nat.le_of_not_gt hlt
          rw [List.getElem?_append_right hge] at hi
          have hsub : i - names.val.length = 0 := by
            have hlt1 := (List.getElem?_eq_some_iff.mp hi).1
            simp only [List.length_singleton] at hlt1
            omega
          have hiEq : i = names.val.length := by omega
          subst hiEq
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          rw [Function.update_self]
          congr 1
          cases ref with
          | mk sl idx =>
            simp only at hloc
            obtain ⟨rfl, hidxVal⟩ := hloc
            have hidxEq : idx = ⟨BitVec.ofNat 32 names.val.length⟩ := by
              apply UScalar.eq_of_val_eq
              have hlen : idx.val = names.val.length := by
                simpa only [alloc.vec.Vec.len_val] using hidxVal
              change idx.val = (BitVec.ofNat 32 names.val.length).toNat
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlen ▸ idx.bv.isLt), hlen]
            rw [hidxEq]
      exact ih refs1 names1 (index.wrapping_add 1#usize) refsOut namesOut call horder hnd hseed1
  · rename_i done
    cases Result.ok_injective call
    exact hseed

private theorem encoded_directory_rows_local {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (blocks : Slice (alloc.vec.Vec U32))
    (header : parse.artifact.wire.Writer)
    (empty : parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok header) :
    ∀ input moduleIndex toolchain all provenance imports hasher known names index encoder directory
        payload addresses writerInput out,
      parse.artifact.encode_loop0_loop0 inst module blocks input moduleIndex toolchain all
        provenance imports hasher known names index encoder directory payload addresses writerInput =
          Result.ok out →
      match out with
      | .inl (.Ok _) => False
      | .inl (.Err _) => True
      | .inr (built, rows, outputAddresses) => rows.declarations = names ∧
          ∃ final outputDirectory outputPayload,
            BlockWrites inst input { module with index := moduleIndex, toolchain, expose_all := all } hasher
              encoder directory payload known addresses (blocks.val.drop index.val) final
              outputDirectory outputPayload outputAddresses ∧
            SectionBytesAssembly inst module toolchain provenance imports hasher built rows final
              header outputDirectory outputPayload := by
  intro input moduleIndex toolchain all provenance imports hasher known names index
    encoder directory payload addresses writerInput out
  generalize measured : blocks.val.length - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input moduleIndex toolchain all
      provenance imports hasher known names index encoder directory payload addresses writerInput out with
  | ind remaining ih =>
    intro call
    rw [parse.artifact.encode_loop0_loop0] at call
    split at call
    · rename_i more
      obtain ⟨block, selected, call⟩ := bind_eq_ok call
      obtain ⟨hashed, computed, call⟩ := bind_eq_ok call
      cases hashed with
      | Err error =>
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok address =>
        simp only [Aeneas.Std.bind_assoc] at call
        obtain ⟨⟨written, encoder1, directory1, payload1⟩, wroteBlock, call⟩ := bind_eq_ok call
        cases written with
        | Err error =>
          dsimp! only at call
          simp only [bind_ok] at call
          cases Result.ok_injective call
          trivial
        | Ok written =>
          cases written
          dsimp! only at call
          simp only [Aeneas.Std.bind_assoc] at call
          obtain ⟨⟨appended, known1, addresses1⟩, recorded, call⟩ := bind_eq_ok call
          cases appended with
          | Err error =>
            dsimp! only at call
            simp only [bind_ok] at call
            cases Result.ok_injective call
            trivial
          | Ok accepted =>
            cases accepted
            dsimp! only at call
            simp only [Aeneas.Std.bind_assoc] at call
            simp only [lift, bind_ok] at call
            let next := index.wrapping_add 1#usize
            have bounds : index.val < blocks.val.length := by
              change index.val < (Slice.len blocks).val at more
              simpa only [Slice.len_val] using more
            have next_eq : next.val = index.val + 1 := usize_wrapping_succ_val index bounds (by scalar_tac)
            have shorter : blocks.val.length - next.val < remaining := by omega
            have following := ih _ shorter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl call
            cases out with
            | inl status => cases status <;> exact following
            | inr complete =>
              obtain ⟨built, rows, addresses⟩ := complete
              obtain ⟨order, final, dir, body, rest, bytes⟩ := following
              rw [next_eq] at rest
              obtain ⟨hb, hsel⟩ := slice_index_val selected
              rw [List.drop_eq_getElem_cons hb, ← hsel]
              exact ⟨order, final, dir, body, .cons computed wroteBlock recorded rest, bytes⟩
    · rename_i stop
      rw [empty, bind_ok] at call
      obtain ⟨⟨manifest, manifestWriter⟩, wroteManifest, call⟩ := bind_eq_ok call
      cases manifest with
      | Err error =>
        cases Result.ok_injective call
        trivial
      | Ok manifest =>
        cases manifest
        obtain ⟨⟨tables, tableWriter⟩, wroteTables, call⟩ := bind_eq_ok call
        cases tables with
        | Err error =>
          cases Result.ok_injective call
          trivial
        | Ok tables =>
          cases tables
          obtain ⟨directoryBytes, wroteDirectory, call⟩ := bind_eq_ok call
          obtain ⟨⟨terms, termWriter⟩, wroteTerms, call⟩ := bind_eq_ok call
          cases terms with
          | Err error =>
            cases Result.ok_injective call
            trivial
          | Ok terms =>
            cases terms
            obtain ⟨sectionBytes, wrotePayload, call⟩ := bind_eq_ok call
            obtain ⟨hash, hashed, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            have finalIndex : blocks.val.length ≤ index.val := by
              have order := le_of_not_gt stop
              change (Slice.len blocks).val ≤ index.val at order
              simpa only [Slice.len_val] using order
            refine ⟨rfl, encoder, directory, payload, ?_, manifestWriter, tableWriter,
              termWriter, directoryBytes, rfl, wroteManifest, wroteTables, wroteDirectory,
              wroteTerms, wrotePayload, hashed⟩
            rw [List.drop_eq_nil_iff.mpr finalIndex]
            exact .nil

private theorem encode_assembly_seeded {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {module : parse.artifact.Module} {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports} {blocks : Slice (alloc.vec.Vec U32)}
    {hasher : H} {publishedSection : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (written : parse.artifact.encode inst input module provenance imports blocks hasher =
      Result.ok (.Ok (publishedSection, rows, addresses)))
    (hnd : rows.declarations.val.Nodup) :
    rows.declarations.val = blocks.val.flatMap (fun block => block.val) ∧
    ∃ references initial encoder header directoryStart directory payload known,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
        U32 BlockAddress rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok known ∧
      parse.artifact.arena.Encoder.new input references module.index = Result.ok initial ∧
      parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok header ∧
      header.count (Slice.len blocks) = Result.ok (.Ok (), directoryStart) ∧
      BlockWrites inst input module hasher initial directoryStart header known
        (alloc.vec.Vec.new BlockAddress) blocks.val encoder directory payload addresses ∧
      LocalReferenceRows references rows.declarations.val ∧
      SeededUpTo references rows.declarations.val ∧
      SectionBytesAssembly inst module module.toolchain provenance imports hasher publishedSection
        rows encoder header directory payload := by
  have hrowOrder0 : rows.declarations.val = blocks.val.flatMap (fun block => block.val) :=
    (encode_assembly written).1
  have hloop :
      ∀ (known : AddressMap),
        std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
          U32 BlockAddress rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok known →
        ∀ refs names index,
          parse.artifact.encode_loop0 inst module blocks input module.index module.toolchain module.expose_all provenance
            imports hasher refs known names index =
              Result.ok (.Ok (publishedSection, rows, addresses)) →
          names.val ++ ((blocks.val.drop index.val).flatMap fun block => block.val) = rows.declarations.val →
          LocalReferenceRows refs names.val →
          SeededUpTo refs names.val →
          ∃ references initial encoder header directoryStart directory payload,
            parse.artifact.arena.Encoder.new input references module.index = Result.ok initial ∧
            parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok header ∧
            header.count (Slice.len blocks) = Result.ok (.Ok (), directoryStart) ∧
            BlockWrites inst input module hasher initial directoryStart header known
              (alloc.vec.Vec.new BlockAddress) blocks.val encoder directory payload addresses ∧
            LocalReferenceRows references rows.declarations.val ∧
            SeededUpTo references rows.declarations.val ∧
            SectionBytesAssembly inst module module.toolchain provenance imports hasher publishedSection
              rows encoder header directory payload := by
    intro known knownAt
    partial_induct parse.artifact.encode_loop0
    intro rec ih refs names index call hpre localRows seeded
    dsimp only at call
    split at call
    · obtain ⟨block, selected, call⟩ := bind_eq_ok call
      obtain ⟨⟨status, refs1, names1⟩, appended, call⟩ := bind_eq_ok call
      cases status with
      | Err error => cases Result.ok_injective call
      | Ok accepted =>
        cases accepted
        simp only [lift, bind_ok] at call
        let next := index.wrapping_add 1#usize
        obtain ⟨bound, hsel⟩ := slice_index_val selected
        have nextAt : next.val = index.val + 1 := usize_wrapping_succ_val index bound (by scalar_tac)
        obtain ⟨order, sound⟩ := append_reference_rows (alloc.vec.Vec.deref block) _ _ 0#usize _ _ appended
        have zero : (0#usize).val = 0 := by decide
        simp only [alloc.vec.Vec.deref, Slice.from_val, zero, List.drop_zero] at order
        have hdropHead : blocks.val.drop index.val = block :: blocks.val.drop (index.val + 1) := by
          rw [List.drop_eq_getElem_cons bound, ← hsel]
        have hpre1 : names1.val ++ ((blocks.val.drop next.val).flatMap fun b => b.val) = rows.declarations.val := by
          rw [order, nextAt, List.append_assoc, ← List.flatMap_cons, ← hdropHead]
          exact hpre
        have hnd1 : names1.val.Nodup := by
          rw [← hpre1] at hnd
          exact (List.nodup_append.mp hnd).1
        have hord1 : names1.val = names.val ++ (alloc.vec.Vec.deref block).val.drop (0#usize).val := by
          simpa only [alloc.vec.Vec.deref, Slice.from_val, zero, List.drop_zero] using order
        have seeded1 : SeededUpTo refs1 names1.val :=
          append_references_seeded (alloc.vec.Vec.deref block) refs names 0#usize refs1 names1
            appended hord1 hnd1 seeded
        exact ih refs1 names1 next call hpre1 (sound localRows) seeded1
    · rename_i done
      obtain ⟨encoder, initialized, call⟩ := bind_eq_ok call
      obtain ⟨header, empty, call⟩ := bind_eq_ok call
      rw [empty, bind_ok] at call
      obtain ⟨⟨count, directory⟩, counted, call⟩ := bind_eq_ok call
      cases count with
      | Err error => cases Result.ok_injective call
      | Ok accepted =>
        cases accepted
        obtain ⟨out, write, call⟩ := bind_eq_ok call
        have order := encoded_directory_rows_local inst module blocks header empty
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ write
        rcases out with status | ⟨writtenSec, writtenRows, writtenAddresses⟩
        · have impossible := Result.ok_injective call
          subst status
          cases order
        · have transferred := Result.ok_injective call
          injection transferred with h
          cases h
          obtain ⟨rowOrder, final, finalDirectory, payload, blocksWritten, bytes⟩ := order
          have zero : (0#usize).val = 0 := by decide
          simp only [zero, List.drop_zero] at blocksWritten
          exact ⟨refs, encoder, final, header, directory, finalDirectory, payload,
            initialized, empty, counted, blocksWritten,
            rowOrder.symm ▸ localRows, rowOrder.symm ▸ seeded, bytes⟩
  unfold parse.artifact.encode at written
  obtain ⟨refs, created, written⟩ := bind_eq_ok written
  obtain ⟨known, knownAt, written⟩ := bind_eq_ok written
  have initialLocal : LocalReferenceRows refs (alloc.vec.Vec.new U32).val := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at created
    obtain ⟨_, _, created⟩ := bind_eq_ok created
    cases Result.ok_injective created
    intro key row member
    simp [fmLook, KernelModel.FiniteMap.empty] at member
  have initialSeeded : SeededUpTo refs (alloc.vec.Vec.new U32).val := by
    intro i h hi
    simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val] at hi
  have hpre0 : (alloc.vec.Vec.new U32).val ++ ((blocks.val.drop (0#usize).val).flatMap fun b => b.val) =
      rows.declarations.val := by
    simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val, hrowOrder0]
  obtain ⟨references, initial, encoder, header, directoryStart, directory, payload,
      h1, h2, h3, h4, h5, h6, h7⟩ :=
    hloop known knownAt refs (alloc.vec.Vec.new U32) 0#usize written hpre0 initialLocal initialSeeded
  exact ⟨hrowOrder0, references, initial, encoder, header, directoryStart, directory, payload, known,
    knownAt, h1, h2, h3, h4, h5, h6, h7⟩

private theorem encoder_initial_full {input : parse.Input} {refs : ReferenceMap}
    {module : U32} {encoder : parse.artifact.arena.Encoder}
    (call : parse.artifact.arena.Encoder.new input refs module = Result.ok encoder) :
    encoder.input = input ∧
    encoder.module = module ∧
    encoder.addresses = none ∧
    encoder.declarations = refs ∧
    encoder.rows.names.val = [] ∧
    encoder.rows.levels.val = [] ∧
    encoder.rows.level_parameters.val = [] ∧
    encoder.rows.terms.val = [] ∧
    encoder.names.bytes.val = [] ∧
    encoder.levels.bytes.val = [] ∧
    encoder.terms.bytes.val = [] ∧
    encoder.imported.val = [] ∧
    (∀ k, KernelModel.FiniteMap.lookup encoder.import_slots.contents k = none) ∧
    (∀ k, KernelModel.FiniteMap.lookup encoder.name_ids.contents k = none) ∧
    (∀ k, KernelModel.FiniteMap.lookup encoder.level_ids.contents k = none) ∧
    (∀ k, KernelModel.FiniteMap.lookup encoder.term_ids.contents k = none) ∧
    (∀ k, KernelModel.FiniteMap.lookup encoder.term_keys.contents k = none) := by
  have writerEmpty : ∀ w, parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok w →
      w.bytes.val = [] := by
    intro w hw
    unfold parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default at hw
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at hw
    rw [← Result.ok_injective hw]
    rfl
  have hmEmpty : ∀ {K V : Type} (m : std.collections.hash.map.HashMap K V
        rustc_hash.FxBuildHasher alloc.alloc.Global),
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok m →
      ∀ k, KernelModel.FiniteMap.lookup m.contents k = none := by
    intro K V m hm k
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hm
    obtain ⟨_, _, hm⟩ := bind_eq_ok hm
    cases Result.ok_injective hm
    rfl
  unfold parse.artifact.arena.Encoder.new at call
  obtain ⟨impSlots, himpSlots, call⟩ := bind_eq_ok call
  obtain ⟨rows, init, call⟩ := bind_eq_ok call
  obtain ⟨nameIds, hnameIds, call⟩ := bind_eq_ok call
  obtain ⟨levelIds, hlevelIds, call⟩ := bind_eq_ok call
  obtain ⟨termIds, htermIds, call⟩ := bind_eq_ok call
  obtain ⟨termKeys, htermKeys, call⟩ := bind_eq_ok call
  obtain ⟨namesW, hnamesW, call⟩ := bind_eq_ok call
  obtain ⟨levelsW, hlevelsW, call⟩ := bind_eq_ok call
  obtain ⟨termsW, htermsW, call⟩ := bind_eq_ok call
  unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at init
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at init
  cases Result.ok_injective init
  cases Result.ok_injective call
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    writerEmpty _ hnamesW, writerEmpty _ hlevelsW, writerEmpty _ htermsW, rfl,
    hmEmpty _ himpSlots, hmEmpty _ hnameIds, hmEmpty _ hlevelIds, hmEmpty _ htermIds, hmEmpty _ htermKeys⟩

private theorem encoderStateOK_initial
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {refs : ReferenceMap} {initial : parse.artifact.arena.Encoder}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    (hrep : RepMPrePublish s k M g ctr)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hview : k.view = none)
    (himps : ∀ imp ∈ M.imports,
      ∃ mArt, k.artifactOf imp.1 = some mArt ∧ mArt.hash = imp.2 ∧ mArt.toolchain = M.toolchain)
    (hnd : ownNames.Nodup)
    (hden : ∀ i h, ownNames[i]? = some h → DenotesName s h (ownFn i))
    (hlocal : LocalReferenceRows refs ownNames)
    (hseed : SeededUpTo refs ownNames)
    (hnew : parse.artifact.arena.Encoder.new s refs rawMod.index = Result.ok initial) :
    EncoderStateOK initial k M g ctr ownNames ownFn (fun _ _ => .anonymous) := by
  obtain ⟨hin, hmod, haddr, hdecls, hRN, hRL, hRLP, hRT, hWN, hWL, hWT, hImp,
    hIS, hNI, hLI, hTI, hTK⟩ := encoder_initial_full hnew
  refine {
    addrNone := haddr
    modEq := by rw [hmod]; exact hidx
    viewClosed := hview
    importsInstalled := himps
    repInput := by rw [hin]; exact hrep
    ownNodup := hnd
    ownDen := by rw [hin]; exact hden
    ownSeeded := by rw [hdecls]; exact hseed
    declsCacheOK := by
      intro h row hlook
      rw [hdecls, ← fmLook_lookup_local] at hlook
      obtain ⟨hsl, hget⟩ := hlocal h row hlook
      exact Or.inl ⟨hsl, hget⟩
    importedValid := by intro slot art hget; rw [hImp] at hget; simp at hget
    importedNodup := by rw [hImp]; simp
    importSlotsOK := by intro modIdx slot hlook; rw [hIS] at hlook; cases hlook
    importSlotsComplete := by intro slot art hget; rw [hImp] at hget; simp at hget
    nameIdsOK := by intro h idx hlook; rw [hNI] at hlook; cases hlook
    levelIdsOK := ⟨by simp [hRLP, hRL], by intro h idx hlook; rw [hLI] at hlook; cases hlook⟩
    namesTableOK := ⟨[], #[], by simp [hRN, hWN, Leap.Statement.MultiProcess.bytesOfU8List, readMany, Pure.pure, StateT.pure],
      by simp [Model.decodeNameTable], by rw [hRN]; exact .nil⟩
    levelsTableOK := ⟨[], #[], [], #[],
      by simp [hRN, hWN, Leap.Statement.MultiProcess.bytesOfU8List, readMany, Pure.pure, StateT.pure],
      by simp [Model.decodeNameTable],
      by simp [hRL, hWL, Leap.Statement.MultiProcess.bytesOfU8List, readMany, Pure.pure, StateT.pure],
      by simp [Model.decodeLevelTable],
      by rw [hRL]; exact .nil⟩
    termsTableOK := ⟨[], #[], [], #[], [], #[],
      by simp [hRN, hWN, Leap.Statement.MultiProcess.bytesOfU8List, readMany, Pure.pure, StateT.pure],
      by simp [Model.decodeNameTable],
      by simp [hRL, hWL, Leap.Statement.MultiProcess.bytesOfU8List, readMany, Pure.pure, StateT.pure],
      by simp [Model.decodeLevelTable],
      by simp [hRT, hWT, Leap.Statement.MultiProcess.bytesOfU8List, readMany, Pure.pure, StateT.pure],
      by simp [Model.decodeTermTable],
      by intro st hst; simp at hst,
      by rw [hRT]; exact .nil,
      (by intro h idx hlook; rw [hTI] at hlook; cases hlook),
      (by intro key idx hlook; rw [hTK] at hlook; cases hlook)⟩
  }

/-! ## Section 3: Encoder growth (`EncGrow`) and resolution against final tables -/

private def DRefAllocated (enc : parse.artifact.arena.Encoder) (ownNames : List U32) :
    Model.DRef → Prop
  | .self i => i < ownNames.length
  | .dep slot row => ∃ art h, ∃ i : Usize, enc.imported.val[slot]? = some art ∧
      i.val = row ∧ storage.packed.MappedArtifactRows.declaration art.rows i = .ok (some h)

private theorem sTermRefsAllocated_refs {enc : parse.artifact.arena.Encoder} {ownNames : List U32} :
    ∀ st : Model.STerm, STermRefsAllocated enc ownNames st →
      ∀ r ∈ st.refs, DRefAllocated enc ownNames r
  | .bound _, _, _, hr => by simp [Model.STerm.refs] at hr
  | .sort _, _, _, hr => by simp [Model.STerm.refs] at hr
  | .natLit _, _, _, hr => by simp [Model.STerm.refs] at hr
  | .strLit _, _, _, hr => by simp [Model.STerm.refs] at hr
  | .const r' _, h, r, hr => by
    simp only [Model.STerm.refs, List.mem_singleton] at hr
    subst hr
    cases r <;> exact h
  | .app f a, ⟨hf, ha⟩, r, hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · exact sTermRefsAllocated_refs f hf r h1
    · exact sTermRefsAllocated_refs a ha r h2
  | .lam d b, ⟨hd, hb⟩, r, hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · exact sTermRefsAllocated_refs d hd r h1
    · exact sTermRefsAllocated_refs b hb r h2
  | .pi d b, ⟨hd, hb⟩, r, hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · exact sTermRefsAllocated_refs d hd r h1
    · exact sTermRefsAllocated_refs b hb r h2
  | .letE t v b, ⟨ht, hv, hb⟩, r, hr => by
    simp only [Model.STerm.refs, List.mem_append] at hr
    rcases hr with (h1 | h2) | h3
    · exact sTermRefsAllocated_refs t ht r h1
    · exact sTermRefsAllocated_refs v hv r h2
    · exact sTermRefsAllocated_refs b hb r h3
  | .proj o _ s, ⟨ho, hs⟩, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hrest
    · cases r <;> exact ho
    · exact sTermRefsAllocated_refs s hs r hrest

private theorem levelWriteSteps_rows_prefix {before final : parse.artifact.arena.Encoder}
    (steps : LevelWriteSteps before final) :
    before.rows.names.val <+: final.rows.names.val ∧
    before.rows.levels.val <+: final.rows.levels.val ∧
    final.rows.terms = before.rows.terms := by
  induction steps with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _, rfl⟩
  | @cons before written final source node id flag levels parameters previous memo
      _ _ fields _ appended _ _ _ _ ih =>
    have hf : before.rows.names.val <+: written.rows.names.val ∧
        written.rows.levels = before.rows.levels ∧
        written.rows.terms = before.rows.terms := by
      cases fields with
      | zero _ => exact ⟨List.prefix_refl _, rfl, rfl⟩
      | param hname _ _ =>
        obtain ⟨nsteps, _, _⟩ := name_write_steps hname
        have hfr := EncoderNameLevelProof.nameWriteSteps_encoder_frame nsteps
        exact ⟨nsteps.prefix.2, hfr.2.2.2.2.2.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      | succ _ _ _ => exact ⟨List.prefix_refl _, rfl, rfl⟩
      | max _ _ _ _ _ => exact ⟨List.prefix_refl _, rfl, rfl⟩
      | imax _ _ _ _ _ => exact ⟨List.prefix_refl _, rfl, rfl⟩
    refine ⟨hf.1.trans ih.1, ?_, ih.2.2.trans hf.2.2⟩
    have hl : before.rows.levels.val <+: levels.val := by
      rw [appended, hf.2.1]
      exact List.prefix_append _ _
    exact hl.trans ih.2.1

private theorem argumentWrites_rows_prefix {before final : parse.artifact.arena.Encoder}
    {args : List U32} {refs : List parse.artifact.wire.Row}
    (aw : ArgumentWrites before args refs final) :
    before.rows.names.val <+: final.rows.names.val ∧
    before.rows.levels.val <+: final.rows.levels.val ∧
    final.rows.terms = before.rows.terms := by
  induction aw with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _, rfl⟩
  | cons hl _ _ ih =>
    obtain ⟨lsteps, _, _⟩ := level_write_steps hl
    have hp := levelWriteSteps_rows_prefix lsteps
    exact ⟨hp.1.trans ih.1, hp.2.1.trans ih.2.1, ih.2.2.trans hp.2.2⟩

private theorem address_literal_support_section {enc sup : parse.artifact.arena.Encoder} {isStr : Bool}
    (haddr : enc.addresses = none)
    (hcall : enc.address_literal_support isStr = Result.ok (.Ok (), sup)) :
    sup = enc := by
  unfold parse.artifact.arena.Encoder.address_literal_support at hcall
  rw [haddr] at hcall
  exact (Prod.mk.inj (Result.ok_injective hcall)).2.symm

private theorem termFieldWrites_rows_prefix {before final : parse.artifact.arena.Encoder} {node : Node}
    (haddr : before.addresses = none)
    (tfw : TermFieldWrites before node final) :
    before.rows.names.val <+: final.rows.names.val ∧
    before.rows.levels.val <+: final.rows.levels.val ∧
    final.rows.terms = before.rows.terms ∧
    final.addresses = none := by
  cases tfw with
  | bound _ _ | app _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ =>
    exact ⟨List.prefix_refl _, List.prefix_refl _, rfl, haddr⟩
  | sort hl _ _ =>
    obtain ⟨lsteps, _, _⟩ := level_write_steps hl
    have hp := levelWriteSteps_rows_prefix lsteps
    have hfr := EncoderNameLevelProof.levelWriteSteps_encoder_frame lsteps
    exact ⟨hp.1, hp.2.1, hp.2.2, hfr.2.2.2.2.2.1.trans haddr⟩
  | @const _ _ encoded _ _ _ _ countEnd _ _ _ hdecl _ _ _ _ _ aw =>
    have hfr := encoder_section_declaration_frame haddr hdecl
    have haddr1 : ({ encoded with terms := countEnd } : parse.artifact.arena.Encoder).addresses = none :=
      (congrArg (·.addresses) hfr).trans haddr
    have hp := argumentWrites_rows_prefix aw
    have haddrF : final.addresses = none := by
      have aux : ∀ {b f : parse.artifact.arena.Encoder} {xs : List U32} {rs : List parse.artifact.wire.Row},
          b.addresses = none → ArgumentWrites b xs rs f → f.addresses = none := by
        intro b f xs rs hb h
        induction h with
        | nil => exact hb
        | cons hl _ _ ih =>
          obtain ⟨ls, _, _⟩ := level_write_steps hl
          have hfrL := EncoderNameLevelProof.levelWriteSteps_encoder_frame ls
          exact ih (hfrL.2.2.2.2.2.1.trans hb)
      exact aux haddr1 aw
    refine ⟨?_, ?_, ?_, haddrF⟩
    · have := congrArg (·.rows.names.val) hfr; rw [← this]; exact hp.1
    · have := congrArg (·.rows.levels.val) hfr; rw [← this]; exact hp.2.1
    · have := congrArg (·.rows.terms) hfr; exact hp.2.2.trans this
  | proj hdecl _ _ _ _ =>
    have hfr := encoder_section_declaration_frame haddr hdecl
    refine ⟨?_, ?_, congrArg (·.rows.terms) hfr, (congrArg (·.addresses) hfr).trans haddr⟩
    · have h1 := congrArg (·.rows.names.val) hfr; exact h1 ▸ List.prefix_refl _
    · have h1 := congrArg (·.rows.levels.val) hfr; exact h1 ▸ List.prefix_refl _
  | nat hsup _ _ =>
    have hEq := address_literal_support_section haddr hsup
    subst hEq
    exact ⟨List.prefix_refl _, List.prefix_refl _, rfl, haddr⟩
  | str hsup _ _ _ _ =>
    have hEq := address_literal_support_section haddr hsup
    subst hEq
    exact ⟨List.prefix_refl _, List.prefix_refl _, rfl, haddr⟩

private theorem termKeySteps_rows_prefix {before final : parse.artifact.arena.Encoder}
    (haddr : before.addresses = none)
    (steps : TermKeySteps before final) :
    before.rows.names.val <+: final.rows.names.val ∧
    before.rows.levels.val <+: final.rows.levels.val ∧
    before.rows.terms.val <+: final.rows.terms.val := by
  induction steps with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  | cons _ _ _ rec _ _ ih =>
    cases rec with
    | reused _ => exact ih haddr
    | @added written handles _ _ _ _ hwrite hhandles _ =>
      have tfw := write_term_fields hwrite
      obtain ⟨hN, hL, hT, haddr'⟩ := termFieldWrites_rows_prefix haddr tfw
      obtain ⟨hN2, hL2, hT2⟩ := ih haddr'
      refine ⟨hN.trans hN2, hL.trans hL2, ?_⟩
      have hT1 : _ <+: handles.val := ⟨_, by rw [hhandles, hT]⟩
      exact hT1.trans hT2

private def LevelParamsClosed (enc : parse.artifact.arena.Encoder) : Prop :=
  ∀ (i : Nat) (h : U32) (poly : Bool),
    enc.rows.levels.val[i]? = some h →
    enc.rows.level_parameters.val[i]? = some poly →
    poly = false → Layered.Terms.LevelClosedA (arenaCell enc.input.t.u.levels) h

private theorem levelChildFlag_closed {enc : parse.artifact.arena.Encoder} {child : U32}
    (memo : LevelMemoSound enc) (hclosed : LevelParamsClosed enc)
    (hcall : levelChildFlag enc child = Result.ok false) :
    Layered.Terms.LevelClosedA (arenaCell enc.input.t.u.levels) child := by
  unfold levelChildFlag at hcall
  obtain ⟨row, hrow, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  have hlev : enc.rows.levels.val[row.val]? = some child := memo.selected hrow
  simp only [alloc.vec.Vec.index_slice_index] at hcall
  obtain ⟨hbound, hval⟩ := Leap.Refinement.Models.vec_index_val hcall
  have hpar : enc.rows.level_parameters.val[(UScalar.cast .Usize row).val]? = some false := by
    rw [List.getElem?_eq_getElem hbound, hval]
  have hcast : (UScalar.cast .Usize row).val = row.val := by scalar_tac
  rw [hcast] at hpar
  exact hclosed row.val child false hlev hpar rfl

private theorem levelWriteSteps_levelParamsClosed {before final : parse.artifact.arena.Encoder}
    (steps : LevelWriteSteps before final) (memo : LevelMemoSound before)
    (hclosed : LevelParamsClosed before) :
    LevelMemoSound final ∧ LevelParamsClosed final := by
  induction steps with
  | nil => exact ⟨memo, hclosed⟩
  | @cons before written final source node id flag levels parameters previous memo'
      _ nodeAt fields idxAt appendAt paramAt flagsAt remAt _ ih =>
    obtain ⟨winput, _, _, _, _, _, _, _, _, _, _, _, wLevels, wParams, wIds⟩ :=
      EncoderNameLevelProof.levelFieldWrites_encoder_frame fields
    have memoW : LevelMemoSound written := by
      have h := memo; unfold LevelMemoSound at h ⊢; rwa [wIds, wParams, wLevels]
    have hclosedW : LevelParamsClosed written := by
      intro i h poly hl hp hf
      rw [wLevels] at hl; rw [wParams] at hp; rw [winput]
      exact hclosed i h poly hl hp hf
    have cell : arenaCell written.input.t.u.levels source.val = some node := by
      rw [winput]
      have read := nodeAt
      simp only [levelNode, lift, bind_ok] at read
      have hcell := Leap.EndStatement.arenaCell_of_index read
      have hcast : (UScalar.cast .Usize source).val = source.val := by scalar_tac
      rwa [hcast] at hcell
    have hnew : flag = false → Layered.Terms.LevelClosedA (arenaCell written.input.t.u.levels) source := by
      intro hf
      subst hf
      unfold levelFlag levelFlagBranch at paramAt
      cases node with
      | Zero => exact .zero cell
      | Param _ => simp [bind_ok] at paramAt
      | Succ child =>
        obtain ⟨s, hs, paramAt⟩ := bind_eq_ok paramAt
        obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        cases Result.ok_injective paramAt
        exact .succ cell (levelChildFlag_closed memoW hclosedW hb)
      | Max left right =>
        simp only [bind_ok] at paramAt
        obtain ⟨b1, hb1, paramAt⟩ := bind_eq_ok paramAt
        cases b1 with
        | true => simp at paramAt
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at paramAt
          exact .max cell (levelChildFlag_closed memoW hclosedW hb1)
            (levelChildFlag_closed memoW hclosedW paramAt)
      | IMax left right =>
        simp only [bind_ok] at paramAt
        obtain ⟨b1, hb1, paramAt⟩ := bind_eq_ok paramAt
        cases b1 with
        | true => simp at paramAt
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at paramAt
          exact .imax cell (levelChildFlag_closed memoW hclosedW hb1)
            (levelChildFlag_closed memoW hclosedW paramAt)
    have hclosedNext : LevelParamsClosed { written with
        rows := { written.rows with levels := levels, level_parameters := parameters }
        level_ids := memo' } := by
      intro i h poly hl hp hf
      dsimp only at hl hp ⊢
      rw [appendAt] at hl; rw [flagsAt] at hp
      by_cases hlt : i < written.rows.levels.val.length
      · rw [List.getElem?_append_left hlt] at hl
        rw [List.getElem?_append_left (memoW.1 ▸ hlt)] at hp
        exact hclosedW i h poly hl hp hf
      · have hge : written.rows.levels.val.length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at hl
        rw [List.getElem?_append_right (memoW.1 ▸ hge)] at hp
        cases hsub : i - written.rows.levels.val.length with
        | zero =>
          rw [hsub] at hl; rw [memoW.1, hsub] at hp
          cases Option.some.inj hl; cases Option.some.inj hp
          exact hnew hf
        | succ _ => rw [hsub] at hl; simp at hl
    exact ih (EncoderNameLevelProof.levelMemoSound_append memoW idxAt appendAt flagsAt remAt) hclosedNext

private theorem argumentWrites_levelParamsClosed {before final : parse.artifact.arena.Encoder}
    {args : List U32} {refs : List parse.artifact.wire.Row}
    (aw : ArgumentWrites before args refs final) (memo : LevelMemoSound before)
    (hclosed : LevelParamsClosed before) :
    LevelMemoSound final ∧ LevelParamsClosed final := by
  induction aw with
  | nil => exact ⟨memo, hclosed⟩
  | cons hl _ _ ih =>
    obtain ⟨lsteps, _, _⟩ := level_write_steps hl
    obtain ⟨m1, c1⟩ := levelWriteSteps_levelParamsClosed lsteps memo hclosed
    exact ih m1 c1

private theorem termFieldWrites_levelParamsClosed {before final : parse.artifact.arena.Encoder} {node : Node}
    (haddr : before.addresses = none) (tfw : TermFieldWrites before node final)
    (memo : LevelMemoSound before) (hclosed : LevelParamsClosed before) :
    LevelMemoSound final ∧ LevelParamsClosed final ∧ final.addresses = none := by
  cases tfw with
  | bound _ _ | app _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ =>
    exact ⟨memo, hclosed, haddr⟩
  | sort hl _ _ =>
    obtain ⟨lsteps, _, _⟩ := level_write_steps hl
    obtain ⟨m1, c1⟩ := levelWriteSteps_levelParamsClosed lsteps memo hclosed
    have hfr := EncoderNameLevelProof.levelWriteSteps_encoder_frame lsteps
    exact ⟨m1, c1, hfr.2.2.2.2.2.1.trans haddr⟩
  | @const _ _ encoded _ _ _ _ countEnd _ _ _ hdecl _ _ _ _ _ aw =>
    have hfr := encoder_section_declaration_frame haddr hdecl
    have haddr1 : ({ encoded with terms := countEnd } : parse.artifact.arena.Encoder).addresses = none :=
      (congrArg (·.addresses) hfr).trans haddr
    have memo1 : LevelMemoSound { encoded with terms := countEnd } := by
      have h := memo; unfold LevelMemoSound at h ⊢
      rwa [congrArg (·.level_ids) hfr, congrArg (·.rows.level_parameters) hfr, congrArg (·.rows.levels) hfr]
    have hclosed1 : LevelParamsClosed { encoded with terms := countEnd } := by
      intro i h poly hl hp hf
      dsimp only at hl hp ⊢
      rw [congrArg (·.rows.levels) hfr] at hl
      rw [congrArg (·.rows.level_parameters) hfr] at hp
      rw [congrArg (·.input) hfr]
      exact hclosed i h poly hl hp hf
    obtain ⟨mF, cF⟩ := argumentWrites_levelParamsClosed aw memo1 hclosed1
    have haddrF : final.addresses = none := by
      have aux : ∀ {b f : parse.artifact.arena.Encoder} {xs : List U32} {rs : List parse.artifact.wire.Row},
          b.addresses = none → ArgumentWrites b xs rs f → f.addresses = none := by
        intro b f xs rs hb h
        induction h with
        | nil => exact hb
        | cons hl _ _ ih =>
          obtain ⟨ls, _, _⟩ := level_write_steps hl
          have hfrL := EncoderNameLevelProof.levelWriteSteps_encoder_frame ls
          exact ih (hfrL.2.2.2.2.2.1.trans hb)
      exact aux haddr1 aw
    exact ⟨mF, cF, haddrF⟩
  | proj hdecl _ _ _ _ =>
    have hfr := encoder_section_declaration_frame haddr hdecl
    refine ⟨?_, ?_, (congrArg (·.addresses) hfr).trans haddr⟩
    · have h := memo; unfold LevelMemoSound at h ⊢
      rwa [congrArg (·.level_ids) hfr, congrArg (·.rows.level_parameters) hfr, congrArg (·.rows.levels) hfr]
    · intro i h poly hl hp hf
      dsimp only at hl hp ⊢
      rw [congrArg (·.rows.levels) hfr] at hl
      rw [congrArg (·.rows.level_parameters) hfr] at hp
      rw [congrArg (·.input) hfr]
      exact hclosed i h poly hl hp hf
  | nat hsup _ _ =>
    have hEq := address_literal_support_section haddr hsup
    subst hEq
    exact ⟨memo, hclosed, haddr⟩
  | str hsup _ _ _ _ =>
    have hEq := address_literal_support_section haddr hsup
    subst hEq
    exact ⟨memo, hclosed, haddr⟩

private theorem termKeySteps_levelParamsClosed {before final : parse.artifact.arena.Encoder}
    (haddr : before.addresses = none) (steps : TermKeySteps before final)
    (memo : LevelMemoSound before) (hclosed : LevelParamsClosed before) :
    LevelParamsClosed final := by
  induction steps with
  | nil => exact hclosed
  | cons _ _ _ rec _ _ ih =>
    cases rec with
    | reused _ => exact ih haddr memo hclosed
    | @added written handles _ _ _ _ hwrite _ _ =>
      have tfw := write_term_fields hwrite
      obtain ⟨m1, c1, haddr'⟩ := termFieldWrites_levelParamsClosed haddr tfw memo hclosed
      exact ih haddr' m1 c1

private def EncGrow (k : Model.KM) (M : Model.ModuleArg) (g : RepGhost) (ctr : Nat)
    (ownNames : List U32) (ownFn : Nat → Model.Name)
    (enc enc' : parse.artifact.arena.Encoder) : Prop :=
  ∀ deps, EncoderStateOK enc k M g ctr ownNames ownFn deps →
    enc'.input = enc.input ∧
    enc.imported.val <+: enc'.imported.val ∧
    enc.rows.names.val <+: enc'.rows.names.val ∧
    enc.rows.levels.val <+: enc'.rows.levels.val ∧
    enc.rows.terms.val <+: enc'.rows.terms.val ∧
    ∃ deps',
      (∀ slot < enc.imported.val.length, ∀ rowIdx, deps' slot rowIdx = deps slot rowIdx) ∧
      EncoderStateOK enc' k M g ctr ownNames ownFn deps' ∧
      (LevelParamsClosed enc → LevelParamsClosed enc')

private theorem EncGrow.refl {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} (enc : parse.artifact.arena.Encoder) :
    EncGrow k M g ctr ownNames ownFn enc enc := by
  intro deps henc
  exact ⟨rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    deps, fun _ _ _ => rfl, henc, id⟩

private theorem EncGrow.trans {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {e₁ e₂ e₃ : parse.artifact.arena.Encoder}
    (h₁ : EncGrow k M g ctr ownNames ownFn e₁ e₂)
    (h₂ : EncGrow k M g ctr ownNames ownFn e₂ e₃) :
    EncGrow k M g ctr ownNames ownFn e₁ e₃ := by
  intro deps henc
  obtain ⟨hin₁, hI₁, hN₁, hL₁, hT₁, deps₁, hag₁, henc₁, hlc₁⟩ := h₁ deps henc
  obtain ⟨hin₂, hI₂, hN₂, hL₂, hT₂, deps₂, hag₂, henc₂, hlc₂⟩ := h₂ deps₁ henc₁
  refine ⟨hin₂.trans hin₁, hI₁.trans hI₂, hN₁.trans hN₂, hL₁.trans hL₂, hT₁.trans hT₂,
    deps₂, ?_, henc₂, fun hc => hlc₂ (hlc₁ hc)⟩
  intro slot hlt rowIdx
  exact (hag₂ slot (Nat.lt_of_lt_of_le hlt hI₁.length_le) rowIdx).trans (hag₁ slot hlt rowIdx)

private theorem EncGrow.of_name {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' : parse.artifact.arena.Encoder} {root : U32} {row : parse.artifact.wire.Row}
    (hcall : parse.artifact.arena.Encoder.name enc root = .ok (.Ok row, enc')) :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  intro deps henc
  obtain ⟨hin, henc', -, -⟩ := encoder_name_self_only henc hcall
  obtain ⟨steps, -, -⟩ := name_write_steps hcall
  have hfr := EncoderNameLevelProof.nameWriteSteps_encoder_frame steps
  refine ⟨hin, by rw [hfr.2.2.2.1], steps.prefix.2,
    by rw [hfr.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
    deps, fun _ _ _ => rfl, henc', fun hc i h poly hl hp hf => ?_⟩
  rw [hfr.2.2.2.2.2.2.2.2.2.2.2.2.1] at hl
  rw [hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp
  rw [hin]
  exact hc i h poly hl hp hf

private theorem EncGrow.of_level {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' : parse.artifact.arena.Encoder} {root : U32} {row : parse.artifact.wire.Row}
    (hcall : parse.artifact.arena.Encoder.level enc root = .ok (.Ok row, enc')) :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  intro deps henc
  obtain ⟨hin, henc', -, -⟩ := encoder_level_self_only henc hcall
  obtain ⟨steps, -, -⟩ := level_write_steps hcall
  have hfr := EncoderNameLevelProof.levelWriteSteps_encoder_frame steps
  have hp := levelWriteSteps_rows_prefix steps
  exact ⟨hin, by rw [hfr.2.2.2.1], hp.1, hp.2.1, by rw [hp.2.2],
    deps, fun _ _ _ => rfl, henc', fun hc =>
      (levelWriteSteps_levelParamsClosed steps (EncoderNameLevelProof.levelMemoSound_of_ids henc.levelIdsOK) hc).2⟩

private theorem EncGrow.of_decl {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' : parse.artifact.arena.Encoder} {n : U32} {row : parse.artifact.wire.Row}
    (hcall : parse.artifact.arena.Encoder.declaration enc n = .ok (.Ok row, enc')) :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  intro deps henc
  obtain ⟨hin, hpre, deps', hag, henc', -⟩ := encoder_declaration_exact henc hcall
  have hfr := encoder_section_declaration_frame henc.addrNone hcall
  refine ⟨hin, hpre,
    by rw [congrArg (·.rows.names.val) hfr],
    by rw [congrArg (·.rows.levels.val) hfr],
    by rw [congrArg (·.rows.terms.val) hfr],
    deps', hag, henc', fun hc i h poly hl hp hf => ?_⟩
  rw [congrArg (·.rows.levels.val) hfr] at hl
  rw [congrArg (·.rows.level_parameters.val) hfr] at hp
  rw [hin]
  exact hc i h poly hl hp hf

private theorem EncGrow.of_term {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' : parse.artifact.arena.Encoder} {root : U32} {row : parse.artifact.wire.Row}
    (hcall : parse.artifact.arena.Encoder.term enc root = .ok (.Ok row, enc')) :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  intro deps henc
  obtain ⟨hin, hpre, deps', hag, henc', -⟩ := encoder_term_self_only henc hcall
  obtain ⟨steps, -, -⟩ := term_write_steps hcall
  obtain ⟨hN, hL, hT⟩ := termKeySteps_rows_prefix henc.addrNone steps
  exact ⟨hin, hpre, hN, hL, hT, deps', hag, henc', fun hc =>
    termKeySteps_levelParamsClosed henc.addrNone steps (EncoderNameLevelProof.levelMemoSound_of_ids henc.levelIdsOK) hc⟩

private theorem EncGrow.of_payloadNameWrites {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {declarations : Bool} {w w' : parse.artifact.wire.Writer}
    {enc enc' : parse.artifact.arena.Encoder} {keys : List U32}
    {recs : List parse.artifact.wire.Row}
    (hw : PayloadNameWrites declarations w enc keys recs w' enc') :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  induction hw with
  | nil => exact EncGrow.refl _
  | cons selected _ _ ih =>
    cases declarations
    · simp only [Bool.false_eq_true, ↓reduceIte] at selected
      exact (EncGrow.of_name selected).trans ih
    · simp only [↓reduceIte] at selected
      exact (EncGrow.of_decl selected).trans ih

private theorem EncGrow.of_ruleOperandsWritten {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' : parse.artifact.arena.Encoder} {rules : List env.Rule} {recs : List RuleRec}
    (hw : RuleOperandsWritten enc rules recs enc') :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  induction hw with
  | nil => exact EncGrow.refl _
  | cons hctor hrhs _ ih =>
    exact (EncGrow.of_decl hctor).trans ((EncGrow.of_term hrhs).trans ih)

private theorem EncGrow.of_payloadKindWritten {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' : parse.artifact.arena.Encoder} {kd : env.Kind} {wire : KindRec}
    (hw : PayloadKindWritten enc enc' kd wire) :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  cases kd with
  | Axiom => obtain ⟨rfl, _⟩ := hw; exact EncGrow.refl _
  | Definition val hints =>
    obtain ⟨ref, hterm, _⟩ := hw
    exact EncGrow.of_term hterm
  | Opaque => obtain ⟨rfl, _⟩ := hw; exact EncGrow.refl _
  | Inductive np ni ctors rec refl nst all res idx =>
    obtain ⟨_, _, _, _, e1, e2, e3, _, _, _, _, hctors, hall, hres, hidx, _⟩ := hw
    exact (EncGrow.of_payloadNameWrites hctors).trans
      ((EncGrow.of_payloadNameWrites hall).trans
        ((EncGrow.of_level hres).trans (EncGrow.of_level hidx)))
  | Constructor owner np nf =>
    obtain ⟨_, hdecl, _⟩ := hw
    exact EncGrow.of_decl hdecl
  | Recursor np ni nm nmin rules kf owner =>
    obtain ⟨_, _, _, hdecl, hrules, _⟩ := hw
    exact (EncGrow.of_decl hdecl).trans (EncGrow.of_ruleOperandsWritten hrules)
  | Quot native => obtain ⟨rfl, _⟩ := hw; exact EncGrow.refl _

private theorem EncGrow.of_payloadIdentityWritten {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' : parse.artifact.arena.Encoder} {id : Option (alloc.sync.Arc env.Identity)} {wire : IdentityRec}
    (hw : PayloadIdentityWritten enc enc' id wire) :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  cases id with
  | none => obtain ⟨rfl, _⟩ := hw; exact EncGrow.refl _
  | some arcId =>
    simp only [PayloadIdentityWritten] at hw
    cases h : alloc.sync.Arc.deref arcId with
    | Body val isThm =>
      rw [h] at hw
      cases isThm with
      | false =>
        obtain ⟨_, hterm, _⟩ := hw
        exact EncGrow.of_term hterm
      | true => exact False.elim hw
    | Theorem fp =>
      rw [h] at hw
      obtain ⟨rfl, _⟩ := hw; exact EncGrow.refl _
    | Inductive np ni ctors all nst rec refl u =>
      rw [h] at hw
      obtain ⟨_, _, _, _, e1, _, _, hctors, hall, _⟩ := hw
      exact (EncGrow.of_payloadNameWrites hctors).trans (EncGrow.of_payloadNameWrites hall)
    | Constructor owner np nf u =>
      rw [h] at hw
      obtain ⟨_, hdecl, _⟩ := hw
      exact EncGrow.of_decl hdecl

private theorem EncGrow.of_payloadFieldsWritten {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost}
    {ctr : Nat} {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc final : parse.artifact.arena.Encoder} {d : env.Decl} {pl : PayloadRec}
    (hw : PayloadFieldsWritten enc final d pl) :
    EncGrow k M g ctr ownNames ownFn enc final := by
  obtain ⟨_, _, _, _, _, _, _, _, names, ty, _, _, _, kind, identity⟩ := hw
  exact (EncGrow.of_payloadNameWrites names).trans ((EncGrow.of_term ty).trans
    ((EncGrow.of_payloadKindWritten kind).trans (EncGrow.of_payloadIdentityWritten identity)))

private theorem EncGrow.of_memberWrites {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {input : parse.Input} {earlier : std.collections.hash.map.HashMap U32 Usize
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {idx : Usize} {enc enc' : parse.artifact.arena.Encoder}
    {dir dir' pay pay' : parse.artifact.wire.Writer} {members : List U32}
    (hcanon : CanonicalQuotPayloads input)
    (hw : MemberWrites input earlier idx enc dir pay members enc' dir' pay') :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  induction hw with
  | nil => exact EncGrow.refl _
  | cons hfetch _ _ hName _ _ _ _ hDecl _ _ ih =>
    obtain ⟨_, _, _, _, fields, _⟩ :=
      write_declaration_payload_decoded (fun nat txt hk hs => hcanon _ _ nat txt hfetch hk hs) hDecl
    exact (EncGrow.of_name hName).trans ((EncGrow.of_payloadFieldsWritten fields).trans ih)

private theorem memberWrites_mem_check_relocation
    {input : parse.Input} {earlier : std.collections.hash.map.HashMap U32 Usize
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {idx : Usize} {enc enc' : parse.artifact.arena.Encoder}
    {dir dir' pay pay' : parse.artifact.wire.Writer} {members : List U32}
    (hw : MemberWrites input earlier idx enc dir pay members enc' dir' pay')
    {key : U32} (hmem : key ∈ members) :
    ∃ row display,
      env.Environment.get input.env key = Result.ok (.Ok row) ∧
      parse.views.Input.committed_display_name input key = Result.ok display ∧
      parse.artifact.decls.check_relocation input display key = Result.ok (.Ok ()) := by
  induction hw with
  | nil => cases hmem
  | cons hfetch hdisp hrel _ _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨_, _, hfetch, hdisp, hrel⟩
    · exact ih hrest

private theorem not_isCopyOf_self (fn : Model.Name) : ¬ Model.IsCopyOf fn fn := by
  rintro ⟨idx, heq⟩
  have hsz := congrArg sizeOf heq
  simp only [Lean.Name.num.sizeOf_spec, Lean.Name.str.sizeOf_spec] at hsz
  omega

private theorem prePublish_owner {k : Model.KM} {M : Model.ModuleArg}
    (hinv : PrePublishInv k M) {e : Model.MEntry} (he : e ∈ k.entries) :
    ∀ r ∈ e.rows, k.ownerOf r.name = e.owner := by
  obtain ⟨kPre, v, mIn, mOut, ms, hInvPre, _, _, _, _, _, _, _, _, _, _, _, hkEq⟩ := hinv
  have hEntries : k.entries = kPre.entries.map (fun e => { e with checked := true }) := by
    rw [hkEq]; rfl
  have hmemPre : ∃ e₀ ∈ kPre.entries, e = { e₀ with checked := true } := by
    rw [hEntries] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ⟨e₀, he₀, rfl⟩
  obtain ⟨e₀, he₀, rfl⟩ := hmemPre
  have hown : ∀ r ∈ e₀.rows, k.ownerOf r.name = e₀.owner := by
    intro r hr
    have hEqOwn : k.ownerOf r.name = kPre.ownerOf r.name := by
      rw [hkEq]
      exact Model.KM.ownerOf_flushed kPre r.name
    rw [hEqOwn]
    exact Model.KM.ownerOf_of_mem hInvPre he₀ hr
  exact hown

private theorem rowsOf_wireRows_shape {before : List Model.Entry} {d : Model.Decl} {rs : List Model.Row}
    (h : Model.RowsOf before d rs) :
    (Model.wireRows d rs).length = 1 ∨
    ∃ r0, (Model.wireRows d rs)[0]? = some r0 ∧
      ((∃ np ni cs rec refl nst all res idx,
          r0.kind = .former np ni cs rec refl nst all res idx) ∨
       (∃ v h, r0.kind = .definition v h ∧ (r0.unsafeFlag = true ∨ r0.partialFlag = true))) := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; exact Or.inl rfl
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact Or.inl rfl
  | definition sig v hints sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h; exact Or.inl rfl
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact Or.inl rfl
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact Or.inl rfl
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h; exact Or.inl rfl
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; exact Or.inl rfl
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact Or.inl rfl
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact Or.inl rfl
  | «inductive» np types =>
    right
    unfold Model.RowsOf Model.BlockRows at h
    obtain ⟨_, _, hlay⟩ := h
    have hhead : types ≠ [] ∧
        ∃ r0, rs[0]? = some r0 ∧
          ∃ np' ni cs rec refl nst all res idx,
            r0.kind = .former np' ni cs rec refl nst all res idx := by
      split at hlay
      · obtain ⟨ps, nst, rec, refl, res, idxLs, hne, _, _, _, _, _, _, hform, _⟩ := hlay
        have hpos : 0 < types.length := List.length_pos_of_ne_nil hne
        obtain ⟨r0, idxL, hr0, _, _, hk0⟩ := hform ⟨0, hpos⟩
        exact ⟨hne, r0, hr0, _, _, _, _, _, _, _, _, _, hk0⟩
      · obtain ⟨syn, hne, _, _, _, _, _, _, _, _, _, hform, _⟩ := hlay
        have hpos : 0 < types.length := List.length_pos_of_ne_nil hne
        obtain ⟨r0, hr0, _, idxL, _, hk0⟩ := hform ⟨0, hpos⟩
        exact ⟨hne, r0, hr0, _, _, _, _, _, _, _, _, _, hk0⟩
    obtain ⟨hne, r0, hr0, np', ni, cs, rec, refl, nst, all, res, idx, hk0⟩ := hhead
    cases hts : types with
    | nil => exact absurd hts hne
    | cons t0 ts =>
      cases hrs : rs with
      | nil => rw [hrs] at hr0; cases hr0
      | cons r0' rs' =>
        rw [hrs] at hr0
        cases Option.some.inj hr0
        refine ⟨r0, ?_, Or.inl ⟨np', ni, cs, rec, refl, nst, all, res, idx, hk0⟩⟩
        simp [Model.wireRows, Model.interleaveByCounts]
  | mutualDefs defs sf =>
    right
    obtain ⟨hne, hsf, _, _, rfl⟩ := h
    cases hds : defs with
    | nil => exact absurd hds hne
    | cons m ms =>
      refine ⟨⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
        sf == .«unsafe», sf == .«partial»⟩, ?_, Or.inr ⟨m.value, m.hints, rfl, ?_⟩⟩
      · simp [Model.wireRows]
      · rcases hsf with rfl | rfl <;> simp

private theorem pendingGroup_ne_bootstrap_of_notBoot {row : env.Decl}
    (hnb : NotBootstrapInductiveDecl row) :
    pendingGroup row ≠ Result.ok .BootstrapInductive := by
  intro hpg
  unfold pendingGroup at hpg
  obtain ⟨sel, hsel, hrest⟩ := bind_eq_ok hpg
  cases sel with
  | inl u =>
    unfold parse.artifact.decls.Group.of at hrest
    cases hk : row.kind <;> rw [hk] at hrest
    · cases Result.ok_injective hrest
    · cases hu : row.unsafe_ <;> cases hp : row.«partial» <;> simp [hu, hp] at hrest
    · cases Result.ok_injective hrest
    · cases Result.ok_injective hrest
    · cases Result.ok_injective hrest
    · cases Result.ok_injective hrest
    · cases Result.ok_injective hrest
  | inr grp =>
    have hgrp : grp = .BootstrapInductive := Result.ok_injective hrest
    subst hgrp
    unfold pendingSelection at hsel
    cases hk : row.kind with
    | Axiom =>
      rw [hk] at hsel
      obtain ⟨id, hid, hsel⟩ := bind_eq_ok hsel
      have hidEq := option_as_deref_arc_identity hid
      cases hrid : row.identity with
      | none =>
        rw [hrid] at hidEq; simp only [Option.map_none] at hidEq; subst id
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
        cases Result.ok_injective hsel
      | some arcId =>
        rw [hrid] at hidEq; simp only [Option.map_some] at hidEq; subst id
        cases hd : alloc.sync.Arc.deref arcId with
        | Inductive np ni cs all nst rec refl uflag =>
          rw [hd] at hsel
          cases uflag with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hsel
            cases Result.ok_injective hsel
          | true =>
            apply hnb
            refine ⟨hk, np, ni, cs, all, nst, rec, refl, ?_⟩
            simpa only [alloc.sync.Arc.deref] using hrid.trans (congrArg some hd)
        | Body _ _ =>
          rw [hd] at hsel; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
          cases Result.ok_injective hsel
        | Theorem _ =>
          rw [hd] at hsel; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
          cases Result.ok_injective hsel
        | Constructor _ _ _ _ =>
          rw [hd] at hsel; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
          cases Result.ok_injective hsel
    | _ =>
      rw [hk] at hsel
      cases Result.ok_injective hsel

private theorem forall₂_head {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} {y : β}
    (hx : xs[0]? = some x) (hy : ys[0]? = some y) : R x y := by
  cases h with
  | nil => simp at hx
  | cons hd _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    subst hx; subst hy; exact hd

/-- Writer helper W4 (`block_order`, `decls.write_block`): encodes one owned entry `e` of `k`
into `dir` (one `DirBlock` with `names.val.length` members, digest `addr`, and recursor parents
recorded) and `pay` (`names.val.length` `PayloadRec`s in exact entry order), preserving
`EncoderStateOK`. Requires `names` to match an actual entry `e ∈ k.entries` (so `0 < names.length`,
`Group.Single → names.length = 1`) and non-bootstrap identity unless `prov = .StockBootstrap`. -/
theorem write_block_encodes {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {prov : parse.artifact.manifest.Provenance}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {e : Model.MEntry} {names : Slice U32} {addr : Array Std.U8 32#usize}
    {enc enc' : parse.artifact.arena.Encoder}
    {dir dir' pay pay' : parse.artifact.wire.Writer}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps) (hinv : PrePublishInv k M) (hinput : enc.input = s)
    (he : e ∈ k.entries ∧ e.owner = some M.index ∧
      List.Forall₂ (fun h r => DenotesName s h r.name) names.val e.wireRows)
    (hboot : prov ≠ .StockBootstrap → ∀ h ∈ names.val, ∀ d, g.rows h = some d →
      NotBootstrapInductiveDecl d)
    (hcall : parse.artifact.decls.write_block s names addr enc dir pay =
      .ok (.Ok (), enc', dir', pay')) :
    enc'.input = s ∧
    enc.imported.val <+: enc'.imported.val ∧
    ∃ deps',
      (∀ slot < enc.imported.val.length, ∀ rowIdx, deps' slot rowIdx = deps slot rowIdx) ∧
      EncoderStateOK enc' k M g ctr ownNames ownFn deps' ∧
      ∃ dirSuffix paySuffix blk pls,
        Leap.Statement.MultiProcess.bytesOfU8List dir'.bytes.val = Leap.Statement.MultiProcess.bytesOfU8List dir.bytes.val ++ dirSuffix ∧
        Leap.Statement.MultiProcess.bytesOfU8List pay'.bytes.val = Leap.Statement.MultiProcess.bytesOfU8List pay.bytes.val ++ paySuffix ∧
        ModuleWire.readDirBlock (wireProvenanceOfRaw prov) dirSuffix = some (blk, []) ∧
        blk.digest = Leap.Statement.MultiProcess.digestOfArray addr ∧
        blk.members.length = names.val.length ∧
        ModuleWire.readMany names.val.length ModuleWire.readPayload paySuffix = some (pls, []) ∧
        ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name := by
  subst hinput
  obtain ⟨heMem, heOwn, hNamesForall⟩ := he
  obtain ⟨_, hnd, _, heff, _, _, _, _, rowsOf⟩ := prePublish_facts_full hinv
  obtain ⟨before, hRowsOf⟩ := rowsOf e heMem
  have hownOf := prePublish_owner hinv heMem
  obtain ⟨header, earlier, _, hMembers⟩ := write_block_members hcall
  have hcanon := canonicalQuotPayloads_of_repPacked henc.repInput.packed
  obtain ⟨hin, hpre, _, _, _, deps', hag, henc', _⟩ := EncGrow.of_memberWrites hcanon hMembers deps henc
  have hGuards : DirectoryGuards (wireProvenanceOfRaw prov) names dir dir' := by
    by_cases hlen1 : names.val.length = 1
    · by_cases hprov : prov = .StockBootstrap
      · subst hprov
        intro _ _
        exact ⟨fun _ => hlen1, fun _ => rfl⟩
      · apply directoryGuards_of_pendingGroup hcall
        intro key row group hkey0 hget hpg
        refine ⟨fun _ => hlen1, ?_⟩
        have hmemKey : key ∈ names.val := List.mem_of_getElem? hkey0
        have hgrow : g.rows key = some row :=
          (env_get_rows henc.repInput.packed.envRows key row).mp hget
        have hnb := hboot hprov key hmemKey row hgrow
        intro hEq
        exact pendingGroup_ne_bootstrap_of_notBoot hnb (hEq ▸ hpg)
    · apply directoryGuards_of_pendingGroup hcall
      intro key row group hkey0 hget hpg
      have hlenEq : names.val.length = e.wireRows.length := hNamesForall.length_eq
      rcases rowsOf_wireRows_shape hRowsOf with h1 | ⟨r0, hr0, hshape⟩
      · exact absurd (hlenEq.trans h1) hlen1
      · have hden0 : DenotesName enc.input key r0.name :=
          forall₂_head hNamesForall hkey0 hr0
        have hgrow : g.rows key = some row :=
          (env_get_rows henc.repInput.packed.envRows key row).mp hget
        have hrowName : row.«name» = key := henc.repInput.packed.envRows.names key row hgrow
        obtain ⟨r, hrMem, hdenRow⟩ := henc.repInput.views.effectiveForward key row hgrow
        rw [heff] at hrMem
        have hr0Mem : r0 ∈ k.entries.flatMap (·.rows) :=
          List.mem_flatMap.mpr ⟨e, heMem, (e.wireRows_mem_iff r0).mp (List.mem_of_getElem? hr0)⟩
        have hnameEq : r.name = r0.name :=
          DenotesName.functional (hrowName ▸ hdenRow.«name») hden0
        have hrEq : r = r0 := eq_of_nodup_map hnd hrMem hr0Mem hnameEq
        subst hrEq
        rcases hshape with
          ⟨np, ni, cs, rec, refl, nst, all, res, idx, hk0⟩ | ⟨v, h, hk0, hflag⟩
        · have hdk := hdenRow.kind
          rw [hk0] at hdk
          cases hrowk : row.kind with
          | Inductive _ _ _ _ _ _ _ _ _ =>
            unfold pendingGroup pendingSelection at hpg
            simp only [hrowk, bind_ok, parse.artifact.decls.Group.of, Result.ok.injEq] at hpg
            subst hpg
            exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
          | _ => rw [hrowk] at hdk; exact False.elim hdk
        · have hdk := hdenRow.kind
          rw [hk0] at hdk
          cases hrowk : row.kind with
          | Definition _ _ =>
            unfold pendingGroup pendingSelection at hpg
            simp only [hrowk, bind_ok, parse.artifact.decls.Group.of] at hpg
            have hflagRaw : row.unsafe_ = true ∨ row.«partial» = true := by
              rw [hdenRow.unsafeEq, hdenRow.partialEq]; exact hflag
            rcases hflagRaw with hu | hp
            · simp only [hu, ↓reduceIte, Result.ok.injEq] at hpg
              subst hpg
              exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
            · cases hu : row.unsafe_ <;>
                simp only [hu, hp, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hpg <;>
                subst hpg <;>
                exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
          | _ => rw [hrowk] at hdk; exact False.elim hdk
  obtain ⟨dirBytes, blk, hDirOut, hBlkLen, _, hDigestArr, hDirRead, _⟩ :=
    write_block_directory_decoded hcall hGuards
  have hDirRead0 : ModuleWire.readDirBlock (wireProvenanceOfRaw prov) dirBytes = some (blk, []) := by
    have h := hDirRead []
    simpa only [ModuleWire.reads, List.append_nil] using h
  have hDigest : blk.digest = Leap.Statement.MultiProcess.digestOfArray addr := by
    refine Vector.toArray_inj.mp ?_
    rw [hDigestArr]
    simp only [Leap.Statement.MultiProcess.digestOfArray]
  obtain ⟨payRecs, payBytes, _, hPayOut, _, hPayRead⟩ :=
    hMembers.payload_decoded hcanon
  have hPayRead0 : ModuleWire.readMany names.val.length ModuleWire.readPayload payBytes =
      some (payRecs.map Prod.fst, []) := by
    have h := hPayRead []
    simpa only [ModuleWire.reads, List.append_nil] using h
  have hNoCopy : ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name := by
    intro r hr fn hfn hcopy
    have hrWire : r ∈ e.wireRows := (e.wireRows_mem_iff r).mpr hr
    obtain ⟨h, hhMem, hdenH⟩ := List.Forall₂.mem_right hNamesForall _ hrWire
    obtain ⟨row, display, hget, hdispCall, hreloc⟩ := memberWrites_mem_check_relocation hMembers hhMem
    have hgrow : g.rows h = some row :=
      (env_get_rows henc.repInput.packed.envRows h row).mp hget
    have hownR : k.ownerOf r.name = some M.index := (hownOf r hr).trans heOwn
    obtain ⟨disp, hcopyLookup, hdenDisp⟩ :=
      henc.repInput.views.writerDisplay h row r.name hgrow hdenH hownR fn hfn hcopy
    have hdispEq : display = disp := by
      unfold parse.views.Input.committed_display_name at hdispCall
      change (do
        let o ← lookupModU32 enc.input.views.copy_of h
        let o1 ← core.option.OptionShared0T.copied core.marker.CopyU32 o
        Result.ok (core.option.Option.unwrap_or o1 h)) = Result.ok display at hdispCall
      rw [hcopyLookup] at hdispCall
      simp [core.option.OptionShared0T.copied,
        core.option.Option.unwrap_or] at hdispCall
      exact hdispCall.symm
    subst hdispEq
    have hEqH : h = display :=
      import_check_relocation_sim henc.repInput.packed hdenDisp hreloc hfn
    subst hEqH
    have hnameEq : r.name = fn := DenotesName.functional hdenH hdenDisp
    exact not_isCopyOf_self fn (hnameEq ▸ hcopy)
  exact ⟨hin, hpre, deps', hag, henc', dirBytes, payBytes, blk, payRecs.map Prod.fst,
    hDirOut, hPayOut, hDirRead0, hDigest, hBlkLen.symm, hPayRead0, hNoCopy⟩

private theorem EncGrow.of_blockWrites {H : Type} {inst : parse.artifact.SectionHasher H}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {input : parse.Input} {arg : parse.artifact.Module} {hasher : H}
    {enc enc' : parse.artifact.arena.Encoder} {dir dir' pay pay' : parse.artifact.wire.Writer}
    {known : AddressMap} {addrs addrs' : alloc.vec.Vec BlockAddress}
    {blocks : List (alloc.vec.Vec U32)}
    (hcanon : CanonicalQuotPayloads input)
    (hw : BlockWrites inst input arg hasher enc dir pay known addrs blocks enc' dir' pay' addrs') :
    EncGrow k M g ctr ownNames ownFn enc enc' := by
  induction hw with
  | nil => exact EncGrow.refl _
  | cons _ hblk _ _ ih =>
    obtain ⟨_, _, _, hmem⟩ := write_block_members hblk
    exact (EncGrow.of_memberWrites hcanon hmem).trans ih

/-! ### Four final-table resolution lemmas -/

private theorem imported_length_lt_selfSlot {enc : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none) :
    enc.imported.val.length ≤ 4294967295 := by
  obtain ⟨_, _, _, _, hNd1, hNd2, _, _, _⟩ := prePublish_facts_full hinv
  -- Every slot in `enc.imported.val` maps injectively to a `ModIdx` in `k.artifacts`, none equal to `M.index`.
  let L : List Nat := M.index.toNat :: k.artifacts.map (fun p => p.1.toNat)
  have hLnd : L.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hmem
      have hp1 : p.1 = M.index := UInt32.toNat_inj.mp hpEq
      have hof : k.artifactOf M.index = some p.2.2 :=
        (artifactOf_iff_mem hNd1).mpr ⟨p.2.1, hp1 ▸ hp⟩
      rw [hnatNone] at hof
      cases hof
    · have hInj : ∀ a b : Model.ModIdx, a.toNat = b.toNat → a = b := fun a b h => UInt32.toNat_inj.mp h
      have hMapEq : k.artifacts.map (fun p => p.1.toNat) = (k.artifacts.map Prod.fst).map UInt32.toNat := by
        rw [List.map_map]; rfl
      rw [hMapEq]
      exact hNd1.map hInj
  have hLlt : ∀ x ∈ L, x < 2 ^ 32 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact M.index.toBitVec.isLt
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx'
      exact p.1.toBitVec.isLt
  have hLenK : k.artifacts.length + 1 ≤ 2 ^ 32 := by
    have h := nodup_nat_lt_length_le (2 ^ 32) L hLnd hLlt
    simpa [L] using h
  -- Now `enc.imported.val.length ≤ k.artifacts.length` via `importedNodup` + `importedValid`
  let impNames := enc.imported.val.filterMap (fun art => strToUTF8? art.«name»)
  have hImpNamesLen : impNames.length = enc.imported.val.length := by
    have aux : ∀ (xs : List (alloc.sync.Arc parse.artifact.Installed)),
        (∀ a ∈ xs, (strToUTF8? a.«name»).isSome) →
        (xs.filterMap fun art => strToUTF8? art.«name»).length = xs.length := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp (hxs a (by simp))
        simp [hnm, ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))]
    apply aux
    intro a ha
    obtain ⟨slot, hslot⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_, mArt, _, _, _, hstr, _, _, _⟩ := henc.importedValid slot a hslot
    simp [hstr]
  have hSub : ∀ nm ∈ impNames, nm ∈ k.artifacts.map (fun p => p.2.2.name) := by
    intro nm hnm
    obtain ⟨a, ha, hstr⟩ := List.mem_filterMap.mp hnm
    obtain ⟨slot, hslot⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨idx32, mArt, _, _, hmArt, hstr', _, _, _⟩ := henc.importedValid slot a hslot
    have hEq : mArt.name = nm := Option.some.inj (hstr'.symm.trans hstr)
    obtain ⟨ts, hmem⟩ := (artifactOf_iff_mem hNd1).mp hmArt
    exact List.mem_map.mpr ⟨(UInt32.ofNat idx32.val, ts, mArt), hmem, hEq⟩
  have hImpLeK : impNames.length ≤ (k.artifacts.map (fun p => p.2.2.name)).length := by
    have hndImp : impNames.Nodup := henc.importedNodup
    have aux : ∀ (A B : List String), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; simp
      | cons x xs ih =>
        intro B hndA hsubA
        simp only [List.nodup_cons] at hndA
        have hxB : x ∈ B := hsubA x (by simp)
        have hsub' : ∀ y ∈ xs, y ∈ B.erase x := by
          intro y hy
          have hyB : y ∈ B := hsubA y (List.mem_cons_of_mem _ hy)
          have hne : y ≠ x := fun hEq => hndA.1 (hEq ▸ hy)
          exact (List.mem_erase_of_ne hne).mpr hyB
        have hle := ih (B.erase x) hndA.2 hsub'
        have her := List.length_erase_of_mem hxB
        have hpos : 0 < B.length := List.length_pos_of_mem hxB
        simp only [List.length_cons]
        omega
    exact aux impNames (k.artifacts.map fun p => p.2.2.name) hndImp hSub
  simp only [List.length_map] at hImpLeK
  rw [hImpNamesLen] at hImpLeK
  have hpow : 2 ^ 32 = 4294967296 := by decide
  omega

private theorem wireRow_slot_eq_selfSlot_iff (r : parse.artifact.wire.Row) :
    (wireRow r).slot = Model.selfSlot ↔ r.slot = parse.artifact.wire.SELF_SLOT := by
  have hselfVal : (parse.artifact.wire.SELF_SLOT : U32).val = 4294967295 := by
    simp [parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, UScalar.ofNat, U32.rMax]
  have hmodVal : Model.selfSlot.toNat = 4294967295 := by decide
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    have h1 : (wireRow r).slot.toNat = Model.selfSlot.toNat := congrArg UInt32.toNat h
    have h2 : (wireRow r).slot.toNat = r.slot.val := by
      simp only [wireRow]
      exact Nat.mod_eq_of_lt r.slot.bv.isLt
    omega
  · intro h
    apply UInt32.toNat_inj.mp
    have h2 : (wireRow r).slot.toNat = r.slot.val := by
      simp only [wireRow]
      exact Nat.mod_eq_of_lt r.slot.bv.isLt
    rw [h2, h, hselfVal, hmodVal]

private theorem wireRow_index_toNat_local (r : parse.artifact.wire.Row) :
    (wireRow r).index.toNat = r.index.val := by
  simp only [wireRow]
  exact Nat.mod_eq_of_lt r.index.bv.isLt

private theorem wireRow_slot_toNat_local (r : parse.artifact.wire.Row) :
    (wireRow r).slot.toNat = r.slot.val := by
  simp only [wireRow]
  exact Nat.mod_eq_of_lt r.slot.bv.isLt

private theorem array_getElem?_eq_toList {α : Type} (a : _root_.Array α) (i : Nat) :
    a[i]? = a.toList[i]? := by
  simp

private theorem resolve_name_final
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc₁ enc₂ finalEnc : parse.artifact.arena.Encoder}
    {deps₁ : Nat → Nat → Model.Name}
    {decNames : Array Model.Name} {h : U32} {ref : parse.artifact.wire.Row}
    (henc₁ : EncoderStateOK enc₁ k M g ctr ownNames ownFn deps₁)
    (hcall : enc₁.name h = .ok (.Ok ref, enc₂))
    (hpreN : enc₂.rows.names.val <+: finalEnc.rows.names.val)
    (hfinalNames : List.Forall₂ (DenotesName s) finalEnc.rows.names.val decNames.toList) :
    ∃ nm, Model.lookupSelf decNames (wireRow ref) = some nm ∧ DenotesName s h nm := by
  obtain ⟨_, _, hslot, hget₂⟩ := encoder_name_self_only henc₁ hcall
  have hgetF : finalEnc.rows.names.val[ref.index.val]? = some h :=
    EncoderDeclarationExactProof.prefixGetElem?_some hpreN hget₂
  obtain ⟨nm, hdecGet, hden⟩ := List.Forall₂.getElem?_left hfinalNames hgetF
  refine ⟨nm, ?_, hden⟩
  unfold Model.lookupSelf
  have hsl : ((wireRow ref).slot == Model.selfSlot) = true :=
    beq_iff_eq.mpr ((wireRow_slot_eq_selfSlot_iff ref).mpr hslot)
  simp only [hsl, ↓reduceIte, wireRow_index_toNat_local, array_getElem?_eq_toList]
  exact hdecGet

private theorem resolve_level_final
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc₁ enc₂ finalEnc : parse.artifact.arena.Encoder}
    {deps₁ : Nat → Nat → Model.Name}
    {decLevels : Array Model.ULevel} {h : U32} {ref : parse.artifact.wire.Row}
    (henc₁ : EncoderStateOK enc₁ k M g ctr ownNames ownFn deps₁)
    (hcall : enc₁.level h = .ok (.Ok ref, enc₂))
    (hpreL : enc₂.rows.levels.val <+: finalEnc.rows.levels.val)
    (hfinalLevels : List.Forall₂ (DenotesLevel s) finalEnc.rows.levels.val decLevels.toList) :
    ∃ u, Model.lookupSelf decLevels (wireRow ref) = some u ∧ DenotesLevel s h u := by
  obtain ⟨_, _, hslot, hget₂⟩ := encoder_level_self_only henc₁ hcall
  have hgetF : finalEnc.rows.levels.val[ref.index.val]? = some h :=
    EncoderDeclarationExactProof.prefixGetElem?_some hpreL hget₂
  obtain ⟨u, hdecGet, hden⟩ := List.Forall₂.getElem?_left hfinalLevels hgetF
  refine ⟨u, ?_, hden⟩
  unfold Model.lookupSelf
  have hsl : ((wireRow ref).slot == Model.selfSlot) = true :=
    beq_iff_eq.mpr ((wireRow_slot_eq_selfSlot_iff ref).mpr hslot)
  simp only [hsl, ↓reduceIte, wireRow_index_toNat_local, array_getElem?_eq_toList]
  exact hdecGet

private theorem resolve_term_final
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc₁ enc₂ finalEnc : parse.artifact.arena.Encoder}
    {deps₁ depsFinal : Nat → Nat → Model.Name}
    {decTerms : Array Model.STerm} {h : U32} {ref : parse.artifact.wire.Row}
    (henc₁ : EncoderStateOK enc₁ k M g ctr ownNames ownFn deps₁)
    (hin₁ : enc₁.input = s)
    (hcall : enc₁.term h = .ok (.Ok ref, enc₂))
    (hpreT : enc₂.rows.terms.val <+: finalEnc.rows.terms.val)
    (hfinalTerms : List.Forall₂ (fun h' st => DenotesTerm s h' (st.inst ownFn depsFinal))
      finalEnc.rows.terms.val decTerms.toList)
    (hfinalAlloc : ∀ st ∈ decTerms.toList, STermRefsAllocated finalEnc ownNames st) :
    ∃ st, Model.lookupSelf decTerms (wireRow ref) = some st ∧
      DenotesTerm s h (st.inst ownFn depsFinal) ∧
      STermRefsAllocated finalEnc ownNames st := by
  obtain ⟨hin₂, _, deps₂, _, henc₂, hslot, nR, dN, lR, dL, tR, dT, st₂,
    hrN, hdN, hrL, hdL, hrT, hdT, hst₂Get, hdenH⟩ := encoder_term_self_only henc₁ hcall
  obtain ⟨nR', dN', lR', dL', tR', dT', hrN', hdN', hrL', hdL', hrT', hdT', _, hForall₂, _, _⟩ :=
    henc₂.termsTableOK
  have hEqN : nR' = nR := congrArg Prod.fst (Option.some.inj (hrN'.symm.trans hrN))
  have hEqDN : dN' = dN := Option.some.inj ((hEqN ▸ hdN').symm.trans hdN)
  have hEqL : lR' = lR := congrArg Prod.fst (Option.some.inj (hrL'.symm.trans hrL))
  have hEqDL : dL' = dL := Option.some.inj ((hEqDN ▸ hEqL ▸ hdL').symm.trans hdL)
  have hEqT : tR' = tR := congrArg Prod.fst (Option.some.inj (hrT'.symm.trans hrT))
  have hEqDT : dT' = dT := Option.some.inj ((hEqDL ▸ hEqT ▸ hdT').symm.trans hdT)
  rw [hEqDT] at hForall₂
  have hst₂List : dT.toList[ref.index.val]? = some st₂ := by
    rw [← array_getElem?_eq_toList]; exact hst₂Get
  obtain ⟨h', hh'₂, hdenH'₂⟩ := List.Forall₂.getElem?_right hForall₂ hst₂List
  have hh'F : finalEnc.rows.terms.val[ref.index.val]? = some h' :=
    EncoderDeclarationExactProof.prefixGetElem?_some hpreT hh'₂
  obtain ⟨stF, hstFList, hdenH'F⟩ := List.Forall₂.getElem?_left hfinalTerms hh'F
  rw [hin₂, hin₁] at hdenH hdenH'₂
  have hInstEq : stF.inst ownFn depsFinal = st₂.inst ownFn deps₂ :=
    DenotesTerm.functional hdenH'F hdenH'₂
  refine ⟨stF, ?_, hInstEq.symm ▸ hdenH, hfinalAlloc stF (List.mem_of_getElem? hstFList)⟩
  unfold Model.lookupSelf
  have hsl : ((wireRow ref).slot == Model.selfSlot) = true :=
    beq_iff_eq.mpr ((wireRow_slot_eq_selfSlot_iff ref).mpr hslot)
  simp only [hsl, ↓reduceIte, wireRow_index_toNat_local, array_getElem?_eq_toList]
  exact hstFList

private theorem resolve_decl_final
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc₁ enc₂ finalEnc : parse.artifact.arena.Encoder}
    {deps₁ depsFinal : Nat → Nat → Model.Name}
    {h : U32} {ref : parse.artifact.wire.Row}
    (henc₁ : EncoderStateOK enc₁ k M g ctr ownNames ownFn deps₁)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none)
    (hcall : enc₁.declaration h = .ok (.Ok ref, enc₂))
    (hpreI : enc₂.imported.val <+: finalEnc.imported.val)
    (hencF : EncoderStateOK finalEnc k M g ctr ownNames ownFn depsFinal)
    (hinF : finalEnc.input = s) :
    let dref := Model.decodeDRef (wireRow ref)
    DenotesName s h (dref.inst ownFn depsFinal) ∧
    DRefAllocated finalEnc ownNames dref := by
  obtain ⟨hin₂, _, deps₂, _, henc₂, hres⟩ := encoder_declaration_exact henc₁ hcall
  have hres' := hres ref rfl
  rcases hres' with ⟨hslot, hown⟩ | ⟨art, hart₂, hdecl⟩
  · have hsl : ((wireRow ref).slot == Model.selfSlot) = true :=
      beq_iff_eq.mpr ((wireRow_slot_eq_selfSlot_iff ref).mpr hslot)
    have hdref : Model.decodeDRef (wireRow ref) = .self ref.index.val := by
      unfold Model.decodeDRef
      simp only [hsl, ↓reduceIte, wireRow_index_toNat_local]
    rw [hdref]
    refine ⟨?_, (List.getElem?_eq_some_iff.mp hown).1⟩
    simpa only [Model.DRef.inst, hinF] using hencF.ownDen ref.index.val h hown
  · have hartF : finalEnc.imported.val[ref.slot.val]? = some art :=
      EncoderDeclarationExactProof.prefixGetElem?_some hpreI hart₂
    have hltLen : ref.slot.val < finalEnc.imported.val.length :=
      (List.getElem?_eq_some_iff.mp hartF).1
    have hleMax : finalEnc.imported.val.length ≤ 4294967295 :=
      imported_length_lt_selfSlot hencF hinv hnatNone
    have hneSelf : (wireRow ref).slot ≠ Model.selfSlot := by
      intro hEq
      have h1 := (wireRow_slot_eq_selfSlot_iff ref).mp hEq
      have hv : ref.slot.val = 4294967295 := by
        rw [h1]
        simp [parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, UScalar.ofNat, U32.rMax]
      omega
    have hsl : ((wireRow ref).slot == Model.selfSlot) = false :=
      beq_false_of_ne hneSelf
    have hdref : Model.decodeDRef (wireRow ref) = .dep ref.slot.val ref.index.val := by
      unfold Model.decodeDRef
      simp only [hsl, Bool.false_eq_true, ↓reduceIte, wireRow_slot_toNat_local, wireRow_index_toNat_local]
    rw [hdref]
    obtain ⟨_, _, _, _, _, _, _, _, hdepDen⟩ := hencF.importedValid ref.slot.val art hartF
    have hidxVal : (⟨BitVec.ofNat System.Platform.numBits ref.index.val⟩ : Usize).val = ref.index.val := by
      change (BitVec.ofNat System.Platform.numBits ref.index.val).toNat = ref.index.val
      have hlt : ref.index.val < 2 ^ System.Platform.numBits := by scalar_tac
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    refine ⟨?_, ⟨art, h, ⟨BitVec.ofNat System.Platform.numBits ref.index.val⟩, hartF, hidxVal, hdecl⟩⟩
    have hden := hdepDen ⟨BitVec.ofNat System.Platform.numBits ref.index.val⟩ h hdecl
    rw [hidxVal, hinF] at hden
    exact hden

/-! ## Section 4: Decoding `PayloadRec` / `DirMember` / `MemberWrites` / `BlockWrites` -/

private structure FinalTables (s : parse.Input) (k : Model.KM) (M : Model.ModuleArg)
    (g : RepGhost) (ctr : Nat) (ownNames : List U32)
    (ownFn : Nat → Model.Name) (depsFinal : Nat → Nat → Model.Name)
    (finalEnc : parse.artifact.arena.Encoder)
    (decNames : _root_.Array Model.Name) (decLevels : _root_.Array Model.ULevel)
    (decTerms : _root_.Array Model.STerm) : Prop where
  encOK : EncoderStateOK finalEnc k M g ctr ownNames ownFn depsFinal
  inputEq : finalEnc.input = s
  namesOK : List.Forall₂ (DenotesName s) finalEnc.rows.names.val decNames.toList
  levelsOK : List.Forall₂ (DenotesLevel s) finalEnc.rows.levels.val decLevels.toList
  termsOK : List.Forall₂ (fun h st => DenotesTerm s h (st.inst ownFn depsFinal))
    finalEnc.rows.terms.val decTerms.toList
  termsAlloc : ∀ st ∈ decTerms.toList, STermRefsAllocated finalEnc ownNames st

private theorem decode_payloadNameWrites_names
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {w w' : parse.artifact.wire.Writer} {keys : List U32}
    {refs : List parse.artifact.wire.Row} {mNames : List Model.Name}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hin : enc.input = s)
    (hw : PayloadNameWrites false w enc keys refs w' enc')
    (hgrow : EncGrow k M g ctr ownNames ownFn enc' finalEnc)
    (hden : List.Forall₂ (DenotesName s) keys mNames) :
    (refs.map wireRow).mapM (Model.lookupSelf decNames) = some mNames := by
  induction hw generalizing deps mNames with
  | nil =>
    cases hden
    rfl
  | @cons writer encoder key keys row records middle next final output selected written rest ih =>
    cases hden with
    | cons hd tl =>
      simp only [Bool.false_eq_true, ↓reduceIte] at selected
      obtain ⟨hin1, henc1, _, _⟩ := encoder_name_self_only henc selected
      have hgrow1 : EncGrow k M g ctr ownNames ownFn next finalEnc :=
        (EncGrow.of_payloadNameWrites rest).trans hgrow
      obtain ⟨_, _, hpreN, _, _, _, _, _⟩ := hgrow1 deps henc1
      obtain ⟨nm, hlook, hdenNm⟩ :=
        resolve_name_final henc selected hpreN ht.namesOK
      have hEq : nm = _ := DenotesName.functional hdenNm hd
      subst hEq
      have hRest := ih henc1 (hin1.trans hin) hgrow tl
      simp only [List.map_cons, List.mapM_cons, hlook, hRest, Bind.bind, Option.bind_some, Pure.pure]

private theorem decode_payloadNameWrites_decls
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {w w' : parse.artifact.wire.Writer} {keys : List U32}
    {refs : List parse.artifact.wire.Row} {mNames : List Model.Name}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none)
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hin : enc.input = s)
    (hw : PayloadNameWrites true w enc keys refs w' enc')
    (hgrow : EncGrow k M g ctr ownNames ownFn enc' finalEnc)
    (hden : List.Forall₂ (DenotesName s) keys mNames) :
    ((refs.map wireRow).map Model.decodeDRef).map (·.inst ownFn depsFinal) = mNames ∧
    ∀ d ∈ (refs.map wireRow).map Model.decodeDRef, DRefAllocated finalEnc ownNames d := by
  induction hw generalizing deps mNames with
  | nil =>
    cases hden
    exact ⟨rfl, fun _ h => by cases h⟩
  | @cons writer encoder key keys row records middle next final output selected written rest ih =>
    cases hden with
    | cons hd tl =>
      simp only [↓reduceIte] at selected
      obtain ⟨hin1, _, deps1, _, henc1, _⟩ := encoder_declaration_exact henc selected
      have hgrow1 : EncGrow k M g ctr ownNames ownFn next finalEnc :=
        (EncGrow.of_payloadNameWrites rest).trans hgrow
      obtain ⟨_, hpreI, _, _, _, _, _, _⟩ := hgrow1 deps1 henc1
      obtain ⟨hdenD, hallocD⟩ :=
        resolve_decl_final henc hinv hnatNone selected hpreI ht.encOK ht.inputEq
      have hEq : (Model.decodeDRef (wireRow row)).inst ownFn depsFinal = _ :=
        DenotesName.functional hdenD hd
      obtain ⟨hRestInst, hRestAlloc⟩ := ih henc1 (hin1.trans hin) hgrow tl
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, hEq, hRestInst]
      · intro d hdMem
        rcases List.mem_cons.mp hdMem with rfl | htail
        · exact hallocD
        · exact hRestAlloc d htail

private theorem decode_payloadNameWrites_decls_den
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {w w' : parse.artifact.wire.Writer} {keys : List U32}
    {refs : List parse.artifact.wire.Row}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none)
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hin : enc.input = s)
    (hw : PayloadNameWrites true w enc keys refs w' enc')
    (hgrow : EncGrow k M g ctr ownNames ownFn enc' finalEnc) :
    List.Forall₂ (DenotesName s) keys (((refs.map wireRow).map Model.decodeDRef).map (·.inst ownFn depsFinal)) ∧
    ∀ d ∈ (refs.map wireRow).map Model.decodeDRef, DRefAllocated finalEnc ownNames d := by
  induction hw generalizing deps with
  | nil =>
    exact ⟨.nil, fun _ h => by cases h⟩
  | @cons writer encoder key keys row records middle next final output selected written rest ih =>
    simp only [↓reduceIte] at selected
    obtain ⟨hin1, _, deps1, _, henc1, _⟩ := encoder_declaration_exact henc selected
    have hgrow1 : EncGrow k M g ctr ownNames ownFn next finalEnc :=
      (EncGrow.of_payloadNameWrites rest).trans hgrow
    obtain ⟨_, hpreI, _, _, _, _, _, _⟩ := hgrow1 deps1 henc1
    obtain ⟨hdenD, hallocD⟩ :=
      resolve_decl_final henc hinv hnatNone selected hpreI ht.encOK ht.inputEq
    obtain ⟨hRestDen, hRestAlloc⟩ := ih henc1 (hin1.trans hin) hgrow
    refine ⟨.cons hdenD hRestDen, ?_⟩
    intro d hdMem
    rcases List.mem_cons.mp hdMem with rfl | htail
    · exact hallocD
    · exact hRestAlloc d htail

private theorem forall₂_functional_local {α β : Type} {R : α → β → Prop}
    (hfun : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂)
    {xs : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs ys₁) (h₂ : List.Forall₂ R xs ys₂) : ys₁ = ys₂ := by
  induction h₁ generalizing ys₂ with
  | nil => cases h₂; rfl
  | cons hd1 _ ih =>
    cases h₂ with
    | cons hd2 tl2 => rw [hfun _ _ _ hd1 hd2, ih tl2]

private def DenotesArtifactIdentity (s : parse.Input) (own : Nat → Model.Name)
    (deps : Nat → Nat → Model.Name) : Model.SIdentity → Option (alloc.sync.Arc env.Identity) → Prop
  | .absent, none => True
  | .opaqueBody value, some id =>
      ∃ body, alloc.sync.Arc.deref id = .Body body false ∧ DenotesTerm s body (value.inst own deps)
  | .theoremFingerprint value, some id =>
      ∃ fp, alloc.sync.Arc.deref id = .Theorem fp ∧ value = fp.val
  | .former np ni ctors all nested rec refl unsafeFlag, some id =>
      ∃ params indices cs family n r f u,
        alloc.sync.Arc.deref id = .Inductive params indices cs family n r f u ∧
        np = params.val ∧ ni = indices.val ∧ nested = n.val ∧ rec = r ∧ refl = f ∧ unsafeFlag = u ∧
        List.Forall₂ (DenotesName s) cs.val (ctors.map (·.inst own deps)) ∧
        List.Forall₂ (DenotesName s) family.val (all.map (·.inst own deps))
  | .ctor parent np nf unsafeFlag, some id =>
      ∃ induct params fields u,
        alloc.sync.Arc.deref id = .Constructor induct params fields u ∧
        np = params.val ∧ nf = fields.val ∧ unsafeFlag = u ∧ DenotesName s induct (parent.inst own deps)
  | _, _ => False

private theorem DenotesArtifactIdentity.identityAgrees {s : parse.Input} {raw : env.Decl} {wire : Model.SRow}
    {own : Nat → Model.Name} {deps : Nat → Nat → Model.Name} {i : Nat}
    {es : List Model.Entry} {d : Model.Decl} {rows : U32 → Option env.Decl} {key : U32}
    (identity : DenotesArtifactIdentity s own deps wire.identity raw.identity)
    (row : DenotesRow s raw (wire.inst own deps i))
    (prior : DeclIdentityOK s es rows) (installed : rows key = some raw)
    (entry : ∀ e ∈ es, Model.declName e.decl = some (wire.inst own deps i).name → e.decl = d) :
    wire.IdentityAgrees own deps i d := by
  have known := prior key raw installed
  let r := wire.inst own deps i
  let sig : Model.Signature := ⟨r.name, r.params, r.type⟩
  have signature : ∀ p : Model.Signature, DenotesSig s raw p → p = sig := by
    rintro ⟨nm, ps, ty⟩ ⟨nameDen, paramsDen, typeDen⟩
    have namesEqual := DenotesName.functional nameDen row.name
    have paramsEqual := forall₂_functional_local (R := DenotesName s) (fun _ _ _ a b => DenotesName.functional a b) paramsDen row.params
    have typesEqual := DenotesTerm.functional typeDen row.type
    change nm = r.name at namesEqual
    change ps = r.params at paramsEqual
    change ty = r.type at typesEqual
    simp only [sig, namesEqual, paramsEqual, typesEqual]
  unfold Model.SRow.IdentityAgrees
  cases wireId : wire.identity <;> cases rawId : raw.identity <;>
    simp only [wireId, rawId, DenotesArtifactIdentity] at identity known ⊢
  case opaqueBody.some value id =>
    obtain ⟨body, shape, denotes⟩ := identity
    rw [show id = .Body body false from shape] at known
    obtain ⟨e, mem, named, v, u, decl, prevSig, prevValue, safety⟩ := known
    have sigEq := signature named prevSig
    subst named
    have same := entry e mem (by rw [decl]; rfl)
    rw [← same, decl, DenotesTerm.functional prevValue denotes, ← row.unsafeEq, safety]
  case theoremFingerprint.some fp id =>
    obtain ⟨tag, shape, _⟩ := identity
    rw [show id = .Theorem tag from shape] at known
    obtain ⟨e, mem, named, body, decl, prevSig⟩ := known
    have sigEq := signature named prevSig
    subst named
    have same := entry e mem (by rw [decl]; rfl)
    exact ⟨body, same.symm.trans decl⟩
  case former.some np ni ctors family nested rec refl uf id =>
    obtain ⟨p, n, cs, all, nest, recId, reflId, u, shape, hnp, hni, _, _, _, hu, hctors, hall⟩ := identity
    rw [show id = .Inductive p n cs all nest recId reflId u from shape] at known
    obtain ⟨rec', refl', nest', res', idx', concrete, safety⟩ := known
    have kind := row.kind
    rw [concrete] at kind
    cases modeled : r.kind <;> rw [show (wire.inst own deps i).kind = _ from modeled] at kind <;> try exact kind.elim
    case former pₘ nₘ csₘ recₘ reflₘ nestₘ allₘ resₘ idxₘ =>
      obtain ⟨hp, hi, hcs, _, _, _, hmembers, _, _⟩ := kind
      have csEq := forall₂_functional_local (R := DenotesName s) (fun _ _ _ a b => DenotesName.functional a b) hcs hctors
      have allEq := forall₂_functional_local (R := DenotesName s) (fun _ _ _ a b => DenotesName.functional a b) hmembers hall
      exact ⟨row.unsafeEq.symm.trans (safety.trans hu.symm), recₘ, reflₘ, nestₘ, resₘ, idxₘ,
        by rw [← hp, ← hi, ← hnp, ← hni, csEq, allEq]⟩
  case ctor.some parent np nf uf id =>
    obtain ⟨ind, p, f, u, shape, hp, hf, hu, parentDen⟩ := identity
    rw [show id = .Constructor ind p f u from shape] at known
    obtain ⟨concrete, safety⟩ := known
    have kind := row.kind
    rw [concrete] at kind
    cases modeled : r.kind <;> rw [show (wire.inst own deps i).kind = _ from modeled] at kind <;> try exact kind.elim
    case ctor parentₘ pₘ fₘ =>
      obtain ⟨den, par, fields⟩ := kind
      exact ⟨row.unsafeEq.symm.trans (safety.trans hu.symm),
        by rw [← par, ← fields, ← hp, ← hf, DenotesName.functional den parentDen]⟩

private theorem mem_flatMap_eq_of_nodup {α β γ : Type} {f : α → List β} {g : β → γ}
    {xs : List α} (hnd : ((xs.flatMap f).map g).Nodup)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ xs) (ha₂ : a₂ ∈ xs)
    {b₁ b₂ : β} (hb₁ : b₁ ∈ f a₁) (hb₂ : b₂ ∈ f a₂)
    (heq : g b₁ = g b₂) : a₁ = a₂ := by
  induction xs with
  | nil => cases ha₁
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.nodup_append] at hnd
    rcases List.mem_cons.mp ha₁ with rfl | ha₁' <;> rcases List.mem_cons.mp ha₂ with rfl | ha₂'
    · rfl
    · exfalso
      exact hnd.2.2 (g b₁) (List.mem_map_of_mem hb₁) (g b₂)
        (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a₂, ha₂', hb₂⟩)) heq
    · exfalso
      exact hnd.2.2 (g b₂) (List.mem_map_of_mem hb₂) (g b₁)
        (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a₁, ha₁', hb₁⟩)) heq.symm
    · exact ih hnd.2.1 ha₁' ha₂'

private theorem rowsOf_declName_mem {before : List Model.Entry} {d : Model.Decl}
    {rows : List Model.Row} {nm : Model.Name}
    (hrows : Model.RowsOf before d rows) (hnm : Model.declName d = some nm) :
    ∃ r ∈ rows, r.name = nm := by
  cases d with
  | «axiom» sig u =>
    simp only [Model.declName, Option.some.injEq] at hnm; subst hnm
    cases u with
    | false => obtain ⟨_, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
    | true => obtain ⟨_, _, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  | definition sig v hints sf =>
    simp only [Model.declName, Option.some.injEq] at hnm; subst hnm
    cases sf with
    | safe => obtain ⟨_, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
    | «unsafe» => obtain ⟨_, _, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
    | «partial» => obtain ⟨_, _, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  | «theorem» sig v =>
    simp only [Model.declName, Option.some.injEq] at hnm; subst hnm
    obtain ⟨_, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  | «opaque» sig v u =>
    simp only [Model.declName, Option.some.injEq] at hnm; subst hnm
    cases u with
    | false => obtain ⟨_, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
    | true => obtain ⟨_, _, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  | quotient sig qk =>
    simp only [Model.declName, Option.some.injEq] at hnm; subst hnm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hrows; rw [h]; exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  | «inductive» _ _ => simp [Model.declName] at hnm
  | mutualDefs _ _ => simp [Model.declName] at hnm

private theorem flatten_getElem?_of_block_local {α : Type} {blocks : List (List α)} {b j : Nat}
    {block : List α} {row : α} (atBlock : blocks[b]? = some block)
    (atRow : block[j]? = some row) :
    blocks.flatten[((blocks.take b).map List.length).sum + j]? = some row := by
  induction blocks generalizing b with
  | nil => simp at atBlock
  | cons first blocks ih =>
    cases b with
    | zero =>
      have same : first = block := Option.some.inj atBlock
      subst block
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons]
      rw [List.getElem?_append_left inside]
      exact atRow
    | succ b =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.flatten_cons]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih atBlock

private theorem decode_ruleOperandsWritten
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {rules : List env.Rule} {recs : List RuleRec} {mRules : List Model.Rule}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none)
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hin : enc.input = s)
    (hw : RuleOperandsWritten enc rules recs enc')
    (hgrow : EncGrow k M g ctr ownNames ownFn enc' finalEnc)
    (hden : List.Forall₂ (DenotesRule s) rules mRules) :
    ∃ sRules : List Model.SRule,
      recs.mapM (fun rl =>
        (Model.lookupSelf decTerms rl.rhs).bind fun rhs' =>
          some (Model.SRule.mk (Model.decodeDRef rl.ctor) rl.fields rhs')) = some sRules ∧
      sRules.map (·.inst ownFn depsFinal) = mRules ∧
      ∀ srl ∈ sRules, DRefAllocated finalEnc ownNames srl.ctor ∧
        STermRefsAllocated finalEnc ownNames srl.rhs := by
  induction hw generalizing deps mRules with
  | nil =>
    cases hden
    exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | @cons encoder afterCtor afterRhs final rule rules ctorRef rhsRef records hctor hrhs rest ih =>
    cases hden with
    | @cons _ mRule _ mRest hd tl =>
      obtain ⟨hin1, _, deps1, _, henc1, _⟩ := encoder_declaration_exact henc hctor
      obtain ⟨hin2, _, deps2, _, henc2, _⟩ := encoder_term_self_only henc1 hrhs
      have hgrow2 : EncGrow k M g ctr ownNames ownFn afterRhs finalEnc :=
        (EncGrow.of_ruleOperandsWritten rest).trans hgrow
      have hgrow1 : EncGrow k M g ctr ownNames ownFn afterCtor finalEnc :=
        (EncGrow.of_term hrhs).trans hgrow2
      obtain ⟨_, hpreI1, _, _, _, _, _, _⟩ := hgrow1 deps1 henc1
      obtain ⟨_, _, _, _, hpreT2, _, _, _⟩ := hgrow2 deps2 henc2
      obtain ⟨hdenCtor, hallocCtor⟩ :=
        resolve_decl_final henc hinv hnatNone hctor hpreI1 ht.encOK ht.inputEq
      obtain ⟨rhsST, hlookRhs, hdenRhs, hallocRhs⟩ :=
        resolve_term_final henc1 (hin1.trans hin) hrhs hpreT2 ht.termsOK ht.termsAlloc
      obtain ⟨sRest, hmapRest, hinstRest, hallocRest⟩ := ih henc2 (hin2.trans (hin1.trans hin)) hgrow tl
      refine ⟨⟨Model.decodeDRef (wireRow ctorRef), rule.nfields.val, rhsST⟩ :: sRest, ?_, ?_, ?_⟩
      · rw [List.mapM_cons]
        dsimp only
        rw [hlookRhs]
        simp only [Option.bind_some, Bind.bind, hmapRest, Pure.pure]
      · simp only [List.map_cons, hinstRest]
        congr 1
        unfold Model.SRule.inst
        cases mRule with
        | mk mCtor mFields mRhs =>
          obtain ⟨hctorDen, hnf, hrhsDen⟩ := hd
          have hC := DenotesName.functional hdenCtor hctorDen
          have hR := DenotesTerm.functional hdenRhs hrhsDen
          simp only [hC, hnf, hR]
      · intro srl hsrl
        rcases List.mem_cons.mp hsrl with rfl | htail
        · exact ⟨hallocCtor, hallocRhs⟩
        · exact hallocRest srl htail

private theorem decodeHint_of_payloadHintRead {dh : DefHint} {rh : env.Hints}
    (h : PayloadHintRead dh rh) : Model.decodeHint dh = hintsOfRaw rh := by
  cases dh <;> cases rh <;> simp [PayloadHintRead, Model.decodeHint, hintsOfRaw] at h ⊢
  exact h

private theorem decodeQuotKind_of_payloadQuotKindRead {q : QuotKind} {native : String} {qk : Model.QuotKind}
    (hr : PayloadQuotKindRead q native) (hk : quotKindOfStr? native = some qk) :
    Model.decodeQuotKind q = qk := by
  cases q <;> simp only [PayloadQuotKindRead] at hr <;> subst hr <;>
    simp [quotKindOfStr?, Model.decodeQuotKind] at hk ⊢ <;> exact hk

private theorem decode_payloadKind
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {typeEnc kindEnc finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {rk : env.Kind} {mk : Model.Kind} {wire : KindRec}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none)
    (henc : EncoderStateOK typeEnc k M g ctr ownNames ownFn deps)
    (hin : typeEnc.input = s)
    (hw : PayloadKindWritten typeEnc kindEnc rk wire)
    (hgrow : EncGrow k M g ctr ownNames ownFn kindEnc finalEnc)
    (hden : DenotesKind s rk mk)
    (hquot : ∀ qk fam eqName, mk = .quotient qk fam eqName → fam = `Quot ∧ eqName = `Eq) :
    ∃ sk : Model.SKind,
      Model.decodeKind decLevels decTerms wire = some sk ∧
      sk.inst ownFn depsFinal = mk ∧
      ∀ dr ∈ sk.refs, DRefAllocated finalEnc ownNames dr := by
  cases rk with
  | Axiom =>
    cases mk <;> simp [DenotesKind] at hden
    obtain ⟨_, rfl⟩ := hw
    exact ⟨.axiom, rfl, rfl, fun _ h => by cases h⟩
  | Definition val hints =>
    cases mk <;> simp [DenotesKind] at hden
    obtain ⟨hdenVal, hhints⟩ := hden
    obtain ⟨ref, hterm, hintRec, hhintRead, rfl⟩ := hw
    obtain ⟨_, _, deps1, _, henc1, _⟩ := encoder_term_self_only henc hterm
    obtain ⟨_, _, _, _, hpreT, _, _, _⟩ := hgrow deps1 henc1
    obtain ⟨vST, hlook, hdenV, hallocV⟩ :=
      resolve_term_final henc hin hterm hpreT ht.termsOK ht.termsAlloc
    have hEqV := DenotesTerm.functional hdenV hdenVal
    have hEqH := (decodeHint_of_payloadHintRead hhintRead).trans hhints
    refine ⟨.definition vST (Model.decodeHint hintRec), ?_, ?_, ?_⟩
    · simp [Model.decodeKind, hlook]
    · simp [Model.SKind.inst, hEqV, hEqH]
    · intro dr hdr
      exact sTermRefsAllocated_refs vST hallocV dr hdr
  | Opaque =>
    cases mk <;> simp [DenotesKind] at hden
    obtain ⟨_, rfl⟩ := hw
    exact ⟨.opaque, rfl, rfl, fun _ h => by cases h⟩
  | Inductive np ni ctors rec refl nst all res idx =>
    cases mk <;> simp [DenotesKind] at hden
    obtain ⟨hnp, hni, hctorsDen, hrec, hrefl, hnst, hallDen, hresDen, hidxDen⟩ := hden
    obtain ⟨w1, w2, w3, w4, e1, e2, e3, ctorRefs, allRefs, resRef, idxRef,
      hctorsW, hallW, hresW, hidxW, rfl⟩ := hw
    have hg3 : EncGrow k M g ctr ownNames ownFn e3 finalEnc := (EncGrow.of_level hidxW).trans hgrow
    have hg2 : EncGrow k M g ctr ownNames ownFn e2 finalEnc := (EncGrow.of_level hresW).trans hg3
    have hg1 : EncGrow k M g ctr ownNames ownFn e1 finalEnc := (EncGrow.of_payloadNameWrites hallW).trans hg2
    obtain ⟨hin1, _, _, _, _, deps1, _, henc1, _⟩ := EncGrow.of_payloadNameWrites hctorsW deps henc
    obtain ⟨_, _, _, _, _, deps2, _, henc2, _⟩ := EncGrow.of_payloadNameWrites hallW deps1 henc1
    obtain ⟨_, henc3, _, _⟩ := encoder_level_self_only henc2 hresW
    obtain ⟨_, henc4, _, _⟩ := encoder_level_self_only henc3 hidxW
    obtain ⟨_, _, _, hpreL3, _, _, _, _⟩ := hg3 deps2 henc3
    obtain ⟨_, _, _, hpreL4, _, _, _, _⟩ := hgrow deps2 henc4
    obtain ⟨hctorsInst, hctorsAlloc⟩ :=
      decode_payloadNameWrites_decls ht hinv hnatNone henc hin hctorsW hg1 hctorsDen
    obtain ⟨hallInst, hallAlloc⟩ :=
      decode_payloadNameWrites_decls ht hinv hnatNone henc1 (hin1.trans hin) hallW hg2 hallDen
    obtain ⟨resU, hlookRes, hdenRes⟩ :=
      resolve_level_final henc2 hresW hpreL3 ht.levelsOK
    obtain ⟨idxU, hlookIdx, hdenIdx⟩ :=
      resolve_level_final henc3 hidxW hpreL4 ht.levelsOK
    have hEqRes := DenotesLevel.functional hdenRes hresDen
    have hEqIdx := DenotesLevel.functional hdenIdx hidxDen
    refine ⟨.former np.val ni.val ((ctorRefs.map wireRow).map Model.decodeDRef) rec refl nst.val
      ((allRefs.map wireRow).map Model.decodeDRef) resU idxU, ?_, ?_, ?_⟩
    · simp [Model.decodeKind, hlookRes, hlookIdx]
    · simp only [Model.SKind.inst, hnp, hni, hctorsInst, hrec, hrefl, hnst, hallInst, hEqRes, hEqIdx]
    · intro dr hdr
      rcases List.mem_append.mp hdr with h1 | h2
      · exact hctorsAlloc dr h1
      · exact hallAlloc dr h2
  | Constructor owner np nf =>
    cases mk <;> simp [DenotesKind] at hden
    obtain ⟨hownDen, hnp, hnf⟩ := hden
    obtain ⟨ownerRef, hdecl, rfl⟩ := hw
    obtain ⟨_, _, deps1, _, henc1, _⟩ := encoder_declaration_exact henc hdecl
    obtain ⟨_, hpreI, _, _, _, _, _, _⟩ := hgrow deps1 henc1
    obtain ⟨hdenOwn, hallocOwn⟩ :=
      resolve_decl_final henc hinv hnatNone hdecl hpreI ht.encOK ht.inputEq
    have hEqOwn := DenotesName.functional hdenOwn hownDen
    refine ⟨.ctor (Model.decodeDRef (wireRow ownerRef)) np.val nf.val, rfl, ?_, ?_⟩
    · simp [Model.SKind.inst, hEqOwn, hnp, hnf]
    · intro dr hdr
      simp only [Model.SKind.refs, List.mem_singleton] at hdr
      subst hdr
      exact hallocOwn
  | Recursor np ni nm nmin rules kf owner =>
    cases mk <;> simp [DenotesKind] at hden
    obtain ⟨hnp, hni, hnm, hnmin, hrulesDen, hkf, hownDen⟩ := hden
    obtain ⟨ownerRef, ownerEnc, ruleRecs, hdecl, hrulesW, rfl⟩ := hw
    obtain ⟨hin1, _, deps1, _, henc1, _⟩ := encoder_declaration_exact henc hdecl
    have hg1 : EncGrow k M g ctr ownNames ownFn ownerEnc finalEnc :=
      (EncGrow.of_ruleOperandsWritten hrulesW).trans hgrow
    obtain ⟨_, hpreI1, _, _, _, _, _, _⟩ := hg1 deps1 henc1
    obtain ⟨hdenOwn, hallocOwn⟩ :=
      resolve_decl_final henc hinv hnatNone hdecl hpreI1 ht.encOK ht.inputEq
    obtain ⟨sRules, hmapR, hinstR, hallocR⟩ :=
      decode_ruleOperandsWritten ht hinv hnatNone henc1 (hin1.trans hin) hrulesW hgrow hrulesDen
    have hEqOwn := DenotesName.functional hdenOwn hownDen
    refine ⟨.recursor np.val ni.val nm.val nmin.val sRules kf (Model.decodeDRef (wireRow ownerRef)),
      ?_, ?_, ?_⟩
    · unfold Model.decodeKind
      simp only [Bind.bind]
      rw [hmapR]
      rfl
    · simp only [Model.SKind.inst, hnp, hni, hnm, hnmin, hinstR, hkf, hEqOwn]
    · intro dr hdr
      rcases List.mem_cons.mp hdr with rfl | hrest
      · exact hallocOwn
      · obtain ⟨srl, hsrl, hmem⟩ := List.mem_flatMap.mp hrest
        obtain ⟨hC, hR⟩ := hallocR srl hsrl
        rcases List.mem_cons.mp hmem with rfl | hmemR
        · exact hC
        · exact sTermRefsAllocated_refs srl.rhs hR dr hmemR
  | Quot native =>
    cases mk with
    | quotient qk fam eqName =>
      simp only [DenotesKind] at hden
      obtain ⟨_, q, hqRead, rfl⟩ := hw
      have hqk := decodeQuotKind_of_payloadQuotKindRead hqRead hden
      obtain ⟨hfam, heq⟩ := hquot qk fam eqName rfl
      refine ⟨.quotient (Model.decodeQuotKind q), rfl, ?_, fun _ h => by cases h⟩
      simp [Model.SKind.inst, hqk, hfam, heq]
    | _ => simp [DenotesKind] at hden

private theorem decode_payloadIdentity
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {kindEnc enc' finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {id : Option (alloc.sync.Arc env.Identity)} {wire : IdentityRec}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none)
    (henc : EncoderStateOK kindEnc k M g ctr ownNames ownFn deps)
    (hin : kindEnc.input = s)
    (hw : PayloadIdentityWritten kindEnc enc' id wire)
    (hgrow : EncGrow k M g ctr ownNames ownFn enc' finalEnc) :
    ∃ sid : Model.SIdentity,
      Model.decodeIdentity decTerms wire = some sid ∧
      (∀ dr ∈ sid.refs, DRefAllocated finalEnc ownNames dr) ∧
      DenotesArtifactIdentity s ownFn depsFinal sid id := by
  cases id with
  | none =>
    obtain ⟨_, rfl⟩ := hw
    exact ⟨.absent, rfl, (fun _ h => by cases h), trivial⟩
  | some arcId =>
    simp only [PayloadIdentityWritten] at hw
    cases hd : alloc.sync.Arc.deref arcId with
    | Body val isThm =>
      rw [hd] at hw
      cases isThm with
      | true => exact False.elim hw
      | false =>
        obtain ⟨ref, hterm, rfl⟩ := hw
        obtain ⟨_, _, deps1, _, henc1, _⟩ := encoder_term_self_only henc hterm
        obtain ⟨_, _, _, _, hpreT, _, _, _⟩ := hgrow deps1 henc1
        obtain ⟨bST, hlook, hdenB, hallocB⟩ := resolve_term_final henc hin hterm hpreT ht.termsOK ht.termsAlloc
        exact ⟨.opaqueBody bST, by simp [Model.decodeIdentity, hlook],
          fun dr hdr => sTermRefsAllocated_refs bST hallocB dr hdr, ⟨val, hd, hdenB⟩⟩
    | Theorem fp =>
      rw [hd] at hw
      obtain ⟨_, rfl⟩ := hw
      exact ⟨.theoremFingerprint fp.val, rfl, (fun _ h => by cases h), ⟨fp, hd, rfl⟩⟩
    | Inductive np ni ctors all nst rec refl u =>
      rw [hd] at hw
      obtain ⟨w1, w2, w3, w4, e1, ctorRefs, allRefs, hctorsW, hallW, rfl⟩ := hw
      have hg1 : EncGrow k M g ctr ownNames ownFn e1 finalEnc :=
        (EncGrow.of_payloadNameWrites hallW).trans hgrow
      obtain ⟨hin1, _, _, _, _, deps1, _, henc1, _⟩ := EncGrow.of_payloadNameWrites hctorsW deps henc
      obtain ⟨hctorsDen, hctorsAlloc⟩ :=
        decode_payloadNameWrites_decls_den ht hinv hnatNone henc hin hctorsW hg1
      obtain ⟨hallDen, hallAlloc⟩ :=
        decode_payloadNameWrites_decls_den ht hinv hnatNone henc1 (hin1.trans hin) hallW hgrow
      refine ⟨.former np.val ni.val ((ctorRefs.map wireRow).map Model.decodeDRef)
        ((allRefs.map wireRow).map Model.decodeDRef) nst.val rec refl u, rfl, ?_,
        ⟨np, ni, ctors, all, nst, rec, refl, u, hd, rfl, rfl, rfl, rfl, rfl, rfl, hctorsDen, hallDen⟩⟩
      intro dr hdr
      rcases List.mem_append.mp hdr with h1 | h2
      · exact hctorsAlloc dr h1
      · exact hallAlloc dr h2
    | Constructor owner np nf u =>
      rw [hd] at hw
      obtain ⟨ownerRef, hdecl, rfl⟩ := hw
      obtain ⟨_, _, deps1, _, henc1, _⟩ := encoder_declaration_exact henc hdecl
      obtain ⟨_, hpreI, _, _, _, _, _, _⟩ := hgrow deps1 henc1
      obtain ⟨hdenOwn, hallocOwn⟩ :=
        resolve_decl_final henc hinv hnatNone hdecl hpreI ht.encOK ht.inputEq
      refine ⟨.ctor (Model.decodeDRef (wireRow ownerRef)) np.val nf.val u, rfl, ?_,
        ⟨owner, np, nf, u, hd, rfl, rfl, rfl, hdenOwn⟩⟩
      intro dr hdr
      simp only [Model.SIdentity.refs, List.mem_singleton] at hdr
      subst hdr
      exact hallocOwn

private theorem committed_display_name_eq {s : parse.Input} {key display : U32}
    (h : parse.views.Input.committed_display_name s key = Result.ok display) :
    ∃ o, lookupModU32 s.views.copy_of key = Result.ok o ∧ o.getD key = display := by
  unfold parse.views.Input.committed_display_name at h
  change (do
    let o ← lookupModU32 s.views.copy_of key
    let o1 ← core.option.OptionShared0T.copied core.marker.CopyU32 o
    Result.ok (core.option.Option.unwrap_or o1 key)) = Result.ok display at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  refine ⟨o, ho, ?_⟩
  cases o with
  | none =>
    simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or] at h
    exact h
  | some v =>
    simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or] at h
    exact h

private theorem decode_one_row
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc named nextEnc finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {key display : U32} {dispRef : parse.artifact.wire.Row}
    {d : env.Decl} {r : Model.Row} {parent : Option Usize} {dm : DirMember} {pl : PayloadRec}
    {flatIdx : Nat}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hrep : RepMPrePublish s k M g ctr)
    (hinv : PrePublishInv k M)
    (hnatNone : k.artifactOf M.index = none)
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hin : enc.input = s)
    (hden : DenotesRow s d r)
    (hdenKey : DenotesName s key r.name)
    (hownFn : ownFn flatIdx = r.name)
    (hquot : ∀ qk fam eqName, r.kind = .quotient qk fam eqName → fam = `Quot ∧ eqName = `Eq)
    (hdisp : parse.views.Input.committed_display_name s key = Result.ok display)
    (hreloc : parse.artifact.decls.check_relocation s display key = Result.ok (.Ok ()))
    (hnamed : enc.name display = Result.ok (.Ok dispRef, named))
    (hpf : PayloadFieldsWritten named nextEnc d pl)
    (hdmDisp : dm.display = wireRow dispRef)
    (hdmPar : dm.parent = parent.map UScalar.val)
    (hgrow : EncGrow k M g ctr ownNames ownFn nextEnc finalEnc) :
    ∃ sr : Model.SRow,
      Model.decodeRow decNames decLevels decTerms dm pl = some sr ∧
      DenotesName s display sr.display ∧
      sr.parent = parent.map UScalar.val ∧
      sr.inst ownFn depsFinal flatIdx = r ∧
      (∀ dr ∈ sr.refs, DRefAllocated finalEnc ownNames dr) ∧
      ((sr.display ∈ Model.fixedNames → ownFn flatIdx = sr.display) ∧
       (sr.display ∉ Model.fixedNames → ownFn flatIdx ∉ Model.fixedNames)) ∧
      DenotesArtifactIdentity s ownFn depsFinal sr.identity d.identity := by
  obtain ⟨huW, hpW, counted, namesEnd, namesEnc, typeEnc, params, typeRef,
    hpw, hty, hplP, hplTy, kindEnc, hkdW, hidW⟩ := hpf
  obtain ⟨hinNamed, hencNamed, _, _⟩ := encoder_name_self_only henc hnamed
  have hgKind : EncGrow k M g ctr ownNames ownFn kindEnc finalEnc :=
    (EncGrow.of_payloadIdentityWritten hidW).trans hgrow
  have hgType : EncGrow k M g ctr ownNames ownFn typeEnc finalEnc :=
    (EncGrow.of_payloadKindWritten hkdW).trans hgKind
  have hgNames : EncGrow k M g ctr ownNames ownFn namesEnc finalEnc :=
    (EncGrow.of_term hty).trans hgType
  have hgNamed : EncGrow k M g ctr ownNames ownFn named finalEnc := (EncGrow.of_payloadNameWrites hpw).trans hgNames
  obtain ⟨_, _, hpreNamedN, _, _, _, _, _⟩ := hgNamed deps hencNamed
  obtain ⟨dispNm, hlookDisp, hdenDisp⟩ :=
    resolve_name_final henc hnamed hpreNamedN ht.namesOK
  obtain ⟨hinNames, _, _, _, _, depsNames, _, hencNames, _⟩ :=
    EncGrow.of_payloadNameWrites hpw deps hencNamed
  obtain ⟨hinType, _, depsType, _, hencType, _⟩ := encoder_term_self_only hencNames hty
  obtain ⟨hinKind, _, _, _, _, depsKind, _, hencKind, _⟩ :=
    EncGrow.of_payloadKindWritten hkdW depsType hencType
  obtain ⟨_, _, _, _, hpreTypeT, _, _, _⟩ := hgType depsType hencType
  have hmapParams : pl.params.mapM (Model.lookupSelf decNames) = some r.params := by
    rw [hplP]
    exact decode_payloadNameWrites_names ht hencNamed (hinNamed.trans hin) hpw hgNames hden.params
  obtain ⟨tyST, hlookTy, hdenTy, hallocTy⟩ :=
    resolve_term_final hencNames (hinNames.trans (hinNamed.trans hin)) hty hpreTypeT ht.termsOK ht.termsAlloc
  have hTyEq : tyST.inst ownFn depsFinal = r.type := DenotesTerm.functional hdenTy hden.type
  obtain ⟨sk, hdecK, hskInst, hskAlloc⟩ :=
    decode_payloadKind ht hinv hnatNone hencType (hinType.trans (hinNames.trans (hinNamed.trans hin)))
      hkdW hgKind hden.kind hquot
  obtain ⟨sid, hdecId, hsidAlloc, hsidDen⟩ :=
    decode_payloadIdentity ht hinv hnatNone hencKind
      (hinKind.trans (hinType.trans (hinNames.trans (hinNamed.trans hin)))) hidW hgrow
  let sr : Model.SRow := ⟨dispNm, dm.parent, r.params, tyST, sk, pl.unsafeFlag, pl.partialFlag, sid⟩
  refine ⟨sr, ?_, hdenDisp, hdmPar, ?_, ?_, ?_, hsidDen⟩
  · unfold Model.decodeRow
    simp only [hdmDisp, hlookDisp, hmapParams, hplTy, hlookTy, hdecK, hdecId,
      Bind.bind, Option.bind_some, sr]
  · unfold Model.SRow.inst
    have hu : pl.unsafeFlag = r.unsafeFlag := huW.trans hden.unsafeEq
    have hp : pl.partialFlag = r.partialFlag := hpW.trans hden.partialEq
    simp only [sr, hownFn, hTyEq, hskInst, hu, hp]
  · intro dr hdr
    rcases List.mem_append.mp hdr with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact sTermRefsAllocated_refs tyST hallocTy dr h1
      · exact hskAlloc dr h2
    · exact hsidAlloc dr h3
  · constructor
    · intro hfixed
      have hEqHandle : key = display := import_check_relocation_sim hrep.packed hdenDisp hreloc hfixed
      rw [hownFn]
      exact DenotesName.functional (hEqHandle ▸ hdenKey) hdenDisp
    · intro hnotFixed hownFixed
      obtain ⟨o, ho, hgetD⟩ := committed_display_name_eq hdisp
      cases o with
      | none =>
        simp only [Option.getD_none] at hgetD
        subst display
        have hEqNm : r.name = dispNm := DenotesName.functional hdenKey hdenDisp
        rw [hownFn, hEqNm] at hownFixed
        exact hnotFixed hownFixed
      | some dispH =>
        simp only [Option.getD_some] at hgetD
        subst dispH
        obtain ⟨_, _, cn, dn, hcn, hdn, hplace⟩ := hrep.views.copyOfPlacement key display ho
        have hcnEq : cn = r.name := DenotesName.functional hcn hdenKey
        have hdnEq : dn = dispNm := DenotesName.functional hdn hdenDisp
        rw [hcnEq, hdnEq] at hplace
        rcases viewNamePlacement_eq_or_copy hplace with hEq | hcopy
        · rw [hownFn, ← hEq] at hownFixed
          exact hnotFixed hownFixed
        · have hfalse := not_hasCopyComponent_fixed (ownFn flatIdx) hownFixed
          rw [hownFn] at hfalse
          rw [hcopy] at hfalse
          cases hfalse

/-! ### `readDirMember` / `readDirBlock` wire-length matching -/

private theorem takeBytes_drop {n : Nat} {xs ys r : WireBytes}
    (ht : takeBytes n xs = some (ys, r)) : n ≤ xs.length ∧ r = xs.drop n := by
  unfold takeBytes at ht
  split at ht
  · rename_i hle
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
    exact ⟨hle, rfl⟩
  · cases ht

private theorem readU32_drop {xs r : WireBytes} {v : Nat}
    (hu : readU32 xs = some (v, r)) : 4 ≤ xs.length ∧ r = xs.drop 4 := by
  unfold readU32 at hu
  simp only [Bind.bind, Pure.pure] at hu
  obtain ⟨ys, mid, ht, hlast⟩ := EncoderTablesTermsProof.bind_some hu
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hlast)
  exact takeBytes_drop ht

private theorem readRow_drop {xs r : WireBytes} {wr : WireRow}
    (hr : readRow xs = some (wr, r)) : 8 ≤ xs.length ∧ r = xs.drop 8 := by
  unfold readRow at hr
  simp only [Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hr
  obtain ⟨_, mid, hraw, hlast⟩ := EncoderTablesTermsProof.bind_some hr
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hlast)
  unfold readRawRow at hraw
  simp only [Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hraw
  obtain ⟨_, m1, h1, hraw⟩ := EncoderTablesTermsProof.bind_some hraw
  obtain ⟨_, m2, h2, hlast2⟩ := EncoderTablesTermsProof.bind_some hraw
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hlast2)
  obtain ⟨l1, r1⟩ := readU32_drop h1
  obtain ⟨l2, r2⟩ := readU32_drop h2
  rw [r2, r1, List.drop_drop]
  rw [r1, List.length_drop] at l2
  exact ⟨by omega, rfl⟩

private theorem readFlag_drop {xs r : WireBytes} {b : Bool}
    (hf : readFlag xs = some (b, r)) : 1 ≤ xs.length ∧ r = xs.drop 1 := by
  cases xs with
  | nil => simp [readFlag, readByte, Bind.bind, StateT.bind] at hf
  | cons bt tl =>
    simp only [readFlag, readByte, Bind.bind, StateT.bind, Option.bind_some] at hf
    split at hf
    · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hf
      exact ⟨by simp, hf.2.symm⟩
    · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hf
      exact ⟨by simp, hf.2.symm⟩
    · exact False.elim (EncoderTablesTermsProof.failure_some hf)

private theorem readGroup_drop {xs r : WireBytes} {g : BlockGroup}
    (hg : readGroup xs = some (g, r)) : 1 ≤ xs.length ∧ r = xs.drop 1 := by
  cases xs with
  | nil => simp [readGroup, readByte, Bind.bind, StateT.bind] at hg
  | cons bt tl =>
    simp only [readGroup, readByte, Bind.bind, StateT.bind, Option.bind_some] at hg
    split at hg
    · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hg; exact ⟨by simp, hg.2.symm⟩
    · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hg; exact ⟨by simp, hg.2.symm⟩
    · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hg; exact ⟨by simp, hg.2.symm⟩
    · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hg; exact ⟨by simp, hg.2.symm⟩
    · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hg; exact ⟨by simp, hg.2.symm⟩
    · exact False.elim (EncoderTablesTermsProof.failure_some hg)

private theorem readDirMember_len {bs rest : WireBytes} {dm : DirMember}
    (h : readDirMember bs = some (dm, rest)) :
    bs.length = rest.length + (if dm.parent.isSome then 17 else 13) := by
  unfold readDirMember at h
  simp only [Bind.bind, StateT.bind, Pure.pure] at h
  obtain ⟨disp, m1, h1, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨hp, m2, h2, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨l1, r1⟩ := readRow_drop h1
  obtain ⟨l2, r2⟩ := readFlag_drop h2
  cases hp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ar, m3, h3, hlast⟩ := EncoderTablesTermsProof.bind_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlast)
    obtain ⟨l3, r3⟩ := readU32_drop h3
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [r3, r2, r1, List.length_drop, List.length_drop, List.length_drop]
    rw [r2, r1, List.length_drop, List.length_drop] at l3
    rw [r1, List.length_drop] at l2
    omega
  | true =>
    simp only [↓reduceIte, Functor.map] at h
    obtain ⟨pOpt, m3, h3, h⟩ := EncoderTablesTermsProof.bind_some h
    cases hu : readU32 m2 with
    | none =>
      change Option.bind (readU32 m2) _ = some (pOpt, m3) at h3
      rw [hu] at h3
      cases h3
    | some q =>
      change Option.bind (readU32 m2) _ = some (pOpt, m3) at h3
      rw [hu] at h3
      simp only [Option.bind_some] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨ar, m4, h4, hlast⟩ := EncoderTablesTermsProof.bind_some h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlast)
      obtain ⟨l3, r3⟩ := readU32_drop hu
      obtain ⟨l4, r4⟩ := readU32_drop h4
      simp only [Option.isSome_some, ↓reduceIte]
      rw [r4, r3, r2, r1, List.length_drop, List.length_drop, List.length_drop, List.length_drop]
      rw [r3, r2, r1, List.length_drop, List.length_drop, List.length_drop] at l4
      rw [r2, r1, List.length_drop, List.length_drop] at l3
      rw [r1, List.length_drop] at l2
      omega

private theorem readMany_dirMember_len :
    ∀ (n : Nat) (bs : WireBytes) (dms : List DirMember),
      readMany n readDirMember bs = some (dms, []) →
      bs.length = (dms.map fun dm => if dm.parent.isSome then 17 else 13).sum := by
  intro n
  induction n with
  | zero =>
    intro bs dms h
    simp only [readMany, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro bs dms h
    simp only [readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at h
    obtain ⟨dm, mid, h1, h⟩ := EncoderTablesTermsProof.bind_some h
    obtain ⟨rest, tl, h2, hlast⟩ := EncoderTablesTermsProof.bind_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlast)
    have l1 := readDirMember_len h1
    have l2 := ih mid rest h2
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem readDirBlock_tail {tag : ModuleWire.Provenance} {bs : WireBytes} {blk : DirBlock}
    (h : readDirBlock tag bs = some (blk, [])) :
    37 ≤ bs.length ∧
    readMany blk.members.length readDirMember (bs.drop 37) = some (blk.members, []) := by
  unfold readDirBlock at h
  simp only [Bind.bind, StateT.bind, Pure.pure, StateT.pure] at h
  obtain ⟨grp, m1, hg, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨cnt, m2, hc, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨_, m3, hpos, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨_, m4, hsng, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨_, m5, hbt, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨dig, m6, hdig, h⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨mems, m7, hmems, hlast⟩ := EncoderTablesTermsProof.bind_some h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlast)
  obtain ⟨l1, hm1⟩ := readGroup_drop hg
  have hm2 : 4 ≤ m1.length ∧ m2 = m1.drop 4 := by
    unfold readCount at hc
    simp only [Bind.bind, Pure.pure] at hc
    obtain ⟨v, mid, hu, hc⟩ := EncoderTablesTermsProof.bind_some hc
    obtain ⟨_, hlast'⟩ := EncoderTablesTermsProof.guard_ob hc
    obtain ⟨_, hm2Eq⟩ := Prod.mk.inj (Option.some.inj hlast')
    obtain ⟨lu, ru⟩ := readU32_drop hu
    exact ⟨lu, hm2Eq.symm.trans ru⟩
  obtain ⟨_, hm3⟩ := EncoderTablesTermsProof.guard_some hpos
  obtain ⟨_, hm4⟩ := EncoderTablesTermsProof.guard_some hsng
  obtain ⟨_, hm5⟩ := EncoderTablesTermsProof.guard_some hbt
  have hm6 : 32 ≤ m5.length ∧ m6 = m5.drop 32 := by
    unfold readDigest at hdig
    split at hdig
    · rename_i hle
      obtain ⟨_, hm6Eq⟩ := Prod.mk.inj (Option.some.inj hdig)
      exact ⟨hle, hm6Eq.symm⟩
    · cases hdig
  have hlenMems : mems.length = cnt := by
    have aux : ∀ n xs ys r, readMany n readDirMember xs = some (ys, r) → ys.length = n := by
      intro n
      induction n with
      | zero =>
        intro xs ys r hh
        simp only [readMany, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hh
        rw [← hh.1]; rfl
      | succ n ih =>
        intro xs ys r hh
        simp only [readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hh
        obtain ⟨_, _, _, hh⟩ := EncoderTablesTermsProof.bind_some hh
        obtain ⟨ys', _, hrec, hlast'⟩ := EncoderTablesTermsProof.bind_some hh
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hlast')
        simp [ih _ _ _ hrec]
    exact aux cnt m6 mems ([] : WireBytes) hmems
  have hm6Eq : m6 = bs.drop 37 := by
    rw [hm6.2, hm5, hm4, hm3, hm2.2, hm1, List.drop_drop, List.drop_drop]
  have hle37 : 37 ≤ bs.length := by
    have h2 := hm2.1
    have h5 := hm6.1
    rw [hm5, hm4, hm3, hm2.2, hm1, List.length_drop, List.length_drop] at h5
    rw [hm1, List.length_drop] at h2
    omega
  exact ⟨hle37, by simpa only [hlenMems, ← hm6Eq] using hmems⟩

private theorem dirMember_parent_isSome_eq_of_written {input : parse.Input} {key : U32}
    {dm₁ dm₂ : DirMember}
    (h₁ : DirectoryMemberWritten input key dm₁) (h₂ : DirectoryMemberWritten input key dm₂) :
    dm₁.parent.isSome = dm₂.parent.isSome := by
  obtain ⟨r1, _, _, _, _, _, p1, hf1, _, _, hp1, _, hdp1, _⟩ := h₁
  obtain ⟨r2, _, _, _, _, _, p2, hf2, _, _, hp2, _, hdp2, _⟩ := h₂
  have hrEq : r1 = r2 := core.result.Result.Ok.inj (Result.ok_injective (hf1.symm.trans hf2))
  subst hrEq
  rw [hdp1, hdp2]
  cases hk : r1.kind <;> simp only [MemberParent, hk] at hp1 hp2
  all_goals try (subst hp1; subst hp2; rfl)
  obtain ⟨_, _, _, _, _, rfl⟩ := hp1
  obtain ⟨_, _, _, _, _, rfl⟩ := hp2
  rfl

private theorem list_suffix_eq_of_length_eq {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : b.length = d.length) : b = d := by
  have h1 := congrArg (fun l => l.drop (l.length - b.length)) h
  simp only [List.length_append, Nat.add_sub_cancel, List.drop_left] at h1
  rw [hlen, Nat.add_sub_cancel, List.drop_left] at h1
  exact h1

/-! ### `MemberWrites` induction with `EarlierInv` -/

private def EarlierInv (earlier : std.collections.hash.map.HashMap U32 Usize
    rustc_hash.FxBuildHasher alloc.alloc.Global)
    (pref : List U32) (prefRows : List Model.SRow) (s : parse.Input) (g : RepGhost) : Prop :=
  pref.length = prefRows.length ∧
  (∀ key idx, KernelModel.FiniteMap.lookup earlier.contents key = some idx →
    idx.val < pref.length ∧ pref[idx.val]? = some key) ∧
  (∀ (p : Nat) (key : U32) (pr : Model.SRow), pref[p]? = some key → prefRows[p]? = some pr →
    (∃ dPar, g.rows key = some dPar) ∧
    ∃ opar, lookupModU32 s.views.copy_of key = .ok opar ∧
      DenotesName s (opar.getD key) pr.display)

private theorem parentWrite_decoded_local {parent : Option Usize} {before after : parse.artifact.wire.Writer}
    (write : ParentWrite parent before after) :
    ∃ bytes : WireBytes,
      writerBytes after = writerBytes before ++ bytes ∧
      ∀ tail, reads (do
        let hasParent ← readFlag
        if hasParent then some <$> readU32 else pure none)
        (bytes ++ tail) (parent.map UScalar.val) tail := by
  cases write with
  | none flag =>
    exact ⟨[0], by simpa using writer_flag_bytes flag, fun _ => rfl⟩
  | @some before flagEnd after index word flag narrowed written =>
    let bytes := ((core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val)
    have hbytes : writerBytes after = writerBytes flagEnd ++ bytes := by
      simp only [writerBytes, write_u32_bytes written, List.map_append, bytes]
    have lengthEq := index32_value narrowed
    refine ⟨1 :: bytes, ?_, ?_⟩
    · rw [hbytes, writer_flag_bytes flag, List.append_assoc]; rfl
    · intro tail
      have readWord := writer_u32_fields written tail
      simp only [hbytes, List.drop_left, reads] at readWord
      simp only [List.cons_append, reads, readFlag, readByte, Bind.bind, StateT.bind,
        Pure.pure, StateT.pure, Functor.map, StateT.map, Option.bind_some, ↓reduceIte,
        Option.map_some, readWord, lengthEq]

private theorem memberWrites_decode_rows
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {finalEnc : parse.artifact.arena.Encoder} {depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {e : Model.MEntry} {off : Nat}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hrep : RepMPrePublish s k M g ctr)
    (hinv : PrePublishInv k M)
    (hquot : QuotEqNameM6 k)
    (hnatNone : k.artifactOf M.index = none)
    (heMem : e ∈ k.entries)
    (hownFnAt : ∀ q h r, q < e.wireRows.length →
      (ownNames[off + q]? = some h ∧ e.wireRows[q]? = some r → ownFn (off + q) = r.name)) :
    ∀ {earlier idx enc dir pay mems encEnd dirEnd payEnd}
      {pref : List U32} {prefRows : List Model.SRow} {mRows : List Model.Row}
      {deps : Nat → Nat → Model.Name},
      MemberWrites s earlier idx enc dir pay mems encEnd dirEnd payEnd →
      EncoderStateOK enc k M g ctr ownNames ownFn deps →
      enc.input = s →
      EncGrow k M g ctr ownNames ownFn encEnd finalEnc →
      idx.val = pref.length →
      pref.length + mems.length ≤ Usize.max →
      (∀ q h, (pref ++ mems)[q]? = some h → ownNames[off + q]? = some h) →
      (∀ q r, mRows[q]? = some r → e.wireRows[pref.length + q]? = some r) →
      (∀ q h, pref[q]? = some h → DenotesName s h (ownFn (off + q))) →
      List.Forall₂ (fun h r => DenotesName s h r.name) mems mRows →
      RecDisplaySuffixAt s g.rows mems →
      EarlierInv earlier pref prefRows s g →
      ∃ (dirBytes : WireBytes) (dirMems : List DirMember)
        (payBytes : WireBytes) (payRecs : List PayloadRec) (sRows : List Model.SRow),
        writerBytes dirEnd = writerBytes dir ++ dirBytes ∧
        dirMems.length = mems.length ∧
        (∀ tail, reads (readMany mems.length readDirMember) (dirBytes ++ tail) dirMems tail) ∧
        List.Forall₂ (DirectoryMemberWritten s) mems dirMems ∧
        writerBytes payEnd = writerBytes pay ++ payBytes ∧
        (∀ tail, reads (readMany mems.length readPayload) (payBytes ++ tail) payRecs tail) ∧
        (dirMems.zip payRecs).mapM (fun (dm, pl) => Model.decodeRow decNames decLevels decTerms dm pl) = some sRows ∧
        sRows.length = mems.length ∧
        (∀ j sr mr, sRows[j]? = some sr → mRows[j]? = some mr →
          sr.inst ownFn depsFinal (off + pref.length + j) = mr ∧
          (∀ dr ∈ sr.refs, DRefAllocated finalEnc ownNames dr) ∧
          ((sr.display ∈ Model.fixedNames → ownFn (off + pref.length + j) = sr.display) ∧
           (sr.display ∉ Model.fixedNames → ownFn (off + pref.length + j) ∉ Model.fixedNames)) ∧
          sr.IdentityAgrees ownFn depsFinal (off + pref.length + j) e.decl) ∧
        (∀ j sr, sRows[j]? = some sr → ∀ p, sr.parent = some p →
          p < pref.length + j ∧
          ∃ (pr : Model.SRow) (suffix : String),
            (prefRows ++ sRows)[p]? = some pr ∧
            sr.display = .str pr.display suffix ∧
            ownFn (off + (pref.length + j)) = .str (ownFn (off + p)) suffix) ∧
        (∀ j sr, sRows[j]? = some sr →
          (∃ np ni nm nmin rules kf ind, sr.kind = .recursor np ni nm nmin rules kf ind) →
          ∀ base suffix, ownFn (off + (pref.length + j)) = .str base suffix →
            ∃ p, sr.parent = some p ∧ p < pref.length + j ∧ ownFn (off + p) = base) := by
  intro earlier idx enc dir pay mems encEnd dirEnd payEnd pref prefRows mRows deps hw
  induction hw generalizing pref prefRows mRows deps with
  | nil =>
    intro _ _ _ _ _ _ _ _ hForall _ _
    cases hForall
    exact ⟨[], [], [], [], [], by simp, rfl, (fun _ => rfl), .nil, by simp, (fun _ => rfl), rfl, rfl,
      fun _ _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | @cons earlier index encoder directory payload nextEncoder nextDirectory nextPayload final outDir outPayload
      member members row display named reference displayEnd parent parentEnd prior nextEarlier
      fetched spelling relocatable namedAt displayAt parentOf parentAt arityAt payloadAt registered rest ih =>
    intro henc hin hgrow hidxEq hbound hownPref hmRowsAt hprefDen hForall hrecSuf hEar
    cases hForall with
    | @cons _ r _ rRest hdenMem hForallRest =>
      obtain ⟨hRootF, hndAll, _, heff, _, _, _, _, hRowsOfAll⟩ := prePublish_facts_full hinv
      have hcanon : CanonicalQuotPayloads s := canonicalQuotPayloads_of_repPacked hrep.packed
      have hgrowRest : EncGrow k M g ctr ownNames ownFn nextEncoder finalEnc :=
        (EncGrow.of_memberWrites hcanon rest).trans hgrow
      obtain ⟨pl, payHead, hpayHeadBytes, _, hpf, hpayHeadRead⟩ :=
        write_declaration_payload_decoded (fun nat txt hk hs => hcanon member row nat txt fetched hk hs) payloadAt
      have hgrowStep : EncGrow k M g ctr ownNames ownFn encoder nextEncoder :=
        (EncGrow.of_name namedAt).trans (EncGrow.of_payloadFieldsWritten hpf)
      -- Derive `DenotesRow s row r`
      have hgrowKey : g.rows member = some row :=
        (env_get_rows hrep.packed.envRows member row).mp fetched
      have hrowName : row.«name» = member := hrep.packed.envRows.names member row hgrowKey
      obtain ⟨r', hr'Mem, hdenRow'⟩ := hrep.views.effectiveForward member row hgrowKey
      rw [heff] at hr'Mem
      have hrAtWire : e.wireRows[pref.length]? = some r := by
        simpa using hmRowsAt 0 r rfl
      have hrMemAll : r ∈ k.entries.flatMap (·.rows) :=
        List.mem_flatMap.mpr ⟨e, heMem, (e.wireRows_mem_iff r).mp (List.mem_of_getElem? hrAtWire)⟩
      have hnameEq : r'.name = r.name := DenotesName.functional (hrowName ▸ hdenRow'.«name») hdenMem
      have hrEq : r' = r := eq_of_nodup_map hndAll hr'Mem hrMemAll hnameEq
      have hdenRow : DenotesRow s row r := hrEq ▸ hdenRow'
      -- Derive `ownFn (off + pref.length) = r.name`
      have hownHere : ownNames[off + pref.length]? = some member := by
        apply hownPref pref.length member
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hltWire : pref.length < e.wireRows.length := (List.getElem?_eq_some_iff.mp hrAtWire).1
      have hownFnHere : ownFn (off + pref.length) = r.name :=
        hownFnAt pref.length member r hltWire ⟨hownHere, hrAtWire⟩
      -- Derive `Quot` branch for `r`
      have hquotR : ∀ qk fam eqName, r.kind = .quotient qk fam eqName → fam = `Quot ∧ eqName = `Eq := by
        intro qk fam eqName hrk
        have hq := hquot e heMem r ((e.wireRows_mem_iff r).mp (List.mem_of_getElem? hrAtWire)) qk fam eqName hrk
        simpa [hRootF] using hq
      -- Decode this member's payload & directory entry
      obtain ⟨parentBytes, parentOut, parsedParent⟩ := parentWrite_decoded_local parentAt
      obtain ⟨arity, ordinal, arityWord⟩ := written_count_word arityAt
      let dm : DirMember := ⟨wireRow reference, parent.map UScalar.val, arity.val⟩
      obtain ⟨sr, hdecRow, hdenDisp, hsrPar, hsrInst, hsrAlloc, hsrFixed, hsrIdDen⟩ :=
        decode_one_row (dm := dm) ht hrep hinv hnatNone henc hin hdenRow hdenMem hownFnHere hquotR
          spelling relocatable namedAt hpf rfl rfl hgrowRest
      have hsrIdAgree : sr.IdentityAgrees ownFn depsFinal (off + pref.length) e.decl := by
        apply hsrIdDen.identityAgrees (hsrInst.symm ▸ hdenRow) hrep.identityOK hgrowKey
        intro e' he' hdeclNm
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
        rw [hsrInst] at hdeclNm
        obtain ⟨before, hrowsOf⟩ := hRowsOfAll e₀ he₀
        obtain ⟨r₀, hr₀Mem, hr₀Nm⟩ := rowsOf_declName_mem hrowsOf hdeclNm
        have hrInE : r ∈ e.rows := (e.wireRows_mem_iff r).mp (List.mem_of_getElem? hrAtWire)
        have hEqE : e₀ = e := mem_flatMap_eq_of_nodup hndAll he₀ heMem hr₀Mem hrInE hr₀Nm
        subst hEqE; rfl
      -- Advance `EarlierInv`
      have hidxLt : index.val < Usize.max := by
        simp only [List.length_cons] at hbound
        omega
      have hnextIdx : (index.wrapping_add 1#usize).val = (pref ++ [member]).length := by
        have h1 : (index.wrapping_add 1#usize).val = index.val + 1 :=
          usize_wrapping_succ_val index hidxLt (by omega)
        simp [h1, hidxEq]
      have hEarNext : EarlierInv nextEarlier (pref ++ [member]) (prefRows ++ [sr]) s g := by
        obtain ⟨hlenE, hlookE, hmemE⟩ := hEar
        obtain ⟨hupd, _⟩ := hm_insert _ core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 registered
        refine ⟨by simp [hlenE], ?_, ?_⟩
        · intro ky ix hlk
          have hlk' : KernelModel.FiniteMap.lookup nextEarlier.contents ky =
              Function.update (KernelModel.FiniteMap.lookup earlier.contents) member (some index) ky := by
            have h1 := congrFun hupd ky
            rw [fmLook_lookup_local] at h1
            have h2 : fmLook earlier.contents = KernelModel.FiniteMap.lookup earlier.contents :=
              funext fun q => fmLook_lookup_local earlier.contents q
            rw [h2] at h1
            exact h1
          rw [hlk'] at hlk
          by_cases hky : ky = member
          · subst hky
            rw [Function.update_self] at hlk
            have hix : ix = index := (Option.some.inj hlk).symm
            subst hix
            refine ⟨by simp [hidxEq], ?_⟩
            rw [hidxEq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · rw [Function.update_of_ne hky] at hlk
            obtain ⟨hlt, hget⟩ := hlookE ky ix hlk
            exact ⟨by simp; omega, by rw [List.getElem?_append_left hlt]; exact hget⟩
        · intro p ky pr hp hpr
          by_cases hlt : p < pref.length
          · rw [List.getElem?_append_left hlt] at hp
            rw [List.getElem?_append_left (hlenE ▸ hlt)] at hpr
            exact hmemE p ky pr hp hpr
          · have hge : pref.length ≤ p := Nat.le_of_not_gt hlt
            have hpLt : p < pref.length + 1 := by
              have h1 := (List.getElem?_eq_some_iff.mp hp).1
              simp only [List.length_append, List.length_singleton] at h1
              exact h1
            have hpEq : p = pref.length := by omega
            subst hpEq
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hp
            rw [hlenE, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hpr
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpr
            subst hp; subst hpr
            obtain ⟨o, ho, hgetD⟩ := committed_display_name_eq spelling
            exact ⟨⟨row, hgrowKey⟩, o, ho, hgetD.symm ▸ hdenDisp⟩
      -- Call IH
      obtain ⟨hinStep, _, _, _, _, depsNext, _, hencNext, _⟩ := hgrowStep deps henc
      have hprefNextDen : ∀ q h, (pref ++ [member])[q]? = some h → DenotesName s h (ownFn (off + q)) := by
        intro q h hq
        by_cases hlt : q < pref.length
        · rw [List.getElem?_append_left hlt] at hq
          exact hprefDen q h hq
        · have hge : pref.length ≤ q := Nat.le_of_not_gt hlt
          have hlt1 : q < pref.length + 1 := by
            have h1 := (List.getElem?_eq_some_iff.mp hq).1
            simp only [List.length_append, List.length_singleton] at h1
            exact h1
          have hqEq : q = pref.length := by omega
          subst hqEq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hq
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq
          rw [hownFnHere]; exact hdenMem
      obtain ⟨dirTail, dirMemsTail, payTail, payRecsTail, sRowsTail,
        hdirTailOut, hdirMemsTailLen, hdirTailRead, hdirWrittenTail,
        hpayTailOut, hpayTailRead, hdecTail, hsRowsTailLen,
        hinstTail, hrecSufTail, hrecParTail⟩ :=
        ih hencNext (hinStep.trans hin) hgrow hnextIdx
          (by simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at hbound; omega)
          (fun q h hq => hownPref q h (by simpa only [List.append_assoc, List.singleton_append] using hq))
          (fun q r' hr' => by
            have := hmRowsAt (q + 1) r' (by simpa using hr')
            simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 q] using this)
          hprefNextDen hForallRest
          (fun h d par suf sufStr oh opar dnH dnPar hh =>
            hrecSuf h d par suf sufStr oh opar dnH dnPar (List.mem_cons_of_mem _ hh))
          hEarNext
      -- Assemble directory bytes for this member + tail
      let rowBytes := ((core.num.U32.to_le_bytes reference.slot).val ++
        (core.num.U32.to_le_bytes reference.index).val).map (fun b => UInt8.ofNat b.val)
      let arityBytes := (core.num.U32.to_le_bytes arity).val.map (fun b => UInt8.ofNat b.val)
      have displayOutput : writerBytes displayEnd = writerBytes directory ++ rowBytes := by
        simp only [writerBytes, write_row_bytes displayAt, List.map_append, rowBytes]
      have arityOutput : writerBytes nextDirectory = writerBytes parentEnd ++ arityBytes := by
        simp only [writerBytes, write_u32_bytes arityWord, List.map_append, arityBytes]
      have hdirOut : writerBytes outDir = writerBytes directory ++ (rowBytes ++ parentBytes ++ arityBytes ++ dirTail) := by
        rw [hdirTailOut, arityOutput, parentOut, displayOutput]
        simp only [List.append_assoc]
      have hdirRead : ∀ tail, reads (readMany (member :: members).length readDirMember)
          ((rowBytes ++ parentBytes ++ arityBytes ++ dirTail) ++ tail) (dm :: dirMemsTail) tail := by
        intro tail
        have displayRead := readRow_of_raw (writer_row_fields displayAt
          (parentBytes ++ (arityBytes ++ (dirTail ++ tail))))
        simp only [displayOutput, List.drop_left] at displayRead
        have parentRead := parsedParent (arityBytes ++ (dirTail ++ tail))
        have arityRead := writer_u32_fields arityWord (dirTail ++ tail)
        simp only [arityOutput, List.drop_left, reads] at arityRead
        have remaining := hdirTailRead tail
        simp only [reads] at parentRead remaining
        have memberRead :
            reads readDirMember (rowBytes ++ (parentBytes ++ (arityBytes ++ (dirTail ++ tail))))
              dm (dirTail ++ tail) := by
          unfold reads readDirMember
          simp only [Bind.bind, StateT.bind, displayRead, Option.bind_some]
          simp only [Bind.bind, StateT.bind] at parentRead
          cases hasFlag : readFlag (parentBytes ++ (arityBytes ++ (dirTail ++ tail))) with
          | none => simp [hasFlag] at parentRead
          | some flag =>
            obtain ⟨flag, afterFlag⟩ := flag
            simp only [hasFlag, Option.bind_some] at parentRead
            cases flag
            · obtain ⟨parentEq, tailEq⟩ := Prod.mk.inj (Option.some.inj parentRead)
              simp [Bind.bind, StateT.bind, Pure.pure, StateT.pure, tailEq, arityRead, parentEq, dm]
            · simp only [↓reduceIte] at parentRead
              cases found : readU32 afterFlag with
              | none => simp [Functor.map, StateT.map, found] at parentRead
              | some data =>
                obtain ⟨parentIndex, tl'⟩ := data
                have returned : (some parentIndex, tl') =
                    (parent.map UScalar.val, arityBytes ++ (dirTail ++ tail)) := by
                  simpa [Functor.map, StateT.map, found] using parentRead
                have sides := Prod.mk.inj returned
                simp [Bind.bind, StateT.bind, Functor.map, StateT.map, found,
                  sides.1, sides.2, arityRead, Pure.pure, StateT.pure, dm]
        simp only [reads] at memberRead
        simp only [reads, List.length_cons, readMany, List.append_assoc, Bind.bind, StateT.bind,
          memberRead, remaining, Option.bind_some, Pure.pure, StateT.pure]
      have hpayRead : ∀ tail, reads (readMany (member :: members).length readPayload)
          ((payHead ++ payTail) ++ tail) (pl :: payRecsTail) tail := by
        intro tail
        have p1 := hpayHeadRead (payTail ++ tail)
        have p2 := hpayTailRead tail
        simp only [reads] at p1 p2
        simp only [reads, List.length_cons, readMany, List.append_assoc, Bind.bind, StateT.bind,
          p1, p2, Option.bind_some, Pure.pure, StateT.pure]
      have hdmWritten : DirectoryMemberWritten s member dm :=
        ⟨row, display, encoder, named, reference, earlier, parent, fetched, spelling, namedAt, parentOf,
          rfl, rfl, by simpa only [alloc.vec.Vec.len_val] using index32_value ordinal⟩
      -- Helper for `RecSuffixPreserving` at index `0` (i.e. `pref.length`)
      have hRecSufHere : ∀ p, sr.parent = some p →
          p < pref.length + 0 ∧
          ∃ (pr : Model.SRow) (suffix : String),
            (prefRows ++ sr :: sRowsTail)[p]? = some pr ∧
            sr.display = .str pr.display suffix ∧
            ownFn (off + (pref.length + 0)) = .str (ownFn (off + p)) suffix := by
        intro p hp
        rw [hsrPar] at hp
        cases hpar : parent with
        | none => rw [hpar] at hp; simp at hp
        | some pU =>
          rw [hpar] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          subst hp
          rw [hpar] at parentOf
          cases hdk : row.kind with
          | Recursor np ni nm nmin rules kf ind =>
            rw [hdk] at parentOf
            obtain ⟨parKey, suf, pU', hnk, hlkEar, hEqPU⟩ := parentOf
            have hpEq : pU' = pU := (Option.some.inj hEqPU).symm
            subst pU'
            have hlkFm : KernelModel.FiniteMap.lookup earlier.contents parKey = some pU := by
              have hspec := Leap.Refinement.Models.hashMap_get_spec
                core.cmp.EqU32 U32.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                Leap.Refinement.Models.eqSpec_u32 earlier parKey
              exact Result.ok_injective (hspec.symm.trans hlkEar)
            obtain ⟨hpLt, hparAt⟩ := hEar.2.1 parKey pU hlkFm
            have hprLt : pU.val < prefRows.length := hEar.1 ▸ hpLt
            let pr := prefRows[pU.val]'hprLt
            have hprGet : prefRows[pU.val]? = some pr := List.getElem?_eq_getElem hprLt
            obtain ⟨hdPar, opar, hopar, hdenParDisp⟩ := hEar.2.2 pU.val parKey pr hparAt hprGet
            have hcell := Layered.Session.name_key_cell_of hnk
            obtain ⟨sufStr, hsufStr⟩ := hrep.packed.keys.keys.utf8 member.val parKey suf hcell
            obtain ⟨oh, hoh, hgetD⟩ := committed_display_name_eq spelling
            have hdispEq : sr.display = .str pr.display sufStr :=
              hrecSuf member row parKey suf sufStr oh opar sr.display pr.display
                (List.mem_cons_self ..) hgrowKey hdPar ⟨np, ni, nm, nmin, rules, kf, ind, hdk⟩ hcell hsufStr hoh hopar
                (hgetD.symm ▸ hdenDisp) hdenParDisp
            have hparDen : DenotesName s parKey (ownFn (off + pU.val)) :=
              hprefDen pU.val parKey hparAt
            have hmemStrDen : DenotesName s member (.str (ownFn (off + pU.val)) sufStr) :=
              NameKeyDenotes.str hcell hsufStr hparDen
            have hmemEq : ownFn (off + pref.length) = .str (ownFn (off + pU.val)) sufStr := by
              rw [hownFnHere]
              exact DenotesName.functional hdenMem hmemStrDen
            refine ⟨by omega, pr, sufStr, ?_, hdispEq, by simpa using hmemEq⟩
            rw [List.getElem?_append_left hprLt]
            exact hprGet
          | _ =>
            rw [hdk] at parentOf
            cases parentOf
      -- Helper for `RecParentsRecorded` at index `0` (i.e. `pref.length`)
      have hRecParHere :
          (∃ np ni nm nmin rules kf ind, sr.kind = .recursor np ni nm nmin rules kf ind) →
          ∀ base suffix, ownFn (off + (pref.length + 0)) = .str base suffix →
            ∃ p, sr.parent = some p ∧ p < pref.length + 0 ∧ ownFn (off + p) = base := by
        rintro ⟨np, ni, nm, nmin, rules, kf, ind, hsrK⟩ base suffix hownStr
        have hrK : ∃ np' ni' nm' nmin' rules' kf' ind', r.kind = .recursor np' ni' nm' nmin' rules' kf' ind' := by
          have hi := congrArg (·.kind) hsrInst
          simp only [Model.SRow.inst, hsrK, Model.SKind.inst] at hi
          exact ⟨_, _, _, _, _, _, _, hi.symm⟩
        have hdk : ∃ np' ni' nm' nmin' rules' kf' ind', row.kind = .Recursor np' ni' nm' nmin' rules' kf' ind' := by
          obtain ⟨np', ni', nm', nmin', rules', kf', ind', hrk⟩ := hrK
          have hdk' := hdenRow.kind
          rw [hrk] at hdk'
          cases hk : row.kind <;> rw [hk] at hdk'
          all_goals try exact False.elim hdk'
          exact ⟨_, _, _, _, _, _, _, rfl⟩
        obtain ⟨np', ni', nm', nmin', rules', kf', ind', hk⟩ := hdk
        rw [hk] at parentOf
        obtain ⟨parKey, suf, pU, hnk, hlkEar, hparEq⟩ := parentOf
        have hlkFm : KernelModel.FiniteMap.lookup earlier.contents parKey = some pU := by
          have hspec := Leap.Refinement.Models.hashMap_get_spec
            core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            Leap.Refinement.Models.eqSpec_u32 earlier parKey
          exact Result.ok_injective (hspec.symm.trans hlkEar)
        obtain ⟨hpLt, hparAt⟩ := hEar.2.1 parKey pU hlkFm
        have hcell := Layered.Session.name_key_cell_of hnk
        obtain ⟨sufStr, hsufStr⟩ := hrep.packed.keys.keys.utf8 member.val parKey suf hcell
        have hparDen : DenotesName s parKey (ownFn (off + pU.val)) :=
          hprefDen pU.val parKey hparAt
        have hmemStrDen : DenotesName s member (.str (ownFn (off + pU.val)) sufStr) :=
          NameKeyDenotes.str hcell hsufStr hparDen
        have hEqStr : ownFn (off + (pref.length + 0)) = .str (ownFn (off + pU.val)) sufStr := by
          simp only [Nat.add_zero, hownFnHere]
          exact DenotesName.functional hdenMem hmemStrDen
        have hBaseEq : ownFn (off + pU.val) = base := by
          have h := hEqStr.symm.trans hownStr
          exact (Lean.Name.str.inj h).1
        refine ⟨pU.val, ?_, by omega, hBaseEq⟩
        rw [hsrPar, hparEq]; rfl
      refine ⟨rowBytes ++ parentBytes ++ arityBytes ++ dirTail, dm :: dirMemsTail,
        payHead ++ payTail, pl :: payRecsTail, sr :: sRowsTail,
        hdirOut, by simp [hdirMemsTailLen], hdirRead, .cons hdmWritten hdirWrittenTail,
        by rw [hpayTailOut, hpayHeadBytes, List.append_assoc], hpayRead,
        by simp only [List.zip_cons_cons, List.mapM_cons, hdecRow, hdecTail,
            Bind.bind, Option.bind_some, Pure.pure],
        by simp [hsRowsTailLen], ?_, ?_, ?_⟩
      · intro j sr' mr' hj hm
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hm
          subst hj; subst hm
          exact ⟨hsrInst, hsrAlloc, hsrFixed, by simpa only [Nat.add_zero] using hsrIdAgree⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj hm
          have h := hinstTail j sr' mr' hj hm
          simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 j] using h
      · intro j sr' hj p hp
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact hRecSufHere p hp
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          have h := hrecSufTail j sr' hj p hp
          simpa only [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append, Nat.add_assoc, Nat.add_comm 1 j] using h
      · intro j sr' hj hrec base suf hstr
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact hRecParHere hrec base suf hstr
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          have h := hrecParTail j sr' hj hrec base suf
            (by simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 j] using hstr)
          simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 j] using h

/-! ### Single-block and multi-block (`BlockWrites`) decoding -/

private theorem write_block_decode_full
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {prov : parse.artifact.manifest.Provenance}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {enc enc' finalEnc : parse.artifact.arena.Encoder}
    {deps depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    {dir dir' pay pay' : parse.artifact.wire.Writer}
    {names : Slice U32} {addr : Array Std.U8 32#usize} {e : Model.MEntry} {off : Nat}
    (ht : FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms)
    (hrep : RepMPrePublish s k M g ctr)
    (hinv : PrePublishInv k M)
    (hquot : QuotEqNameM6 k)
    (hnatNone : k.artifactOf M.index = none)
    (henc : EncoderStateOK enc k M g ctr ownNames ownFn deps)
    (hin : enc.input = s)
    (hgrow : EncGrow k M g ctr ownNames ownFn enc' finalEnc)
    (he : e ∈ k.entries ∧ e.owner = some M.index ∧
      List.Forall₂ (fun h r => DenotesName s h r.name) names.val e.wireRows)
    (hboot : prov ≠ .StockBootstrap → ∀ h ∈ names.val, ∀ d, g.rows h = some d →
      NotBootstrapInductiveDecl d)
    (hrecSuf : RecDisplaySuffixAt s g.rows names.val)
    (hownAt : ∀ q h, names.val[q]? = some h → ownNames[off + q]? = some h)
    (hownFnAt : ∀ q h r, q < e.wireRows.length →
      (ownNames[off + q]? = some h ∧ e.wireRows[q]? = some r → ownFn (off + q) = r.name))
    (hcall : parse.artifact.decls.write_block s names addr enc dir pay =
      .ok (.Ok (), enc', dir', pay')) :
    ∃ (dirBytes : WireBytes) (blk : DirBlock) (payBytes : WireBytes)
      (payRecs : List PayloadRec) (sRows : List Model.SRow),
      writerBytes dir' = writerBytes dir ++ dirBytes ∧
      37 ≤ dirBytes.length ∧
      blk.members.length = names.val.length ∧
      (∀ tail, reads (readDirBlock (provenanceView prov)) (dirBytes ++ tail) blk tail) ∧
      writerBytes pay' = writerBytes pay ++ payBytes ∧
      (∀ tail, reads (readMany names.val.length readPayload) (payBytes ++ tail) payRecs tail) ∧
      (blk.members.zip payRecs).mapM (fun (dm, pl) => Model.decodeRow decNames decLevels decTerms dm pl) = some sRows ∧
      sRows.length = names.val.length ∧
      (∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      (∀ j sr mr, sRows[j]? = some sr → e.wireRows[j]? = some mr →
        sr.inst ownFn depsFinal (off + j) = mr ∧
        (∀ dr ∈ sr.refs, DRefAllocated finalEnc ownNames dr) ∧
        ((sr.display ∈ Model.fixedNames → ownFn (off + j) = sr.display) ∧
         (sr.display ∉ Model.fixedNames → ownFn (off + j) ∉ Model.fixedNames)) ∧
        sr.IdentityAgrees ownFn depsFinal (off + j) e.decl) ∧
      (∀ j sr, sRows[j]? = some sr → ∀ p, sr.parent = some p →
        p < j ∧
        ∃ (pr : Model.SRow) (suffix : String),
          sRows[p]? = some pr ∧
          sr.display = .str pr.display suffix ∧
          ownFn (off + j) = .str (ownFn (off + p)) suffix) ∧
      (∀ j sr, sRows[j]? = some sr →
        (∃ np ni nm nmin rules kf ind, sr.kind = .recursor np ni nm nmin rules kf ind) →
        ∀ base suffix, ownFn (off + j) = .str base suffix →
          ∃ p, sr.parent = some p ∧ p < j ∧ ownFn (off + p) = base) := by
  -- Use `write_block_encodes` for `dirBytes`, `blk`, `noCopy`, and `readDirBlock`!
  obtain ⟨_, _, _, _, _, dirBytes, _, blk, _, hdirOut, _, hreadDir0, _, hblkLen, _, hnoCopy⟩ :=
    write_block_encodes henc hinv hin he hboot hcall
  have hprovEq : wireProvenanceOfRaw prov = provenanceView prov := by cases prov <;> rfl
  rw [hprovEq] at hreadDir0
  -- Also get `MemberWrites` via `write_block_members`
  obtain ⟨header, earlier, hearEmpty, hMemW⟩ := write_block_members hcall
  have hEar0 : EarlierInv earlier ([] : List U32) ([] : List Model.SRow) s g := by
    refine ⟨rfl, ?_, fun _ _ _ h => by simp at h⟩
    intro key idx hlk
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hearEmpty
    obtain ⟨_, _, hearEmpty⟩ := bind_eq_ok hearEmpty
    cases Result.ok_injective hearEmpty
    cases hlk
  have hZero : (0#usize).val = 0 := by decide
  obtain ⟨dirRest, dirMems, payBytes, payRecs, sRows,
    hdirRestOut, hdirMemsLen, hdirRestRead, hdirWritten,
    hpayOut, hpayRead, hdecRows, hsRowsLen, hinst, hrecSuf, hrecPar⟩ :=
    memberWrites_decode_rows ht hrep hinv hquot hnatNone he.1 hownFnAt
      (pref := []) (prefRows := []) hMemW henc hin hgrow hZero (by simp [names.property])
      (by simpa using hownAt) (fun q r hr => by simpa using hr)
      (fun _ _ h => by simp at h) he.2.2 hrecSuf hEar0
  -- Match `blk.members = dirMems` via `directoryGuards_of_pendingGroup` + `readDirBlock_tail`!
  have hGuards : DirectoryGuards (provenanceView prov) names dir dir' := by
    obtain ⟨_, hndAll, _, heff, _, _, _, _, hRowsOfAll⟩ := prePublish_facts_full hinv
    obtain ⟨before, hRowsOf⟩ := hRowsOfAll e he.1
    by_cases hlen1 : names.val.length = 1
    · by_cases hprov : prov = .StockBootstrap
      · subst hprov
        intro _ _
        exact ⟨fun _ => hlen1, fun _ => rfl⟩
      · apply directoryGuards_of_pendingGroup hcall
        intro key row group hkey0 hget hpg
        refine ⟨fun _ => hlen1, ?_⟩
        have hmemKey : key ∈ names.val := List.mem_of_getElem? hkey0
        have hgrowKey : g.rows key = some row :=
          (env_get_rows hrep.packed.envRows key row).mp hget
        have hnb := hboot hprov key hmemKey row hgrowKey
        intro hEq
        subst hEq
        unfold pendingGroup at hpg
        obtain ⟨sel, hsel, hrest⟩ := bind_eq_ok hpg
        cases sel with
        | inl u =>
          unfold parse.artifact.decls.Group.of at hrest
          cases hk : row.kind <;> rw [hk] at hrest
          · cases Result.ok_injective hrest
          · cases hu : row.unsafe_ <;> cases hp : row.«partial» <;> simp [hu, hp] at hrest
          · cases Result.ok_injective hrest
          · cases Result.ok_injective hrest
          · cases Result.ok_injective hrest
          · cases Result.ok_injective hrest
          · cases Result.ok_injective hrest
        | inr grp =>
          have hgrp : grp = .BootstrapInductive := Result.ok_injective hrest
          subst hgrp
          unfold pendingSelection at hsel
          cases hk : row.kind with
          | Axiom =>
            rw [hk] at hsel
            obtain ⟨id, hid, hsel⟩ := bind_eq_ok hsel
            have hidEq := option_as_deref_arc_identity hid
            cases hrid : row.identity with
            | none =>
              rw [hrid] at hidEq; simp only [Option.map_none] at hidEq; subst id
              simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
              cases Result.ok_injective hsel
            | some arcId =>
              rw [hrid] at hidEq; simp only [Option.map_some] at hidEq; subst id
              cases hd : alloc.sync.Arc.deref arcId with
              | Inductive np ni cs all nst rec refl uflag =>
                rw [hd] at hsel
                cases uflag with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hsel
                  cases Result.ok_injective hsel
                | true =>
                  exact hnb ⟨hk, np, ni, cs, all, nst, rec, refl,
                    by simpa only [alloc.sync.Arc.deref] using hrid.trans (congrArg some hd)⟩
              | Body _ _ =>
                rw [hd] at hsel; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
                cases Result.ok_injective hsel
              | Theorem _ =>
                rw [hd] at hsel; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
                cases Result.ok_injective hsel
              | Constructor _ _ _ _ =>
                rw [hd] at hsel; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hsel
                cases Result.ok_injective hsel
          | _ => rw [hk] at hsel; cases Result.ok_injective hsel
    · apply directoryGuards_of_pendingGroup hcall
      intro key row group hkey0 hget hpg
      have hlenEq : names.val.length = e.wireRows.length := he.2.2.length_eq
      have hshape : (Model.wireRows e.decl e.rows).length = 1 ∨
          ∃ r0, (Model.wireRows e.decl e.rows)[0]? = some r0 ∧
            ((∃ np ni cs rec refl nst all res idx,
                r0.kind = .former np ni cs rec refl nst all res idx) ∨
             (∃ v h, r0.kind = .definition v h ∧ (r0.unsafeFlag = true ∨ r0.partialFlag = true))) := by
        cases hd : e.decl with
        | «axiom» sig u =>
          rw [hd] at hRowsOf
          cases u with
          | false => obtain ⟨_, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
          | true => obtain ⟨_, _, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
        | definition sig v hints sf =>
          rw [hd] at hRowsOf
          cases sf with
          | safe => obtain ⟨_, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
          | «unsafe» => obtain ⟨_, _, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
          | «partial» => obtain ⟨_, _, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
        | «theorem» sig v =>
          rw [hd] at hRowsOf; obtain ⟨_, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
        | «opaque» sig v u =>
          rw [hd] at hRowsOf
          cases u with
          | false => obtain ⟨_, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
          | true => obtain ⟨_, _, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
        | quotient sig qk =>
          rw [hd] at hRowsOf; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hRowsOf; rw [h]; exact Or.inl rfl
        | «inductive» np types =>
          right
          rw [hd] at hRowsOf
          unfold Model.RowsOf Model.BlockRows at hRowsOf
          obtain ⟨_, _, hlay⟩ := hRowsOf
          have hhead : types ≠ [] ∧ ∃ r0, e.rows[0]? = some r0 ∧
              ∃ np' ni cs rec refl nst all res idx,
                r0.kind = .former np' ni cs rec refl nst all res idx := by
            split at hlay
            · obtain ⟨ps, nst, rec, refl, res, idxLs, hne, _, _, _, _, _, _, hform, _⟩ := hlay
              obtain ⟨r0, idxL, hr0, _, _, hk0⟩ := hform ⟨0, List.length_pos_of_ne_nil hne⟩
              exact ⟨hne, r0, hr0, _, _, _, _, _, _, _, _, _, hk0⟩
            · obtain ⟨syn, hne, _, _, _, _, _, _, _, _, _, hform, _⟩ := hlay
              obtain ⟨r0, hr0, _, idxL, _, hk0⟩ := hform ⟨0, List.length_pos_of_ne_nil hne⟩
              exact ⟨hne, r0, hr0, _, _, _, _, _, _, _, _, _, hk0⟩
          obtain ⟨hne, r0, hr0, np', ni, cs, rec, refl, nst, all, res, idx, hk0⟩ := hhead
          cases hts : types with
          | nil => exact absurd hts hne
          | cons t0 ts =>
            cases hrs : e.rows with
            | nil => rw [hrs] at hr0; cases hr0
            | cons r0' rs' =>
              rw [hrs] at hr0; cases Option.some.inj hr0
              refine ⟨r0, ?_, Or.inl ⟨np', ni, cs, rec, refl, nst, all, res, idx, hk0⟩⟩
              simp [Model.wireRows, Model.interleaveByCounts]
        | mutualDefs defs sf =>
          right
          rw [hd] at hRowsOf
          obtain ⟨hne, hsf, _, _, hEq⟩ := hRowsOf
          cases hds : defs with
          | nil => exact absurd hds hne
          | cons m ms =>
            rw [hEq, hds]
            refine ⟨⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
              sf == .«unsafe», sf == .«partial»⟩, by simp [Model.wireRows],
              Or.inr ⟨m.value, m.hints, rfl, by rcases hsf with rfl | rfl <;> simp⟩⟩
      rcases hshape with h1 | ⟨r0, hr0, hsh⟩
      · exact absurd (hlenEq.trans h1) hlen1
      · have hden0 : DenotesName s key r0.name := by
          obtain ⟨y, hy, hR⟩ := List.Forall₂.getElem?_left he.2.2 hkey0
          have hEq : y = r0 := Option.some.inj (hy.symm.trans hr0)
          exact hEq ▸ hR
        have hgrowKey : g.rows key = some row :=
          (env_get_rows hrep.packed.envRows key row).mp hget
        have hrowName : row.«name» = key := hrep.packed.envRows.names key row hgrowKey
        obtain ⟨r, hrMem, hdenRow⟩ := hrep.views.effectiveForward key row hgrowKey
        rw [heff] at hrMem
        have hr0Mem : r0 ∈ k.entries.flatMap (·.rows) :=
          List.mem_flatMap.mpr ⟨e, he.1, (e.wireRows_mem_iff r0).mp (List.mem_of_getElem? hr0)⟩
        have hnameEq : r.name = r0.name := DenotesName.functional (hrowName ▸ hdenRow.«name») hden0
        have hrEq : r = r0 := eq_of_nodup_map hndAll hrMem hr0Mem hnameEq
        subst hrEq
        rcases hsh with ⟨np, ni, cs, rec, refl, nst, all, res, idx, hk0⟩ | ⟨v, h, hk0, hflag⟩
        · have hdk := hdenRow.kind; rw [hk0] at hdk
          cases hrowk : row.kind with
          | Inductive _ _ _ _ _ _ _ _ _ =>
            unfold pendingGroup pendingSelection at hpg
            simp only [hrowk, bind_ok, parse.artifact.decls.Group.of, Result.ok.injEq] at hpg
            subst hpg; exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
          | _ => rw [hrowk] at hdk; exact False.elim hdk
        · have hdk := hdenRow.kind; rw [hk0] at hdk
          cases hrowk : row.kind with
          | Definition _ _ =>
            unfold pendingGroup pendingSelection at hpg
            simp only [hrowk, bind_ok, parse.artifact.decls.Group.of] at hpg
            have hflagRaw : row.unsafe_ = true ∨ row.«partial» = true := by
              rw [hdenRow.unsafeEq, hdenRow.partialEq]; exact hflag
            rcases hflagRaw with hu | hp
            · simp only [hu, ↓reduceIte, Result.ok.injEq] at hpg
              subst hpg; exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
            · cases hu : row.unsafe_ <;>
                simp only [hu, hp, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hpg <;>
                subst hpg <;> exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
          | _ => rw [hrowk] at hdk; exact False.elim hdk
  obtain ⟨dirBytes2, blk2, hdirOut2, hblk2Len, h37, _, hreadDir2, hdirBlkWritten⟩ :=
    write_block_directory_decoded hcall hGuards
  have hdirBytesEq : dirBytes2 = dirBytes := by
    have h := hdirOut2.symm.trans hdirOut
    exact List.append_cancel_left h
  subst dirBytes2
  have hblkEq : blk2 = blk := by
    have h2 := hreadDir2 ([] : WireBytes)
    simp only [reads, List.append_nil] at h2
    exact congrArg Prod.fst (Option.some.inj (h2.symm.trans hreadDir0))
  subst blk2
  -- Now prove `blk.members = dirMems`!
  obtain ⟨_, htailRead⟩ := readDirBlock_tail hreadDir0
  have hlen1 := readMany_dirMember_len blk.members.length (dirBytes.drop 37) blk.members htailRead
  have hrestRead0 : readMany names.val.length readDirMember dirRest = some (dirMems, []) := by
    simpa only [reads, List.append_nil] using hdirRestRead []
  have hlen2 := readMany_dirMember_len names.val.length dirRest dirMems hrestRead0
  have hparMapEq : blk.members.map (·.parent.isSome) = dirMems.map (·.parent.isSome) := by
    have hF1 := hdirBlkWritten.2
    have hF2 := hdirWritten
    have aux : ∀ {xs : List U32} {ys zs : List DirMember},
        List.Forall₂ (DirectoryMemberWritten s) xs ys →
        List.Forall₂ (DirectoryMemberWritten s) xs zs →
        ys.map (·.parent.isSome) = zs.map (·.parent.isSome) := by
      intro xs ys zs h1 h2
      induction h1 generalizing zs with
      | nil => cases h2; rfl
      | cons hd1 tl1 ih =>
        cases h2 with
        | cons hd2 tl2 =>
          simp only [List.map_cons, dirMember_parent_isSome_eq_of_written hd1 hd2, ih tl2]
    exact aux hF1 hF2
  have hDropLenEq : (dirBytes.drop 37).length = dirRest.length := by
    rw [hlen1, hlen2]
    have aux : ∀ (l : List DirMember),
        (l.map fun dm => if dm.parent.isSome then 17 else 13) =
        (l.map (·.parent.isSome)).map (fun b => if b then 17 else 13) := by
      intro l; rw [List.map_map]; rfl
    rw [aux blk.members, aux dirMems, hparMapEq]
  have hDropEqRest : dirBytes.drop 37 = dirRest := by
    have hEqOut : (writerBytes dir ++ dirBytes.take 37) ++ dirBytes.drop 37 =
        writerBytes { bytes := header } ++ dirRest := by
      rw [List.append_assoc, List.take_append_drop, ← hdirOut2, hdirRestOut]
    exact list_suffix_eq_of_length_eq hEqOut hDropLenEq
  have hmemsEq : blk.members = dirMems := by
    rw [hblkLen, hDropEqRest] at htailRead
    exact congrArg Prod.fst (Option.some.inj (htailRead.symm.trans hrestRead0))
  refine ⟨dirBytes, blk, payBytes, payRecs, sRows,
    hdirOut2, h37, hblkLen, hreadDir2, hpayOut, hpayRead,
    hmemsEq ▸ hdecRows, hsRowsLen, hnoCopy, ?_, ?_, ?_⟩
  · intro j sr mr hj hm
    simpa only [List.length_nil, Nat.add_zero] using hinst j sr mr hj hm
  · intro j sr hj p hp
    simpa only [List.length_nil, Nat.zero_add, List.nil_append] using hrecSuf j sr hj p hp
  · intro j sr hj hrec base suf hstr
    simpa only [List.length_nil, Nat.zero_add] using
      hrecPar j sr hj hrec base suf (by simpa only [List.length_nil, Nat.zero_add] using hstr)

private theorem blockWrites_decode_all {H : Type} {inst : parse.artifact.SectionHasher H}
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {arg : parse.artifact.Module} {hasher : H}
    {prov : parse.artifact.manifest.Provenance}
    {ownNames : List U32} {ownFn : Nat → Model.Name}
    {depsFinal : Nat → Nat → Model.Name}
    {decNames : _root_.Array Model.Name} {decLevels : _root_.Array Model.ULevel}
    {decTerms : _root_.Array Model.STerm}
    (hrep : RepMPrePublish s k M g ctr)
    (hinv : PrePublishInv k M)
    (hquot : QuotEqNameM6 k)
    (hnatNone : k.artifactOf M.index = none) :
    ∀ {enc dir pay finalEnc outDir outPay known addrs outAddrs blocks entries} {off : Nat}
      {deps : Nat → Nat → Model.Name},
      BlockWrites inst s arg hasher enc dir pay known addrs blocks finalEnc outDir outPay outAddrs →
      FinalTables s k M g ctr ownNames ownFn depsFinal finalEnc decNames decLevels decTerms →
      EncoderStateOK enc k M g ctr ownNames ownFn deps →
      enc.input = s →
      (∀ e ∈ entries, e ∈ k.entries ∧ e.owner = some M.index) →
      List.Forall₂
        (fun blk e => List.Forall₂ (fun h r => DenotesName s h r.name) blk.val e.wireRows)
        blocks entries →
      (prov ≠ .StockBootstrap → ∀ blk ∈ blocks, ∀ h ∈ blk.val, ∀ d, g.rows h = some d →
        NotBootstrapInductiveDecl d) →
      RecDisplaySuffixAt s g.rows (blocks.flatMap (·.val)) →
      (∀ q h, (blocks.flatMap (·.val))[q]? = some h → ownNames[off + q]? = some h) →
      (∀ q h r, (entries.flatMap (·.wireRows))[q]? = some r →
        ownNames[off + q]? = some h → ownFn (off + q) = r.name) →
      ∃ (dirBytes : WireBytes) (dirBlocks : List DirBlock)
        (payBytes : WireBytes) (payRecs : List PayloadRec) (sBlocks : List (List Model.SRow)),
        writerBytes outDir = writerBytes dir ++ dirBytes ∧
        37 * blocks.length ≤ dirBytes.length ∧
        dirBlocks.map (·.members.length) = blocks.map (·.val.length) ∧
        (∀ tail, reads (readMany blocks.length (readDirBlock (provenanceView prov)))
          (dirBytes ++ tail) dirBlocks tail) ∧
        writerBytes outPay = writerBytes pay ++ payBytes ∧
        payRecs.length = (blocks.flatMap (·.val)).length ∧
        (∀ tail, reads (readMany (blocks.flatMap (·.val)).length readPayload)
          (payBytes ++ tail) payRecs tail) ∧
        Model.decodeBlocks decNames decLevels decTerms dirBlocks payRecs = some sBlocks ∧
        sBlocks.map (·.length) = entries.map (·.rows.length) ∧
        (∀ e ∈ entries, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
        (∀ q sr mr, sBlocks.flatten[q]? = some sr → (entries.flatMap (·.wireRows))[q]? = some mr →
          sr.inst ownFn depsFinal (off + q) = mr ∧
          (∀ dr ∈ sr.refs, DRefAllocated finalEnc ownNames dr) ∧
          ((sr.display ∈ Model.fixedNames → ownFn (off + q) = sr.display) ∧
           (sr.display ∉ Model.fixedNames → ownFn (off + q) ∉ Model.fixedNames))) ∧
        (∀ bIdx blk, sBlocks[bIdx]? = some blk →
          let bOff := off + ((sBlocks.take bIdx).map (·.length)).sum
          (∀ j sr, blk[j]? = some sr → ∀ p, sr.parent = some p →
            p < j ∧
            ∃ (pr : Model.SRow) (suffix : String),
              blk[p]? = some pr ∧
              sr.display = .str pr.display suffix ∧
              ownFn (bOff + j) = .str (ownFn (bOff + p)) suffix) ∧
          (∀ j sr, blk[j]? = some sr →
            (∃ np ni nm nmin rules kf ind, sr.kind = .recursor np ni nm nmin rules kf ind) →
            ∀ base suffix, ownFn (bOff + j) = .str base suffix →
              ∃ p, sr.parent = some p ∧ p < j ∧ ownFn (off + ((sBlocks.take bIdx).map (·.length)).sum + p) = base)) ∧
        (∀ bIdx blk entry, sBlocks[bIdx]? = some blk → entries[bIdx]? = some entry →
          ∀ (j : Nat) (sr : Model.SRow), blk[j]? = some sr →
            sr.IdentityAgrees ownFn depsFinal (off + ((sBlocks.take bIdx).map (·.length)).sum + j) entry.decl) := by
  intro enc dir pay finalEnc outDir outPay known addrs outAddrs blocks entries off deps hw
  induction hw generalizing entries off deps with
  | nil =>
    intro _ _ _ _ hblks _ _ _ _
    cases hblks
    exact ⟨[], [], [], [], [], by simp, by simp, rfl, (fun _ => rfl), by simp, rfl, (fun _ => rfl),
      rfl, rfl, (fun _ h => by cases h), (fun _ _ _ h => by simp at h), (fun _ _ h => by simp at h),
      (fun _ _ _ h => by simp at h)⟩
  | @cons enc dir pay known addrs blk restBlks addr nextKnown nextAddrs nextEnc nextDir nextPay
      finalEnc outDir outPay outAddrs _ hblk _ hrest ih =>
    intro ht henc hin hent hblks hboot hrecSuf hownAt hownFnAt
    cases hblks with
    | @cons _ e _ restEnts hblkDen hrestBlks =>
      have hcanon : CanonicalQuotPayloads s := canonicalQuotPayloads_of_repPacked hrep.packed
      have hgrowRest : EncGrow k M g ctr ownNames ownFn nextEnc finalEnc :=
        EncGrow.of_blockWrites hcanon hrest
      obtain ⟨_, _, _, hmemW⟩ := write_block_members hblk
      have hgrowBlk : EncGrow k M g ctr ownNames ownFn enc nextEnc :=
        EncGrow.of_memberWrites hcanon hmemW
      obtain ⟨heMem, heOwn⟩ := hent e (by simp)
      have hblkLenEq : blk.val.length = e.wireRows.length := hblkDen.length_eq
      obtain ⟨dirB1, dBlk1, payB1, payR1, sRows1,
        hdir1Out, h37, hdBlk1Len, hdir1Read, hpay1Out, hpay1Read, hdec1, hsRows1Len,
        hnoCopy1, hinst1, hrecSuf1, hrecPar1⟩ :=
        write_block_decode_full (off := off) ht hrep hinv hquot hnatNone henc hin hgrowRest
          ⟨heMem, heOwn, by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hblkDen⟩
          (fun hp h hh d hd => hboot hp blk (by simp) h (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hh) d hd)
          (fun h d par suf sufStr oh opar dnH dnPar hh =>
            hrecSuf h d par suf sufStr oh opar dnH dnPar
              (List.mem_append_left _ (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hh)))
          (fun q h hq => by
            apply hownAt q h
            simp only [List.flatMap_cons]
            have hlt : q < blk.val.length := by
              simpa only [alloc.vec.Vec.deref, Slice.from_val] using (List.getElem?_eq_some_iff.mp hq).1
            rw [List.getElem?_append_left hlt]
            simpa only [alloc.vec.Vec.deref, Slice.from_val] using hq)
          (fun q h r hlt ⟨hqH, hqR⟩ => by
            apply hownFnAt q h r
            · simp only [List.flatMap_cons]
              rw [List.getElem?_append_left hlt]; exact hqR
            · exact hqH)
          hblk
      simp only [alloc.vec.Vec.deref, Slice.from_val] at hdBlk1Len hpay1Read hsRows1Len
      obtain ⟨hinNext, _, _, _, _, depsNext, _, hencNext, _⟩ := hgrowBlk deps henc
      obtain ⟨dirB2, dBlks2, payB2, payR2, sBlks2,
        hdir2Out, h37_2, hdBlks2Len, hdir2Read, hpay2Out, hpayR2Len, hpay2Read, hdec2, hsBlks2Len,
        hnoCopy2, hinst2, hrec2, hid2⟩ :=
        ih (off := off + blk.val.length) ht hencNext (hinNext.trans hin)
          (fun e' he' => hent e' (List.mem_cons_of_mem _ he'))
          hrestBlks
          (fun hp b hb h hh d hd => hboot hp b (List.mem_cons_of_mem _ hb) h hh d hd)
          (fun h d par suf sufStr oh opar dnH dnPar hh =>
            hrecSuf h d par suf sufStr oh opar dnH dnPar (List.mem_append_right _ hh))
          (fun q h hq => by
            have := hownAt (blk.val.length + q) h (by
              simp only [List.flatMap_cons]
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              exact hq)
            simpa only [Nat.add_assoc] using this)
          (fun q h r hr hh => by
            have := hownFnAt (blk.val.length + q) h r (by
              simp only [List.flatMap_cons]
              rw [List.getElem?_append_right (by omega), hblkLenEq, Nat.add_sub_cancel_left]
              exact hr) (by simpa only [Nat.add_assoc] using hh)
            simpa only [Nat.add_assoc] using this)
      have hpayR1Len : payR1.length = blk.val.length := by
        have h := hpay1Read ([] : WireBytes)
        simp only [reads, List.append_nil] at h
        have aux : ∀ n xs ys r, readMany n readPayload xs = some (ys, r) → ys.length = n := by
          intro n; induction n with
          | zero =>
            intro xs ys r hh; simp only [readMany, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hh
            rw [← hh.1]; rfl
          | succ n ih =>
            intro xs ys r hh; simp only [readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hh
            obtain ⟨_, _, _, hh⟩ := EncoderTablesTermsProof.bind_some hh
            obtain ⟨ys', _, hrec, hlast'⟩ := EncoderTablesTermsProof.bind_some hh
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hlast'); simp [ih _ _ _ hrec]
        exact aux blk.val.length payB1 payR1 ([] : WireBytes) h
      have hdecAll : Model.decodeBlocks decNames decLevels decTerms (dBlk1 :: dBlks2) (payR1 ++ payR2) =
          some (sRows1 :: sBlks2) := by
        unfold Model.decodeBlocks
        have hnotLt : ¬ (payR1 ++ payR2).length < dBlk1.members.length := by
          simp only [List.length_append, hpayR1Len, hdBlk1Len]; omega
        rw [ite_eq_right hnotLt]
        simp only [hdBlk1Len, ← hpayR1Len, List.take_left, List.drop_left]
        rw [hdec1]
        simp only [Bind.bind, Option.bind_some]
        rw [hdec2]
        rfl
      refine ⟨dirB1 ++ dirB2, dBlk1 :: dBlks2, payB1 ++ payB2, payR1 ++ payR2, sRows1 :: sBlks2,
        by rw [hdir2Out, hdir1Out, List.append_assoc],
        by simp only [List.length_append, List.length_cons]; omega,
        by simp only [List.map_cons, hdBlk1Len, hdBlks2Len],
        ?_,
        by rw [hpay2Out, hpay1Out, List.append_assoc],
        by simp only [List.length_append, List.flatMap_cons, hpayR1Len, hpayR2Len],
        ?_,
        hdecAll,
        by simp only [List.map_cons, hsRows1Len, hblkLenEq, Model.MEntry.wireRows, Model.wireRows_length, hsBlks2Len],
        ?_, ?_, ?_, ?_⟩
      · intro tail
        have r1 := hdir1Read (dirB2 ++ tail)
        have r2 := hdir2Read tail
        simp only [reads] at r1 r2
        simp only [reads, List.length_cons, readMany, List.append_assoc, Bind.bind, StateT.bind,
          r1, r2, Option.bind_some, Pure.pure, StateT.pure]
      · intro tail
        simpa only [List.flatMap_cons, List.length_append, List.append_assoc] using
          readMany_append_of_reads (hpay1Read (payB2 ++ tail)) (hpay2Read tail)
      · intro e' he' r hr fn hfn
        rcases List.mem_cons.mp he' with rfl | htail
        · exact hnoCopy1 r hr fn hfn
        · exact hnoCopy2 e' htail r hr fn hfn
      · intro q sr mr hq hm
        simp only [List.flatten_cons, List.flatMap_cons] at hq hm
        by_cases hlt : q < sRows1.length
        · rw [List.getElem?_append_left hlt] at hq
          have hlt2 : q < e.wireRows.length := by omega
          rw [List.getElem?_append_left hlt2] at hm
          have ⟨h1, h2, h3, _⟩ := hinst1 q sr mr hq hm
          exact ⟨h1, h2, h3⟩
        · have hge : sRows1.length ≤ q := Nat.le_of_not_gt hlt
          rw [List.getElem?_append_right hge] at hq
          have hge2 : e.wireRows.length ≤ q := by omega
          rw [List.getElem?_append_right hge2] at hm
          have hsubEq : q - e.wireRows.length = q - sRows1.length := by omega
          rw [hsubEq] at hm
          have h := hinst2 (q - sRows1.length) sr mr hq hm
          have hAdd : off + blk.val.length + (q - sRows1.length) = off + q := by omega
          simpa only [hAdd] using h
      · intro bIdx blk' hb
        cases bIdx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
          exact ⟨hrecSuf1, hrecPar1⟩
        | succ bIdx =>
          simp only [List.getElem?_cons_succ] at hb
          have h := hrec2 bIdx blk' hb
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, hsRows1Len]
          simpa only [Nat.add_assoc] using h
      · intro bIdx blk' entry' hb he j sr hj
        cases bIdx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb he
          subst hb; subst he
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
          have hjLt : j < e.wireRows.length := by
            have h := (List.getElem?_eq_some_iff.mp hj).1
            omega
          exact (hinst1 j sr (e.wireRows[j]'hjLt) hj (List.getElem?_eq_getElem hjLt)).2.2.2
        | succ bIdx =>
          simp only [List.getElem?_cons_succ] at hb he
          have h := hid2 bIdx blk' entry' hb he j sr hj
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, hsRows1Len]
          simpa only [Nat.add_assoc] using h

/-! ## Section 5: Final assembly of `artifact_encode_sim` -/

private theorem writer_default_empty {w : parse.artifact.wire.Writer}
    (h : parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok w) :
    writerBytes w = [] := by
  unfold parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default at h
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at h
  rw [← Result.ok_injective h]
  rfl

private theorem forall₂_flip_local {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ (fun b a => R a b) ys xs := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons hd ih

private theorem forall₂_trans_local {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    {xs : List α} {ys : List β} {zs : List γ}
    (h₁ : List.Forall₂ R xs ys) (h₂ : List.Forall₂ S ys zs)
    (h : ∀ a b c, R a b → S b c → T a c) : List.Forall₂ T xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons hd1 _ ih =>
    cases h₂ with
    | cons hd2 tl2 => exact .cons (h _ _ _ hd1 hd2) (ih tl2)

private theorem memberWrites_relocation_ok {s : parse.Input}
    {earlier index enc dir pay members final outDir outPay}
    (hw : MemberWrites s earlier index enc dir pay members final outDir outPay) :
    ∀ h ∈ members, ∃ disp,
      parse.views.Input.committed_display_name s h = Result.ok disp ∧
      parse.artifact.decls.check_relocation s disp h = Result.ok (.Ok ()) := by
  induction hw with
  | nil => intro _ hm; cases hm
  | cons _ hsp hrel _ _ _ _ _ _ _ _ ih =>
    intro h hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact ⟨_, hsp, hrel⟩
    · exact ih h hrest

private theorem blockWrites_relocation_ok {H : Type} {inst : parse.artifact.SectionHasher H}
    {s : parse.Input} {rawMod : parse.artifact.Module} {hasher : H}
    {enc dir pay known addrs blks final outDir outPay outAddrs}
    (hw : BlockWrites inst s rawMod hasher enc dir pay known addrs blks final outDir outPay outAddrs) :
    ∀ h ∈ blks.flatMap (·.val), ∃ disp,
      parse.views.Input.committed_display_name s h = Result.ok disp ∧
      parse.artifact.decls.check_relocation s disp h = Result.ok (.Ok ()) := by
  induction hw with
  | nil => intro _ hm; cases hm
  | cons _ hwr _ _ ih =>
    intro h hm
    rcases List.mem_append.mp (by simpa only [List.flatMap_cons] using hm) with h1 | h2
    · obtain ⟨_, _, _, hmemW⟩ := write_block_members hwr
      exact memberWrites_relocation_ok hmemW h
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using h1)
    · exact ih h h2

/-- Writer helper W5 (strong form with `level_parameters` closedness and fixed-support
relocation exclusion): extends `artifact_encode_sim` with the `level_parameters` closedness
invariant maintained by `Encoder.level_loop` and the per-declaration `check_relocation`
exclusion of relocated fixed-support display names on encoded declarations. -/
theorem artifact_encode_sim_strong {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)} {hasher : H}
    {sec : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    (hrep : RepMPrePublish s k M g ctr) (hinv : PrePublishInv k M) (hquot : QuotEqNameM6 k)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (hnat : k.nativeNameOf M.index = some M.name ∧ k.artifactOf M.index = none)
    (hview : k.view = none)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ (idx32 : U32) (mArt : Model.Installed),
            UInt32.ofNat idx32.val = imp.1 ∧
            lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
            k.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            Leap.Statement.MultiProcess.digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            Leap.Statement.MultiProcess.digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hblks : List.Forall₂
      (fun blk e => List.Forall₂ (fun h r => DenotesName s h r.name) blk.val e.wireRows)
      blocks.val (k.entries.filter (·.owner == some M.index)))
    (hrecSuf : RecDisplaySuffixAt s g.rows (blocks.val.flatMap (·.val)))
    (hboot : rawProv ≠ .StockBootstrap →
      ∀ blk ∈ blocks.val, ∀ h ∈ blk.val, ∀ d, g.rows h = some d → NotBootstrapInductiveDecl d)
    (hhash : ∀ bs h, inst.hash hasher bs = .ok h →
      Leap.Statement.MultiProcess.digestOfArray h = blake3 (Leap.Statement.MultiProcess.bytesOfU8List bs.val))
    (hcall : parse.artifact.encode inst s rawMod rawProv imports blocks hasher =
      .ok (.Ok (sec, rows, addrs))) :
    ∃ σ : Model.ASection,
      Model.SectionOf k M σ ∧
      Model.Encodes σ (Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val) ∧
      blake3 (Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val) = Leap.Statement.MultiProcess.digestOfArray sec.hash ∧
      (∀ e ∈ k.entries, e.owner = some M.index →
        ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      List.Forall₂ (fun h r => DenotesName s h r.name) rows.declarations.val
        ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)) ∧
      addrs.val.length = rows.declarations.val.length ∧
      (∀ h ∈ rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      rows.level_parameters.val.length = rows.levels.val.length ∧
      (∀ (i : Nat) (h : U32) (poly : Bool),
        rows.levels.val[i]? = some h →
        rows.level_parameters.val[i]? = some poly →
        poly = false → Layered.Terms.LevelClosedA (arenaCell s.t.u.levels) h) ∧
      (∀ (actual disp : U32) (nm : Model.Name),
        actual ∈ rows.declarations.val →
        lookupModU32 s.views.copy_of actual = .ok (some disp) →
        DenotesName s disp nm →
        nm ∈ fixedSupportNames →
        actual = disp) := by
  let ownEntries := k.entries.filter (·.owner == some M.index)
  let ownRows := ownEntries.flatMap (·.wireRows)
  let ownFn : Nat → Model.Name := fun i => (ownRows[i]?.map (·.name)).getD .anonymous
  obtain ⟨_, _, hndOwnRows, _, hArtNd1, _, _, hByName, _⟩ := prePublish_facts_full hinv
  have hRowOrder0 : rows.declarations.val = blocks.val.flatMap (·.val) :=
    (encode_assembly hcall).1
  have hOwnForall : List.Forall₂ (fun h r => DenotesName s h r.name) rows.declarations.val ownRows := by
    rw [hRowOrder0]
    exact forall₂_flatMap hblks
  have hOwnNodup : rows.declarations.val.Nodup := by
    have hMap : List.Forall₂ (DenotesName s) rows.declarations.val (ownRows.map (·.name)) := by
      have aux : ∀ {xs : List U32} {ys : List Model.Row},
          List.Forall₂ (fun h r => DenotesName s h r.name) xs ys →
          List.Forall₂ (DenotesName s) xs (ys.map (·.name)) := by
        intro xs ys h
        induction h with
        | nil => exact .nil
        | cons hd _ ih => exact .cons hd ih
      exact aux hOwnForall
    exact nodup_of_forall₂_functional hMap hndOwnRows (fun _ _ _ h1 h2 => DenotesName.functional h1 h2)
  -- Unpack seeded assembly
  obtain ⟨_, refs, initial, finalEnc, header, dirStart, dirFinal, payFinal, known,
    _, hInitNew, hHdrEmpty, hDirCount, hBlkWrites, hLocalRefs, hSeeded, hBytesAsm⟩ :=
    encode_assembly_seeded hcall hOwnNodup
  -- Establish initial `EncoderStateOK`
  have hImpsInstalled : ∀ imp ∈ M.imports,
      ∃ mArt, k.artifactOf imp.1 = some mArt ∧ mArt.hash = imp.2 ∧ mArt.toolchain = M.toolchain := by
    intro imp himp
    obtain ⟨_, _, _, mArt, _, _, hmArt, _, _, hmHash, _, hmTc⟩ := List.Forall₂.mem_right himps.2 _ himp
    exact ⟨mArt, hmArt, hmHash, hmTc⟩
  have hOwnDen : ∀ i h, rows.declarations.val[i]? = some h → DenotesName s h (ownFn i) := by
    intro i h hi
    obtain ⟨r, hr, hden⟩ := List.Forall₂.getElem?_left hOwnForall hi
    simp only [ownFn, hr, Option.map_some, Option.getD_some]
    exact hden
  have hInitOK : EncoderStateOK initial k M g ctr rows.declarations.val ownFn (fun _ _ => .anonymous) :=
    encoderStateOK_initial hrep hidx hview hImpsInstalled hOwnNodup hOwnDen hLocalRefs hSeeded hInitNew
  have hInitIn : initial.input = s := (encoder_initial_full hInitNew).1
  -- Propagate `EncoderStateOK` across `BlockWrites` to `finalEnc`
  have hCanon : CanonicalQuotPayloads s := canonicalQuotPayloads_of_repPacked hrep.packed
  obtain ⟨hFinalIn, _, _, _, _, depsFinal, _, hFinalOK, hFinalLC⟩ :=
    EncGrow.of_blockWrites hCanon hBlkWrites (fun _ _ => .anonymous) hInitOK
  have hFinalInS : finalEnc.input = s := hFinalIn.trans hInitIn
  -- Unpack `SectionBytesAssembly`
  obtain ⟨manW, tblW, trmW, dirEndVec, hRowsEq, hManCall, hTblCall, hDirExt, hTrmCall, hPayExt, hHashCall⟩ :=
    hBytesAsm
  -- Decode tables (`names`, `levels`, `terms`) from `finalEnc`
  obtain ⟨nRecs, decNames, lRecs, decLevels, tRecs, decTerms,
    hReadN, hDecN, hReadL, hDecL, hReadT, hDecT, hTermsAlloc, hTermsDen, _, _⟩ := hFinalOK.termsTableOK
  obtain ⟨nRecs', decNames', hReadN', hDecN', hNamesDen'⟩ := hFinalOK.namesTableOK
  have hEqNR : nRecs' = nRecs := congrArg Prod.fst (Option.some.inj (hReadN'.symm.trans hReadN))
  have hEqDN : decNames' = decNames := Option.some.inj ((hEqNR ▸ hDecN').symm.trans hDecN)
  have hNamesDen : List.Forall₂ (DenotesName s) finalEnc.rows.names.val decNames.toList := by
    rw [← hEqDN, ← hFinalInS]; exact hNamesDen'
  obtain ⟨nRecs'', decNames'', lRecs', decLevels', hReadN'', hDecN'', hReadL', hDecL', hLevelsDen'⟩ :=
    hFinalOK.levelsTableOK
  have hEqNR2 : nRecs'' = nRecs := congrArg Prod.fst (Option.some.inj (hReadN''.symm.trans hReadN))
  have hEqDN2 : decNames'' = decNames := Option.some.inj ((hEqNR2 ▸ hDecN'').symm.trans hDecN)
  have hEqLR : lRecs' = lRecs := congrArg Prod.fst (Option.some.inj (hReadL'.symm.trans hReadL))
  have hEqDL : decLevels' = decLevels := Option.some.inj ((hEqDN2 ▸ hEqLR ▸ hDecL').symm.trans hDecL)
  have hLevelsDen : List.Forall₂ (DenotesLevel s) finalEnc.rows.levels.val decLevels.toList := by
    rw [← hEqDL, ← hFinalInS]; exact hLevelsDen'
  have hTermsDenS : List.Forall₂ (fun h st => DenotesTerm s h (st.inst ownFn depsFinal))
      finalEnc.rows.terms.val decTerms.toList := by
    rw [← hFinalInS]; exact hTermsDen
  have hFT : FinalTables s k M g ctr rows.declarations.val ownFn depsFinal finalEnc decNames decLevels decTerms :=
    ⟨hFinalOK, hFinalInS, hNamesDen, hLevelsDen, hTermsDenS, hTermsAlloc⟩
  -- Decode all blocks & payloads via `blockWrites_decode_all`
  obtain ⟨dirBytes, dirBlocks, payBytes, payRecs, sBlocks,
    hDirOut, hDir37, hDirLens, hDirRead, hPayOut, hPayLen, hPayRead,
    hDecBlocks, hSBlksLens, hNoCopyOwn, hFlatInst, hRecBlocks, hIdBlocks⟩ :=
    blockWrites_decode_all hrep hinv hquot hnat.2 (off := 0) hBlkWrites hFT hInitOK hInitIn
      (fun e he => by
        have h := List.mem_filter.mp he
        exact ⟨h.1, beq_iff_eq.mp h.2⟩)
      hblks hboot hrecSuf
      (fun q h hq => by simpa only [Nat.zero_add, hRowOrder0] using hq)
      (fun q h r hr _ => by
        change ownRows[q]? = some r at hr
        simp only [ownFn, Nat.zero_add, hr, Option.map_some, Option.getD_some])
  -- Decode manifest & sparse dependencies via `write_manifest_decoded`
  have hAllImpNames : ∀ entry ∈ imports.modules.deref.val ++ finalEnc.imported.deref.val,
      ∃ text, strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).«name») = some text := by
    intro entry hmem
    rcases List.mem_append.mp hmem with hd | hs
    · obtain ⟨_, _, _, mArt, _, _, _, hstr, _, _, _, _⟩ :=
        List.Forall₂.mem_left himps.2 (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hd)
      exact ⟨mArt.name, by simpa only [alloc.sync.Arc.as_ref] using hstr⟩
    · obtain ⟨slot, hslot⟩ := List.mem_iff_getElem?.mp
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hs)
      obtain ⟨_, mArt, _, _, _, hstr, _, _, _⟩ := hFinalOK.importedValid slot entry hslot
      exact ⟨mArt.name, by simpa only [alloc.sync.Arc.as_ref] using hstr⟩
  obtain ⟨_, mfHdr, spList, hMfName, hMfTag, _, hMfDirect, hMfSparse,
    ⟨mfBytes, hMfOut, hMfRead⟩, ⟨spBytes, hSpOut, hSpRead⟩⟩ :=
    write_manifest_decoded hname hAllImpNames hManCall
  -- Assemble the `SectionRecords` and prove `decodeSection` succeeds!
  have hHdrEmptyBytes : writerBytes header = [] := writer_default_empty hHdrEmpty
  obtain ⟨namesWord, levelsWord, hNamesWordVal, hLevelsWordVal, hTblBytes⟩ :=
    EncoderTablesTermsProof.write_tables_bytes hTblCall
  obtain ⟨termsWord, hTermsWordVal, hTrmBytes⟩ :=
    EncoderTablesTermsProof.write_terms_bytes hTrmCall
  -- Counted directory output
  have hDirCountOut : FieldOutput header dirFinal (readVec 37 (readDirBlock (provenanceView rawProv))) dirBlocks :=
    counted_output (field := fun n => readMany n (readDirBlock (provenanceView rawProv)))
      (emitted := dirBytes) (by decide) hDirCount
      (by simpa only [Slice.len_val, Slice.length, Nat.mul_comm] using hDir37)
      hDirOut (by simpa only [Slice.len_val, Slice.length] using hDirRead)
  obtain ⟨dirFullBytes, hDirFullOut, hDirFullRead⟩ := hDirCountOut
  rw [hHdrEmptyBytes, List.nil_append] at hMfOut hDirFullOut hPayOut
  rw [hMfOut] at hSpOut
  -- Counted name/level/term readers
  let nb : WireBytes := Leap.Statement.MultiProcess.bytesOfU8List finalEnc.names.bytes.val
  let lb : WireBytes := Leap.Statement.MultiProcess.bytesOfU8List finalEnc.levels.bytes.val
  let tb : WireBytes := Leap.Statement.MultiProcess.bytesOfU8List finalEnc.terms.bytes.val
  let nw : WireBytes := (core.num.U32.to_le_bytes namesWord).val.map (fun b => UInt8.ofNat b.val)
  let lw : WireBytes := (core.num.U32.to_le_bytes levelsWord).val.map (fun b => UInt8.ofNat b.val)
  let tw : WireBytes := (core.num.U32.to_le_bytes termsWord).val.map (fun b => UInt8.ofNat b.val)
  have hWidthN : finalEnc.rows.names.val.length ≤ nb.length := by
    simpa using EncoderTablesTermsProof.readMany_count_le EncoderTablesTermsProof.readName_step nb nRecs ([] : WireBytes) hReadN
  have hWidthL : finalEnc.rows.levels.val.length ≤ lb.length := by
    simpa using EncoderTablesTermsProof.readMany_count_le EncoderTablesTermsProof.readLevel_step lb lRecs ([] : WireBytes) hReadL
  have hWidthT : finalEnc.rows.terms.val.length ≤ tb.length := by
    simpa using EncoderTablesTermsProof.readMany_count_le EncoderTablesTermsProof.readTerm_step tb tRecs ([] : WireBytes) hReadT
  let termTail := payBytes
  let dirTail := tw ++ tb ++ termTail
  let lvlTail := dirFullBytes ++ dirTail
  let nmTail := lw ++ lb ++ lvlTail
  let spTail := nw ++ nb ++ nmTail
  let mfTail := spBytes ++ spTail
  have hSecBytesEq : Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val = mfBytes ++ mfTail := by
    have h1 := append_bytes hPayExt
    have h2 := append_bytes hDirExt
    have hSec : Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val =
        Leap.Statement.MultiProcess.bytesOfU8List trmW.bytes.val ++ Leap.Statement.MultiProcess.bytesOfU8List payFinal.bytes.val := by
      simp only [Leap.Statement.MultiProcess.bytesOfU8List, h1, alloc.vec.Vec.deref, Slice.from_val, List.map_append]
    have hTrm : Leap.Statement.MultiProcess.bytesOfU8List trmW.bytes.val =
        Leap.Statement.MultiProcess.bytesOfU8List dirEndVec.val ++ (tw ++ tb) := by
      simp only [Leap.Statement.MultiProcess.bytesOfU8List, hTrmBytes, tw, tb, List.map_append, List.append_assoc]
    have hDirE : Leap.Statement.MultiProcess.bytesOfU8List dirEndVec.val =
        Leap.Statement.MultiProcess.bytesOfU8List tblW.bytes.val ++ Leap.Statement.MultiProcess.bytesOfU8List dirFinal.bytes.val := by
      simp only [Leap.Statement.MultiProcess.bytesOfU8List, h2, alloc.vec.Vec.deref, Slice.from_val, List.map_append]
    have hTbl : Leap.Statement.MultiProcess.bytesOfU8List tblW.bytes.val =
        Leap.Statement.MultiProcess.bytesOfU8List manW.bytes.val ++ (nw ++ nb ++ (lw ++ lb)) := by
      simp only [Leap.Statement.MultiProcess.bytesOfU8List, hTblBytes, nw, nb, lw, lb, List.map_append, List.append_assoc]
    change Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val = _
    rw [hSec, hTrm, hDirE, hTbl]
    have hManB : Leap.Statement.MultiProcess.bytesOfU8List manW.bytes.val = mfBytes ++ spBytes := hSpOut
    have hDirB : Leap.Statement.MultiProcess.bytesOfU8List dirFinal.bytes.val = dirFullBytes := hDirFullOut
    have hPayB : Leap.Statement.MultiProcess.bytesOfU8List payFinal.bytes.val = payBytes := hPayOut
    rw [hManB, hDirB, hPayB]
    simp only [mfTail, spTail, nmTail, lvlTail, dirTail, termTail, List.append_assoc]
  have hRead1 : readManifestPrefix (mfBytes ++ mfTail) = some (mfHdr, mfTail) := hMfRead mfTail
  have hRead2 : readVec 36 readDependency mfTail = some (spList, spTail) := hSpRead spTail
  have hRead3 : readVec 1 readName spTail = some (nRecs, nmTail) := by
    have h := EncoderTablesTermsProof.readVec_one_reads (tail := nmTail) hNamesWordVal hWidthN
      (EncoderTablesTermsProof.pappReadMany EncoderTablesTermsProof.pappReadName) hReadN
    simpa only [spTail, List.append_assoc] using h
  have hRead4 : readVec 1 readLevel nmTail = some (lRecs, lvlTail) := by
    have h := EncoderTablesTermsProof.readVec_one_reads (tail := lvlTail) hLevelsWordVal hWidthL
      (EncoderTablesTermsProof.pappReadMany EncoderTablesTermsProof.pappReadLevel) hReadL
    simpa only [nmTail, List.append_assoc] using h
  have hRead5 : readVec 37 (readDirBlock mfHdr.tag) lvlTail = some (dirBlocks, dirTail) := by
    rw [hMfTag]
    exact hDirFullRead dirTail
  have hRead6 : readVec 1 readTerm dirTail = some (tRecs, termTail) := by
    have h := EncoderTablesTermsProof.readVec_one_reads (tail := termTail) hTermsWordVal hWidthT
      (EncoderTablesTermsProof.pappReadMany EncoderTablesTermsProof.pappReadTerm) hReadT
    simpa only [dirTail, List.append_assoc] using h
  have hCountEq : (dirBlocks.map (·.members.length)).sum = (blocks.val.flatMap (·.val)).length := by
    rw [hDirLens, List.length_flatMap]
  have hRead7 : readMany (dirBlocks.map (·.members.length)).sum readPayload termTail = some (payRecs, []) := by
    rw [hCountEq]
    simpa only [reads, termTail, List.append_nil] using hPayRead ([] : WireBytes)
  let recs : SectionRecords := ⟨{ mfHdr with sparse := spList }, nRecs, lRecs, dirBlocks, tRecs, payRecs⟩
  have hDecodeSec : ModuleWire.decodeSection (Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val) = some recs := by
    unfold ModuleWire.decodeSection
    rw [hSecBytesEq]
    simp only [hRead1, hRead2, hRead3, hRead4, hRead5, hRead6, hRead7,
      Bind.bind, Option.bind_some, guard, List.isEmpty_nil, ↓reduceIte, Pure.pure, recs]
  let σ : Model.ASection :=
    ⟨mfHdr.name, Model.decodeProvenance mfHdr.tag, mfHdr.direct, spList, sBlocks⟩
  have hEncodes : Model.Encodes σ (Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val) := by
    unfold Model.Encodes Model.decodeASection
    rw [hDecodeSec]
    simp only [recs, hDecN, hDecL, hDecT, hDecBlocks, Bind.bind, Option.bind_some, σ]
  -- Prove `σ.referenced` matches `finalEnc.imported.val`
  have hSparseMatch : List.Forall₂
      (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ Leap.Statement.MultiProcess.digestOfArray art.hash = pair.2)
      finalEnc.imported.val σ.referenced := by
    have h := hMfSparse
    simp only [alloc.vec.Vec.deref, Slice.from_val] at h
    exact h.imp fun art pair ⟨h1, h2⟩ =>
      ⟨by simpa only [alloc.sync.Arc.as_ref] using h1,
       by apply Vector.toArray_inj.mp; simpa only [Leap.Statement.MultiProcess.digestOfArray, alloc.sync.Arc.as_ref] using h2.symm⟩
  have hDirectMatch : List.Forall₂
      (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ Leap.Statement.MultiProcess.digestOfArray art.hash = pair.2)
      imports.modules.val σ.direct := by
    have h := hMfDirect
    simp only [alloc.vec.Vec.deref, Slice.from_val] at h
    exact h.imp fun art pair ⟨h1, h2⟩ =>
      ⟨by simpa only [alloc.sync.Arc.as_ref] using h1,
       by apply Vector.toArray_inj.mp; simpa only [Leap.Statement.MultiProcess.digestOfArray, alloc.sync.Arc.as_ref] using h2.symm⟩
  -- Prove `RefsInstalled k M σ`
  have hRefsInstalled : Model.RefsInstalled k M σ := by
    refine ⟨hMfName, hnat.1, hnat.2, ?_, ?_, ?_⟩
    · exact forall₂_trans_local (forall₂_flip_local himps.2) hDirectMatch fun imp art dir h1 h2 => by
        obtain ⟨_, mArt, _, _, hmArt, hstr, hhash1, hhash2, _, htc⟩ := h1
        have hnmEq : mArt.name = dir.1 := Option.some.inj (hstr.symm.trans h2.1)
        have hdgEq : mArt.hash = dir.2 := hhash1.symm.trans h2.2
        exact ⟨mArt, hmArt, hnmEq, hhash2, hhash2.symm.trans hdgEq, htc⟩
    · have hMapEq : σ.referenced.map Prod.fst =
          finalEnc.imported.val.filterMap (fun art => strToUTF8? art.«name») := by
        have aux : ∀ {xs : List (alloc.sync.Arc parse.artifact.Installed)} {ys : List (String × Digest)},
            List.Forall₂ (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ Leap.Statement.MultiProcess.digestOfArray art.hash = pair.2) xs ys →
            ys.map Prod.fst = xs.filterMap (fun art => strToUTF8? art.«name») := by
          intro xs ys h
          induction h with
          | nil => rfl
          | cons hd _ ih => simp [List.map_cons, hd.1, ih]
        exact aux hSparseMatch
      rw [hMapEq]
      exact hFinalOK.importedNodup
    · intro p hp
      obtain ⟨slot, hslot⟩ := List.mem_iff_getElem?.mp hp
      obtain ⟨art, hart, hstr, hdg⟩ := List.Forall₂.getElem?_right hSparseMatch hslot
      obtain ⟨idx32, mArt, hclos, _, hmArt, hstr', hdg', _, _⟩ := hFinalOK.importedValid slot art hart
      have hnmEq : mArt.name = p.1 := Option.some.inj (hstr'.symm.trans hstr)
      have hdgEq : mArt.hash = p.2 := hdg'.symm.trans hdg
      have htcEq : mArt.toolchain = M.toolchain :=
        closure_toolchain_eq hinv (fun imp himp => by
          obtain ⟨mA, hmA, _, htc⟩ := hImpsInstalled imp himp
          exact ⟨mA, hmA, htc⟩) hclos hmArt
      exact ⟨UInt32.ofNat idx32.val, mArt, hclos, hmArt, hnmEq, hdgEq, htcEq⟩
  -- Relate `DRefAllocated finalEnc ownNames` to `RefsInBounds k σ` and `depRowOf k σ`
  have hRowCountEq : σ.rowCount = ownRows.length := by
    change sBlocks.flatten.length = ownRows.length
    have h1 : sBlocks.flatten.length = (sBlocks.map (·.length)).sum := List.length_flatten
    have h2 : ownRows.length = (ownEntries.map (·.wireRows.length)).sum := List.length_flatMap
    have h3 : ownEntries.map (·.wireRows.length) = ownEntries.map (·.rows.length) :=
      List.map_congr_left (fun e _ => Model.wireRows_length e.decl e.rows)
    rw [h1, hSBlksLens, h2, h3]
  have hAllocBridge : ∀ dr : Model.DRef, DRefAllocated finalEnc rows.declarations.val dr →
      (match dr with
       | .self i => i < σ.rowCount
       | .dep slot row =>
           ∃ refName refHash idx art,
             σ.referenced[slot]? = some (refName, refHash) ∧
             k.artifactByName refName = some (idx, art) ∧
             row < art.rows.length) ∧
      dr.inst ownFn depsFinal = dr.inst ownFn (Model.depRowOf k σ) := by
    intro dr hdr
    cases dr with
    | self i =>
      exact ⟨by rw [hRowCountEq, ← hOwnForall.length_eq]; exact hdr, rfl⟩
    | dep slot row =>
      obtain ⟨art, h0, idxU, hart, hidxVal, hdecl⟩ := hdr
      obtain ⟨pair, hpair, hstrP, hdgP⟩ := List.Forall₂.getElem?_left hSparseMatch hart
      obtain ⟨idx32, mArt, _, hlookArt, hmArt, hstrM, _, _, hdepDen⟩ := hFinalOK.importedValid slot art hart
      have hnmEq : mArt.name = pair.1 := Option.some.inj (hstrM.symm.trans hstrP)
      have hbyNm : k.artifactByName pair.1 = some (UInt32.ofNat idx32.val, mArt) := by
        rw [← hnmEq]; exact hByName _ _ hmArt
      -- From `hrep.views.artifactsMatch idx32`, get `InstalledArtifactMatches s art mArt`
      have hInstMatch : InstalledArtifactMatches s art mArt := by
        rcases hrep.views.artifactsMatch idx32 with ⟨hnone, _⟩ | ⟨rawA, mA, hsome, hmA, hmatch⟩
        · rw [hFinalInS] at hlookArt
          have := Result.ok_injective (hlookArt.symm.trans hnone)
          cases this
        · rw [hFinalInS] at hlookArt
          have hA : rawA = art := (Option.some.inj (Result.ok_injective (hlookArt.symm.trans hsome))).symm
          have hM : mA = mArt := (Option.some.inj (hmArt.symm.trans hmA)).symm
          subst hA; subst hM; exact hmatch
      obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hDeclMatch, _, _⟩, _⟩ := hInstMatch
      obtain ⟨nm, hnmAt, hdenNm, _⟩ := hDeclMatch idxU h0 hdecl
      rw [hidxVal] at hnmAt
      have hltArt : row < mArt.rows.length := (List.getElem?_eq_some_iff.mp hnmAt).1
      refine ⟨⟨pair.1, pair.2, UInt32.ofNat idx32.val, mArt, hpair, hbyNm, hltArt⟩, ?_⟩
      simp only [Model.DRef.inst, Model.depRowOf, hpair, hbyNm, hnmAt, Option.getD_some]
      have hdenDep := hdepDen idxU h0 hdecl
      rw [hidxVal, hFinalInS] at hdenDep
      exact DenotesName.functional hdenDep hdenNm
  -- Prove `RefsInBounds k σ` and `ownRows = σ.inst ownFn (Model.depRowOf k σ)`
  have hFlatRefs : ∀ dr ∈ σ.refs, DRefAllocated finalEnc rows.declarations.val dr := by
    intro dr hdr
    obtain ⟨sr, hsrMem, hdrSr⟩ := List.mem_flatMap.mp hdr
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hsrMem
    have hqLt : q < ownRows.length := by
      have h : q < sBlocks.flatten.length := (List.getElem?_eq_some_iff.mp hq).1
      have h2 : sBlocks.flatten.length = ownRows.length := hRowCountEq
      omega
    exact (hFlatInst q sr (ownRows[q]'hqLt) hq (List.getElem?_eq_getElem hqLt)).2.1 dr hdrSr
  have hRefsInBounds : Model.RefsInBounds k σ := by
    constructor
    · intro i hi
      exact (hAllocBridge (.self i) (hFlatRefs (.self i) hi)).1
    · intro sl i hsi
      exact (hAllocBridge (.dep sl i) (hFlatRefs (.dep sl i) hsi)).1
  have hInstFinal : ownRows = σ.inst ownFn depsFinal := by
    apply List.ext_getElem?
    intro q
    by_cases hlt : q < ownRows.length
    · have hltS : q < σ.rowCount := hRowCountEq.symm ▸ hlt
      rw [Model.ASection.inst_getElem? σ ownFn depsFinal q hltS]
      have hsrGet : sBlocks.flatten[q]? = some (σ.flatRows[q]'hltS) := List.getElem?_eq_getElem hltS
      have hmrGet : ownRows[q]? = some (ownRows[q]'hlt) := List.getElem?_eq_getElem hlt
      rw [hmrGet]
      congr 1
      simpa only [Nat.zero_add] using (hFlatInst q (σ.flatRows[q]'hltS) (ownRows[q]'hlt) hsrGet hmrGet).1.symm
    · have hge : ownRows.length ≤ q := Nat.le_of_not_gt hlt
      rw [List.getElem?_eq_none hge, List.getElem?_eq_none (by rw [Model.ASection.inst_length, hRowCountEq]; exact hge)]
  have hInstDep : ownRows = σ.inst ownFn (Model.depRowOf k σ) := by
    rw [hInstFinal]
    apply Model.ASection.inst_congr (fun _ _ => rfl) (fun _ _ => rfl)
    intro sl i hsi
    exact (hAllocBridge (.dep sl i) (hFlatRefs (.dep sl i) hsi)).2
  -- Prove `FixedPreserving σ ownFn`
  have hFixedPres : Model.FixedPreserving σ ownFn := by
    intro i hi
    have hltOwn : i < ownRows.length := hRowCountEq ▸ hi
    have hsrGet : sBlocks.flatten[i]? = some (σ.flatRows[i]'hi) := List.getElem?_eq_getElem hi
    have hmrGet : ownRows[i]? = some (ownRows[i]'hltOwn) := List.getElem?_eq_getElem hltOwn
    simpa only [Nat.zero_add] using (hFlatInst i (σ.flatRows[i]'hi) (ownRows[i]'hltOwn) hsrGet hmrGet).2.2
  -- Prove `RecSuffixPreserving σ ownFn` and `RecParentsRecorded σ ownFn`
  have hRecSufPres : Model.RecSuffixPreserving σ ownFn := by
    intro bIdx blk hb off j sr hj p hp
    have h := (hRecBlocks bIdx blk hb).1 j sr hj p hp
    simpa only [off, Model.ASection.blockOffset, Nat.zero_add, σ] using h
  have hRecParPres : Model.RecParentsRecorded σ ownFn := by
    intro bIdx blk hb off j sr hj hrec base suf hstr
    have h := (hRecBlocks bIdx blk hb).2 j sr hj hrec base suf
      (by simpa only [off, Model.ASection.blockOffset, Nat.zero_add, σ] using hstr)
    simpa only [off, Model.ASection.blockOffset, Nat.zero_add, σ] using h
  -- Prove `σ.IdentitiesAgree ownFn (Model.depRowOf k σ) ownEntries`
  have hIdAgree : σ.IdentitiesAgree ownFn (Model.depRowOf k σ) ownEntries := by
    intro b blk entry hblk hent j sr hsr
    have hAtFlat : σ.flatRows[σ.blockOffset b + j]? = some sr :=
      flatten_getElem?_of_block_local hblk hsr
    have hInside : σ.blockOffset b + j < σ.rowCount := (List.getElem?_eq_some_iff.mp hAtFlat).1
    have hMemFlat : sr ∈ σ.flatRows := List.mem_of_getElem? hAtFlat
    have hAgreeFinal : sr.IdentityAgrees ownFn depsFinal (σ.blockOffset b + j) entry.decl := by
      have h := hIdBlocks b blk entry hblk hent j sr hsr
      simpa only [Model.ASection.blockOffset, Nat.zero_add, σ] using h
    have hRowEq : sr.inst ownFn depsFinal (σ.blockOffset b + j) =
        sr.inst ownFn (Model.depRowOf k σ) (σ.blockOffset b + j) := by
      have h1 := Model.ASection.inst_getElem? σ ownFn depsFinal (σ.blockOffset b + j) hInside
      have h2 := Model.ASection.inst_getElem? σ ownFn (Model.depRowOf k σ) (σ.blockOffset b + j) hInside
      have hEqInst : σ.inst ownFn depsFinal = σ.inst ownFn (Model.depRowOf k σ) :=
        hInstFinal.symm.trans hInstDep
      have hGet : (σ.inst ownFn depsFinal)[σ.blockOffset b + j]? =
          (σ.inst ownFn (Model.depRowOf k σ))[σ.blockOffset b + j]? :=
        congrArg (·[σ.blockOffset b + j]?) hEqInst
      rw [h1, h2] at hGet
      have hSrEq : σ.flatRows[σ.blockOffset b + j]'hInside = sr :=
        Option.some.inj ((List.getElem?_eq_getElem hInside).symm.trans hAtFlat)
      simpa only [hSrEq] using Option.some.inj hGet
    exact hAgreeFinal.congr hRowEq fun dr hdr =>
      (hAllocBridge dr (hFlatRefs dr (List.mem_flatMap.mpr ⟨sr, hMemFlat, List.mem_append_right _ hdr⟩))).2
  -- Assemble all 9 conclusions!
  have hSectionOf : Model.SectionOf k M σ :=
    ⟨hRefsInstalled, hRefsInBounds, hInstDep, hSBlksLens, hndOwnRows,
     hFixedPres, hRecSufPres, hRecParPres, hIdAgree⟩
  have hBlake3 : blake3 (Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val) = Leap.Statement.MultiProcess.digestOfArray sec.hash := by
    have h := hhash sec.bytes.deref sec.hash hHashCall
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using h.symm
  have hNoCopyAll : ∀ e ∈ k.entries, e.owner = some M.index →
      ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name := by
    intro e he hown
    exact hNoCopyOwn e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hown⟩)
  have hAddrsLen : addrs.val.length = rows.declarations.val.length := by
    obtain ⟨added, hAddEq, hOrder⟩ := hBlkWrites.address_order
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hAddEq
    rw [hAddEq, hOrder.length_eq, ← hRowOrder0]
  have hDeclsLt : ∀ h ∈ rows.declarations.val, h.val < arenaLen s.env.names := by
    intro h hh
    obtain ⟨r, _, hden⟩ := List.Forall₂.mem_left hOwnForall hh
    exact denotesName_lt_arenaLen hrep.packed hden
  have hNamesLt : ∀ h ∈ rows.names.val, h.val < arenaLen s.env.names := by
    intro h hh
    rw [congrArg (·.names.val) hRowsEq] at hh
    obtain ⟨nm, _, hden⟩ := List.Forall₂.mem_left hNamesDen hh
    exact denotesName_lt_arenaLen hrep.packed hden
  have hLevelsLt : ∀ h ∈ rows.levels.val, h.val < arenaLen s.t.u.levels := by
    intro h hh
    rw [congrArg (·.levels.val) hRowsEq] at hh
    obtain ⟨u, _, hden⟩ := List.Forall₂.mem_left hLevelsDen hh
    exact denotesLevel_lt_arenaLen hrep.packed hden
  have hInitLC : LevelParamsClosed initial := by
    intro i h poly hl _ _
    rw [(encoder_initial_full hInitNew).2.2.2.2.2.1] at hl
    cases hl
  have hRowsParamLen : rows.level_parameters.val.length = rows.levels.val.length := by
    rw [congrArg (·.level_parameters.val) hRowsEq, congrArg (·.levels.val) hRowsEq]
    exact hFinalOK.levelIdsOK.1
  have hRowsParamClosed : ∀ (i : Nat) (h : U32) (poly : Bool),
      rows.levels.val[i]? = some h →
      rows.level_parameters.val[i]? = some poly →
      poly = false → Layered.Terms.LevelClosedA (arenaCell s.t.u.levels) h := by
    intro i h poly hl hp hf
    rw [congrArg (·.levels.val) hRowsEq] at hl
    rw [congrArg (·.level_parameters.val) hRowsEq] at hp
    simpa only [hFinalInS] using hFinalLC hInitLC i h poly hl hp hf
  have hNoFixedReloc : ∀ (actual disp : U32) (nm : Model.Name),
      actual ∈ rows.declarations.val →
      lookupModU32 s.views.copy_of actual = .ok (some disp) →
      DenotesName s disp nm →
      nm ∈ fixedSupportNames →
      actual = disp := by
    intro actual disp nm hmem hco hdn hfs
    obtain ⟨disp', hdisp', hrel'⟩ := blockWrites_relocation_ok hBlkWrites actual (hRowOrder0 ▸ hmem)
    obtain ⟨o, ho, hgetD⟩ := committed_display_name_eq hdisp'
    have hoEq : o = some disp := Result.ok_injective (ho.symm.trans hco)
    subst hoEq
    have hdispEq : disp' = disp := hgetD.symm
    subst hdispEq
    exact import_check_relocation_sim hrep.packed hdn hrel' (fixedSupportNames_subset_fixedNames nm hfs)
  exact ⟨σ, hSectionOf, hEncodes, hBlake3, hNoCopyAll, hOwnForall, hAddrsLen, hDeclsLt, hNamesLt,
    hLevelsLt, hRowsParamLen, hRowsParamClosed, hNoFixedReloc⟩

/-- Writer helper W5 (`parse.artifact.encode`): assembles `manifest_write_encodes`,
`encoder_tables_self_only`, `write_block_encodes`, and `encoder_terms_self_only` into a
writer-shaped `ASection` satisfying `SectionOf k M σ`, `Encodes σ bytes`, and `blake3 bytes = h`.
Invoked by `commit_hashed_artifact` on the post-inner-commit state (`k.view = none`) with the
`imports` and `blocks` captured before committing the inner module checkpoint. -/
theorem artifact_encode_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)} {hasher : H}
    {sec : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    (hrep : RepMPrePublish s k M g ctr) (hinv : PrePublishInv k M) (hquot : QuotEqNameM6 k)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (hnat : k.nativeNameOf M.index = some M.name ∧ k.artifactOf M.index = none)
    (hview : k.view = none)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ (idx32 : U32) (mArt : Model.Installed),
            UInt32.ofNat idx32.val = imp.1 ∧
            lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
            k.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            Leap.Statement.MultiProcess.digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            Leap.Statement.MultiProcess.digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hblks : List.Forall₂
      (fun blk e => List.Forall₂ (fun h r => DenotesName s h r.name) blk.val e.wireRows)
      blocks.val (k.entries.filter (·.owner == some M.index)))
    (hrecSuf : RecDisplaySuffixAt s g.rows (blocks.val.flatMap (·.val)))
    (hboot : rawProv ≠ .StockBootstrap →
      ∀ blk ∈ blocks.val, ∀ h ∈ blk.val, ∀ d, g.rows h = some d → NotBootstrapInductiveDecl d)
    (hhash : ∀ bs h, inst.hash hasher bs = .ok h →
      Leap.Statement.MultiProcess.digestOfArray h = blake3 (Leap.Statement.MultiProcess.bytesOfU8List bs.val))
    (hcall : parse.artifact.encode inst s rawMod rawProv imports blocks hasher =
      .ok (.Ok (sec, rows, addrs))) :
    ∃ σ : Model.ASection,
      Model.SectionOf k M σ ∧
      Model.Encodes σ (Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val) ∧
      blake3 (Leap.Statement.MultiProcess.bytesOfU8List sec.bytes.val) = Leap.Statement.MultiProcess.digestOfArray sec.hash ∧
      (∀ e ∈ k.entries, e.owner = some M.index →
        ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      List.Forall₂ (fun h r => DenotesName s h r.name) rows.declarations.val
        ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)) ∧
      addrs.val.length = rows.declarations.val.length ∧
      (∀ h ∈ rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ rows.levels.val, h.val < arenaLen s.t.u.levels) := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _⟩ :=
    artifact_encode_sim_strong hrep hinv hquot hidx hname hnat hview himps hblks hrecSuf hboot hhash hcall
  exact ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Layered.Stateful
end ModuleEncodeSection
