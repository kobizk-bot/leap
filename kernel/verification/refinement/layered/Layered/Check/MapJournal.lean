import Layered.Check.MapSpec

/-!
# Map Transactions (`storage.rs:482-548`)

A `storage::Map` inside a transaction records, for every write to its local overlay, the key, the
overlay's previous value and whether the key was a tombstone. Rolling back replays these records
newest first. Each record restores exactly its key, so replaying the records written since a
checkpoint brings back the overlay and the tombstones of that checkpoint; the flat base is never
written, so every lookup is the checkpoint's again. `Journaled` states this for every open
checkpoint of a map at once, and `begin`, `insert`, `commit` and `rollback` keep it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint

namespace Layered.Check

variable {K V : Type} [DecidableEq K] {P : storage.PageRecord (K × V)}

/-! ### Overlay states -/

/-- The value a finite map holds at a key. -/
def fmLook (m : FiniteMap K V) (k : K) : Option V :=
  (m.entries.find? (fun p => decide (p.1 = k))).map Prod.snd

theorem fmLook_erase (m : FiniteMap K V) (k : K) : fmLook (m.erase k) = Function.update (fmLook m) k none := by
  funext q
  by_cases hq : q = k
  · subst hq
    simp only [fmLook, FiniteMap.erase, Function.update_self]
    rw [List.find?_filter]
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro p _
      simp only [decide_eq_true_eq, ne_eq, not_and]
      intro h; exact h
  · rw [Function.update_of_ne hq]
    simp only [fmLook, FiniteMap.erase]
    rw [List.find?_filter]
    congr 2
    funext p
    by_cases hp : p.1 = q
    · simp [hp, hq]
    · simp [hp]

theorem fmLook_put (m : FiniteMap K V) (k : K) (v : V) :
    fmLook (m.put k v) = Function.update (fmLook m) k (some v) := by
  funext q
  simp only [fmLook, FiniteMap.put, List.find?_cons]
  by_cases hq : q = k
  · subst hq; simp
  · have hkq : ¬ k = q := fun e => hq e.symm
    simp only [hkq, decide_false, Function.update_of_ne hq]
    have := congrFun (fmLook_erase m k) q
    simp only [fmLook, Function.update_of_ne hq] at this
    exact this

/-- The overlay of a map and its tombstones, as lookups. -/
abbrev OverlayState (K V : Type) := (K → Option V) × (K → Bool)

/-- The membership of a hash set. -/
def setMem {S A : Type} (st : std.collections.hash.set.HashSet K S A) (k : K) : Bool :=
  (fmLook st.map.contents k).isSome

/-- The overlay state of a map. -/
def overlay (m : storage.Map K V) : OverlayState K V := (fmLook m.«local».contents, setMem m.removed)

/-- Undoing one record restores its key's overlay value and tombstone. -/
def undoOne (σ : OverlayState K V) (e : K × Option V × Bool) : OverlayState K V :=
  (Function.update σ.1 e.1 e.2.1, Function.update σ.2 e.1 e.2.2)

/-- Undoing records newest first. -/
def replay (es : List (K × Option V × Bool)) (σ : OverlayState K V) : OverlayState K V :=
  es.foldr (fun e σ => undoOne σ e) σ

theorem find_eq_fmLook (m : FiniteMap K V) (q : K) :
    m.entries.find? (fun p => decide (p.1 = q)) = (fmLook m q).map (fun v => (q, v)) := by
  unfold fmLook
  cases h : m.entries.find? (fun p => decide (p.1 = q)) with
  | none => rfl
  | some p =>
    have hp : p.1 = q := by simpa using List.find?_some h
    simp [← hp]

theorem replay_append (l₁ l₂ : List (K × Option V × Bool)) (σ : OverlayState K V) :
    replay (l₁ ++ l₂) σ = replay l₁ (replay l₂ σ) := List.foldr_append

/-! ### Hash maps and hash sets -/

section
variable {S A Hs : Type} (build : core.hash.BuildHasher S Hs) (E : core.cmp.Eq K) (H : core.hash.Hash K)

theorem hm_insert (hE : LawfulEq E) {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {v : V}
    {old : Option V} (h : std.collections.hash.map.HashMap.insert E H build m k v = Result.ok (old, m')) :
    fmLook m'.contents = Function.update (fmLook m.contents) k (some v) ∧ old = fmLook m.contents k := by
  refine ⟨by rw [hashmap_insert build E H hE h, fmLook_put], ?_⟩
  unfold std.collections.hash.map.HashMap.insert at h
  rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at h
  simp only [bind_ok] at h
  obtain ⟨m1, -, h⟩ := bind_eq_ok h
  rw [← (Prod.mk.inj (Result.ok_injective h)).1]
  rfl

theorem hm_remove (hE : LawfulEq E) {m m' : std.collections.hash.map.HashMap K V S A} {k : K}
    {old : Option V}
    (h : std.collections.hash.map.HashMap.remove E H build (core.borrow.Borrow.Blanket K) H E m k = Result.ok (old, m')) :
    fmLook m'.contents = Function.update (fmLook m.contents) k none ∧ old = fmLook m.contents k := by
  unfold std.collections.hash.map.HashMap.remove at h
  rw [search_find (B := core.borrow.Borrow.Blanket K) (f := id) (fun _ => rfl) hE] at h
  simp only [bind_ok] at h
  split at h
  · rename_i hnone
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hn : List.find? (fun p => decide (p.1 = k)) m.contents.entries = none := by simpa using hnone
    refine ⟨funext fun q => ?_, by simp only [fmLook, hn, Option.map_none]⟩
    by_cases hq : q = k
    · subst hq; simp only [fmLook, hn, Option.map_none, Function.update_self]
    · rw [Function.update_of_ne hq]
  · rename_i k' v' hfound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hf' : List.find? (fun p => decide (p.1 = k)) m.contents.entries = some (k', v') := by simpa using hfound
    have hk' : k' = k := by simpa using List.find?_some hf'
    subst hk'
    exact ⟨fmLook_erase _ _, by simp only [fmLook, hf', Option.map_some]⟩

theorem hs_insert (hE : LawfulEq E) {st st' : std.collections.hash.set.HashSet K S A} {k : K} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert E H build st k = Result.ok (b, st')) :
    setMem st' = Function.update (setMem st) k true := by
  unfold std.collections.hash.set.HashSet.insert at h
  obtain ⟨⟨old, m1⟩, hm1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  funext q
  simp only [setMem, (hm_insert build E H hE hm1).1]
  by_cases hq : q = k
  · subst hq; simp
  · simp [Function.update_of_ne hq, setMem]

theorem hs_remove (hE : LawfulEq E) {st st' : std.collections.hash.set.HashSet K S A} {k : K} {b : Bool}
    (h : std.collections.hash.set.HashSet.remove E H build (core.borrow.Borrow.Blanket K) H E st k = Result.ok (b, st')) :
    setMem st' = Function.update (setMem st) k false ∧ b = setMem st k := by
  unfold std.collections.hash.set.HashSet.remove at h
  obtain ⟨⟨old, m1⟩, hm1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨h1, h2⟩ := hm_remove build E H hE hm1
  refine ⟨funext fun q => ?_, by simp [setMem, h2]⟩
  simp only [setMem, h1]
  by_cases hq : q = k
  · subst hq; simp
  · simp [Function.update_of_ne hq, setMem]

end

/-! ### The map operations -/

section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (SH : storage.StableHash K) (C : core.clone.Clone K)

/-- Rust key equality and cloning that agree with Lean's. -/
def LawfulKey : Prop := LawfulEq E ∧ ∀ k : K, C.clone k = Result.ok k

theorem vec_pop_last {α : Type} {v v' : alloc.vec.Vec α} {o : Option α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v')) :
    v'.val = v.val.dropLast ∧ o = v.val.getLast? := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨ho, hv'⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨by rw [← hv']; simp [List.dropLast_eq_take], ho.symm⟩

/-- `Map::rollback`'s loop undoes the records past `start`, newest first. -/
theorem rollback_loop_spec (hK : LawfulKey E C) (start : Usize) :
    ∀ (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
      (hs : std.collections.hash.set.HashSet K rustc_hash.FxBuildHasher alloc.alloc.Global)
      (mu : storage.MapUndo K V) out,
      storage.Map.rollback_loop H E C hm hs mu start = Result.ok out → start.val ≤ mu.entries.val.length →
      (fmLook out.1.contents, setMem out.2.1) = replay (mu.entries.val.drop start.val) (fmLook hm.contents, setMem hs) ∧
        out.2.2.entries.val = mu.entries.val.take start.val ∧ out.2.2.len = mu.len ∧
        out.2.2.checkpoints = mu.checkpoints := by
  partial_induct storage.Map.rollback_loop
  intro loop ih hm hs mu out h hle
  dsimp only at h
  split at h
  · rename_i hgt
    have hgt' : start.val < mu.entries.val.length := by simpa [alloc.vec.Vec.len] using hgt
    obtain ⟨⟨o, v⟩, hpop, h⟩ := bind_eq_ok h
    obtain ⟨hv, ho⟩ := vec_pop_last hpop
    have hne : mu.entries.val ≠ [] := by intro hn; rw [hn] at hgt'; simp at hgt'
    obtain ⟨⟨key, old, removed⟩, hlast⟩ : ∃ x, mu.entries.val.getLast? = some x :=
      Option.isSome_iff_exists.mp (by simp [hne])
    rw [hlast] at ho
    subst ho
    have hsplit : mu.entries.val = v.val ++ [(key, old, removed)] := by
      rw [hv]; exact (List.dropLast_append_getLast? _ hlast).symm
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    cases Result.ok_injective hx
    obtain ⟨hs1, hhs1, h⟩ := bind_eq_ok h
    have hset : setMem hs1 = Function.update (setMem hs) key removed := by
      cases removed with
      | true =>
        obtain ⟨t, ht, hhs1⟩ := bind_eq_ok hhs1
        rw [hK.2] at ht
        cases Result.ok_injective ht
        obtain ⟨⟨b, hs2⟩, hins, hhs1⟩ := bind_eq_ok hhs1
        cases Result.ok_injective hhs1
        exact hs_insert _ E H hK.1 hins
      | false =>
        obtain ⟨⟨b, hs2⟩, hrem, hhs1⟩ := bind_eq_ok hhs1
        cases Result.ok_injective hhs1
        exact (hs_remove _ E H hK.1 hrem).1
    obtain ⟨hm1, hhm1, h⟩ := bind_eq_ok h
    have hmap : fmLook hm1.contents = Function.update (fmLook hm.contents) key old := by
      cases old with
      | none =>
        obtain ⟨⟨o2, hm2⟩, hrem, hhm1⟩ := bind_eq_ok hhm1
        cases Result.ok_injective hhm1
        exact (hm_remove _ E H hK.1 hrem).1
      | some value =>
        obtain ⟨⟨o2, hm2⟩, hins, hhm1⟩ := bind_eq_ok hhm1
        cases Result.ok_injective hhm1
        exact (hm_insert _ E H hK.1 hins).1
    have hlev : start.val ≤ v.val.length := by
      have := congrArg List.length hsplit
      simp at this
      omega
    obtain ⟨h1, h2, h3, h4⟩ := ih hm1 hs1 { mu with entries := v } out h hlev
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1, hmap, hset, hsplit, List.drop_append_of_le_length hlev, replay_append]
      rfl
    · rw [h2, hsplit, List.take_append_of_le_length hlev]
  · rename_i hgt
    cases Result.ok_injective h
    have hle' : mu.entries.val.length ≤ start.val := by
      simp only [alloc.vec.Vec.len, gt_iff_lt, not_lt] at hgt
      exact hgt
    have heq : start.val = mu.entries.val.length := by omega
    refine ⟨?_, by rw [heq, List.take_length], rfl, rfl⟩
    rw [heq, List.drop_length]
    rfl

/-- `Map::begin` (`storage.rs:518-524`) opens a checkpoint at the current length and log. -/
theorem map_begin_spec {m m' : storage.Map K V} (h : storage.Map.begin H E SH m = Result.ok m') :
    overlay m' = overlay m ∧ m'.flat = m.flat ∧ m'.len = m.len ∧
      (m.undo = none → m'.undo = some ⟨m.len, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩) ∧
      ∀ u, m.undo = some u → ∃ cps, m'.undo = some { u with checkpoints := cps } ∧
        cps.val = u.checkpoints.val ++ [(m.len, alloc.vec.Vec.len u.entries)] := by
  unfold storage.Map.begin at h
  split at h
  · rename_i hu
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun u hu' => by rw [hu] at hu'; cases hu'⟩
  · rename_i u hu
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro hn
      rw [hu] at hn
      cases hn
    intro u' hu'
    rw [hu] at hu'
    cases hu'
    exact ⟨v, rfl, Leap.Refinement.Models.vec_push_val hv⟩

/-- `Map::insert` (`storage.rs:482-496`) inside a transaction writes the key to the overlay, clears its
tombstone and records the key's earlier overlay value and tombstone. -/
theorem map_insert_spec (hK : LawfulKey E C) {m m' : storage.Map K V} {k : K} {v : V} {u : storage.MapUndo K V}
    (hu : m.undo = some u) (h : storage.Map.insert H E SH C P m k v = Result.ok m') :
    overlay m' = (Function.update (overlay m).1 k (some v), Function.update (overlay m).2 k false) ∧
      m'.flat = m.flat ∧ ∃ es, m'.undo = some { u with entries := es } ∧
        es.val = u.entries.val ++ [(k, (overlay m).1 k, (overlay m).2 k)] := by
  unfold storage.Map.insert at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs' : s = .inl () := by
    split at hs
    · rw [hu] at hs
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hs
      exact (Result.ok_injective hs).symm
    · exact (Result.ok_injective hs).symm
  subst hs'
  simp only at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [hu] at ho
  simp only [core.option.Option.as_ref] at ho
  cases Result.ok_injective ho
  obtain ⟨uk, huk, h⟩ := bind_eq_ok h
  simp only [core.option.Option.map,
    storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once, hK.2, bind_tc_ok] at huk
  cases Result.ok_injective huk
  obtain ⟨⟨removed, hs1⟩, hrem, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, hm1⟩, hins, h⟩ := bind_eq_ok h
  obtain ⟨hr1, hr2⟩ := hs_remove _ E H hK.1 hrem
  obtain ⟨hl1, hl2⟩ := hm_insert _ E H hK.1 hins
  obtain ⟨⟨o1, back⟩, ho1, h⟩ := bind_eq_ok h
  rw [hu] at ho1
  simp only [core.option.Option.as_mut] at ho1
  cases Result.ok_injective ho1
  obtain ⟨⟨mu, ub⟩, hmu, h⟩ := bind_eq_ok h
  simp only [core.option.Option.unwrapMut0T0] at hmu
  cases Result.ok_injective hmu
  obtain ⟨es, hes, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨by simp only [overlay, hl1, hr1], rfl, es, rfl, ?_⟩
  rw [Leap.Refinement.Models.vec_push_val hes, hl2, hr2]
  rfl

/-- `Map::commit` (`storage.rs:525-530`) closes the innermost checkpoint, keeping the log for the
enclosing one. -/
theorem map_commit_spec {m m' : storage.Map K V} {u : storage.MapUndo K V} (hu : m.undo = some u)
    (h : storage.Map.commit H E SH m = Result.ok m') :
    overlay m' = overlay m ∧ m'.flat = m.flat ∧ m'.len = m.len ∧
      (u.checkpoints.val = [] → m'.undo = none) ∧
      (u.checkpoints.val ≠ [] → ∃ cps : alloc.vec.Vec (Usize × Usize), cps.val = u.checkpoints.val.dropLast ∧
        m'.undo = some { u with checkpoints := cps }) := by
  unfold storage.Map.commit at h
  obtain ⟨⟨o, back⟩, ho, h⟩ := bind_eq_ok h
  rw [hu] at ho
  simp only [core.option.Option.as_mut] at ho
  cases Result.ok_injective ho
  obtain ⟨⟨un, eb⟩, hun, h⟩ := bind_eq_ok h
  simp only [core.option.Option.expect0Mut1T0] at hun
  cases Result.ok_injective hun
  obtain ⟨⟨o1, v⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨hv, ho1⟩ := vec_pop_last hpop
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hn
    cases Result.ok_injective h
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun hne => ?_⟩
    simp only [core.option.Option.is_none, Option.isNone_iff_eq_none] at hn
    rw [hn, eq_comm, List.getLast?_eq_none_iff] at ho1
    exact absurd ho1 hne
  · rename_i hn
    cases Result.ok_injective h
    refine ⟨rfl, rfl, rfl, fun he => ?_, fun _ => ⟨v, hv, rfl⟩⟩
    simp only [core.option.Option.is_none, Option.isNone_iff_eq_none] at hn
    rw [he] at ho1
    exact absurd ho1 hn

/-- `Map::rollback` (`storage.rs:531-548`) undoes the innermost checkpoint's records and restores its
length, closing it. -/
theorem map_rollback_spec (hK : LawfulKey E C) {m m' : storage.Map K V} {u : storage.MapUndo K V}
    (hu : m.undo = some u) (h : storage.Map.rollback H E SH C m = Result.ok m')
    (hstart : ∀ lv, u.checkpoints.val.getLast? = some lv → lv.2.val ≤ u.entries.val.length) :
    let lv := u.checkpoints.val.getLast?.getD (u.len, 0#usize)
    overlay m' = replay (u.entries.val.drop lv.2.val) (overlay m) ∧ m'.flat = m.flat ∧ m'.len = lv.1 ∧
      (u.checkpoints.val = [] → m'.undo = none) ∧
      (u.checkpoints.val ≠ [] → ∃ es cps, m'.undo = some { u with entries := es, checkpoints := cps } ∧
        es.val = u.entries.val.take lv.2.val ∧ cps.val = u.checkpoints.val.dropLast) := by
  intro lv
  unfold storage.Map.rollback at h
  obtain ⟨⟨o, back⟩, ho, h⟩ := bind_eq_ok h
  rw [hu] at ho
  simp only [core.option.Option.as_mut] at ho
  cases Result.ok_injective ho
  obtain ⟨⟨un, eb⟩, hun, h⟩ := bind_eq_ok h
  simp only [core.option.Option.expect0Mut1T0] at hun
  cases Result.ok_injective hun
  obtain ⟨⟨cp, v⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨hv, hcp⟩ := vec_pop_last hpop
  obtain ⟨⟨len, start⟩, hls, h⟩ := bind_eq_ok h
  simp only [lift, core.option.Option.unwrap_or] at hls
  have hls' : (len, start) = lv := by
    rw [← Result.ok_injective hls, hcp]
    cases hc : u.checkpoints.val.getLast? with
    | none => simp only [lv, hc, Option.getD_none]
    | some x => simp only [lv, hc, Option.getD_some]
  obtain ⟨⟨hm, hs, mu⟩, hloop, h⟩ := bind_eq_ok h
  have hle : start.val ≤ u.entries.val.length := by
    have hlv : lv.2 = start := by rw [← hls']
    rw [← hlv]
    cases hc : u.checkpoints.val.getLast? with
    | none => simp [lv, hc]
    | some x => simp only [lv, hc, Option.getD_some]; exact hstart x hc
  obtain ⟨h1, h2, h3, h4⟩ := rollback_loop_spec H E C hK start _ _ _ _ hloop hle
  have hstart' : start = lv.2 := by rw [← hls']
  have hlen' : len = lv.1 := by rw [← hls']
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hn
    cases Result.ok_injective h
    simp only [core.option.Option.is_none, Option.isNone_iff_eq_none] at hn
    refine ⟨by rw [← hstart']; exact h1, rfl, hlen', fun _ => rfl, fun hne => ?_⟩
    rw [hn, eq_comm, List.getLast?_eq_none_iff] at hcp
    exact absurd hcp hne
  · rename_i hn
    cases Result.ok_injective h
    simp only [core.option.Option.is_none, Option.isNone_iff_eq_none] at hn
    refine ⟨by rw [← hstart']; exact h1, rfl, hlen', fun he => ?_, fun _ => ⟨mu.entries, v, ?_, by rw [h2, hstart'],
      by rw [hv]⟩⟩
    · rw [he] at hcp
      exact absurd hcp hn
    · change some mu = some _
      congr 1
      cases mu
      simp only at h3 h4
      subst h3 h4
      rfl

omit [DecidableEq K] in
/-- `Map::insert` outside a transaction leaves it outside one, and never writes the flat base. -/
theorem map_insert_undo_none {m m' : storage.Map K V} {k : K} {v : V} (hu : m.undo = none)
    (h : storage.Map.insert H E SH C P m k v = Result.ok m') : m'.undo = none ∧ m'.flat = m.flat := by
  unfold storage.Map.insert at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr m1 =>
    cases Result.ok_injective h
    split at hs
    · rw [hu] at hs
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hs
      obtain ⟨⟨_, hm⟩, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact ⟨rfl, rfl⟩
    · cases Result.ok_injective hs
  | inl _ =>
    simp only at h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    rw [hu] at ho
    simp only [core.option.Option.as_ref] at ho
    cases Result.ok_injective ho
    obtain ⟨uk, huk, h⟩ := bind_eq_ok h
    simp only [core.option.Option.map] at huk
    cases Result.ok_injective huk
    obtain ⟨⟨removed, hs1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨old, hm1⟩, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨hu, rfl⟩

end

/-! ### The journal invariant -/

/-- What a checkpoint of a map restores: its overlay state and its length. -/
abbrev MapSnap (K V : Type) := OverlayState K V × Usize

/-- The checkpoint state of a map. -/
def mapSnap (m : storage.Map K V) : MapSnap K V := (overlay m, m.len)

/-- The checkpoints of a map's transactions, outermost first: their lengths and log positions. -/
def levels (u : storage.MapUndo K V) : List (Usize × Usize) := (u.len, 0#usize) :: u.checkpoints.val

/-- The open checkpoints of a map, outermost first, with the states they restore: none outside a
transaction; inside one, each checkpoint's log position is within the log and no earlier than the one
before, and undoing the records since it gives its overlay state. -/
def Journaled (m : storage.Map K V) (snaps : List (MapSnap K V)) : Prop :=
  match m.undo with
  | none => snaps = []
  | some u => (levels u).Pairwise (fun a b => a.2.val ≤ b.2.val) ∧
      List.Forall₂ (fun (lv : Usize × Usize) (s : MapSnap K V) =>
        lv.2.val ≤ u.entries.val.length ∧ (replay (u.entries.val.drop lv.2.val) (overlay m), lv.1) = s)
        (levels u) snaps

theorem journaled_none {m : storage.Map K V} {snaps : List (MapSnap K V)} (hu : m.undo = none) :
    Journaled m snaps ↔ snaps = [] := by
  simp only [Journaled, hu]

theorem journaled_some {m : storage.Map K V} {u : storage.MapUndo K V} {snaps : List (MapSnap K V)}
    (hu : m.undo = some u) :
    Journaled m snaps ↔ (levels u).Pairwise (fun a b => a.2.val ≤ b.2.val) ∧
      List.Forall₂ (fun (lv : Usize × Usize) (s : MapSnap K V) =>
        lv.2.val ≤ u.entries.val.length ∧ (replay (u.entries.val.drop lv.2.val) (overlay m), lv.1) = s)
        (levels u) snaps := by
  simp only [Journaled, hu]

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {b : β} :
    ∀ {bs : List β} {l : List α}, List.Forall₂ R l (bs ++ [b]) →
      ∃ l' a, l = l' ++ [a] ∧ List.Forall₂ R l' bs ∧ R a b
  | [], _, h => by
    cases h with
    | cons hab hn => cases hn; exact ⟨[], _, rfl, .nil, hab⟩
  | _ :: _, _, h => by
    cases h with
    | cons hab hs =>
      obtain ⟨l', a, rfl, h1, h2⟩ := forall₂_snoc hs
      exact ⟨_ :: l', a, rfl, .cons hab h1, h2⟩

theorem forall₂_snoc_intro {α β : Type} {R : α → β → Prop} {a : α} {b : β} (hab : R a b)
    {l : List α} {bs : List β} (h : List.Forall₂ R l bs) : List.Forall₂ R (l ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

theorem forall₂_left {α β : Type} {R : α → β → Prop} {P : α → Prop} (hR : ∀ a b, R a b → P a)
    {l : List α} {bs : List β} (h : List.Forall₂ R l bs) : ∀ a ∈ l, P a := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hR _ _ h
    · exact ih a ha

theorem forall₂_imp_left_mem {α β : Type} {R S : α → β → Prop} {l : List α} {bs : List β}
    (h : List.Forall₂ R l bs) (hS : ∀ a ∈ l, ∀ b, R a b → S a b) : List.Forall₂ S l bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (hS _ List.mem_cons_self _ h) (ih fun a ha => hS a (List.mem_cons_of_mem _ ha))

omit [DecidableEq K] in
theorem levels_snoc_nil {u : storage.MapUndo K V} {l' : List (Usize × Usize)} {a : Usize × Usize}
    (hla : levels u = l' ++ [a]) (hc : u.checkpoints.val = []) : l' = [] := by
  have := congrArg List.length hla
  simp only [levels, hc, List.length_cons, List.length_nil, List.length_append] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

omit [DecidableEq K] in
theorem levels_dropLast {u : storage.MapUndo K V} {l' : List (Usize × Usize)} {a : Usize × Usize}
    {cps : alloc.vec.Vec (Usize × Usize)} (hla : levels u = l' ++ [a]) (hc : u.checkpoints.val ≠ [])
    (hcps : cps.val = u.checkpoints.val.dropLast) : (u.len, 0#usize) :: cps.val = l' := by
  have := congrArg List.dropLast hla
  rw [List.dropLast_concat, levels, List.dropLast_cons_of_ne_nil hc] at this
  rw [hcps]
  exact this

theorem replay_undo_update (σ : OverlayState K V) (k : K) (v : Option V) (b : Bool) :
    replay [(k, σ.1 k, σ.2 k)] (Function.update σ.1 k v, Function.update σ.2 k b) = σ := by
  simp [replay, undoOne]

theorem drop_take_append {α : Type} (l : List α) {b a : Nat} (hba : b ≤ a) (ha : a ≤ l.length) :
    (l.take a).drop b ++ l.drop a = l.drop b := by
  conv_rhs => rw [← List.take_append_drop a l]
  rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]

section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (SH : storage.StableHash K) (C : core.clone.Clone K)

/-- `Map::begin` opens a checkpoint that restores the map's current state. -/
theorem journaled_begin {m m' : storage.Map K V} {snaps : List (MapSnap K V)} (hj : Journaled m snaps)
    (h : storage.Map.begin H E SH m = Result.ok m') :
    Journaled m' (snaps ++ [mapSnap m]) ∧ mapSnap m' = mapSnap m ∧ m'.flat = m.flat := by
  obtain ⟨ho, hf, hl, hnone, hsome⟩ := map_begin_spec H E SH h
  refine ⟨?_, by rw [mapSnap, mapSnap, ho, hl], hf⟩
  cases hu : m.undo with
  | none =>
    rw [journaled_none hu] at hj
    subst hj
    rw [journaled_some (hnone hu)]
    refine ⟨List.pairwise_singleton _ _, .cons ⟨Nat.le_refl _, ?_⟩ .nil⟩
    rw [ho]
    rfl
  | some u =>
    obtain ⟨hp, hF⟩ := (journaled_some hu).mp hj
    obtain ⟨cps, hu', hcps⟩ := hsome u hu
    have hlev : levels { u with checkpoints := cps } = levels u ++ [(m.len, alloc.vec.Vec.len u.entries)] := by
      simp only [levels, hcps, List.cons_append]
    have hlen : (alloc.vec.Vec.len u.entries).val = u.entries.val.length := by simp [alloc.vec.Vec.len]
    have hmem := forall₂_left (fun _ _ hr => hr.1) hF
    rw [journaled_some hu', hlev, ho]
    refine ⟨List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
      forall₂_snoc_intro ⟨Nat.le_of_eq hlen, ?_⟩ hF⟩
    · rw [List.mem_singleton] at hb
      subst hb
      rw [hlen]
      exact hmem a ha
    · rw [hlen, List.drop_length]
      rfl

/-- `Map::insert` keeps the states the open checkpoints restore. -/
theorem journaled_insert (hK : LawfulKey E C) {m m' : storage.Map K V} {k : K} {v : V}
    {snaps : List (MapSnap K V)} (hj : Journaled m snaps) (h : storage.Map.insert H E SH C P m k v = Result.ok m') :
    Journaled m' snaps ∧ m'.flat = m.flat := by
  cases hu : m.undo with
  | none =>
    obtain ⟨hu', hf⟩ := map_insert_undo_none H E SH C hu h
    exact ⟨(journaled_none hu').mpr ((journaled_none hu).mp hj), hf⟩
  | some u =>
    obtain ⟨ho, hf, es, hu', hes⟩ := map_insert_spec H E SH C hK hu h
    obtain ⟨hp, hF⟩ := (journaled_some hu).mp hj
    refine ⟨(journaled_some hu').mpr ⟨hp, hF.imp fun lv s hr => ⟨?_, ?_⟩⟩, hf⟩
    · change lv.2.val ≤ es.val.length
      rw [hes, List.length_append]
      exact Nat.le_add_right_of_le hr.1
    · change (replay (es.val.drop lv.2.val) (overlay m'), lv.1) = s
      rw [← hr.2, hes, List.drop_append_of_le_length hr.1, replay_append, ho, replay_undo_update]

/-- `Map::commit` closes the innermost checkpoint and keeps the map's state. -/
theorem journaled_commit {m m' : storage.Map K V} {snaps : List (MapSnap K V)} {s : MapSnap K V}
    (hj : Journaled m (snaps ++ [s])) (h : storage.Map.commit H E SH m = Result.ok m') :
    Journaled m' snaps ∧ mapSnap m' = mapSnap m ∧ m'.flat = m.flat := by
  cases hu : m.undo with
  | none => simp [journaled_none hu] at hj
  | some u =>
    obtain ⟨ho, hf, hl, hnone, hsome⟩ := map_commit_spec H E SH hu h
    refine ⟨?_, by rw [mapSnap, mapSnap, ho, hl], hf⟩
    obtain ⟨hp, hF⟩ := (journaled_some hu).mp hj
    obtain ⟨l', a, hla, hF', -⟩ := forall₂_snoc hF
    by_cases hc : u.checkpoints.val = []
    · rw [journaled_none (hnone hc)]
      cases levels_snoc_nil hla hc
      cases hF'
      rfl
    · obtain ⟨cps, hcps, hu'⟩ := hsome hc
      have hl' : levels { u with checkpoints := cps } = l' := levels_dropLast (u := u) hla hc hcps
      rw [hla] at hp
      rw [journaled_some hu', hl', ho]
      exact ⟨(List.pairwise_append.mp hp).1, hF'⟩

/-- `Map::rollback` restores the state of the innermost checkpoint and closes it. -/
theorem journaled_rollback (hK : LawfulKey E C) {m m' : storage.Map K V} {snaps : List (MapSnap K V)}
    {s : MapSnap K V} (hj : Journaled m (snaps ++ [s])) (h : storage.Map.rollback H E SH C m = Result.ok m') :
    Journaled m' snaps ∧ mapSnap m' = s ∧ m'.flat = m.flat := by
  cases hu : m.undo with
  | none => simp [journaled_none hu] at hj
  | some u =>
    obtain ⟨hp, hF⟩ := (journaled_some hu).mp hj
    have hmem := forall₂_left (fun _ _ hr => hr.1) hF
    obtain ⟨h1, h2, h3, hnone, hsome⟩ := map_rollback_spec H E SH C hK hu h
      (fun lv hlv => hmem lv (List.mem_cons_of_mem _ (List.mem_of_getLast? hlv)))
    obtain ⟨l', a, hla, hF', hra⟩ := forall₂_snoc hF
    have hlv : u.checkpoints.val.getLast?.getD (u.len, 0#usize) = a := by
      simpa [levels, List.getLast?_cons] using congrArg List.getLast? hla
    rw [hlv] at h1 h3 hsome
    refine ⟨?_, by rw [← hra.2, mapSnap, h1, h3], h2⟩
    by_cases hc : u.checkpoints.val = []
    · rw [journaled_none (hnone hc)]
      cases levels_snoc_nil hla hc
      cases hF'
      rfl
    · obtain ⟨es, cps, hu', hes, hcps⟩ := hsome hc
      have hl' : levels { u with entries := es, checkpoints := cps } = l' := levels_dropLast (u := u) hla hc hcps
      rw [hla] at hp
      obtain ⟨hp', -, hlast⟩ := List.pairwise_append.mp hp
      rw [journaled_some hu', hl']
      refine ⟨hp', forall₂_imp_left_mem hF' fun b hb s' hr => ⟨?_, ?_⟩⟩
      · have := hlast b hb a (List.mem_singleton_self a)
        change b.2.val ≤ es.val.length
        rw [hes, List.length_take]
        omega
      · have := hlast b hb a (List.mem_singleton_self a)
        change (replay (es.val.drop b.2.val) (overlay m'), b.1) = s'
        rw [← hr.2, hes, h1, ← replay_append, drop_take_append _ this hra.1]

/-- Lookups in two maps with the same flat base and overlay state agree. -/
theorem map_get_snap (H1 : core.hash.Hash K) (E1 : core.cmp.Eq K) (S1 : storage.StableHash K)
    {B : core.borrow.Borrow K K} (hB : ∀ x, B.borrow x = Result.ok x) (hE1 : LawfulEq E1) {m m' : storage.Map K V}
    (ho : overlay m' = overlay m) (hf : m'.flat = m.flat) (q : K) :
    storage.Map.get H E SH H1 E1 S1 B P m' q = storage.Map.get H E SH H1 E1 S1 B P m q := by
  have hl : fmLook m'.«local».contents = fmLook m.«local».contents := congrArg Prod.fst ho
  have hs : setMem m'.removed = setMem m.removed := congrArg Prod.snd ho
  refine map_get_congr H E SH H1 E1 S1 P (f := fun x => x) hB hE1 q ?_ ?_ hf
  · rw [find_eq_fmLook, find_eq_fmLook, hl]
  · rw [find_eq_fmLook, find_eq_fmLook]
    have := congrFun hs q
    simp only [setMem] at this
    rcases h1 : fmLook m'.removed.map.contents q with _ | ⟨⟨⟩⟩ <;>
      rcases h2 : fmLook m.removed.map.contents q with _ | ⟨⟨⟩⟩ <;> simp_all

end


section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (SH : storage.StableHash K) (C : core.clone.Clone K)

/-- `Map::entry` keeps the states of the open checkpoints: an occupied entry and an untouched vacant one
write nothing, and filling a vacant entry inside a transaction is a `Map::insert`. -/
theorem map_entry_journaled (CV : core.clone.Clone V) (hK : LawfulKey E C) {m : storage.Map K V} {k : K}
    {e : storage.Entry K V} {back : storage.Entry K V → storage.Map K V} {snaps : List (MapSnap K V)}
    (hj : Journaled m snaps) (he : storage.Map.entry H E SH C CV P m k = Result.ok (e, back)) :
    (∀ t e', e = .Occupied t → Journaled (back e') snaps ∧ (back e').flat = m.flat) ∧
    (∀ ve kk ve1 wkb, e = .Vacant ve →
      storage.VacantEntry.with_key H E SH C ve = Result.ok ((kk, ve1), wkb) →
      (Journaled (back (.Vacant (wkb ve1))) snaps ∧ (back (.Vacant (wkb ve1))).flat = m.flat) ∧
      ∀ v ve2, storage.VacantEntry.insert H E SH C P ve1 v = Result.ok ve2 →
        Journaled (back (.Vacant (wkb ve2))) snaps ∧ (back (.Vacant (wkb ve2))).flat = m.flat) := by
  have hlocal : storage.Map.local_entry H E SH C CV P m k = ok (e, back) → m.undo = none →
      ∀ e', Journaled (back e') snaps ∧ (back e').flat = m.flat := by
    intro hl hu e'
    have hs : snaps = [] := (journaled_none hu).mp hj
    subst hs
    unfold storage.Map.local_entry at hl
    obtain ⟨⟨he0, eb⟩, -, hl⟩ := bind_eq_ok hl
    cases he0 with
    | Occupied oe =>
      obtain ⟨t, -, hl⟩ := bind_eq_ok hl
      obtain ⟨t1, -, hl⟩ := bind_eq_ok hl
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
      exact ⟨(journaled_none (m := { m with «local» := eb (.Occupied oe) }) hu).mpr rfl, rfl⟩
    | Vacant ve =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
      refine ⟨(journaled_none ?_).mpr rfl, rfl⟩
      exact hu
  have hoverlay : storage.Map.overlay_entry H E SH C CV P m k = ok (e, back) →
      (∀ t e', e = .Occupied t → Journaled (back e') snaps ∧ (back e').flat = m.flat) ∧
      (∀ ve kk ve1 wkb, e = .Vacant ve →
        storage.VacantEntry.with_key H E SH C ve = ok ((kk, ve1), wkb) →
        (Journaled (back (.Vacant (wkb ve1))) snaps ∧ (back (.Vacant (wkb ve1))).flat = m.flat) ∧
        ∀ v ve2, storage.VacantEntry.insert H E SH C P ve1 v = ok ve2 →
          Journaled (back (.Vacant (wkb ve2))) snaps ∧ (back (.Vacant (wkb ve2))).flat = m.flat) := by
    intro ho
    unfold storage.Map.overlay_entry at ho
    obtain ⟨o, -, ho⟩ := bind_eq_ok ho
    cases o with
    | some x =>
      obtain ⟨t, -, ho⟩ := bind_eq_ok ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ho)
      exact ⟨fun _ _ _ => ⟨hj, rfl⟩, fun _ _ _ _ hv => by cases hv⟩
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ho)
      refine ⟨fun t e' ht => (by cases ht), fun ve kk ve1 wkb hv hwk => ?_⟩
      cases hv
      unfold storage.VacantEntry.with_key at hwk
      obtain ⟨t, ht, hwk⟩ := bind_eq_ok hwk
      rw [hK.2] at ht
      cases Result.ok_injective ht
      obtain ⟨hk1, rfl⟩ := Prod.mk.inj (Result.ok_injective hwk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk1
      refine ⟨⟨hj, rfl⟩, fun v ve2 hins => ?_⟩
      unfold storage.VacantEntry.insert at hins
      obtain ⟨m1, hm1, hins⟩ := bind_eq_ok hins
      cases Result.ok_injective hins
      exact journaled_insert H E SH C hK hj hm1
  unfold storage.Map.entry at he
  by_cases hfn : m.flat = none
  · by_cases hun : m.undo = none
    · simp only [hfn, hun, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at he
      have := hlocal he hun
      exact ⟨fun _ e' _ => this e', fun _ _ _ _ _ _ => ⟨this _, fun _ _ _ => this _⟩⟩
    · have hu' : m.undo.isNone = false := by
        cases hu : m.undo with
        | none => exact absurd hu hun
        | some _ => rfl
      simp only [core.option.Option.is_none, hfn, hu', Option.isNone_none, Bool.false_eq_true, ↓reduceIte] at he
      exact hoverlay he
  · have hf' : m.flat.isNone = false := by
      cases hf : m.flat with
      | none => exact absurd hf hfn
      | some _ => rfl
    simp only [core.option.Option.is_none, hf', Bool.false_eq_true, ↓reduceIte] at he
    exact hoverlay he

end


theorem replay_undo_restore (σ : OverlayState K V) (k : K) (v : Option V) (b : Bool) {o : Option V} {t : Bool}
    (ho : o = σ.1 k) (ht : t = σ.2 k) :
    replay [(k, o, t)] (Function.update σ.1 k v, Function.update σ.2 k b) = σ := by
  subst ho ht
  exact replay_undo_update σ k v b

section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (SH : storage.StableHash K) (C : core.clone.Clone K)

/-- `Map::remove` (`storage.rs:497-517`) keeps the states the open checkpoints restore: inside a
transaction it records the key's earlier overlay value and tombstone. -/
theorem journaled_remove (hK : LawfulKey E C) {m m' : storage.Map K V} {k : K} {b : Bool}
    {snaps : List (MapSnap K V)} (hj : Journaled m snaps) (h : storage.Map.remove H E SH C P m k = Result.ok (b, m')) :
    Journaled m' snaps ∧ m'.flat = m.flat := by
  unfold storage.Map.remove at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    by_cases hf : m.flat = none
    · by_cases hu : m.undo = none
      · simp only [core.option.Option.is_none, hf, hu, Option.isNone_none, ↓reduceIte] at hs
        obtain ⟨⟨o, hm⟩, -, hs1⟩ := bind_eq_ok hs
        cases Result.ok_injective hs1
        cases Result.ok_injective h
        exact ⟨(journaled_none (by rfl)).mpr ((journaled_none hu).mp hj), hf.symm⟩
      · have hu' : m.undo.isNone = false := by
          cases hx : m.undo with
          | none => exact absurd hx hu
          | some _ => rfl
        simp only [core.option.Option.is_none, hf, hu', Option.isNone_none, Bool.false_eq_true, ↓reduceIte] at hs
        cases Result.ok_injective hs
    · have hf' : m.flat.isNone = false := by
        cases hx : m.flat with
        | none => exact absurd hx hf
        | some _ => rfl
      simp only [core.option.Option.is_none, hf', Bool.false_eq_true, ↓reduceIte] at hs
      cases Result.ok_injective hs
  | inl _ =>
    simp only at h
    obtain ⟨b1, -, h1⟩ := bind_eq_ok h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      cases Result.ok_injective h1
      exact ⟨hj, rfl⟩
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨rem, hrem, h2⟩ := bind_eq_ok h1
      obtain ⟨o, -, h3⟩ := bind_eq_ok h2
      obtain ⟨hs1, hhs1, h4⟩ := bind_eq_ok h3
      have hset : ∃ bb, setMem hs1 = Function.update (setMem m.removed) k bb := by
        split at hhs1
        · obtain ⟨t, ht, hh⟩ := bind_eq_ok hhs1
          rw [hK.2] at ht
          cases Result.ok_injective ht
          obtain ⟨⟨_, hs2⟩, hins, hh2⟩ := bind_eq_ok hh
          cases Result.ok_injective hh2
          exact ⟨true, hs_insert _ E H hK.1 hins⟩
        · cases Result.ok_injective hhs1
          exact ⟨setMem m.removed k, (Function.update_eq_self _ _).symm⟩
      have hremv : rem = setMem m.removed k := by
        rw [hashset_contains _ E H (B := core.borrow.Borrow.Blanket K) (f := id) (fun _ => rfl) H hK.1] at hrem
        cases Result.ok_injective hrem
        simp [setMem, fmLook]
      obtain ⟨⟨old, hm1⟩, hrm, h5⟩ := bind_eq_ok h4
      obtain ⟨hl1, hl2⟩ := hm_remove _ E H hK.1 hrm
      obtain ⟨i, -, h6⟩ := bind_eq_ok h5
      obtain ⟨bb, hbb⟩ := hset
      cases hu : m.undo with
      | none =>
        rw [hu] at h6
        cases Result.ok_injective h6
        exact ⟨(journaled_none (by rfl)).mpr ((journaled_none hu).mp hj), rfl⟩
      | some u =>
        rw [hu] at h6
        obtain ⟨t, ht, h7⟩ := bind_eq_ok h6
        rw [hK.2] at ht
        cases Result.ok_injective ht
        obtain ⟨v, hv, h8⟩ := bind_eq_ok h7
        cases Result.ok_injective h8
        obtain ⟨hp, hF⟩ := (journaled_some hu).mp hj
        have ho : (fmLook hm1.contents, setMem hs1) =
            (Function.update (overlay m).1 k none, Function.update (overlay m).2 k bb) := by
          rw [hl1, hbb]
          rfl
        refine ⟨(journaled_some (u := { u with entries := v }) (by rfl)).mpr ⟨hp, hF.imp fun lv s hr => ⟨?_, ?_⟩⟩, rfl⟩
        · change lv.2.val ≤ v.val.length
          rw [Leap.Refinement.Models.vec_push_val hv, List.length_append]
          exact Nat.le_add_right_of_le hr.1
        · change (replay (v.val.drop lv.2.val) (fmLook hm1.contents, setMem hs1), lv.1) = s
          rw [ho, ← hr.2, Leap.Refinement.Models.vec_push_val hv, List.drop_append_of_le_length hr.1, replay_append,
            replay_undo_restore (overlay m) k none bb hl2 hremv]

end


section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (SH : storage.StableHash K) (C : core.clone.Clone K)

/-- `Map::get` reads the local overlay, then the tombstones of a flat map, then its flat base. -/
theorem map_get_overlay (hE : LawfulEq E) (m : storage.Map K V) (q : K) :
    storage.Map.get H E SH H E SH (core.borrow.Borrow.Blanket K) P m q =
      match fmLook m.«local».contents q with
      | some v => Result.ok (some v)
      | none => if m.flat.isNone then Result.ok none else if setMem m.removed q then Result.ok none
        else storage.Map.get_base H E SH H E SH (core.borrow.Borrow.Blanket K) P m q := by
  unfold storage.Map.get
  rw [hashmap_get _ E H (f := id) (fun _ => rfl) H hE, bind_ok]
  simp only [id_eq, find_eq_fmLook, Option.map_map]
  cases fmLook m.«local».contents q with
  | some v => rfl
  | none =>
    simp only [Option.map_none, core.option.Option.is_none]
    by_cases hfl : m.flat.isNone = true
    · simp only [hfl, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hfl
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      rw [hashset_contains _ E H (f := id) (fun _ => rfl) H hE, bind_ok]
      simp only [id_eq, find_eq_fmLook, setMem, Option.isSome_map]
      by_cases hc : (fmLook m.removed.map.contents q).isSome = true <;> simp only [hc, ↓reduceIte]

/-- A lookup after `Map::remove` (`storage.rs:497-517`) finds nothing at the removed key and the earlier
lookup elsewhere. -/
theorem map_get_remove (hK : LawfulKey E C) {m m' : storage.Map K V} {k : K} {b : Bool}
    (h : storage.Map.remove H E SH C P m k = Result.ok (b, m')) (q : K) :
    storage.Map.get H E SH H E SH (core.borrow.Borrow.Blanket K) P m' q =
      if q = k then Result.ok none else storage.Map.get H E SH H E SH (core.borrow.Borrow.Blanket K) P m q := by
  have finish : ∀ (rm : K → Bool), fmLook m'.«local».contents = Function.update (fmLook m.«local».contents) k none →
      setMem m'.removed = rm → (∀ q, q ≠ k → rm q = setMem m.removed q) → m'.flat = m.flat →
      (m.flat.isNone = false → rm k = false →
        storage.Map.get_base H E SH H E SH (core.borrow.Borrow.Blanket K) P m k = ok none) →
      storage.Map.get H E SH H E SH (core.borrow.Borrow.Blanket K) P m' q =
        if q = k then ok none else storage.Map.get H E SH H E SH (core.borrow.Borrow.Blanket K) P m q := by
    intro rm hl hr hro hf hbase
    rw [map_get_overlay H E SH hK.1, map_get_overlay H E SH hK.1, hl, hr, hf,
      get_base_flat H E SH H E SH _ P hf]
    by_cases hq : q = k
    · subst hq
      simp only [Function.update_self, ↓reduceIte]
      cases hfl : m.flat.isNone
      · cases hrk : rm q
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hbase hfl hrk
        · rfl
      · rfl
    · simp only [Function.update_of_ne hq, hq, ↓reduceIte, hro q hq]
  unfold storage.Map.remove at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases hf : m.flat with
    | some _ =>
      simp only [core.option.Option.is_none, hf, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hs
      cases Result.ok_injective hs
    | none =>
    cases hu : m.undo with
    | some _ =>
      simp only [core.option.Option.is_none, hf, hu, Option.isNone_some, Option.isNone_none, Bool.false_eq_true,
        ↓reduceIte] at hs
      cases Result.ok_injective hs
    | none =>
    simp only [core.option.Option.is_none, hf, hu, Option.isNone_none, ↓reduceIte] at hs
    obtain ⟨⟨o, hm⟩, hrm, hs1⟩ := bind_eq_ok hs
    cases Result.ok_injective hs1
    cases Result.ok_injective h
    exact finish (setMem m.removed) (hm_remove _ E H hK.1 hrm).1 rfl (fun _ _ => rfl) hf.symm
      (fun hfl => by rw [hf] at hfl; cases hfl)
  | inl _ =>
    simp only at h
    obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
    unfold storage.Map.contains_key at hb1
    obtain ⟨o0, ho0, hb1⟩ := bind_eq_ok hb1
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
      have : o0 = none := by
        cases o0
        · rfl
        · cases Result.ok_injective hb1
      subst this
      by_cases hq : q = k
      · subst hq; simp only [↓reduceIte]; exact ho0
      · simp only [hq, ↓reduceIte]
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨rem, hrem, h2⟩ := bind_eq_ok h1
      obtain ⟨o, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨hs1, hhs1, h4⟩ := bind_eq_ok h3
      have hset : setMem hs1 = if o.isSome then Function.update (setMem m.removed) k true else setMem m.removed := by
        split at hhs1
        · rename_i ho1
          obtain ⟨t, ht, hh⟩ := bind_eq_ok hhs1
          rw [hK.2] at ht
          cases Result.ok_injective ht
          obtain ⟨⟨_, hs2⟩, hins, hh2⟩ := bind_eq_ok hh
          cases Result.ok_injective hh2
          have : o.isSome = true := by simpa [core.option.Option.is_some] using ho1
          rw [this]
          exact hs_insert _ E H hK.1 hins
        · rename_i ho1
          cases Result.ok_injective hhs1
          have : o.isSome = false := by simpa [core.option.Option.is_some] using ho1
          rw [this]
          rfl
      obtain ⟨⟨old, hm1⟩, hrm, h5⟩ := bind_eq_ok h4
      obtain ⟨i, -, h6⟩ := bind_eq_ok h5
      have hm' : m'.«local» = hm1 ∧ m'.removed = hs1 ∧ m'.flat = m.flat := by
        cases hu : m.undo with
        | none =>
          rw [hu] at h6
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
          exact ⟨rfl, rfl, rfl⟩
        | some u =>
          rw [hu] at h6
          obtain ⟨t, -, h7⟩ := bind_eq_ok h6
          obtain ⟨v, -, h8⟩ := bind_eq_ok h7
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h8)
          exact ⟨rfl, rfl, rfl⟩
      obtain ⟨hl', hr', hf'⟩ := hm'
      refine finish (setMem hs1) (by rw [hl']; exact (hm_remove _ E H hK.1 hrm).1) (by rw [hr']) (fun q hq => ?_) hf'
        (fun _ hrk => ?_)
      · rw [hset]
        split
        · rw [Function.update_of_ne hq]
        · rfl
      · rw [ho]
        cases o with
        | none => rfl
        | some _ => simp [hset] at hrk

end

/-- Two finite maps with identical lookup functions have the same number of entries. -/
theorem fmLook_keys_length {K V : Type} [DecidableEq K]
    {a b : KernelModel.FiniteMap K V} (same : fmLook a = fmLook b) :
    a.entries.length = b.entries.length := by
  have membership (m : KernelModel.FiniteMap K V) (key : K) :
      key ∈ m.entries.map Prod.fst ↔ (fmLook m key).isSome := by
    simp only [fmLook, Option.isSome_map, List.find?_isSome, List.mem_map, decide_eq_true_eq]
  have abr : a.entries.map Prod.fst ⊆ b.entries.map Prod.fst := by
    intro k hk
    exact (membership b k).mpr (same ▸ (membership a k).mp hk)
  have bar : b.entries.map Prod.fst ⊆ a.entries.map Prod.fst := by
    intro k hk
    exact (membership a k).mpr (same.symm ▸ (membership b k).mp hk)
  simpa only [List.length_map] using
    Nat.le_antisymm (a.unique.length_le_of_subset abr) (b.unique.length_le_of_subset bar)

end Layered.Check
