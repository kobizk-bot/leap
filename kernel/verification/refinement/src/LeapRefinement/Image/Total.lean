module

public import LeapRefinement.Image.Projection
public import LeapRefinement.Image.Lookup

/-!
# Total lookups on a decoded image

When the whole projection decodes, every record of every decoded section decodes, so every page a
lookup forces decodes: each cell observer returns the projection's value within its section and
absence outside it, never a non-return.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

theorem mapM_range_get {α : Type} {f : Nat → Option α} :
    ∀ {n : Nat} {xs : List α}, (List.range n).mapM f = some xs →
      xs.length = n ∧ ∀ i < n, f i = xs[i]?
  | 0, xs, h => by
    simp only [List.range_zero, List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, xs, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨ys, hys, zs, ⟨y, hy, ⟨_, rfl, rfl⟩⟩, rfl⟩ := h
    obtain ⟨hlen, hget⟩ := mapM_range_get hys
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    by_cases hin : i < n
    · rw [hget i hin, List.getElem?_append_left (by omega)]
    · have : i = n := by omega
      subst this
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simpa using hy

theorem decodeAll_get {α : Type} {decode : Nat → Option α} {n : Nat} {arr : Array α}
    (h : decodeAll decode n = some arr) : arr.size = n ∧ ∀ i < n, decode i = arr[i]? := by
  unfold decodeAll at h
  obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlen, hget⟩ := mapM_range_get hxs
  exact ⟨by simpa using hlen, fun i hi => by simpa using hget i hi⟩

/-- Within a fully decoding sequence, a cell is its record and absent beyond it. -/
theorem baseCell_of_decodeAll {α : Type} {pageLen : Nat} {decode : Nat → Option α} {n : Nat} {arr : Array α}
    (h : decodeAll decode n = some arr) (i : Nat) :
    baseCell pageLen decode n i = match arr[i]? with
      | some v => .present v
      | none => .absent := by
  obtain ⟨hsize, hget⟩ := decodeAll_get h
  unfold baseCell pageGet
  by_cases hi : i < n
  · have hall : ((List.range (min n (i / pageLen * pageLen + pageLen) - i / pageLen * pageLen)).all
        fun k => (decode (i / pageLen * pageLen + k)).isSome) = true := by
      rw [List.all_eq_true]
      intro k hk
      rw [List.mem_range] at hk
      have hlt : i / pageLen * pageLen + k < n := by omega
      rw [hget _ hlt]
      simp [Array.getElem?_eq_getElem (by omega : i / pageLen * pageLen + k < arr.size)]
    rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hall, hget i hi]
    rw [Array.getElem?_eq_getElem (by omega)]
  · rw [ite_eq_right hi, Array.getElem?_eq_none (by omega)]

/-- An array lookup as a lookup result. -/
def readOf {α : Type} : Option α → Readback α
  | some v => .present v
  | none => .absent

/-- The cells of a decoded image are its projection's arrays. -/
theorem cells_of_projection {f : ImageFormat} {b : ByteArray} {V : ImageProjection} {d : Directory}
    (h : decodeProjection f b = some V) (hd : loadDirectory f b = .ok d) :
    (∀ i, keyCell b d i = readOf V.keys[i]?) ∧ (∀ i, displayCell b d i = readOf V.display[i]?) ∧
      (∀ i, levelCell b d i = readOf V.levels[i]?) ∧ (∀ i, nodeCell b d i = readOf V.nodes[i]?) ∧
      (∀ i, metaCell b d i = readOf V.metadata[i]?) := by
  unfold decodeProjection at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d', hd', keys, hk, display, hdi, levels, hl, -, -, -, -, fb, -, hrest⟩ := h
  rw [hd] at hd'
  cases hd'
  split at hrest
  · cases hrest
  simp only [Option.bind_eq_some_iff] at hrest
  obtain ⟨nodes, hn, metadata, hm, decls, -, boot, -, hrest⟩ := hrest
  have hV : V.keys = keys ∧ V.display = display ∧ V.levels = levels ∧ V.nodes = nodes ∧
      V.metadata = metadata := by
    split at hrest
    · obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hrest
      cases hr; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split at hrest
      · obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hrest
        cases hr; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases hrest
  obtain ⟨h1, h2, h3, h4, h5⟩ := hV
  rw [h1, h2, h3, h4, h5]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [keyCell, baseCell_of_decodeAll hk]; cases keys[i]? <;> rfl
  · rw [displayCell, baseCell_of_decodeAll hdi]; cases display[i]? <;> rfl
  · rw [levelCell, baseCell_of_decodeAll hl]; cases levels[i]? <;> rfl
  · rw [nodeCell, baseCell_of_decodeAll hn]; cases nodes[i]? <;> rfl
  · rw [metaCell, baseCell_of_decodeAll hm]; cases metadata[i]? <;> rfl

end Leap.Image
