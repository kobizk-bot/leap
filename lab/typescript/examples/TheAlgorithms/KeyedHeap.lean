import JS.Verify.Lib
import TheAlgorithms.HeapOrder

/-!
# Keyed heaps

A min-heap of entries `(key, priority)` ordered by priority, with an array `keys` of positions:
`keys[v]` is the position of the entry whose key is `v`, or `-1` when there is none. `Keyed h k`
is this relation in the form of the class invariant of `PriorityQueue`, with the keys natural
numbers below `k.size`. The priorities `prios h` carry the heap order of `TheAlgorithms.HeapOrder`;
the operations of the queue move entries with swaps (`swE`), append them, replace one in place and
remove the root (`popRootE`), and each keeps `Keyed` with the matching updates of the positions.
The entries of a keyed heap have distinct keys; `Queued h v` says that `v` has one.
-/

open JS JS.Verify.Lib TheAlgorithms.HeapOrder

namespace TheAlgorithms.KeyedHeap

/-- An entry of the queue: its key and its priority. -/
abbrev Entry := Number × Number

/-- The priorities of the entries. -/
def prios (h : Array Entry) : Array Number := h.map Prod.snd

@[simp] theorem prios_size (h : Array Entry) : (prios h).size = h.size := by simp [prios]

theorem prios_get (h : Array Entry) {i : Nat} (hi : i < h.size) :
    (prios h)[i]'(by simpa using hi) = h[i].2 := by simp [prios]

theorem prios_get! (h : Array Entry) (i : Nat) : (prios h)[i]! = h[i]!.2 := by
  by_cases hi : i < h.size
  · rw [getElem!_pos (prios h) i (by simpa using hi), getElem!_pos h i hi, prios_get h hi]
  · rw [getElem!_neg (prios h) i (by simpa using hi), getElem!_neg h i hi]; rfl

/-- The two saved reads of a destructuring swap of entries. -/
def swE (a : Array Entry) (p q : Nat) : Array Entry := (a.set! p a[q]!).set! q a[p]!

@[simp] theorem size_swE (a : Array Entry) (p q : Nat) : (swE a p q).size = a.size := by simp [swE]

theorem getElem!_swE {a : Array Entry} {p q k : Nat} (hp : p < a.size) (hq : q < a.size) :
    (swE a p q)[k]! = if k = q then a[p]! else if k = p then a[q]! else a[k]! := by
  by_cases hk : k < a.size
  · simp only [swE, Array.set!_eq_setIfInBounds]
    rw [getElem!_pos _ k (by simpa using hk), Array.getElem_setIfInBounds (by simpa using hk),
      Array.getElem_setIfInBounds hk]
    by_cases h1 : k = q
    · subst h1; simp
    · by_cases h2 : k = p
      · subst h2; simp [Ne.symm h1, h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2, getElem!_pos a k hk]
  · rw [getElem!_neg _ k (by simpa using hk)]
    simp only [show k ≠ q by omega, show k ≠ p by omega, ite_false]
    rw [getElem!_neg a k hk]

theorem getElem_swE {a : Array Entry} {p q k : Nat} (hp : p < a.size) (hq : q < a.size) (hk : k < (swE a p q).size) :
    (swE a p q)[k] = if k = q then a[p] else if k = p then a[q] else a[k]'(by simpa using hk) := by
  have := getElem!_swE (k := k) hp hq
  rw [getElem!_pos _ k hk] at this
  rw [this]
  split
  · exact getElem!_pos a p hp
  · split
    · exact getElem!_pos a q hq
    · exact getElem!_pos a k (by simpa using hk)

theorem prios_swE (a : Array Entry) {p q : Nat} (hp : p < a.size) (hq : q < a.size) :
    prios (swE a p q) = sw (prios a) p q := by
  apply Array.ext (by simp)
  intro k hk _
  rw [← getElem!_pos (prios (swE a p q)) k hk, ← getElem!_pos (sw (prios a) p q) k (by simpa using hk),
    prios_get!, getElem!_sw (by simpa using hp) (by simpa using hq) (by simpa using hk), getElem!_swE hp hq,
    prios_get!, prios_get!, prios_get!]
  split
  · rfl
  · split <;> rfl

theorem swE_perm {a : Array Entry} {p q : Nat} (hp : p < a.size) (hq : q < a.size) :
    (swE a p q).toList.Perm a.toList := by
  have h := List.set_set_perm (as := a.toList) (i := p) (j := q) (by simpa using hp) (by simpa using hq)
  simpa [swE, getElem!_pos a p hp, getElem!_pos a q hq] using h

theorem prios_push (a : Array Entry) (e : Entry) : prios (a.push e) = (prios a).push e.2 := by
  simp [prios]

theorem prios_set! (a : Array Entry) (k : Nat) (e : Entry) : prios (a.set! k e) = (prios a).set! k e.2 := by
  apply Array.ext (by simp [prios])
  intro m hm _
  by_cases hkm : k = m <;> simp [prios, hkm]

theorem prios_pop (a : Array Entry) : prios a.pop = (prios a).pop := by
  apply Array.ext (by simp [prios])
  intro m hm _
  simp [prios]

theorem perm_prios {a b : Array Entry} (h : a.toList.Perm b.toList) : (prios a).toList.Perm (prios b).toList := by
  simpa [prios] using h.map Prod.snd

/-! ## Positions -/

/-- The positions `k` of the entries of `h`, in the form of the class invariant: every entry's key
is a natural number below `k.size`; `k[v]` is `-1` or a position; and the entry at `i` has the key
`v` exactly when `k[v]` is `i`. -/
def Keyed (h : Array Entry) (k : Array Number) : Prop :=
  (∀ i : Nat, ∀ (h_i : i < h.size), ∃ v : Nat, ∃ (_ : v < k.size), (h[i]'h_i).1 = Number.ofNat v) ∧
  (∀ v : Nat, ∀ (h_v : v < k.size), (k[v]'h_v) = Number.ofInt (-1) ∨ ∃ i : Nat, ∃ (_ : i < h.size), (k[v]'h_v) = Number.ofNat i) ∧
  (∀ v : Nat, ∀ (h_v : v < k.size), ∀ i : Nat, ∀ (h_i : i < h.size), ((h[i]'h_i).1 = Number.ofNat v ↔ (k[v]'h_v) = Number.ofNat i))

theorem ofNat_ne_neg_one {i : Nat} (hi : i ≤ 2^53) : Number.ofNat i ≠ Number.ofInt (-1) := by
  intro h
  rw [Number.ofNat_eq_ofInt] at h
  have := (Number.ofInt_inj (by omega) (by decide)).1 h
  omega

theorem ofNat_inj' {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) (h : Number.ofNat a = Number.ofNat b) : a = b :=
  (Number.ofNat_inj ha hb).1 h

/-- The key of the entry at `i`, as a natural number. -/
def keyAt (h : Array Entry) (i : Nat) : Nat := ((JS.Shallow.toIntP h[i]!.1).getD 0).toNat

theorem keyAt_eq {h : Array Entry} {i v : Nat} (hi : i < h.size) (hv : v ≤ 2^53) (he : h[i].1 = Number.ofNat v) :
    keyAt h i = v := by
  unfold keyAt
  rw [getElem!_pos h i hi, he, Number.ofNat_eq_ofInt, JS.Shallow.toIntP_ofInt _ (by omega)]
  simp

theorem Keyed.key_of {h : Array Entry} {k : Array Number} (hk : Keyed h k) (hn : k.size ≤ 2^53) {i : Nat}
    (hi : i < h.size) : keyAt h i < k.size ∧ h[i].1 = Number.ofNat (keyAt h i) := by
  obtain ⟨v, hv, he⟩ := hk.1 i hi
  rw [keyAt_eq hi (by omega) he]
  exact ⟨hv, he⟩

/-- The entries have distinct keys, so there are at most `k.size` of them. -/
theorem Keyed.size_le {h : Array Entry} {k : Array Number} (hk : Keyed h k) (hn : k.size ≤ 2^53) (hh : h.size ≤ 2^53) :
    h.size ≤ k.size := by
  have hnd : ((List.range h.size).map (keyAt h)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (List.nodup_range).imp_of_mem fun {i j} hi hj hne hij => hne ?_
    simp only [List.mem_range] at hi hj
    obtain ⟨hvi, hei⟩ := hk.key_of hn hi
    obtain ⟨hvj, hej⟩ := hk.key_of hn hj
    have h1 := (hk.2.2 _ hvi i hi).1 hei
    have h2 := (hk.2.2 _ hvj j hj).1 hej
    simp only [hij] at h1
    rw [h1] at h2
    exact ofNat_inj' (by omega) (by omega) h2
  have := JS.Verify.Lib.nodup_length_le k.size _ hnd (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (hk.key_of hn (List.mem_range.1 hi)).1)
  simpa using this

theorem Keyed.pos_of {h : Array Entry} {k : Array Number} (hk : Keyed h k) {v i : Nat} (hv : v < k.size) (hi : i < h.size)
    (he : h[i].1 = Number.ofNat v) : k[v] = Number.ofNat i := (hk.2.2 v hv i hi).1 he

/-- Swapping the entries at `a` and `b` and the positions of their keys keeps the positions. -/
theorem Keyed.swap {h : Array Entry} {k : Array Number} (hk : Keyed h k) (hn : k.size ≤ 2^53) (hh : h.size ≤ 2^53)
    {a b : Nat} (ha : a < h.size) (hb : b < h.size) :
    Keyed (swE h a b) (sw k (keyAt h a) (keyAt h b)) := by
  obtain ⟨hva, hea⟩ := hk.key_of hn ha
  obtain ⟨hvb, heb⟩ := hk.key_of hn hb
  generalize keyAt h a = va at hva hea ⊢
  generalize keyAt h b = vb at hvb heb ⊢
  have pa := hk.pos_of hva ha hea
  have pb := hk.pos_of hvb hb heb
  have inj : ∀ {x y : Nat}, x ≤ 2^53 → y ≤ 2^53 → (Number.ofNat x = Number.ofNat y ↔ x = y) :=
    fun hx hy => Number.ofNat_inj hx hy
  have hks : ∀ v (hv : v < (sw k va vb).size), (sw k va vb)[v] =
      if v = vb then k[va] else if v = va then k[vb] else k[v]'(by simpa using hv) := by
    intro v hv
    rw [← getElem!_pos _ v hv, getElem!_sw hva hvb (by simpa using hv)]
    split
    · exact getElem!_pos k va hva
    · split
      · exact getElem!_pos k vb hvb
      · exact getElem!_pos k v (by simpa using hv)
  refine ⟨fun i hi => ?_, fun v hv => ?_, fun v hv i hi => ?_⟩
  · have key : ∀ j (hj : j < h.size), ∃ w, ∃ (_ : w < (sw k va vb).size), h[j].1 = Number.ofNat w := by
      intro j hj; obtain ⟨w, hw, he⟩ := hk.1 j hj; exact ⟨w, by simpa using hw, he⟩
    rw [getElem_swE ha hb hi]
    split
    · exact key a ha
    · split
      · exact key b hb
      · exact key i (by simpa using hi)
  · rw [hks v hv]
    simp only [size_swE]
    split
    · exact hk.2.1 va hva
    · split
      · exact hk.2.1 vb hvb
      · exact hk.2.1 v (by simpa using hv)
  · have hv' : v < k.size := by simpa using hv
    have hi' : i < h.size := by simpa using hi
    rw [getElem_swE ha hb hi, hks v hv]
    have P := hk.2.2
    by_cases hvvb : v = vb
    · subst hvvb
      simp only [↓reduceIte]
      rw [pa, inj (by omega) (by omega)]
      by_cases hib : i = b
      · subst hib; simp only [↓reduceIte]
        constructor
        · intro h1; have := (P _ hv' a ha).1 h1; rw [pb, inj (by omega) (by omega)] at this; omega
        · intro h1; subst h1; exact heb
      · simp only [hib, ↓reduceIte]
        by_cases hia : i = a
        · subst hia; simp [heb]
        · simp only [hia, ↓reduceIte]
          constructor
          · intro h1; have := (P _ hv' i hi').1 h1; rw [pb, inj (by omega) (by omega)] at this; omega
          · intro h1; omega
    · by_cases hvva : v = va
      · subst hvva
        simp only [hvvb, ↓reduceIte]
        rw [pb, inj (by omega) (by omega)]
        by_cases hib : i = b
        · subst hib; simp [hea]
        · simp only [hib, ↓reduceIte]
          by_cases hia : i = a
          · subst hia; simp only [↓reduceIte]
            constructor
            · intro h1; rw [heb, inj (by omega) (by omega)] at h1; exact absurd h1 (Ne.symm hvvb)
            · intro h1; omega
          · simp only [hia, ↓reduceIte]
            constructor
            · intro h1; have := (P _ hv' i hi').1 h1; rw [pa, inj (by omega) (by omega)] at this; omega
            · intro h1; omega
      · simp only [hvvb, hvva, ↓reduceIte]
        by_cases hib : i = b
        · subst hib; simp only [↓reduceIte]
          rw [hea, inj (by omega) (by omega)]
          constructor
          · intro h1; exact absurd h1.symm hvva
          · intro h1; have := (P _ hv' i hb).2 h1; rw [heb, inj (by omega) (by omega)] at this; exact absurd this.symm hvvb
        · simp only [hib, ↓reduceIte]
          by_cases hia : i = a
          · subst hia; simp only [↓reduceIte]
            rw [heb, inj (by omega) (by omega)]
            constructor
            · intro h1; exact absurd h1.symm hvvb
            · intro h1; have := (P _ hv' i ha).2 h1; rw [hea, inj (by omega) (by omega)] at this; exact absurd this.symm hvva
          · simp only [hia, ↓reduceIte]
            exact P v hv' i hi'

/-- Appending an entry with a key `v` that has no position, at the position `h.size`. -/
theorem Keyed.push {h : Array Entry} {k : Array Number} (hk : Keyed h k) (hn : k.size ≤ 2^53) (hh : h.size < 2^53)
    {v : Nat} (hv : v < k.size) (hfree : k[v] = Number.ofInt (-1)) (p : Number) :
    Keyed (h.push (Number.ofNat v, p)) (k.set! v (Number.ofInt h.size)) := by
  have hks : ∀ x (hx : x < (k.set! v (Number.ofInt h.size)).size), (k.set! v (Number.ofInt h.size))[x] =
      if v = x then Number.ofInt h.size else k[x]'(by simpa using hx) := by
    intro x hx
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by simpa using hx)]
  have hhs : ∀ i (hi : i < (h.push (Number.ofNat v, p)).size), (h.push (Number.ofNat v, p))[i] =
      if h_1 : i < h.size then h[i] else (Number.ofNat v, p) := by
    intro i hi; exact Array.getElem_push hi
  have hnz : ∀ {i : Nat}, i ≤ 2^53 → Number.ofNat i ≠ Number.ofInt (-1) := fun hi => ofNat_ne_neg_one hi
  refine ⟨fun i hi => ?_, fun x hx => ?_, fun x hx i hi => ?_⟩
  · rw [hhs i hi]
    split
    · obtain ⟨w, hw, he⟩ := hk.1 i (by assumption)
      exact ⟨w, by simpa using hw, he⟩
    · exact ⟨v, by simpa using hv, rfl⟩
  · rw [hks x hx]
    split
    · exact .inr ⟨h.size, by simp, by rw [Number.ofNat_eq_ofInt]⟩
    · rcases hk.2.1 x (by simpa using hx) with h1 | ⟨i, hi, h1⟩
      · exact .inl h1
      · exact .inr ⟨i, by simp; omega, h1⟩
  · have hx' : x < k.size := by simpa using hx
    have hi' : i < h.size + 1 := by simpa using hi
    rw [hhs i hi, hks x hx]
    by_cases hvx : v = x
    · subst hvx
      simp only [↓reduceIte, ← Number.ofNat_eq_ofInt]
      split
      · rename_i hil
        constructor
        · intro h1; have := (hk.2.2 v hv i hil).1 h1; rw [hfree] at this; exact absurd this.symm (hnz (by omega))
        · intro h1; rw [Number.ofNat_inj (by omega) (by omega)] at h1; omega
      · rename_i hil
        exact ⟨fun _ => by rw [show i = h.size by omega], fun _ => rfl⟩
    · simp only [hvx, ↓reduceIte]
      split
      · exact hk.2.2 x hx' i (by assumption)
      · rename_i hil
        constructor
        · intro h1; simp only at h1; rw [Number.ofNat_inj (by omega) (by omega)] at h1; omega
        · intro h1
          rcases hk.2.1 x hx' with h2 | ⟨j, hj, h2⟩
          · rw [h2] at h1; exact absurd h1.symm (hnz (by omega))
          · rw [h2, Number.ofNat_inj (by omega) (by omega)] at h1; omega

/-- Replacing the entry at `i` by one with the same key. -/
theorem Keyed.setSame {h : Array Entry} {k : Array Number} (hk : Keyed h k) {i : Nat} (hi : i < h.size)
    {e : Entry} (he : e.1 = h[i].1) : Keyed (h.set! i e) k := by
  have hhs : ∀ j (hj : j < (h.set! i e).size), ((h.set! i e)[j]).1 = (h[j]'(by simpa using hj)).1 := by
    intro j hj
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by simpa using hj)]
    split
    · rename_i hij; subst hij; exact he
    · rfl
  refine ⟨fun j hj => ?_, fun v hv => ?_, fun v hv j hj => ?_⟩
  · rw [hhs j hj]; exact hk.1 j (by simpa using hj)
  · rcases hk.2.1 v hv with h1 | ⟨m, hm, h1⟩
    · exact .inl h1
    · exact .inr ⟨m, by simpa using hm, h1⟩
  · rw [hhs j hj]; exact hk.2.2 v hv j (by simpa using hj)

/-- The entries after `h[0] = h[h.length - 1]; h.pop()`. -/
def popRootE (h : Array Entry) : Array Entry := (h.set! 0 h[h.size - 1]!).pop

@[simp] theorem popRootE_size (h : Array Entry) : (popRootE h).size = h.size - 1 := by simp [popRootE]

theorem popRootE_get {h : Array Entry} (h0 : 0 < h.size) {m : Nat} (hm : m < (popRootE h).size) :
    (popRootE h)[m] = if m = 0 then h[h.size - 1]'(by omega) else h[m]'(by simp at hm; omega) := by
  simp only [popRootE, Array.getElem_pop, Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds (by simp at hm; omega)]
  by_cases hm0 : m = 0
  · subst hm0; simp [getElem!_pos h (h.size - 1) (by omega)]
  · simp [Ne.symm hm0, hm0]

theorem prios_popRootE (h : Array Entry) : prios (popRootE h) = popRoot (prios h) := by
  rw [popRoot, popRootE, prios_pop, prios_set!, prios_get!]
  simp

theorem popRootE_perm {h : Array Entry} (h0 : 0 < h.size) : ((popRootE h).push h[0]).toList.Perm h.toList := by
  unfold popRootE
  rw [getElem!_pos h (h.size - 1) (by omega)]
  simp only [Array.set!, Array.toList_push, Array.toList_pop, Array.toList_setIfInBounds]
  obtain ⟨l⟩ := h
  simp only [List.size_toArray] at h0 ⊢
  simp only [List.getElem_toArray]
  match l, h0 with
  | x :: t, _ =>
    rcases List.eq_nil_or_concat t with h | ⟨m, y, rfl⟩
    · subst h; simp
    · simp only [List.concat_eq_append, List.length_cons, List.length_append, Nat.add_sub_cancel,
        List.getElem_cons_zero, List.set_cons_zero]
      rw [show (x :: (m ++ [y]))[m.length + ([].length + 1)] = y by simp]
      rw [show (y :: (m ++ [y])).dropLast = y :: m by rw [← List.cons_append, List.dropLast_concat]]
      exact (List.perm_append_singleton x (y :: m)).trans
        ((List.Perm.cons x (List.perm_append_singleton y m).symm))

/-- The positions after `extract`: the key of the root has none, and the key of the last entry,
which moves to the root, has `0`. -/
def popKeys (h : Array Entry) (k : Array Number) : Array Number :=
  if 1 < h.size then (k.set! (keyAt h 0) (Number.ofInt (-1))).set! (keyAt h (h.size - 1)) (Number.ofInt 0)
  else k.set! (keyAt h 0) (Number.ofInt (-1))

@[simp] theorem popKeys_size (h : Array Entry) (k : Array Number) : (popKeys h k).size = k.size := by
  unfold popKeys; split <;> simp

theorem Keyed.popRoot {h : Array Entry} {k : Array Number} (hk : Keyed h k) (hn : k.size ≤ 2^53) (hh : h.size ≤ 2^53)
    (h0 : 0 < h.size) : Keyed (popRootE h) (popKeys h k) := by
  obtain ⟨hv0, he0⟩ := hk.key_of hn h0
  obtain ⟨hvl, hel⟩ := hk.key_of hn (show h.size - 1 < h.size by omega)
  generalize hv0' : keyAt h 0 = v0 at hv0 he0
  generalize hvl' : keyAt h (h.size - 1) = vl at hvl hel
  have p0 := hk.pos_of hv0 h0 he0
  have pl := hk.pos_of hvl (show h.size - 1 < h.size by omega) hel
  have inj : ∀ {x y : Nat}, x ≤ 2^53 → y ≤ 2^53 → (Number.ofNat x = Number.ofNat y ↔ x = y) :=
    fun hx hy => Number.ofNat_inj hx hy
  have hnz : ∀ {i : Nat}, i ≤ 2^53 → Number.ofNat i ≠ Number.ofInt (-1) := fun hi => ofNat_ne_neg_one hi
  have getk : ∀ (a : Array Number) (x y : Nat) (c : Number) (hy : y < (a.set! x c).size),
      (a.set! x c)[y] = if x = y then c else a[y]'(by simpa using hy) := by
    intro a x y c hy
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by simpa using hy)]
  unfold popKeys
  rw [hv0', hvl']
  by_cases h1 : 1 < h.size
  · simp only [h1, ↓reduceIte]
    have hne : v0 ≠ vl := by
      intro he; subst he; rw [p0, inj (by omega) (by omega)] at pl; omega
    have hk2 : ∀ v (hv : v < ((k.set! v0 (Number.ofInt (-1))).set! vl (Number.ofInt 0)).size),
        ((k.set! v0 (Number.ofInt (-1))).set! vl (Number.ofInt 0))[v] =
          if v = vl then Number.ofNat 0 else if v = v0 then Number.ofInt (-1) else k[v]'(by simpa using hv) := by
      intro v hv
      rw [getk, getk]
      by_cases a1 : v = vl
      · subst a1; simp
      · simp only [Ne.symm a1, a1, ↓reduceIte]
        by_cases a2 : v = v0
        · subst a2; simp
        · simp [Ne.symm a2, a2]
    refine ⟨fun i hi => ?_, fun v hv => ?_, fun v hv i hi => ?_⟩
    · obtain ⟨w, hw, he⟩ := hk.1 _ (show (if i = 0 then h.size - 1 else i) < h.size by split <;> simp at hi <;> omega)
      refine ⟨w, by simpa using hw, ?_⟩
      rw [popRootE_get h0 hi]
      split
      · rename_i hi0; simp only [hi0, ↓reduceIte] at he; exact he
      · rename_i hi0; simp only [hi0, ↓reduceIte] at he; exact he
    · rw [hk2 v hv]
      split
      · exact .inr ⟨0, by simp; omega, rfl⟩
      · split
        · exact .inl rfl
        · rename_i a1 a2
          have hvk : v < k.size := by simpa using hv
          rcases hk.2.1 v hvk with h2 | ⟨i, hi, h2⟩
          · exact .inl h2
          · refine .inr ⟨i, ?_, h2⟩
            simp only [popRootE_size]
            by_cases hil : i = h.size - 1
            · subst hil
              have := (hk.2.2 v hvk _ hi).2 h2
              rw [hel, inj (by omega) (by omega)] at this; exact absurd this.symm a1
            · omega
    · have hv' : v < k.size := by simpa using hv
      have hi' : i < h.size - 1 := by simpa using hi
      rw [popRootE_get h0 hi, hk2 v hv]
      by_cases a1 : v = vl
      · subst a1
        simp only [↓reduceIte]
        rw [inj (show 0 ≤ 2^53 by omega) (show i ≤ 2^53 by omega)]
        by_cases hi0 : i = 0
        · subst hi0; simp [hel]
        · simp only [hi0, ↓reduceIte]
          constructor
          · intro h2; have := (hk.2.2 _ hv' i (by omega)).1 h2; rw [pl, inj (by omega) (by omega)] at this; omega
          · intro h2; omega
      · simp only [a1, ↓reduceIte]
        by_cases a2 : v = v0
        · subst a2
          simp only [↓reduceIte]
          constructor
          · intro h2
            split at h2
            · rw [hel, inj (by omega) (by omega)] at h2; exact absurd h2.symm a1
            · rename_i hi0; have := (hk.2.2 _ hv' i (by omega)).1 h2; rw [p0, inj (by omega) (by omega)] at this; omega
          · intro h2; exact absurd h2.symm (hnz (by omega))
        · simp only [a2, ↓reduceIte]
          split
          · rename_i hi0; subst hi0
            rw [hel, inj (by omega) (by omega)]
            constructor
            · intro h2; exact absurd h2.symm a1
            · intro h2; have := (hk.2.2 _ hv' 0 h0).2 h2; rw [he0, inj (by omega) (by omega)] at this; exact absurd this.symm a2
          · exact hk.2.2 v hv' i (by omega)
  · have hs1 : h.size = 1 := by omega
    simp only [h1, ↓reduceIte]
    refine ⟨fun i hi => by simp at hi; omega, fun v hv => ?_, fun v hv i hi => by simp at hi; omega⟩
    rw [getk]
    split
    · exact .inl rfl
    · rename_i a2
      have hvk : v < k.size := by simpa using hv
      rcases hk.2.1 v hvk with h2 | ⟨i, hi, h2⟩
      · exact .inl h2
      · have hi0 : i = 0 := by omega
        subst hi0
        have := (hk.2.2 v hvk 0 h0).2 h2
        rw [he0, inj (by omega) (by omega)] at this; exact absurd this a2

/-- `v` has an entry in the queue. -/
def Queued (h : Array Entry) (v : Nat) : Prop := ∃ e ∈ h.toList, e.1 = JS.Number.ofNat v

theorem set_append_perm {α : Type} [Inhabited α] (a : Array α) (k : Nat) (hk : k < a.size) (x : α) :
    ((a.set! k x) ++ #[a[k]]).toList.Perm (a ++ #[x]).toList := by
  simp only [Array.set!_eq_setIfInBounds, Array.toList_append, Array.toList_setIfInBounds]
  have hk' : k < a.toList.length := by simpa using hk
  simp only [List.set_eq_take_append_cons_drop, hk', ↓reduceIte]
  conv => rhs; rw [← List.take_append_drop k a.toList, List.drop_eq_getElem_cons hk']
  simp only [List.append_assoc, List.cons_append, Array.getElem_toList]
  refine List.Perm.append_left _ ?_
  exact (List.Perm.cons x (List.perm_append_singleton _ _)).trans ((List.Perm.swap _ _ _).trans
    (List.Perm.cons _ (List.perm_append_singleton _ _).symm))

theorem get_set! {a : Array JS.Number} {k m : Nat} (hk : k < a.size) (x : JS.Number) :
    (a.set! k x)[m]! = if m = k then x else a[m]! := by
  by_cases hm : m < a.size
  · simp only [Array.set!_eq_setIfInBounds]
    rw [getElem!_pos _ m (by simpa using hm), Array.getElem_setIfInBounds hm, getElem!_pos a m hm]
    by_cases e : m = k
    · subst e; simp
    · simp [e, Ne.symm e]
  · rw [getElem!_neg _ m (by simpa using hm), getElem!_neg a m hm]
    simp [show m ≠ k by omega]

/-- Lowering the element at `k` of a heap leaves an upward hole there. -/
theorem up_decrease {a : Array JS.Number} {k : Nat} {x : JS.Number} (h : HeapOrd a) (hk : k < a.size) (hx : le x a[k]!) :
    UpHole (a.set! k x) k := by
  refine ⟨fun i j hj hij hjk => ?_, fun p c hp hc hkc => ?_⟩
  · simp only [Array.size_set!] at hj
    rw [get_set! hk, get_set! hk]
    simp only [hjk, ite_false]
    by_cases hik : i = k
    · subst hik; simp only [ite_true]; exact le_trans hx (h i j hj hij)
    · simp only [hik, ite_false]; exact h i j hj hij
  · simp only [Array.size_set!] at hc
    have h1 := child_lt hp
    have h2 := child_lt hkc
    rw [get_set! hk, get_set! hk]
    simp only [show p ≠ k by omega, show c ≠ k by omega, ite_false]
    exact le_trans (h p k hk hp) (h k c hc hkc)

theorem push_noNaNs {a : Array JS.Number} {x : JS.Number} (h : NoNaNs a) (hx : x.isNaN = false) : NoNaNs (a.push x) := by
  intro i hi
  simp at hi
  by_cases h' : i < a.size
  · rw [get_push_lt h']; exact h i h'
  · rw [show i = a.size by omega]; simpa using hx

theorem set_noNaNs {a : Array JS.Number} {k : Nat} {x : JS.Number} (h : NoNaNs a) (hx : x.isNaN = false) :
    NoNaNs (a.set! k x) := by
  intro i hi
  simp only [Array.size_set!] at hi
  by_cases hk : k < a.size
  · rw [get_set! hk]; split
    · exact hx
    · exact h i hi
  · simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hk, ↓reduceDIte]; exact h i hi

/-- The keys of a keyed heap are distinct. -/
theorem Keyed.nodup {h : Array Entry} {k : Array JS.Number} (hk : Keyed h k) (hh : h.size ≤ 2 ^ 53) :
    (h.toList.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList] at heq
  obtain ⟨v, hv, he⟩ := hk.1 i hi
  have pi := hk.pos_of hv hi he
  have pj := hk.pos_of hv hj (by rw [← heq]; exact he)
  rw [pi, Number.ofNat_inj (by omega) (by omega)] at pj
  omega

theorem Keyed.queued_iff {h : Array Entry} {k : Array JS.Number} (hk : Keyed h k) (hh : h.size ≤ 2 ^ 53) {v : Nat} (hv : v < k.size) : Queued h v ↔ k[v] ≠ JS.Number.ofInt (-1) := by
  constructor
  · rintro ⟨e, he, hev⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [Array.length_toList] at hi
    have := hk.pos_of hv hi (by simpa using hev)
    rw [this]; exact ofNat_ne_neg_one (by omega)
  · intro hne
    rcases hk.2.1 v hv with h1 | ⟨i, hi, h1⟩
    · exact absurd h1 hne
    · exact ⟨h[i], by simp, (hk.2.2 v hv i hi).2 h1⟩

theorem Keyed.entry_unique {h : Array Entry} {k : Array JS.Number} (hk : Keyed h k) (hh : h.size ≤ 2 ^ 53)
    {e₁ e₂ : Entry} (h₁ : e₁ ∈ h.toList) (h₂ : e₂ ∈ h.toList) (he : e₁.1 = e₂.1) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  simp only [Array.length_toList] at hi hj
  simp only [Array.getElem_toList] at he ⊢
  obtain ⟨v, hv, hev⟩ := hk.1 i hi
  have pi := hk.pos_of hv hi hev
  have pj := hk.pos_of hv hj (by rw [← he]; exact hev)
  rw [pi, Number.ofNat_inj (by omega) (by omega)] at pj
  subst pj; rfl

theorem Keyed.nodup_entries {h : Array Entry} {k : Array JS.Number} (hk : Keyed h k) (hh : h.size ≤ 2 ^ 53) :
    h.toList.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [Array.length_toList] at hi hj
  simp only [Array.getElem_toList] at heq
  obtain ⟨v, hv, hev⟩ := hk.1 i hi
  have pi := hk.pos_of hv hi hev
  have pj := hk.pos_of hv hj (by rw [← heq]; exact hev)
  rw [pi, Number.ofNat_inj (by omega) (by omega)] at pj
  omega

theorem perm_replace {l r : List Entry} {old new : Entry} (hold : old ∈ l) (h : (r ++ [old]).Perm (l ++ [new])) :
    r.Perm (l.erase old ++ [new]) := by
  have h1 : (l ++ [new]).Perm ((l.erase old ++ [new]) ++ [old]) := by
    have := (List.perm_cons_erase hold).append_right [new]
    refine this.trans ?_
    simp only [List.cons_append]
    exact (List.perm_append_singleton old (l.erase old ++ [new])).symm
  exact (List.perm_append_right_iff [old]).1 (h.trans h1)

end TheAlgorithms.KeyedHeap
