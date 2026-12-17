import JS.Number

/-!
# Walks, paths and shortest distances

A weighted directed graph is given by its edge relation `E u v w`: an edge from `u` to `v` of
integer weight `w`. A walk from `s` to `t` is its list of edges `(u, v, w)`, each starting where
the previous one ends; a path is a walk whose vertices are distinct, and a cycle a nonempty walk
from a vertex to itself. Removing a cycle from a walk gives a shorter walk between the same
vertices, so when no cycle reachable from `s` has negative cost, every walk from `s` can be
shortened to a path that costs at most as much (`exists_path_le`), and a walk of least cost can be
shortened to a path of the same cost (`exists_path_of_min`). On vertices `0, …, n - 1` a path has
fewer than `n` edges (`IsPath.length_lt`).

Distances are extended integers `D v : Option Int`, `none` for no known walk. `Sound` says each
known distance is the cost of a walk from the source, `UpTo k` that each distance is at most the
cost of every walk of at most `k` edges, and `Relaxed` that no edge `u → v` can lower `D v`
below `D u + w`. Relaxed sound distances that are at most `0` at the source are the least costs of
walks (`shortest_of_relaxed`) and no cycle of negative cost is reachable (`Relaxed.not_negCycle`); after relaxing every walk of fewer than `n` edges, an edge that can
still lower a distance shows a reachable cycle of negative cost (`negCycle_of_violation`).
`encE` encodes distances as Numbers, `none` as `+∞`, which binary64 adds and compares exactly
while the integers are safe.
-/

namespace JS.Verify.Lib

/-! ## Walks and paths -/

/-- An edge `(u, v, w)` from `u` to `v` of weight `w`. -/
abbrev Edge := Nat × Nat × Int

/-- A walk from `s` to `t` along edges of `E`. -/
def IsWalk (E : Nat → Nat → Int → Prop) : Nat → Nat → List Edge → Prop
  | s, t, [] => s = t
  | s, t, e :: es => e.1 = s ∧ E e.1 e.2.1 e.2.2 ∧ IsWalk E e.2.1 t es

/-- The cost of a walk: the sum of its weights. -/
def cost (es : List Edge) : Int := (es.map fun e => e.2.2).sum

/-- The vertices a walk from `s` visits, in order. -/
def verts (s : Nat) (es : List Edge) : List Nat := s :: es.map fun e => e.2.1

/-- A walk whose vertices are distinct. -/
def IsPath (E : Nat → Nat → Int → Prop) (s t : Nat) (es : List Edge) : Prop :=
  IsWalk E s t es ∧ (verts s es).Nodup

/-- `v` is reachable from `s`. -/
def Reachable (E : Nat → Nat → Int → Prop) (s v : Nat) : Prop := ∃ es, IsWalk E s v es

/-- A cycle of negative cost reachable from `s`. -/
def NegCycle (E : Nat → Nat → Int → Prop) (s : Nat) : Prop :=
  ∃ x c, Reachable E s x ∧ c ≠ [] ∧ IsWalk E x x c ∧ cost c < 0

variable {E : Nat → Nat → Int → Prop}

@[simp] theorem cost_nil : cost [] = 0 := rfl

@[simp] theorem cost_cons (e : Edge) (es : List Edge) : cost (e :: es) = e.2.2 + cost es := by
  simp [cost]

@[simp] theorem cost_append (a b : List Edge) : cost (a ++ b) = cost a + cost b := by
  simp [cost]

theorem IsWalk.append {s t u : Nat} {a b : List Edge} (ha : IsWalk E s t a) (hb : IsWalk E t u b) :
    IsWalk E s u (a ++ b) := by
  induction a generalizing s with
  | nil => cases ha; exact hb
  | cons e a ih => exact ⟨ha.1, ha.2.1, ih ha.2.2⟩

theorem IsWalk.split {s u : Nat} {a b : List Edge} (h : IsWalk E s u (a ++ b)) :
    ∃ t, IsWalk E s t a ∧ IsWalk E t u b := by
  induction a generalizing s with
  | nil => exact ⟨s, rfl, h⟩
  | cons e a ih =>
    obtain ⟨t, h1, h2⟩ := ih h.2.2
    exact ⟨t, ⟨h.1, h.2.1, h1⟩, h2⟩

theorem IsWalk.snoc {s t v : Nat} {w : Int} {es : List Edge} (h : IsWalk E s t es) (he : E t v w) :
    IsWalk E s v (es ++ [(t, v, w)]) :=
  h.append ⟨rfl, he, rfl⟩

/-- A nonempty walk ends with an edge. -/
theorem IsWalk.snoc_cases {s v : Nat} {es : List Edge} (h : IsWalk E s v es) :
    (es = [] ∧ s = v) ∨ ∃ es' u w, es = es' ++ [(u, v, w)] ∧ IsWalk E s u es' ∧ E u v w := by
  rcases List.eq_nil_or_concat es with rfl | ⟨es', e, rfl⟩
  · exact .inl ⟨rfl, h⟩
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨t, h1, h2⟩ := h.split
    obtain ⟨u, v', w⟩ := e
    obtain ⟨rfl, he, rfl⟩ := h2
    exact .inr ⟨es', u, w, rfl, h1, he⟩

/-- A vertex of a walk splits it. -/
theorem IsWalk.split_at {s t x : Nat} {es : List Edge} (h : IsWalk E s t es) (hx : x ∈ verts s es) :
    ∃ a b, es = a ++ b ∧ IsWalk E s x a ∧ IsWalk E x t b := by
  induction es generalizing s with
  | nil =>
    simp only [verts, List.map_nil, List.mem_singleton] at hx
    subst hx; exact ⟨[], [], rfl, rfl, h⟩
  | cons e es ih =>
    by_cases hxs : x = s
    · subst hxs; exact ⟨[], e :: es, rfl, rfl, h⟩
    · have hx' : x ∈ verts e.2.1 es := by
        simp only [verts, List.map_cons, List.mem_cons] at hx ⊢
        rcases hx with hx | hx
        · exact absurd hx hxs
        · exact hx
      obtain ⟨a, b, rfl, h1, h2⟩ := ih h.2.2 hx'
      exact ⟨e :: a, b, rfl, ⟨h.1, h.2.1, h1⟩, h2⟩

/-- A walk that is not a path contains a cycle. -/
theorem IsWalk.cycle_of_not_nodup {s t : Nat} {es : List Edge} (h : IsWalk E s t es)
    (hn : ¬ (verts s es).Nodup) :
    ∃ a c b x, es = a ++ c ++ b ∧ c ≠ [] ∧ IsWalk E s x a ∧ IsWalk E x x c ∧ IsWalk E x t b := by
  induction es generalizing s with
  | nil => exact absurd (by simp [verts]) hn
  | cons e es ih =>
    have hv : verts s (e :: es) = s :: verts e.2.1 es := rfl
    rw [hv, List.nodup_cons] at hn
    by_cases hs : s ∈ verts e.2.1 es
    · obtain ⟨a, b, rfl, h1, h2⟩ := h.2.2.split_at hs
      exact ⟨[], e :: a, b, s, by simp, by simp, rfl, ⟨h.1, h.2.1, h1⟩, h2⟩
    · have hn' : ¬ (verts e.2.1 es).Nodup := fun hd => hn ⟨hs, hd⟩
      obtain ⟨a, c, b, x, rfl, hc, h1, h2, h3⟩ := ih h.2.2 hn'
      exact ⟨e :: a, c, b, x, by simp, hc, ⟨h.1, h.2.1, h1⟩, h2, h3⟩

/-- Without reachable cycles of negative cost, a walk from `s` shortens to a path that costs at
most as much. -/
theorem exists_path_le {s : Nat}
    (hnc : ∀ x c, Reachable E s x → c ≠ [] → IsWalk E x x c → 0 ≤ cost c) :
    ∀ {t : Nat} (es : List Edge), IsWalk E s t es → ∃ ps, IsPath E s t ps ∧ cost ps ≤ cost es := by
  intro t es
  induction hl : es.length using Nat.strongRecOn generalizing es with
  | _ n ih =>
    intro h
    by_cases hd : (verts s es).Nodup
    · exact ⟨es, ⟨h, hd⟩, Int.le_refl _⟩
    · obtain ⟨a, c, b, x, rfl, hc, h1, h2, h3⟩ := h.cycle_of_not_nodup hd
      have hcost := hnc x c ⟨a, h1⟩ hc h2
      have hlen : (a ++ b).length < n := by
        rw [← hl]; simp only [List.length_append]
        have : 0 < c.length := List.length_pos_iff.2 hc
        omega
      obtain ⟨ps, hp, hle⟩ := ih _ hlen (a ++ b) rfl (h1.append h3)
      exact ⟨ps, hp, by simp only [cost_append] at hle ⊢; omega⟩

/-- A walk of least cost from `s` to `t` shortens to a path of the same cost. -/
theorem exists_path_of_min {s : Nat} :
    ∀ {t : Nat} (es : List Edge), IsWalk E s t es → (∀ es', IsWalk E s t es' → cost es ≤ cost es') →
      ∃ ps, IsPath E s t ps ∧ cost ps = cost es := by
  intro t es
  induction hl : es.length using Nat.strongRecOn generalizing es with
  | _ n ih =>
    intro h hmin
    by_cases hd : (verts s es).Nodup
    · exact ⟨es, ⟨h, hd⟩, rfl⟩
    · obtain ⟨a, c, b, x, rfl, hc, h1, h2, h3⟩ := h.cycle_of_not_nodup hd
      have htwice := hmin (a ++ c ++ c ++ b) (((h1.append h2).append h2).append h3)
      have honce := hmin (a ++ b) (h1.append h3)
      simp only [cost_append] at htwice honce
      have hlen : (a ++ b).length < n := by
        rw [← hl]; simp only [List.length_append]
        have : 0 < c.length := List.length_pos_iff.2 hc
        omega
      have hmin' : ∀ es', IsWalk E s t es' → cost (a ++ b) ≤ cost es' := fun es' h' => by
        have := hmin es' h'; simp only [cost_append] at this ⊢; omega
      obtain ⟨ps, hp, heq⟩ := ih _ hlen (a ++ b) rfl (h1.append h3) hmin'
      exact ⟨ps, hp, by simp only [cost_append] at heq ⊢; omega⟩

/-- A list of distinct naturals below `n` has at most `n` elements. -/
theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero => intro l _ h; cases l with
    | nil => exact Nat.le_refl _
    | cons x _ => exact absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | succ k ih =>
    intro l hd h
    by_cases hk : k ∈ l
    · have hlt : ∀ x ∈ l.erase k, x < k := by
        intro x hx
        rw [hd.mem_erase_iff] at hx
        have := h x hx.2; have := hx.1; omega
      have := ih _ (hd.erase k) hlt
      rw [List.length_erase_of_mem hk] at this
      omega
    · have := ih l hd fun x hx => by
        have := h x hx
        have : x ≠ k := fun e => hk (e ▸ hx)
        omega
      omega

theorem IsWalk.verts_lt {n s t : Nat} {es : List Edge} (hE : ∀ u v w, E u v w → u < n ∧ v < n)
    (hs : s < n) (h : IsWalk E s t es) : ∀ x ∈ verts s es, x < n := by
  induction es generalizing s with
  | nil => intro x hx; simp only [verts, List.map_nil, List.mem_singleton] at hx; subst hx; exact hs
  | cons e es ih =>
    intro x hx
    have hv : verts s (e :: es) = s :: verts e.2.1 es := rfl
    rw [hv, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hs
    · exact ih (hE _ _ _ h.2.1).2 h.2.2 x hx

/-- A path on the vertices `0, …, n - 1` has fewer than `n` edges. -/
theorem IsPath.length_lt {n s t : Nat} {ps : List Edge} (hE : ∀ u v w, E u v w → u < n ∧ v < n)
    (hs : s < n) (h : IsPath E s t ps) : ps.length < n := by
  have := nodup_length_le n _ h.2 (h.1.verts_lt hE hs)
  simp only [verts, List.length_cons, List.length_map] at this
  omega

/-! ## Distances -/

/-- Each known distance is the cost of a walk from `s`. -/
def Sound (E : Nat → Nat → Int → Prop) (s : Nat) (D : Nat → Option Int) : Prop :=
  ∀ v c, D v = some c → ∃ es, IsWalk E s v es ∧ cost es = c

/-- Each distance is known and at most the cost of every walk from `s` of at most `k` edges. -/
def UpTo (E : Nat → Nat → Int → Prop) (s : Nat) (D : Nat → Option Int) (k : Nat) : Prop :=
  ∀ v es, IsWalk E s v es → es.length ≤ k → ∃ c, D v = some c ∧ c ≤ cost es

/-- No edge lowers a distance: `D v ≤ D u + w` for every edge `u → v` of weight `w`. -/
def Relaxed (E : Nat → Nat → Int → Prop) (D : Nat → Option Int) : Prop :=
  ∀ u v w, E u v w → ∀ a, D u = some a → ∃ b, D v = some b ∧ b ≤ a + w

/-- Relaxed distances at most `0` at the source bound the cost of every walk from it. -/
theorem Relaxed.le_cost {s : Nat} {D : Nat → Option Int} (hr : Relaxed E D) (c₀ : Int) (hs : D s = some c₀)
    (h0 : c₀ ≤ 0) : ∀ v es, IsWalk E s v es → ∃ c, D v = some c ∧ c ≤ cost es := by
  intro v es
  induction hl : es.length generalizing v es with
  | zero =>
    intro h
    cases es with
    | nil => cases h; exact ⟨c₀, hs, by simpa using h0⟩
    | cons _ _ => cases hl
  | succ k ih =>
    intro h
    rcases h.snoc_cases with ⟨rfl, -⟩ | ⟨es', u, w, rfl, h1, he⟩
    · cases hl
    · obtain ⟨a, ha, hle⟩ := ih u es' (by simp at hl; omega) h1
      obtain ⟨b, hb, hb'⟩ := hr u v w he a ha
      exact ⟨b, hb, by simp only [cost_append, cost_cons, cost_nil]; omega⟩

/-- Relaxed sound distances, at most `0` at the source, are the least costs of walks from it:
`D v` is `none` exactly when `v` is unreachable, and otherwise the cost of a walk to `v` that no
walk to `v` undercuts, which a path to `v` achieves. -/
theorem shortest_of_relaxed {s : Nat} {D : Nat → Option Int} (hr : Relaxed E D) (hso : Sound E s D) (c₀ : Int)
    (hs : D s = some c₀) (h0 : c₀ ≤ 0) (v : Nat) :
    (D v = none ↔ ¬ Reachable E s v) ∧ ∀ c, D v = some c →
      (∃ es, IsWalk E s v es ∧ cost es = c) ∧ (∀ es, IsWalk E s v es → c ≤ cost es) ∧
        ∃ ps, IsPath E s v ps ∧ cost ps = c := by
  have hle := hr.le_cost c₀ hs h0
  refine ⟨⟨fun hn ⟨es, h⟩ => ?_, fun hn => ?_⟩, fun c hc => ?_⟩
  · obtain ⟨c, hc, -⟩ := hle v es h; rw [hn] at hc; cases hc
  · cases hv : D v with
    | none => rfl
    | some c => obtain ⟨es, h, -⟩ := hso v c hv; exact absurd ⟨es, h⟩ hn
  · obtain ⟨es, h, rfl⟩ := hso v c hc
    have hmin : ∀ es', IsWalk E s v es' → cost es ≤ cost es' := fun es' h' => by
      obtain ⟨c', hc', hle'⟩ := hle v es' h'; rw [hc] at hc'; cases hc'; exact hle'
    exact ⟨⟨es, h, rfl⟩, hmin, exists_path_of_min es h hmin⟩

/-- A cycle repeated `k` times. -/
theorem IsWalk.repeat {x : Nat} {c : List Edge} (h : IsWalk E x x c) :
    ∀ k : Nat, IsWalk E x x (List.replicate k c).flatten ∧ cost (List.replicate k c).flatten = k * cost c := by
  intro k
  induction k with
  | zero => exact ⟨rfl, by simp⟩
  | succ k ih =>
    refine ⟨by rw [List.replicate_succ, List.flatten_cons]; exact h.append ih.1, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, cost_append, ih.2, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Under relaxed distances, at most `0` at the source, no cycle of negative cost is reachable:
going around it would undercut the distance of its vertices. -/
theorem Relaxed.not_negCycle {s : Nat} {D : Nat → Option Int} (hr : Relaxed E D) (c₀ : Int) (hs : D s = some c₀)
    (h0 : c₀ ≤ 0) : ¬ NegCycle E s := by
  rintro ⟨x, c, ⟨a, ha⟩, -, hc, hneg⟩
  have hle := hr.le_cost c₀ hs h0
  obtain ⟨d, hd, hda⟩ := hle x a ha
  let k := (cost a - d).toNat + 1
  obtain ⟨hk, hkc⟩ := hc.repeat k
  obtain ⟨d', hd', hle'⟩ := hle x _ (ha.append hk)
  rw [hd] at hd'; cases hd'
  rw [cost_append, hkc] at hle'
  have : (k : Int) * cost c ≤ (k : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-- On vertices `0, …, n - 1`, sound distances that bound every walk of fewer than `n` edges and
an edge `u → v` that lowers `D v` below `D u + w` show a cycle of negative cost reachable from the
source. -/
theorem negCycle_of_violation {n s : Nat} {D : Nat → Option Int} (hE : ∀ u v w, E u v w → u < n ∧ v < n)
    (hs : s < n) (hso : Sound E s D) (hup : UpTo E s D (n - 1)) {u v : Nat} {w a : Int} (he : E u v w)
    (ha : D u = some a) (hv : ∀ b, D v = some b → a + w < b) : NegCycle E s := by
  refine Classical.byContradiction fun hn => ?_
  have hnc : ∀ x c, Reachable E s x → c ≠ [] → IsWalk E x x c → 0 ≤ cost c := by
    intro x c hx hc h
    refine Classical.byContradiction fun hneg => hn ⟨x, c, hx, hc, h, ?_⟩
    omega
  obtain ⟨es, h, rfl⟩ := hso u a ha
  obtain ⟨ps, hp, hle⟩ := exists_path_le hnc (es ++ [(u, v, w)]) (h.snoc he)
  have hlen := hp.length_lt hE hs
  obtain ⟨b, hb, hb'⟩ := hup v ps hp.1 (by omega)
  have := hv b hb
  simp only [cost_append, cost_cons, cost_nil] at hle
  omega

/-! ## Relaxation steps -/

/-- `D u + w` in the extended integers. -/
def addE (a : Option Int) (w : Int) : Option Int := a.map (· + w)

/-- `a < b` in the extended integers, `none` the largest. -/
def ltE : Option Int → Option Int → Bool
  | some a, some b => decide (a < b)
  | some _, none => true
  | none, _ => false

/-- One relaxation of the edge `u → v` of weight `w`: `D v` becomes `D u + w` where that is smaller. -/
def relax (D : Nat → Option Int) (u v : Nat) (w : Int) : Nat → Option Int :=
  if ltE (addE (D u) w) (D v) then fun x => if x = v then addE (D u) w else D x else D

/-- Relaxing keeps the distances sound. -/
theorem Sound.relax {s : Nat} {D : Nat → Option Int} (h : Sound E s D) {u v : Nat} {w : Int} (he : E u v w) :
    Sound E s (relax D u v w) := by
  intro x c hc
  unfold JS.Verify.Lib.relax at hc
  split at hc
  · by_cases hx : x = v
    · subst hx
      simp only [↓reduceIte, addE, Option.map_eq_some_iff] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      obtain ⟨es, hw, rfl⟩ := h u a ha
      exact ⟨es ++ [(u, x, w)], hw.snoc he, by simp⟩
    · simp only [hx, ↓reduceIte] at hc; exact h x c hc
  · exact h x c hc

/-- Relaxing does not raise a distance. -/
theorem relax_mono {D : Nat → Option Int} {u v : Nat} {w : Int} (x : Nat) (c : Int) (hc : D x = some c) :
    ∃ c', relax D u v w x = some c' ∧ c' ≤ c := by
  unfold JS.Verify.Lib.relax
  split
  · rename_i hlt
    by_cases hx : x = v
    · subst hx
      simp only [↓reduceIte]
      rw [hc] at hlt
      cases hu : D u with
      | none => rw [hu] at hlt; simp [addE, ltE] at hlt
      | some a =>
        rw [hu] at hlt
        simp only [addE, Option.map_some, ltE, decide_eq_true_eq] at hlt
        exact ⟨a + w, rfl, Int.le_of_lt hlt⟩
    · simp only [hx, ↓reduceIte, hc]; exact ⟨c, rfl, Int.le_refl c⟩
  · exact ⟨c, hc, Int.le_refl c⟩

/-- After relaxing `u → v`, `D v` is at most `D u + w`. -/
theorem relax_edge {D : Nat → Option Int} {u v : Nat} {w a : Int} (ha : D u = some a) :
    ∃ b, relax D u v w v = some b ∧ b ≤ a + w := by
  unfold JS.Verify.Lib.relax
  split
  · simp only [↓reduceIte, ha, addE, Option.map_some]; exact ⟨a + w, rfl, Int.le_refl _⟩
  · rename_i hlt
    rw [ha] at hlt
    cases hv : D v with
    | none => rw [hv] at hlt; simp [addE, ltE] at hlt
    | some b =>
      rw [hv] at hlt
      simp only [addE, Option.map_some, ltE, decide_eq_true_eq] at hlt
      exact ⟨b, rfl, by omega⟩

/-! ## Distances as Numbers -/

/-- The Number of an extended integer: `+∞` for `none`. -/
def encE : Option Int → Number
  | some c => .ofInt c
  | none => .posInf

theorem posInf_isFinite : Number.posInf.isFinite = false := by decide

theorem Number.eq_of_bits {x y : Number} (h : x.bits = y.bits) : x = y := by
  cases x; cases y; cases h; rfl

theorem ofInt_ne_posInf {a : Int} (ha : a.natAbs ≤ 2^53) : Number.ofInt a ≠ Number.posInf := by
  intro h
  have := Number.isFinite_of_toRat? (Number.toRat?_ofInt a ha)
  rw [h, posInf_isFinite] at this; cases this

theorem add_posInf_ofInt {w : Int} (hw : w.natAbs ≤ 2^53) : Number.add .posInf (.ofInt w) = .posInf := by
  have hf := Number.isFinite_of_toRat? (Number.toRat?_ofInt w hw)
  simp [Number.add, Number.isNaN_ofInt, hf, posInf_isFinite, Number.isNaN_posInf]

theorem lessThan_ofInt_posInf {a : Int} (ha : a.natAbs ≤ 2^53) :
    Number.lessThan (.ofInt a) .posInf = some true := by
  have hne := ofInt_ne_posInf ha
  have hbits : ((Number.ofInt a).bits == Number.posInf.bits) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact hne (Number.eq_of_bits e)
  simp [Number.lessThan, Number.isNaN_ofInt, Number.isNaN_posInf, Number.toRat?_ofInt a ha, Number.toRat?_posInf, hbits]

theorem lessThan_posInf_ofInt {a : Int} (ha : a.natAbs ≤ 2^53) :
    Number.lessThan .posInf (.ofInt a) = some false := by
  have hne := ofInt_ne_posInf ha
  have hbits : (Number.posInf.bits == (Number.ofInt a).bits) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact hne (Number.eq_of_bits e.symm)
  have hn : (Number.posInf == Number.negInf) = false := by decide
  have hp : (Number.ofInt a == Number.posInf) = false := by rw [beq_eq_false_iff_ne]; exact hne
  simp [Number.lessThan, Number.isNaN_ofInt, Number.isNaN_posInf, Number.toRat?_ofInt a ha, Number.toRat?_posInf, hbits,
    hn, hp]

theorem lessThan_posInf_posInf : Number.lessThan .posInf .posInf = some false := by decide

/-- The sum of a distance and a safe weight, when the integer sum is safe. -/
theorem add_encE {a : Option Int} {w : Int} (hw : w.natAbs ≤ 2^53) (ha : ∀ c, a = some c → c.natAbs ≤ 2^53)
    (hs : ∀ c, a = some c → (c + w).natAbs ≤ 2^53) : Number.add (encE a) (.ofInt w) = encE (addE a w) := by
  cases a with
  | none => exact add_posInf_ofInt hw
  | some c => exact Number.add_ofInt c w (ha c rfl) hw (hs c rfl)

/-- The comparison of distances with safe integers. -/
theorem lessThan_encE {a b : Option Int} (ha : ∀ c, a = some c → c.natAbs ≤ 2^53)
    (hb : ∀ c, b = some c → c.natAbs ≤ 2^53) : Number.lessThan (encE a) (encE b) = some (ltE a b) := by
  cases a with
  | none => cases b with
    | none => exact lessThan_posInf_posInf
    | some d => exact lessThan_posInf_ofInt (hb d rfl)
  | some c => cases b with
    | none => exact lessThan_ofInt_posInf (ha c rfl)
    | some d => exact Number.lessThan_ofInt c d (ha c rfl) (hb d rfl)

end JS.Verify.Lib
