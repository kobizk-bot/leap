import JS.Verify
import JS.Verify.Lib

/-!
# Bellman-Ford

`bellmanFord` from TheAlgorithms takes a graph in adjacency lists, `graph[u]` the pairs
`[v, w]` of the edges from `u` to `v` of weight `w`, and a start vertex. It relaxes every edge
`graph.length - 1` times, through `for (const [child, weight] of graph[node])`, and returns the
distances, or `undefined` when an edge can still lower one. `bellmanFord_model` states what the
model returns on a graph whose edges go to its vertices and have integer weights small enough for
binary64 sums of distances to be exact: `undefined` exactly when a cycle of negative cost is
reachable from the start, and otherwise, for each vertex, `Infinity` when it is unreachable and the
least cost of a walk to it, which a path achieves. `bellmanFord_correct` states it for a call of the
deep `bellmanFord` through the generated link.

The proof runs the model with `Runs` and loop invariants over the distances `D`
(`JS.Verify.Lib.Graph`): before round `i` they are sound, bounded by `i` relaxations of every edge,
and relax every walk of at most `i` edges; within a round, also the edges relaxed so far do. The
check keeps the distances and the edges checked so far, which `negCycle_of_violation` and
`shortest_of_relaxed` turn into the result.
-/

namespace TheAlgorithms

verify_ts "../thealgorithms/graph/bellman_ford.ts"

open JS JS.Shallow JS.Verify.Lib

/-! ## Graphs in adjacency lists -/

/-- The edge `j` of the vertex `u`: to `v`, of weight `w`, both safe integers. -/
def EdgeAt (g : Array (Array (Number × Number))) (u j v : Nat) (w : Int) : Prop :=
  ∃ (hu : u < g.size) (hj : j < g[u].size), g[u][j] = (Number.ofNat v, Number.ofInt w) ∧ v ≤ 2^53 ∧ w.natAbs ≤ 2^53

/-- The edges of a graph in adjacency lists. -/
def Edges (g : Array (Array (Number × Number))) (u v : Nat) (w : Int) : Prop := ∃ j, EdgeAt g u j v w

/-- Every edge goes to a vertex of the graph and has an integer weight of magnitude at most `W`. -/
def WellFormed (g : Array (Array (Number × Number))) (W : Nat) : Prop :=
  ∀ u (hu : u < g.size) j (hj : j < g[u].size), ∃ v w, v < g.size ∧ w.natAbs ≤ W ∧ g[u][j] = (.ofNat v, .ofInt w)

/-- The number of edges of the vertices before `u`. -/
def edgesBefore (g : Array (Array (Number × Number))) (u : Nat) : Nat :=
  ((List.range u).map fun k => (g[k]?.map Array.size).getD 0).sum

/-- The number of edges. -/
def edgeCount (g : Array (Array (Number × Number))) : Nat := edgesBefore g g.size

theorem edgesBefore_succ (g : Array (Array (Number × Number))) {u : Nat} (hu : u < g.size) :
    edgesBefore g (u + 1) = edgesBefore g u + g[u].size := by
  simp [edgesBefore, List.range_succ, hu]

theorem edgesBefore_mono (g : Array (Array (Number × Number))) {u u' : Nat} (h : u ≤ u') :
    edgesBefore g u ≤ edgesBefore g u' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [edgesBefore, List.range_succ, List.map_append, List.sum_append] at ih ⊢; omega

/-- The edge `j` of `u` of a well-formed graph, with `W ≤ 2^53`. -/
theorem WellFormed.edgeAt {g : Array (Array (Number × Number))} {W : Nat} (hwf : WellFormed g W) (hW : W ≤ 2^53)
    {u j : Nat} (hu : u < g.size) (hj : j < g[u].size) (hn : g.size ≤ 2^53) :
    ∃ v w, v < g.size ∧ w.natAbs ≤ W ∧ g[u][j] = (.ofNat v, .ofInt w) ∧ EdgeAt g u j v w := by
  obtain ⟨v, w, hv, hw, he⟩ := hwf u hu j hj
  exact ⟨v, w, hv, hw, he, hu, hj, he, by omega, by omega⟩

theorem EdgeAt.lt {g : Array (Array (Number × Number))} {W : Nat} (hwf : WellFormed g W) (hn : g.size ≤ 2^53)
    (hW : W ≤ 2^53) {u j v : Nat} {w : Int} (h : EdgeAt g u j v w) : u < g.size ∧ v < g.size ∧ w.natAbs ≤ W := by
  obtain ⟨hu, hj, he, hv, hw⟩ := h
  obtain ⟨v', w', hv', hw', he'⟩ := hwf u hu j hj
  rw [he] at he'
  obtain ⟨h1, h2⟩ := Prod.mk.inj he'
  rw [Number.ofNat_eq_ofInt, Number.ofNat_eq_ofInt, Number.ofInt_inj (by omega) (by omega)] at h1
  rw [Number.ofInt_inj (by omega) (by omega)] at h2
  exact ⟨hu, by omega, by rw [h2]; exact hw'⟩

theorem Edges.lt {g : Array (Array (Number × Number))} {W : Nat} (hwf : WellFormed g W) (hn : g.size ≤ 2^53)
    (hW : W ≤ 2^53) {u v : Nat} {w : Int} (h : Edges g u v w) : u < g.size ∧ v < g.size := by
  obtain ⟨j, h⟩ := h
  exact ⟨(h.lt hwf hn hW).1, (h.lt hwf hn hW).2.1⟩

/-! ## Distances as arrays of Numbers -/

theorem posInf_bits : ({ bits := 0x7ff0000000000000 } : Number) = .posInf := rfl

/-- The array `d` of `n` Numbers holds the distances `D`, which are unknown beyond it. -/
def DistAt (d : Array Number) (n : Nat) (D : Nat → Option Int) : Prop :=
  d.size = n ∧ (∀ v, v < n → d[v]! = encE (D v)) ∧ ∀ v, n ≤ v → D v = none

/-- The distances are integers of magnitude at most `K`. -/
def Bnd (D : Nat → Option Int) (K : Nat) : Prop := ∀ v c, D v = some c → c.natAbs ≤ K

theorem DistAt.init {n s₀ : Nat} (hs : s₀ < n) :
    DistAt ((Array.replicate n Number.posInf).set! s₀ (Number.ofInt 0)) n (fun v => if v = s₀ then some 0 else none) := by
  refine ⟨by simp, fun v hv => ?_, fun v hv => by simp only [show v ≠ s₀ by omega, ↓reduceIte]⟩
  by_cases h : v = s₀
  · subst h; rw [getElem!_set!_self _ (by simpa using hs)]; simp [encE]
  · rw [getElem!_set!_ne _ (Ne.symm h), getElem!_replicate hv]; simp [h, encE]

theorem DistAt.get {d : Array Number} {n : Nat} {D : Nat → Option Int} (h : DistAt d n D) {v : Nat} (hv : v < n) :
    d[v]! = encE (D v) := h.2.1 v hv

theorem DistAt.relax {d : Array Number} {n : Nat} {D : Nat → Option Int} (h : DistAt d n D) {u v : Nat} {w : Int}
    (hv : v < n) (hlt : ltE (addE (D u) w) (D v) = true) :
    DistAt (d.set! v (encE (addE (D u) w))) n (relax D u v w) := by
  obtain ⟨hs, hg, ho⟩ := h
  refine ⟨by simp [hs], fun x hx => ?_, fun x hx => ?_⟩
  · simp only [JS.Verify.Lib.relax, hlt, ↓reduceIte]
    by_cases hxv : x = v
    · subst hxv; simp only [↓reduceIte]; exact getElem!_set!_self d (by omega) _
    · simp only [hxv, ↓reduceIte]; rw [getElem!_set!_ne d (Ne.symm hxv)]; exact hg x hx
  · simp only [JS.Verify.Lib.relax, hlt, ↓reduceIte, show x ≠ v by omega]; exact ho x hx

theorem Bnd.mono {D : Nat → Option Int} {K K' : Nat} (h : Bnd D K) (hk : K ≤ K') : Bnd D K' :=
  fun v c hc => Nat.le_trans (h v c hc) hk

theorem Bnd.relax {D : Nat → Option Int} {K W : Nat} (h : Bnd D K) {u v : Nat} {w : Int} (hw : w.natAbs ≤ W) :
    Bnd (JS.Verify.Lib.relax D u v w) (K + W) := by
  intro x c hc
  unfold JS.Verify.Lib.relax at hc
  split at hc
  · by_cases hx : x = v
    · simp only [hx, ↓reduceIte, addE, Option.map_eq_some_iff] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      have := h u a ha; omega
    · simp only [hx, ↓reduceIte] at hc; have := h x c hc; omega
  · have := h x c hc; omega

theorem UpTo.relax {E : Nat → Nat → Int → Prop} {s : Nat} {D : Nat → Option Int} {k : Nat} (h : UpTo E s D k)
    (u v : Nat) (w : Int) : UpTo E s (JS.Verify.Lib.relax D u v w) k := by
  intro x es hw hl
  obtain ⟨c, hc, hle⟩ := h x es hw hl
  obtain ⟨c', hc', hle'⟩ := relax_mono (u := u) (v := v) (w := w) x c hc
  exact ⟨c', hc', by omega⟩

/-- The edges `j` of the vertices `u` with `P u j` are relaxed for every walk of at most `k`
edges to `u`. -/
def Done (g : Array (Array (Number × Number))) (s : Nat) (D : Nat → Option Int) (k : Nat) (P : Nat → Nat → Prop) :
    Prop :=
  ∀ u j v w, EdgeAt g u j v w → P u j → ∀ es, IsWalk (Edges g) s u es → es.length ≤ k →
    ∃ c, D v = some c ∧ c ≤ cost es + w

theorem Done.relax {g : Array (Array (Number × Number))} {s : Nat} {D : Nat → Option Int} {k : Nat}
    {P : Nat → Nat → Prop} (h : Done g s D k P) (u' v' : Nat) (w' : Int) : Done g s (JS.Verify.Lib.relax D u' v' w') k P := by
  intro u j v w he hp es hw hl
  obtain ⟨c, hc, hle⟩ := h u j v w he hp es hw hl
  obtain ⟨c', hc', hle'⟩ := relax_mono (u := u') (v := v') (w := w') v c hc
  exact ⟨c', hc', by omega⟩

theorem Done.extend {g : Array (Array (Number × Number))} {s : Nat} {D : Nat → Option Int} {k : Nat}
    {P : Nat → Nat → Prop} (h : Done g s D k P) (hup : UpTo (Edges g) s D k) {u j v : Nat} {w : Int}
    (he : EdgeAt g u j v w) : Done g s (JS.Verify.Lib.relax D u v w) k (fun u' j' => P u' j' ∨ (u' = u ∧ j' = j)) := by
  intro u' j' v' w' he' hp es hw hl
  rcases hp with hp | ⟨rfl, rfl⟩
  · exact h.relax u v w u' j' v' w' he' hp es hw hl
  · obtain ⟨hu, hj, hx, hv, hw1⟩ := he
    obtain ⟨_, _, hx', hv', hw2⟩ := he'
    rw [hx] at hx'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx'
    rw [Number.ofNat_eq_ofInt, Number.ofNat_eq_ofInt, Number.ofInt_inj (by omega) (by omega)] at h1
    rw [Number.ofInt_inj hw1 hw2] at h2
    obtain rfl : v = v' := by omega
    subst h2
    obtain ⟨a, ha, hle⟩ := hup u' es hw hl
    obtain ⟨b, hb, hb'⟩ := relax_edge (v := v) (w := w) ha
    exact ⟨b, hb, by omega⟩

theorem UpTo.succ {g : Array (Array (Number × Number))} {W : Nat} (hwf : WellFormed g W) (hn : g.size ≤ 2^53)
    (hW : W ≤ 2^53) {s : Nat} {D : Nat → Option Int} {k : Nat} (h : UpTo (Edges g) s D k)
    (hd : Done g s D k (fun u _ => u < g.size)) : UpTo (Edges g) s D (k + 1) := by
  intro v es hw hl
  by_cases hle : es.length ≤ k
  · exact h v es hw hle
  rcases hw.snoc_cases with ⟨rfl, rfl⟩ | ⟨es', u, w, rfl, h1, ⟨j, he⟩⟩
  · simp at hle
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl hle
    obtain ⟨c, hc, hc'⟩ := hd u j v w he (he.lt hwf hn hW).1 es' h1 (by omega)
    exact ⟨c, hc, by simp only [cost_append, cost_cons, cost_nil]; omega⟩

/-- The edges `j` of the vertices `u` with `P u j` do not lower a distance. -/
def Checked (g : Array (Array (Number × Number))) (D : Nat → Option Int) (P : Nat → Nat → Prop) : Prop :=
  ∀ u j v w, EdgeAt g u j v w → P u j → ltE (addE (D u) w) (D v) = false

theorem Checked.relaxed {g : Array (Array (Number × Number))} {W : Nat} (hwf : WellFormed g W) (hn : g.size ≤ 2^53)
    (hW : W ≤ 2^53) {D : Nat → Option Int} (h : Checked g D (fun u _ => u < g.size)) : Relaxed (Edges g) D := by
  intro u v w ⟨j, he⟩ a ha
  have := h u j v w he (he.lt hwf hn hW).1
  rw [ha] at this
  cases hv : D v with
  | none => rw [hv] at this; simp [addE, ltE] at this
  | some b => rw [hv] at this; simp [addE, ltE] at this; exact ⟨b, rfl, by omega⟩

/-- What `bellmanFord` returns on a graph: `undefined` when a cycle of negative cost is reachable
from the start; otherwise no such cycle is, and the distance of each vertex is `Infinity` when it is
unreachable and the least cost of a walk to it otherwise, which a path achieves. -/
def BFResult (g : Array (Array (Number × Number))) (start : Int) : Option (Array Number) → Prop
  | none => NegCycle (Edges g) start.toNat
  | some d => ¬ NegCycle (Edges g) start.toNat ∧ d.size = g.size ∧ ∀ v, v < g.size →
      (d[v]! = .posInf ∧ ¬ Reachable (Edges g) start.toNat v) ∨
      ∃ c : Int, d[v]! = .ofInt c ∧ (∃ es, IsWalk (Edges g) start.toNat v es ∧ cost es = c) ∧
        (∀ es, IsWalk (Edges g) start.toNat v es → c ≤ cost es) ∧
        ∃ ps, IsPath (Edges g) start.toNat v ps ∧ cost ps = c

theorem relax_count {n m i e : Nat} (hi : i + 2 ≤ n) (he : e ≤ m) : i * m + e ≤ n * (m + 1) := by
  have h1 : i * m + e ≤ (i + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (i + 1) * m ≤ n * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem check_count {n m : Nat} (hn : 1 ≤ n) : (n - 1) * m + 1 ≤ n * (m + 1) := by
  have : n * (m + 1) = (n - 1) * m + m + n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem relax_ltE {D : Nat → Option Int} {u v : Nat} {w : Int} (h : ltE (addE (D u) w) (D v) = false) :
    relax D u v w = D := by
  simp [JS.Verify.Lib.relax, h]

theorem lt_encE {a b : Option Int} (ha : ∀ c, a = some c → c.natAbs ≤ 2^53)
    (hb : ∀ c, b = some c → c.natAbs ≤ 2^53) : JS.Shallow.lt (encE a) (encE b) = ltE a b := by
  simp [JS.Shallow.lt, lessThan_encE ha hb]

theorem gt_encE {a b : Option Int} (ha : ∀ c, a = some c → c.natAbs ≤ 2^53)
    (hb : ∀ c, b = some c → c.natAbs ≤ 2^53) : JS.Shallow.gt (encE b) (encE a) = ltE a b := by
  simp [JS.Shallow.gt, lessThan_encE ha hb]

/-- A row read through `[k]!` of the graph `g` at a vertex of it. -/
theorem row_get {g : Array (Array (Number × Number))} {k j : Nat} (hk : k < g.size) {a : Array (Number × Number)}
    (ha : a = g[k]!) (hj : j < a.size) : a[j] = g[k][j]'(by rw [ha, getElem!_pos g k hk] at hj; exact hj) := by
  subst ha; simp [getElem!_pos g k hk]

theorem Done.weaken {g : Array (Array (Number × Number))} {s : Nat} {D : Nat → Option Int} {k : Nat}
    {P Q : Nat → Nat → Prop} (h : Done g s D k P) (hq : ∀ u j, Q u j → P u j) : Done g s D k Q :=
  fun u j v w he hp => h u j v w he (hq u j hp)

theorem Checked.weaken {g : Array (Array (Number × Number))} {D : Nat → Option Int}
    {P Q : Nat → Nat → Prop} (h : Checked g D P) (hq : ∀ u j, Q u j → P u j) : Checked g D Q :=
  fun u j v w he hp => h u j v w he (hq u j hp)

/-- Relaxed sound distances that relax every walk of at most `0` edges are what `bellmanFord`
returns. -/
theorem bfResult_of_relaxed {g : Array (Array (Number × Number))} {start : Int} {d : Array Number}
    {D : Nat → Option Int} (hd : DistAt d g.size D) (hso : Sound (Edges g) start.toNat D)
    (hup : UpTo (Edges g) start.toNat D 0) (hr : Relaxed (Edges g) D) : BFResult g start (some d) := by
  obtain ⟨c₀, hc₀, h0⟩ := hup start.toNat [] rfl (Nat.le_refl _)
  simp only [cost_nil] at h0
  refine ⟨hr.not_negCycle c₀ hc₀ h0, hd.1, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := shortest_of_relaxed hr hso c₀ hc₀ h0 v
  rw [hd.get hv]
  cases hD : D v with
  | none => exact .inl ⟨rfl, h1.1 hD⟩
  | some c => exact .inr ⟨c, rfl, h2 c hD⟩

theorem EdgeAt.unique {g : Array (Array (Number × Number))} {u j v v' : Nat} {w w' : Int} (h : EdgeAt g u j v w)
    (h' : EdgeAt g u j v' w') : v = v' ∧ w = w' := by
  obtain ⟨hu, hj, hx, hv, hw⟩ := h
  obtain ⟨_, _, hx', hv', hw'⟩ := h'
  rw [hx] at hx'
  obtain ⟨h1, h2⟩ := Prod.mk.inj hx'
  rw [Number.ofNat_eq_ofInt, Number.ofNat_eq_ofInt, Number.ofInt_inj (by omega) (by omega)] at h1
  rw [Number.ofInt_inj hw hw'] at h2
  exact ⟨by omega, h2⟩

theorem Checked.extend {g : Array (Array (Number × Number))} {D : Nat → Option Int} {P : Nat → Nat → Prop}
    (h : Checked g D P) {u j v : Nat} {w : Int} (he : EdgeAt g u j v w) (hlt : ltE (addE (D u) w) (D v) = false) :
    Checked g D (fun u' j' => P u' j' ∨ (u' = u ∧ j' = j)) := by
  intro u' j' v' w' he' hp
  rcases hp with hp | ⟨rfl, rfl⟩
  · exact h u' j' v' w' he' hp
  · obtain ⟨rfl, rfl⟩ := he.unique he'
    exact hlt

section phases

variable (g : Array (Array (Number × Number))) (start : Int) (W : Nat)

/-- Before round `i` of the relaxation: the distances are sound, bounded by `i` relaxations of
every edge, and relax every walk of at most `i` edges. -/
def OuterInv (s : «bellmanFord».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ 0 ≤ s.i ∧ s.i ≤ g.size - 1 ∧ ∃ D, DistAt s.distances g.size D ∧
    Sound (Edges g) start.toNat D ∧ Bnd D (s.i.toNat * edgeCount g * W) ∧ UpTo (Edges g) start.toNat D s.i.toNat

/-- In round `i`, before the vertex `node`: also the edges of the vertices before it relax every
walk of at most `i` edges. -/
def MidInv (i : Int) (s : «bellmanFord».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ s.i = i ∧ 0 ≤ i ∧ i < g.size - 1 ∧ 0 ≤ s.node ∧ s.node ≤ g.size ∧
    ∃ D, DistAt s.distances g.size D ∧ Sound (Edges g) start.toNat D ∧
      Bnd D ((i.toNat * edgeCount g + edgesBefore g s.node.toNat) * W) ∧ UpTo (Edges g) start.toNat D i.toNat ∧
      Done g start.toNat D i.toNat (fun u _ => u < s.node.toNat)

/-- In round `i`, at the edge `j` of the vertex `node`. -/
def RowInv (i node : Int) (j : Nat) (s : «bellmanFord».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ s.i = i ∧ s.node = node ∧ 0 ≤ i ∧ i < g.size - 1 ∧ 0 ≤ node ∧ node < g.size ∧
    ∃ D, DistAt s.distances g.size D ∧ Sound (Edges g) start.toNat D ∧
      Bnd D ((i.toNat * edgeCount g + edgesBefore g node.toNat + j) * W) ∧ UpTo (Edges g) start.toNat D i.toNat ∧
      Done g start.toNat D i.toNat (fun u j' => u < node.toNat ∨ (u = node.toNat ∧ j' < j))

/-- After the relaxation: the distances relax every walk of fewer than `g.size` edges. -/
def Relaxing (s : «bellmanFord».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ ∃ D, DistAt s.distances g.size D ∧ Sound (Edges g) start.toNat D ∧
    Bnd D ((g.size - 1) * edgeCount g * W) ∧ UpTo (Edges g) start.toNat D (g.size - 1)

/-- The check, before the vertex `node`: no edge of a vertex before it lowers a distance. -/
def CheckInv (s : «bellmanFord».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ 0 ≤ s.node ∧ s.node ≤ g.size ∧ ∃ D, DistAt s.distances g.size D ∧
    Sound (Edges g) start.toNat D ∧ Bnd D ((g.size - 1) * edgeCount g * W) ∧ UpTo (Edges g) start.toNat D (g.size - 1) ∧
    Checked g D (fun u _ => u < s.node.toNat)

/-- The check at the edge `j` of the vertex `node`. -/
def CheckRow (node : Int) (j : Nat) (s : «bellmanFord».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ s.node = node ∧ 0 ≤ node ∧ node < g.size ∧ ∃ D, DistAt s.distances g.size D ∧
    Sound (Edges g) start.toNat D ∧ Bnd D ((g.size - 1) * edgeCount g * W) ∧ UpTo (Edges g) start.toNat D (g.size - 1) ∧
    Checked g D (fun u j' => u < node.toNat ∨ (u = node.toNat ∧ j' < j))

end phases

set_option maxRecDepth 100000 in
theorem bellmanFord_runs (g : Array (Array (Number × Number))) (start : Int) (W : Nat)
    (hs : 0 ≤ start ∧ start < g.size) (hsz : g.size ≤ 4294967295) (hwf : WellFormed g W)
    (hb : g.size * (edgeCount g + 1) * W ≤ 2^53) :
    Runs «bellmanFord».body (· = ⟨g, start, #[], 0, 0, .posZero, .posZero, .posZero⟩) (fun _ => False)
      (fun r _ => BFResult g start r) := by
  have hn1 : 1 ≤ g.size := by omega
  have hW : W ≤ 2^53 := by
    have : W ≤ g.size * (edgeCount g + 1) * W := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    omega
  unfold «bellmanFord».body
  refine Runs.seq (Q := fun s => s.graph = g ∧ s.start = start ∧ s.distances = Array.replicate g.size .posInf)
    (Runs.step ?_) ?_
  · rintro s rfl
    simp only [fillA, JS.Shallow.len, bind_some', Option.map_eq_some_iff]
    refine ⟨_, ⟨Array.replicate g.size .posInf, ?_, rfl⟩, rfl, rfl, rfl⟩
    have hb32 : (0 : Int) ≤ g.size ∧ (g.size : Int) < 2^32 := by omega
    simp only [hb32, and_self, ↓reduceIte, Int.toNat_natCast, posInf_bits]
  refine Runs.seq (Q := fun s => s.graph = g ∧ s.start = start ∧
      DistAt s.distances g.size (fun v => if v = start.toNat then some 0 else none)) (Runs.step ?_) ?_
  · rintro s ⟨hg, hst, hd⟩
    have hup := upd_int (a := Array.replicate g.size Number.posInf) hs.1 (by simpa using hs.2) (Number.ofInt 0)
    simp only [hst, hd, bind_some', map_some', hup]
    exact ⟨_, rfl, hg, rfl, DistAt.init (by omega)⟩
  refine Runs.seq (Q := Relaxing g start W) ?_ ?_
  · refine Runs.seq (Q := OuterInv g start W) (Runs.step ?_) ?_
    · rintro s ⟨hg, hst, hd⟩
      refine ⟨_, map_some' _ _, hg, hst, Int.le_refl _, show (0 : Int) ≤ (g.size : Int) - 1 by omega, _, hd, ?_, ?_, ?_⟩
      · intro v c hc
        by_cases hv : v = start.toNat
        · subst hv; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc; exact ⟨[], rfl, rfl⟩
        · simp [hv] at hc
      · intro v c hc
        by_cases hv : v = start.toNat
        · simp only [hv, ↓reduceIte, Option.some.injEq] at hc; subst hc; simp
        · simp [hv] at hc
      · intro v es hw hl
        cases es with
        | nil => cases hw; exact ⟨0, by simp, by simp⟩
        | cons _ _ => simp at hl
    · refine Runs.mono (Runs.forLoop ?_ ?_) (fun _ h => h) (fun s hs => ?_) (fun _ _ h => h)
      · rintro s ⟨hg, -⟩
        simp only [hg, JS.Shallow.len, bind_some', isub_of (show ((g.size : Int) - 1).natAbs ≤ 2^53 by omega)]
        exact ⟨_, rfl⟩
      · intro s₀ s hs
        obtain ⟨rfl, ⟨hg, hst, hi0, hi1, D, hd, hso, hbd, hup⟩, hc⟩ := hs
        simp only [hg, JS.Shallow.len, bind_some', isub_of (show ((g.size : Int) - 1).natAbs ≤ 2^53 by omega),
          Option.some.injEq, decide_eq_true_eq] at hc
        refine Runs.seq (P := (· = s)) (Q := fun s' => MidInv g start W s.i s' ∧ ¬ s'.node < g.size) ?_ (Runs.step ?_) s rfl
        · refine Runs.seq (Runs.seq (Q := MidInv g start W s.i) (Runs.step ?_) ?_) Runs.skip
          · rintro s' rfl
            refine ⟨_, map_some' _ _, hg, hst, rfl, hi0, hc, Int.le_refl _, show (0 : Int) ≤ g.size by omega, D, hd, hso,
              ?_, hup, ?_⟩
            · simpa [edgesBefore] using hbd
            · intro u j v w _ hu; simp at hu
          · refine Runs.mono (Runs.forLoop ?_ ?_) (fun _ h => h) (fun s hs => ?_) (fun _ _ h => h)
            · rintro s ⟨hg, -⟩
              simp only [hg, JS.Shallow.len, bind_some']
              exact ⟨_, rfl⟩
            · intro t₁ t ht
              obtain ⟨rfl, ⟨hg, hst, hi, hi0, hi1, hn0, hn1, D, hd, hso, hbd, hup, hdone⟩, hc⟩ := ht
              simp only [hg, JS.Shallow.len, bind_some', Option.some.injEq, decide_eq_true_eq] at hc
              have hk : rowKey t.graph t.node = some t.node.toNat := by
                simp only [rowKey, hg, hn0, true_and]; rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
              have hnode : t.node.toNat < g.size := by omega
              refine Runs.seq (P := (· = t)) (Q := fun t' => RowInv g start W s.i t.node g[t.node.toNat]!.size t')
                (Runs.seq (Runs.bindLift ?_) Runs.skip) (Runs.step ?_) t rfl
              · rintro t' rfl
                refine ⟨t'.node.toNat, by simp only [bind_some', hk], ?_⟩
                refine Runs.mono (Runs.forOf₀ (I := fun j u => RowInv g start W s.i t'.node j u) ?_)
                  (fun u h => by
                    subst h
                    exact ⟨hg, hst, hi, rfl, hi0, hi1, hn0, hc, D, hd, hso, by simpa using hbd, hup,
                      fun u j v w he hp => hdone u j v w he (by rcases hp with hp | ⟨_, hp⟩; exact hp; omega)⟩)
                  (fun u h => ?_) (fun _ _ h => h)
                · intro j u hu hj
                  obtain ⟨hg₂, hst₂, hi₂, hn₂, hi0₂, hi1₂, hn0₂, hn1₂, D₂, hd₂, hso₂, hbd₂, hup₂, hdone₂⟩ := hu
                  have hk₂ : t'.node.toNat < g.size := by omega
                  have hj' : j < g[t'.node.toNat].size := by
                    have := hj; rw [hg₂, getElem!_pos g _ hk₂] at this; exact this
                  obtain ⟨v, w, hv, hw, hgj, he⟩ := hwf.edgeAt hW hk₂ hj' (by omega)
                  have hrow : (u.graph[t'.node.toNat]!)[j] = (Number.ofNat v, Number.ofInt w) :=
                    (row_get hk₂ (by rw [hg₂]) hj).trans hgj
                  -- bounds
                  have hm : edgesBefore g t'.node.toNat + j + 1 ≤ edgeCount g := by
                    have := edgesBefore_succ g hk₂
                    have := edgesBefore_mono g (show t'.node.toNat + 1 ≤ g.size by omega)
                    simp only [edgeCount]; omega
                  have hK : (s.i.toNat * edgeCount g + edgesBefore g t'.node.toNat + j) * W + W ≤ 2^53 := by
                    have := relax_count (n := g.size) (m := edgeCount g) (i := s.i.toNat)
                      (e := edgesBefore g t'.node.toNat + j + 1) (by omega) hm
                    have := Nat.mul_le_mul_right W this
                    rw [show (s.i.toNat * edgeCount g + edgesBefore g t'.node.toNat + j) * W + W =
                      (s.i.toNat * edgeCount g + (edgesBefore g t'.node.toNat + j + 1)) * W by
                      simp only [Nat.add_mul, Nat.one_mul]; omega]
                    omega
                  have hbn : ∀ x c, D₂ x = some c → c.natAbs ≤ 2^53 := fun x c hc => by
                    have := hbd₂ x c hc; omega
                  have hd0 : u.distances.size = g.size := hd₂.1
                  have hnd : u.distances[t'.node.toNat]! = encE (D₂ t'.node.toNat) := hd₂.get hk₂
                  have hvd : u.distances[v]! = encE (D₂ v) := hd₂.get hv
                  have hnew : Number.add (encE (D₂ t'.node.toNat)) (Number.ofInt w) = encE (addE (D₂ t'.node.toNat) w) :=
                    add_encE (by omega) (hbn _) (fun c hc => by have := hbd₂ _ c hc; omega)
                  have hbnew : ∀ c, addE (D₂ t'.node.toNat) w = some c → c.natAbs ≤ 2^53 := by
                    intro c hc; simp only [addE, Option.map_eq_some_iff] at hc
                    obtain ⟨a, ha, rfl⟩ := hc; have := hbd₂ _ a ha; omega
                  have hread_n := read_int (a := u.distances) (k := t'.node) hn0₂ (by omega) (by omega)
                  have hread_v := read_int (a := u.distances) (k := (v : Int)) (by omega) (by omega) (by omega)
                  have htoInt : toIntP (Number.ofNat v) = some (v : Int) := by
                    rw [Number.ofNat_eq_ofInt]; exact toIntP_ofInt _ (by omega)
                  simp only [Int.toNat_natCast] at hread_v
                  let u₂ : «bellmanFord».State := «bellmanFord».set_new_distance («bellmanFord».set_weight
                    («bellmanFord».set_child u (Number.ofNat v)) (Number.ofInt w)) (encE (addE (D₂ t'.node.toNat) w))
                  refine Runs.seq (Q := (· = u₂)) (Runs.step ?_) ?_
                  · rintro x rfl
                    simp only [«bellmanFord».set_weight, «bellmanFord».set_child, hrow, hn₂, bind_some', hread_n,
                      toNum_option, num_some, hnd, toNum_number, hnew, map_some', Option.some.injEq, exists_eq_left']
                    simp [u₂, «bellmanFord».set_new_distance, «bellmanFord».set_weight, «bellmanFord».set_child, hn₂]
                  have hcmp : JS.Shallow.lt (encE (addE (D₂ t'.node.toNat) w)) (encE (D₂ v)) =
                      ltE (addE (D₂ t'.node.toNat) w) (D₂ v) := lt_encE hbnew (hbn v)
                  have hfinal : ∀ x : «bellmanFord».State, x.graph = g → x.start = start → x.i = s.i → x.node = t'.node →
                      DistAt x.distances g.size (relax D₂ t'.node.toNat v w) →
                      x.graph[t'.node.toNat]! = u.graph[t'.node.toNat]! ∧ RowInv g start W s.i t'.node (j + 1) x := by
                    intro x hxg hxs hxi hxn hxd
                    refine ⟨by rw [hxg, hg₂], hxg, hxs, hxi, hxn, hi0₂, hi1₂, hn0₂, hn1₂, _, hxd, Sound.relax hso₂ ⟨j, he⟩, ?_,
                      UpTo.relax hup₂ _ _ _, Done.weaken (Done.extend hdone₂ hup₂ he) fun u' j' h => ?_⟩
                    · have := Bnd.relax hbd₂ (u := t'.node.toNat) (v := v) hw
                      simpa [Nat.add_mul, Nat.add_assoc] using this
                    · rcases h with h | ⟨rfl, h⟩
                      · exact .inl (.inl h)
                      · by_cases hj2 : j' < j
                        · exact .inl (.inr ⟨rfl, hj2⟩)
                        · exact .inr ⟨rfl, by omega⟩
                  refine Runs.seq (Runs.ite (P := (· = u₂)) ?_ (Runs.seq (Runs.step ?_) Runs.skip)
                    (Runs.mono Runs.skip (fun _ h => h) (fun x hx => ?_) (fun _ _ h => h))) Runs.skip
                  · rintro x rfl
                    simp only [u₂, «bellmanFord».set_new_distance, «bellmanFord».set_weight, «bellmanFord».set_child,
                      bind_some', htoInt, hread_v, toNum_option, num_some, toNum_number, hvd]
                    exact ⟨_, rfl⟩
                  · rintro x ⟨rfl, hx⟩
                    simp only [u₂, «bellmanFord».set_new_distance, «bellmanFord».set_weight, «bellmanFord».set_child,
                      bind_some', htoInt, hread_v, toNum_option, num_some, toNum_number, hvd, hcmp, Option.some.injEq] at hx
                    have hup := upd_int (a := u.distances) (k := (v : Int)) (by omega) (by omega)
                      (encE (addE (D₂ t'.node.toNat) w))
                    simp only [Int.toNat_natCast] at hup
                    refine ⟨?_, ?_, ?_⟩
                    rotate_left
                    · simp only [u₂, «bellmanFord».set_new_distance, «bellmanFord».set_weight, «bellmanFord».set_child,
                        bind_some', htoInt, hup, map_some']
                      rfl
                    · exact hfinal _ hg₂ hst₂ hi₂ hn₂ (hd₂.relax hv hx)
                  · obtain ⟨rfl, hx⟩ := hx
                    simp only [u₂, «bellmanFord».set_new_distance, «bellmanFord».set_weight, «bellmanFord».set_child,
                      bind_some', htoInt, hread_v, toNum_option, num_some, toNum_number, hvd, hcmp, Option.some.injEq] at hx
                    exact hfinal _ hg₂ hst₂ hi₂ hn₂ (by rw [relax_ltE hx]; exact hd₂)
                · rw [h.1] at h; exact h
              · rintro t' ⟨hg', hst', hi', hn', hi0', hi1', hn0', hn1', D', hd', hso', hbd', hup', hdone'⟩
                rw [hn', iadd_of (by omega)]
                refine ⟨_, map_some' _ _, ⟨hg', hst', hi', hi0, hi1, show 0 ≤ t.node + 1 by omega,
                  show t.node + 1 ≤ g.size by omega, D', hd', hso', ?_, hup', ?_⟩, ?_⟩
                · show Bnd D' ((s.i.toNat * edgeCount g + edgesBefore g (t.node + 1).toNat) * W)
                  rw [show (t.node + 1).toNat = t.node.toNat + 1 by omega, edgesBefore_succ g hnode]
                  simpa [Nat.add_assoc, getElem!_pos g t.node.toNat hnode] using hbd'
                · intro u j v w he hu
                  rw [show (t.node + 1).toNat = t.node.toNat + 1 by omega] at hu
                  refine hdone' u j v w he ?_
                  by_cases hun : u < t.node.toNat
                  · exact .inl hun
                  · obtain ⟨hu', hj, -⟩ := he
                    obtain rfl : u = t.node.toNat := by omega
                    exact .inr ⟨rfl, by rw [getElem!_pos g t.node.toNat hnode]; exact hj⟩
                · show (JS.Shallow.len t'.graph - (t.node + 1)).toNat < (JS.Shallow.len t.graph - t.node).toNat
                  simp only [hg, hg', JS.Shallow.len]; omega
            · obtain ⟨hI, hc⟩ := hs
              simp only [hI.1, JS.Shallow.len, bind_some', Option.some.injEq, decide_eq_false_iff_not] at hc
              exact ⟨hI, hc⟩
        · rintro s' ⟨⟨hg', hst', hi', hi0', hi1', hn0, hn1, D', hd', hso', hbd', hup', hdone⟩, hn⟩
          have hnode : s'.node.toNat = g.size := by omega
          rw [hnode] at hbd' hdone
          rw [hi', iadd_of (by omega)]
          refine ⟨_, map_some' _ _, ?_, ?_⟩
          · refine ⟨hg', hst', show 0 ≤ s.i + 1 by omega, show s.i + 1 ≤ g.size - 1 by omega, D', hd', hso', ?_, ?_⟩
            · refine hbd'.mono ?_
              rw [show (s.i + 1).toNat = s.i.toNat + 1 by omega]
              simp only [edgeCount, Nat.add_mul, Nat.one_mul, Nat.le_refl]
            · rw [show (s.i + 1).toNat = s.i.toNat + 1 by omega]
              exact UpTo.succ hwf (by omega) hW hup' hdone
          · show ((JS.Shallow.len s'.graph - 1) - (s.i + 1)).toNat < ((JS.Shallow.len s.graph - 1) - s.i).toNat
            simp only [hg, hg', JS.Shallow.len]; omega
      · obtain ⟨⟨hg, hst, hi0, hi1, D, hd, hso, hbd, hup⟩, hc⟩ := hs
        simp only [hg, JS.Shallow.len, bind_some', isub_of (show ((g.size : Int) - 1).natAbs ≤ 2^53 by omega),
          Option.some.injEq, decide_eq_false_iff_not] at hc
        have hit : s.i.toNat = g.size - 1 := by omega
        rw [hit] at hbd hup
        exact ⟨hg, hst, D, hd, hso, hbd, hup⟩
  refine Runs.seq (Q := fun s => CheckInv g start W s ∧ ¬ s.node < g.size)
    (Runs.seq (Q := CheckInv g start W) (Runs.step ?_) ?_) (Runs.seq (Runs.ret ?_) Runs.skip)
  · rintro s ⟨hg, hst, D, hd, hso, hbd, hup⟩
    refine ⟨_, map_some' _ _, hg, hst, Int.le_refl _, show (0 : Int) ≤ g.size by omega, D, hd, hso, hbd, hup, ?_⟩
    intro u j v w _ hu; simp at hu
  · refine Runs.mono (Runs.forLoop ?_ ?_) (fun _ h => h) (fun s hs => ?_) (fun _ _ h => h)
    · rintro s ⟨hg, -⟩
      simp only [hg, JS.Shallow.len, bind_some']
      exact ⟨_, rfl⟩
    · intro t₁ t ht
      obtain ⟨rfl, ⟨hg, hst, hn0, hn1, D, hd, hso, hbd, hup, hch⟩, hc⟩ := ht
      simp only [hg, JS.Shallow.len, bind_some', Option.some.injEq, decide_eq_true_eq] at hc
      have hk : rowKey t.graph t.node = some t.node.toNat := by
        simp only [rowKey, hg, hn0, true_and]; rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
      have hnode : t.node.toNat < g.size := by omega
      refine Runs.seq (P := (· = t)) (Q := fun t' => CheckRow g start W t.node g[t.node.toNat]!.size t')
        (Runs.seq (Runs.bindLift ?_) Runs.skip) (Runs.step ?_) t rfl
      · rintro t' rfl
        refine ⟨t'.node.toNat, by simp only [bind_some', hk], ?_⟩
        refine Runs.mono (Runs.forOf₀ (I := fun j u => CheckRow g start W t'.node j u) ?_)
          (fun u h => by
            subst h
            exact ⟨hg, hst, rfl, hn0, hc, D, hd, hso, hbd, hup,
              Checked.weaken hch fun u j h => by rcases h with h | ⟨_, h⟩; exact h; omega⟩)
          (fun u h => ?_) (fun _ _ h => h)
        · intro j u hu hj
          obtain ⟨hg₂, hst₂, hn₂, hn0₂, hn1₂, D₂, hd₂, hso₂, hbd₂, hup₂, hch₂⟩ := hu
          have hk₂ : t'.node.toNat < g.size := by omega
          have hj' : j < g[t'.node.toNat].size := by
            have := hj; rw [hg₂, getElem!_pos g _ hk₂] at this; exact this
          obtain ⟨v, w, hv, hw, hgj, he⟩ := hwf.edgeAt hW hk₂ hj' (by omega)
          have hrow : (u.graph[t'.node.toNat]!)[j] = (Number.ofNat v, Number.ofInt w) :=
            (row_get hk₂ (by rw [hg₂]) hj).trans hgj
          have hK : (g.size - 1) * edgeCount g * W + W ≤ 2^53 := by
            have := Nat.mul_le_mul_right W (check_count (n := g.size) (m := edgeCount g) (by omega))
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          have hbn : ∀ x c, D₂ x = some c → c.natAbs ≤ 2^53 := fun x c hc => by
            have := hbd₂ x c hc; omega
          have hnd : u.distances[t'.node.toNat]! = encE (D₂ t'.node.toNat) := hd₂.get hk₂
          have hvd : u.distances[v]! = encE (D₂ v) := hd₂.get hv
          have hnew : Number.add (encE (D₂ t'.node.toNat)) (Number.ofInt w) = encE (addE (D₂ t'.node.toNat) w) :=
            add_encE (by omega) (hbn _) (fun c hc => by have := hbd₂ _ c hc; omega)
          have hbnew : ∀ c, addE (D₂ t'.node.toNat) w = some c → c.natAbs ≤ 2^53 := by
            intro c hc; simp only [addE, Option.map_eq_some_iff] at hc
            obtain ⟨a, ha, rfl⟩ := hc; have := hbd₂ _ a ha; omega
          have hd0 : u.distances.size = g.size := hd₂.1
          have hread_n := read_int (a := u.distances) (k := t'.node) hn0₂ (by omega) (by omega)
          have hread_v := read_int (a := u.distances) (k := (v : Int)) (by omega) (by omega) (by omega)
          have htoInt : toIntP (Number.ofNat v) = some (v : Int) := by
            rw [Number.ofNat_eq_ofInt]; exact toIntP_ofInt _ (by omega)
          simp only [Int.toNat_natCast] at hread_v
          have hcmp : JS.Shallow.gt (encE (D₂ v)) (encE (addE (D₂ t'.node.toNat) w)) =
              ltE (addE (D₂ t'.node.toNat) w) (D₂ v) := gt_encE hbnew (hbn v)
          let u₁ : «bellmanFord».State := «bellmanFord».set_weight («bellmanFord».set_child u (Number.ofNat v))
            (Number.ofInt w)
          refine Runs.mono (P := (· = u₁)) ?_ (fun x hx => by
              rw [hx]; simp only [u₁, «bellmanFord».set_weight, «bellmanFord».set_child, hrow])
            (fun _ h => h) (fun _ _ h => h)
          refine Runs.seq (Runs.ite (P := (· = u₁)) ?_ (Runs.seq (Runs.ret ?_) Runs.skip)
            (Runs.mono Runs.skip (fun _ h => h) (fun x hx => ?_) (fun _ _ h => h))) Runs.skip
          · rintro x rfl
            simp only [u₁, «bellmanFord».set_weight, «bellmanFord».set_child, bind_some', htoInt, hread_v,
              hn₂, hread_n, toNum_option, num_some, toNum_number, hvd, hnd, hnew]
            exact ⟨_, rfl⟩
          · rintro x ⟨rfl, hx⟩
            simp only [u₁, «bellmanFord».set_weight, «bellmanFord».set_child, bind_some', htoInt, hread_v,
              hn₂, hread_n, toNum_option, num_some, toNum_number, hvd, hnd, hnew, hcmp, Option.some.injEq] at hx
            refine ⟨none, rfl, rfl, ?_⟩
            cases ha : D₂ t'.node.toNat with
            | none => rw [ha] at hx; simp [addE, ltE] at hx
            | some a =>
              rw [ha] at hx
              refine negCycle_of_violation (n := g.size) (fun _ _ _ h => Edges.lt hwf (by omega) hW h) (by omega)
                hso₂ hup₂ ⟨j, he⟩ ha fun b hb => ?_
              rw [hb] at hx; simpa [addE, ltE] using hx
          · obtain ⟨rfl, hx⟩ := hx
            simp only [u₁, «bellmanFord».set_weight, «bellmanFord».set_child, bind_some', htoInt, hread_v,
              hn₂, hread_n, toNum_option, num_some, toNum_number, hvd, hnd, hnew, hcmp, Option.some.injEq] at hx
            refine ⟨by simp only [u₁, «bellmanFord».set_weight, «bellmanFord».set_child], hg₂, hst₂, hn₂, hn0₂, hn1₂,
              D₂, hd₂, hso₂, hbd₂, hup₂, Checked.weaken (Checked.extend hch₂ he hx) fun u' j' h => ?_⟩
            rcases h with h | ⟨rfl, h⟩
            · exact .inl (.inl h)
            · by_cases hj2 : j' < j
              · exact .inl (.inr ⟨rfl, hj2⟩)
              · exact .inr ⟨rfl, by omega⟩
        · rw [h.1] at h; exact h
      · rintro t' ⟨hg', hst', hn', hn0', hn1', D', hd', hso', hbd', hup', hch'⟩
        rw [hn', iadd_of (by omega)]
        refine ⟨_, map_some' _ _, ⟨hg', hst', show 0 ≤ t.node + 1 by omega, show t.node + 1 ≤ g.size by omega,
          D', hd', hso', hbd', hup', ?_⟩, ?_⟩
        · intro u j v w he hu
          rw [show (t.node + 1).toNat = t.node.toNat + 1 by omega] at hu
          refine hch' u j v w he ?_
          by_cases hun : u < t.node.toNat
          · exact .inl hun
          · obtain ⟨hu', hj, -⟩ := he
            obtain rfl : u = t.node.toNat := by omega
            exact .inr ⟨rfl, by rw [getElem!_pos g t.node.toNat hnode]; exact hj⟩
        · show (JS.Shallow.len t'.graph - (t.node + 1)).toNat < (JS.Shallow.len t.graph - t.node).toNat
          simp only [hg, hg', JS.Shallow.len]; omega
    · obtain ⟨hI, hc⟩ := hs
      simp only [hI.1, JS.Shallow.len, bind_some', Option.some.injEq, decide_eq_false_iff_not] at hc
      exact ⟨hI, hc⟩
  · rintro s ⟨⟨hg, hst, hn0, hn1, D, hd, hso, hbd, hup, hch⟩, hn⟩
    refine ⟨_, rfl, bfResult_of_relaxed hd hso (fun v es hw hl => hup v es hw (by omega)) (Checked.relaxed hwf (by omega) hW ?_)⟩
    rw [show s.node.toNat = g.size by omega] at hch
    exact hch

set_option maxRecDepth 100000 in
/-- On a graph whose edges go to its vertices and have integer weights of magnitude at most `W`,
with `g.size * (edgeCount g + 1) * W ≤ 2^53` so that binary64 sums of distances are exact, and a
start vertex, the model of `bellmanFord` returns a result: `undefined` exactly when a cycle of
negative cost is reachable from the start, and otherwise the least cost of a walk to each vertex,
`Infinity` for the unreachable ones. -/
theorem bellmanFord_model (g : Array (Array (Number × Number))) (start : Int) (W : Nat)
    (hs : 0 ≤ start ∧ start < g.size) (hsz : g.size ≤ 4294967295) (hwf : WellFormed g W)
    (hb : g.size * (edgeCount g + 1) * W ≤ 2^53) :
    ∃ r, «bellmanFord» g start = some r ∧ BFResult g start r := by
  rcases bellmanFord_runs g start W hs hsz hwf hb _ rfl with ⟨_, _, h⟩ | ⟨r, s', h1, h2⟩
  · exact h.elim
  · exact ⟨r, by unfold «bellmanFord»; exact runModel_ret h1, h2⟩

open JS.Logic in
/-- A call of the deep `bellmanFord`, from a world with the module's environment, on such a graph
and start vertex returns the encoding of the model's result, which `BFResult` describes, and keeps
every cell of the caller. -/
theorem bellmanFord_correct {realm s : State} {menv : EnvLoc} {bellmanFordL arrayL graphL : Loc}
    (g : Array (Array (Number × Number))) (start : Int) (W : Nat)
    (hs : 0 ≤ start ∧ start < g.size) (hsz : g.size ≤ 4294967295) (hwf : WellFormed g W)
    (hb : g.size * (edgeCount g + 1) * W ≤ 2^53)
    (hW : World s) (hR : World realm) (hx : Extends realm s) (henv : «bellman_ford_Env» s menv realm bellmanFordL arrayL)
    (hg : (SVal.nest (Nest.of g)).Holds s graphL) (hgl : realm.objs.size ≤ graphL)
    (hgi : ∀ m ∈ (SVal.nest (Nest.of g)).inner s graphL, realm.objs.size ≤ m)
    (hgf : ∀ m ∈ (SVal.nest (Nest.of g)).frozen s graphL, realm.objs.size ≤ m) :
    ∃ r, Total (callFunction · (.object bellmanFordL) .undefined [.object graphL, .number (.ofInt start)])
        (CallPost s realm [] [] (fun v st' => Ret.rel s [graphL] r v st') False s.host) s ∧ BFResult g start r := by
  obtain ⟨r, hm, hr⟩ := bellmanFord_model g start W hs hsz hwf hb
  exact ⟨r, «bellmanFord_link» hm s graphL hW hR hx henv hg hgl hgi hgf (by omega), hr⟩

end TheAlgorithms
