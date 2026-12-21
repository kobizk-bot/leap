import Layered.Check.MapJournal
import Layered.Check.HasOcc
import Layered.Check.Unwind
import Layered.Check.NodeMemo

/-!
# Install-Time Dependency Checks (`parse.rs:2352-2476`)

While reading a stream, `install` checks that every constant a declaration's type and value mention is
declared and visible: `check_dependencies` walks the term, marks each node it has checked (in the
stream memo's `deps_ok` bits when recording, in the plain `dependencies` table otherwise), and stops at
nodes already marked. A marked node's constants, and those of every node below it, are declared. This
is the footprint property the stream's assembly needs: each row mentions only rows installed before it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- A constant the input declares and its views make visible, as `get_dependency` checks. -/
def Declared (inp : parse.Input) (n : U32) : Prop :=
  ∃ d, parse.views.Input.get_dependency inp n = Result.ok (.Ok d)

/-- A walk from the worklist `todo` that turns the marks `M` into `M'` marks only nodes inside every set
that contains the worklist and is closed under children. -/
def MarksBound (nodes : Nat → Option expr_ast.Node) (M M' : U32 → Prop) (todo : List U32) : Prop :=
  ∀ P : U32 → Prop, (∀ u x, P u → nodes u.val = some x → ∀ c ∈ nodeChildren x, P c) → (∀ u ∈ todo, P u) →
    ∀ u, M' u → M u ∨ P u

theorem declared_congr {inp inp' : parse.Input} (hv : inp'.views = inp.views) (he : inp'.env = inp.env)
    {n : U32} : Declared inp' n ↔ Declared inp n := by
  unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
  rw [hv, he]

theorem string_literal_support_package {self self1 : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self1)) :
    ∃ b, self1 = { self with string_package := b } := by
  unfold parse.Input.string_literal_support at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨true, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩

private theorem push_val {v v' : alloc.vec.Vec U32} {x : U32}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-! ### Without job recording -/

/-- A node the plain dependency walk has reached. -/
def MarkedB (deps : node_memo.NodeMemo Bool) (u : U32) : Prop := memoFlag deps u.val = true

/-- Every reached node is pending in the worklist, or is a node of the arena that names only declared
constants and has all its children reached. -/
structure ClosedB (declared : U32 → Prop) (nodes : Nat → Option expr_ast.Node) (deps : node_memo.NodeMemo Bool)
    (todo : List U32) : Prop where
  closed : ∀ u x, MarkedB deps u → nodes u.val = some x →
    u ∈ todo ∨ ((∀ n ∈ nodeConsts x, declared n) ∧ ∀ c ∈ nodeChildren x, MarkedB deps c)
  present : ∀ u, MarkedB deps u → u ∈ todo ∨ ∃ x, nodes u.val = some x
  tail : MemoTailClear deps

/-- With nothing pending, a reached node names only declared constants at and below it. -/
theorem ClosedB.reach {declared : U32 → Prop} {nodes : Nat → Option expr_ast.Node} {deps : node_memo.NodeMemo Bool}
    (h : ClosedB declared nodes deps ([] : List _)) {u n : U32} (hr : ConstReach nodes u n) :
    MarkedB deps u → declared n := by
  induction hr with
  | here hx hn =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact hm'.1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact ih (hm'.2 _ hc)


/-- A marking step keeps every reached node reached and pushes each newly reached node onto the
worklist. -/
def MarkStep (deps : node_memo.NodeMemo Bool) (todo : List U32) (deps' : node_memo.NodeMemo Bool) (todo' : List U32) :
    Prop :=
  (∀ u, MarkedB deps u → MarkedB deps' u) ∧ (∀ u, MarkedB deps' u → MarkedB deps u ∨ u ∈ todo') ∧
    (∀ u ∈ todo, u ∈ todo') ∧ (MemoTailClear deps → MemoTailClear deps')

theorem MarkStep.refl (deps : node_memo.NodeMemo Bool) (todo : List U32) : MarkStep deps todo deps todo :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => h, id⟩

theorem MarkStep.trans {d1 d2 d3 : node_memo.NodeMemo Bool} {t1 t2 t3 : List U32} (h1 : MarkStep d1 t1 d2 t2)
    (h2 : MarkStep d2 t2 d3 t3) : MarkStep d1 t1 d3 t3 :=
  ⟨fun u h => h2.1 u (h1.1 u h), fun u h => (h2.2.1 u h).elim (fun h => (h1.2.1 u h).imp id (h2.2.2.1 u)) .inr,
    fun u h => h2.2.2.1 u (h1.2.2.1 u h), h2.2.2.2 ∘ h1.2.2.2⟩

/-- Setting a node's flag in the plain walk's table reaches it and keeps every other reached node. -/
theorem bool_mark {deps after : node_memo.NodeMemo Bool} {c : U32} {old : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = Result.ok (old, after)) :
    memoFlag deps c.val = old ∧ ∀ u, MarkedB after u ↔ u = c ∨ MarkedB deps u := by
  obtain ⟨hOld, _, hMark⟩ := memo_replace_flag hm
  rw [U32.cast_Usize_val_eq] at hOld hMark
  refine ⟨hOld.symm, fun u => ?_⟩
  unfold MarkedB
  rw [hMark]
  by_cases hu : u = c
  · subst u; simp
  · have hne : u.val ≠ c.val := fun he => hu (UScalar.eq_of_val_eq he)
    simp [hne, hu]

/-- Marking the child `c` (`parse.rs:1700-1712`): set its flag, record it for undo in a transaction,
and push it onto the worklist when it was not reached before; then continue with `K`. -/
theorem mark_tail {α : Type} {deps after : node_memo.NodeMemo Bool} {c : U32} {b1 : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = Result.ok (b1, after))
    {tr : Bool} {undo : alloc.vec.Vec Usize} {todo : alloc.vec.Vec U32}
    {K : node_memo.NodeMemo Bool → alloc.vec.Vec Usize → alloc.vec.Vec U32 → Result α} {r : α}
    (h : (if b1 then K after undo todo else do
        let v3 ← if tr then do
            let i2 ← lift (UScalar.cast .Usize c)
            alloc.vec.Vec.push undo i2
          else Result.ok undo
        let todo4 ← alloc.vec.Vec.push todo c
        K after v3 todo4) = Result.ok r) :
    ∃ v v1 todo', MarkStep deps todo.val v todo'.val ∧ (∀ u ∈ todo'.val, u ∈ todo.val ∨ u = c) ∧
      MarkedB v c ∧ K v v1 todo' = Result.ok r := by
  obtain ⟨hget, hmk⟩ := bool_mark hm
  have hmono : ∀ u, MarkedB deps u → MarkedB after u := fun u hu => (hmk u).mpr (.inr hu)
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    refine ⟨_, undo, todo, ⟨hmono, fun u hu => .inl ?_, fun _ h => h, memo_replace_tail hm⟩,
      fun _ h => .inl h, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact hget
    · exact hu
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨v3, _, h⟩ := bind_eq_ok h
    obtain ⟨todo4, hp, h⟩ := bind_eq_ok h
    refine ⟨_, v3, todo4, ⟨hmono, fun u hu => ?_, fun u hu => by rw [push_val hp]; simp [hu], memo_replace_tail hm⟩,
      fun u hu => by rw [push_val hp] at hu; simpa using hu, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact .inr (by rw [push_val hp]; simp)
    · exact .inl hu

/-- One step of the plain walk keeps `ClosedB`: the popped node's constants are declared and its
children are reached. -/
theorem closedB_step {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node}
    {deps deps' : node_memo.NodeMemo Bool} {todo1 todo' : List U32} {e : U32} {x : expr_ast.Node}
    (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (hcb : ClosedB (Declared inp) nodes deps (todo1 ++ [e]))
    (hx : nodes e.val = some x) (hms : MarkStep deps todo1 deps' todo')
    (hcon : ∀ n ∈ nodeConsts x, Declared inp n) (hch : ∀ c ∈ nodeChildren x, MarkedB deps' c) :
    ClosedB (Declared inp') nodes deps' todo' := by
  refine ⟨fun u y hm hy => ?_, fun u hm => ?_, hms.2.2.2 hcb.tail⟩
  swap
  · rcases hms.2.1 u hm with hm0 | ht
    · rcases hcb.2 u hm0 with hin | hc
      · rcases List.mem_append.mp hin with hin | hin
        · exact .inl (hms.2.2.1 u hin)
        · simp only [List.mem_singleton] at hin
          subst hin
          exact .inr ⟨x, hx⟩
      · exact .inr hc
    · exact .inl ht
  rcases hms.2.1 u hm with hm0 | ht
  · rcases hcb.1 u y hm0 hy with hin | ⟨h1, h2⟩
    · rcases List.mem_append.mp hin with hin | hin
      · exact .inl (hms.2.2.1 u hin)
      · simp only [List.mem_singleton] at hin
        subst hin
        rw [hx] at hy
        cases hy
        exact .inr ⟨fun n hn => (hdecl n).mpr (hcon n hn), hch⟩
    · exact .inr ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => hms.1 c (h2 c hc)⟩
  · exact .inl ht


/-- The literal check made when the plain dependency walk pops a node. Checking a string can also set the package cache. -/
def WalkLiteral (a b : parse.Input) : expr_ast.Node → Prop
  | .Nat _ => b.string_package = a.string_package ∧
      parse.Input.literal_dependencies a (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok ())
  | .Str _ => ∃ c, parse.Input.string_literal_support a = Result.ok (.Ok (), c) ∧ b.string_package = c.string_package
  | _ => b.string_package = a.string_package

/-- Induction over the nodes actually popped by a successful plain dependency walk. Each step supplies its literal check, declared constants and the marks made on its children. -/
theorem depB_loop_induct {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (P : parse.Input → List U32 → Prop)
    (done_ : ∀ a, out.2.1 = a → P a ([] : List _))
    (step : ∀ (a b : parse.Input) (tail next : List U32) (e : U32) (nd : expr_ast.Node),
      termCell a.t.scope e.val = some nd →
      b.t = a.t → b.env = a.env → b.views = a.views → b.recording_deps = a.recording_deps → b.base_verdicts = a.base_verdicts →
      WalkLiteral a b nd → MarkStep a.dependencies tail b.dependencies next →
      (∀ u ∈ next, u ∈ tail ∨ u ∈ nodeChildren nd) →
      (∀ n ∈ nodeConsts nd, Declared a n) → (∀ c ∈ nodeChildren nd, MarkedB b.dependencies c) →
      P b next → P a (tail ++ [e])) :
    ∀ todo self, parse.Input.check_dependencies_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope → TermCellsDecode self.t.scope → P self todo.val := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self h accepted wf hcells
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  rcases vec_pop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, htodo⟩
  · cases Result.ok_injective h
    rw [hnil]
    exact done_ _ rfl
  rw [htodo]
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  have hlt : e.val < termLen self.t.scope := by
    have hnv' := hnv
    unfold scope_backend.Storage.view_node at hnv'
    simp only [lift, bind_ok] at hnv'
    obtain ⟨p, hp, -⟩ := bind_eq_ok hnv'
    have hc' := wf.packed.arenaCell_of_packed_uncached hp
    rw [cast_usize_val] at hc'
    exact wf.packed.some_lt hc'
  obtain ⟨nd, hcell⟩ := hcells e.val hlt
  have hv := view_node_cell wf.packed wf.extra hnv hcell
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases nv with
  | Const n emp =>
    obtain ⟨_, _, _, -, -, -, hnd, -⟩ := hv
    subst hnd
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok d =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      exact step self self todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl rfl (MarkStep.refl _ _)
        (fun u hu => .inl hu)
        (by simp only [nodeConsts, List.mem_singleton]; rintro _ rfl; exact ⟨d, hr⟩)
        (by simp [nodeChildren]) (ih todo1 self h accepted wf hcells)
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | App a b | Lam a b | Pi a b =>
    subst hv
    cases Result.ok_injective hs1
    simp only at hs2
    obtain ⟨i1, hi1, hs2⟩ := bind_eq_ok hs2
    simp only [lift] at hi1
    cases Result.ok_injective hi1
    obtain ⟨⟨b1, nm⟩, hm1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨nm1, v, todo3⟩, hif1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨w1, u1, t1, ms1, nx1, mk1, hk1⟩ := mark_tail (K := fun x y z => Result.ok (x, y, z)) hm1 hif1
    cases Result.ok_injective hk1
    obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
    simp only [lift] at hi2
    cases Result.ok_injective hi2
    obtain ⟨⟨b2, nm2⟩, hm2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨w2, u2, t2, ms2, nx2, mk2, hk2⟩ := mark_tail
      (K := fun x y z => Result.ok (Sum.inl (({ self with dependencies := x, dependency_undo := y } :
        parse.Input), z))) hm2 hs2
    cases Result.ok_injective hk2
    dsimp only at h
    refine step self { self with dependencies := w2, dependency_undo := u2 } todo1.val t2.val e _ hcell
      rfl rfl rfl rfl rfl rfl (ms1.trans ms2) ?_
      (by simp [nodeConsts]) ?_ (ih t2 _ h accepted wf hcells)
    · intro u hu
      rcases nx2 u hu with hu | rfl
      · rcases nx1 u hu with hu | rfl
        · exact .inl hu
        · exact .inr (by simp [nodeChildren])
      · exact .inr (by simp [nodeChildren])
    · simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      · exact ms2.1 _ mk1
      · exact mk2
  | Let a b c =>
    subst hv
    obtain ⟨i1, hi1, hs1⟩ := bind_eq_ok hs1
    simp only [lift] at hi1
    cases Result.ok_injective hi1
    obtain ⟨⟨b1, nm⟩, hm1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨nm1, v, todo3⟩, hif1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨w1, u1, t1, ms1, nx1, mk1, hk1⟩ := mark_tail (K := fun x y z => Result.ok (x, y, z)) hm1 hif1
    cases Result.ok_injective hk1
    obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
    simp only [lift] at hi2
    cases Result.ok_injective hi2
    obtain ⟨⟨b2, nm2⟩, hm2, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨nm3, v1, todo4⟩, hif2, hs1⟩ := bind_eq_ok hs1
    obtain ⟨w2, u2, t2, ms2, nx2, mk2, hk2⟩ := mark_tail (K := fun x y z => Result.ok (x, y, z)) hm2 hif2
    cases Result.ok_injective hk2
    obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
    simp only [lift] at hi3
    cases Result.ok_injective hi3
    obtain ⟨⟨b3, nm4⟩, hm3, hs1⟩ := bind_eq_ok hs1
    obtain ⟨w3, u3, t3, ms3, nx3, mk3, hk3⟩ := mark_tail
      (K := fun x y z => Result.ok (Sum.inr (Sum.inl (({ self with dependencies := x, dependency_undo := y } :
        parse.Input), z)))) hm3 hs1
    cases Result.ok_injective hk3
    simp only at hs2
    cases Result.ok_injective hs2
    dsimp only at h
    refine step self { self with dependencies := w3, dependency_undo := u3 } todo1.val t3.val e _ hcell
      rfl rfl rfl rfl rfl rfl ((ms1.trans ms2).trans ms3) ?_
      (by simp [nodeConsts]) ?_ (ih t3 _ h accepted wf hcells)
    · intro u hu
      rcases nx3 u hu with hu | rfl
      · rcases nx2 u hu with hu | rfl
        · rcases nx1 u hu with hu | rfl
          · exact .inl hu
          · exact .inr (by simp [nodeChildren])
        · exact .inr (by simp [nodeChildren])
      · exact .inr (by simp [nodeChildren])
    · simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact ms3.1 _ (ms2.1 _ mk1)
      · exact ms3.1 _ mk2
      · exact mk3
  | Proj n k a =>
    subst hv
    obtain ⟨i1, hi1, hs1⟩ := bind_eq_ok hs1
    simp only [lift] at hi1
    cases Result.ok_injective hi1
    obtain ⟨⟨b1, nm⟩, hm1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨nm1, v, todo3⟩, hif1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨w1, u1, t1, ms1, nx1, mk1, hk1⟩ := mark_tail (K := fun x y z => Result.ok (x, y, z)) hm1 hif1
    cases Result.ok_injective hk1
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok d =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      refine step self { self with dependencies := nm1, dependency_undo := v } todo1.val todo3.val e _ hcell
        rfl rfl rfl rfl rfl rfl ms1 ?_ ?_ ?_ (ih todo3 _ h accepted wf hcells)
      · intro u hu
        rcases nx1 u hu with hu | rfl
        · exact .inl hu
        · exact .inr (by simp [nodeChildren])
      · simp only [nodeConsts, List.mem_singleton]
        rintro _ rfl
        exact (declared_congr (inp' := { self with dependencies := nm1, dependency_undo := v }) rfl rfl).mp ⟨d, hr⟩
      · simp only [nodeChildren, List.mem_singleton]
        rintro _ rfl
        exact mk1
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | Nat =>
    obtain ⟨kk, rfl⟩ := hv
    obtain ⟨sl, hsl, hs1⟩ := bind_eq_ok hs1
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok u =>
      cases u
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      exact step self self todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl ⟨rfl, hr⟩ (MarkStep.refl _ _)
        (fun u hu => .inl hu) (by simp [nodeConsts]) (by simp [nodeChildren])
        (ih todo1 self h accepted wf hcells)
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | Str =>
    obtain ⟨kk, rfl⟩ := hv
    obtain ⟨⟨r, self1⟩, hsl, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok u =>
      cases u
      obtain ⟨bb, rfl⟩ := string_literal_support_package hsl
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      exact step self { self with string_package := bb } todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl
        ⟨_, hsl, rfl⟩ (MarkStep.refl _ _)
        (fun u hu => .inl hu) (by simp [nodeConsts]) (by simp [nodeChildren])
        (ih todo1 _ h accepted wf hcells)
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | Bound j | Free j | «Sort» j =>
    subst hv
    cases Result.ok_injective hs1
    simp only at hs2
    cases Result.ok_injective hs2
    dsimp only at h
    exact step self self todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl rfl (MarkStep.refl _ _)
      (fun u hu => .inl hu) (by simp [nodeConsts]) (by simp [nodeChildren])
      (ih todo1 self h accepted wf hcells)

/-- `check_dependencies`' worklist loop (`parse.rs:2430-2476`): when it succeeds, every reached node
names only declared constants at and below it, and the nodes reached before stay reached. -/
theorem depB_loop_ok :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope → TermCellsDecode self.t.scope →
      ∀ G : List U32, ClosedB (Declared self) (termCell self.t.scope) self.dependencies todo.val →
      (∀ g ∈ G, MarkedB self.dependencies g) →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ ClosedB (Declared out.2.1) (termCell self.t.scope) out.2.1.dependencies ([] : List _) ∧
        (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
        MarksBound (termCell self.t.scope) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies) todo.val := by
  intro todo self out run accepted wf hcells
  let P := fun (self : parse.Input) (todo : List U32) => ∀ G : List U32, ClosedB (Declared self) (termCell self.t.scope) self.dependencies todo →
      (∀ g ∈ G, MarkedB self.dependencies g) →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ ClosedB (Declared out.2.1) (termCell self.t.scope) out.2.1.dependencies ([] : List _) ∧
        (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
        MarksBound (termCell self.t.scope) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies) todo
  apply depB_loop_induct (out := out) P _ _ todo self run accepted wf hcells
  · intro a eq G hcb hG
    rw [eq]
    exact ⟨rfl, rfl, rfl, rfl, hcb, hG, fun _ _ _ _ hu => .inl hu⟩
  · intro self self' tail next e nd hcell ht he hv hrd _ _ hms htq hcon hch ih G hcb hG
    have hcb' := closedB_step (inp' := self') (fun n => declared_congr hv he) hcb hcell hms hcon hch
    obtain ⟨h1, h2, h3, h0, h4, h5, hb⟩ := ih G
      (by rw [ht]; exact hcb') (fun g hg => hms.1 g (hG g hg))
    refine ⟨h1.trans ht, h2.trans he, h3.trans hv, h0.trans hrd, by rw [ht] at h4; exact h4, h5, ?_⟩
    intro P hcl htP u hu
    rw [ht] at hb
    have heP : P e := htP e (List.mem_append_right _ (List.mem_singleton_self e))
    have htd2 : ∀ c ∈ next, P c := fun c hc => by
      rcases htq c hc with hc | hc
      · exact htP c (List.mem_append_left _ hc)
      · exact hcl e nd heP hcell c hc
    rcases hb P hcl htd2 u hu with hm | hm
    · rcases hms.2.1 u hm with hm | hm
      · exact .inl hm
      · exact .inr (htd2 u hm)
    · exact .inr hm


theorem mark_dependency_ok {self self1 : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self1)) :
    self1.t = self.t ∧ self1.env = self.env ∧ self1.views = self.views ∧
      self1.recording_deps = self.recording_deps ∧ memoFlag self.dependencies e.val = b ∧
      (∀ u, MarkedB self1.dependencies u ↔ u = e ∨ MarkedB self.dependencies u) ∧
      (MemoTailClear self.dependencies → MemoTailClear self1.dependencies) := by
  unfold parse.Input.mark_dependency at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨⟨b1, back⟩, hm, h⟩ := bind_eq_ok h
  obtain ⟨hget, hmk⟩ := bool_mark hm
  cases b1 with
  | true =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩
  | false =>
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩

theorem ClosedB.congr {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node} {deps : node_memo.NodeMemo Bool}
    {todo : List U32} (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (h : ClosedB (Declared inp) nodes deps todo) :
    ClosedB (Declared inp') nodes deps todo :=
  ⟨fun u x hm hx => (h.closed u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => (hdecl n).mpr (h1 n hn), h2⟩,
    h.present, h.tail⟩

theorem string_literal_support_deps {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : self'.dependencies = self.dependencies := by
  obtain ⟨b, rfl⟩ := string_literal_support_package h
  rfl

/-! ### Recording mode -/

/-- A node the recording walk has checked: its bit in the stream memo's `deps_ok` table is set. -/
def MarkedS (sm : parse.StreamMemo) (u : U32) : Prop :=
  ∃ w, sm.deps_ok.val[u.val / 64]? = some w ∧ w.val.testBit (u.val % 64) = true

/-- Every checked node is pending in the worklist, or is a node of the arena that names only declared
constants and has all its children checked. -/
structure ClosedS (declared : U32 → Prop) (nodes : Nat → Option expr_ast.Node) (sm : parse.StreamMemo)
    (todo : List U32) : Prop where
  closed : ∀ u x, MarkedS sm u → nodes u.val = some x →
    u ∈ todo ∨ ((∀ n ∈ nodeConsts x, declared n) ∧ ∀ c ∈ nodeChildren x, MarkedS sm c)
  present : ∀ u, MarkedS sm u → u ∈ todo ∨ ∃ x, nodes u.val = some x

/-- With nothing pending, a checked node names only declared constants at and below it. -/
theorem ClosedS.reach {declared : U32 → Prop} {nodes : Nat → Option expr_ast.Node} {sm : parse.StreamMemo}
    (h : ClosedS declared nodes sm ([] : List _)) {u n : U32} (hr : ConstReach nodes u n) :
    MarkedS sm u → declared n := by
  induction hr with
  | here hx hn =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact hm'.1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact ih (hm'.2 _ hc)

/-! ### The stream memo's `deps_ok` bits (`parse.rs:297-329`) -/

private theorem usize_shr6 (idx : Usize) : (UScalar.wrapping_shr_IScalar idx 6#i32).val = idx.val / 64 := by
  have h6 : (6#i32).bv.toNat % UScalarTy.Usize.numBits = 6 := by
    rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
  change (idx.bv.ushiftRight ((6#i32).bv.toNat % UScalarTy.Usize.numBits)).toNat = _
  rw [h6]
  change (idx.bv >>> 6).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem usize_and63 (idx : Usize) : (idx &&& 63#usize).val = idx.val % 64 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod idx.val 6

private theorem u64_mask_val (k : Usize) (hk : k.val < 64) :
    (UScalar.wrapping_shl_UScalar 1#u64 k).val = 2 ^ k.val := by
  change ((1#u64).bv.shiftLeft (k.bv.toNat % 64)).toNat = _
  have hkb : k.bv.toNat = k.val := rfl
  rw [hkb, Nat.mod_eq_of_lt hk, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft]
  have h1 : (1#u64).bv.toNat = 1 := rfl
  rw [h1, Nat.one_shiftLeft]
  change 2 ^ k.val % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

private theorem nat_and_two_pow (w k : Nat) : (w &&& 2 ^ k ≠ 0) ↔ w.testBit k = true := by
  constructor
  · intro h
    by_contra hb
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; simpa using hb
    · simp [hi]
  · intro hb h
    have := congrArg (fun x => Nat.testBit x k) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, hb] at this
    simp at this

private theorem u64_test_mask (w m : U64) (k : Nat) (hm : m.val = 2 ^ k) :
    ((w &&& m) != 0#u64) = w.val.testBit k := by
  have hne : ((w &&& m) != 0#u64) = true ↔ (w &&& m).val ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h hv; exact h (UScalar.eq_of_val_eq (by simpa using hv))
    · intro h hv; exact h (by rw [hv]; rfl)
  rw [UScalar.val_and, hm, nat_and_two_pow] at hne
  cases hb : ((w &&& m) != 0#u64) <;> cases ht : w.val.testBit k <;> simp_all

private theorem u64_or_mask_testBit (w m : U64) (k j : Nat) (hm : m.val = 2 ^ k) :
    (w ||| m).val.testBit j = (w.val.testBit j || decide (k = j)) := by
  rw [UScalar.val_or, hm, Nat.testBit_or, Nat.testBit_two_pow]

private theorem u32_eq_of_div_mod {u e : U32} (hd : u.val / 64 = e.val / 64) (hr : u.val % 64 = e.val % 64) :
    u = e := by
  apply UScalar.eq_of_val_eq
  rw [← Nat.div_add_mod u.val 64, ← Nat.div_add_mod e.val 64, hd, hr]

/-- Setting bit `e` in word `e / 64` of a bitset that extends `old` by zero words. -/
private theorem marked_set {old L : List U64} (hL1 : ∀ (i : Nat) (w : U64), old[i]? = some w → L[i]? = some w)
    (hL2 : ∀ (i : Nat) (w : U64), L[i]? = some w → old[i]? = some w ∨ (old[i]? = none ∧ w = 0#u64)) {e : U32} {slot m : U64}
    (hs : L[e.val / 64]? = some slot) (hm : m.val = 2 ^ (e.val % 64)) (u : U32) :
    (∃ w, (L.set (e.val / 64) (slot ||| m))[u.val / 64]? = some w ∧ w.val.testBit (u.val % 64) = true) ↔
      u = e ∨ ∃ w, old[u.val / 64]? = some w ∧ w.val.testBit (u.val % 64) = true := by
  have hlt : e.val / 64 < L.length := (List.getElem?_eq_some_iff.mp hs).1
  by_cases hw : u.val / 64 = e.val / 64
  · rw [hw, List.getElem?_set_self hlt]
    simp only [Option.some.injEq, exists_eq_left', u64_or_mask_testBit _ _ _ _ hm, Bool.or_eq_true,
      decide_eq_true_eq]
    have hold : (∃ w, old[e.val / 64]? = some w ∧ w.val.testBit (u.val % 64) = true) ↔
        slot.val.testBit (u.val % 64) = true := by
      rcases hL2 _ _ hs with ho | ⟨ho, rfl⟩
      · rw [ho]; simp
      · rw [ho]; simp
    rw [hold]
    constructor
    · rintro (h | h)
      · exact .inr h
      · exact .inl (u32_eq_of_div_mod hw h.symm)
    · rintro (rfl | h)
      · exact .inr rfl
      · exact .inl h
  · have hne : e.val / 64 ≠ u.val / 64 := fun h => hw h.symm
    rw [List.getElem?_set_ne hne]
    have hue : u ≠ e := fun h => hw (by rw [h])
    simp only [hue, false_or]
    constructor
    · rintro ⟨w, hw', hb⟩
      rcases hL2 _ _ hw' with ho | ⟨_, rfl⟩
      · exact ⟨w, ho, hb⟩
      · simp at hb
    · rintro ⟨w, hw', hb⟩
      exact ⟨w, hL1 _ _ hw', hb⟩

private theorem vec_write_u64 {v : alloc.vec.Vec U64} {i : Usize} {x : U64} {back : U64 → alloc.vec.Vec U64}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) v i = Result.ok (x, back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨old, read, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hi, rfl⟩ := Leap.Refinement.Models.vec_index_val read
  exact ⟨List.getElem?_eq_getElem hi, alloc.vec.Vec.set_val_eq v i⟩

/-- `grow_deps_ok` pads the bitset with zero words. -/
private theorem grow_deps_ok_spec {sm sm' : parse.StreamMemo} {word : Usize}
    (h : parse.StreamMemo.grow_deps_ok sm word = Result.ok sm') :
    sm'.param_ok = sm.param_ok ∧ ∃ n, sm'.deps_ok.val = sm.deps_ok.val.resize n 0#u64 := by
  unfold parse.StreamMemo.grow_deps_ok at h
  simp only [lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨rfl, ?_⟩
  unfold alloc.vec.Vec.resize at hv
  split at hv
  · cases Result.ok_injective hv; exact ⟨_, alloc.vec.Vec.from_val _ _⟩
  · obtain ⟨z, hz, hv⟩ := bind_eq_ok hv
    have : z = 0#u64 := by simpa [core.clone.CloneU64, core.clone.impls.CloneU64.clone] using hz.symm
    subst this
    cases Result.ok_injective hv; exact ⟨_, alloc.vec.Vec.from_val _ _⟩

/-- A resize that keeps every old word pads with zero words. -/
private theorem resize_extends {old : List U64} {n : Nat} (hn : old.length ≤ n) :
    (∀ (i : Nat) (w : U64), old[i]? = some w → (old.resize n 0#u64)[i]? = some w) ∧
    (∀ (i : Nat) (w : U64), (old.resize n 0#u64)[i]? = some w → old[i]? = some w ∨ (old[i]? = none ∧ w = 0#u64)) := by
  have hr : old.resize n 0#u64 = old ++ List.replicate (n - old.length) 0#u64 := by
    simp [List.resize, List.take_of_length_le hn]
  rw [hr]
  refine ⟨fun i w h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h,
    fun i w h => ?_⟩
  by_cases hi : i < old.length
  · rw [List.getElem?_append_left hi] at h; exact .inl h
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at h
    split at h
    · cases h; exact .inr ⟨List.getElem?_eq_none (by omega), rfl⟩
    · cases h

private theorem grown_extends {old L : List U64} {n : Nat} {word : Nat} (hL : L = old.resize n 0#u64)
    (hge : old.length ≤ word) (hlt : word < L.length) :
    (∀ (i : Nat) (w : U64), old[i]? = some w → L[i]? = some w) ∧
    (∀ (i : Nat) (w : U64), L[i]? = some w → old[i]? = some w ∨ (old[i]? = none ∧ w = 0#u64)) := by
  subst hL
  have hlen : (old.resize n 0#u64).length = n := by
    simp only [List.resize, ge_iff_le, Nat.zero_le, ↓reduceIte, List.length_append, List.length_take,
      List.length_replicate]
    omega
  rw [hlen] at hlt
  exact resize_extends (by omega)

private theorem deps_index_facts (e : U32) :
    (UScalar.wrapping_shr_IScalar (UScalar.cast .Usize e) 6#i32).val = e.val / 64 ∧
    (UScalar.wrapping_shl_UScalar 1#u64 (UScalar.cast .Usize e &&& 63#usize)).val = 2 ^ (e.val % 64) := by
  have hidx : (UScalar.cast .Usize e).val = e.val := cast_usize_val e
  have hbit : ((UScalar.cast .Usize e) &&& 63#usize).val = e.val % 64 := by rw [usize_and63, hidx]
  refine ⟨by rw [usize_shr6, hidx], ?_⟩
  rw [u64_mask_val _ (by rw [hbit]; omega), hbit]

/-- `StreamMemo::deps_ok` (`parse.rs:297-302`) reads a node's bit. -/
theorem deps_ok_iff {sm : parse.StreamMemo} {e : U32} {b : Bool}
    (h : parse.StreamMemo.impl.deps_ok sm e = Result.ok b) : b = true ↔ MarkedS sm e := by
  obtain ⟨hword, hmask⟩ := deps_index_facts e
  unfold parse.StreamMemo.impl.deps_ok at h
  simp only [lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec] at h
  unfold MarkedS
  simp only [alloc.vec.Vec.deref, Slice.from_val, hword] at h
  cases ho : sm.deps_ok.val[e.val / 64]? with
  | none =>
    rw [ho] at h
    simp only [core.option.Option.is_some_and] at h
    cases Result.ok_injective h
    simp
  | some w =>
    rw [ho] at h
    simp only [core.option.Option.is_some_and,
      parse.StreamMemo.deps_ok.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once, lift,
      bind_ok] at h
    cases Result.ok_injective h
    rw [u64_test_mask _ _ _ hmask]
    simp

/-- `StreamMemo::set_deps_ok` (`parse.rs:309-316`) sets a node's bit and keeps every other bit and the
parameter table. -/
theorem set_deps_ok_spec {sm sm' : parse.StreamMemo} {e : U32}
    (h : parse.StreamMemo.set_deps_ok sm e = Result.ok sm') :
    (∀ u, MarkedS sm' u ↔ u = e ∨ MarkedS sm u) ∧ sm'.param_ok = sm.param_ok := by
  obtain ⟨hword, hmask⟩ := deps_index_facts e
  unfold parse.StreamMemo.set_deps_ok at h
  simp only [lift, bind_ok] at h
  split at h
  · rename_i hge
    obtain ⟨sm1, hg, h⟩ := bind_eq_ok h
    obtain ⟨⟨slot, back⟩, hix, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hp, n, hn⟩ := grow_deps_ok_spec hg
    obtain ⟨hs, hback⟩ := vec_write_u64 hix
    have hge' : sm.deps_ok.val.length ≤ (UScalar.wrapping_shr_IScalar (UScalar.cast .Usize e) 6#i32).val := by
      have := hge; simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val] at this; exact this
    obtain ⟨hL1, hL2⟩ := grown_extends hn hge' (List.getElem?_eq_some_iff.mp hs).1
    rw [hword] at hs
    refine ⟨fun u => ?_, hp⟩
    unfold MarkedS
    rw [hback, hword]
    exact marked_set hL1 hL2 hs hmask u
  · obtain ⟨⟨slot, back⟩, hix, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hs, hback⟩ := vec_write_u64 hix
    rw [hword] at hs
    refine ⟨fun u => ?_, rfl⟩
    unfold MarkedS
    rw [hback, hword]
    exact marked_set (fun _ _ h => h) (fun _ _ h => .inl h) hs hmask u

/-- `StreamMemo::test_and_set_deps_ok` (`parse.rs:318-329`) answers a node's old bit, sets it, and keeps
every other bit and the parameter table. -/
theorem test_and_set_deps_ok_spec {sm sm' : parse.StreamMemo} {e : U32} {b : Bool}
    (h : parse.StreamMemo.test_and_set_deps_ok sm e = Result.ok (b, sm')) :
    (b = true ↔ MarkedS sm e) ∧ (∀ u, MarkedS sm' u ↔ u = e ∨ MarkedS sm u) ∧
      sm'.param_ok = sm.param_ok := by
  obtain ⟨hword, hmask⟩ := deps_index_facts e
  unfold parse.StreamMemo.test_and_set_deps_ok at h
  simp only [lift, bind_ok] at h
  have old_bit : ∀ {L : List U64} {slot : U64},
      (∀ (i : Nat) (w : U64), L[i]? = some w → sm.deps_ok.val[i]? = some w ∨ (sm.deps_ok.val[i]? = none ∧ w = 0#u64)) →
      L[e.val / 64]? = some slot → (slot.val.testBit (e.val % 64) = true ↔ MarkedS sm e) := by
    intro L slot hL2 hs
    unfold MarkedS
    rcases hL2 _ _ hs with ho | ⟨ho, rfl⟩
    · rw [ho]; simp
    · rw [ho]; simp
  split at h
  · rename_i hge
    obtain ⟨sm1, hg, h⟩ := bind_eq_ok h
    obtain ⟨⟨slot, back⟩, hix, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, n, hn⟩ := grow_deps_ok_spec hg
    obtain ⟨hs, hback⟩ := vec_write_u64 hix
    have hge' : sm.deps_ok.val.length ≤ (UScalar.wrapping_shr_IScalar (UScalar.cast .Usize e) 6#i32).val := by
      have := hge; simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val] at this; exact this
    obtain ⟨hL1, hL2⟩ := grown_extends hn hge' (List.getElem?_eq_some_iff.mp hs).1
    rw [hword] at hs
    refine ⟨by rw [u64_test_mask _ _ _ hmask]; exact old_bit hL2 hs, fun u => ?_, hp⟩
    unfold MarkedS
    rw [hback, hword]
    exact marked_set hL1 hL2 hs hmask u
  · obtain ⟨⟨slot, back⟩, hix, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hs, hback⟩ := vec_write_u64 hix
    rw [hword] at hs
    refine ⟨by rw [u64_test_mask _ _ _ hmask]; exact old_bit (fun _ _ h => .inl h) hs, fun u => ?_, rfl⟩
    unfold MarkedS
    rw [hback, hword]
    exact marked_set (fun _ _ h => h) (fun _ _ h => .inl h) hs hmask u

/-- A step of the recording walk keeps every checked node checked, pushes each newly checked node onto the
worklist, and keeps the parameter table. -/
def MarkStepS (sm : parse.StreamMemo) (todo : List U32) (sm' : parse.StreamMemo) (todo' : List U32) : Prop :=
  (∀ u, MarkedS sm u → MarkedS sm' u) ∧ (∀ u, MarkedS sm' u → MarkedS sm u ∨ u ∈ todo') ∧
    (∀ u ∈ todo, u ∈ todo') ∧ sm'.param_ok = sm.param_ok

theorem MarkStepS.refl (sm : parse.StreamMemo) (todo : List U32) : MarkStepS sm todo sm todo :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => h, rfl⟩

theorem MarkStepS.trans {s1 s2 s3 : parse.StreamMemo} {t1 t2 t3 : List U32} (h1 : MarkStepS s1 t1 s2 t2)
    (h2 : MarkStepS s2 t2 s3 t3) : MarkStepS s1 t1 s3 t3 :=
  ⟨fun u h => h2.1 u (h1.1 u h), fun u h => (h2.2.1 u h).elim (fun h => (h1.2.1 u h).imp id (h2.2.2.1 u)) .inr,
    fun u h => h2.2.2.1 u (h1.2.2.1 u h), h2.2.2.2.trans h1.2.2.2⟩

/-- Checking the child `c` (`parse.rs:2397-2435`): test and set its bit, and push it onto the worklist when
it was not checked before. -/
theorem markS {sm sm' : parse.StreamMemo} {c : U32} {b : Bool} {todo todo' : alloc.vec.Vec U32}
    (hm : parse.StreamMemo.test_and_set_deps_ok sm c = Result.ok (b, sm'))
    (hp : (if b then Result.ok todo else alloc.vec.Vec.push todo c) = Result.ok todo') :
    MarkStepS sm todo.val sm' todo'.val ∧ (∀ u ∈ todo'.val, u ∈ todo.val ∨ u = c) ∧ MarkedS sm' c := by
  obtain ⟨hb, hmk, hpar⟩ := test_and_set_deps_ok_spec hm
  have hmono : ∀ u, MarkedS sm u → MarkedS sm' u := fun u hu => (hmk u).mpr (.inr hu)
  have hc : MarkedS sm' c := (hmk c).mpr (.inl rfl)
  cases b with
  | true =>
    simp only [↓reduceIte] at hp
    cases Result.ok_injective hp
    refine ⟨⟨hmono, fun u hu => .inl ?_, fun _ h => h, hpar⟩, fun _ h => .inl h, hc⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact hb.mp rfl
    · exact hu
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    have hv := push_val hp
    refine ⟨⟨hmono, fun u hu => ?_, fun u hu => by rw [hv]; simp [hu], hpar⟩,
      fun u hu => by rw [hv] at hu; simpa using hu, hc⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact .inr (by rw [hv]; simp)
    · exact .inl hu

/-- The last child's push, written as a branch on the old bit. -/
theorem push_last {α : Type} {b : Bool} {t : alloc.vec.Vec U32} {c : U32} {K : alloc.vec.Vec U32 → Result α}
    {r : α} (h : (if b then K t else do let t' ← alloc.vec.Vec.push t c; K t') = Result.ok r) :
    ∃ t', (if b then Result.ok t else alloc.vec.Vec.push t c) = Result.ok t' ∧ K t' = Result.ok r := by
  cases b with
  | true => simp only [↓reduceIte] at h ⊢; exact ⟨t, rfl, h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨t', hp, h⟩ := bind_eq_ok h
    exact ⟨t', hp, h⟩

/-- One step of the recording walk keeps `ClosedS`: the popped node's constants are declared and its
children are checked. -/
theorem closedS_step {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node}
    {sm sm' : parse.StreamMemo} {todo1 todo' : List U32} {e : U32} {x : expr_ast.Node}
    (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (hcs : ClosedS (Declared inp) nodes sm (todo1 ++ [e]))
    (hx : nodes e.val = some x) (hms : MarkStepS sm todo1 sm' todo')
    (hcon : ∀ n ∈ nodeConsts x, Declared inp n) (hch : ∀ c ∈ nodeChildren x, MarkedS sm' c) :
    ClosedS (Declared inp') nodes sm' todo' := by
  refine ⟨fun u y hm hy => ?_, fun u hm => ?_⟩
  · rcases hms.2.1 u hm with hm0 | ht
    · rcases hcs.1 u y hm0 hy with hin | ⟨h1, h2⟩
      · rcases List.mem_append.mp hin with hin | hin
        · exact .inl (hms.2.2.1 u hin)
        · simp only [List.mem_singleton] at hin
          subst hin
          rw [hx] at hy
          cases hy
          exact .inr ⟨fun n hn => (hdecl n).mpr (hcon n hn), hch⟩
      · exact .inr ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => hms.1 c (h2 c hc)⟩
    · exact .inl ht
  · rcases hms.2.1 u hm with hm0 | ht
    · rcases hcs.2 u hm0 with hin | hc
      · rcases List.mem_append.mp hin with hin | hin
        · exact .inl (hms.2.2.1 u hin)
        · simp only [List.mem_singleton] at hin
          subst hin
          exact .inr ⟨x, hx⟩
      · exact .inr hc
    · exact .inl ht

/-- Induction over the nodes actually popped by a successful recording walk. Each step supplies its literal
check, declared constants and the bits set on its children. -/
theorem depS_loop_induct {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (P : parse.Input → List U32 → Prop)
    (done_ : ∀ a, out.2.1 = a → P a ([] : List _))
    (step : ∀ (a b : parse.Input) (tail next : List U32) (e : U32) (nd : expr_ast.Node),
      termCell a.t.scope e.val = some nd →
      b.t = a.t → b.env = a.env → b.views = a.views → b.recording_deps = a.recording_deps →
      b.base_verdicts = a.base_verdicts → b.dependencies = a.dependencies →
      WalkLiteral a b nd → MarkStepS a.stream_memo tail b.stream_memo next →
      (∀ u ∈ next, u ∈ tail ∨ u ∈ nodeChildren nd) →
      (∀ n ∈ nodeConsts nd, Declared a n) → (∀ c ∈ nodeChildren nd, MarkedS b.stream_memo c) →
      P b next → P a (tail ++ [e])) :
    ∀ todo self, parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope → TermCellsDecode self.t.scope → P self todo.val := by
  partial_induct parse.Input.check_dependencies_monotonic_loop_loop
  intro loop ih todo self h accepted wf hcells
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  rcases vec_pop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, htodo⟩
  · cases Result.ok_injective h
    rw [hnil]
    exact done_ _ rfl
  rw [htodo]
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  have hlt : e.val < termLen self.t.scope := by
    have hnv' := hnv
    unfold scope_backend.Storage.view_node at hnv'
    simp only [lift, bind_ok] at hnv'
    obtain ⟨p, hp, -⟩ := bind_eq_ok hnv'
    have hc' := wf.packed.arenaCell_of_packed_uncached hp
    rw [cast_usize_val] at hc'
    exact wf.packed.some_lt hc'
  obtain ⟨nd, hcell⟩ := hcells e.val hlt
  have hv := view_node_cell wf.packed wf.extra hnv hcell
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases nv with
  | Const n emp =>
    obtain ⟨_, _, _, -, -, -, hnd, -⟩ := hv
    subst hnd
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok d =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      exact step self self todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl rfl rfl (MarkStepS.refl _ _)
        (fun u hu => .inl hu)
        (by simp only [nodeConsts, List.mem_singleton]; rintro _ rfl; exact ⟨d, hr⟩)
        (by simp [nodeChildren]) (ih todo1 self h accepted wf hcells)
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | App a b | Lam a b | Pi a b =>
    subst hv
    cases Result.ok_injective hs1
    simp only at hs2
    obtain ⟨⟨b1, sm⟩, hm1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨todo3, hif1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨b2, sm1⟩, hm2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨todo4, hif2, hs2⟩ := push_last
      (K := fun t => Result.ok (Sum.inl (({ self with stream_memo := sm1 } : parse.Input), t))) hs2
    cases Result.ok_injective hs2
    obtain ⟨ms1, nx1, mk1⟩ := markS hm1 hif1
    obtain ⟨ms2, nx2, mk2⟩ := markS hm2 hif2
    dsimp only at h
    refine step self { self with stream_memo := sm1 } todo1.val todo4.val e _ hcell
      rfl rfl rfl rfl rfl rfl rfl (ms1.trans ms2) ?_
      (by simp [nodeConsts]) ?_ (ih todo4 _ h accepted wf hcells)
    · intro u hu
      rcases nx2 u hu with hu | rfl
      · rcases nx1 u hu with hu | rfl
        · exact .inl hu
        · exact .inr (by simp [nodeChildren])
      · exact .inr (by simp [nodeChildren])
    · simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      · exact ms2.1 _ mk1
      · exact mk2
  | Let a b c =>
    subst hv
    obtain ⟨⟨b1, sm⟩, hm1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨todo3, hif1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨b2, sm1⟩, hm2, hs1⟩ := bind_eq_ok hs1
    obtain ⟨todo4, hif2, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨b3, sm2⟩, hm3, hs1⟩ := bind_eq_ok hs1
    obtain ⟨todo5, hif3, hs1⟩ := push_last
      (K := fun t => Result.ok (Sum.inr (Sum.inl (({ self with stream_memo := sm2 } : parse.Input), t)))) hs1
    cases Result.ok_injective hs1
    simp only at hs2
    cases Result.ok_injective hs2
    obtain ⟨ms1, nx1, mk1⟩ := markS hm1 hif1
    obtain ⟨ms2, nx2, mk2⟩ := markS hm2 hif2
    obtain ⟨ms3, nx3, mk3⟩ := markS hm3 hif3
    dsimp only at h
    refine step self { self with stream_memo := sm2 } todo1.val todo5.val e _ hcell
      rfl rfl rfl rfl rfl rfl rfl ((ms1.trans ms2).trans ms3) ?_
      (by simp [nodeConsts]) ?_ (ih todo5 _ h accepted wf hcells)
    · intro u hu
      rcases nx3 u hu with hu | rfl
      · rcases nx2 u hu with hu | rfl
        · rcases nx1 u hu with hu | rfl
          · exact .inl hu
          · exact .inr (by simp [nodeChildren])
        · exact .inr (by simp [nodeChildren])
      · exact .inr (by simp [nodeChildren])
    · simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact ms3.1 _ (ms2.1 _ mk1)
      · exact ms3.1 _ mk2
      · exact mk3
  | Proj n k a =>
    subst hv
    obtain ⟨⟨b1, sm⟩, hm1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨todo3, hif1, hs1⟩ := bind_eq_ok hs1
    obtain ⟨ms1, nx1, mk1⟩ := markS hm1 hif1
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok d =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      refine step self { self with stream_memo := sm } todo1.val todo3.val e _ hcell
        rfl rfl rfl rfl rfl rfl rfl ms1 ?_ ?_ ?_ (ih todo3 _ h accepted wf hcells)
      · intro u hu
        rcases nx1 u hu with hu | rfl
        · exact .inl hu
        · exact .inr (by simp [nodeChildren])
      · simp only [nodeConsts, List.mem_singleton]
        rintro _ rfl
        exact (declared_congr (inp' := { self with stream_memo := sm }) rfl rfl).mp ⟨d, hr⟩
      · simp only [nodeChildren, List.mem_singleton]
        rintro _ rfl
        exact mk1
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | Nat =>
    obtain ⟨kk, rfl⟩ := hv
    obtain ⟨sl, hsl, hs1⟩ := bind_eq_ok hs1
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok u =>
      cases u
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      exact step self self todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl rfl ⟨rfl, hr⟩ (MarkStepS.refl _ _)
        (fun u hu => .inl hu) (by simp [nodeConsts]) (by simp [nodeChildren])
        (ih todo1 self h accepted wf hcells)
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | Str =>
    obtain ⟨kk, rfl⟩ := hv
    obtain ⟨⟨r, self1⟩, hsl, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Ok u =>
      cases u
      obtain ⟨bb, rfl⟩ := string_literal_support_package hsl
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      exact step self { self with string_package := bb } todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl rfl
        ⟨_, hsl, rfl⟩ (MarkStepS.refl _ _)
        (fun u hu => .inl hu) (by simp [nodeConsts]) (by simp [nodeChildren])
        (ih todo1 _ h accepted wf hcells)
    | Err e1 =>
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      dsimp only at h
      rw [← Result.ok_injective h] at accepted
      cases accepted
  | Bound j | Free j | «Sort» j =>
    subst hv
    cases Result.ok_injective hs1
    simp only at hs2
    cases Result.ok_injective hs2
    dsimp only at h
    exact step self self todo1.val todo1.val e _ hcell rfl rfl rfl rfl rfl rfl rfl (MarkStepS.refl _ _)
      (fun u hu => .inl hu) (by simp [nodeConsts]) (by simp [nodeChildren])
      (ih todo1 self h accepted wf hcells)

/-- `check_dependencies_monotonic`'s worklist loop (`parse.rs:2389-2428`): when it succeeds, every checked
node names only declared constants at and below it, the nodes checked before stay checked, and it
checks only nodes below its worklist. -/
theorem depS_loop_ok :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope → TermCellsDecode self.t.scope →
      ClosedS (Declared self) (termCell self.t.scope) self.stream_memo todo.val →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ out.2.1.dependencies = self.dependencies ∧
        out.2.1.stream_memo.param_ok = self.stream_memo.param_ok ∧
        ClosedS (Declared out.2.1) (termCell self.t.scope) out.2.1.stream_memo ([] : List _) ∧
        (∀ u, MarkedS self.stream_memo u → MarkedS out.2.1.stream_memo u) ∧
        MarksBound (termCell self.t.scope) (MarkedS self.stream_memo) (MarkedS out.2.1.stream_memo)
          todo.val := by
  intro todo self out run accepted wf hcells
  let P := fun (self : parse.Input) (todo : List U32) =>
    ClosedS (Declared self) (termCell self.t.scope) self.stream_memo todo →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ out.2.1.dependencies = self.dependencies ∧
        out.2.1.stream_memo.param_ok = self.stream_memo.param_ok ∧
        ClosedS (Declared out.2.1) (termCell self.t.scope) out.2.1.stream_memo ([] : List _) ∧
        (∀ u, MarkedS self.stream_memo u → MarkedS out.2.1.stream_memo u) ∧
        MarksBound (termCell self.t.scope) (MarkedS self.stream_memo) (MarkedS out.2.1.stream_memo) todo
  apply depS_loop_induct (out := out) P _ _ todo self run accepted wf hcells
  · intro a eq hcs
    rw [eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcs, fun _ h => h, fun _ _ _ _ hu => .inl hu⟩
  · intro self self' tail next e nd hcell ht he hv hrd _ hdp _ hms htq hcon hch ih hcs
    have hcs' := closedS_step (inp' := self') (fun n => declared_congr hv he) hcs hcell hms hcon hch
    obtain ⟨h1, h2, h3, h0, hd, hpar, h4, hmono, hb⟩ := ih (by rw [ht]; exact hcs')
    refine ⟨h1.trans ht, h2.trans he, h3.trans hv, h0.trans hrd, hd.trans hdp, hpar.trans hms.2.2.2,
      by rw [ht] at h4; exact h4, fun u hu => hmono u (hms.1 u hu), ?_⟩
    intro P hcl htP u hu
    rw [ht] at hb
    have heP : P e := htP e (List.mem_append_right _ (List.mem_singleton_self e))
    have htd2 : ∀ c ∈ next, P c := fun c hc => by
      rcases htq c hc with hc | hc
      · exact htP c (List.mem_append_left _ hc)
      · exact hcl e nd heP hcell c hc
    rcases hb P hcl htd2 u hu with hm | hm
    · rcases hms.2.1 u hm with hm | hm
      · exact .inl hm
      · exact .inr (htd2 u hm)
    · exact .inr hm

/-- The dependency table in use is closed: the stream memo's checked bits when recording, with the plain
table empty, and the plain table otherwise. -/
def DepClosed (inp : parse.Input) : Prop :=
  if inp.recording_deps then
    ClosedS (Declared inp) (termCell inp.t.scope) inp.stream_memo ([] : List _) ∧ ∀ j, memoFlag inp.dependencies j = false
  else ClosedB (Declared inp) (termCell inp.t.scope) inp.dependencies ([] : List _)

/-- A node the dependency table in use marks. -/
def DepMarked (inp : parse.Input) (u : U32) : Prop :=
  if inp.recording_deps then MarkedS inp.stream_memo u else MarkedB inp.dependencies u

/-- `check_dependencies` (`parse.rs:2352-2371`): when it succeeds, every constant named at or below
`root` is declared, the dependency table stays closed, and every node it newly marks lies in every
child-closed set containing `root`. -/
theorem dep_ok {self self' : parse.Input} {root : U32} (hwf : TermStoreWF self.t.scope)
    (hcells : TermCellsDecode self.t.scope) (hdc : DepClosed self) (h : parse.Input.check_dependencies self root = Result.ok (.Ok (), self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
      self'.recording_deps = self.recording_deps ∧ DepClosed self' ∧
      (∀ n, ConstReach (termCell self.t.scope) root n → Declared self n) ∧
      MarksBound (termCell self.t.scope) (DepMarked self) (DepMarked self') [root] := by
  unfold parse.Input.check_dependencies at h
  cases hrec : self.recording_deps with
  | true =>
    simp only [hrec, ↓reduceIte] at h
    have hdcS : ClosedS (Declared self) (termCell self.t.scope) self.stream_memo [] ∧
        ∀ j, memoFlag self.dependencies j = false := by
      simpa [DepClosed, hrec] using hdc
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hbm := deps_ok_iff hb
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hroot : MarkedS self.stream_memo root := hbm.mp rfl
      exact ⟨rfl, rfl, rfl, hrec, hdc, fun n hr => hdcS.1.reach hr hroot, fun _ _ _ _ hu => .inl hu⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold parse.Input.check_dependencies_monotonic at h
      obtain ⟨⟨todo, v⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨cleared, hclr, h⟩ := bind_eq_ok h
      obtain ⟨sm, hset, h⟩ := bind_eq_ok h
      obtain ⟨todo2, hpush, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, self1, todo3⟩, hloop, h⟩ := bind_eq_ok h
      have empty : cleared.val = [] := by
        unfold alloc.vec.Vec.clear at hclr; cases Result.ok_injective hclr; rfl
      have one : todo2.val = [root] := by rw [push_val hpush, empty]; rfl
      obtain ⟨hmk, -⟩ := set_deps_ok_spec hset
      obtain ⟨berr, hberr, h⟩ := bind_eq_ok h
      cases res with
      | Err e1 =>
        exfalso
        cases berr
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases (Prod.mk.inj (Result.ok_injective h)).1
        · simp only [↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok u =>
        cases u
        have hb0 : berr = false := by simpa [core.result.Result.is_err] using hberr.symm
        subst hb0
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcs0 : ClosedS (Declared { self with stream_memo := sm, dep_todo := v })
            (termCell self.t.scope) sm todo2.val := by
          rw [one]
          refine ⟨fun u x hm hx => ?_, fun u hm => ?_⟩
          · rcases (hmk u).mp hm with rfl | hm
            · exact .inl (List.mem_singleton_self _)
            · rcases hdcS.1.1 u x hm hx with hin | ⟨h1, h2⟩
              · cases hin
              · exact .inr ⟨fun n hn => (declared_congr rfl rfl).mpr (h1 n hn),
                  fun c hc => (hmk c).mpr (.inr (h2 c hc))⟩
          · rcases (hmk u).mp hm with rfl | hm
            · exact .inl (List.mem_singleton_self _)
            · rcases hdcS.1.2 u hm with hin | hx
              · cases hin
              · exact .inr hx
        obtain ⟨h1, h2, h3, h0, hd, -, hcs, hmono, hbnd⟩ :=
          depS_loop_ok todo2 { self with stream_memo := sm, dep_todo := v } _ hloop rfl hwf hcells hcs0
        have hrec1 : self1.recording_deps = true := h0.trans hrec
        have hroot1 : MarkedS self1.stream_memo root := hmono root ((hmk root).mpr (.inl rfl))
        refine ⟨h1, h2, h3, hrec1, ?_, fun n hr => (declared_congr h3 h2).mp (hcs.reach hr hroot1), ?_⟩
        · simp only [DepClosed, hrec1, ↓reduceIte]
          refine ⟨?_, fun j => ?_⟩
          · rw [h1]; exact hcs
          · rw [hd]; exact hdcS.2 j
        · intro P hcl hP u hu
          simp only [DepMarked, hrec, hrec1, ↓reduceIte] at hu ⊢
          rcases hbnd P hcl (by rw [one]; exact hP) u hu with hm | hp
          · rcases (hmk u).mp hm with rfl | hm
            · exact .inr (hP _ (List.mem_singleton_self _))
            · exact .inl hm
          · exact .inr hp
  | false =>
    simp only [hrec, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
      bind_ok] at h
    have hdcB : ClosedB (Declared self) (termCell self.t.scope) self.dependencies [] := by
      simpa [DepClosed, hrec] using hdc
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨deps, cover, h⟩ := bind_eq_ok h
    obtain ⟨⟨old, marked⟩, mark, h⟩ := bind_eq_ok h
    obtain ⟨ht, he, hvw, hrd, prev, markedAt, tailK⟩ := mark_dependency_ok mark
    change marked.t = self.t at ht
    change marked.env = self.env at he
    change marked.views = self.views at hvw
    change marked.recording_deps = false at hrd
    have markEq (u) : MarkedB marked.dependencies u ↔ u = root ∨ MarkedB self.dependencies u := by
      rw [markedAt]
      simp only [MarkedB, memo_cover_flag cover]
    have atRoot := (markEq root).2 (.inl rfl)
    have hdecl : ∀ n, Declared marked n ↔ Declared self n := fun n => declared_congr hvw he
    have tail1 : MemoTailClear marked.dependencies := tailK (memo_cover_tail cover hdcB.tail)
    have hrd' : marked.recording_deps = false := hrd
    cases old with
    | true =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have rootOld : MarkedB self.dependencies root := by
        change memoFlag deps root.val = true at prev
        rwa [memo_cover_flag cover] at prev
      have same : ∀ u, MarkedB marked.dependencies u ↔ MarkedB self.dependencies u := fun u =>
        ⟨fun hm => ((markEq u).1 hm).elim (fun e => e ▸ rootOld) id, fun hm => (markEq u).2 (.inr hm)⟩
      refine ⟨ht, he, hvw, hrd', ?_, fun n hr => hdcB.reach hr rootOld, ?_⟩
      · simp only [DepClosed, hrd', Bool.false_eq_true, ↓reduceIte]
        rw [ht]
        exact ⟨fun u x hm hx => (hdcB.1 u x ((same u).1 hm) hx).imp id
            (fun ⟨h1, h2⟩ => ⟨fun n hn => (hdecl n).2 (h1 n hn), fun c hc => (same c).2 (h2 c hc)⟩),
          fun u hm => hdcB.2 u ((same u).1 hm), tail1⟩
      · intro P _ _ u hu
        simp only [DepMarked, hrd', hrec, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        exact .inl ((same u).1 hu)
    | false =>
      obtain ⟨⟨_, v⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨cleared, clear_, h⟩ := bind_eq_ok h
      obtain ⟨todo, pushed, h⟩ := bind_eq_ok h
      have empty : cleared.val = [] := by
        unfold alloc.vec.Vec.clear at clear_; cases Result.ok_injective clear_; rfl
      have one : todo.val = [root] := by rw [push_val pushed, empty]; rfl
      obtain ⟨⟨r, visited, rest⟩, walk, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hcb0 : ClosedB (Declared { marked with dep_todo := v }) (termCell marked.t.scope)
          marked.dependencies todo.val := by
        rw [one, ht]
        refine ⟨fun u x hm hx => ?_, fun u hm => ?_, tail1⟩
        · rcases (markEq u).1 hm with rfl | hm
          · exact .inl (List.mem_singleton_self _)
          · rcases hdcB.1 u x hm hx with hin | ⟨h1, h2⟩
            · cases hin
            · exact .inr ⟨fun n hn => (hdecl n).2 (h1 n hn), fun c hc => (markEq c).2 (.inr (h2 c hc))⟩
        · rcases (markEq u).1 hm with rfl | hm
          · exact .inl (List.mem_singleton_self _)
          · rcases hdcB.2 u hm with hin | hx
            · cases hin
            · exact .inr hx
      obtain ⟨h1, h2, h3, h0, hcl, hG, hbnd⟩ :=
        depB_loop_ok todo { marked with dep_todo := v } _ walk rfl (ht ▸ hwf) (ht ▸ hcells) [root] hcb0
          (by simp [atRoot])
      change visited.t = marked.t at h1
      change visited.env = marked.env at h2
      change visited.views = marked.views at h3
      change visited.recording_deps = marked.recording_deps at h0
      change MarksBound (termCell marked.t.scope) (MarkedB marked.dependencies) (MarkedB visited.dependencies)
        todo.val at hbnd
      change ClosedB (Declared visited) (termCell marked.t.scope) visited.dependencies [] at hcl
      rw [ht] at hbnd hcl
      have rootV : MarkedB visited.dependencies root := hG root (List.mem_singleton_self _)
      have hrv : visited.recording_deps = false := h0.trans hrd'
      refine ⟨h1.trans ht, h2.trans he, h3.trans hvw, hrv, ?_,
        fun n hr => (declared_congr (h3.trans hvw) (h2.trans he)).mp (hcl.reach hr rootV), ?_⟩
      · simp only [DepClosed, hrv, Bool.false_eq_true, ↓reduceIte]
        rw [h1, ht]
        exact hcl
      · intro P hcl' hP u hu
        simp only [DepMarked, hrv, hrec, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        rcases hbnd P hcl' (by rw [one]; exact hP) u hu with hm | hp
        · rcases (markEq u).1 hm with rfl | hm
          · exact .inr (hP _ (List.mem_singleton_self _))
          · exact .inl hm
        · exact .inr hp


end Layered.Check

namespace Layered.Session

open Layered.Check

/-! ### Literal admission -/

def LiteralAt (nodes : Nat → Option expr_ast.Node) (root : U32) (nm : Lean.Name) : Prop :=
  ∃ e, NodeBelow nodes root e ∧
    (((∃ k, nodes e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
     ((∃ x, nodes e.val = some (.Str x)) ∧ nm ∈ strLitNames))

/-- The literal dependencies of the marked roots and the cached string flag are spelled. -/
structure LiteralAdmission (inp : parse.Input) : Prop where
  cached : inp.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm
  memo : ∀ root nm, DepMarked inp root → LiteralAt (termCell inp.t.scope) root nm → Spelled inp.env nm

end Layered.Session
