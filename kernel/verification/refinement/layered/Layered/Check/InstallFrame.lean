import Layered.Check.CheckBlockBasics
import Layered.Check.UniverseScopeFrame

/-!
# Framing `parse.Input.install`

The passes inside `parse.Input.install` and the mutual definition block (dependency marking, string literal
support, universe scope, uninterpreted-expression and fingerprint checks) keep the input's core fields
(`InputInstallCoreEq`) and its outer state (`InputOuterEq`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- Outer state fields of `parse.Input` untouched by non-batch declaration checking/framing helpers: the job
queue, the pending and pooled checks, the module views, the transaction and its failure flag, the ingest
tables, the clique and the base verdicts (written only by `Input::new` and `thaw`). The
cached context and the generation counter are not among them: a declaration that captures the context may
install a new one. -/
def InputOuterEq (a b : parse.Input) : Prop :=
  a.jobs = b.jobs ∧ a.stores = b.stores ∧ a.views = b.views ∧ a.transaction = b.transaction ∧
  a.transaction_failed = b.transaction_failed ∧ a.names = b.names ∧ a.levels = b.levels ∧ a.exprs = b.exprs ∧
  a.clique = b.clique ∧ a.base_verdicts = b.base_verdicts

theorem InputOuterEq.refl (a : parse.Input) : InputOuterEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem InputOuterEq.trans {a b c : parse.Input}
    (h1 : InputOuterEq a b) (h2 : InputOuterEq b c) : InputOuterEq a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7,
    a8.trans b8, a9.trans b9, a10.trans b10⟩

/-- The fields of the input a block check may change between its entry `s` and a stage `cur`: the
terms, the environment, the cached context and its generation counter, the package verdicts, the string-package flag,
the dependency, level-parameter and parameter-mask memos with their work lists and undo log, and the transaction flag.
Every other field (the jobs, the store pool, the fingerprints, the views, the parser maps, the base verdicts, the
transaction, …) is `s`'s, so the positive clauses of `Rep` that read only those transport from the entry `Rep`. S0 and the routes carry it
beside the stage invariant (`BlockFrontOut.frame`, `BlockRouteOk`). -/
def BlockInputFrame (s cur : parse.Input) : Prop :=
  cur = { s with
    t := cur.t, env := cur.env, context := cur.context, generations := cur.generations,
    package_verdicts := cur.package_verdicts, string_package := cur.string_package,
    dependencies := cur.dependencies, dep_todo := cur.dep_todo, level_param_ids := cur.level_param_ids,
    level_masks := cur.level_masks, param_mask_table := cur.param_mask_table, param_mask_ids := cur.param_mask_ids,
    expr_param_ok := cur.expr_param_ok, param_todo := cur.param_todo, dependency_undo := cur.dependency_undo,
    transaction_failed := cur.transaction_failed }

/-- Reflexivity of `BlockInputFrame`. -/
theorem BlockInputFrame.refl (s : parse.Input) : BlockInputFrame s s := by
  unfold BlockInputFrame
  cases s; rfl

/-- Transitivity of `BlockInputFrame`. -/
theorem BlockInputFrame.trans {a b c : parse.Input}
    (h1 : BlockInputFrame a b) (h2 : BlockInputFrame b c) : BlockInputFrame a c := by
  unfold BlockInputFrame at h1 h2 ⊢
  rw [h2, h1]

/-- Core fields of `parse.Input` untouched by dependency/scope/fingerprint passes inside `parse.Input.install`. -/
def InputInstallCoreEq (a b : parse.Input) : Prop :=
  a.t = b.t ∧ a.env = b.env ∧ a.package_verdicts = b.package_verdicts ∧
    a.context = b.context ∧ a.generations = b.generations ∧ InputOuterEq a b

theorem InputInstallCoreEq.refl (a : parse.Input) : InputInstallCoreEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, InputOuterEq.refl a⟩

theorem InputInstallCoreEq.trans {a b c : parse.Input}
    (h1 : InputInstallCoreEq a b) (h2 : InputInstallCoreEq b c) : InputInstallCoreEq a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩

theorem string_literal_support_install_core {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)

theorem mark_dependency_install_core {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)

#decompose parse.Input.check_dependencies_loop_loop DepInstC.split
  afterLets (branch 1 (letAt 4 (full))) => DepInstC.next
  afterLets (branch 1 (letAt 3 (full))) => DepInstC.node

private theorem dep_inst_node_continue {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView} {p : parse.Input × alloc.vec.Vec U32}
    (h : DepInstC.node self todo tr nv = Result.ok (.inr (.inl p))) :
    InputInstallCoreEq p.1 self := by
  unfold DepInstC.node at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first | exact InputInstallCoreEq.refl _ | exact string_literal_support_install_core ‹_›

private theorem dep_inst_node_stop {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView}
    {q : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : DepInstC.node self todo tr nv = Result.ok (.inr (.inr q))) :
    InputInstallCoreEq q.2.1 self := by
  unfold DepInstC.node at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first | exact InputInstallCoreEq.refl _ | exact string_literal_support_install_core ‹_›

private theorem dep_inst_next_continue {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView}
    {s1 : alloc.vec.Vec U32 × U32 × U32 ⊕ (parse.Input × alloc.vec.Vec U32) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32)}
    {p : parse.Input × alloc.vec.Vec U32}
    (node : DepInstC.node self todo tr nv = Result.ok s1) (h : DepInstC.next self tr s1 = Result.ok (.inl p)) :
    InputInstallCoreEq p.1 self := by
  unfold DepInstC.next at h
  rcases s1 with s1 | s1 | s1
  · unwind h
    all_goals cases Result.ok_injective h
    all_goals exact InputInstallCoreEq.refl _
  · cases Result.ok_injective h
    exact dep_inst_node_continue node
  · cases Result.ok_injective h

private theorem dep_inst_next_stop {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView}
    {s1 : alloc.vec.Vec U32 × U32 × U32 ⊕ (parse.Input × alloc.vec.Vec U32) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32)}
    {q : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (node : DepInstC.node self todo tr nv = Result.ok s1) (h : DepInstC.next self tr s1 = Result.ok (.inr q)) :
    InputInstallCoreEq q.2.1 self := by
  unfold DepInstC.next at h
  rcases s1 with s1 | s1 | s1
  · unwind h
    all_goals cases Result.ok_injective h
  · cases Result.ok_injective h
  · cases Result.ok_injective h
    exact dep_inst_node_stop node

theorem check_dependencies_loop_install_core :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res →
      InputInstallCoreEq res.2.1 self := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  simp only [← DepInstC.node.eq_def, ← DepInstC.next.eq_def] at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  rcases o with _ | e
  · cases Result.ok_injective h
    exact InputInstallCoreEq.refl _
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨s1, node, h⟩ := bind_eq_ok h
  obtain ⟨s2, next, h⟩ := bind_eq_ok h
  rcases s2 with ⟨self1, todo2⟩ | q
  · exact (ih _ _ _ h).trans (dep_inst_next_continue node next)
  · cases Result.ok_injective h
    exact dep_inst_next_stop node next

theorem check_dependencies_monotonic_loop_install_core :
    ∀ (self : parse.Input) (todo : alloc.vec.Vec U32) res,
      parse.Input.check_dependencies_monotonic_loop self todo = Result.ok res →
      InputInstallCoreEq res.2.1 self := by
  have loopCore : ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok res →
      InputInstallCoreEq res.2.1 self := by
    partial_induct parse.Input.check_dependencies_monotonic_loop_loop
    intro loop ih todo self res h
    unwind h
    all_goals first
      | (cases Result.ok_injective h; first | exact InputInstallCoreEq.refl _ | exact string_literal_support_install_core ‹_›)
      | (have tail := ih _ _ _ h
         first
           | exact tail
           | exact tail.trans (string_literal_support_install_core ‹_›))
  exact fun self todo res h => loopCore todo self res h

theorem check_dependencies_loop_install_core' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = Result.ok res) :
    InputInstallCoreEq res.2.1 self :=
  check_dependencies_loop_install_core _ _ _ h

theorem check_dependencies_monotonic_install_core {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_monotonic self e = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_dependencies_monotonic at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨res, checked, todo⟩, loop, h⟩ := bind_eq_ok h
  have core := check_dependencies_monotonic_loop_install_core _ _ _ loop
  obtain ⟨flag, _, h⟩ := bind_eq_ok h
  cases flag
  · cases Result.ok_injective h
    exact core
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact core

theorem check_dependencies_install_core {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_dependencies at h
  by_cases recording : self.recording_deps = true
  · rw [ite_eq_left recording] at h
    obtain ⟨hit, _, h⟩ := bind_eq_ok h
    cases hit
    · exact check_dependencies_monotonic_install_core h
    · cases Result.ok_injective h
      exact InputInstallCoreEq.refl _
  · rw [ite_eq_right recording] at h
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨flag, marked⟩, mark, h⟩ := bind_eq_ok h
    have core := mark_dependency_install_core mark
    cases flag
    · iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, checked, _⟩, loop, h⟩ := bind_eq_ok h
      have tail := check_dependencies_loop_install_core' loop
      cases Result.ok_injective h
      exact tail.trans core
    · cases Result.ok_injective h
      exact core

abbrev ueOut (res : _root_.Sum parse.Input (error_ast.Error error.Diagnostic × parse.Input)) :
    parse.Input :=
  match res with | .inl x => x | .inr p => p.2

theorem check_uninterpreted_expr_loop0_loop0_eq (params : Slice U32) (i : parse.Input)
    (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : alloc.vec.Vec U32) (expr expr1 nm : U32) (empty : Bool) (s : scope_backend.Storage) (nm1 : U32)
    (empty1 : Bool) (arity : Usize) (levels : smallvec.SmallVec (Array U32 4#usize) U32) (s1 : Slice U32) :
    ∀ (iter : core.slice.iter.Iter U32)
      (res : _root_.Sum parse.Input (error_ast.Error error.Diagnostic × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0_loop0 params iter i root rejects_unsafe m seen
        todo expr expr1 nm empty s nm1 empty1 arity levels s1 = Result.ok res →
      ueOut res = i := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0_loop0
  intro loop ih iter res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact ih _ _ h
theorem check_uninterpreted_expr_loop0_loop0_eq' {params : Slice U32}
    {iter : core.slice.iter.Iter U32} {i : parse.Input} {root : U32} {rejects_unsafe : Bool}
    {m : scope_backend.Meta}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {expr expr1 nm : U32} {empty : Bool} {s : scope_backend.Storage} {nm1 : U32}
    {empty1 : Bool} {arity : Usize} {levels : smallvec.SmallVec (Array U32 4#usize) U32} {s1 : Slice U32}
    {res : _root_.Sum parse.Input (error_ast.Error error.Diagnostic × parse.Input)}
    (h : parse.Input.check_uninterpreted_expr_loop0_loop0 params iter i root rejects_unsafe m seen
      todo expr expr1 nm empty s nm1 empty1 arity levels s1 = Result.ok res) :
    ueOut res = i :=
  check_uninterpreted_expr_loop0_loop0_eq params i root rejects_unsafe m seen todo expr expr1 nm
    empty s nm1 empty1 arity levels s1 iter res h

#decompose parse.Input.check_uninterpreted_expr_loop0 UeInstC.split
  afterLets (branch 1 (afterLets (branch 0 (letAt 3 (full))))) => UeInstC.next
  afterLets (branch 1 (afterLets (branch 0 (letAt 2 (full))))) => UeInstC.node

private theorem ue_inst_node_const {params : Slice U32} {scope : Slice (U32 × Usize)}
    {self : parse.Input} {root : U32} {rejects_unsafe : Bool}
    {m : scope_backend.Meta} {ret1 : alloc.vec.Vec U32} {expr : U32}
    {seen1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {s : scope_backend.Storage} {nm : U32} {empty : Bool}
    {s1 : _}
    (h : UeInstC.node params scope self root rejects_unsafe m ret1 expr seen1 s (.Const nm empty) = Result.ok s1) :
    (∀ p, s1 = .inr (.inl p) → InputInstallCoreEq p.1 self) ∧
    (∀ q, s1 = .inr (.inr q) → InputInstallCoreEq q.2 self) := by
  unfold UeInstC.node at h
  dsimp only at h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun _ hp => (by cases hp), fun _ hq => by cases hq; exact InputInstallCoreEq.refl _⟩
  · iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hs2_eq : ∀ p, s2 = .inr p → p.2 = self.t := by
      intro p hp
      split at hs2
      · obtain ⟨r, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s3, -, hs2⟩ := bind_eq_ok hs2
        cases s3 with
        | inl _ => cases Result.ok_injective hs2; cases hp; rfl
        | inr _ => cases Result.ok_injective hs2; cases hp
      · cases Result.ok_injective hs2; cases hp
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    have hs3_eq : (∀ p, s3 = .inl p → p.2 = self.t) ∧ (∀ p, s3 = .inr p → p.1 = self) := by
      cases s2 with
      | inr p =>
        cases Result.ok_injective hs3
        exact ⟨fun _ hq => by cases hq; exact hs2_eq p rfl, fun _ hq => (by cases hq)⟩
      | inl t =>
        dsimp only at hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
        have hs4_eq : (∀ p, s4 = .inl p → p.2 = self.t) ∧ (∀ p, s4 = .inr p → p.1 = self) := by
          split at hs4
          · iterate 2 obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
            cases Result.ok_injective hs4
            exact ⟨fun _ hq => by cases hq; rfl, fun _ hq => (by cases hq)⟩
          · iterate 2 obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
            obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
            have hue := check_uninterpreted_expr_loop0_loop0_eq' hs6
            cases s6 with
            | inl i3 =>
              cases Result.ok_injective hs4
              exact ⟨fun _ hq => (by cases hq), fun _ hq => by cases hq; exact hue⟩
            | inr p =>
              cases Result.ok_injective hs4
              exact ⟨fun _ hq => by cases hq; exact congrArg parse.Input.t hue, fun _ hq => (by cases hq)⟩
        cases s4 with
        | inl p =>
          cases Result.ok_injective hs3
          exact ⟨fun _ hq => by cases hq; exact hs4_eq.1 p rfl, fun _ hq => (by cases hq)⟩
        | inr p =>
          cases Result.ok_injective hs3
          exact ⟨fun _ hq => (by cases hq), fun _ hq => by cases hq; exact hs4_eq.2 p rfl⟩
    cases s3 with
    | inl p =>
      cases Result.ok_injective h
      refine ⟨fun _ hp => (by cases hp), fun _ hq => ?_⟩
      cases hq
      exact ⟨hs3_eq.1 p rfl, rfl, rfl, rfl, rfl, InputOuterEq.refl _⟩
    | inr p =>
      cases Result.ok_injective h
      refine ⟨fun _ hp => ?_, fun _ hq => (by cases hq)⟩
      cases hp
      rw [hs3_eq.2 p rfl]
      exact InputInstallCoreEq.refl _

private theorem ue_inst_node_other {params : Slice U32} {scope : Slice (U32 × Usize)}
    {self : parse.Input} {root : U32} {rejects_unsafe : Bool}
    {m : scope_backend.Meta} {ret1 : alloc.vec.Vec U32} {expr : U32}
    {seen1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {s : scope_backend.Storage} {nv : scope_backend.NodeView}
    (hnc : ∀ nm empty, nv ≠ .Const nm empty)
    {s1 : _}
    (h : UeInstC.node params scope self root rejects_unsafe m ret1 expr seen1 s nv = Result.ok s1) :
    (∀ p, s1 = .inr (.inl p) → InputInstallCoreEq p.1 self) ∧
    (∀ q, s1 = .inr (.inr q) → InputInstallCoreEq q.2 self) := by
  unfold UeInstC.node at h
  cases nv with
  | Const nm empty => exact (hnc nm empty rfl).elim
  | _ =>
    dsimp only at h
    unwind h using [string_literal_support_install_core]
    all_goals cases Result.ok_injective h
    all_goals constructor
    all_goals intro _ hq
    all_goals first
      | (cases hq; done)
      | (cases hq; exact InputInstallCoreEq.refl _)
      | (cases hq; exact string_literal_support_install_core ‹_›)

theorem check_uninterpreted_expr_loop0_install_core (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      InputInstallCoreEq (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  simp only [← UeInstC.node.eq_def, ← UeInstC.next.eq_def] at h
  obtain ⟨⟨o, ret1⟩, _, h⟩ := bind_eq_ok h
  rcases o with _ | expr
  · cases Result.ok_injective h
    exact InputInstallCoreEq.refl _
  obtain ⟨⟨b, seen1⟩, _, h⟩ := bind_eq_ok h
  change (if b = true then _ else _) = _ at h
  split at h
  · obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hnode, h⟩ := bind_eq_ok h
    obtain ⟨s2, hnext, h⟩ := bind_eq_ok h
    have ⟨hcont, hstop⟩ :
        (∀ p, s1 = .inr (.inl p) → InputInstallCoreEq p.1 self) ∧
        (∀ q, s1 = .inr (.inr q) → InputInstallCoreEq q.2 self) := by
      cases nv with
      | Const nm empty => exact ue_inst_node_const hnode
      | _ => exact ue_inst_node_other (fun _ _ h => by cases h) hnode
    unfold UeInstC.next at hnext
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    rcases s1 with t | p | q
    · obtain ⟨_, _, hnext⟩ := bind_eq_ok hnext
      obtain ⟨_, _, hnext⟩ := bind_eq_ok hnext
      cases Result.ok_injective hnext
      cases Result.ok_injective hs3
      exact ih _ _ _ _ h
    · cases Result.ok_injective hnext
      cases Result.ok_injective hs3
      exact (ih _ _ _ _ h).trans (hcont p rfl)
    · cases Result.ok_injective hnext
      cases Result.ok_injective hs3
      cases Result.ok_injective h
      exact hstop q rfl
  · exact ih _ _ _ _ h
theorem check_uninterpreted_expr_install_core {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_install_core params scope root rejects_unsafe _ _ _ _ _ ‹_›)

theorem params_within_fast_install_core {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = Result.ok (b, self')) :
    InputInstallCoreEq self' self := by
  change InputInstallCoreEq (restoreUniverseScopeCaches self self') self
  rw [params_within_fast_frame h]
  exact InputInstallCoreEq.refl self

theorem check_universe_scope_install_core {self self' : parse.Input}
    {root : U32} {params : Slice U32} {nm : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_universe_scope self root params nm = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_universe_scope at h
  unwind h using [params_within_fast_install_core, check_uninterpreted_expr_install_core]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])

theorem fingerprint_of_install_core {self self' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of self e = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold declaration.identical.fingerprint_of at h
  unwind h
  cases Result.ok_injective h
  exact InputInstallCoreEq.refl _


theorem reserved_shape_axiom_name {a1 : Str} {arity : Usize}
    (h : builtins.reserved_shape a1 = Result.ok (some (arity, .Axiom))) :
    a1 = toStr "propext" ∨ a1 = toStr "Classical.choice" ∨
    a1 = toStr "Quot.sound" ∨ a1 = toStr "Lean.trustCompiler" := by
  have hEq : ∀ t, Str.Insts.CoreCmpPartialEqStr.eq a1 t = Result.ok true → a1 = t := fun t ht => by
    have h0 : Str.Insts.CoreCmpEq.partialEqInst.eq a1 t = Result.ok (decide (a1 = t)) := lawfulEq_str a1 t
    change Str.Insts.CoreCmpEq.partialEqInst.eq a1 t = Result.ok true at ht
    rw [h0] at ht
    exact of_decide_eq_true (Result.ok_injective ht)
  unfold builtins.reserved_shape at h
  iterate 15 (
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b
    swap
    · simp only [↓reduceIte] at h
      cases (Prod.mk.inj (Option.some.inj (Result.ok_injective h))).2
    simp only [Bool.false_eq_true, ↓reduceIte] at h)
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true => exact .inl (hEq _ hb)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true => exact .inr (.inl (hEq _ hb))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      cases b with
      | true => exact .inr (.inr (.inl (hEq _ hb)))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true => exact .inr (.inr (.inr (hEq _ hb)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases Result.ok_injective h

/-- On any `Definition`, `Opaque`, or non-reserved `Axiom` declaration (i.e., whenever
`builtins.reserved_shape` does not return `Shape.Axiom`, or `d.kind` is `Definition`/`Opaque`),
`builtins.validate` leaves the term store `t` identically unchanged (`t' = t`). -/
private theorem builtins_validate_plain_eq {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    (hKindOrName : (∃ v h, d.kind = .Definition v h) ∨ d.kind = .Opaque ∨
      (d.kind = .Axiom ∧ ∀ s, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names
        (UScalar.cast .Usize d.name) = Result.ok s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    t' = t := by
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok] at h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  simp only [alloc.sync.Arc.as_ref] at h
  obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
  obtain ⟨sh, hsh, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, hM⟩ := bind_eq_ok h
  cases s0 with
  | inr p =>
    dsimp only at hM
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hM)
    cases q1 with
    | true => simp only [↓reduceIte] at hs0; cases Result.ok_injective hs0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs0
      cases sh with
      | none =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, ↓reduceIte] at hs0
        exact (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs0))).2.symm
      | some _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte] at hs0
        cases Result.ok_injective hs0
  | inl sh1 =>
    dsimp only at hM
    have hsh1Eq : sh1 = sh := by
      cases q1 with
      | true =>
        simp only [↓reduceIte] at hs0
        exact (Sum.inl.inj (Result.ok_injective hs0)).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs0
        cases sh with
        | none =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, ↓reduceIte] at hs0
          cases Result.ok_injective hs0
        | some _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte] at hs0
          exact (Sum.inl.inj (Result.ok_injective hs0)).symm
    subst hsh1Eq
    cases hu : d.unsafe_ with
    | true =>
      rw [hu] at hM; simp only [↓reduceIte] at hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      cases (Prod.mk.inj (Result.ok_injective hM)).1
    | false =>
      rw [hu] at hM; simp only [Bool.false_eq_true, ↓reduceIte] at hM
      cases hp : d.«partial» with
      | true =>
        rw [hp] at hM; simp only [↓reduceIte] at hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        cases (Prod.mk.inj (Result.ok_injective hM)).1
      | false =>
        rw [hp] at hM; simp only [Bool.false_eq_true, ↓reduceIte] at hM
        cases sh1 with
        | none =>
          dsimp only at hM
          obtain ⟨b, hb, hM⟩ := bind_eq_ok hM
          cases b with
          | true =>
            simp only [↓reduceIte] at hM
            exact (Prod.mk.inj (Result.ok_injective hM)).2.symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hM
            obtain ⟨_, _, hM⟩ := bind_eq_ok hM
            cases (Prod.mk.inj (Result.ok_injective hM)).1
        | some p =>
          rcases p with ⟨arity, shape2⟩
          have hM' : (if (alloc.vec.Vec.len d.params != arity) = true then _ else _) =
              Result.ok (core.result.Result.Ok (), t') := hM
          split at hM'
          · obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            cases (Prod.mk.inj (Result.ok_injective hM')).1
          · obtain ⟨s1, hs1, hM'⟩ := bind_eq_ok hM'
            cases s1 with
            | inr p1 =>
              dsimp only at hM'
              have hErr : ∃ e, p1.1 = .Err e := by
                cases shape2 with
                | Inductive _ _ _ =>
                  dsimp only at hs1
                  rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                | Constructor _ _ _ =>
                  dsimp only at hs1
                  rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                | Axiom =>
                  dsimp only at hs1
                  rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                  · rw [hk] at hs1; dsimp only at hs1; cases Result.ok_injective hs1
              obtain ⟨_, hpe⟩ := hErr
              have hp1 := (Prod.mk.inj (Result.ok_injective hM')).1
              rw [hpe] at hp1; cases hp1
            | inl _ =>
              exfalso
              cases shape2 with
              | Inductive _ _ _ =>
                dsimp only at hs1
                rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
              | Constructor _ _ _ =>
                dsimp only at hs1
                rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
              | Axiom =>
                dsimp only at hs1
                rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨_, hnotRes⟩
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                · obtain ⟨hn1, hn2, hn3, hn4⟩ := hnotRes _ ha1
                  rcases reserved_shape_axiom_name hsh with rfl | rfl | rfl | rfl
                  · exact (hn1 rfl).elim
                  · exact (hn2 rfl).elim
                  · exact (hn3 rfl).elim
                  · exact (hn4 rfl).elim

/-- A validated definition preserves the term store. -/
theorem builtins_validate_definition_eq {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {value : U32} {hints : env.Hints}
    (definition : d.kind = .Definition value hints) (call : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    t' = t :=
  builtins_validate_plain_eq (.inl ⟨_, _, definition⟩) call


end Layered.Check
