import Layered.Check.InstallFrame
import Layered.Check.Bind
import Layered.Check.EnvOKSteps
import Layered.Check.QuotientDeclare
import Layered.Builtins.Validate
import Layered.Check.AddTyped
import Layered.Check.Iter

/-!
# Installing Unsafe and Partial Declarations (`parse.rs:1187-1309`, `declaration.rs:310-338`)

`install` checks an unsafe or partial declaration structurally and installs it uninterpreted, without a
typing job; `mutual_definition_block` does the same for an unsafe or partial mutual block, checking every
member before inserting any. The checks keep the input's core fields, `builtins::validate` accepts each
row, and `Environment::insert` writes it. The rows written are admissible for the environment invariant:
`validate` rejects reserved names for unsafe and partial rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms Layered.Builtins

namespace Layered.Check

/-- `validate` accepts a row with a reserved name only when it is safe. -/
theorem validate_reserved_row {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    (hv : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    ∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false := by
  intro text hc ht
  obtain ⟨p, hp⟩ := reserved_shape_reserved ht
  refine validate_shape_safe (nm := text) ?_ hp hv
  exact Layered.Terms.arena_index_of_cell (by rw [Layered.Terms.cast_usize_val]; exact hc)

/-! ### Mutual definition blocks -/

/-- `mutual_definitions` insertion loop (`parse.rs:1306-1309`): every member is inserted, each an admissible
row, keeping the name tables. -/
theorem mutual_insert_loop_ok {t : term.Terms} {ctx : synthetic.Context} (names : alloc.vec.Vec U32)
    (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok out →
      ∀ rows, EnvOK t self.env ctx rows → (∀ p ∈ iter.val, RowOK t self.env p.1) →
      ∀ inp', out = .inl inp' →
        inp' = { self with env := inp'.env, count := inp'.count, context := inp'.context,
                           generations := inp'.generations } ∧
        EnvOK t inp'.env ctx (iter.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows) ∧
        (EnvOK t self.env self.context rows → EnvOK t self.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (iter.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows)) ∧
        inp'.env.names = self.env.names ∧ inp'.env.name_map = self.env.name_map ∧
        inp'.env.name_keys = self.env.name_keys ∧ inp'.env.name_intern = self.env.name_intern ∧
        ∀ (n : U32) (d : env.Decl), rows n = some d → (iter.val.foldl (fun (r : U32 → Option env.Decl) p => Function.update r p.1.name (some p.1)) rows) n = some d := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self out h rows hE hrows inp' hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next hnext with ⟨rfl, hnil⟩ | ⟨p, rfl, hcons⟩
  · cases Result.ok_injective h
    cases hout
    rw [hnil]
    exact ⟨rfl, hE, fun hc _ => hc, rfl, rfl, rfl, rfl, fun _ _ hn => hn⟩
  · obtain ⟨d, v⟩ := p
    obtain ⟨⟨r, self1⟩, hins, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      cases hout
    | Ok u =>
      cases u
      obtain ⟨i, -, h⟩ := bind_eq_ok h
      have row := hrows (d, v) (hcons ▸ List.mem_cons_self)
      have henv := insert_decl_env hins
      obtain ⟨hnone, -, hn, hm, hk, hi⟩ := env_insert_rows hE.table henv
      have frame := (insert_decl_frame hins).1
      have hrows1 : ∀ p ∈ iter1.val, RowOK t self1.env p.1 := by
        intro p hp
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrows p (hcons ▸ List.mem_cons_of_mem _ hp)
        exact ⟨h1, h2, h3, h4, h5, fun text ht hmem => h6 text (by rw [← hn]; exact ht) hmem,
          by rw [hn]; exact h7, h8⟩
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
        ih iter1 { self1 with count := i } out h _ (hE.insert henv row) hrows1 inp' hout
      have ctxStep : EnvOK t self.env self.context rows → EnvOK t self.env synthetic.Context.LIVE rows →
          EnvOK t self1.env self1.context (Function.update rows d.«name» (some d)) :=
        fun hc hl => insert_decl_envOK_context hins row hc hl
      rw [hcons, List.foldl_cons]
      refine ⟨e1.trans (by rw [frame]), e2, fun hc hl => e3 (ctxStep hc hl) (hl.insert henv row),
        e4.trans hn, e5.trans hm, e6.trans hk, e7.trans hi, fun n d0 hd0 => e8 n d0 ?_⟩
      have hne : n ≠ d.«name» := by
        rintro rfl
        rw [hnone] at hd0
        cases hd0
      exact (Function.update_of_ne hne _ rows).trans hd0

theorem mutual_insert_loop_err (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok out → ∀ x, out ≠ .inr (.Ok (), x) := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self out h x hx
  subst hx
  unwind h
  all_goals first
    | cases Result.ok_injective h
    | exact ih _ _ _ h x rfl

/-- `a` is `b` up to its string-package flag. -/
def SPOnly (a b : parse.Input) : Prop := ∃ sp, a = { b with string_package := sp }

theorem SPOnly.refl (a : parse.Input) : SPOnly a a := ⟨a.string_package, rfl⟩

theorem SPOnly.trans {a b c : parse.Input} (h1 : SPOnly a b) (h2 : SPOnly b c) : SPOnly a c := by
  obtain ⟨s1, rfl⟩ := h1
  obtain ⟨s2, rfl⟩ := h2
  exact ⟨s1, rfl⟩

/-- The input up to its string-package flag and the context fields a refresh changes. -/
def SPCapture (a b : parse.Input) : Prop :=
  ∃ sp cx gen, a = { b with
    string_package := sp
    context := cx
    generations := gen }

theorem SPCapture.refl (a : parse.Input) : SPCapture a a :=
  ⟨a.string_package, a.context, a.generations, rfl⟩

theorem SPCapture.trans {a b c : parse.Input} (h1 : SPCapture a b) (h2 : SPCapture b c) : SPCapture a c := by
  obtain ⟨sp, cx, gen, rfl⟩ := h1
  obtain ⟨sp', cx', gen', rfl⟩ := h2
  exact ⟨sp, cx, gen, rfl⟩

theorem SPCapture.of_sp {a b : parse.Input} (h : SPOnly a b) : SPCapture a b := by
  obtain ⟨sp, rfl⟩ := h
  exact ⟨sp, b.context, b.generations, rfl⟩

theorem SPCapture.of_refresh {a b : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context b force = Result.ok a) : SPCapture a b :=
  ⟨_, _, _, (refresh_context_progress h).1⟩

theorem string_literal_support_sp {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : SPOnly self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨_, rfl⟩)

private theorem ue_sp_node_const {params : Slice U32} {scope : Slice (U32 × Usize)}
    {self : parse.Input} {root : U32} {rejects_unsafe : Bool}
    {m : scope_backend.Meta} {ret1 : alloc.vec.Vec U32} {expr : U32}
    {seen1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {s : scope_backend.Storage} {nm : U32} {empty : Bool} {s1 : _}
    (h : UeInstC.node params scope self root rejects_unsafe m ret1 expr seen1 s (.Const nm empty) = Result.ok s1) :
    (∀ p, s1 = .inr (.inl p) → SPOnly p.1 self) ∧
    (∀ q, s1 = .inr (.inr q) → SPOnly q.2 self) := by
  unfold UeInstC.node at h
  dsimp only at h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun _ hp => (by cases hp), fun _ hq => by cases hq; exact ⟨_, rfl⟩⟩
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
      exact ⟨self.string_package, by rw [hs3_eq.1 p rfl]⟩
    | inr p =>
      cases Result.ok_injective h
      refine ⟨fun _ hp => ?_, fun _ hq => (by cases hq)⟩
      cases hp
      rw [hs3_eq.2 p rfl]
      exact ⟨_, rfl⟩

private theorem ue_sp_node_other {params : Slice U32} {scope : Slice (U32 × Usize)}
    {self : parse.Input} {root : U32} {rejects_unsafe : Bool}
    {m : scope_backend.Meta} {ret1 : alloc.vec.Vec U32} {expr : U32}
    {seen1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {s : scope_backend.Storage} {nv : scope_backend.NodeView}
    (hnc : ∀ nm empty, nv ≠ .Const nm empty) {s1 : _}
    (h : UeInstC.node params scope self root rejects_unsafe m ret1 expr seen1 s nv = Result.ok s1) :
    (∀ p, s1 = .inr (.inl p) → SPOnly p.1 self) ∧
    (∀ q, s1 = .inr (.inr q) → SPOnly q.2 self) := by
  unfold UeInstC.node at h
  cases nv with
  | Const nm empty => exact (hnc nm empty rfl).elim
  | _ =>
    dsimp only at h
    unwind h using [string_literal_support_sp]
    all_goals cases Result.ok_injective h
    all_goals constructor
    all_goals intro _ hq
    all_goals first
      | (cases hq; done)
      | (cases hq; exact ⟨_, rfl⟩)
      | (cases hq; exact string_literal_support_sp ‹_›)

theorem check_uninterpreted_expr_loop0_sp (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      SPOnly (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  simp only [← UeInstC.node.eq_def, ← UeInstC.next.eq_def] at h
  obtain ⟨⟨o, ret1⟩, _, h⟩ := bind_eq_ok h
  rcases o with _ | expr
  · cases Result.ok_injective h
    exact ⟨_, rfl⟩
  obtain ⟨⟨b, seen1⟩, _, h⟩ := bind_eq_ok h
  change (if b = true then _ else _) = _ at h
  split at h
  · obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hnode, h⟩ := bind_eq_ok h
    obtain ⟨s2, hnext, h⟩ := bind_eq_ok h
    have ⟨hcont, hstop⟩ :
        (∀ p, s1 = .inr (.inl p) → SPOnly p.1 self) ∧
        (∀ q, s1 = .inr (.inr q) → SPOnly q.2 self) := by
      cases nv with
      | Const nm empty => exact ue_sp_node_const hnode
      | _ => exact ue_sp_node_other (fun _ _ h => by cases h) hnode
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

theorem check_uninterpreted_expr_sp {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    SPOnly self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_sp params scope root rejects_unsafe _ _ _ _ _ ‹_›)



/-- `builtins::validate` (`builtins.rs:68-137`) on a definition row returns the terms unchanged: a reserved shape
expects an inductive, constructor or axiom row and a reserved quotient name a quotient row, so a definition is
accepted as is or refused before the checker runs. -/
theorem validate_definition_terms {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {v : U32} {hints : env.Hints}
    (hk : d.kind = .Definition v hints) (h : builtins.validate t ev ctx d = Result.ok (r, t')) : t' = t := by
  unfold builtins.validate at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨quotient1, _, h⟩ := bind_eq_ok h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    cases quotient1 with
    | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs
    | false =>
      cases shape with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs); rfl
      | some sh =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        cases Result.ok_injective hs
  | inl shape1 =>
    cases hdu : d.unsafe_ with
    | true =>
      simp only [hdu, ↓reduceIte] at h
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | false =>
      cases hdp : d.«partial» with
      | true =>
        simp only [hdu, hdp, Bool.false_eq_true, ↓reduceIte] at h
        iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact (Prod.mk.inj (Result.ok_injective h)).2.symm
      | false =>
        simp only [hdu, hdp, Bool.false_eq_true, ↓reduceIte] at h
        cases shape1 with
        | none =>
          simp only [hk, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          exact (Prod.mk.inj (Result.ok_injective h)).2.symm
        | some p =>
          obtain ⟨arity, shape2⟩ := p
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          split at h
          · iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
            exact (Prod.mk.inj (Result.ok_injective h)).2.symm
          · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            have hs1' : ∃ e, s1 = Sum.inr (core.result.Result.Err e, t) := by
              cases shape2 <;> simp only [hk] at hs1 <;>
                (iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1) <;>
                exact ⟨_, (Result.ok_injective hs1).symm⟩
            obtain ⟨e, rfl⟩ := hs1'
            exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- An accepted call whose error is mapped to `.Ok v` returned `.Ok v`. -/
theorem call_of_map_err {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {x : Result (core.result.Result T E × parse.Input)} {r : core.result.Result T E} {s : parse.Input} {f : O} {v : T}
    (hc : x = Result.ok (r, s)) (hm : core.result.Result.map_err inst r f = Result.ok (.Ok v)) :
    x = Result.ok (.Ok v, s) := by
  cases r with
  | Ok w =>
    unfold core.result.Result.map_err at hm
    cases Result.ok_injective hm
    exact hc
  | Err e =>
    unfold core.result.Result.map_err at hm
    obtain ⟨_, _, hm⟩ := bind_eq_ok hm
    cases Result.ok_injective hm

/-- `mutual_definitions` checking loop (`parse.rs:1291-1305`): every member, a definition of its value
with an interned name, is checked closed and validated against the input's term store and environment,
which the checks keep; the members are then inserted. -/
theorem mutual_check_loop_ok {t0 : term.Terms} {env0 : env.Environment}
    (hok : StoreOK t0.u.levels t0.scope)
    (decls : alloc.vec.Vec (env.Decl × U32)) (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize))
    (hdecl : ∀ p ∈ decls.val, (∃ hints, p.1.kind = .Definition p.2 hints) ∧ p.1.name.val < arenaLen env0.names) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = Result.ok res →
      self.t = t0 → self.env = env0 → (∀ p ∈ sliceRest iter, p ∈ decls.val) →
      (∀ p ∈ decls.val, p ∈ sliceRest iter ∨ RowOK t0 env0 p.1) →
      ∀ inp', (res = .inr inp' ∨ res = .inl (.Ok (), inp')) →
      ∃ (selfE : parse.Input) (iter2 : alloc.vec.into_iter.IntoIter (env.Decl × U32)),
        SPOnly selfE self ∧ (∀ p ∈ decls.val, RowOK t0 env0 p.1) ∧
        alloc.vec.IntoIteratorVec.into_iter decls = Result.ok iter2 ∧
        parse.Input.mutual_definitions_loop0_loop0 iter2 selfE names scope = Result.ok (.inl inp') := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih self iter res h ht he hsub hcov inp' hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨ho, hrest⟩ := slice_next_rest hn
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases hsl : sliceRest iter with
  | nil =>
    rw [hsl, List.head?_nil] at ho
    subst ho
    obtain ⟨iter2, hi2, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have rowsOK : ∀ p ∈ decls.val, RowOK t0 env0 p.1 := by
      intro p hp
      rcases hcov p hp with hp' | hp'
      · rw [hsl] at hp'; cases hp'
      · exact hp'
    cases s1 with
    | inr p =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (mutual_insert_loop_err names scope _ _ _ hs1 inp')
    | inl self1 =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
        exact ⟨self, iter2, SPOnly.refl _, rowsOK, hi2, hs1⟩
      · cases hres
  | cons p rest =>
    rw [hsl, List.head?_cons] at ho
    subst ho
    obtain ⟨d, value⟩ := p
    have hpd : (d, value) ∈ decls.val := hsub _ (by rw [hsl]; exact .head _)
    have key : ∀ x, s = .inr (.inl x) → ∃ (self1 self2 : parse.Input)
        (t' : term.Terms) (ps ps' : Slice U32) (sc0 sc1 : Slice (U32 × Usize)) (rej rej' : Bool),
        x = ({ self2 with t := t' }, decls, names, scope, iter1) ∧
        parse.Input.check_closed self d.«name» d.ty = Result.ok (.Ok ()) ∧
        parse.Input.check_closed self d.«name» value = Result.ok (.Ok ()) ∧
        parse.Input.check_uninterpreted_expr self d.ty ps sc0 rej = Result.ok (.Ok (), self1) ∧
        parse.Input.check_uninterpreted_expr self1 value ps' sc1 rej' = Result.ok (.Ok (), self2) ∧
        builtins.validate self2.t self2.env self2.context d = Result.ok (.Ok (), t') := by
      intro x hx
      subst hx
      simp only [lift, alloc.sync.Arc.deref, parse.views.Input.context, alloc.sync.Arc.clone, bind_ok] at hs
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs
           exact ⟨_, _, _, _, _, _, _, _, _, rfl, ‹_›, ‹_›, call_of_map_err ‹_› ‹_›, call_of_map_err ‹_› ‹_›, ‹_›⟩)
        | cases Result.ok_injective hs
    have hinl : ∀ q, s = .inl q → q.1 ≠ .Ok () := by
      intro q hq
      subst hq
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs; exact err_ne_ok)
        | cases Result.ok_injective hs
    rcases s with q | x | y
    · simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (hinl _ rfl)
    · obtain ⟨self1, self2, t', ps, ps', sc0, sc1, rej, rej', rfl, hc1, hc2, hu1, hu2, hv⟩ := key _ rfl
      simp only at h
      obtain ⟨sp1, rfl⟩ := check_uninterpreted_expr_sp hu1
      obtain ⟨sp2, rfl⟩ := check_uninterpreted_expr_sp hu2
      obtain ⟨⟨hints, hk⟩, hname⟩ := hdecl _ hpd
      have ht' := validate_definition_terms hk hv
      subst ht'
      have hsok : StoreOK self.t.u.levels self.t.scope := by rw [ht]; exact hok
      have row : RowOK t0 env0 d := by
        refine ⟨ht ▸ (check_closed_ok hsok hc1).toTermClosed, fun val hints' hk' => ?_, fun _ _ _ _ _ _ _ _ hk' => ?_,
          fun _ _ _ _ _ _ _ _ _ hk' => ?_, fun _ _ _ hk' => ?_,
          fun text hc' hr => validate_reserved_row hv text (by rw [he]; exact hc') hr, hname, fun _ hk' => ?_⟩
        · rw [hk] at hk'
          cases hk'
          exact ht ▸ check_closed_ok hsok hc2
        all_goals (rw [hk] at hk'; cases hk')
      obtain ⟨selfE, iter2, hscE, hrows, hi2, hl2⟩ := ih _ _ _ h ht he
        (fun q hq => hsub q (by rw [hsl]; rw [hrest, hsl] at hq; exact .tail _ hq))
        (fun q hq => by
          rcases hcov q hq with hq' | hq'
          · rw [hsl] at hq'
            rcases List.mem_cons.mp hq' with rfl | hq'
            · exact .inr row
            · exact .inl (by rw [hrest, hsl]; exact hq')
          · exact .inr hq')
        inp' hres
      exact ⟨selfE, iter2, hscE.trans ⟨sp2, rfl⟩, hrows, hi2, hl2⟩
    · simp only at h
      cases Result.ok_injective h
      unwind hs
      all_goals cases Result.ok_injective hs


/-- `Input::mutual_definitions` (`parse.rs:1284-1309`): members that are definitions of their values with
interned names are written as admissible rows in the input's term store, after checks that keep the
input's core fields; the name tables stay. -/
theorem mutual_definitions_ok {inp inp' : parse.Input} {decls : alloc.vec.Vec (env.Decl × U32)}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hdecl : ∀ p ∈ decls.val, (∃ hints, p.1.kind = .Definition p.2 hints) ∧ p.1.name.val < arenaLen inp.env.names)
    (h : parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), inp')) :
    ∃ selfE : parse.Input, SPCapture selfE inp ∧
      inp' = { selfE with env := inp'.env, count := inp'.count, context := inp'.context,
                          generations := inp'.generations } ∧
      EnvOK inp.t inp'.env ctx (decls.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows) ∧
      (EnvOK inp.t inp.env inp.context rows → EnvOK inp.t inp.env synthetic.Context.LIVE rows →
          EnvOK inp.t inp'.env inp'.context
        (decls.val.foldl (fun r p => Function.update r p.1.name (some p.1)) rows)) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      ∀ (n : U32) (d : env.Decl), rows n = some d → (decls.val.foldl (fun (r : U32 → Option env.Decl) p => Function.update r p.1.name (some p.1)) rows) n = some d := by
  unfold parse.Input.mutual_definitions at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨names, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨m1, -, h⟩ := bind_eq_ok h
  obtain ⟨scope, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  have hsr : sliceRest iter = decls.val := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hiter
    cases Result.ok_injective hiter
    simp only [sliceRest, List.drop_zero]
    rfl
  have hres : s3 = .inr inp' ∨ s3 = .inl (.Ok (), inp') := by
    rcases s3 with p | self1
    · simp only at h
      cases Result.ok_injective h
      exact .inr rfl
    · simp only at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl rfl
  obtain ⟨selfE, iter2, ⟨sp, rfl⟩, hrows, hi2, hl2⟩ := mutual_check_loop_ok hok decls names scope hdecl
    inp iter s3 hs3 rfl rfl (fun q hq => by rw [hsr] at hq; exact hq) (fun q hq => .inl (by rw [hsr]; exact hq))
    inp' hres
  have hiv : iter2.val = decls.val := by
    unfold alloc.vec.IntoIteratorVec.into_iter at hi2
    cases Result.ok_injective hi2
    rfl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    mutual_insert_loop_ok names scope iter2 _ _ hl2 rows hE (fun p hp => hrows p (hiv ▸ hp)) inp' rfl
  rw [hiv] at e2 e3 e8
  exact ⟨_, SPCapture.of_sp ⟨sp, rfl⟩, e1, e2, e3, e4, e5, e6, e7, e8⟩


/-- The member of a mutual block that `mutual_definition_block` builds from the record `m`: its
signature as a definition of `m`'s value, with the block's flags and an interned name. -/
def FromDef (ev : env.Environment) (u p : Bool) (m : declaration.MutualDefinition) (q : env.Decl × U32) : Prop :=
  q.1.name = m.signature.name ∧ q.1.params = m.signature.params ∧ q.1.ty = m.signature.ty ∧
    q.1.kind = .Definition m.value m.hints ∧ q.1.unsafe_ = u ∧ q.1.«partial» = p ∧ q.2 = m.value ∧
    q.1.name.val < arenaLen ev.names

theorem mutual_block_loop_err :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (s : parse.Input) (sf : declaration.Safety)
      (u p : Bool) (ds : alloc.vec.Vec (env.Decl × U32)) res,
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = Result.ok res → ∀ r, res = .inr r → r ≠ .Ok () := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter s sf u p ds res h r hr
  subst hr
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact err_ne_ok)
    | cases Result.ok_injective h
    | exact ih _ _ _ _ _ _ _ h r rfl

theorem mutual_block_loop_ok :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (s : parse.Input) (sf : declaration.Safety)
      (u p : Bool) (ds : alloc.vec.Vec (env.Decl × U32)) res,
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = Result.ok res →
      ∀ inp', res = .inl (.Ok (), inp') →
      ∃ (ds' : alloc.vec.Vec (env.Decl × U32)) (new : List (env.Decl × U32)), ds'.val = ds.val ++ new ∧
        List.Forall₂ (FromDef s.env u p) iter.val new ∧
        parse.Input.mutual_definitions s ds' = Result.ok (.Ok (), inp') := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter s sf u p ds res h inp' hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next hn with ⟨rfl, he⟩ | ⟨m, rfl, he⟩
  · simp only at h
    obtain ⟨⟨r, self1⟩, hmd, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    cases hres
    exact ⟨ds, [], by simp, by rw [he]; exact .nil, hmd⟩
  · simp only at h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      cases Result.ok_injective hsv
      simp only at h
      cases Result.ok_injective h
      cases hres
    | Ok _ =>
      simp only at hsv
      obtain ⟨r1, hr1, hsv⟩ := bind_eq_ok hsv
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hsv
        simp only at h
        cases Result.ok_injective h
        cases hres
      | Ok val =>
        simp only at hsv
        obtain ⟨ds1, hpush, hsv⟩ := bind_eq_ok hsv
        cases Result.ok_injective hsv
        simp only at h
        obtain ⟨ds', new, heq, hf, hmd⟩ := ih _ _ _ _ _ _ _ h inp' hres
        obtain ⟨hn1, hp1, hty1, hk1, hu1, hpa1, -, hcell, -, -⟩ := signature_into_decl_ok hr1
        refine ⟨ds', (val, m.value) :: new, by rw [heq, Layered.Nbe.vec_push hpush]; simp, ?_, hmd⟩
        rw [he]
        exact .cons ⟨hn1, hp1, hty1, hk1, hu1, hpa1, rfl, hcell⟩ hf

end Layered.Check
