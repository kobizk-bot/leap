import Layered.Check.EnvOK
import Layered.Check.NativeFrame

/-!
# String Expansion Schema

`string_schema::supported` (`nbe/string_schema.rs:13-36`) accepts only when the ten names a string
literal's expansion uses are safe rows of their canonical types, and `String.ofList` unfolds to a
lambda. Over an environment with `EnvRows`, an accepted check gives `WorldMatches.stringSchemaSupported`
for the engine world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {t : term.Terms}

/-! ### Reading nodes and levels -/

/-- A `Const` view names the packed node it decoded. -/
theorem const_view_node {s : scope_backend.Storage} {e nm : U32} {empty : Bool}
    (hp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = .ok (.Const nm empty)) :
    ∃ p, arenaCell s.packed e.val = some p ∧ p.kind = .Const ∧ p.a = nm ∧
      (empty = true → p.b = 0#u32) := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, read, h⟩ := bind_eq_ok h
  cases kind : p.kind <;> simp only [kind] at h
  case Const =>
    obtain ⟨rfl, he⟩ := scope_backend.NodeView.Const.inj (Result.ok_injective h)
    exact ⟨p, by simpa only [cast_usize_val] using hp.arenaCell_of_packed_uncached read,
      kind, rfl, fun yes => of_decide_eq_true (he.trans yes)⟩
  all_goals
    unwind h
    cases Result.ok_injective h

/-- A `Const` view with no universe arguments names a constant cell with none. -/
theorem const_view_empty {s : scope_backend.Storage} {e nm : U32}
    (hp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = .ok (.Const nm true)) :
    termCell s e.val = some (.Const nm none) := by
  obtain ⟨p, read, kind, hn, empty⟩ := const_view_node hp h
  simp only [termCell_eq, read, Option.bind_some, packedTerm, kind, hn, constLevels, empty rfl,
    ↓reduceIte, universeArgsOfList]
  rfl

/-- A constant-argument read names the term cell's constant and its arguments. -/
theorem const_view_args {s : scope_backend.Storage} {e nm : U32} {empty : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32}
    (wf : TermStoreWF s) (h : scope_backend.Storage.view_node s e = .ok (.Const nm empty))
    (read : scope_backend.Storage.const_universe_args s e = .ok us) :
    ∃ args, termCell s e.val = some (.Const nm args) ∧ UniverseArgs.toList args = us.data.val := by
  obtain ⟨p, hp, kind, hn, _⟩ := const_view_node wf.packed h
  unfold scope_backend.Storage.const_universe_args at read
  simp only [lift, bind_ok] at read
  obtain ⟨q, hq, read⟩ := bind_eq_ok read
  have cell : arenaCell s.packed e.val = some q := by
    simpa only [cast_usize_val] using wf.packed.arenaCell_of_packed_uncached hq
  rw [hp] at cell
  cases cell
  have decode := const_universe_args_of_ok wf.level_args wf.levelArgsBound read
  have bounded := us.data.property
  by_cases nil : us.data.val = []
  · refine ⟨none, ?_, ?_⟩
    · simp [termCell_eq, hp, packedTerm, kind, hn, decode, universeArgsOfList, nil]
    · simp [UniverseArgs.toList, nil]
  · obtain ⟨args, hargs⟩ : ∃ args, universeArgsOfList us.data.val = some args := by
      exact ⟨some ⟨Slice.from us.data.val bounded⟩, by
        simp only [universeArgsOfList, nil, ↓reduceIte, dite_eq_left bounded]⟩
    refine ⟨args, ?_, universeArgsOfList_toList hargs⟩
    simp only [termCell_eq, hp, Option.bind_some, packedTerm, kind, hn, decode]
    simp only [Option.bind_eq_bind, Option.bind_some, hargs]

private theorem syn_node (hwf : TermStoreWF t.scope) {e : U32} {n : expr_ast.Node}
    {s : scope_backend.Storage}
    (hs : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok s)
    (h : scope_backend.Storage.unpack s e = Result.ok n) :
    termCell t.scope e.val = some n := by
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  exact termCell_of_unpack_wf hwf h

private theorem syn_level {l : U32} {u : level_ast.Univ}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record t.u.levels (UScalar.cast .Usize l) = Result.ok u) :
    arenaCell t.u.levels l.val = some u := by
  have := index_cell_iff.mp h
  rwa [cast_usize_val] at this

theorem syn_pi {T1 T2 : Type} {I1 : core.ops.function.FnOnce T1 U32 Bool}
    {I2 : core.ops.function.FnOnce T2 U32 Bool}
    (hwf : TermStoreWF t.scope)
    {e : U32} {a : T1} {b : T2} (h : nbe.string_schema.Syntax.pi I1 I2 t e a b = Result.ok true) :
    ∃ x y, termCell t.scope e.val = some (.Pi x y) ∧ I1.call_once a x = Result.ok true ∧
      I2.call_once b y = Result.ok true := by
  unfold nbe.string_schema.Syntax.pi at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | Pi x y =>
    have hc : termCell t.scope e.val = some (.Pi x y) := by simpa using view_node_spec hwf.packed hwf.extra hnv
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1
    · simp at h
    · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      cases b2
      · simp at h
      · exact ⟨x, y, hc, hb1, hb2⟩
  | _ => cases Result.ok_injective h

theorem syn_app {T1 T2 : Type} {I1 : core.ops.function.FnOnce T1 U32 Bool}
    {I2 : core.ops.function.FnOnce T2 U32 Bool}
    (hwf : TermStoreWF t.scope)
    {e : U32} {a : T1} {b : T2} (h : nbe.string_schema.Syntax.app I1 I2 t e a b = Result.ok true) :
    ∃ x y, termCell t.scope e.val = some (.App x y) ∧ I1.call_once a x = Result.ok true ∧
      I2.call_once b y = Result.ok true := by
  unfold nbe.string_schema.Syntax.app at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | App x y =>
    have hc : termCell t.scope e.val = some (.App x y) := by simpa using view_node_spec hwf.packed hwf.extra hnv
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1
    · simp at h
    · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      cases b2
      · simp at h
      · exact ⟨x, y, hc, hb1, hb2⟩
  | _ => cases Result.ok_injective h

theorem syn_bound (hp : ArenaWF t.scope.packed) {e i : U32}
    (h : nbe.string_schema.Syntax.bound t e i = Result.ok true) :
    termCell t.scope e.val = some (.Bound i) := by
  unfold nbe.string_schema.Syntax.bound at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | Bound j =>
    have hc : termCell t.scope e.val = some (.Bound j) := by simpa using view_node_scalar_cell hp hnv
    dsimp only at h
    by_cases hij : i = j
    · rw [hc, hij]
    · simp only [hij, ↓reduceIte] at h; cases Result.ok_injective h
  | _ => cases Result.ok_injective h

theorem syn_constant {T1 : Type} {I : core.ops.function.FnOnce T1 (Slice U32) Bool}
    (hwf : TermStoreWF t.scope) {e c : U32} {f : T1}
    (h : nbe.string_schema.Syntax.constant I t e c f = Result.ok true) :
    ∃ ls sl, termCell t.scope e.val = some (.Const c ls) ∧ sl.val = UniverseArgs.toList ls ∧
      I.call_once f sl = Result.ok true := by
  unfold nbe.string_schema.Syntax.constant at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | Const nmv bb =>
    dsimp only at h
    cases bb with
    | true =>
      simp only [↓reduceIte] at h
      by_cases hmv : nmv = c
      · rw [hmv] at hnv
        simp only [hmv, ↓reduceIte] at h
        obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
        refine ⟨none, sl, const_view_empty hwf.packed hnv, ?_, h⟩
        cases Result.ok_injective hsl
        rfl
      · simp only [hmv, ↓reduceIte] at h; cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmv : nmv = c
      · rw [hmv] at hnv
        simp only [hmv, ↓reduceIte] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
        have hread : scope_backend.Storage.const_universe_args t.scope e = Result.ok sv := by
          unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
          cases Result.ok_injective hs1
          exact hsv
        obtain ⟨ls, hls, hargs⟩ := const_view_args hwf hnv hread
        obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
        refine ⟨ls, sl, hls, ?_, h⟩
        unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl
        cases Result.ok_injective hsl
        exact hargs.symm
      · simp only [hmv, ↓reduceIte] at h; cases Result.ok_injective h
  | _ => cases Result.ok_injective h

theorem syn_sort {T1 : Type} {I : core.ops.function.FnOnce T1 U32 Bool}
    (hp : ArenaWF t.scope.packed) {e : U32} {f : T1}
    (h : nbe.string_schema.Syntax.sort I t e f = Result.ok true) :
    ∃ l, termCell t.scope e.val = some (.«Sort» l) ∧ I.call_once f l = Result.ok true := by
  unfold nbe.string_schema.Syntax.sort at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | «Sort» l =>
    have hc : termCell t.scope e.val = some (.«Sort» l) := by simpa using view_node_scalar_cell hp hnv
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · exact ⟨l, hc, hb⟩
  | _ => cases Result.ok_injective h

theorem syn_succ {T1 : Type} {I : core.ops.function.FnOnce T1 U32 Bool}
    {l : U32} {f : T1}
    (h : nbe.string_schema.Syntax.succ I t l f = Result.ok true) :
    ∃ a, arenaCell t.u.levels l.val = some (.Succ a) ∧ I.call_once f a = Result.ok true := by
  unfold nbe.string_schema.Syntax.succ at h
  simp only [lift, bind_ok] at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hc := syn_level hu
  cases u with
  | Succ a =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · exact ⟨a, hc, hb⟩
  | _ => cases Result.ok_injective h

theorem syn_zero {l : U32}
    (h : nbe.string_schema.Syntax.zero t l = Result.ok true) :
    arenaCell t.u.levels l.val = some .Zero := by
  unfold nbe.string_schema.Syntax.zero at h
  simp only [lift, bind_ok] at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hc := syn_level hu
  cases u with
  | Zero => exact hc
  | _ => cases Result.ok_injective h

/-! ### The schema's closures -/

/-- `e` is `Sort (succ (param u))`. -/
def DomRaw (t : term.Terms) (e u : U32) : Prop :=
  ∃ l a, termCell t.scope e.val = some (.«Sort» l) ∧ arenaCell t.u.levels l.val = some (.Succ a) ∧
    arenaCell t.u.levels a.val = some (.Param u)

/-- `e` is `c.{param u} (bound i)`. -/
def ListTyRaw (t : term.Terms) (c e u i : U32) : Prop :=
  ∃ f a ls l0, termCell t.scope e.val = some (.App f a) ∧
    termCell t.scope f.val = some (.Const c ls) ∧ UniverseArgs.toList ls = [l0] ∧
    arenaCell t.u.levels l0.val = some (.Param u) ∧ termCell t.scope a.val = some (.Bound i)

/-- `e` is `c` at no universe arguments. -/
def ConstMonoRaw (t : term.Terms) (c e : U32) : Prop :=
  ∃ ls, termCell t.scope e.val = some (.Const c ls) ∧ UniverseArgs.toList ls = []

private theorem slice_one {sl : Slice U32} {l : List U32} (hsl : sl.val = l) {x : U32}
    (h1 : Slice.len sl = 1#usize) (hx : Slice.index_usize sl 0#usize = Result.ok x) : l = [x] := by
  have hlen : sl.val.length = 1 := by
    have := congrArg UScalar.val h1; simpa [Slice.len] using this
  rcases hv : sl.val with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · simp [hv] at hlen
  · rw [← hsl, hv]
    unfold Slice.index_usize at hx
    simp [hv] at hx
    exact congrArg (· :: []) hx
  · simp [hv] at hlen

open nbe.string_schema.matches_schema

section
variable (hn : TermStoreWF t.scope)
include hn

theorem c5_ok {e u : U32}
    (h : closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call (t, t) (e, u) = Result.ok true) : DomRaw t e u := by
  delta closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call at h
  obtain ⟨l, hle, h⟩ := syn_sort hn.packed h
  simp only [closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
  obtain ⟨a, hla, h⟩ := syn_succ h
  simp only [closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once, lift,
    bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hc := syn_level hv
  cases v with
  | Param p =>
    dsimp only at h
    by_cases hp : p = u
    · subst hp; exact ⟨l, a, hle, hla, hc⟩
    · simp only [hp, ↓reduceIte] at h; cases Result.ok_injective h
  | _ => cases Result.ok_injective h

theorem c3_ok {d : env.Decl} {e u i : U32}
    (h : closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call (t, d, t) (e, u, i) = Result.ok true) :
    ListTyRaw t d.name e u i := by
  delta closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call at h
  obtain ⟨f, a, he, hf, ha⟩ := syn_app hn h
  simp only [closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hf
  simp only [closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  obtain ⟨ls, sl, hfc, hsl, hf⟩ := syn_constant hn hf
  simp only [closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once] at hf
  split at hf
  · rename_i h1
    obtain ⟨x, hx, hf⟩ := bind_eq_ok hf
    simp only [lift, bind_ok] at hf
    obtain ⟨v, hv, hf⟩ := bind_eq_ok hf
    have hc := syn_level hv
    cases v with
    | Param p =>
      dsimp only at hf
      by_cases hp : p = u
      · subst hp
        exact ⟨f, a, ls, x, he, hfc, slice_one hsl h1 hx, hc, syn_bound hn.packed ha⟩
      · simp only [hp, ↓reduceIte] at hf; cases Result.ok_injective hf
    | _ => cases Result.ok_injective hf
  · cases Result.ok_injective hf

end

theorem c_empty {sl : Slice U32} {l : List U32} (hsl : sl.val = l)
    (h : core.slice.Slice.is_empty sl = Result.ok true) : l = [] := by
  unfold core.slice.Slice.is_empty at h
  have := Result.ok_injective h
  rw [← hsl]
  simpa [Slice.len] using this

theorem c_mono {d : env.Decl} (h : closure_1.Insts.CoreOpsFunctionFnTupleShared0DeclBool.call () d = Result.ok true) :
    d.params.val = [] := by
  unfold closure_1.Insts.CoreOpsFunctionFnTupleShared0DeclBool.call alloc.vec.Vec.is_empty at h
  have := Result.ok_injective h
  simpa using this

theorem c_poly {d : env.Decl} {u : U32}
    (h : closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () d = Result.ok (some u)) :
    d.params.val = [u] := by
  delta closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call at h
  have hd : (alloc.vec.Vec.deref d.params).val = d.params.val := by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  simp only [core.slice.Slice.first, core.option.OptionShared0T.copied, bind_ok, hd] at h
  rcases hv : d.params.val with _ | ⟨x, xs⟩
  · rw [hv] at h
    simp [core.option.Option.filter] at h
  · rw [hv] at h
    simp only [List.head?_cons, core.option.Option.filter,
      closure_4.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once, bind_ok] at h
    have hk := Result.ok_injective h
    by_cases hlen : alloc.vec.Vec.len d.params = 1#usize
    · simp only [hlen, decide_true, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      have : (x :: xs).length = 1 := by
        rw [← hv]; have := congrArg UScalar.val hlen; simpa [alloc.vec.Vec.len] using this
      cases xs with
      | nil => rfl
      | cons _ _ => simp at this
    · simp [hlen] at hk

theorem c_safe {d : env.Decl} {c c' : closure}
    (h : closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclBool.call_mut c d = Result.ok (true, c')) :
    d.unsafe_ = false ∧ d.«partial» = false := by
  unfold closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclBool.call_mut at h
  cases hu : d.unsafe_
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    have := (Prod.mk.inj (Result.ok_injective h)).1
    exact ⟨rfl, by simpa using this⟩
  · simp only [hu, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1

theorem is_some_and_true {T F : Type} {I : core.ops.function.FnOnce F T Bool} {o : Option T} {c : F}
    (h : core.option.Option.is_some_and I o c = Result.ok true) : ∃ x, o = some x ∧ I.call_once c x = Result.ok true := by
  unfold core.option.Option.is_some_and at h
  cases o with
  | none => cases Result.ok_injective h
  | some x => exact ⟨x, rfl, h⟩

section
variable (hn : TermStoreWF t.scope)
include hn

theorem c_typeOne {d : env.Decl}
    (h : closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call ((), t) d = Result.ok true) :
    d.params.val = [] ∧ ∃ l a, termCell t.scope d.ty.val = some (.«Sort» l) ∧
      arenaCell t.u.levels l.val = some (.Succ a) ∧ arenaCell t.u.levels a.val = some .Zero := by
  delta closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  · simp only [↓reduceIte] at h
    obtain ⟨l, hle, h⟩ := syn_sort hn.packed h
    simp only [closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
    obtain ⟨a, hla, h⟩ := syn_succ h
    simp only [closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
    exact ⟨c_mono hb, l, a, hle, hla, syn_zero h⟩

theorem c_ofListDom {d d1 : env.Decl} {e : U32}
    (h : closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, d1) e = Result.ok true) :
    ∃ f ch ls l0, termCell t.scope e.val = some (.App f ch) ∧
      termCell t.scope f.val = some (.Const d.name ls) ∧ UniverseArgs.toList ls = [l0] ∧
      arenaCell t.u.levels l0.val = some .Zero ∧ ConstMonoRaw t d1.name ch := by
  delta closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨f, ch, he, hf, hc⟩ := syn_app hn h
  simp only [closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hf
  simp only [closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hc
  obtain ⟨ls, sl, hfc, hsl, hf⟩ := syn_constant hn hf
  obtain ⟨ls2, sl2, hcc, hsl2, hc⟩ := syn_constant hn hc
  simp only [closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once] at hf
  simp only [closure_6.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once] at hc
  split at hf
  · rename_i h1
    obtain ⟨x, hx, hf⟩ := bind_eq_ok hf
    exact ⟨f, ch, ls, x, he, hfc, slice_one hsl h1 hx, syn_zero hf, ls2, hcc, c_empty hsl2 hc⟩
  · cases Result.ok_injective hf

theorem c_constMono7 {d : env.Decl} {e : U32}
    (h : closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d) e = Result.ok true) :
    ConstMonoRaw t d.name e := by
  delta closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨ls, sl, hc, hsl, h⟩ := syn_constant hn h
  exact ⟨ls, hc, c_empty hsl h⟩

theorem c_constMono8 {d : env.Decl} {e : U32}
    (h : closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d) e = Result.ok true) :
    ConstMonoRaw t d.name e := by
  delta closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨ls, sl, hc, hsl, h⟩ := syn_constant hn h
  exact ⟨ls, hc, c_empty hsl h⟩

theorem c_constMono9 {d : env.Decl} {e : U32}
    (h : closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d) e = Result.ok true) :
    ConstMonoRaw t d.name e := by
  delta closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨ls, sl, hc, hsl, h⟩ := syn_constant hn h
  exact ⟨ls, hc, c_empty hsl h⟩

theorem c_listSig {d : env.Decl} {u : U32}
    (h : closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t)) u = Result.ok true) :
    ∃ a b, termCell t.scope d.ty.val = some (.Pi a b) ∧ DomRaw t a u ∧ DomRaw t b u := by
  delta closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a, b, hd, ha, hb⟩ := syn_pi hn h
  simp only [closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  simp only [closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb
  exact ⟨a, b, hd, c5_ok hn ha, c5_ok hn hb⟩

theorem c_nilSig {d d1 : env.Decl} {u : U32}
    (h : closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), (t, d1, t)) u = Result.ok true) :
    ∃ a b, termCell t.scope d.ty.val = some (.Pi a b) ∧ DomRaw t a u ∧ ListTyRaw t d1.name b u 0#u32 := by
  delta closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a, b, hd, ha, hb⟩ := syn_pi hn h
  simp only [closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  simp only [closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb
  exact ⟨a, b, hd, c5_ok hn ha, c3_ok hn hb⟩

theorem c_consSig {d d1 : env.Decl} {u : U32}
    (h : closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), (t, d1, t)) u = Result.ok true) :
    ∃ a1 b1 a2 b2 a3 b3, termCell t.scope d.ty.val = some (.Pi a1 b1) ∧ DomRaw t a1 u ∧
      termCell t.scope b1.val = some (.Pi a2 b2) ∧ termCell t.scope a2.val = some (.Bound 0#u32) ∧
      termCell t.scope b2.val = some (.Pi a3 b3) ∧ ListTyRaw t d1.name a3 u 1#u32 ∧
      ListTyRaw t d1.name b3 u 2#u32 := by
  delta closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a1, b1, hd, ha1, hb1⟩ := syn_pi hn h
  simp only [closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha1
  simp only [closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb1
  obtain ⟨a2, b2, hb1c, ha2, hb2⟩ := syn_pi hn hb1
  simp only [closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha2
  simp only [closure_12.closure_1.closure_1'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb2
  obtain ⟨a3, b3, hb2c, ha3, hb3⟩ := syn_pi hn hb2
  simp only [closure_12.closure_1.closure_1'.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha3
  simp only [closure_12.closure_1.closure_1'.closure_1''.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb3
  exact ⟨a1, b1, a2, b2, a3, b3, hd, c5_ok hn ha1, hb1c, syn_bound hn.packed ha2, hb2c,
    c3_ok hn ha3, c3_ok hn hb3⟩

end

/-! ### `matches_schema` -/

theorem all_mem {T F : Type} {N : Usize} {pred : core.ops.function.FnMut F T Bool} :
    ∀ (xs : List T) (p : F) (r : core.array.iter.IntoIter T N),
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all pred ⟨xs⟩ p = Result.ok (true, r) →
      ∀ x ∈ xs, ∃ p' p'', pred.call_mut p' x = Result.ok (true, p'') := by
  intro xs
  induction xs with
  | nil => intro _ _ _ x hx; cases hx
  | cons y ys ih =>
    intro p r h
    unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all at h
    rw [StdModel.all] at h
    simp only [StdModel.arrayIterator, StdModel.arrayNext, bind_ok] at h
    obtain ⟨⟨b, p1⟩, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · intro x hx
      cases hx with
      | head => exact ⟨p, p1, hb⟩
      | tail _ hx =>
        unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all at ih
        exact ih p1 r h x hx

private theorem arr_idx {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h <;> simp_all

private theorem bool_all {xs : List Bool} {r : core.array.iter.IntoIter Bool 7#usize}
    (h : core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
      closure_13.Insts.CoreOpsFunctionFnMutTupleBoolBool ⟨xs⟩ () = Result.ok (true, r)) :
    ∀ b ∈ xs, b = true := by
  intro b hb
  obtain ⟨c1, c2, hc⟩ := all_mem xs () r h b hb
  change Result.ok (b, c1) = Result.ok (true, c2) at hc
  exact (Prod.mk.inj (Result.ok_injective hc)).1

section
variable (hn : TermStoreWF t.scope)
include hn

/-- An accepted `matches_schema` (`nbe/string_schema.rs:108-208`): all ten bindings are safe rows of
their canonical types. -/
theorem matches_schema_ok {bs : Array (Option env.Decl) 10#usize}
    (h : nbe.string_schema.matches_schema t bs = Result.ok true) :
    ∃ dStr dOfList dChar dOfNat dList dNil dCons dNat dZero dSucc,
      bs.val[0]? = some (some dStr) ∧ bs.val[1]? = some (some dOfList) ∧
      bs.val[2]? = some (some dChar) ∧ bs.val[3]? = some (some dOfNat) ∧
      bs.val[4]? = some (some dList) ∧ bs.val[5]? = some (some dNil) ∧
      bs.val[6]? = some (some dCons) ∧ bs.val[7]? = some (some dNat) ∧
      bs.val[8]? = some (some dZero) ∧ bs.val[9]? = some (some dSucc) ∧
      (∀ d ∈ [dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc],
        d.unsafe_ = false ∧ d.«partial» = false) ∧
      (dStr.params.val = [] ∧ ∃ l a, termCell t.scope dStr.ty.val = some (.«Sort» l) ∧
        arenaCell t.u.levels l.val = some (.Succ a) ∧ arenaCell t.u.levels a.val = some .Zero) ∧
      (dOfList.params.val = [] ∧ ∃ a b, termCell t.scope dOfList.ty.val = some (.Pi a b) ∧
        (∃ f ch ls l0, termCell t.scope a.val = some (.App f ch) ∧
          termCell t.scope f.val = some (.Const dList.name ls) ∧ UniverseArgs.toList ls = [l0] ∧
          arenaCell t.u.levels l0.val = some .Zero ∧ ConstMonoRaw t dChar.name ch) ∧
        ConstMonoRaw t dStr.name b) ∧
      (dChar.params.val = [] ∧ ∃ l a, termCell t.scope dChar.ty.val = some (.«Sort» l) ∧
        arenaCell t.u.levels l.val = some (.Succ a) ∧ arenaCell t.u.levels a.val = some .Zero) ∧
      (dOfNat.params.val = [] ∧ ∃ a b, termCell t.scope dOfNat.ty.val = some (.Pi a b) ∧
        ConstMonoRaw t dNat.name a ∧ ConstMonoRaw t dChar.name b) ∧
      (∃ u, dList.params.val = [u] ∧ ∃ a b, termCell t.scope dList.ty.val = some (.Pi a b) ∧
        DomRaw t a u ∧ DomRaw t b u) ∧
      (∃ u, dNil.params.val = [u] ∧ ∃ a b, termCell t.scope dNil.ty.val = some (.Pi a b) ∧
        DomRaw t a u ∧ ListTyRaw t dList.name b u 0#u32) ∧
      (∃ u, dCons.params.val = [u] ∧ ∃ a1 b1 a2 b2 a3 b3,
        termCell t.scope dCons.ty.val = some (.Pi a1 b1) ∧ DomRaw t a1 u ∧
        termCell t.scope b1.val = some (.Pi a2 b2) ∧ termCell t.scope a2.val = some (.Bound 0#u32) ∧
        termCell t.scope b2.val = some (.Pi a3 b3) ∧ ListTyRaw t dList.name a3 u 1#u32 ∧
        ListTyRaw t dList.name b3 u 2#u32) := by
  unfold nbe.string_schema.matches_schema at h
  obtain ⟨s0, h0, h⟩ := bind_eq_ok h
  obtain ⟨s1, h1, h⟩ := bind_eq_ok h
  obtain ⟨s2, h2, h⟩ := bind_eq_ok h
  obtain ⟨s3, h3, h⟩ := bind_eq_ok h
  obtain ⟨s4, h4, h⟩ := bind_eq_ok h
  obtain ⟨s5, h5, h⟩ := bind_eq_ok h
  obtain ⟨s6, h6, h⟩ := bind_eq_ok h
  obtain ⟨s7, h7, h⟩ := bind_eq_ok h
  obtain ⟨s8, h8, h⟩ := bind_eq_ok h
  obtain ⟨s9, h9, h⟩ := bind_eq_ok h
  rcases s0 with _ | d0 <;> [cases Result.ok_injective h; skip]
  rcases s1 with _ | d1 <;> [cases Result.ok_injective h; skip]
  rcases s2 with _ | d2 <;> [cases Result.ok_injective h; skip]
  rcases s3 with _ | d3 <;> [cases Result.ok_injective h; skip]
  rcases s4 with _ | d4 <;> [cases Result.ok_injective h; skip]
  rcases s5 with _ | d5 <;> [cases Result.ok_injective h; skip]
  rcases s6 with _ | d6 <;> [cases Result.ok_injective h; skip]
  rcases s7 with _ | d7 <;> [cases Result.ok_injective h; skip]
  rcases s8 with _ | d8 <;> [cases Result.ok_injective h; skip]
  rcases s9 with _ | d9 <;> [cases Result.ok_injective h; skip]
  dsimp only at h
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok] at h
  obtain ⟨⟨safe, r0⟩, hsafe, h⟩ := bind_eq_ok h
  cases safe
  · cases Result.ok_injective h
  have hSafe : ∀ d ∈ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9], d.unsafe_ = false ∧ d.«partial» = false := by
    intro d hd
    obtain ⟨p', p'', hc⟩ := all_mem _ () r0 (by simpa [Array.make] using hsafe) d hd
    exact c_safe (c := p') hc
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
  cases b4
  · -- `Char.ofNat` is not monomorphic: the seven checks include `false`.
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨b8, r8⟩, hall, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have := bool_all (by simpa [Array.make] using hall) false (by simp)
    cases this
  simp only [↓reduceIte] at h
  obtain ⟨b5, hb5, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨b6, hb6, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  obtain ⟨b7, hb7, h⟩ := bind_eq_ok h
  obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
  obtain ⟨b8, hb8, h⟩ := bind_eq_ok h
  obtain ⟨⟨b9, r9⟩, hall, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hall' := bool_all (by simpa [Array.make] using hall)
  have e := hall' b (by simp); subst e
  have e := hall' b2 (by simp); subst e
  have e := hall' b3 (by simp); subst e
  have e := hall' b5 (by simp); subst e
  have e := hall' b6 (by simp); subst e
  have e := hall' b7 (by simp); subst e
  have e := hall' b8 (by simp); subst e
  -- 2. `String.ofList`
  cases b1
  · simp at hb2
  simp only [↓reduceIte] at hb2
  obtain ⟨a, bb, hpi, ha, hbb⟩ := syn_pi hn hb2
  -- 5-7. `List`, `List.nil`, `List.cons`
  obtain ⟨u, rfl, hu⟩ := is_some_and_true hb6
  obtain ⟨u1, rfl, hu1⟩ := is_some_and_true hb7
  obtain ⟨u2, rfl, hu2⟩ := is_some_and_true hb8
  -- 4. `Char.ofNat`
  obtain ⟨a', b', hpi', ha', hb'⟩ := syn_pi hn hb5
  exact ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, arr_idx h0, arr_idx h1, arr_idx h2, arr_idx h3,
    arr_idx h4, arr_idx h5, arr_idx h6, arr_idx h7, arr_idx h8, arr_idx h9, hSafe,
    c_typeOne hn hb,
    ⟨c_mono hb1, a, bb, hpi, c_ofListDom hn ha, c_constMono7 hn hbb⟩,
    c_typeOne hn hb3,
    ⟨c_mono hb4, a', b', hpi', c_constMono8 hn ha', c_constMono9 hn hb'⟩,
    ⟨u, c_poly ho, c_listSig hn hu⟩,
    ⟨u1, c_poly ho1, c_nilSig hn hu1⟩,
    ⟨u2, c_poly ho2, c_consSig hn hu2⟩⟩

end

/-! ### `supported` -/

variable {en : nbe.Engine} {rows : U32 → Option env.Decl}

private theorem bindings_map (h : EnvRows en.env rows) :
    ∀ (ks : List (Option U32)) (ys : {ys : List (Option (alloc.sync.Arc env.Decl)) // ys.length = ks.length}),
      StdModel.mapList nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl
        ks en.env = Result.ok ys → ys.val = ks.map (fun k => k.bind rows) := by
  intro ks
  induction ks with
  | nil => intro ys hy; unfold StdModel.mapList at hy; cases Result.ok_injective hy; rfl
  | cons k ks ih =>
    intro ys hy
    unfold StdModel.mapList at hy
    obtain ⟨⟨y, f1⟩, hy1, hy⟩ := bind_eq_ok hy
    obtain ⟨ys', hys', hy⟩ := bind_eq_ok hy
    cases Result.ok_injective hy
    have hc : nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut
        en.env k = Result.ok (k.bind rows, en.env) := by
      unfold nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut
      cases k with
      | none => simp [core.option.Option.and_then]
      | some n =>
        have hm := h.map n
        unfold lookupDeclInMap at hm
        simp only [core.option.Option.and_then,
          nbe.string_schema.supported.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once,
          env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, hm, Option.bind_some]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hy1.symm.trans hc))
    simp only [List.map_cons, ih ys' hys']

private theorem decls_map :
    ∀ (xs : List (Option (alloc.sync.Arc env.Decl))) (ys : {ys : List (Option env.Decl) // ys.length = xs.length}),
      StdModel.mapList nbe.string_schema.supported.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionShared0ArcDeclOptionShared1Decl
        xs () = Result.ok ys → ys.val = xs := by
  intro xs
  induction xs with
  | nil => intro ys hy; unfold StdModel.mapList at hy; cases Result.ok_injective hy; rfl
  | cons x xs ih =>
    intro ys hy
    unfold StdModel.mapList at hy
    obtain ⟨⟨y, f1⟩, hy1, hy⟩ := bind_eq_ok hy
    obtain ⟨ys', hys', hy⟩ := bind_eq_ok hy
    cases Result.ok_injective hy
    have hc : nbe.string_schema.supported.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionShared0ArcDeclOptionShared1Decl.call_mut
        () x = Result.ok (x, ()) := by
      unfold nbe.string_schema.supported.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionShared0ArcDeclOptionShared1Decl.call_mut
      cases x <;> simp [core.option.Option.map,
        alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hy1.symm.trans hc))
    simp only [ih ys' hys']

/-- The ten bindings of an accepted `supported` are the rows its known slots name. -/
private theorem slot_row {k : Option U32} {d : env.Decl} (h : k.bind rows = some d) :
    ∃ n, k = some n ∧ rows n = some d := by
  cases k with
  | none => cases h
  | some n => exact ⟨n, rfl, h⟩

private theorem of_list_shape_lam {d : env.Decl}
    (hn : TermStoreWF en.t.scope)
    (h : nbe.string_schema.of_list_shape en.t en.env d = Result.ok true) :
    ∃ value hints dom body, d.kind = .Definition value hints ∧
      termCell en.t.scope value.val = some (.Lam dom body) := by
  unfold nbe.string_schema.of_list_shape at h
  generalize hk : d.kind = k at h
  cases k with
  | Definition value hints =>
    dsimp only at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    cases nv with
    | Lam dom body =>
      have hc : termCell en.t.scope value.val = some (.Lam dom body) := by
        simpa using view_node_spec hn.packed hn.extra hnv
      exact ⟨value, hints, dom, body, rfl, hc⟩
    | _ => cases Result.ok_injective h
  | _ => cases Result.ok_injective h

variable {W₀ : World}
  (hWN : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W₀.node e = some x)
  (hWL : ∀ (l : U32) u, LvlEval (arenaCell en.t.u.levels) l u → W₀.level l = some u)

include hWL in
private theorem w_typeOne {l a : U32}
    (hla : arenaCell en.t.u.levels l.val = some (.Succ a))
    (ha : arenaCell en.t.u.levels a.val = some .Zero) : W₀.level l = some Lvl.zero.succ :=
  hWL _ _ (.succ hla (.zero ha))

include hWN hWL in
private theorem w_dom {e u : U32} (h : DomRaw en.t e u) : W₀.SchemaDomain e u := by
  obtain ⟨l, a, he, hla, hap⟩ := h
  exact ⟨l, hWN _ _ he, hWL _ _ (.succ hla (.param hap))⟩

include hWN hWL in
private theorem w_listTy {c e u i : U32} (h : ListTyRaw en.t c e u i) : W₀.SchemaListType c e u i.val := by
  obtain ⟨f, a, ls, l0, he, hf, hls, hl0, ha⟩ := h
  refine ⟨f, a, ls, Lvl.param u, i, hWN _ _ he, hWN _ _ hf, ?_, rfl, hWN _ _ ha, rfl⟩
  unfold World.args; rw [hls]
  simp [hWL _ _ (LvlEval.param hl0)]

include hWN in
private theorem w_mono {c e : U32} (h : ConstMonoRaw en.t c e) :
    ∃ us, W₀.node e = some (.Const c us) ∧ W₀.args us = some ([] : List _) := by
  obtain ⟨ls, he, hls⟩ := h
  refine ⟨ls, hWN _ _ he, ?_⟩
  unfold World.args; rw [hls]; rfl

include hWN hWL in
/-- An accepted schema check on engine `en` speaks for every world holding `en`'s term cells, level
values and declaration rows, with `en`'s known constants. -/
theorem stringSchemaSupported_of_check (h : EnvRows en.env rows)
    (hn : TermStoreWF en.t.scope)
    (hD : ∀ n d, rows n = some d → W₀.decl n = some (declInfo d)) (hK : W₀.known = en.known) :
    nbe.string_schema.supported en.t en.env en.known = Result.ok true →
    (∀ e s, W₀.node e = some (.Str s) → W₀.StringTypeSchema e) ∧
    (∀ ol, W₀.known.string_of_list = some ol → W₀.StringWrapper ol) := by
  intro hs
  unfold nbe.string_schema.supported at hs
  obtain ⟨bs, hbs, hs⟩ := bind_eq_ok hs
  obtain ⟨ds, hds, hs⟩ := bind_eq_ok hs
  unfold core.array.Array.map at hbs hds
  obtain ⟨ys, hys, hbs⟩ := bind_eq_ok hbs
  cases Result.ok_injective hbs
  obtain ⟨zs, hzs, hds⟩ := bind_eq_ok hds
  cases Result.ok_injective hds
  have hb := bindings_map h _ ys hys
  have hd := decls_map _ zs hzs
  obtain ⟨b, hb', hs⟩ := bind_eq_ok hs
  cases b
  · cases Result.ok_injective hs
  obtain ⟨dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, hsafe, cStr, cOfList, cChar, cOfNat, cList, cNil, cCons⟩ :=
    matches_schema_ok hn hb'
  simp only [Array.from_val, hd, hb, Array.make, List.map_cons, List.map_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq] at i0 i1 i2 i3 i4 i5 i6 i7 i8 i9
  obtain ⟨nStr, kStr, rStr⟩ := slot_row i0
  obtain ⟨nOfList, kOfList, rOfList⟩ := slot_row i1
  obtain ⟨nChar, kChar, rChar⟩ := slot_row i2
  obtain ⟨nOfNat, kOfNat, rOfNat⟩ := slot_row i3
  obtain ⟨nList, kList, rList⟩ := slot_row i4
  obtain ⟨nNil, kNil, rNil⟩ := slot_row i5
  obtain ⟨nCons, kCons, rCons⟩ := slot_row i6
  obtain ⟨nNat, kNat, rNat⟩ := slot_row i7
  obtain ⟨nZero, kZero, rZero⟩ := slot_row i8
  obtain ⟨nSucc, kSucc, rSucc⟩ := slot_row i9
  have dec : ∀ {n : U32} {d : env.Decl}, rows n = some d → W₀.decl n = some (declInfo d) :=
    fun hr => hD _ _ hr
  have safe : ∀ d ∈ [dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc],
      (declInfo d).Safe := fun d hd => hsafe d hd
  have nList' := h.names _ _ rList
  have nChar' := h.names _ _ rChar
  have nStr' := h.names _ _ rStr
  have nNat' := h.names _ _ rNat
  -- `String.ofList` unfolds to a lambda.
  obtain ⟨of1, hof1, hs⟩ := bind_eq_ok hs
  have hof : of1 = some dOfList := by
    have := arr_idx hof1
    simp only [Array.from_val, hd, hb, Array.make, List.map_cons] at this
    simp at this
    rw [← this]; exact i1
  subst hof
  obtain ⟨value, hints, dom, body, hkind, hlam⟩ := of_list_shape_lam hn hs
  have kn : W₀.known = en.known := hK
  refine ⟨fun e s he => ⟨⟨s, he⟩, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    declInfo dStr, declInfo dOfList, declInfo dChar, declInfo dOfNat, declInfo dList, declInfo dNil,
    declInfo dCons, declInfo dNat, declInfo dZero, declInfo dSucc,
    kn ▸ kStr, dec rStr, safe _ (by simp), kn ▸ kOfList, dec rOfList, safe _ (by simp),
    kn ▸ kChar, dec rChar, safe _ (by simp), kn ▸ kOfNat, dec rOfNat, safe _ (by simp),
    kn ▸ kList, dec rList, safe _ (by simp), kn ▸ kNil, dec rNil, safe _ (by simp),
    kn ▸ kCons, dec rCons, safe _ (by simp), kn ▸ kNat, dec rNat, safe _ (by simp),
    kn ▸ kZero, dec rZero, safe _ (by simp), kn ▸ kSucc, dec rSucc, safe _ (by simp), ?_⟩, ?_⟩
  · obtain ⟨pStr, lS, aS, hS, hlS, haS⟩ := cStr
    obtain ⟨pOL, a, bb, hpi, ⟨f, ch, ls, l0, hap, hf, hls, hl0, hch⟩, hbb⟩ := cOfList
    obtain ⟨pCh, lC, aC, hC, hlC, haC⟩ := cChar
    obtain ⟨pON, a', b', hpi', ha', hb''⟩ := cOfNat
    obtain ⟨u, pL, aL, bL, hLT, dL1, dL2⟩ := cList
    obtain ⟨u1, pN, aN, bN, hNT, dN1, lN⟩ := cNil
    obtain ⟨u2, pC, a1, b1, a2, b2, a3, b3, hC1, dC1, hC2, hC3, hC4, lC1, lC2⟩ := cCons
    obtain ⟨usCh, hchW, hchA⟩ := w_mono hWN hch
    obtain ⟨usStr, hbW, hbA⟩ := w_mono hWN hbb
    obtain ⟨usNat, haW', haA'⟩ := w_mono hWN ha'
    obtain ⟨usCh', hbW', hbA'⟩ := w_mono hWN hb''
    rw [nChar'] at hchW hbW'
    rw [nStr'] at hbW
    rw [nNat'] at haW'
    rw [nList'] at hf lN lC1 lC2
    refine ⟨⟨pStr, lS, hWN _ _ hS, w_typeOne hWL hlS haS⟩, ⟨pOL, a, bb, f, ch, ls, usCh, usStr, hWN _ _ hpi,
      hWN _ _ hap, hWN _ _ hf, ?_, hchW, hchA, hbW, hbA⟩, ⟨pCh, lC, hWN _ _ hC, w_typeOne hWL hlC haC⟩,
      ⟨pON, a', b', usNat, usCh', hWN _ _ hpi', haW', haA', hbW', hbA'⟩,
      ⟨u, pL, aL, bL, hWN _ _ hLT, w_dom hWN hWL dL1, w_dom hWN hWL dL2⟩,
      ⟨u1, pN, aN, bN, hWN _ _ hNT, w_dom hWN hWL dN1, w_listTy hWN hWL lN⟩,
      ⟨u2, pC, a1, b1, a2, b2, a3, b3, hWN _ _ hC1, w_dom hWN hWL dC1, hWN _ _ hC2, hWN _ _ hC3, hWN _ _ hC4,
        w_listTy hWN hWL lC1, w_listTy hWN hWL lC2⟩⟩
    unfold World.args; rw [hls]
    simp [hWL _ _ (LvlEval.zero hl0)]
  · intro ol hol
    have hol' : ol = nOfList := by
      have : en.known.string_of_list = some ol := kn ▸ hol
      rw [kOfList] at this; exact (Option.some.inj this).symm
    subst hol'
    exact ⟨hol, declInfo dOfList, value, hints, dom, body, dec rOfList, hkind, safe _ (by simp), hWN _ _ hlam⟩

/-- `WorldMatches.stringSchemaSupported`: an accepted schema check on engine `en` speaks for every
extension of `en`'s world. -/
theorem engineWorld_stringSchemaSupported (h : EnvRows en.env rows)
    (hn : TermStoreWF en.t.scope) :
    nbe.string_schema.supported en.t en.env en.known = Result.ok true → ∀ W₀, WorldExtends (engineWorld en) W₀ →
    (∀ e s, W₀.node e = some (.Str s) → W₀.StringTypeSchema e) ∧
    (∀ ol, W₀.known.string_of_list = some ol → W₀.StringWrapper ol) := fun hs W₀ hX =>
  stringSchemaSupported_of_check (fun _ _ hx => hX.node _ _ hx)
    (fun _ _ hu => hX.level _ _ (engineWorld_level.mpr hu)) h hn
    (fun n d hr => hX.decl _ _ (by rw [engineWorld_decl_rows h, hr]; rfl)) hX.known hs

end Layered.Check
