import Layered.Terms.Build
import Layered.Nbe.TableHas

/-!
# Application Spines

`small_args::Arguments` (`small_args.rs`) holds up to eight handles inline and spills to a vector;
`argsVal` is the sequence it holds. `Terms::spine` (`verified_structural.rs:47-56`) returns the
head of an application and its arguments in order, which on the decoded term is `RawTerm.spine`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.EndStatement

namespace Layered.Terms

/-- The handles held by an argument list. -/
def argsVal (a : small_args.Arguments) : List U32 :=
  match a.repr with
  | .Inline data length => data.val.take length.val
  | .Heap v => v.val

/-- An inline argument list uses at most its eight slots. -/
def ArgsOK (a : small_args.Arguments) : Prop :=
  match a.repr with
  | .Inline _ length => length.val ≤ 8
  | .Heap _ => True

private theorem inline_val : small_args.INLINE.val = 8 := by
  simp [small_args.INLINE]

private theorem array8_len (data : Array U32 8#usize) : data.val.length = 8 := by
  simp

private theorem take_setSlice_zero {α : Type} (l s : List α) (h : s.length ≤ l.length) :
    (l.setSlice! 0 s).take s.length = s := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
    Nat.min_eq_left h, List.take_of_length_le (le_refl _)]
  exact List.take_left' rfl

/-- Borrowing the first `m` inline slots mutably exposes them and writes a same-length slice back
over them. -/
private theorem array_index_mut_prefix {data : Array U32 8#usize} {m : Usize} {s : Slice U32}
    {back : Slice U32 → Array U32 8#usize}
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) data { «end» := m } = ok (s, back)) :
    s.val = data.val.take m.val ∧ m.val ≤ 8 ∧
      ∀ s' : Slice U32, s'.val.length = m.val → (back s').val.take m.val = s'.val := by
  unfold core.array.Array.index_mut at h
  simp only [core.ops.index.IndexMutSlice, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h
  split at h
  · rename_i hle
    simp only [bind_tc_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hm : m.val ≤ 8 := by
      have := hle; simp only [Array.to_slice, Slice.length, Slice.from_val, array8_len] at this; exact this
    refine ⟨by simp [Array.to_slice, List.slice], hm, fun s' hs' => ?_⟩
    rw [Array.from_slice_val _ _ (by simp [Array.to_slice])]
    simp only [Slice.from_val, Array.to_slice]
    rw [← hs']
    exact take_setSlice_zero _ _ (by rw [hs', array8_len]; exact hm)
  · simp at h

private theorem inline_max : 8 ≤ Usize.max := by
  change (8#usize).val ≤ Usize.max
  scalar_tac

theorem args_new {a : small_args.Arguments} (h : small_args.Arguments.new = ok a) :
    ArgsOK a ∧ argsVal a = [] := by
  unfold small_args.Arguments.new at h
  cases Result.ok_injective h
  simp [ArgsOK, argsVal]

private theorem spilled_loop_val {data : Array U32 8#usize} :
    ∀ (values : alloc.vec.Vec U32) (i : Usize) (res : alloc.vec.Vec U32),
      small_args.spilled_loop data values i = ok res → i.val ≤ 8 →
      res.val = values.val ++ data.val.drop i.val := by
  partial_induct small_args.spilled_loop
  intro loop ih values i res h hi
  beta_reduce at h
  split at h
  · rename_i hlt
    have hlt' : i.val < 8 := by rw [← inline_val]; exact hlt
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨values1, hv, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hx' : data.val[i.val]? = some x := by
      unfold Array.index_usize at hx
      split at hx <;> simp_all
    have hv' := Layered.Nbe.vec_push hv
    simp only [lift] at hi2
    have hi2' : i2.val = i.val + 1 := by
      rw [← Result.ok_injective hi2]
      exact Leap.Refinement.Models.usize_wrapping_succ_val i hlt' inline_max
    rw [ih _ _ _ h (by rw [hi2']; omega), hv', hi2', List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons (i := i.val) (l := data.val) (by rw [array8_len]; omega)]
    obtain ⟨_, hx2⟩ := List.getElem?_eq_some_iff.mp hx'
    simp [hx2]
  · rename_i hge
    cases Result.ok_injective h
    have : 8 ≤ i.val := by rw [← inline_val]; exact Nat.le_of_not_lt hge
    have hlen : data.val.length = 8 := by simp
    simp [List.drop_eq_nil_of_le (by omega : data.val.length ≤ i.val)]

theorem args_push {a a' : small_args.Arguments} {v : U32} (hok : ArgsOK a)
    (h : small_args.Arguments.push a v = ok a') : ArgsOK a' ∧ argsVal a' = argsVal a ++ [v] := by
  obtain ⟨repr⟩ := a
  unfold small_args.Arguments.push at h
  have hlen8 : ∀ data : Array U32 8#usize, data.val.length = 8 := fun data => by
    simp
  cases repr with
  | Inline data length =>
    simp only [ArgsOK, argsVal] at hok ⊢
    dsimp only at h
    split at h
    · rename_i hlt
      have hlt' : length.val < 8 := by rw [← inline_val]; exact hlt
      obtain ⟨data1, hd, h⟩ := bind_eq_ok h
      obtain ⟨length1, hl, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      simp only [lift] at hl
      have hl' : length1.val = length.val + 1 := by
        rw [← Result.ok_injective hl]
        exact Leap.Refinement.Models.usize_wrapping_succ_val length hlt' inline_max
      have hd' : data1.val = data.val.set length.val v := by
        unfold Array.update at hd
        split at hd
        · simp at hd
        · cases Result.ok_injective hd; simp
      refine ⟨by simp only; omega, ?_⟩
      simp only [hl', hd']
      rw [List.take_add_one, List.take_set_of_le (le_refl _)]
      simp [hlen8, hlt']
    · rename_i hge
      have h8 : length.val = 8 := by
        have : ¬ length.val < 8 := by rw [← inline_val]; exact hge
        omega
      obtain ⟨values, hsp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine ⟨trivial, ?_⟩
      unfold small_args.spilled at hsp
      obtain ⟨i, hi, hsp⟩ := bind_eq_ok hsp
      obtain ⟨values1, hloop, hsp⟩ := bind_eq_ok hsp
      have hv := spilled_loop_val _ _ _ hloop (by simp)
      dsimp only
      rw [Layered.Nbe.vec_push hsp, hv, h8, List.take_of_length_le (by rw [hlen8])]
      simp [alloc.vec.Vec.with_capacity]
  | Heap data =>
    dsimp only at h
    obtain ⟨data1, hd, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨trivial, Layered.Nbe.vec_push hd⟩

theorem args_as_slice {a : small_args.Arguments} {s : Slice U32} (hok : ArgsOK a)
    (h : small_args.Arguments.as_slice a = ok s) : s.val = argsVal a := by
  obtain ⟨repr⟩ := a
  unfold small_args.Arguments.as_slice at h
  cases repr with
  | Inline data length =>
    simp only [ArgsOK, argsVal] at hok ⊢
    have hlen8 : data.val.length = 8 := by simp
    dsimp only at h
    split at h
    · simp only [Array.index_SliceIndexRangeToUsizeSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
      split at h
      · cases Result.ok_injective h; simp [Array.to_slice, List.slice]
      · simp at h
    · rename_i hge
      have h8 : length.val = 8 := by
        have : ¬ length.val < 8 := by rw [← inline_val]; exact hge
        omega
      simp only [Array.index_SliceIndexRangeToUsizeSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
      split at h
      · cases Result.ok_injective h; simp [Array.to_slice, List.slice, h8, inline_val]
      · simp at h
  | Heap data =>
    dsimp only at h
    cases Result.ok_injective h
    rfl

theorem args_deref {a : small_args.Arguments} {s : Slice U32} (hok : ArgsOK a)
    (h : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref a = ok s) : s.val = argsVal a :=
  args_as_slice hok h

theorem args_reverse {a a' : small_args.Arguments} (hok : ArgsOK a)
    (h : small_args.Arguments.reverse a = ok a') : ArgsOK a' ∧ argsVal a' = (argsVal a).reverse := by
  obtain ⟨repr⟩ := a
  unfold small_args.Arguments.reverse small_args.Arguments.as_mut_slice at h
  cases repr with
  | Inline data length =>
    simp only [ArgsOK, argsVal] at hok ⊢
    dsimp only at h
    have finish : ∀ (m : Usize) (s : Slice U32) (back : Slice U32 → Array U32 8#usize),
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U32)) data { «end» := m } = ok (s, back) →
        m.val = length.val →
        length.val ≤ 8 ∧ (back (core.slice.Slice.reverse s)).val.take length.val =
          (data.val.take length.val).reverse := by
      intro m s back him hm'
      obtain ⟨hs, hm, hb⟩ := array_index_mut_prefix him
      have hlen : (core.slice.Slice.reverse s).val.length = m.val := by
        simp only [core.slice.Slice.reverse, Slice.from_val, List.length_reverse, hs, List.length_take,
          array8_len]
        omega
      refine ⟨hok, ?_⟩
      rw [← hm', hb _ hlen]
      simp [core.slice.Slice.reverse, hs]
    obtain ⟨⟨s, back⟩, hs, h⟩ := bind_eq_ok h
    split at hs
    · rename_i hlt
      obtain ⟨⟨s0, imb⟩, him, hs⟩ := bind_eq_ok hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      simp only [lift, bind_ok] at h
      cases Result.ok_injective h
      exact finish _ _ _ him rfl
    · rename_i hge
      obtain ⟨⟨s0, imb⟩, him, hs⟩ := bind_eq_ok hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      simp only [lift, bind_ok] at h
      cases Result.ok_injective h
      exact finish _ _ _ him (by
        have : ¬ length.val < 8 := by rw [← inline_val]; exact hge
        rw [inline_val]; omega)
  | Heap data =>
    dsimp only at h
    simp only [alloc.vec.Vec.as_mut_slice, lift, core.slice.Slice.reverse, bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    exact ⟨trivial, Slice.from_val _ _⟩

/-- The head of an application and its arguments in order. -/
def RawTerm.spine : RawTerm → RawTerm × List RawTerm
  | .app f a => ((RawTerm.spine f).1, (RawTerm.spine f).2 ++ [a])
  | e => (e, [])

private theorem forall2_append {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {r1 r2 : List β}, List.Forall₂ R l1 r1 → List.Forall₂ R l2 r2 →
      List.Forall₂ R (l1 ++ l2) (r1 ++ r2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons a h1, h2 => .cons a (forall2_append h1 h2)

/-- A handle whose term cell is an application views as that application. -/
private theorem view_node_app_of_cell {sc : scope_backend.Storage} {e f a : U32}
    {nv : scope_backend.NodeView} (hpwf : ArenaWF sc.packed)
    (h : scope_backend.Storage.view_node sc e = ok nv)
    (hc : termCell sc e.val = some (.App f a)) : nv = .App f a := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := hpwf.arenaCell_of_packed_uncached hp
    rwa [cast_usize_val] at this
  rw [termCell_eq, hcell, Option.bind_some] at hc
  unfold packedTerm at hc
  cases hk : p.kind <;> simp only [hk] at hc h
  case App =>
    cases Result.ok_injective h
    cases hc
    rfl
  all_goals simp [Option.bind_eq_some_iff] at hc

private theorem rtd_not_app {sc : scope_backend.Storage} {e : U32} {raw : RawTerm}
    {nv : scope_backend.NodeView} (hpwf : ArenaWF sc.packed) (hr : RawTermDenotes (termCell sc) e raw)
    (hv : scope_backend.Storage.view_node sc e = ok nv)
    (hn : ∀ f a, nv ≠ .App f a) : RawTerm.spine raw = (raw, []) := by
  cases hr with
  | app hc' _ _ => exact absurd (view_node_app_of_cell hpwf hv hc') (hn _ _)
  | _ => rfl

private theorem spine_loop_spec {sc : scope_backend.Storage} (hpwf : ArenaWF sc.packed) (hewf : ArenaWF sc.extra) :
    ∀ (head : U32) (args : small_args.Arguments) res,
      verified_structural.spine_loop head sc args = ok res → ArgsOK args →
      ∀ (raw : RawTerm) (rargs : List RawTerm), RawTermDenotes (termCell sc) head raw →
        List.Forall₂ (RawTermDenotes (termCell sc)) (argsVal args) rargs →
        ArgsOK res.2 ∧ RawTermDenotes (termCell sc) res.1 (RawTerm.spine raw).1 ∧
          List.Forall₂ (RawTermDenotes (termCell sc)) (argsVal res.2)
            (rargs ++ (RawTerm.spine raw).2.reverse) := by
  partial_induct verified_structural.spine_loop
  intro loop ih head args res h hok raw rargs hr hargs
  beta_reduce at h
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | App f a =>
    have hc : termCell sc head.val = some (.App f a) := view_node_spec hpwf hewf hnv
    dsimp only at h
    obtain ⟨args1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hv1⟩ := args_push hok hpush
    cases hr with
    | app hc' hf ha =>
      rw [hc] at hc'
      cases hc'
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ h hok1 _ (rargs ++ [_]) hf
        (by rw [hv1]; exact forall2_append hargs (.cons ha .nil))
      refine ⟨h1, h2, ?_⟩
      simpa [RawTerm.spine] using h3
    | _ => rename_i hc'; rw [hc] at hc'; cases hc'
  | _ =>
    cases Result.ok_injective h
    rw [rtd_not_app hpwf hr hnv (by intro _ _ h; cases h)]
    exact ⟨hok, hr, by simpa using hargs⟩

/-- `Terms::spine` returns the head of the decoded application and handles of its arguments in
order. -/
theorem terms_spine_spec {t : term.Terms} {e h : U32} {args : small_args.Arguments} {raw : RawTerm}
    (hpwf : ArenaWF t.scope.packed) (hewf : ArenaWF t.scope.extra)
    (hr : RawTermDenotes (termCell t.scope) e raw)
    (hs : term.Terms.spine t e = ok (h, args)) :
    ArgsOK args ∧ RawTermDenotes (termCell t.scope) h (RawTerm.spine raw).1 ∧
      List.Forall₂ (RawTermDenotes (termCell t.scope)) (argsVal args) (RawTerm.spine raw).2 := by
  unfold term.Terms.spine verified_structural.spine at hs
  obtain ⟨a0, ha0, hs⟩ := bind_eq_ok hs
  obtain ⟨hok0, hv0⟩ := args_new ha0
  obtain ⟨⟨h1, a1⟩, hl, hs⟩ := bind_eq_ok hs
  obtain ⟨a2, hrev, hs⟩ := bind_eq_ok hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
  obtain ⟨hok1, hh, hargs⟩ := spine_loop_spec hpwf hewf _ _ _ hl hok0 raw [] hr (by rw [hv0]; exact .nil)
  obtain ⟨hok2, hv2⟩ := args_reverse hok1 hrev
  refine ⟨hok2, hh, ?_⟩
  rw [hv2]
  simpa using (List.forall₂_reverse_iff.mpr hargs)

end Layered.Terms
