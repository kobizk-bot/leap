import LeapRefinement.Terms.Store
import LeapRefinement.Terms.NodeEq
import Layered.Check.Unwind

/-!
# Writing a node into the packed term store (`scope_backend::Storage::node`)

`Storage::node` either returns a handle whose packed cell already reads a structurally equal
node, or packs the node into a fresh cell at the end of the packed arena, writing its `Let`/`Proj`
payload, pooled universe arguments, literal or wide mask into the side arenas first. Either way
the handle reads, through `termCell`, a node `NodeSame` to the requested one, every arena only
grows, and `TermStoreWF` is kept.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

theorem NodeSame.refl (n : expr_ast.Node) : NodeSame n n := by
  cases n <;> simp [NodeSame]

theorem cast_usize_val (a : U32) : (UScalar.cast .Usize a).val = a.val := by
  simp

theorem u32_max_le_usize_max : U32.max ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [U32.max, Usize.max, U32.numBits, Usize.numBits, UScalarTy.numBits, h]

/-- A handle reads a node structurally equal to `node`. -/
def Found (sc : scope_backend.Storage) (node : expr_ast.Node) (id : U32) : Prop :=
  ∃ old, termCell sc id.val = some old ∧ NodeSame old node

/-- A write leaves the free-name table, the abstraction, substitution and block caches and the
substitution arguments alone. -/
def KeepsCaches (s s' : scope_backend.Storage) : Prop :=
  s'.free_names = s.free_names ∧ s'.subst_cache = s.subst_cache ∧
    s'.abstract_cache = s.abstract_cache ∧ s'.block_cache = s.block_cache ∧ s'.values = s.values

theorem KeepsCaches.refl (s : scope_backend.Storage) : KeepsCaches s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem KeepsCaches.trans {a b c : scope_backend.Storage} (h1 : KeepsCaches a b)
    (h2 : KeepsCaches b c) : KeepsCaches a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- The node a packed cell decodes to, reading its payload from the side arenas of `sc`. -/
noncomputable def packedTerm (sc : scope_backend.Storage) (p : scope_backend.PackedNode) :
    Option expr_ast.Node :=
  match p.kind with
  | .Bound => some (.Bound p.a) | .Free => some (.Free p.a) | .«Sort» => some (.«Sort» p.a)
  | .Const => do let ls ← constLevels sc p; let us ← universeArgsOfList ls; some (.Const p.a us)
  | .App => some (.App p.a p.b) | .Lam => some (.Lam p.a p.b) | .Pi => some (.Pi p.a p.b)
  | .Let => do let x ← arenaCell sc.extra p.b.val; let v ← x.val[0]?; let b ← x.val[1]?; some (.Let p.a v b)
  | .Proj => do let x ← arenaCell sc.extra p.b.val; let n ← x.val[0]?; let k ← x.val[1]?; some (.Proj n k p.a)
  | .Nat => do let n ← arenaCell sc.nats p.a.val; some (.Nat n)
  | .Str => do let str ← arenaCell sc.strs p.a.val; some (.Str str)

theorem termCell_eq (sc : scope_backend.Storage) (i : Nat) :
    termCell sc i = (arenaCell sc.packed i).bind (packedTerm sc) := rfl

theorem next_index_some {len : Usize} {v : U32}
    (h : scope_backend.next_index len = ok (some v)) :
    v.val = len.val ∧ len.val < Usize.max ∧ len.val < U32.max := by
  unfold scope_backend.next_index at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec len
  rw [hr, WP.spec_ok] at hsp
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    cases Result.ok_injective h
  | Ok x =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    obtain ⟨keep, hk, h⟩ := bind_eq_ok h
    simp only [scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once] at hk
    cases Result.ok_injective hk
    split at h
    · rename_i hne
      cases Result.ok_injective h
      by_cases hle : len.val ≤ U32.max
      · obtain ⟨x', hx', hval⟩ := hsp.1 hle
        cases hx'
        have hmax : core.num.U32.MAX.val = U32.max := by
          simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
        have hv : v.val ≠ U32.max := by
          intro heq
          have he : v = core.num.U32.MAX := UScalar.eq_of_val_eq (heq.trans hmax.symm)
          simp [he] at hne
        have hcast : (UScalar.cast .Usize core.num.U32.MAX).val ≤ Usize.max := by scalar_tac
        rw [U32.cast_Usize_val_eq, hmax] at hcast
        exact ⟨hval, by omega, by omega⟩
      · cases hsp.2 (by omega)
    · cases Result.ok_injective h

theorem try_from_ok {n : Usize} {x : U32}
    (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok x)) :
    x.val = n.val ∧ n.val ≤ U32.max := by
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n
  rw [h, WP.spec_ok] at hsp
  by_cases hle : n.val ≤ U32.max
  · obtain ⟨x', hx', hval⟩ := hsp.1 hle
    cases hx'
    exact ⟨hval, hle⟩
  · cases hsp.2 (by omega)

theorem as_slice_val {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (h : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl) : sl.val = UniverseArgs.toList us := by
  unfold expr_ast.universe_args.UniverseArgs.as_slice at h
  cases us with
  | none => cases Result.ok_injective h; rfl
  | some v =>
    simp only [lift, alloc.sync.Arc.deref, bind_ok, alloc.vec.Vec.as_slice] at h
    cases Result.ok_injective h
    rfl

theorem wide_bit_eq : scope_backend.WIDE_BIT = ok 2147483648#u32 := by
  unfold scope_backend.WIDE_BIT; rfl

/-- The pooled-argument loop appends the remaining universe arguments to `level_args`. -/
theorem pack_and_push_loop_spec {mt : scope_backend.Meta} {index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pnat : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {pstr : Option (alloc.sync.Arc String)}
    {rng : U16} {u : U32} {pw : Option U64} {us : expr_ast.universe_args.UniverseArgs}
    {sl : Slice U32} {i1 : U16} :
    ∀ (k : Nat) (s s' : scope_backend.Storage) (i : Usize),
      sl.val.length - i.val = k → i.val ≤ sl.val.length →
      ArenaWF s.level_args → arenaLen s.level_args + k < Usize.max →
      scope_backend.Storage.pack_and_push_loop s mt index kind a b pe pnat pstr rng u pw us sl i i1 =
        ok s' →
      ArenaWF s'.level_args ∧ ArenaExtends s.level_args s'.level_args ∧
        arenaLen s'.level_args = arenaLen s.level_args + k ∧
        ∀ j, j < k → arenaCell s'.level_args (arenaLen s.level_args + j) = sl.val[i.val + j]?
  | 0, s, s', i, hk, hi, hwf, _, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hn : ¬ i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hn, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨hwf, .refl _, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, s, s', i, hk, hi, hwf, hroom, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hlt : i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    have hxv : sl.val[i.val]? = some x := by
      unfold Slice.index_usize at hx
      split at hx
      · exact (vis_not_ok hx).elim
      · rename_i y hy
        cases Result.ok_injective hx
        simpa using hy
    obtain ⟨hw1, hx1, hl1, hc1, _⟩ := arena_push_wf hwf (by omega) ha1
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have : i.val + 1 ≤ Usize.max := by have := u32_max_le_usize_max; scalar_tac
      exact usize_wrapping_add_val i 1#usize (by simpa using this)
    obtain ⟨hw2, hx2, hl2, hc2⟩ := pack_and_push_loop_spec k { s with level_args := a1 } s' _
      (by rw [hi1]; omega) (by rw [hi1]; omega) hw1 (by simp only [hl1]; omega) h
    refine ⟨hw2, hx1.trans hx2, by simp only at hl2; rw [hl2, hl1]; omega, fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rw [hx2 _ _ hc1, hxv]
    | succ j =>
      have := hc2 j (by omega)
      simp only [hl1, hi1] at this
      rw [show arenaLen s.level_args + (j + 1) = arenaLen s.level_args + 1 + j by omega, this,
        show i.val + 1 + j = i.val + (j + 1) by omega]

/-- `record_free_bound` writes only the free-bound tail, not the seven term arenas. -/
theorem record_free_bound_arenas {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = ok s') :
    s'.packed = s.packed ∧ s'.extra = s.extra ∧ s'.level_args = s.level_args ∧
      s'.wide_masks = s.wide_masks ∧ s'.nats = s.nats ∧ s'.strs = s.strs ∧
      s'.free_bounds = s.free_bounds := by
  unfold scope_backend.Storage.record_free_bound at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (unfold scope_backend.Storage.record_free_bound_grow at h
       unwind h
       all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

theorem record_free_bound_caches {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = ok s') : KeepsCaches s s' := by
  unfold scope_backend.Storage.record_free_bound at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact KeepsCaches.refl _)
    | (unfold scope_backend.Storage.record_free_bound_grow at h
       unwind h
       all_goals (cases Result.ok_injective h; exact KeepsCaches.refl _))

theorem keeps_rec {sc S S1 S' : scope_backend.Storage} {index free : U32}
    (hrec : scope_backend.Storage.record_free_bound S index free = ok S1) (h0 : KeepsCaches sc S)
    (h1 : KeepsCaches S1 S') : KeepsCaches sc S' :=
  h0.trans ((record_free_bound_caches hrec).trans h1)

theorem and_keep {a b c d e k : Prop} (h : a ∧ b ∧ c ∧ d ∧ e) (hk : k) : a ∧ b ∧ c ∧ d ∧ e ∧ k :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hk⟩

/-- A side arena that a write either left alone or pushed one value onto. -/
structure SideStep {α : Type} [ArenaRecord α] (x y : verified_arena.Arena α) : Prop where
  wf : ArenaWF y
  ext : ArenaExtends x y
  len : arenaLen y ≤ arenaLen x + 1

theorem SideStep.same {α : Type} [ArenaRecord α] {x : verified_arena.Arena α} (hwf : ArenaWF x) :
    SideStep x x := ⟨hwf, .refl _, by omega⟩

theorem SideStep.push {α : Type} [ArenaRecord α] {x y : verified_arena.Arena α} {v : α}
    (hwf : ArenaWF x) (hb : arenaLen x < Usize.max)
    (h : verified_arena.Arena.push x v = ok y) :
    SideStep x y ∧ arenaCell y (arenaLen x) = some v ∧ arenaLen y = arenaLen x + 1 := by
  obtain ⟨hw, hx, hl, hc, _⟩ := arena_push_wf hwf hb h
  exact ⟨⟨hw, hx, by omega⟩, hc, hl⟩

/-- Committing a packed cell at the end of the packed arena, after side arenas grew by at most
one cell (or, for pooled universe arguments, within `WIDE_BIT`), writes a cell decoding to a node
`NodeSame` to `node`, keeps `TermStoreWF`, and only extends the arenas. -/
theorem commit_packed {sc S : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {node : expr_ast.Node} {val : U32}
    (hwf : TermStoreWF sc) (hval : val.val = arenaLen sc.packed) (hroom : arenaLen sc.packed < U32.max)
    (hpush : verified_arena.Arena.push sc.packed pn = ok S.packed)
    (hextra : SideStep sc.extra S.extra) (hnats : SideStep sc.nats S.nats)
    (hstrs : SideStep sc.strs S.strs)
    (hlevels : ArenaWF S.level_args ∧ ArenaExtends sc.level_args S.level_args ∧
      arenaLen S.level_args < 2 ^ 31)
    (hwide : ArenaWF S.wide_masks ∧ ArenaExtends sc.wide_masks S.wide_masks ∧
      arenaLen S.wide_masks < 2 ^ 31)
    (hfree : S.free_bounds = sc.free_bounds)
    (hdec : ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    TermStoreWF S ∧ TermArenasExtend sc S ∧ Found S node val ∧ termLen S = termLen sc + 1 := by
  have hb : arenaLen sc.packed < Usize.max := Nat.lt_of_lt_of_le hroom u32_max_le_usize_max
  obtain ⟨hw, hx, hl, hc, _⟩ := arena_push_wf hwf.packed hb hpush
  have := hwf.extraLe; have := hwf.natsLe; have := hwf.strsLe
  have := hextra.len; have := hnats.len; have := hstrs.len
  refine ⟨⟨hw, hextra.wf, hlevels.1, hwide.1, hnats.wf, hstrs.wf, hfree ▸ hwf.free_bounds,
      by omega, by omega, by omega, by omega, hlevels.2.2, hwide.2.2⟩,
    ⟨hx, hextra.ext, hlevels.2.1, hwide.2.1, hnats.ext, hstrs.ext⟩, ?_,
    by simp only [termLen]; omega⟩
  obtain ⟨old, hold, hsame⟩ := hdec
  refine ⟨old, ?_, hsame⟩
  rw [termCell_eq, hval, hc]
  exact hold

private theorem testBit_two_pow_31 (i : Nat) : Nat.testBit (2 ^ 31) i = decide (i = 31) := by
  rw [Nat.testBit_two_pow]
  by_cases h : i = 31 <;> simp [h, eq_comm]

/-- A word below `WIDE_BIT` has the wide bit clear. -/
theorem and_wide_zero {b : U32} (h : b.val < 2 ^ 31) : (b &&& 0x80000000#u32) = 0#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  change b.val &&& 2 ^ 31 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_two_pow_31, Nat.zero_testBit]
  by_cases hi : i = 31
  · subst hi; simp [Nat.testBit_eq_false_of_lt h]
  · simp [hi]

/-- `WIDE_BIT | l` for `l` below `WIDE_BIT` has the wide bit set and keeps `l` in the low bits. -/
theorem wide_or_low {l : U32} (h : l.val < 2 ^ 31) :
    ((0x80000000#u32 ||| l) &&& 0x80000000#u32) ≠ 0#u32 ∧
      ((0x80000000#u32 ||| l) &&& 0x7fffffff#u32) = l := by
  constructor
  · intro hz
    have := congrArg UScalar.val hz
    rw [UScalar.val_and, UScalar.val_or] at this
    change ((2 ^ 31 ||| l.val) &&& 2 ^ 31) = 0 at this
    have hb := congrArg (fun n => Nat.testBit n 31) this
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hb
    have h31 : Nat.testBit 2147483648 31 = true := by decide
    simp [h31] at hb
  · apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_or]
    change (2 ^ 31 ||| l.val) &&& (2 ^ 31 - 1) = l.val
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_or, testBit_two_pow_31, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 31
    · simp [hi, show i ≠ 31 by omega]
    · have : l.val.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, this]

/-- A pooled `Const` cell reads its universe arguments from the length-prefixed run at
`level_args[b - 1]`. -/
theorem constLevels_pooled {S : scope_backend.Storage} {p : scope_backend.PackedNode} {l : List U32}
    {n : U32} (hb : p.b.val < 2 ^ 31) (hb0 : 0 < p.b.val)
    (hlen : arenaCell S.level_args (p.b.val - 1) = some n) (hn : n.val = l.length)
    (hcells : ∀ j < l.length, arenaCell S.level_args (p.b.val - 1 + 1 + j) = l[j]?) :
    constLevels S p = some l := by
  unfold constLevels
  have hne : p.b ≠ 0#u32 := fun h0 => by rw [h0] at hb0; simp at hb0
  rw [ite_eq_right hne, ite_eq_right (by rw [and_wide_zero hb]; simp)]
  simp only [hlen, Option.bind_eq_bind, Option.bind_some, hn]
  have : ∀ m (hm : m ≤ l.length), (List.range' (l.length - m) m).mapM
      (fun j => arenaCell S.level_args (p.b.val - 1 + 1 + j)) = some (l.drop (l.length - m)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hj : l.length - (m + 1) < l.length := by omega
      rw [List.range'_succ, List.mapM_cons, hcells _ hj, show l.length - (m + 1) + 1 = l.length - m by omega,
        ih (by omega)]
      simp only [List.getElem?_eq_getElem hj, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      conv_rhs => rw [List.drop_eq_getElem_cons hj]
      rw [show l.length - (m + 1) + 1 = l.length - m by omega]
  have h := this l.length (le_refl _)
  simp only [Nat.sub_self, List.drop_zero] at h
  rw [List.range_eq_range']
  exact h

/-- The term-arena facts depend only on the seven arenas. -/
theorem arenas_transfer {sc S S' : scope_backend.Storage} {node : expr_ast.Node} {i : U32}
    (hp : S'.packed = S.packed) (he : S'.extra = S.extra) (hl : S'.level_args = S.level_args)
    (hw : S'.wide_masks = S.wide_masks) (hn : S'.nats = S.nats) (hs : S'.strs = S.strs)
    (hf : S'.free_bounds = S.free_bounds)
    (h : TermStoreWF S ∧ TermArenasExtend sc S ∧ Found S node i ∧ termLen S = termLen sc + 1) :
    TermStoreWF S' ∧ TermArenasExtend sc S' ∧ Found S' node i ∧ termLen S' = termLen sc + 1 := by
  obtain ⟨hwf, hx, ⟨old, hold, hsame⟩, hlen⟩ := h
  have hpt : packedTerm S' = packedTerm S := by
    funext p; unfold packedTerm constLevels; simp only [he, hl, hn, hs]
  have hcell : ∀ k, termCell S' k = termCell S k := by
    intro k; rw [termCell_eq, termCell_eq, hp, hpt]
  refine ⟨?_, ?_, ⟨old, (hcell _).trans hold, hsame⟩, by simp only [termLen, hp]; exact hlen⟩
  · obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6⟩ := hwf
    exact ⟨hp ▸ a, he ▸ b, hl ▸ c, hw ▸ d, hn ▸ e, hs ▸ f, hf ▸ g, hp ▸ h1, hp ▸ he ▸ h2,
      hp ▸ hn ▸ h3, hp ▸ hs ▸ h4, hl ▸ h5, hw ▸ h6⟩
  · obtain ⟨a, b, c, d, e, f⟩ := hx
    exact ⟨hp ▸ a, he ▸ b, hl ▸ c, hw ▸ d, hn ▸ e, hs ▸ f⟩

theorem usize_checked_add_some {x y z : Usize} (h : Usize.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have := Usize.checked_add_bv_spec x y
  rw [h] at this
  exact this.2.1

theorem slice_index_usize_val {α : Type} {sl : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize sl i = ok x) : sl.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

/-- Each arena a `TermStoreWF` store counts fits in a machine word. -/
theorem storeArenaBounded {sc : scope_backend.Storage} (hwf : TermStoreWF sc) :
    arenaLen sc.packed ≤ Usize.max ∧ arenaLen sc.extra ≤ Usize.max ∧
    arenaLen sc.level_args ≤ Usize.max ∧ arenaLen sc.wide_masks ≤ Usize.max ∧
    arenaLen sc.nats ≤ Usize.max ∧ arenaLen sc.strs ≤ Usize.max :=
  ⟨hwf.packed.bounded, hwf.extra.bounded, hwf.level_args.bounded, hwf.wide_masks.bounded,
    hwf.nats.bounded, hwf.strs.bounded⟩

open Lean Elab Tactic Meta in
/-- For each recorded step of an unwound store write, add the arithmetic it fixes: an arena length
read off `TermStoreWF`, the `next_index` and `try_from` results, and the value of a `u32`
comparison. -/
elab "gather_store_facts " hwf:ident : tactic => withMainContext do
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    let hs ← Term.exprToSyntax (mkFVar ld.fvarId)
    if let some (_, lhs, _) := ty.eq? then
      let some f := lhs.consumeMData.getAppFn.constName? | continue
      if f == ``Kernel.verified_arena.Arena.len then
        let bw ← `(storeArenaBounded $hwf)
        for b in [← `(($bw).1), ← `(($bw).2.1), ← `(($bw).2.2.1), ← `(($bw).2.2.2.1),
            ← `(($bw).2.2.2.2.1), ← `(($bw).2.2.2.2.2)] do
          evalTactic (← `(tactic| try have := Leap.Refinement.Terms.arena_len_of_bounded $b $hs))
      else if f == ``Kernel.scope_backend.next_index then
        evalTactic (← `(tactic| try have := next_index_some $hs))
      else if f == ``core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from then
        evalTactic (← `(tactic| try have := try_from_ok $hs))
      else if f == ``Kernel.scope_backend.WIDE_BIT then
        evalTactic (← `(tactic| try have := Result.ok_injective (wide_bit_eq.symm.trans $hs)))
      else if f == ``Aeneas.Std.lift then
        evalTactic (← `(tactic| try have := Result.ok_injective $hs))

theorem ite_ok {α : Type} {c : Prop} [Decidable c] {x y : Result α} {r : α}
    (h : (if c then x else y) = ok r) : (c ∧ x = ok r) ∨ (¬ c ∧ y = ok r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rwa [ite_eq_left hc] at h⟩
  · exact .inr ⟨hc, by rwa [ite_eq_right hc] at h⟩

theorem bind_ite_ok {α β : Type} {c : Prop} [Decidable c] {x y : Result α} {f : α → Result β} {r : β}
    (h : Aeneas.Std.bind (if c then x else y) f = ok r) :
    (c ∧ Aeneas.Std.bind x f = ok r) ∨ (¬ c ∧ Aeneas.Std.bind y f = ok r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rwa [ite_eq_left hc] at h⟩
  · exact .inr ⟨hc, by rwa [ite_eq_right hc] at h⟩

open Lean Elab Tactic Meta in
/-- Split `h : (if c then x else y) = ok r` or `h : (do let v ← if c then x else y; f v) = ok r` by
`c`, keeping the branch equation in `h`. -/
elab "ite_step " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  let some (_, lhs, _) := ty.eq? | throwError "ite_step: not an equation"
  let lhs := lhs.consumeMData
  if lhs.isAppOf ``ite then
    evalTactic (← `(tactic| rcases ite_ok $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩))
  else if (lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind) &&
      ((lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData.isAppOf ``ite ||
        (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData.isAppOf ``dite) then
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    let xty ← whnfR (← inferType x)
    let carries := (xty.find? fun e => e.isConstOf ``Kernel.scope_backend.Storage || e.isConstOf ``Sum).isSome
    if carries && x.isAppOf ``ite then
      evalTactic (← `(tactic| rcases bind_ite_ok $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩))
    else if carries then
      throwError "ite_step: dependent branch"
    else
      let v := mkIdent (← mkFreshUserName `v)
      let hv := mkIdent (← mkFreshUserName `hv)
      evalTactic (← `(tactic| obtain ⟨$v, $hv, $h:ident⟩ := bind_eq_ok $h:ident))
  else throwError "ite_step: no branch"

/-- `unwind`, splitting each `if` by its condition instead of by `split`. -/
macro "wind " h:ident : tactic => `(tactic| repeat' (first | ite_step $h:ident | unwind_step $h:ident))

/-- A write that returns a handle commits a packed cell reading a node `NodeSame` to `node`; any
other return leaves the store alone. -/
def PushResult (sc : scope_backend.Storage) (node : expr_ast.Node) :
    Option (Option U32) × scope_backend.Storage → Prop
  | (some (some i), s') => TermStoreWF s' ∧ TermArenasExtend sc s' ∧ Found s' node i ∧
      termLen s' = termLen sc + 1 ∧ i.val = termLen sc ∧ KeepsCaches sc s'
  | (_, s') => s' = sc

theorem u32_wide_sub_one : U32.wrapping_sub 2147483648#u32 1#u32 = 2147483647#u32 := by rfl

theorem u32_wide_low_val : (2147483647#u32 : U32).val = 2147483647 := rfl

/-- `commit_packed` stated with the returned handle's position, in the shape a returning path
proves. -/
theorem commit_packed' {sc S : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {node : expr_ast.Node} {val : U32}
    (hwf : TermStoreWF sc) (hval : val.val = arenaLen sc.packed) (hroom : arenaLen sc.packed < U32.max)
    (hpush : verified_arena.Arena.push sc.packed pn = ok S.packed)
    (hextra : SideStep sc.extra S.extra) (hnats : SideStep sc.nats S.nats)
    (hstrs : SideStep sc.strs S.strs)
    (hlevels : ArenaWF S.level_args ∧ ArenaExtends sc.level_args S.level_args ∧
      arenaLen S.level_args < 2 ^ 31)
    (hwide : ArenaWF S.wide_masks ∧ ArenaExtends sc.wide_masks S.wide_masks ∧
      arenaLen S.wide_masks < 2 ^ 31)
    (hfree : S.free_bounds = sc.free_bounds)
    (hdec : ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    TermStoreWF S ∧ TermArenasExtend sc S ∧ Found S node val ∧ termLen S = termLen sc + 1 ∧
      val.val = termLen sc := by
  have hk := commit_packed hwf hval hroom hpush hextra hnats hstrs hlevels hwide hfree hdec
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, by simp only [termLen]; exact hval⟩

/-- A committing path that records a free bound afterwards: `record_free_bound` leaves the arenas. -/
theorem commit_packed_rec {sc S S1 S' : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {node : expr_ast.Node} {val idx free : U32}
    (hrec : scope_backend.Storage.record_free_bound S idx free = ok S1)
    (hS : S'.packed = S1.packed ∧ S'.extra = S1.extra ∧ S'.level_args = S1.level_args ∧
      S'.wide_masks = S1.wide_masks ∧ S'.nats = S1.nats ∧ S'.strs = S1.strs ∧
      S'.free_bounds = S1.free_bounds)
    (hwf : TermStoreWF sc) (hval : val.val = arenaLen sc.packed) (hroom : arenaLen sc.packed < U32.max)
    (hpush : verified_arena.Arena.push sc.packed pn = ok S.packed)
    (hextra : SideStep sc.extra S.extra) (hnats : SideStep sc.nats S.nats)
    (hstrs : SideStep sc.strs S.strs)
    (hlevels : ArenaWF S.level_args ∧ ArenaExtends sc.level_args S.level_args ∧
      arenaLen S.level_args < 2 ^ 31)
    (hwide : ArenaWF S.wide_masks ∧ ArenaExtends sc.wide_masks S.wide_masks ∧
      arenaLen S.wide_masks < 2 ^ 31)
    (hfree : S.free_bounds = sc.free_bounds)
    (hdec : ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    TermStoreWF S' ∧ TermArenasExtend sc S' ∧ Found S' node val ∧ termLen S' = termLen sc + 1 ∧
      val.val = termLen sc := by
  obtain ⟨hp, he, hl, hw, hn, hs, hf⟩ := record_free_bound_arenas hrec
  obtain ⟨hp', he', hl', hw', hn', hs', hf'⟩ := hS
  have hk := arenas_transfer (hp'.trans hp) (he'.trans he) (hl'.trans hl) (hw'.trans hw) (hn'.trans hn)
    (hs'.trans hs) (hf'.trans hf)
    (commit_packed hwf hval hroom hpush hextra hnats hstrs hlevels hwide hfree hdec)
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, by simp only [termLen]; exact hval⟩

/-- Close a committing path whose goal is the commit shape: gather the step arithmetic, then commit
the packed cell (directly, or followed by `record_free_bound`). -/
macro "commit_close " hwf:ident dec:tacticSeq : tactic => `(tactic| (
     gather_store_facts $hwf
     have hx := ($hwf).extraLe; have hn := ($hwf).natsLe; have hs := ($hwf).strsLe
     have hu := u32_max_le_usize_max
     have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
     first
     | exact commit_packed' $hwf (by omega) (by omega) (by assumption)
          (by first | exact .same ($hwf).extra | exact (SideStep.push ($hwf).extra (by omega) (by assumption)).1)
          (by first | exact .same ($hwf).nats | exact (SideStep.push ($hwf).nats (by omega) (by assumption)).1)
          (by first | exact .same ($hwf).strs | exact (SideStep.push ($hwf).strs (by omega) (by assumption)).1)
          (by exact ⟨($hwf).level_args, .refl _, ($hwf).levelArgsBound⟩)
          (by first
            | exact ⟨($hwf).wide_masks, .refl _, ($hwf).wideMasksBound⟩
            | (subst_vars
               simp only [u32_wide_sub_one, u32_wide_low_val, ge_iff_le, UScalar.le_equiv, not_le] at *
               obtain ⟨st, -, hl⟩ := SideStep.push ($hwf).wide_masks (by omega) (by assumption)
               exact ⟨st.wf, st.ext, by simp at *; omega⟩))
          (by rfl) (by $dec)
     | exact commit_packed_rec (by assumption) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) $hwf (by omega) (by omega) (by assumption)
          (by first | exact .same ($hwf).extra | exact (SideStep.push ($hwf).extra (by omega) (by assumption)).1)
          (by first | exact .same ($hwf).nats | exact (SideStep.push ($hwf).nats (by omega) (by assumption)).1)
          (by first | exact .same ($hwf).strs | exact (SideStep.push ($hwf).strs (by omega) (by assumption)).1)
          (by exact ⟨($hwf).level_args, .refl _, ($hwf).levelArgsBound⟩)
          (by first
            | exact ⟨($hwf).wide_masks, .refl _, ($hwf).wideMasksBound⟩
            | (subst_vars
               simp only [u32_wide_sub_one, u32_wide_low_val, ge_iff_le, UScalar.le_equiv, not_le] at *
               obtain ⟨st, -, hl⟩ := SideStep.push ($hwf).wide_masks (by omega) (by assumption)
               exact ⟨st.wf, st.ext, by simp at *; omega⟩))
          (by rfl) (by $dec)))

/-- A committing inline write that pushes only its packed cell. -/
theorem inline_commit_direct {sc : scope_backend.Storage} {node : expr_ast.Node} {len : Usize}
    {index : U32} {pn : scope_backend.PackedNode} {a1}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hpush : verified_arena.Arena.push sc.packed pn = ok a1)
    (hdec : ∃ old, packedTerm { sc with packed := a1 } pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), { sc with packed := a1 }) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  exact and_keep (commit_packed' (S := { sc with packed := a1 }) hwf hval hroom hpush (.same hwf.extra)
    (.same hwf.nats) (.same hwf.strs) ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩
    ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩ rfl hdec) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A committing inline write that pushes its packed cell and then records a free bound. -/
theorem inline_commit_rec {sc s1 : scope_backend.Storage} {node : expr_ast.Node} {len : Usize}
    {index free : U32} {pn : scope_backend.PackedNode} {a1}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hpush : verified_arena.Arena.push sc.packed pn = ok a1)
    (hrec : scope_backend.Storage.record_free_bound { sc with packed := a1 } index free = ok s1)
    (hdec : ∃ old, packedTerm { sc with packed := a1 } pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), s1) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  exact and_keep (commit_packed_rec (S := { sc with packed := a1 }) hrec ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hwf hval hroom hpush (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
    ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩ rfl hdec)
    (keeps_rec hrec ⟨rfl, rfl, rfl, rfl, rfl⟩ (.refl _))

/-- A wide mask pushed at an index below the wide bit keeps the wide-mask arena below it. -/
theorem wide_push_ok {sc : scope_backend.Storage} {n : Usize} {w i12 i13 : U32} {m : U64} {a1}
    (hwf : TermStoreWF sc) (hlw : verified_arena.Arena.len sc.wide_masks = ok n)
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok w))
    (hsub : lift (U32.wrapping_sub i12 1#u32) = ok i13) (hwb : scope_backend.WIDE_BIT = ok i12)
    (hlt : ¬ w ≥ i13) (hpush : verified_arena.Arena.push sc.wide_masks m = ok a1) :
    ArenaWF a1 ∧ ArenaExtends sc.wide_masks a1 ∧ arenaLen a1 < 2 ^ 31 := by
  cases Result.ok_injective (wide_bit_eq.symm.trans hwb)
  cases Result.ok_injective hsub
  have hnv := arena_len_of_bounded hwf.wide_masks.bounded hlw
  obtain ⟨hwv, -⟩ := try_from_ok hr
  have hlt' : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ w.val := hlt
  rw [u32_wide_sub_one, u32_wide_low_val] at hlt'
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  obtain ⟨st, -, hl⟩ := SideStep.push hwf.wide_masks (by have := u32_max_le_usize_max; omega) hpush
  exact ⟨st.wf, st.ext, by omega⟩

/-- A committing inline write that pushes a new wide mask and its packed cell. -/
theorem inline_commit_wide {sc : scope_backend.Storage} {node : expr_ast.Node} {len : Usize}
    {index : U32} {pn : scope_backend.PackedNode} {a1 a2}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hwide : ArenaWF a1 ∧ ArenaExtends sc.wide_masks a1 ∧ arenaLen a1 < 2 ^ 31)
    (hpush : verified_arena.Arena.push sc.packed pn = ok a2)
    (hdec : ∃ old, packedTerm { sc with packed := a2, wide_masks := a1 } pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), { sc with packed := a2, wide_masks := a1 }) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  exact and_keep (commit_packed' (S := { sc with packed := a2, wide_masks := a1 }) hwf hval hroom hpush
    (.same hwf.extra) (.same hwf.nats) (.same hwf.strs) ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩
    hwide rfl hdec) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A committing inline write that pushes a new wide mask and its packed cell, then records a free
bound. -/
theorem inline_commit_wide_rec {sc s1 : scope_backend.Storage} {node : expr_ast.Node} {len : Usize}
    {index free : U32} {pn : scope_backend.PackedNode} {a1 a2}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hwide : ArenaWF a1 ∧ ArenaExtends sc.wide_masks a1 ∧ arenaLen a1 < 2 ^ 31)
    (hpush : verified_arena.Arena.push sc.packed pn = ok a2)
    (hrec : scope_backend.Storage.record_free_bound { sc with packed := a2, wide_masks := a1 } index free = ok s1)
    (hdec : ∃ old, packedTerm { sc with packed := a2, wide_masks := a1 } pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), s1) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  exact and_keep (commit_packed_rec (S := { sc with packed := a2, wide_masks := a1 }) hrec
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hwf hval hroom hpush (.same hwf.extra) (.same hwf.nats)
    (.same hwf.strs) ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ hwide rfl hdec)
    (keeps_rec hrec ⟨rfl, rfl, rfl, rfl, rfl⟩ (.refl _))

/-- A committing inline write that pushes one pair to `extra` and then its packed cell. -/
theorem inline_commit_extra {sc : scope_backend.Storage} {node : expr_ast.Node} {len n : Usize}
    {index xi : U32} {pair : Array U32 2#usize} {pn : scope_backend.PackedNode} {a a1}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hlx : verified_arena.Arena.len sc.extra = ok n)
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok xi))
    (hpx : verified_arena.Arena.push sc.extra pair = ok a)
    (hpush : verified_arena.Arena.push sc.packed pn = ok a1)
    (hdec : ∀ S : scope_backend.Storage, arenaCell S.extra xi.val = some pair →
      ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), { sc with packed := a1, extra := a }) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  have hnv := arena_len_of_bounded hwf.extra.bounded hlx
  obtain ⟨hxi, -⟩ := try_from_ok hr
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hb : arenaLen sc.extra < Usize.max := by have := hwf.extraLe; omega
  obtain ⟨st, hc, -⟩ := SideStep.push hwf.extra hb hpx
  exact and_keep (commit_packed' (S := { sc with packed := a1, extra := a }) hwf hval hroom hpush st
    (.same hwf.nats) (.same hwf.strs) ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩
    ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩ rfl (hdec _ (by rw [hxi, hnv]; exact hc)))
    ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A committing inline write that pushes one pair to `extra` and its packed cell, then records a free
bound. -/
theorem inline_commit_extra_rec {sc s1 : scope_backend.Storage} {node : expr_ast.Node} {len n : Usize}
    {index xi free : U32} {pair : Array U32 2#usize} {pn : scope_backend.PackedNode} {a a1}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hlx : verified_arena.Arena.len sc.extra = ok n)
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok xi))
    (hpx : verified_arena.Arena.push sc.extra pair = ok a)
    (hpush : verified_arena.Arena.push sc.packed pn = ok a1)
    (hrec : scope_backend.Storage.record_free_bound { sc with packed := a1, extra := a } index free = ok s1)
    (hdec : ∀ S : scope_backend.Storage, arenaCell S.extra xi.val = some pair →
      ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), s1) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  have hnv := arena_len_of_bounded hwf.extra.bounded hlx
  obtain ⟨hxi, -⟩ := try_from_ok hr
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hb : arenaLen sc.extra < Usize.max := by have := hwf.extraLe; omega
  obtain ⟨st, hc, -⟩ := SideStep.push hwf.extra hb hpx
  exact and_keep (commit_packed_rec (S := { sc with packed := a1, extra := a }) hrec
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hwf hval hroom hpush st (.same hwf.nats) (.same hwf.strs)
    ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩ rfl
    (hdec _ (by rw [hxi, hnv]; exact hc)))
    (keeps_rec hrec ⟨rfl, rfl, rfl, rfl, rfl⟩ (.refl _))

/-- A committing inline write that pushes a numeral and then its packed cell. -/
theorem inline_commit_nats {sc : scope_backend.Storage} {node : expr_ast.Node} {len n : Usize}
    {index xi : U32} {v : alloc.sync.Arc num_bigint.biguint.BigUint} {pn : scope_backend.PackedNode} {a a1}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hlx : verified_arena.Arena.len sc.nats = ok n)
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok xi))
    (hpx : verified_arena.Arena.push sc.nats v = ok a)
    (hpush : verified_arena.Arena.push sc.packed pn = ok a1)
    (hdec : ∀ S : scope_backend.Storage, arenaCell S.nats xi.val = some v →
      ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), { sc with packed := a1, nats := a }) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  have hnv := arena_len_of_bounded hwf.nats.bounded hlx
  obtain ⟨hxi, -⟩ := try_from_ok hr
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hb : arenaLen sc.nats < Usize.max := by have := hwf.natsLe; omega
  obtain ⟨st, hc, -⟩ := SideStep.push hwf.nats hb hpx
  exact and_keep (commit_packed' (S := { sc with packed := a1, nats := a }) hwf hval hroom hpush
    (.same hwf.extra) st (.same hwf.strs) ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩
    ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩ rfl (hdec _ (by rw [hxi, hnv]; exact hc)))
    ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A committing inline write that pushes a string and then its packed cell. -/
theorem inline_commit_strs {sc : scope_backend.Storage} {node : expr_ast.Node} {len n : Usize}
    {index xi : U32} {v : alloc.sync.Arc String} {pn : scope_backend.PackedNode} {a a1}
    (hwf : TermStoreWF sc) (hlen : verified_arena.Arena.len sc.packed = ok len)
    (hidx : scope_backend.next_index len = ok (some index))
    (hlx : verified_arena.Arena.len sc.strs = ok n)
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok xi))
    (hpx : verified_arena.Arena.push sc.strs v = ok a)
    (hpush : verified_arena.Arena.push sc.packed pn = ok a1)
    (hdec : ∀ S : scope_backend.Storage, arenaCell S.strs xi.val = some v →
      ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    PushResult sc node (some (some index), { sc with packed := a1, strs := a }) := by
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨hval, -, hroom⟩ := next_index_some hidx
  rw [hlenv] at hval hroom
  have hnv := arena_len_of_bounded hwf.strs.bounded hlx
  obtain ⟨hxi, -⟩ := try_from_ok hr
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hb : arenaLen sc.strs < Usize.max := by have := hwf.strsLe; omega
  obtain ⟨st, hc, -⟩ := SideStep.push hwf.strs hb hpx
  exact and_keep (commit_packed' (S := { sc with packed := a1, strs := a }) hwf hval hroom hpush
    (.same hwf.extra) (.same hwf.nats) st ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩
    ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩ rfl (hdec _ (by rw [hxi, hnv]; exact hc)))
    ⟨rfl, rfl, rfl, rfl, rfl⟩

-- `push_binary_inline` split at its planning step (`binPlan`), the mask it combines from wide children
-- (`binMask`), the commit of a new wide mask there (`binWide`), and the commit after the plan (`binCommit`).
#decompose Kernel.scope_backend.Storage.push_binary_inline push_binary_inline_split
  letAt 7 (branch 1 (branch 0 (branch 0 (letAt 0 (branch 1 (branch 1 (afterLets (branch 1 (branch 1
    (afterLets (branch 0 (afterLets (branch 0 full))))))))))))) => binWide
  letAt 7 (branch 1 (branch 0 (branch 0 (letAt 0 (branch 1 (branch 1 full)))))) => binMask
  letAt 7 (full) => binPlan
  letAt 8 (branch 0 full) => binCommit

/-- A returning path of an inline write: it declined and left the store alone, or committed its packed
cell (and then recorded a free bound) decoding to `node`. -/
macro "narrow_close " hwf:ident hk:ident : tactic => `(tactic| first
  | rfl
  | exact inline_commit_direct $hwf ‹_› ‹_› ‹_› ⟨_, $hk _ _ _ _, NodeSame.refl _⟩
  | exact inline_commit_rec $hwf ‹_› ‹_› ‹_› ‹_› ⟨_, $hk _ _ _ _, NodeSame.refl _⟩)

/-- A returning path of an inline write with a new wide mask: it declined and left the store alone, or
pushed the mask and committed its packed cell (and then recorded a free bound) decoding to `node`. -/
macro "wide_close " hwf:ident hk:ident : tactic => `(tactic| first
  | rfl
  | exact inline_commit_wide $hwf ‹_› ‹_› (wide_push_ok $hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) ‹_›
      ⟨_, $hk _ _ _ _, NodeSame.refl _⟩
  | exact inline_commit_wide_rec $hwf ‹_› ‹_› (wide_push_ok $hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) ‹_› ‹_›
      ⟨_, $hk _ _ _ _, NodeSame.refl _⟩)

/-- The commit of a new wide mask inside `push_binary_inline`'s planning step. -/
theorem binWide_spec {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {combined : U64} {node : expr_ast.Node}
    {p : Option (Option U32) × scope_backend.Storage} (hwf : TermStoreWF sc)
    (hk : ∀ S u flags rng, packedTerm S ⟨a, b, u, kind, flags, rng⟩ = some node)
    (h : binWide sc kind binder a b pa pb combined = ok (.inr p)) : PushResult sc node p := by
  unfold binWide at h
  unwind h <;> (cases Result.ok_injective h; wide_close hwf hk)

/-- The mask combined from wide children in `push_binary_inline`'s plan: a returning combination
declined or committed through `binWide`. -/
theorem binMask_spec {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {node : expr_ast.Node}
    {p : Option (Option U32) × scope_backend.Storage} (hwf : TermStoreWF sc)
    (hk : ∀ S u flags rng, packedTerm S ⟨a, b, u, kind, flags, rng⟩ = some node)
    (h : binMask sc kind binder a b pa pb = ok (.inr p)) : PushResult sc node p := by
  unfold binMask at h
  unwind h
  all_goals first
    | exact binWide_spec hwf hk h
    | cases Result.ok_injective h

/-- The planning step of `push_binary_inline`: a returning plan declined or committed through
`binMask`. -/
theorem binPlan_spec {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {i4 : U32} {node : expr_ast.Node}
    {p : Option (Option U32) × scope_backend.Storage} (hwf : TermStoreWF sc)
    (hk : ∀ S u flags rng, packedTerm S ⟨a, b, u, kind, flags, rng⟩ = some node)
    (h : binPlan sc kind binder a b pa pb i4 = ok (.inr p)) : PushResult sc node p := by
  unfold binPlan at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | rfl | exact binMask_spec hwf hk ‹_›

/-- The commit after `push_binary_inline`'s planning step. -/
theorem binCommit_spec {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {t : scope_backend.PackedNode × scope_backend.PackedNode × U32} {node : expr_ast.Node}
    {r : Option (Option U32) × scope_backend.Storage} (hwf : TermStoreWF sc)
    (hk : ∀ S u flags rng, packedTerm S ⟨a, b, u, kind, flags, rng⟩ = some node)
    (h : binCommit sc kind binder a b t = ok r) : PushResult sc node r := by
  unfold binCommit at h
  unwind h <;> (cases Result.ok_injective h; narrow_close hwf hk)

/-- `push_binary_inline` (`scope_backend.rs`): an `App`/`Lam`/`Pi` cell written inline reads the
node its kind, `a` and `b` describe. -/
theorem push_binary_inline_spec {sc : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {node : expr_ast.Node} {r : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc)
    (hk : ∀ S u flags rng, packedTerm S ⟨a, b, u, kind, flags, rng⟩ = some node)
    (h : scope_backend.Storage.push_binary_inline sc kind binder a b = ok r) : PushResult sc node r := by
  rw [push_binary_inline_split] at h
  peel h as ⟨pa, hpa⟩
  peel h as ⟨pb, hpb⟩
  simp only [bind_ok, wide_bit_eq] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with t | p
  · exact binCommit_spec hwf hk h
  · cases Result.ok_injective h
    exact binPlan_spec hwf hk hst

private theorem binWide_some {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {combined : U64} {out : scope_backend.Storage}
    (h : binWide sc kind binder a b pa pb combined = ok (.inr (none, out))) : False := by
  unfold binWide at h
  unwind h
  all_goals cases Result.ok_injective h

private theorem binMask_some {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {out : scope_backend.Storage}
    (h : binMask sc kind binder a b pa pb = ok (.inr (none, out))) : False := by
  unfold binMask at h
  unwind h
  all_goals first | exact binWide_some h | cases Result.ok_injective h

private theorem binPlan_none {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {u : U32} {out : scope_backend.Storage}
    (h : binPlan sc kind binder a b pa pb u = ok (.inr (none, out))) : out = sc := by
  unfold binPlan at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first | rfl | exact (binMask_some ‹_›).elim

private theorem binCommit_none {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {t : scope_backend.PackedNode × scope_backend.PackedNode × U32} {out : scope_backend.Storage}
    (h : binCommit sc kind binder a b t = ok (none, out)) : False := by
  obtain ⟨pa, pb, u⟩ := t
  unfold binCommit at h
  unwind h
  all_goals cases Result.ok_injective h

/-- A binary inline push that returns no handle at all leaves the store unchanged. -/
theorem push_binary_inline_none {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {out : scope_backend.Storage}
    (h : scope_backend.Storage.push_binary_inline s kind binder a b = ok (none, out)) : out = s := by
  rw [push_binary_inline_split] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨plan, planEq, h⟩ := bind_eq_ok h
  rcases plan with t | p
  · exact (binCommit_none h).elim
  · cases Result.ok_injective h
    exact binPlan_none planEq


theorem let_dec {S : scope_backend.Storage} {t v body b u : U32} {flags : U8} {rng : U16}
    {h2 : ([v, body] : List U32).length = (2#usize : Usize).val}
    (hx : arenaCell S.extra b.val = some (Array.make 2#usize [v, body] h2)) :
    ∃ old, packedTerm S ⟨t, b, u, .Let, flags, rng⟩ = some old ∧ NodeSame old (.Let t v body) :=
  ⟨_, by simp only [packedTerm, hx, Option.bind_eq_bind, Option.bind_some]; rfl, NodeSame.refl _⟩

theorem proj_dec {S : scope_backend.Storage} {n k s b u : U32} {flags : U8} {rng : U16}
    {h2 : ([n, k] : List U32).length = (2#usize : Usize).val}
    (hx : arenaCell S.extra b.val = some (Array.make 2#usize [n, k] h2)) :
    ∃ old, packedTerm S ⟨s, b, u, .Proj, flags, rng⟩ = some old ∧ NodeSame old (.Proj n k s) :=
  ⟨_, by simp only [packedTerm, hx, Option.bind_eq_bind, Option.bind_some]; rfl, NodeSame.refl _⟩

theorem nat_dec {S : scope_backend.Storage} {v : alloc.sync.Arc num_bigint.biguint.BigUint}
    {a b u : U32} {flags : U8} {rng : U16} (hx : arenaCell S.nats a.val = some v) :
    ∃ old, packedTerm S ⟨a, b, u, .Nat, flags, rng⟩ = some old ∧ NodeSame old (.Nat v) :=
  ⟨_, by unfold packedTerm; dsimp only; rw [hx]; rfl, NodeSame.refl _⟩

theorem str_dec {S : scope_backend.Storage} {v : alloc.sync.Arc String}
    {a b u : U32} {flags : U8} {rng : U16} (hx : arenaCell S.strs a.val = some v) :
    ∃ old, packedTerm S ⟨a, b, u, .Str, flags, rng⟩ = some old ∧ NodeSame old (.Str v) :=
  ⟨_, by unfold packedTerm; dsimp only; rw [hx]; rfl, NodeSame.refl _⟩

theorem const_empty_dec {S : scope_backend.Storage} {n u : U32} {flags : U8} {rng : U16}
    {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (hsl : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl)
    (he : core.slice.Slice.is_empty sl = ok true) :
    ∃ old, packedTerm S ⟨n, 0#u32, u, .Const, flags, rng⟩ = some old ∧ NodeSame old (.Const n us) := by
  have hslv := as_slice_val hsl
  simp only [core.slice.Slice.is_empty] at he
  have hz : sl.length = 0 := by simpa using Result.ok_injective he
  have hnil : UniverseArgs.toList us = [] := by
    rw [← hslv]; exact List.eq_nil_of_length_eq_zero (by simpa using hz)
  exact ⟨_, by simp only [packedTerm, constLevels, universeArgsOfList, ↓reduceIte]; rfl,
    by simp only [NodeSame, true_and]; rw [hnil]; rfl⟩

theorem const_single_dec {S : scope_backend.Storage} {n u l1 l2 : U32} {flags : U8} {rng : U16}
    {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (hsl : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl) (hone : sl.len = 1#usize)
    (hlt : l1 < 2147483648#u32) (hl1 : Slice.index_usize sl 0#usize = ok l1)
    (hl2 : Slice.index_usize sl 0#usize = ok l2) :
    ∃ old, packedTerm S ⟨n, 2147483648#u32 ||| l2, u, .Const, flags, rng⟩ = some old ∧
      NodeSame old (.Const n us) := by
  have hslv := as_slice_val hsl
  have h0 := slice_index_usize_val hl1
  have h2 := slice_index_usize_val hl2
  rw [h0] at h2
  cases h2
  have hsl1 : sl.val = [l1] := by
    have hlen1 : sl.val.length = 1 := by
      have := congrArg UScalar.val hone; simpa [Slice.len] using this
    match hv : sl.val, hlen1 with
    | [x], _ => rw [hv] at h0; simp at h0; rw [h0]
  have hlt' : l1.val < 2 ^ 31 := by
    have : l1 < 2147483648#u32 := hlt
    scalar_tac
  obtain ⟨hwide, hlow⟩ := wide_or_low hlt'
  have h1 : [l1].length ≤ Usize.max := by simp only [List.length_singleton]; scalar_tac
  refine ⟨.Const n (some ⟨Slice.from [l1] h1⟩), ?_, ?_⟩
  · simp only [packedTerm, constLevels]
    rw [ite_eq_right (by intro h0; apply hwide; rw [h0]; rfl), ite_eq_left hwide, hlow]
    simp only [universeArgsOfList, Option.bind_eq_bind, Option.bind_some, List.cons_ne_nil,
      ↓reduceIte, List.length_singleton]
    rw [dite_eq_left (show 1 ≤ Usize.max from h1)]
    rfl
  · simp only [NodeSame, true_and]
    rw [← hslv, hsl1]; rfl

/-- The cell a side arena gained at its old end, read at a handle equal to that end. -/
macro "side_cell " wf:term : tactic => `(tactic| (
  have hc := (arena_push_wf $wf (by omega) (by assumption)).2.2.2.1
  convert hc using 2
  all_goals first | rfl | omega | (subst_vars; rfl) | simp_all [alloc.sync.Arc.clone]))

/-- The decode facts of the cells `try_push_inline` writes with side payloads. -/
macro "inline_dec " hwf:ident : tactic => `(tactic| first
  | exact ⟨_, rfl, NodeSame.refl _⟩
  | (subst_vars; exact const_empty_dec (by assumption) (by assumption))
  | (subst_vars; exact const_single_dec (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
  | (apply let_dec; side_cell ($hwf).extra)
  | (apply proj_dec; side_cell ($hwf).extra)
  | (apply nat_dec; side_cell ($hwf).nats)
  | (apply str_dec; side_cell ($hwf).strs))

-- `try_push_inline` split at its planning arms (`tryBound`, `trySort`, `tryConst`, `tryLet` with its plan
-- `tryLetPlan` and commit `tryLetCommit`, `tryProj`, `tryNat`, `tryStr`) and its final commit (`tryCommit`).
#decompose Kernel.scope_backend.Storage.try_push_inline try_push_inline_split
  letAt 0 (branch 7 (letAt 10 (full))) => tryLetPlan
  letAt 0 (branch 7 (letAt 11 (branch 0 full))) => tryLetCommit
  letAt 0 (branch 0 full) => tryBound
  letAt 0 (branch 2 full) => trySort
  letAt 0 (branch 3 full) => tryConst
  letAt 0 (branch 7 full) => tryLet
  letAt 0 (branch 8 full) => tryProj
  letAt 0 (branch 9 full) => tryNat
  letAt 0 (branch 10 full) => tryStr
  letAt 1 (branch 0 full) => tryCommit

/-- A bound variable's inline cell decodes to it. -/
theorem tryBound_inl {sc : scope_backend.Storage} {i : U32} {pn : scope_backend.PackedNode}
    (h : tryBound sc i = ok (.inl pn)) :
    ∀ S, ∃ old, packedTerm S pn = some old ∧ NodeSame old (.Bound i) := by
  unfold tryBound at h
  unwind h <;> cases Result.ok_injective h
  all_goals exact fun _ => ⟨_, rfl, NodeSame.refl _⟩

/-- A bound variable's inline write that returns declined, or committed a new wide mask and its cell. -/
theorem tryBound_inr {sc : scope_backend.Storage} {i : U32} {p : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc) (h : tryBound sc i = ok (.inr p)) : PushResult sc (.Bound i) p := by
  unfold tryBound at h
  unwind h <;> cases Result.ok_injective h
  all_goals first
    | rfl
    | exact inline_commit_wide hwf ‹_› ‹_› (wide_push_ok hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) ‹_›
        ⟨_, rfl, NodeSame.refl _⟩

/-- A sort's inline cell decodes to it. -/
theorem trySort_inl {leaf : Bool} {l : U32} {pn : scope_backend.PackedNode}
    (h : trySort leaf l = ok (.inl pn)) :
    ∀ S, ∃ old, packedTerm S pn = some old ∧ NodeSame old (.«Sort» l) := by
  unfold trySort at h
  unwind h
  cases Result.ok_injective h
  exact fun _ => ⟨_, rfl, NodeSame.refl _⟩

/-- A sort's inline write plans a cell. -/
theorem trySort_inr {leaf : Bool} {l : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : trySort leaf l = ok (.inr p)) : False := by
  unfold trySort at h
  unwind h
  cases Result.ok_injective h

/-- `const_single_dec` with the bound on the single level argument first. -/
theorem const_single_dec_of_lt {S : scope_backend.Storage} {n u l1 l2 : U32} {flags : U8} {rng : U16}
    {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (hsl : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl) (hone : sl.len = 1#usize)
    (hlt : l1 < 2147483648#u32) (hl1 : Slice.index_usize sl 0#usize = ok l1)
    (hl2 : Slice.index_usize sl 0#usize = ok l2) :
    ∃ old, packedTerm S ⟨n, 2147483648#u32 ||| l2, u, .Const, flags, rng⟩ = some old ∧
      NodeSame old (.Const n us) :=
  const_single_dec hsl hone hlt hl1 hl2

/-- A constant's inline cell decodes to it. -/
theorem tryConst_inl {sc : scope_backend.Storage} {leaf : Bool} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {pn : scope_backend.PackedNode}
    (h : tryConst sc leaf n us = ok (.inl pn)) :
    ∀ S, ∃ old, packedTerm S pn = some old ∧ NodeSame old (.Const n us) := by
  unfold tryConst at h
  simp only [wide_bit_eq, lift, bind_ok] at h
  unwind h <;> cases Result.ok_injective h
  all_goals subst_vars
  all_goals first
    | exact fun _ => const_empty_dec ‹_› ‹_›
    | exact fun _ => const_single_dec_of_lt ‹_› ‹_› ‹_› ‹_› ‹_›

/-- A constant's inline write that returns declined. -/
theorem tryConst_inr {sc : scope_backend.Storage} {leaf : Bool} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {node : expr_ast.Node}
    {p : Option (Option U32) × scope_backend.Storage}
    (h : tryConst sc leaf n us = ok (.inr p)) : PushResult sc node p := by
  unfold tryConst at h
  unwind h <;> cases Result.ok_injective h <;> rfl

/-- The plan of a `let`'s inline write that returns declined. -/
theorem tryLetPlan_inr {sc : scope_backend.Storage} {pt pv pb : scope_backend.PackedNode} {i6 : U32}
    {node : expr_ast.Node} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryLetPlan sc pt pv pb i6 = ok (.inr p)) : PushResult sc node p := by
  unfold tryLetPlan at h
  unwind h <;> cases Result.ok_injective h <;> rfl

/-- The commit of a `let`'s inline write: it declined, or pushed the value pair and its cell (and then
recorded a free bound). -/
theorem tryLetCommit_inr {sc : scope_backend.Storage} {t v b : U32}
    {q : scope_backend.PackedNode × scope_backend.PackedNode × scope_backend.PackedNode × U32}
    {p : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc) (h : tryLetCommit sc t v b q = ok (.inr p)) : PushResult sc (.Let t v b) p := by
  unfold tryLetCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals first
    | rfl
    | exact inline_commit_extra_rec hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun _ hx => let_dec hx
    | exact inline_commit_extra hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun _ hx => let_dec hx

/-- The commit of a `let`'s inline write plans no cell. -/
theorem tryLetCommit_inl {sc : scope_backend.Storage} {t v b : U32}
    {q : scope_backend.PackedNode × scope_backend.PackedNode × scope_backend.PackedNode × U32}
    {pn : scope_backend.PackedNode} (h : tryLetCommit sc t v b q = ok (.inl pn)) : False := by
  unfold tryLetCommit at h
  unwind h <;> cases Result.ok_injective h

/-- A `let`'s inline write returns declined or committed. -/
theorem tryLet_inr {sc : scope_backend.Storage} {t v b : U32} {p : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc) (h : tryLet sc t v b = ok (.inr p)) : PushResult sc (.Let t v b) p := by
  unfold tryLet at h
  unwind h
  all_goals first
    | exact tryLetCommit_inr hwf h
    | (cases Result.ok_injective h; exact tryLetPlan_inr ‹_›)

/-- A `let`'s inline write plans no cell. -/
theorem tryLet_inl {sc : scope_backend.Storage} {t v b : U32} {pn : scope_backend.PackedNode}
    (h : tryLet sc t v b = ok (.inl pn)) : False := by
  unfold tryLet at h
  unwind h
  all_goals first
    | exact tryLetCommit_inl h
    | cases Result.ok_injective h

/-- A projection's inline write: it declined, or pushed the projection pair and its cell (and then
recorded a free bound). -/
theorem tryProj_inr {sc : scope_backend.Storage} {n i s : U32} {p : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc) (h : tryProj sc n i s = ok (.inr p)) : PushResult sc (.Proj n i s) p := by
  unfold tryProj at h
  unwind h <;> cases Result.ok_injective h
  all_goals first
    | rfl
    | exact inline_commit_extra hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun _ hx => proj_dec hx
    | exact inline_commit_extra_rec hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun _ hx => proj_dec hx

/-- A projection's inline write plans no cell. -/
theorem tryProj_inl {sc : scope_backend.Storage} {n i s : U32} {pn : scope_backend.PackedNode}
    (h : tryProj sc n i s = ok (.inl pn)) : False := by
  unfold tryProj at h
  unwind h <;> cases Result.ok_injective h

/-- A numeral's inline write: it declined, or pushed the numeral and its cell. -/
theorem tryNat_inr {sc : scope_backend.Storage} {v : alloc.sync.Arc num_bigint.biguint.BigUint}
    {p : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc) (h : tryNat sc v = ok (.inr p)) : PushResult sc (.Nat v) p := by
  unfold tryNat at h
  simp only [lift, bind_ok] at h
  unwind h <;> cases Result.ok_injective h
  all_goals first
    | rfl
    | exact inline_commit_nats hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun _ hx => nat_dec hx

/-- A numeral's inline write plans no cell. -/
theorem tryNat_inl {sc : scope_backend.Storage} {v : alloc.sync.Arc num_bigint.biguint.BigUint}
    {pn : scope_backend.PackedNode} (h : tryNat sc v = ok (.inl pn)) : False := by
  unfold tryNat at h
  unwind h <;> cases Result.ok_injective h

/-- A string's inline write: it declined, or pushed the string and its cell. -/
theorem tryStr_inr {sc : scope_backend.Storage} {v : alloc.sync.Arc String}
    {p : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc) (h : tryStr sc v = ok (.inr p)) : PushResult sc (.Str v) p := by
  unfold tryStr at h
  simp only [lift, bind_ok] at h
  unwind h <;> cases Result.ok_injective h
  all_goals first
    | rfl
    | exact inline_commit_strs hwf ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun _ hx => str_dec hx

/-- A string's inline write plans no cell. -/
theorem tryStr_inl {sc : scope_backend.Storage} {v : alloc.sync.Arc String}
    {pn : scope_backend.PackedNode} (h : tryStr sc v = ok (.inl pn)) : False := by
  unfold tryStr at h
  unwind h <;> cases Result.ok_injective h

/-- The final commit of an inline write: it declined, or pushed the planned cell. -/
theorem tryCommit_spec {sc : scope_backend.Storage} {pn : scope_backend.PackedNode} {node : expr_ast.Node}
    {r : Option (Option U32) × scope_backend.Storage} (hwf : TermStoreWF sc)
    (hdec : ∀ S, ∃ old, packedTerm S pn = some old ∧ NodeSame old node)
    (h : tryCommit sc pn = ok r) : PushResult sc node r := by
  unfold tryCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals first
    | rfl
    | exact inline_commit_direct hwf ‹_› ‹_› ‹_› (hdec _)

/-- `try_push_inline` (`scope_backend.rs`): an inline write either declines (leaving the store
alone) or commits a packed cell, with its payload in the side arenas, reading a node `NodeSame`
to the requested one. -/
theorem try_push_inline_spec {sc : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (hwf : TermStoreWF sc) (h : scope_backend.Storage.try_push_inline sc node leaf = ok r) :
    PushResult sc node r := by
  rw [try_push_inline_split] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with pn | p
  · refine tryCommit_spec hwf ?_ h
    cases node with
    | Bound i => exact tryBound_inl hst
    | Free _ => cases Result.ok_injective hst
    | «Sort» l => exact trySort_inl hst
    | Const n us => exact tryConst_inl hst
    | App x y | Lam x y | Pi x y =>
      obtain ⟨⟨o, s1⟩, -, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
    | Let t v b => exact (tryLet_inl hst).elim
    | Proj n i s => exact (tryProj_inl hst).elim
    | Nat v => exact (tryNat_inl hst).elim
    | Str v => exact (tryStr_inl hst).elim
  · cases Result.ok_injective h
    cases node with
    | Bound i => exact tryBound_inr hwf hst
    | Free _ =>
      cases Result.ok_injective hst
      rfl
    | «Sort» l => exact (trySort_inr hst).elim
    | Const n us => exact tryConst_inr hst
    | App x y | Lam x y | Pi x y =>
      obtain ⟨⟨o, s1⟩, hb, hst⟩ := bind_eq_ok hst
      cases Sum.inr.inj (Result.ok_injective hst)
      exact push_binary_inline_spec hwf (fun _ _ _ _ => rfl) hb
    | Let t v b => exact tryLet_inr hwf hst
    | Proj n i s => exact tryProj_inr hwf hst
    | Nat v => exact tryNat_inr hwf hst
    | Str v => exact tryStr_inr hwf hst

/-- The result of `Storage::node`: a returned handle reads a node `NodeSame` to the requested one,
the arenas only grew, and the only handle beyond the old end is the returned one; returning no
handle leaves the store alone. -/
def NodeSpec (sc : scope_backend.Storage) (node : expr_ast.Node) :
    Option U32 × scope_backend.Storage → Prop
  | (some i, s') => TermStoreWF s' ∧ TermArenasExtend sc s' ∧ Found s' node i ∧
      ∀ k, termLen sc ≤ k → k < termLen s' → k = i.val
  | (none, s') => s' = sc

theorem nodeSpec_of_fresh {sc s' : scope_backend.Storage} {node : expr_ast.Node} {i : U32}
    (h : TermStoreWF s' ∧ TermArenasExtend sc s' ∧ Found s' node i ∧ termLen s' = termLen sc + 1 ∧
      i.val = termLen sc) : NodeSpec sc node (some i, s') :=
  ⟨h.1, h.2.1, h.2.2.1, fun k h1 h2 => by have := h.2.2.2.1; have := h.2.2.2.2; omega⟩

theorem nodeSpec_of_push {sc s' : scope_backend.Storage} {node : expr_ast.Node} {o : Option U32}
    (h : PushResult sc node (some o, s')) : NodeSpec sc node (o, s') := by
  cases o with
  | none => exact h
  | some i => exact nodeSpec_of_fresh ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem packedKind_eq_true {k k' : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true) : k = k' := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have := Result.ok_injective h
  cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)

/-- `free_variable` (`scope_backend.rs`): a free variable's cell is reused from the `free_names`
cache only after checking that it holds that variable, and is otherwise packed at the end. -/
theorem free_variable_spec {sc : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage} (hwf : TermStoreWF sc)
    (h : scope_backend.Storage.free_variable sc var = ok r) : NodeSpec sc (.Free var) r := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases st with
  | inr p =>
    simp only at h
    cases Result.ok_injective h
    cases o with
    | none => cases Result.ok_injective hst
    | some idx =>
      simp only [lift, bind_ok] at hst
      obtain ⟨o1, ho1, hst⟩ := bind_eq_ok hst
      obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
      cases s1 with
      | inl _ => cases Result.ok_injective hst
      | inr q =>
        cases Result.ok_injective hst
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some pk =>
          obtain ⟨bk, hbk, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr q' =>
            cases Result.ok_injective hs1
            rcases ite_ok hs2 with ⟨hb, hs2⟩ | ⟨-, hs2⟩
            · rcases ite_ok hs2 with ⟨ha, hs2⟩ | ⟨-, hs2⟩
              · cases Sum.inr.inj (Result.ok_injective hs2)
                subst hb
                have hk := packedKind_eq_true hbk
                have hcell : arenaCell sc.packed (UScalar.cast .Usize idx).val = some pk := by
                  rw [hwf.packed.try_packed_uncached_eq] at ho1
                  exact Result.ok_injective ho1
                rw [cast_usize_val] at hcell
                refine ⟨hwf, .refl _, ⟨_, ?_, NodeSame.refl _⟩, fun k h1 h2 => by omega⟩
                rw [termCell_eq, hcell]
                simp only [Option.bind_some, packedTerm, hk, ha]
              · cases Result.ok_injective hs2
            · cases Result.ok_injective hs2
  | inl _ =>
    simp only at h
    wind h
    all_goals first
      | (cases Result.ok_injective h; rfl)
      | (cases Result.ok_injective h
         apply nodeSpec_of_fresh
         commit_close hwf (exact ⟨_, rfl, NodeSame.refl _⟩))

private theorem u32_list_zip_eq : ∀ (a b : List U32), a.length = b.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU32.eq x y) (a.zip b) = Result.ok (decide (a = b))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hl => by
    simp only [List.zip_cons_cons, List.allM]
    have hxy : liftFun2 core.cmp.impls.PartialEqU32.eq x y = Result.ok (decide (x = y)) := by
      by_cases h : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, h]
    rw [hxy]
    change (Std.bind (Result.ok (decide (x = y))) _) = _
    rw [bind_ok]
    by_cases h : x = y
    · subst h
      simp only [decide_true]
      exact (u32_list_zip_eq xs ys (by simpa using hl)).trans (by simp)
    · simp [h, Pure.pure]

theorem u32_array_eq {n : Usize} (a b : Array U32 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = Result.ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.val.length = b.val.length := a.property.trans b.property.symm
  simp only [hlen, ↓reduceIte]
  have compare :
      (fun p : U32 × U32 => match p with
        | (x, y) => do
          let different ← core.cmp.PartialEqU32.ne x y
          Result.ok (decide (different ≠ true))) =
      (fun (x, y) => core.cmp.PartialEqU32.eq x y) := by
    funext p
    rcases p with ⟨x, y⟩
    by_cases same : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, same]
  rw [compare, u32_list_zip_eq _ _ hlen]
  by_cases same : a.val = b.val
  · simp only [Std.Array.ext _ _ same, decide_true]
  · have different : a ≠ b := fun eq => same (congrArg Std.Array.val eq)
    simp only [same, different, decide_false]

/-- The pooled-argument comparison reads `level_args[off + 1 + j]` for each remaining `j`; each read
lands below `WIDE_BIT`, so the `usize` offsets never wrap. -/
theorem same_packed_loop_spec {s : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {other : expr_ast.Node} {n : U32} {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    {off off1 len : Usize} (hwf : ArenaWF s.level_args) (hbound : arenaLen s.level_args < 2 ^ 31) :
    ∀ (k : Nat) (i : Usize), len.val - i.val = k → i.val ≤ len.val → off1.val + 1 + i.val ≤ 2 ^ 31 →
      scope_backend.Storage.same_packed_loop s pn other n us sl off off1 len i = ok (.inr ()) →
      ∀ j, i.val ≤ j → j < len.val → arenaCell s.level_args (off1.val + 1 + j) = sl.val[j]?
  | 0, i, hk, hi, _, _ => fun j h1 h2 => absurd h2 (by omega)
  | k + 1, i, hk, hi, hb, h => by
    unfold scope_backend.Storage.same_packed_loop at h
    have hlt : i < len := by scalar_tac
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    have hu := u32_max_le_usize_max
    have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    have h1 : (Usize.wrapping_add off1 1#usize).val = off1.val + 1 :=
      usize_wrapping_add_val _ _ (by simp; omega)
    have h2 : (Usize.wrapping_add (Usize.wrapping_add off1 1#usize) i).val = off1.val + 1 + i.val := by
      rw [usize_wrapping_add_val _ _ (by rw [h1]; omega), h1]
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨y, hy, h⟩ := bind_eq_ok h
    have hcx := hwf.arenaCell_of_level_args_uncached hx
    rw [h2] at hcx
    have hlt' := ArenaWF.some_lt hwf hcx
    have hyv := slice_index_usize_val hy
    split at h
    · cases Result.ok_injective h
    · rename_i hne
      have hxy : x = y := UScalar.eq_of_val_eq (by simpa using hne)
      subst hxy
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_wrapping_add_val _ _ (by simp; scalar_tac)
      have rest := same_packed_loop_spec hwf hbound k _ (by rw [hi1]; omega) (by rw [hi1]; omega)
        (by rw [hi1]; omega) h
      intro j hj1 hj2
      by_cases hj : j = i.val
      · subst hj; rw [hcx, hyv]
      · exact rest j (by rw [hi1]; omega) hj2

theorem dcl_empty {p : scope_backend.PackedNode}
    (h : scope_backend.PackedNode.decode_const_levels p = ok .Empty) : p.b = 0#u32 := by
  unfold scope_backend.PackedNode.decode_const_levels at h
  split at h
  · assumption
  · simp only [wide_bit_eq, lift, bind_ok] at h
    split at h <;> simp at h

theorem dcl_single {p : scope_backend.PackedNode} {l : U32}
    (h : scope_backend.PackedNode.decode_const_levels p = ok (.Single l)) :
    p.b ≠ 0#u32 ∧ (p.b &&& 0x80000000#u32) ≠ 0#u32 ∧ l = p.b &&& 0x7fffffff#u32 := by
  unfold scope_backend.PackedNode.decode_const_levels at h
  split at h
  · simp at h
  · rename_i h0
    simp only [wide_bit_eq, lift, bind_ok] at h
    split at h
    · rename_i hw
      have hmask : (~~~ 2147483648#u32 : U32) = 2147483647#u32 := by decide
      simp only [hmask] at h
      have hl : p.b &&& 2147483647#u32 = l := by simpa using Result.ok_injective h
      exact ⟨h0, by simpa using hw, hl.symm⟩
    · simp at h

theorem dcl_pooled {p : scope_backend.PackedNode} {off : Usize}
    (h : scope_backend.PackedNode.decode_const_levels p = ok (.Pooled off)) :
    p.b ≠ 0#u32 ∧ (p.b &&& 0x80000000#u32) = 0#u32 ∧ off.val = p.b.val - 1 := by
  unfold scope_backend.PackedNode.decode_const_levels at h
  split at h
  · simp at h
  · rename_i h0
    simp only [wide_bit_eq, lift, bind_ok] at h
    split at h
    · simp at h
    · rename_i hw
      have hv : UScalar.cast .Usize (U32.wrapping_sub p.b 1#u32) = off := by simpa using Result.ok_injective h
      have hb0 : p.b.val ≠ 0 := fun hb => h0 (UScalar.eq_of_val_eq (by simpa using hb))
      refine ⟨h0, UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simpa using hw), ?_⟩
      rw [← hv, cast_usize_val, U32.wrapping_sub_val_eq]
      have : (1#u32).val = 1 := rfl
      have hlt : p.b.val < 2 ^ 32 := by scalar_tac
      have hs : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
      rw [this, hs]
      omega

theorem same_const_empty {S : scope_backend.Storage} {p : scope_backend.PackedNode} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (hk : p.kind = .Const) (hpa : p.a = n)
    (hd : scope_backend.PackedNode.decode_const_levels p = ok .Empty)
    (hsl : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl)
    (he : core.slice.Slice.is_empty sl = ok true) :
    ∃ old, packedTerm S p = some old ∧ NodeSame old (.Const n us) := by
  obtain ⟨pa, pb, pu, pk, pf, pr⟩ := p
  simp only at hk hpa
  subst hk hpa
  have hb := dcl_empty hd
  simp only at hb
  subst hb
  exact const_empty_dec hsl he

theorem same_const_single {S : scope_backend.Storage} {p : scope_backend.PackedNode} {n l v : U32}
    {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (hk : p.kind = .Const) (hpa : p.a = n)
    (hd : scope_backend.PackedNode.decode_const_levels p = ok (.Single l))
    (hsl : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl) (hone : sl.len = 1#usize)
    (hv : Slice.index_usize sl 0#usize = ok v) (hvl : v = l) :
    ∃ old, packedTerm S p = some old ∧ NodeSame old (.Const n us) := by
  obtain ⟨pa, pb, pu, pk, pf, pr⟩ := p
  simp only at hk hpa
  subst hk hpa hvl
  obtain ⟨h0, hw, hl⟩ := dcl_single hd
  simp only at h0 hw hl
  have hslv := as_slice_val hsl
  have h0' := slice_index_usize_val hv
  have hsl1 : sl.val = [v] := by
    have hlen1 : sl.val.length = 1 := by
      have := congrArg UScalar.val hone; simpa [Slice.len] using this
    match hq : sl.val, hlen1 with
    | [x], _ => rw [hq] at h0'; simp at h0'; rw [h0']
  have h1 : [v].length ≤ Usize.max := by simp only [List.length_singleton]; scalar_tac
  refine ⟨.Const pa (some ⟨Slice.from [v] h1⟩), ?_, ?_⟩
  · simp only [packedTerm, constLevels]
    rw [ite_eq_right h0, ite_eq_left hw, ← hl]
    simp only [universeArgsOfList, Option.bind_eq_bind, Option.bind_some, List.cons_ne_nil,
      ↓reduceIte, List.length_singleton]
    rw [dite_eq_left (show 1 ≤ Usize.max from h1)]
    rfl
  · simp only [NodeSame, true_and]
    rw [← hslv, hsl1]; rfl

theorem same_const_pooled {S : scope_backend.Storage} {p : scope_backend.PackedNode} {n i : U32}
    {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32} {off len : Usize} {val : Unit}
    (hwf : TermStoreWF S) (hk : p.kind = .Const) (hpa : p.a = n)
    (hd : scope_backend.PackedNode.decode_const_levels p = ok (.Pooled off))
    (hsl : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl)
    (hi : scope_backend.Storage.level_args_uncached S off = ok i)
    (hcast : lift (UScalar.cast .Usize i) = ok len) (hne : ¬ (len != sl.len) = true)
    (hloop : scope_backend.Storage.same_packed_loop S p (.Const n us) n us sl off off len 0#usize =
      ok (.inr val)) :
    ∃ old, packedTerm S p = some old ∧ NodeSame old (.Const n us) := by
  have hslv := as_slice_val hsl
  have hlen : len = UScalar.cast .Usize i := (Result.ok_injective hcast).symm
  have hlenv : len.val = sl.val.length := by simpa [Slice.len] using hne
  obtain ⟨h0, hw, hoff⟩ := dcl_pooled hd
  have hci := hwf.level_args.arenaCell_of_level_args_uncached hi
  have hofflt := ArenaWF.some_lt hwf.level_args hci
  have hbnd := hwf.levelArgsBound
  have hb0v : p.b.val ≠ 0 := fun hb => h0 (UScalar.eq_of_val_eq (by simpa using hb))
  have hb31 : p.b.val < 2 ^ 31 := by omega
  have hcells := same_packed_loop_spec hwf.level_args hbnd len.val 0#usize (by simp) (by simp)
    (by simp; omega) hloop
  have hpool := constLevels_pooled (S := S) (p := p) (l := sl.val) hb31 (by omega)
    (by rw [← hoff]; exact hci)
    (by rw [hlen, cast_usize_val] at hlenv; exact hlenv)
    (fun j hj => by rw [← hoff]; exact hcells j (by simp) (by rw [hlenv]; exact hj))
  have hpt : packedTerm S p = (universeArgsOfList sl.val).bind (fun us' => some (.Const p.a us')) := by
    unfold packedTerm; rw [hk]; simp only [hpool, Option.bind_eq_bind, Option.bind_some]
  by_cases hnil : sl.val = []
  · refine ⟨.Const n none, by rw [hpt, hnil]; simp [universeArgsOfList, hpa], ?_⟩
    simp only [NodeSame, true_and]; rw [← hslv, hnil]; rfl
  · have h1 : sl.val.length ≤ Usize.max := sl.property
    refine ⟨.Const n (some ⟨Slice.from sl.val h1⟩), ?_, ?_⟩
    · rw [hpt]; simp only [universeArgsOfList, hnil, ↓reduceIte]; rw [dite_eq_left h1]; simp [hpa]
    · simp only [NodeSame, true_and]; rw [← hslv]
      change Slice.val (Slice.from sl.val h1) = _
      exact Slice.from_val _ _

/-- `same_packed` (`scope_backend.rs`): a cell compared equal to `node` reads a node `NodeSame` to
it. -/
theorem same_packed_true {sc : scope_backend.Storage} {p : scope_backend.PackedNode}
    {node : expr_ast.Node} (hwf : TermStoreWF sc)
    (h : scope_backend.Storage.same_packed sc p node = ok true) :
    ∃ old, packedTerm sc p = some old ∧ NodeSame old node := by
  obtain ⟨pa, pb, pu, pk, pf, pr⟩ := p
  unfold scope_backend.Storage.same_packed at h
  cases pk <;> cases node <;> simp only [bind_ok] at h
  all_goals try (simp at h; done)
  case Bound.Bound | Free.Free | «Sort».«Sort» =>
    have := of_decide_eq_true (Result.ok_injective h)
    subst this
    exact ⟨_, rfl, NodeSame.refl _⟩
  case App.App | Lam.Lam | Pi.Pi =>
    rcases ite_ok h with ⟨ha, h⟩ | ⟨-, h⟩
    · have := of_decide_eq_true (Result.ok_injective h)
      subst ha; subst this
      exact ⟨_, rfl, NodeSame.refl _⟩
    · simp at h
  case Let.Let | Proj.Proj =>
    rcases bind_ite_ok h with ⟨ha, h⟩ | ⟨-, h⟩
    · simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
      obtain ⟨arr, harr, h⟩ := bind_eq_ok h
      simp only [u32_array_eq, bind_ok] at h
      have heq := of_decide_eq_true (Result.ok_injective h)
      subst ha heq
      have hx := hwf.extra.arenaCell_of_extra_uncached harr
      rw [cast_usize_val] at hx
      first | exact let_dec hx | exact proj_dec hx
    · simp at h
  case Nat.Nat =>
    simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
    obtain ⟨arr, harr, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.deref, bind_ok, num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq] at h
    have hx := arenaCell_of_index (a := sc.nats) harr
    rw [cast_usize_val] at hx
    exact ⟨_, by unfold packedTerm; dsimp only; rw [hx]; rfl, by simp only [NodeSame]; exact @of_decide_eq_true _ _ (Result.ok_injective h)⟩
  case Str.Str =>
    simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
    obtain ⟨arr, harr, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.deref, bind_ok, alloc.string.String.Insts.CoreCmpPartialEqString.eq] at h
    have hx := arenaCell_of_index (a := sc.strs) harr
    rw [cast_usize_val] at hx
    exact ⟨_, by unfold packedTerm; dsimp only; rw [hx]; rfl, by simpa [NodeSame] using Result.ok_injective h⟩
  case Const.Const =>
    rcases bind_ite_ok h with ⟨-, h⟩ | ⟨hne, h⟩
    · simp at h
    · simp only [bne_iff_ne, ne_eq, not_not] at hne
      subst hne
      wind h
      all_goals try (simp at h; done)
      all_goals first
        | (have := Result.ok_injective h; subst this
           exact same_const_empty rfl rfl (by assumption) (by assumption) (by assumption))
        | exact same_const_single rfl rfl (by assumption) (by assumption) (by assumption) (by assumption)
            (@of_decide_eq_true _ _ (Result.ok_injective h))
        | exact same_const_pooled hwf rfl rfl (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption)

-- `pack_and_push` split at its planning step (`packPlan`), its range step (`packRange`) and its pushes
-- (`packPush`).
#decompose Kernel.scope_backend.Storage.pack_and_push pack_and_push_split
  letAt 2 (branch 0 (letAt 0 (full))) => packPlan
  letAt 2 (branch 0 (afterLets (branch 0 (letAt 2 (full))))) => packRange
  letAt 2 (branch 0 (afterLets (branch 0 (afterLets full)))) => packPush

/-- What the planning step of `pack_and_push` guarantees when it plans the packed cell `⟨a, b, …, kind, …⟩`
at handle `index` for `node` at the fresh handle `val`, with the side pushes `pe` (extra pair), `pl` (level
arguments), `pn` (numeral) and `ps` (string). -/
private abbrev PackPlan (sc : scope_backend.Storage) (node : expr_ast.Node) (val index : U32)
    (kind : scope_backend.PackedKind) (a b : U32) (pe : Option (Array U32 2#usize))
    (pl : Option expr_ast.universe_args.UniverseArgs)
    (pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)) (ps : Option (alloc.sync.Arc String)) : Prop :=
  index = val ∧ (∀ pair, pe = some pair → b.val = arenaLen sc.extra) ∧
    (∀ us, pl = some us → b.val = arenaLen sc.level_args + 1 ∧
    arenaLen sc.level_args + 1 + (UniverseArgs.toList us).length < 2 ^ 31) ∧
    (∀ v, pn = some v → a.val = arenaLen sc.nats) ∧ (∀ v, ps = some v → a.val = arenaLen sc.strs) ∧
    ∀ (S : scope_backend.Storage) (u : U32) (flags : U8) (rng : U16),
    (∀ pair, pe = some pair → arenaCell S.extra b.val = some pair) →
    (∀ us, pl = some us → constLevels S ⟨a, b, u, kind, flags, rng⟩ = some (UniverseArgs.toList us)) →
    (∀ v, pn = some v → arenaCell S.nats a.val = some v) →
    (∀ v, ps = some v → arenaCell S.strs a.val = some v) →
    ∃ old, packedTerm S ⟨a, b, u, kind, flags, rng⟩ = some old ∧ NodeSame old node

/-- A constant's planning step declines with no handle and the store it was given. -/
theorem packPlan_const_inr {sc : scope_backend.Storage} {n : U32} {us : expr_ast.universe_args.UniverseArgs}
    {val : U32} {p : Option U32 × scope_backend.Storage}
    (hst : packPlan sc (.Const n us) val = ok (.inr p)) : p = (none, sc) := by
  dsimp only [packPlan] at hst
  simp only [lift, bind_ok] at hst
  unwind hst <;> cases Result.ok_injective hst
  all_goals rfl

/-- The planning step declines with no handle and the store it was given. -/
theorem packPlan_inr {sc : scope_backend.Storage} {node : expr_ast.Node} {val : U32}
    {p : Option U32 × scope_backend.Storage} (hst : packPlan sc node val = ok (.inr p)) : p = (none, sc) := by
  cases node with
  | Const n us => exact packPlan_const_inr hst
  | _ =>
    dsimp only [packPlan] at hst
    first
      | cases Result.ok_injective hst
      | (unwind hst <;> cases Result.ok_injective hst; rfl)

/-- A constant's planning step: its packed fields and level-argument push. -/
private theorem packPlan_const {sc : scope_backend.Storage} {n : U32} {us : expr_ast.universe_args.UniverseArgs}
    {val index : U32} {kind : scope_backend.PackedKind} {a b : U32}
    {pe : Option (Array U32 2#usize)} {pl : Option expr_ast.universe_args.UniverseArgs}
    {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {ps : Option (alloc.sync.Arc String)}
    (hwf : TermStoreWF sc) (hst : packPlan sc (.Const n us) val = ok (.inl (index, kind, a, b, pe, pl, pn, ps))) :
    PackPlan sc (.Const n us) val index kind a b pe pl pn ps := by
  dsimp only [packPlan] at hst
  obtain ⟨sl, hsl, hst⟩ := bind_eq_ok hst
  have hslv := as_slice_val hsl
  obtain ⟨emp, hemp, hst⟩ := bind_eq_ok hst
  simp only [core.slice.Slice.is_empty] at hemp
  cases Result.ok_injective hemp
  obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
  cases s1 with
  | inr p => cases Result.ok_injective hst
  | inl t1 =>
    obtain ⟨n1, b1, o1⟩ := t1
    dsimp only at hst
    cases Result.ok_injective hst
    by_cases hz : sl.length = 0
    · simp only [hz, decide_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      have hnil : UniverseArgs.toList us = [] := by
        rw [← hslv]; exact List.eq_nil_of_length_eq_zero (by simpa using hz)
      refine ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), fun S u flags rng _ _ _ _ =>
        ⟨_, by simp only [packedTerm, constLevels, universeArgsOfList, ↓reduceIte]; rfl,
          by simp only [NodeSame, true_and]; rw [hnil]; rfl⟩⟩
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hs1
      have hlenpos : 0 < (UniverseArgs.toList us).length := by
        rw [← hslv]; exact Nat.pos_of_ne_zero (by simpa using hz)
      have hne : UniverseArgs.toList us ≠ [] := List.ne_nil_of_length_pos hlenpos
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
      have hs3e : s3 = .inl (a, b, pl) := by
        cases s3 <;> exact Result.ok_injective hs1
      subst hs3e
      cases s2 with
      | inr t2 =>
        cases Result.ok_injective hs3
        split at hs2
        · rename_i hone
          obtain ⟨l, hl, hs2⟩ := bind_eq_ok hs2
          rw [wide_bit_eq, bind_ok] at hs2
          split at hs2
          · rename_i hlt
            obtain ⟨l2, hl2, hs2⟩ := bind_eq_ok hs2
            simp only [lift, bind_ok] at hs2
            cases Result.ok_injective hs2
            have hl0 := slice_index_usize_val hl
            have hl20 := slice_index_usize_val hl2
            rw [hl0] at hl20
            cases hl20
            have hsl1 : sl.val = [l] := by
              have hlen1 : sl.val.length = 1 := by
                have := congrArg UScalar.val hone; simpa [Slice.len] using this
              match hv : sl.val, hlen1 with
              | [x], _ => rw [hv] at hl0; simp at hl0; rw [hl0]
            have hlt' : l.val < 2 ^ 31 := by
              have : l < 2147483648#u32 := hlt
              scalar_tac
            obtain ⟨hwide, hlow⟩ := wide_or_low hlt'
            have h1 : [l].length ≤ Usize.max := by
              simp only [List.length_singleton]; scalar_tac
            refine ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), fun S u flags rng _ _ _ _ =>
              ⟨.Const n (some ⟨Slice.from [l] h1⟩), ?_, ?_⟩⟩
            · simp only [packedTerm, constLevels]
              rw [ite_eq_right (by intro h0; apply hwide; rw [h0]; rfl), ite_eq_left hwide, hlow]
              simp only [universeArgsOfList, Option.bind_eq_bind, Option.bind_some, List.cons_ne_nil,
                ↓reduceIte, List.length_singleton]
              rw [dite_eq_left (show 1 ≤ Usize.max from h1)]
              rfl
            · simp only [NodeSame, true_and]
              rw [← hslv, hsl1]; rfl
          · cases Result.ok_injective hs2
        · cases Result.ok_injective hs2
      | inl _ =>
        simp only at hs3
        obtain ⟨r, hr, hs3⟩ := bind_eq_ok hs3
        obtain ⟨o1, ho1, hs3⟩ := bind_eq_ok hs3
        cases r with
        | Err _ =>
          simp only [core.result.Result.ok] at ho1
          cases Result.ok_injective ho1
          cases Result.ok_injective hs3
        | Ok cnt =>
          simp only [core.result.Result.ok] at ho1
          cases Result.ok_injective ho1
          obtain ⟨hcnt, -⟩ := try_from_ok hr
          obtain ⟨off, hoff, hs3⟩ := bind_eq_ok hs3
          have hoffv := arena_len_of_bounded hwf.level_args.bounded hoff
          simp only [lift, bind_ok] at hs3
          cases ho2 : Usize.checked_add off 1#usize with
          | none => rw [ho2] at hs3; cases Result.ok_injective hs3
          | some val1 =>
            rw [ho2] at hs3
            have hv1 := usize_checked_add_some ho2
            dsimp only at hs3
            cases ho3 : Usize.checked_add val1 sl.len with
            | none => rw [ho3] at hs3; cases Result.ok_injective hs3
            | some val2 =>
              rw [ho3] at hs3
              have hv2 := usize_checked_add_some ho3
              dsimp only at hs3
              simp only [wide_bit_eq, bind_ok] at hs3
              split at hs3
              · cases Result.ok_injective hs3
              · rename_i hle
                obtain ⟨r1, hr1, hs3⟩ := bind_eq_ok hs3
                obtain ⟨o4, ho4, hs3⟩ := bind_eq_ok hs3
                cases r1 with
                | Err _ =>
                  simp only [core.result.Result.ok] at ho4
                  cases Result.ok_injective ho4
                  cases Result.ok_injective hs3
                | Ok val3 =>
                  simp only [core.result.Result.ok] at ho4
                  cases Result.ok_injective ho4
                  cases Result.ok_injective hs3
                  obtain ⟨hval3, -⟩ := try_from_ok hr1
                  have hcast : (UScalar.cast .Usize (2147483648#u32 : U32)).val = 2147483648 := by
                    simp
                  have hsub : (Usize.wrapping_sub (UScalar.cast .Usize (2147483648#u32 : U32)) 1#usize).val =
                      2147483647 := by
                    rw [show Usize.wrapping_sub (UScalar.cast .Usize (2147483648#u32 : U32)) 1#usize =
                        UScalar.wrapping_sub (UScalar.cast .Usize (2147483648#u32 : U32)) 1#usize from rfl,
                      uscalar_wrapping_sub_val _ _ (by rw [hcast]; simp)]
                    rw [hcast]; simp
                  have hle' : val2.val ≤ 2147483647 := by
                    have h' : ¬ (Usize.wrapping_sub (UScalar.cast .Usize (2147483648#u32 : U32)) 1#usize).val <
                        val2.val := hle
                    omega
                  have hadd : (Usize.wrapping_add off 1#usize).val = off.val + 1 := by
                    have : off.val + 1 ≤ Usize.max := by scalar_tac
                    exact usize_wrapping_add_val off 1#usize (by simpa using this)
                  have hslen : (UniverseArgs.toList us).length = sl.len.val := by
                    rw [← hslv]; simp [Slice.len]
                  refine ⟨rfl, (fun _ h => nomatch h), fun us' hus' => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
                    fun S u flags rng _ hcl _ _ => ?_⟩
                  · cases hus'
                    refine ⟨by rw [hval3, hadd, hoffv], ?_⟩
                    rw [hslen, ← hoffv]
                    have h1v : (1#usize : Usize).val = 1 := rfl
                    rw [hv2, hv1, h1v] at hle'
                    omega
                  · have hl := hcl us rfl
                    have h1 : (UniverseArgs.toList us).length ≤ Usize.max := by
                      rw [← hslv]; exact sl.property
                    refine ⟨.Const n (some ⟨Slice.from (UniverseArgs.toList us) h1⟩), ?_, ?_⟩
                    · simp only [packedTerm, hl, Option.bind_eq_bind, Option.bind_some, universeArgsOfList,
                        hne, ↓reduceIte]
                      rw [dite_eq_left h1]
                      rfl
                    · simp only [NodeSame, true_and]
                      change Slice.val (Slice.from (UniverseArgs.toList us) h1) = _
                      exact Slice.from_val _ _

/-- The planning step: the packed fields and side pushes it plans for `node`. -/
private theorem packPlan_spec {sc : scope_backend.Storage} {node : expr_ast.Node}
    {val index : U32} {kind : scope_backend.PackedKind} {a b : U32}
    {pe : Option (Array U32 2#usize)} {pl : Option expr_ast.universe_args.UniverseArgs}
    {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {ps : Option (alloc.sync.Arc String)}
    (hwf : TermStoreWF sc) (hst : packPlan sc node val = ok (.inl (index, kind, a, b, pe, pl, pn, ps))) :
    PackPlan sc node val index kind a b pe pl pn ps := by
  cases node with
  | Bound x | Free x | «Sort» x | App x y | Lam x y | Pi x y =>
    dsimp only [packPlan] at hst
    cases Result.ok_injective hst
    exact ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ _ _ _ _ _ _ => ⟨_, rfl, NodeSame.refl _⟩⟩
  | Const n us => exact packPlan_const hwf hst
  | Let t v body | Proj t v body =>
    dsimp only [packPlan] at hst
    obtain ⟨n1, hn1, hst⟩ := bind_eq_ok hst
    have hn1v := arena_len_of_bounded hwf.extra.bounded hn1
    obtain ⟨r, hr, hst⟩ := bind_eq_ok hst
    obtain ⟨o1, ho1, hst⟩ := bind_eq_ok hst
    cases r with
    | Err _ =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      cases Result.ok_injective hst
    | Ok x =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      obtain ⟨hx, -⟩ := try_from_ok hr
      cases Result.ok_injective hst
      refine ⟨rfl, fun pair hp => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), fun S u flags rng hpe _ _ _ => ?_⟩
      · cases hp; rw [hx, hn1v]
      · have hc := hpe _ rfl
        exact ⟨_, by simp only [packedTerm, hc, Option.bind_eq_bind, Option.bind_some]; rfl, NodeSame.refl _⟩
  | Nat v | Str v =>
    dsimp only [packPlan] at hst
    obtain ⟨n1, hn1, hst⟩ := bind_eq_ok hst
    first
      | have hn1v := arena_len_of_bounded hwf.nats.bounded hn1
      | have hn1v := arena_len_of_bounded hwf.strs.bounded hn1
    obtain ⟨r, hr, hst⟩ := bind_eq_ok hst
    obtain ⟨o1, ho1, hst⟩ := bind_eq_ok hst
    cases r with
    | Err _ =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      cases Result.ok_injective hst
    | Ok x =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      obtain ⟨hx, -⟩ := try_from_ok hr
      cases Result.ok_injective hst
      refine ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_, ?_, fun S u flags rng _ _ hpn hps => ?_⟩
      all_goals first
        | (intro w hw; cases hw; rw [hx, hn1v])
        | exact fun _ h => nomatch h
        | (exact ⟨_, by unfold packedTerm; dsimp only; rw [hpn _ rfl]; rfl, NodeSame.refl _⟩)
        | (exact ⟨_, by unfold packedTerm; dsimp only; rw [hps _ rfl]; rfl, NodeSame.refl _⟩)

/-- The range step declines with no handle and the store it was given. -/
theorem packRange_inr {sc : scope_backend.Storage} {mt : scope_backend.Meta} {rng : U16}
    {p : Option U32 × scope_backend.Storage} (hs1 : packRange sc mt rng = ok (.inr p)) : p = (none, sc) := by
  unfold packRange at hs1
  split at hs1 <;> simp only [wide_bit_eq, lift, bind_ok] at hs1 <;> unwind hs1 <;>
    cases Result.ok_injective hs1
  all_goals rfl

/-- A wide mask the range step pushes still fits below the wide bit. -/
private theorem packRange_wide {sc : scope_backend.Storage} {mt : scope_backend.Meta} {rng : U16} {u : U32}
    {pw : Option U64} {i1 : U16} (hwf : TermStoreWF sc) (hs1 : packRange sc mt rng = ok (.inl (u, pw, i1))) :
    ∀ w, pw = some w → arenaLen sc.wide_masks + 1 < 2 ^ 31 := by
  have hwb : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by
    rw [U32.wrapping_sub_val_eq, UScalar.size_def]; rfl
  unfold packRange at hs1
  intro w hw
  subst hw
  split at hs1
  · obtain ⟨n, hn, hs1⟩ := bind_eq_ok hs1
    have hnv := arena_len_of_bounded hwf.wide_masks.bounded hn
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    obtain ⟨o1, ho1, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Err _ =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      cases Result.ok_injective hs1
    | Ok v1 =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      obtain ⟨hv1, -⟩ := try_from_ok hr
      simp only [wide_bit_eq, lift, bind_ok] at hs1
      split at hs1
      · cases Result.ok_injective hs1
      · rename_i hlt
        have hlt' : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ v1.val := hlt
        omega
  · obtain ⟨mask, -, hs1⟩ := bind_eq_ok hs1
    split at hs1
    · cases Result.ok_injective hs1
    · simp only [wide_bit_eq, lift, bind_ok] at hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inr q => cases Result.ok_injective hs1
      | inl q =>
        obtain ⟨i3, o1⟩ := q
        dsimp only at hs1
        cases Result.ok_injective hs1
        split at hs2
        · cases Result.ok_injective hs2
        · obtain ⟨n, hn, hs2⟩ := bind_eq_ok hs2
          have hnv := arena_len_of_bounded hwf.wide_masks.bounded hn
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          obtain ⟨o2, ho2, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err _ =>
            simp only [core.result.Result.ok] at ho2
            cases Result.ok_injective ho2
            cases Result.ok_injective hs2
          | Ok v1 =>
            simp only [core.result.Result.ok] at ho2
            cases Result.ok_injective ho2
            obtain ⟨hv1, -⟩ := try_from_ok hr
            simp only at hs2
            split at hs2
            · cases Result.ok_injective hs2
            · rename_i hlt
              have hlt' : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ v1.val := hlt
              omega

/-- The pushes after a range step return a handle. -/
private theorem packPush_some {sc s' : scope_backend.Storage} {mt : scope_backend.Meta} {index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pl : Option expr_ast.universe_args.UniverseArgs} {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {ps : Option (alloc.sync.Arc String)} {rng : U16} {u : U32} {pw : Option U64} {i1 : U16}
    (h : packPush sc mt index kind a b pe pl pn ps rng (.inl (u, pw, i1)) = ok (none, s')) : False := by
  unfold packPush at h
  dsimp only at h
  obtain ⟨a1, -, h⟩ := bind_eq_ok h
  obtain ⟨a2, -, h⟩ := bind_eq_ok h
  obtain ⟨a3, -, h⟩ := bind_eq_ok h
  obtain ⟨a4, -, h⟩ := bind_eq_ok h
  obtain ⟨a5, -, h⟩ := bind_eq_ok h
  obtain ⟨flags, -, h⟩ := bind_eq_ok h
  obtain ⟨a6, -, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨self1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  · cases Result.ok_injective h

/-- The push steps of `pack_and_push` after a plan and a range step: the store stays well formed and holds
`node` at the fresh handle. -/
private theorem packPush_spec {sc : scope_backend.Storage} {s' : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {i : U32} {val index : U32} {kind : scope_backend.PackedKind} {a b : U32}
    {pe : Option (Array U32 2#usize)} {pl : Option expr_ast.universe_args.UniverseArgs}
    {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {ps : Option (alloc.sync.Arc String)}
    {rng : U16} {u : U32} {pw : Option U64} {i1 : U16} (hwf : TermStoreWF sc)
    (hval : val.val = arenaLen sc.packed) (hroom : arenaLen sc.packed < U32.max)
    (plan : PackPlan sc node val index kind a b pe pl pn ps)
    (hpw : ∀ w, pw = some w → arenaLen sc.wide_masks + 1 < 2 ^ 31)
    (h : packPush sc mt index kind a b pe pl pn ps rng (.inl (u, pw, i1)) = ok (some i, s')) :
    TermStoreWF s' ∧ TermArenasExtend sc s' ∧ Found s' node i ∧ termLen s' = termLen sc + 1 ∧
      i.val = termLen sc ∧ KeepsCaches sc s' := by
  obtain ⟨hidx, hpe, hpl, hpn, hps, hdec⟩ := plan
  have hival : index.val = arenaLen sc.packed := hidx ▸ hval
  unfold packPush at h
  dsimp only at h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  obtain ⟨a3, ha3, h⟩ := bind_eq_ok h
  obtain ⟨a4, ha4, h⟩ := bind_eq_ok h
  obtain ⟨a5, ha5, h⟩ := bind_eq_ok h
  obtain ⟨flags, -, h⟩ := bind_eq_ok h
  obtain ⟨a6, ha6, h⟩ := bind_eq_ok h
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have sx : SideStep sc.extra a1 ∧ ∀ pair, pe = some pair → arenaCell a1 b.val = some pair := by
    cases pe with
    | none => cases Result.ok_injective ha1; exact ⟨.same hwf.extra, (fun _ h => nomatch h)⟩
    | some pair =>
      have hb : arenaLen sc.extra < Usize.max := by have := hwf.extraLe; omega
      obtain ⟨st, hc, -⟩ := SideStep.push hwf.extra hb ha1
      exact ⟨st, fun q hq => by cases hq; rw [hpe _ rfl]; exact hc⟩
  have sn : SideStep sc.nats a3 ∧ ∀ v, pn = some v → arenaCell a3 a.val = some v := by
    cases pn with
    | none => cases Result.ok_injective ha3; exact ⟨.same hwf.nats, (fun _ h => nomatch h)⟩
    | some v =>
      have hb : arenaLen sc.nats < Usize.max := by have := hwf.natsLe; omega
      obtain ⟨st, hc, -⟩ := SideStep.push hwf.nats hb ha3
      exact ⟨st, fun q hq => by cases hq; rw [hpn _ rfl]; exact hc⟩
  have ss : SideStep sc.strs a4 ∧ ∀ v, ps = some v → arenaCell a4 a.val = some v := by
    cases ps with
    | none => cases Result.ok_injective ha4; exact ⟨.same hwf.strs, (fun _ h => nomatch h)⟩
    | some v =>
      have hb : arenaLen sc.strs < Usize.max := by have := hwf.strsLe; omega
      obtain ⟨st, hc, -⟩ := SideStep.push hwf.strs hb ha4
      exact ⟨st, fun q hq => by cases hq; rw [hps _ rfl]; exact hc⟩
  have sw : ArenaWF a5 ∧ ArenaExtends sc.wide_masks a5 ∧ arenaLen a5 < 2 ^ 31 := by
    cases pw with
    | none => cases Result.ok_injective ha5; exact ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩
    | some w =>
      have hw := hpw w rfl
      have hb : arenaLen sc.wide_masks < Usize.max := by omega
      obtain ⟨st, -, hl⟩ := SideStep.push hwf.wide_masks hb ha5
      exact ⟨st.wf, st.ext, by omega⟩
  have slv : ArenaWF a2 ∧ ArenaExtends sc.level_args a2 ∧ arenaLen a2 < 2 ^ 31 ∧
      ∀ us, pl = some us → ∃ n : U32, arenaCell a2 (b.val - 1) = some n ∧
        n.val = (UniverseArgs.toList us).length ∧
        ∀ j < (UniverseArgs.toList us).length,
          arenaCell a2 (b.val - 1 + 1 + j) = (UniverseArgs.toList us)[j]? := by
    cases pl with
    | none =>
      cases Result.ok_injective ha2
      exact ⟨hwf.level_args, .refl _, hwf.levelArgsBound, (fun _ h => nomatch h)⟩
    | some us =>
      obtain ⟨hb1, hbound⟩ := hpl us rfl
      obtain ⟨slc, hslc, ha2⟩ := bind_eq_ok ha2
      have hslcv := as_slice_val hslc
      simp only [lift, bind_ok] at ha2
      obtain ⟨l0, hl0, ha2⟩ := bind_eq_ok ha2
      obtain ⟨s2, hs2, ha2⟩ := bind_eq_ok ha2
      cases Result.ok_injective ha2
      have hlen0 : arenaLen sc.level_args < Usize.max := by have := hwf.levelArgsBound; omega
      obtain ⟨hw0, hx0, hl0', hc0, -⟩ := arena_push_wf hwf.level_args hlen0 hl0
      have hk : slc.val.length = (UniverseArgs.toList us).length := by rw [hslcv]
      obtain ⟨hw2, hx2, hl2, hc2⟩ := pack_and_push_loop_spec slc.val.length _ s2 0#usize
        (by simp) (by simp) hw0 (by rw [hl0', hk]; omega) hs2
      simp only at hw2 hx2 hl2 hc2
      refine ⟨hw2, hx0.trans hx2, by rw [hl2, hl0', hk]; omega, fun us' hus' => ?_⟩
      cases hus'
      refine ⟨UScalar.cast .U32 slc.len, ?_, ?_, fun j hj => ?_⟩
      · rw [hb1, Nat.add_sub_cancel]; exact hx2 _ _ hc0
      · have : (UScalar.cast .U32 slc.len).val = slc.len.val := by
          have : slc.len.val ≤ U32.max := by rw [show slc.len.val = slc.val.length by simp [Slice.len], hk]; omega
          scalar_tac
        rw [this]; simp [Slice.len, hk]
      · have := hc2 j (by rw [hk]; exact hj)
        rw [hb1, Nat.add_sub_cancel, ← hl0', this]
        simp [hslcv]
  have hpk : arenaLen sc.packed < Usize.max := Nat.lt_of_lt_of_le hroom hu
  have hcommit := commit_packed (node := node) (val := index)
    (S := { sc with packed := a6, extra := a1, level_args := a2, wide_masks := a5, nats := a3, strs := a4 })
    hwf hival hroom ha6 sx.1 sn.1 ss.1 ⟨slv.1, slv.2.1, slv.2.2.1⟩ sw rfl
    (hdec _ _ _ _ sx.2 (fun us hus => by
        obtain ⟨n, hn, hnl, hcells⟩ := slv.2.2.2 us hus
        obtain ⟨hb1, hbound⟩ := hpl us hus
        exact constLevels_pooled (by simp only; omega) (by simp only; omega) hn hnl hcells)
      sn.2 ss.2)
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨self1, hrec, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hp, he, hl, hw, hn, hs, hf⟩ := record_free_bound_arenas hrec
    obtain ⟨r1, r2, r3, r4⟩ := arenas_transfer hp he hl hw hn hs hf hcommit
    exact ⟨r1, r2, r3, r4, by simp only [termLen]; exact hival,
      keeps_rec hrec ⟨rfl, rfl, rfl, rfl, rfl⟩ (.refl _)⟩
  · cases Result.ok_injective h
    exact ⟨hcommit.1, hcommit.2.1, hcommit.2.2.1, hcommit.2.2.2, by simp only [termLen]; exact hival,
      ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `pack_and_push` (`scope_backend.rs`): the returned handle is the fresh last packed cell, it reads
a node `NodeSame` to `node`, every arena only grows, and `TermStoreWF` is kept. -/
theorem pack_and_push_spec {sc s' : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {i : U32} (hwf : TermStoreWF sc)
    (h : scope_backend.Storage.pack_and_push sc node mt = ok (some i, s')) :
    TermStoreWF s' ∧ TermArenasExtend sc s' ∧ Found s' node i ∧ termLen s' = termLen sc + 1 ∧
      i.val = termLen sc ∧ KeepsCaches sc s' := by
  rw [pack_and_push_split] at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  rcases o with _ | val
  · cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨hval, -, hroom⟩ := next_index_some ho
  rw [hlenv] at hval hroom
  dsimp only at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with ⟨index, kind, a, b, pe, pl, pn, ps⟩ | p
  · have plan := packPlan_spec hwf hst
    dsimp only at h
    obtain ⟨rngv, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rcases s1 with ⟨u, pw, i1⟩ | p
    · exact packPush_spec hwf hval hroom plan (packRange_wide hwf hs1) h
    · cases packRange_inr hs1
      cases Result.ok_injective h
  · cases packPlan_inr hst
    cases Result.ok_injective h

/-- `matches_hint`: an accepted hint holds a node `NodeSame` to the requested one. -/
theorem matches_hint_true {sc : scope_backend.Storage} {id : U32} {node : expr_ast.Node} {leaf : Bool}
    (hwf : TermStoreWF sc) (h : scope_backend.Storage.matches_hint sc id node leaf = ok true) :
    Found sc node id := by
  unfold scope_backend.Storage.matches_hint at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some p =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | false => cases Result.ok_injective h
    | true =>
      have hcell : arenaCell sc.packed (UScalar.cast .Usize id).val = some p := by
        rw [hwf.packed.try_packed_uncached_eq] at ho
        exact Result.ok_injective ho
      rw [cast_usize_val] at hcell
      obtain ⟨old, hold, hsame⟩ := same_packed_true hwf hb
      exact ⟨old, by rw [termCell_eq, hcell]; exact hold, hsame⟩

private theorem find_hinted_loop0_loop0_found (s : scope_backend.Storage) (hash : U64)
    (node : expr_ast.Node) (leaf : Bool) (hwf : TermStoreWF s) :
    ∀ iter out, scope_backend.Storage.find_hinted_loop0_loop0 iter s hash node leaf = ok out →
      ∀ id, out = .inr id → Found s node id := by
  partial_induct scope_backend.Storage.find_hinted_loop0_loop0
  intro loop ih iter out h id hout
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; cases hout
  | some id0 =>
    simp only [lift, bind_ok] at h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    split at h
    · exact ih _ _ h id hout
    · obtain ⟨fp, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true =>
          cases Result.ok_injective h
          cases hout
          exact matches_hint_true hwf hb
        | false => exact ih _ _ h id hout
      · exact ih _ _ h id hout

private theorem find_hinted_loop0_found (s : scope_backend.Storage) (hash : U64) (ib : Bool)
    (node : expr_ast.Node) (leaf : Bool) (hwf : TermStoreWF s) :
    ∀ (next : Option U32) out,
      scope_backend.Storage.find_hinted_loop0 next s hash ib node leaf = ok out →
      ∀ id, out = some id → Found s node id := by
  partial_induct scope_backend.Storage.find_hinted_loop0
  intro loop ih next out h id hout
  cases next with
  | none =>
    split at h
    · obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | none => cases Result.ok_injective h; cases hout
      | some val =>
        simp only [lift, bind_ok] at h
        obtain ⟨iter, _, h⟩ := bind_eq_ok h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases s1 with
        | inl _ => cases Result.ok_injective h; cases hout
        | inr i =>
          cases Result.ok_injective h
          cases hout
          exact find_hinted_loop0_loop0_found _ _ _ _ hwf _ _ hs1 _ rfl
    · cases Result.ok_injective h; cases hout
  | some id0 =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      cases Result.ok_injective h
      cases hout
      exact matches_hint_true hwf hb
    | false =>
      obtain ⟨next1, _, h⟩ := bind_eq_ok h
      exact ih _ _ h id hout

/-- `find_hinted`: a hinted handle holds a node `NodeSame` to the requested one. -/
theorem find_hinted_found {s : scope_backend.Storage} {hash : U64} {ib : Bool}
    {node : expr_ast.Node} {leaf : Bool} {id : U32} (hwf : TermStoreWF s)
    (h : scope_backend.Storage.find_hinted s hash ib node leaf = ok (some id)) :
    Found s node id := by
  unfold scope_backend.Storage.find_hinted at h
  simp only [lift, bind_ok] at h
  obtain ⟨next, _, h⟩ := bind_eq_ok h
  exact find_hinted_loop0_found _ _ _ _ _ hwf _ _ h id rfl

theorem nodeSpec_reuse {sc : scope_backend.Storage} {node : expr_ast.Node} {i : U32}
    (hwf : TermStoreWF sc) (hf : Found sc node i) : NodeSpec sc node (some i, sc) :=
  ⟨hwf, .refl _, hf, fun k h1 h2 => absurd h2 (by omega)⟩

/-- `pack_and_push` returns no handle only on paths that leave the store alone. -/
theorem pack_and_push_none {sc s' : scope_backend.Storage} {node : expr_ast.Node} {mt : scope_backend.Meta}
    (h : scope_backend.Storage.pack_and_push sc node mt = ok (none, s')) : s' = sc := by
  rw [pack_and_push_split] at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  rcases o with _ | val
  · exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  dsimp only at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with ⟨index, kind, a, b, pe, pl, pn, ps⟩ | p
  · dsimp only at h
    obtain ⟨rngv, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rcases s1 with ⟨u, pw, i1⟩ | p
    · exact (packPush_some h).elim
    · cases packRange_inr hs1
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · cases packPlan_inr hst
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- `push_node_slow`: the slow write packs the node at the end, or declines. -/
theorem push_node_slow_spec {sc : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option U32 × scope_backend.Storage} (hwf : TermStoreWF sc)
    (h : scope_backend.Storage.push_node_slow sc node leaf = ok r) : NodeSpec sc node r := by
  unfold scope_backend.Storage.push_node_slow at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some mt =>
    obtain ⟨o', s'⟩ := r
    cases o' with
    | none => exact pack_and_push_none h
    | some i =>
      have hk := pack_and_push_spec hwf h
      exact nodeSpec_of_fresh ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1⟩

theorem nodeSpec_transfer {sc S S' : scope_backend.Storage} {node : expr_ast.Node} {i : U32}
    (hp : S'.packed = S.packed) (he : S'.extra = S.extra) (hl : S'.level_args = S.level_args)
    (hw : S'.wide_masks = S.wide_masks) (hn : S'.nats = S.nats) (hs : S'.strs = S.strs)
    (hf : S'.free_bounds = S.free_bounds)
    (h : NodeSpec sc node (some i, S)) : NodeSpec sc node (some i, S') := by
  obtain ⟨hwf, hx, ⟨old, hold, hsame⟩, hnew⟩ := h
  have hpt : packedTerm S' = packedTerm S := by
    funext p; unfold packedTerm constLevels; simp only [he, hl, hn, hs]
  have hcell : ∀ k, termCell S' k = termCell S k := by
    intro k; rw [termCell_eq, termCell_eq, hp, hpt]
  refine ⟨?_, ?_, ⟨old, (hcell _).trans hold, hsame⟩, by simp only [termLen, hp]; exact hnew⟩
  · obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6⟩ := hwf
    exact ⟨hp ▸ a, he ▸ b, hl ▸ c, hw ▸ d, hn ▸ e, hs ▸ f, hf ▸ g, hp ▸ h1, hp ▸ he ▸ h2,
      hp ▸ hn ▸ h3, hp ▸ hs ▸ h4, hl ▸ h5, hw ▸ h6⟩
  · obtain ⟨a, b, c, d, e, f⟩ := hx
    exact ⟨hp ▸ a, he ▸ b, hl ▸ c, hw ▸ d, hn ▸ e, hs ▸ f⟩

/-- After a returned handle, `Storage::node` records it in the hint table, which no arena reads. -/
private theorem node_tail {sc self2 : scope_backend.Storage} {node : expr_ast.Node} {index : U32}
    {uh : Bool} {hash : U64} {r : Option U32 × scope_backend.Storage}
    (hn : NodeSpec sc node (some index, self2))
    (h : (if uh = true then
            do
            let i1 ← lift (UScalar.cast .U32 hash)
            let th ← scope_backend.TermHints.insert self2.hints i1 index
            ok (some index, { self2 with hints := th })
          else ok (some index, self2)) = ok r) : NodeSpec sc node r := by
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨th, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact nodeSpec_transfer (S := self2) rfl rfl rfl rfl rfl rfl rfl hn
  · cases Result.ok_injective h
    exact hn

/-- `Storage::node` (`scope_backend.rs`): a returned handle reads a node `NodeSame` to the requested
one, every arena only grows, `TermStoreWF` is kept, and the only new handle is the returned one;
returning no handle leaves the store alone. -/
theorem storage_node_spec {sc : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    {r : Option U32 × scope_backend.Storage} (hwf : TermStoreWF sc)
    (h : scope_backend.Storage.node sc node leaf uh = ok r) : NodeSpec sc node r := by
  unfold scope_backend.Storage.node at h
  split at h
  · exact free_variable_spec hwf h
  · obtain ⟨len, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, -, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        rcases ite_ok hsm with ⟨-, hsm⟩ | ⟨-, hsm⟩
        · obtain ⟨ib, -, hsm⟩ := bind_eq_ok hsm
          obtain ⟨o, ho, hsm⟩ := bind_eq_ok hsm
          cases o with
          | none => cases Result.ok_injective hsm
          | some id =>
            cases Sum.inr.inj (Result.ok_injective hsm)
            exact nodeSpec_reuse hwf (find_hinted_found hwf ho)
        · cases Result.ok_injective hsm
      | inl _ =>
        dsimp only at h
        obtain ⟨⟨o, self1⟩, hti, h⟩ := bind_eq_ok h
        have hp := try_push_inline_spec hwf hti
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases o with
        | none =>
          cases (hp : self1 = sc)
          obtain ⟨⟨o1, self2⟩, hslow, hs1⟩ := bind_eq_ok hs1
          have hn := push_node_slow_spec hwf hslow
          cases o1 with
          | none =>
            cases Result.ok_injective hs1
            cases Result.ok_injective h
            exact hn
          | some val =>
            cases Result.ok_injective hs1
            exact node_tail hn h
        | some res =>
          cases res with
          | none =>
            cases (hp : self1 = sc)
            cases Result.ok_injective hs1
            cases Result.ok_injective h
            rfl
          | some val =>
            cases Result.ok_injective hs1
            exact node_tail (nodeSpec_of_push hp) h
    · cases Result.ok_injective h
      rfl

/-- `push_node_slow` leaves the caches alone. -/
theorem push_node_slow_keeps {sc : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option U32 × scope_backend.Storage} (hwf : TermStoreWF sc)
    (h : scope_backend.Storage.push_node_slow sc node leaf = ok r) : KeepsCaches sc r.2 := by
  unfold scope_backend.Storage.push_node_slow at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact .refl _
  | some mt =>
    obtain ⟨o', s'⟩ := r
    cases o' with
    | none => rw [pack_and_push_none h]; exact .refl _
    | some i => exact (pack_and_push_spec hwf h).2.2.2.2.2

/-- `Storage::node` on a node other than a free variable leaves the free-name table, the caches and
the substitution arguments alone. -/
theorem storage_node_keeps {sc : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    {r : Option U32 × scope_backend.Storage} (hwf : TermStoreWF sc) (hnf : ∀ v, node ≠ .Free v)
    (h : scope_backend.Storage.node sc node leaf uh = ok r) : KeepsCaches sc r.2 := by
  unfold scope_backend.Storage.node at h
  split at h
  · rename_i var; exact absurd rfl (hnf var)
  · obtain ⟨len, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, -, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        rcases ite_ok hsm with ⟨-, hsm⟩ | ⟨-, hsm⟩
        · obtain ⟨ib, -, hsm⟩ := bind_eq_ok hsm
          obtain ⟨o, -, hsm⟩ := bind_eq_ok hsm
          cases o with
          | none => cases Result.ok_injective hsm
          | some id => cases Sum.inr.inj (Result.ok_injective hsm); exact .refl _
        · cases Result.ok_injective hsm
      | inl _ =>
        dsimp only at h
        obtain ⟨⟨o, self1⟩, hti, h⟩ := bind_eq_ok h
        have hp := try_push_inline_spec hwf hti
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        have htail : ∀ {self2 : scope_backend.Storage} {index : U32}, KeepsCaches sc self2 →
            (if uh = true then
              do
              let i1 ← lift (UScalar.cast .U32 hash)
              let th ← scope_backend.TermHints.insert self2.hints i1 index
              ok (some index, { self2 with hints := th })
            else ok (some index, self2)) = ok r → KeepsCaches sc r.2 := by
          intro self2 index hk h
          split at h
          · simp only [lift, bind_ok] at h
            obtain ⟨th, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact hk.trans ⟨rfl, rfl, rfl, rfl, rfl⟩
          · cases Result.ok_injective h; exact hk
        cases o with
        | none =>
          cases (hp : self1 = sc)
          obtain ⟨⟨o1, self2⟩, hslow, hs1⟩ := bind_eq_ok hs1
          have hk := push_node_slow_keeps hwf hslow
          cases o1 with
          | none =>
            cases Result.ok_injective hs1
            cases Result.ok_injective h
            exact hk
          | some val =>
            cases Result.ok_injective hs1
            exact htail hk h
        | some res =>
          cases res with
          | none =>
            cases (hp : self1 = sc)
            cases Result.ok_injective hs1
            cases Result.ok_injective h
            exact .refl _
          | some val =>
            cases Result.ok_injective hs1
            exact htail hp.2.2.2.2.2 h
    · cases Result.ok_injective h
      exact .refl _

/-- `Terms::node` (`term.rs`): `Storage::construct` writes the node through `Storage::node`
when its universe levels precede the level arena's end. -/
theorem terms_node_spec {t t' : term.Terms} {node : expr_ast.Node} {i : U32}
    (hwf : TermStoreWF t.scope) (h : term.Terms.node t node = ok (i, t')) :
    t'.u = t.u ∧ NodeSpec t.scope node (some i, t'.scope) := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    obtain ⟨b, _, hc⟩ := bind_eq_ok hc
    split at hc
    · obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
      exact ⟨rfl, storage_node_spec hwf hc⟩
    · cases Result.ok_injective hc


end Layered.Terms
