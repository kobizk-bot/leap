import Layered.Check.Unwind
import Layered.Nbe.StoreLifecycle

/-!
# Value Arena Allocation and Hash-Consed Primitives (`AllocationBE`)

Route-independent physical and reading-layer specifications for the core NBE allocation and
hash-consing primitives at pin `9f5a5d8b4d` (`src/nbe.rs`):
- Sentinel-free `table.Table.{get, probe}` lookup lemmas (`table_get_has'`, `probe_found_has`);
- `EngineRd`, `Reads.spine_zero`, and `StoreExtends` combinators (append-only arenas, memo writes,
  cache updates);
- `nbe_id_spec`, `push_spec`, and `view_{spec, val_spec, spine_spec, args_spec}`;
- Route-independent hash-consing invariants (`SortTableOK`, `VarsTableOK`, `HeadsTableOK`,
  `NatIdsOK`, `ListTablesOK`, `LiteralsMapOK`), monotonicity under `StoreExtends`, and
  initialization from `StorePostInit`;
- Complete physical + reading specs for `nbe.Engine.{sort, fresh, nat, nat_predecessor, list,
  constant, named, literal}`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-! ### 1. Unconditional Table Lookup Helpers -/

theorem table_get_loop_ne_max {T : Type} (t : table.Table T) (key : U64) (mask : Usize) :
    ∀ i v, table.Table.get_loop t key mask i (memoKeyWords key) = ok (some v) →
      key ≠ core.num.U64.MAX := by
  partial_induct table.Table.get_loop
  intro loop ih i v h hmax
  subst hmax
  obtain ⟨slot, _, h⟩ := bind_eq_ok h
  simp only [memo_key_words_empty, table_key_eq, bind_ok, decide_eq_true_eq] at h
  obtain ⟨step, hs, h⟩ := bind_eq_ok h
  split at hs
  · cases Result.ok_injective hs
    cases Result.ok_injective h
  · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    rw [← memo_key_words_empty] at h
    exact ih _ _ h rfl

/-- `table.Table.get` returning `some v` unconditionally yields `TableHas t key v`
(a sentinel `U64.MAX` key matches `table.EMPTY` first and always returns `none`). -/
theorem table_get_has' {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}
    {t : table.Table T} {key : U64} {v : T}
    (h : table.Table.get C D t key = ok (some v)) :
    TableHas t key v := by
  have hne : key ≠ core.num.U64.MAX := by
    unfold table.Table.get at h
    split at h
    · cases Result.ok_injective h
    · obtain ⟨mask, _, h⟩ := bind_eq_ok h
      obtain ⟨home, _, h⟩ := bind_eq_ok h
      simp only [memo_key_words_read, bind_ok] at h
      exact table_get_loop_ne_max t key mask home v h
  exact table_get_has hne h

theorem table_probe_loop_found_ne_max {T : Type} (t : table.Table T) (key : U64) (mask : Usize) :
    ∀ i v, table.Table.probe_loop t mask i (memoKeyWords key) = ok (table.Probe.Found v) →
      key ≠ core.num.U64.MAX := by
  partial_induct table.Table.probe_loop
  intro loop ih i v h hmax
  subst hmax
  obtain ⟨slot, _, h⟩ := bind_eq_ok h
  simp only [memo_key_words_empty, table_key_eq, bind_ok, decide_eq_true_eq] at h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact ih _ _ h rfl

/-- `table.Table.probe` returning `Found v` unconditionally yields `TableHas t key v`. -/
theorem probe_found_has {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}
    {t t' : table.Table T} {key : U64} {v : T}
    (h : table.Table.probe C D t key = ok (table.Probe.Found v, t')) :
    TableHas t key v := by
  have hne : key ≠ core.num.U64.MAX := by
    unfold table.Table.probe at h
    obtain ⟨t1, _, h⟩ := bind_eq_ok h
    obtain ⟨mask, _, h⟩ := bind_eq_ok h
    obtain ⟨home, _, h⟩ := bind_eq_ok h
    simp only [memo_key_words_read, bind_ok] at h
    obtain ⟨p', hp', h⟩ := bind_eq_ok h
    obtain ⟨hpEq, _⟩ := Prod.mk.inj (Result.ok_injective h)
    subst hpEq
    exact table_probe_loop_found_ne_max t1 key mask home v hp'
  obtain ⟨hsub, hfound⟩ := probe_has h
  exact hsub _ _ (hfound v rfl hne)

/-! ### 2. `EngineRd`, `Reads.spine_zero`, and `StoreExtends` Combinators -/

/-- The reading context of an `nbe.Engine`. -/
abbrev EngineRd (e : nbe.Engine) : Rd := ⟨e.s, e.env⟩

theorem val_slot_lt_max {R : Rd} {v : nbe.V} {x : nbe.Val}
    (ready : StoreClearable R.s) (present : R.slotVal v = some x) : v.val < U32.max := by
  unfold Rd.slotVal at present
  obtain ⟨slot, lookup, _⟩ := Option.map_eq_some_iff.mp present
  exact (List.getElem?_eq_some_iff.mp lookup).1.trans_le ready.valsBound

theorem val_read_lt_max {R : Rd} {v : nbe.V} {x : CVal}
    (ready : StoreClearable R.s) (reads : ReadsVal R v x) : v.val < U32.max := by
  cases reads <;> exact val_slot_lt_max ready ‹_›

theorem env_slot_lt_max {R : Rd} {id : nbe.EnvId} {node : Rd.EnvCore}
    (ready : StoreClearable R.s) (present : R.envAt id = some node) : id.val < U32.max := by
  unfold Rd.envAt at present
  obtain ⟨entry, lookup, _⟩ := Option.map_eq_some_iff.mp present
  exact (List.getElem?_eq_some_iff.mp lookup).1.trans_le ready.envsBound

theorem list_read_lt_max {R : Rd} {id : nbe.List} {levels : List Lvl}
    (ready : StoreClearable R.s) (reads : R.LvlsReads id levels) : id.val < U32.max :=
  let ⟨_, lookup, _⟩ := reads
  (List.getElem?_eq_some_iff.mp lookup).1.trans_le ready.listsBound

/-- Any zero-length spine slot at `0#u32` reads as the empty argument list `[]`. -/
theorem Reads.spine_zero {R : Rd} {st : Std.U32}
    (h0 : R.s.spines.val[0]? = some { start := st, len := 0#u32 }) :
    Reads R .spine 0#u32 [] :=
  Reads.spine (vs := []) h0 rfl rfl (fun _ hi => by cases hi) (fun _ hi => by cases hi)

theorem list_getElem?_append_left_some {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : (xs ++ ys)[i]? = some x := by
  have hlt : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  rw [List.getElem?_append_left hlt]
  exact h

theorem StoreExtends.of_vals_append {s s' : nbe.Store} {env : env.Environment} {extra : List nbe.Slot}
    (hvals : s'.vals.val = s.vals.val ++ extra)
    (hu : s'.u = s.u) (henvs : s'.envs = s.envs)
    (hspines : s'.spines = s.spines) (hsa : s'.spine_args = s.spine_args)
    (hfv : s'.frame_values = s.frame_values) (hlists : s'.lists = s.lists)
    (hnats : s'.nats = s.nats) (hsubsts : s'.substs = s.substs) (hlocals : s'.locals = s.locals) :
    StoreExtends ⟨s, env⟩ ⟨s', env⟩ where
  levels := by rw [hu]; exact fun _ _ h => h
  vals := fun v x hv => by
    simp only [Rd.slotVal, hvals] at hv ⊢
    rcases Option.map_eq_some_iff.mp hv with ⟨sl, hsl, rfl⟩
    rw [list_getElem?_append_left_some hsl]; rfl
  envs := by simp only [Rd.envAt, henvs]; exact fun _ _ h => h
  spines := by rw [hspines]; exact fun _ _ h => h
  spine_args := by rw [hsa]; exact fun _ _ h => h
  frame_values := by rw [hfv]; exact fun _ _ h => h
  lists := by rw [hlists]; exact fun _ _ h => h
  nats := by rw [hnats]; exact fun _ _ h => h
  substs := by rw [hsubsts]; exact fun _ _ h => h
  locals := by rw [hlocals]; exact fun _ _ h => h

theorem StoreExtends.of_nats_append {s s' : nbe.Store} {env : env.Environment}
    {extra : List (alloc.sync.Arc num_bigint.biguint.BigUint)}
    (hnats : s'.nats.val = s.nats.val ++ extra)
    (hu : s'.u = s.u) (hvals : s'.vals = s.vals) (henvs : s'.envs = s.envs)
    (hspines : s'.spines = s.spines) (hsa : s'.spine_args = s.spine_args)
    (hfv : s'.frame_values = s.frame_values) (hlists : s'.lists = s.lists)
    (hsubsts : s'.substs = s.substs) (hlocals : s'.locals = s.locals) :
    StoreExtends ⟨s, env⟩ ⟨s', env⟩ where
  levels := by rw [hu]; exact fun _ _ h => h
  vals := by simp only [Rd.slotVal, hvals]; exact fun _ _ h => h
  envs := by simp only [Rd.envAt, henvs]; exact fun _ _ h => h
  spines := by rw [hspines]; exact fun _ _ h => h
  spine_args := by rw [hsa]; exact fun _ _ h => h
  frame_values := by rw [hfv]; exact fun _ _ h => h
  lists := by rw [hlists]; exact fun _ _ h => h
  nats := fun _ _ h => by rw [hnats]; exact list_getElem?_append_left_some h
  substs := by rw [hsubsts]; exact fun _ _ h => h
  locals := by rw [hlocals]; exact fun _ _ h => h

theorem StoreExtends.of_lists_append {s s' : nbe.Store} {env : env.Environment}
    {extra : List (Slice Std.U32)}
    (hlists : s'.lists.val = s.lists.val ++ extra)
    (hu : s'.u = s.u) (hvals : s'.vals = s.vals) (henvs : s'.envs = s.envs)
    (hspines : s'.spines = s.spines) (hsa : s'.spine_args = s.spine_args)
    (hfv : s'.frame_values = s.frame_values) (hnats : s'.nats = s.nats)
    (hsubsts : s'.substs = s.substs) (hlocals : s'.locals = s.locals) :
    StoreExtends ⟨s, env⟩ ⟨s', env⟩ where
  levels := by rw [hu]; exact fun _ _ h => h
  vals := by simp only [Rd.slotVal, hvals]; exact fun _ _ h => h
  envs := by simp only [Rd.envAt, henvs]; exact fun _ _ h => h
  spines := by rw [hspines]; exact fun _ _ h => h
  spine_args := by rw [hsa]; exact fun _ _ h => h
  frame_values := by rw [hfv]; exact fun _ _ h => h
  lists := fun _ _ h => by rw [hlists]; exact list_getElem?_append_left_some h
  nats := by rw [hnats]; exact fun _ _ h => h
  substs := by rw [hsubsts]; exact fun _ _ h => h
  locals := by rw [hlocals]; exact fun _ _ h => h

theorem StoreExtends.of_same_arenas {s s' : nbe.Store} {env : env.Environment}
    (hu : s'.u = s.u) (hvals : s'.vals = s.vals) (henvs : s'.envs = s.envs)
    (hspines : s'.spines = s.spines) (hsa : s'.spine_args = s.spine_args)
    (hfv : s'.frame_values = s.frame_values) (hlists : s'.lists = s.lists)
    (hnats : s'.nats = s.nats) (hsubsts : s'.substs = s.substs) (hlocals : s'.locals = s.locals) :
    StoreExtends ⟨s, env⟩ ⟨s', env⟩ where
  levels := by rw [hu]; exact fun _ _ h => h
  vals := by simp only [Rd.slotVal, hvals]; exact fun _ _ h => h
  envs := by simp only [Rd.envAt, henvs]; exact fun _ _ h => h
  spines := by rw [hspines]; exact fun _ _ h => h
  spine_args := by rw [hsa]; exact fun _ _ h => h
  frame_values := by rw [hfv]; exact fun _ _ h => h
  lists := by rw [hlists]; exact fun _ _ h => h
  nats := by rw [hnats]; exact fun _ _ h => h
  substs := by rw [hsubsts]; exact fun _ _ h => h
  locals := by rw [hlocals]; exact fun _ _ h => h

theorem StoreExtends.of_memo_write {s s' : nbe.Store} {env : env.Environment}
    (hvals : ∀ v x, (Rd.mk s env).slotVal v = some x → (Rd.mk s' env).slotVal v = some x)
    (hu : s'.u = s.u) (henvs : s'.envs = s.envs)
    (hspines : s'.spines = s.spines) (hsa : s'.spine_args = s.spine_args)
    (hfv : s'.frame_values = s.frame_values) (hlists : s'.lists = s.lists)
    (hnats : s'.nats = s.nats) (hsubsts : s'.substs = s.substs) (hlocals : s'.locals = s.locals) :
    StoreExtends ⟨s, env⟩ ⟨s', env⟩ where
  levels := by rw [hu]; exact fun _ _ h => h
  vals := hvals
  envs := by simp only [Rd.envAt, henvs]; exact fun _ _ h => h
  spines := by rw [hspines]; exact fun _ _ h => h
  spine_args := by rw [hsa]; exact fun _ _ h => h
  frame_values := by rw [hfv]; exact fun _ _ h => h
  lists := by rw [hlists]; exact fun _ _ h => h
  nats := by rw [hnats]; exact fun _ _ h => h
  substs := by rw [hsubsts]; exact fun _ _ h => h
  locals := by rw [hlocals]; exact fun _ _ h => h

/-! ### 3. Core Helpers: `nbe.id`, `Vec.push`, `HashMap` Lawful Lookups, `Engine.push`, `View` -/

theorem cast_u32_usize_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  change (x.bv.setWidth System.Platform.numBits).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hb : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have hbits := System.Platform.numBits_eq
  rcases hbits with hbits | hbits <;> rw [hbits]
  · exact Nat.mod_eq_of_lt hb
  · exact Nat.mod_eq_of_lt (by omega)

theorem from_u64_u32_val (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  change (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hb : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem slice_index_usize_eq {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

theorem nbe_id_spec {len : Std.Usize} {id : Std.U32} (h : nbe.id len = ok id) :
    id.val = len.val ∧ id.val < U32.max := by
  unfold nbe.id at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => exact absurd h (by simp)
  | Ok i =>
    obtain ⟨stuck, hstuck, h⟩ := bind_eq_ok h
    unfold massert at h
    split at h
    · rename_i hlt
      simp only [bind_ok] at h
      cases Result.ok_injective h
      have hcast : id.val = len.val := by
        unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
          core.num.tryFromUScalar at hr
        split at hr
        · rename_i hle
          have hok := core.result.Result.Ok.inj (Result.ok_injective hr)
          rw [← hok]
          change (len.bv.setWidth 32).toNat = len.bv.toNat
          rw [BitVec.toNat_setWidth]
          have hle' : len.bv.toNat < 2 ^ 32 := by
            have : len.val ≤ UScalar.max UScalarTy.U32 := hle
            scalar_tac
          exact Nat.mod_eq_of_lt hle'
        · cases Result.ok_injective hr
      have hltNat : id.val < stuck.val := hlt
      exact ⟨hcast, by scalar_tac⟩
    · exact absurd h (by simp)

theorem vec_push_eq {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (hp : alloc.vec.Vec.push v x = ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at hp
  dsimp only at hp
  split at hp
  · cases Result.ok_injective hp
    simp [alloc.vec.Vec.from_val]
  · exact absurd hp (by simp)

/-- `nbe.Engine.push` appends a fresh slot to `s.vals`, preserves all other fields,
`StoreClearable`, and `StoreExtends`, and makes `slotVal v = some val`. -/
theorem push_spec {e e' : nbe.Engine} {val : nbe.Val} {v : nbe.V}
    (h : nbe.Engine.push e val = ok (v, e')) :
    v.val = e.s.vals.val.length ∧
    e'.s.vals.val = e.s.vals.val ++ [{ val := val, whnf_or_domain := nbe.NONE, red := nbe.NONE }] ∧
    (EngineRd e').slotVal v = some val ∧
    e' = { e with s := { e.s with vals := e'.s.vals } } ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    (StoreClearable e.s → StoreClearable e'.s) := by
  unfold nbe.Engine.push at h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨id, hid, h⟩ := bind_eq_ok h
  obtain ⟨vs, hvs, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hidVal := nbe_id_spec hid
  have hid' : id.val = e.s.vals.val.length := hidVal.1
  have hvs' : vs.val = e.s.vals.val ++ [{ val := val, whnf_or_domain := nbe.NONE, red := nbe.NONE }] :=
    vec_push_eq hvs
  have hslot : (EngineRd { e with s := { e.s with vals := vs } }).slotVal id = some val := by
    simp [Rd.slotVal, hvs', hid']
  have hext : StoreExtends (EngineRd e) (EngineRd { e with s := { e.s with vals := vs } }) :=
    StoreExtends.of_vals_append hvs' rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨hid', hvs', hslot, rfl, hext, fun hcl => ?_⟩
  have hvsBound : vs.val.length ≤ U32.max := by rw [hvs']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hvsNonempty : vs.val ≠ [] := by simp [hvs']
  exact { hcl with valsBound := hvsBound, initialized := fun hs => ⟨hvsNonempty, (hcl.initialized hs).2⟩ }

theorem push_slot_bound {e e' : nbe.Engine} {val : nbe.Val} {v : nbe.V}
    (h : nbe.Engine.push e val = ok (v, e')) : v.val < U32.max := by
  unfold nbe.Engine.push at h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨id, allocated, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
  exact (nbe_id_spec allocated).2

theorem view_spec {e : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view e = ok vw) :
    vw.t = e.t ∧ vw.s = e.s ∧ vw.packed = e.packed ∧ vw.extra = e.extra ∧
    vw.env = e.env ∧ vw.decl_meta = e.decl_meta ∧ vw.known = e.known := by
  unfold nbe.Engine.view at h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem view_val_spec {vw : nbe.View} {v : nbe.V} {val : nbe.Val}
    (h : nbe.View.val vw v = ok val) :
    (Rd.mk vw.s vw.env).slotVal v = some val := by
  unfold nbe.View.val at h
  simp only [lift, bind_ok] at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hidx := vec_index hsl
  rw [cast_u32_usize_val] at hidx
  simp [Rd.slotVal, hidx]

theorem view_spine_spec {vw : nbe.View} {v : nbe.V} {head : nbe.Head} {sp : Std.U32}
    (h : nbe.View.spine vw v = ok (head, sp)) :
    (Rd.mk vw.s vw.env).slotVal v = some (.Neutral head sp) := by
  unfold nbe.View.spine at h
  obtain ⟨val, hval, h⟩ := bind_eq_ok h
  cases val with
  | Neutral h' sp' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact view_val_spec hval
  | _ => exact absurd h (by simp)

theorem usize_wrapping_add_index_val {α : Type} {a b sum : Usize}
    {slots : alloc.vec.Vec α} {value : α}
    (h : lift (Usize.wrapping_add a b) = ok sum)
    (entry : slots.val[a.val + b.val]? = some value) :
    sum.val = a.val + b.val := by
  rw [← Result.ok_injective h]
  exact Leap.Refinement.Models.usize_wrapping_add_val a b
    ((Nat.le_of_lt (List.getElem?_eq_some_iff.mp entry).1).trans slots.slice.property)

theorem spine_end_val {spine : nbe.Spine} {last : Usize}
    (h : nbe.Spine.«end» spine = ok last) :
    last.val = spine.start.val + spine.len.val := by
  unfold nbe.Spine.«end» at h
  simp only [lift, bind_ok] at h
  obtain ⟨index, added, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rw [cast_u32_usize_val]
  exact Leap.Refinement.Models.uscalar_checked_add_expect_val added

theorem view_args_spec {vw : nbe.View} {sp : Std.U32} {sl : Slice nbe.V}
    (h : nbe.View.args vw sp = ok sl) :
    ∃ node, vw.s.spines.val[sp.val]? = some node ∧
      sl.val.length = node.len.val ∧
      ∀ (i : Nat) (hi : i < sl.val.length),
        vw.s.spine_args.val[node.start.val + i]? = some (sl.val[i]'hi) := by
  unfold nbe.View.args at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  obtain ⟨i2, hend, h⟩ := bind_eq_ok h
  have hendVal := spine_end_val hend
  have hsp : vw.s.spines.val[sp.val]? = some node := by
    have hidx := vec_index hnode
    rwa [cast_u32_usize_val] at hidx
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hle
    cases Result.ok_injective h
    have hst : (UScalar.cast .Usize node.start).val = node.start.val := cast_u32_usize_val node.start
    have hslVal : vw.s.spine_args.slice.val = vw.s.spine_args.val := rfl
    have hle2 : node.start.val + node.len.val ≤ vw.s.spine_args.val.length := by
      have h2 := hle.2
      change i2.val ≤ vw.s.spine_args.val.length at h2
      rw [hendVal] at h2
      exact h2
    refine ⟨node, hsp, ?_, ?_⟩
    · simp only [Slice.from_val, hst, hendVal, hslVal, List.slice, List.length_take, List.length_drop]
      omega
    · intro i hi
      have hi' : i < (List.slice (UScalar.cast .Usize node.start).val i2.val
          vw.s.spine_args.slice.val).length := by simpa only [Slice.from_val] using hi
      have hilt : i < node.len.val := by
        simp only [hst, hendVal, hslVal, List.slice, List.length_take, List.length_drop] at hi'
        omega
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      simp only [Slice.from_val, List.slice, hst, hendVal, hslVal, List.getElem_take, List.getElem_drop]
  · exact absurd h (by simp)

/-! ### 4. Lawful Key Equality & Borrow Lemmas for NBE HashMaps -/

private theorem eq_spec_biguint :
    KernelModel.EqSpec num_bigint.biguint.BigUint.Insts.CoreCmpEq := by
  intro k q
  cases k with | mk a =>
  cases q with | mk b =>
  by_cases h : a = b <;>
    simp [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq, h]

private theorem eq_spec_arc_biguint :
    KernelModel.EqSpec (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global
      num_bigint.biguint.BigUint.Insts.CoreCmpEq) := by
  intro k q
  exact eq_spec_biguint k q

private theorem u32_list_zip_allM (f : U32 × U32 → Result Bool)
    (hf : ∀ x y, f (x, y) = ok (decide (x = y))) :
    ∀ (a b : List U32), a.length = b.length →
    List.allM f (a.zip b) = ok (decide (a = b))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hl => by
    simp only [List.zip_cons_cons, List.allM, hf]
    change (Std.bind (ok (decide (x = y))) _) = _
    rw [bind_ok]
    by_cases h : x = y
    · subst h
      simp only [decide_true]
      exact (u32_list_zip_allM f hf xs ys (by simpa using hl)).trans (by simp)
    · simp [h, Pure.pure]

private theorem eq_spec_slice_u32 :
    KernelModel.EqSpec (Slice.Insts.CoreCmpEq core.cmp.EqU32) := by
  intro k q
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 k q = _
  unfold core.slice.cmp.PartialEqSlice.eq
  by_cases hlen : k.val.length = q.val.length
  · rw [ite_eq_left hlen, u32_list_zip_allM _ ?_ k.val q.val hlen]
    · by_cases h : k = q
      · subst h; simp
      · have hv : k.val ≠ q.val := fun heq => h (Slice.ext k q heq)
        simp [h, hv]
    · intro x y
      by_cases h : x = y <;> simp [liftFun2, h]
  · rw [ite_eq_right hlen]
    have hne : k ≠ q := fun heq => hlen (congrArg (fun s => s.val.length) heq)
    simp [hne]

private theorem eq_spec_box_slice_u32 :
    KernelModel.EqSpec (Box.Insts.CoreCmpEq alloc.alloc.Global
      (Slice.Insts.CoreCmpEq core.cmp.EqU32)) := by
  intro k q
  exact eq_spec_slice_u32 k q

theorem borrow_spec_u32 :
    KernelModel.BorrowSpec (core.borrow.Borrow.Blanket Std.U32) core.cmp.EqU32 id :=
  ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩

private theorem borrow_spec_arc_biguint :
    KernelModel.BorrowSpec (core.borrow.BorrowArc num_bigint.biguint.BigUint)
      num_bigint.biguint.BigUint.Insts.CoreCmpEq id :=
  ⟨fun _ => rfl, eq_spec_biguint⟩

private theorem borrow_spec_box_slice_u32 :
    KernelModel.BorrowSpec (Box.Insts.CoreBorrowBorrow (Slice Std.U32) alloc.alloc.Global)
      (Slice.Insts.CoreCmpEq core.cmp.EqU32) id :=
  ⟨fun _ => rfl, eq_spec_slice_u32⟩

private theorem hashmap_get_some_mem {K V S A Q H : Type}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    {borrow : core.borrow.Borrow K Q} {hashQ : core.hash.Hash Q} {eqQ : core.cmp.Eq Q}
    {view : K → Q} (hb : KernelModel.BorrowSpec borrow eqQ view)
    {m : std.collections.hash.map.HashMap K V S A} {q : Q} {v : V}
    (h : std.collections.hash.map.HashMap.get eqK hashK build borrow hashQ eqQ m q = ok (some v)) :
    ∃ k, view k = q ∧ (k, v) ∈ m.contents.entries := by
  have hsp := KernelModel.map_get_spec eqK hashK build borrow hashQ eqQ view hb m q
  rw [h, WP.spec_ok] at hsp
  rcases Option.map_eq_some_iff.mp hsp.symm with ⟨⟨k, v'⟩, hfind, rfl⟩
  exact ⟨k, by simpa using List.find?_some hfind, List.mem_of_find?_eq_some hfind⟩

theorem hashmap_insert_entries_mem {K V S A H : Type}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    (hEq : KernelModel.EqSpec eqK)
    {m m' : std.collections.hash.map.HashMap K V S A} {old : Option V} {k : K} {v : V}
    (h : std.collections.hash.map.HashMap.insert eqK hashK build m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries := by
  unfold std.collections.hash.map.HashMap.insert at h
  rw [KernelModel.search_identity eqK hEq m.contents k] at h
  simp only [bind_ok] at h
  generalize hf : m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) = found at h
  have hput : KernelModel.withContents m (m.contents.put k v) = ok m' := by
    cases found with
    | none =>
      obtain ⟨m'', hm'', hok⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
      exact hm''
    | some p =>
      have hk : p.1 = k := KernelModel.find_key _ _ _ hf
      dsimp only at h
      rw [hk] at h
      obtain ⟨m'', hm'', hok⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
      exact hm''
  unfold KernelModel.withContents at hput
  split at hput
  · cases Result.ok_injective hput
    intro k' v' hmem
    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase,
      List.mem_cons, Prod.mk.injEq, List.mem_filter] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨hmem', _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr hmem'
  · exact absurd hput (by simp)

private theorem clone_list_u32 :
    ∀ (xs : List Std.U32), StdModel.cloneList core.clone.CloneU32 xs = ok ⟨xs, rfl⟩
  | [] => rfl
  | x :: xs => by
    simp [StdModel.cloneList, core.clone.CloneU32, core.clone.impls.CloneU32.clone,
      clone_list_u32 xs]

private theorem box_slice_from_u32 (s : Slice Std.U32) :
    core.convert.IntoFrom.into (BoxSlice.Insts.CoreConvertFromShared0Slice core.clone.CloneU32) s =
      ok s := by
  unfold core.convert.IntoFrom.into BoxSlice.Insts.CoreConvertFromShared0Slice
    BoxSlice.Insts.CoreConvertFromShared0Slice.from
  dsimp only
  rw [clone_list_u32 s.val]
  simp only [bind_ok]
  apply congrArg ok
  apply Slice.ext
  exact Slice.from_val _ _

/-! ### 5. Route-Independent Hash-Consing Table Invariants -/

/-- Every entry `(k, v)` in `s.sorts` caches a `Val.Sort l` with `k.val = l.val`. -/
def SortTableOK (R : Rd) : Prop :=
  ∀ k v, TableHas R.s.sorts k v → ∃ l : Std.U32, k.val = l.val ∧ R.slotVal v = some (.«Sort» l)

/-- Every entry `(k, v)` in `s.vars` caches a `Val.Neutral (.Var lv ty) 0#u32` for `pack lv ty = k`. -/
def VarsTableOK (R : Rd) : Prop :=
  ∀ k v lv ty, table.pack lv ty = ok k → TableHas R.s.vars k v →
    R.slotVal v = some (.Neutral (.Var lv ty) 0#u32)

/-- `dm` agrees with `env` on `nbe.View.class` (trivially true when `dm.val = []`). -/
def DeclMetaClassAgrees (dm : Slice env.DeclMeta) (env : env.Environment) : Prop :=
  ∀ vw1 vw2 n, vw1.env = env → vw1.decl_meta = dm →
    vw2.env = env → vw2.decl_meta.val = [] →
    nbe.View.class vw1 n = nbe.View.class vw2 n

/-- Every entry `(k, v)` in `s.heads` caches a `Val.Neutral (.Const n ls c) 0#u32` for a name `n`
declared in `R.environment`, whose class `c` matches `nbe.View.class` on `R.environment`. -/
def HeadsTableOK (R : Rd) : Prop :=
  ∀ k v n ls, table.pack n ls = ok k → TableHas R.s.heads k v →
    ∃ c, R.slotVal v = some (.Neutral (.Const n ls c) 0#u32) ∧
      (∀ vw, vw.env = R.environment → vw.decl_meta.val = [] → nbe.View.class vw n = ok c) ∧
      env.Environment.contains_decl R.environment n = ok true

/-- Every entry `(b, v)` in `s.nat_ids` caches a `Val.Nat i` reading as `b.val`. -/
def NatIdsOK (R : Rd) : Prop :=
  ∀ b v, (b, v) ∈ R.s.nat_ids.contents.entries →
    ∃ i, R.slotVal v = some (.Nat i) ∧ R.NatAt i b.val

/-- The level-list interning tables (`lists[0]`, `list1`, `list2`, `list_ids`) match `s.lists`. -/
structure ListTablesOK (R : Rd) : Prop where
  empty : R.s.lists.val[0]? = some emptyU32Slice
  list1 : ∀ k l (a : Std.U32), k.val = a.val → TableHas R.s.list1 k l →
    ∃ sl, R.s.lists.val[l.val]? = some sl ∧ sl.val = [a]
  list2 : ∀ k l (a b : Std.U32), table.pack a b = ok k → TableHas R.s.list2 k l →
    ∃ sl, R.s.lists.val[l.val]? = some sl ∧ sl.val = [a, b]
  list_ids : ∀ k l, (k, l) ∈ R.s.list_ids.contents.entries →
    ∃ sl, R.s.lists.val[l.val]? = some sl ∧ sl.val = k.val

/-- Handle `id` in `e` reads as a `PackedKind.Nat` literal with value `n` via
`nbe.Engine.view`, `nbe.View.impl.packed`, and `scope_backend.Storage.nat_literal_at`. -/
def EngineNatLit (e : nbe.Engine) (id : Std.U32) (n : num_bigint.biguint.BigUint) : Prop :=
  ∃ vw p st idx, nbe.Engine.view e = ok vw ∧ nbe.View.impl.packed vw id = ok p ∧
    scope_backend.PackedNode.impl.kind p = ok .Nat ∧
    term.Terms.Insts.CoreOpsDerefDerefStorage.deref e.t = ok st ∧
    scope_backend.PackedNode.unary p = ok idx ∧
    scope_backend.Storage.nat_literal_at st idx = ok n

/-- Every entry `(id, v)` in `s.literals` caches either the `Val.Nat` of a `Nat` literal or `Val.Str id`. -/
def LiteralsMapOK (e : nbe.Engine) : Prop :=
  ∀ id v, (id, v) ∈ e.s.literals.contents.entries →
    (∃ n i, EngineNatLit e id n ∧
      (EngineRd e).slotVal v = some (.Nat i) ∧ (EngineRd e).NatAt i n.val) ∨
    (EngineRd e).slotVal v = some (.Str id)

theorem StorePostInit.sortTableOK {s : nbe.Store} {env : env.Environment} (h : StorePostInit s) :
    SortTableOK ⟨s, env⟩ :=
  fun _ _ ht => absurd ht (h.empty.sorts _ _)

theorem StorePostInit.varsTableOK {s : nbe.Store} {env : env.Environment} (h : StorePostInit s) :
    VarsTableOK ⟨s, env⟩ :=
  fun _ _ _ _ _ ht => absurd ht (h.empty.vars _ _)

theorem StorePostInit.headsTableOK {s : nbe.Store} {env : env.Environment} (h : StorePostInit s) :
    HeadsTableOK ⟨s, env⟩ :=
  fun _ _ _ _ _ ht => absurd ht (h.empty.heads _ _)

theorem StorePostInit.natIdsOK {s : nbe.Store} {env : env.Environment} (h : StorePostInit s) :
    NatIdsOK ⟨s, env⟩ := by
  intro b v hmem; rw [h.empty.nat_ids] at hmem; cases hmem

theorem StorePostInit.listTablesOK {s : nbe.Store} {env : env.Environment} (h : StorePostInit s) :
    ListTablesOK ⟨s, env⟩ where
  empty := by simp [h.lists]
  list1 := fun _ _ _ _ ht => absurd ht (h.empty.list1 _ _)
  list2 := fun _ _ _ _ _ ht => absurd ht (h.empty.list2 _ _)
  list_ids := fun k l hmem => by
    obtain ⟨rfl, rfl⟩ := h.list_ids_empty_only k l hmem
    exact ⟨emptyU32Slice, by simp [h.lists], rfl⟩

theorem StorePostInit.literalsMapOK {e : nbe.Engine} (h : StorePostInit e.s) :
    LiteralsMapOK e := by
  intro id v hmem; rw [h.empty.literals] at hmem; cases hmem

theorem StorePostInit.spine_zero {s : nbe.Store} {env : env.Environment} (h : StorePostInit s) :
    Reads ⟨s, env⟩ .spine 0#u32 [] :=
  Reads.spine_zero (st := 0#u32) (by simp [h.spines])

theorem SortTableOK.mono {R R' : Rd} (h : SortTableOK R) (hext : StoreExtends R R')
    (ht : ∀ k v, TableHas R'.s.sorts k v → TableHas R.s.sorts k v) : SortTableOK R' :=
  fun k v hk => let ⟨l, hl, hv⟩ := h k v (ht k v hk); ⟨l, hl, hext.vals v _ hv⟩

theorem VarsTableOK.mono {R R' : Rd} (h : VarsTableOK R) (hext : StoreExtends R R')
    (ht : ∀ k v, TableHas R'.s.vars k v → TableHas R.s.vars k v) : VarsTableOK R' :=
  fun k v lv ty hp hk => hext.vals v _ (h k v lv ty hp (ht k v hk))

theorem HeadsTableOK.mono {R R' : Rd} (h : HeadsTableOK R) (hext : StoreExtends R R')
    (henv : R'.environment = R.environment)
    (ht : ∀ k v, TableHas R'.s.heads k v → TableHas R.s.heads k v) : HeadsTableOK R' := by
  intro k v n ls hp hk
  obtain ⟨c, hv, hc, hd⟩ := h k v n ls hp (ht k v hk)
  exact ⟨c, hext.vals v _ hv, fun vw hvw hdm => hc vw (hvw.trans henv) hdm, by rw [henv]; exact hd⟩

theorem NatIdsOK.mono {R R' : Rd} (h : NatIdsOK R) (hext : StoreExtends R R')
    (hm : ∀ b v, (b, v) ∈ R'.s.nat_ids.contents.entries → (b, v) ∈ R.s.nat_ids.contents.entries) :
    NatIdsOK R' := by
  intro b v hmem
  obtain ⟨i, hv, ⟨bn, hbn, hval⟩⟩ := h b v (hm b v hmem)
  exact ⟨i, hext.vals v _ hv, bn, hext.nats _ _ hbn, hval⟩

theorem ListTablesOK.mono {R R' : Rd} (h : ListTablesOK R) (hext : StoreExtends R R')
    (h1 : ∀ k l, TableHas R'.s.list1 k l → TableHas R.s.list1 k l)
    (h2 : ∀ k l, TableHas R'.s.list2 k l → TableHas R.s.list2 k l)
    (hm : ∀ k l, (k, l) ∈ R'.s.list_ids.contents.entries → (k, l) ∈ R.s.list_ids.contents.entries) :
    ListTablesOK R' where
  empty := hext.lists _ _ h.empty
  list1 := fun k l a ha ht =>
    let ⟨sl, hsl, hval⟩ := h.list1 k l a ha (h1 k l ht)
    ⟨sl, hext.lists _ _ hsl, hval⟩
  list2 := fun k l a b hp ht =>
    let ⟨sl, hsl, hval⟩ := h.list2 k l a b hp (h2 k l ht)
    ⟨sl, hext.lists _ _ hsl, hval⟩
  list_ids := fun k l hmem =>
    let ⟨sl, hsl, hval⟩ := h.list_ids k l (hm k l hmem)
    ⟨sl, hext.lists _ _ hsl, hval⟩

/-- A successful lookup has a witness in the persistent index or in the
current frame. A miss in both cannot produce an entry. -/
theorem lookup_sort_has {e : nbe.Engine} {key : U64} {v : nbe.V}
    (call : nbe.region.Engine.lookup_sort e key = ok (some v)) :
    TableHas e.s.sorts key v ∨ ∃ f, e.region = some f ∧ TableHas f.scratch.sorts key v := by
  unfold nbe.region.Engine.lookup_sort at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    exact .inl (table_get_has' get)
  | none =>
    cases active : e.region with
    | none => rw [active] at call; cases Result.ok_injective call
    | some f =>
      rw [active] at call
      obtain ⟨other, read, call⟩ := bind_eq_ok call
      cases other with
      | none => cases Result.ok_injective call
      | some x =>
        cases Result.ok_injective call
        exact .inr ⟨f, rfl, table_get_has' read⟩

theorem lookup_var_has {e : nbe.Engine} {key : U64} {v : nbe.V}
    (call : nbe.region.Engine.lookup_var e key = ok (some v)) :
    TableHas e.s.vars key v ∨ ∃ f, e.region = some f ∧ TableHas f.scratch.vars key v := by
  unfold nbe.region.Engine.lookup_var at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    exact .inl (table_get_has' get)
  | none =>
    cases active : e.region with
    | none => rw [active] at call; cases Result.ok_injective call
    | some f =>
      rw [active] at call
      obtain ⟨other, read, call⟩ := bind_eq_ok call
      cases other with
      | none => cases Result.ok_injective call
      | some x =>
        cases Result.ok_injective call
        exact .inr ⟨f, rfl, table_get_has' read⟩

theorem lookup_head_has {e : nbe.Engine} {key : U64} {v : nbe.V}
    (call : nbe.region.Engine.lookup_head e key = ok (some v)) :
    TableHas e.s.heads key v ∨ ∃ f, e.region = some f ∧ TableHas f.scratch.heads key v := by
  unfold nbe.region.Engine.lookup_head at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    exact .inl (table_get_has' get)
  | none =>
    cases active : e.region with
    | none => rw [active] at call; cases Result.ok_injective call
    | some f =>
      rw [active] at call
      obtain ⟨other, read, call⟩ := bind_eq_ok call
      cases other with
      | none => cases Result.ok_injective call
      | some x =>
        cases Result.ok_injective call
        exact .inr ⟨f, rfl, table_get_has' read⟩

/-- Prove the same structural invariant for the overlay as for the base
table. Both indices refer to slots of the same arena. -/
def ScratchOK (e : nbe.Engine) (valid : Rd → Prop) : Prop :=
  ∀ f, e.region = some f →
    valid ⟨{ e.s with
      sorts := f.scratch.sorts, vars := f.scratch.vars, heads := f.scratch.heads,
      nat_ids := f.scratch.nat_ids }, e.env⟩

/-! ### 6. Hash-Consed Primitive Specifications -/

/-- `nbe.Engine.sort` returns a handle whose slot stores `Val.Sort l`, preserving
`StoreClearable`, `StoreExtends`, and `SortTableOK`. -/
theorem sort_spec {e e' : nbe.Engine} {l : Std.U32} {v : nbe.V}
    (hcl : StoreClearable e.s) (hok : SortTableOK (EngineRd e))
    (scratch : ScratchOK e SortTableOK)
    (h : nbe.Engine.sort e l = ok (v, e')) :
    (EngineRd e').slotVal v = some (.«Sort» l) ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    SortTableOK (EngineRd e') ∧
    e'.env = e.env ∧ e'.t = e.t ∧ e'.packed = e.packed ∧ e'.locals = e.locals := by
  unfold nbe.Engine.sort at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hkeyVal : (core.convert.num.FromU64U32.from l).val = l.val := from_u64_u32_val l
  cases o with
  | some v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have found := lookup_sort_has ho
    have result : ∃ u : U32, (core.convert.num.FromU64U32.from l).val = u.val ∧
        (EngineRd e).slotVal v0 = some (.Sort u) := by
      rcases found with base | ⟨f, active, mem⟩
      · exact hok _ _ base
      · exact scratch f active _ _ mem
    obtain ⟨l', hl', hslot⟩ := result
    have heq : l' = l := UScalar.eq_of_val_eq (hl'.symm.trans hkeyVal)
    subst heq
    exact ⟨hslot, .refl _, hcl, hok, rfl, rfl, rfl, rfl⟩
  | none =>
    obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, _, hslot, he1, hext1, hcl1⟩ := push_spec hpush
    unfold nbe.region.Engine.insert_sort at ht'
    obtain ⟨⟨_, _⟩, opt, ht'⟩ := bind_eq_ok ht'
    unfold core.option.Option.as_mut at opt
    cases active : e1.region with
    | some f =>
      rw [active] at opt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opt)
      obtain ⟨_, _, ht'⟩ := bind_eq_ok ht'
      cases Result.ok_injective ht'
      have stable : SortTableOK (EngineRd e1) :=
        hok.mono hext1 (fun _ _ hk => by rw [he1] at hk; exact hk)
      refine ⟨hslot, hext1, hcl1 hcl, stable, ?_, ?_, ?_, ?_⟩ <;> rw [he1]
    | none =>
      rw [active] at opt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opt)
      dsimp only at ht'
      obtain ⟨t', ins, eq⟩ := bind_eq_ok ht'
      cases Result.ok_injective eq
      have hext2 : StoreExtends (EngineRd e1) (EngineRd { e1 with s := { e1.s with sorts := t' } }) :=
        StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hext : StoreExtends (EngineRd e) (EngineRd { e1 with s := { e1.s with sorts := t' } }) :=
        hext1.trans hext2
      have hcl1' := hcl1 hcl
      have hcl' : StoreClearable { e1.s with sorts := t' } := by
        have hsorts : TableClearable t' := hcl1'.sorts.insert (table_key_u32_live l) ins
        exact { hcl1' with sorts := hsorts }
      have hok' : SortTableOK (EngineRd { e1 with s := { e1.s with sorts := t' } }) := by
        intro k w hhas
        rcases table_insert_has ins hhas with ⟨rfl, rfl⟩ | hold
        · exact ⟨l, hkeyVal, hslot⟩
        · have hold' : TableHas e.s.sorts k w := by rw [he1] at hold; exact hold
          obtain ⟨l', hl', hsw⟩ := hok k w hold'
          exact ⟨l', hl', hext.vals w _ hsw⟩
      have hmeta : e1.env = e.env ∧ e1.t = e.t ∧ e1.packed = e.packed ∧ e1.locals = e.locals := by
        rw [he1]; exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hslot, hext, hcl', hok', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2⟩

theorem sort_reads {e e' : nbe.Engine} {l : Std.U32} {v : nbe.V} {u : Lvl}
    (hcl : StoreClearable e.s) (hok : SortTableOK (EngineRd e))
    (scratch : ScratchOK e SortTableOK)
    (hl : (EngineRd e).LvlReads l u) (h : nbe.Engine.sort e l = ok (v, e')) :
    ReadsVal (EngineRd e') v (.sort u) := by
  obtain ⟨hslot, hext, _, _, _⟩ := sort_spec hcl hok scratch h
  exact Reads.sort hslot (hext.lvl hl)

theorem fresh_level_succ_fits {e e' : nbe.Engine} {lv : U32} {ty v : nbe.V}
    (h : nbe.Engine.fresh e lv ty = ok (v, e')) :
    lv.val + 1 < 2 ^ 32 := by
  unfold nbe.Engine.fresh at h
  obtain ⟨⟨⟩, hguard, _⟩ := bind_eq_ok h
  unfold massert at hguard
  split at hguard
  · rename_i hlt
    change lv.val < 2 ^ 32 - 1 at hlt
    omega
  · simp at hguard

/-- `nbe.Engine.fresh` returns a handle whose slot stores `Val.Neutral (.Var lv ty) 0#u32`,
preserving `StoreClearable`, `StoreExtends`, and `VarsTableOK`. -/
theorem fresh_spec {e e' : nbe.Engine} {lv : Std.U32} {ty v : nbe.V}
    (hcl : StoreClearable e.s) (hok : VarsTableOK (EngineRd e))
    (scratch : ScratchOK e VarsTableOK)
    (hty : ty.val < U32.max)
    (h : nbe.Engine.fresh e lv ty = ok (v, e')) :
    (EngineRd e').slotVal v = some (.Neutral (.Var lv ty) 0#u32) ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    VarsTableOK (EngineRd e') ∧
    e'.env = e.env ∧ e'.t = e.t ∧ e'.packed = e.packed ∧ e'.locals = e.locals := by
  unfold nbe.Engine.fresh at h
  obtain ⟨⟨⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  simp only [nbe.region.Engine.in_region, bind_ok] at h
  split at h
  · rename_i active
    obtain ⟨f, frame⟩ : ∃ f, e.region = some f := by
      cases eq : e.region with
      | none => rw [eq] at active; cases active
      | some f => exact ⟨f, rfl⟩
    obtain ⟨o, lookup, h⟩ := bind_eq_ok h
    cases o with
    | some w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨?_, .refl _, hcl, hok, rfl, rfl, rfl, rfl⟩
      rcases lookup_var_has lookup with hit | ⟨g, present, hit⟩
      · exact hok key w lv ty hkey hit
      · exact scratch g present key w lv ty hkey hit
    | none =>
      obtain ⟨⟨_, e1⟩, pushed, h⟩ := bind_eq_ok h
      obtain ⟨_, inserted, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨_, _, slot, eq, ext, clear⟩ := push_spec pushed
      have present : e1.region = some f := by rw [eq]; exact frame
      simp only [nbe.region.Engine.insert_var, core.option.Option.as_mut, present, bind_ok] at inserted
      obtain ⟨_, _, inserted⟩ := bind_eq_ok inserted
      cases Result.ok_injective inserted
      have stable : VarsTableOK (EngineRd e1) :=
        hok.mono ext (fun _ _ hk => by rw [eq] at hk; exact hk)
      refine ⟨slot, ext, clear hcl, stable, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
  obtain ⟨⟨p, t⟩, hprobe, h⟩ := bind_eq_ok h
  have htCl : TableClearable t := hcl.vars.probe hprobe
  have htSub : ∀ k w, TableHas t k w → TableHas e.s.vars k w := (probe_has hprobe).1
  cases p with
  | Found v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hslot : (EngineRd e).slotVal v0 = some (.Neutral (.Var lv ty) 0#u32) :=
      hok key v0 lv ty hkey (probe_found_has hprobe)
    have hext : StoreExtends (EngineRd e) (EngineRd { e with s := { e.s with vars := t } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hcl' : StoreClearable { e.s with vars := t } := by
      exact { hcl with vars := htCl }
    exact ⟨hslot, hext, hcl', hok.mono hext htSub, rfl, rfl, rfl, rfl⟩
  | Vacant slot =>
    obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, _, hslot, he1, hext1, hcl1⟩ := push_spec hpush
    have hext0 : StoreExtends (EngineRd e) (EngineRd { e with s := { e.s with vars := t } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hext2 : StoreExtends (EngineRd e1) (EngineRd { e1 with s := { e1.s with vars := t1 } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hext : StoreExtends (EngineRd e) (EngineRd { e1 with s := { e1.s with vars := t1 } }) :=
      (hext0.trans hext1).trans hext2
    have hclMid : StoreClearable { e.s with vars := t } := by
      exact { hcl with vars := htCl }
    have hcl1' := hcl1 hclMid
    have hcl' : StoreClearable { e1.s with vars := t1 } := by
      obtain ⟨old, vacant, empty⟩ := probe_vacant hprobe
      have hvarsEq : e1.s.vars = t := congrArg (fun x : nbe.Engine => x.s.vars) he1
      rw [hvarsEq] at ht1
      have hvars : TableClearable t1 := htCl.insert_at vacant empty (pack_ne_empty_right hkey hty) ht1
      exact { hcl1' with vars := hvars }
    have hok' : VarsTableOK (EngineRd { e1 with s := { e1.s with vars := t1 } }) := by
      intro k w lv' ty' hpk hhas
      rcases insert_at_has ht1 hhas with ⟨rfl, rfl⟩ | hold
      · have hval : lv'.val * 2 ^ 32 + ty'.val = lv.val * 2 ^ 32 + ty.val :=
          (pack_val hpk).symm.trans (pack_val hkey)
        obtain ⟨rfl, rfl⟩ := pack_inj hval
        exact hslot
      · have hold' : TableHas e.s.vars k w := htSub k w (by rw [he1] at hold; exact hold)
        exact hext.vals w _ (hok k w lv' ty' hpk hold')
    have hmeta : e1.env = e.env ∧ e1.t = e.t ∧ e1.packed = e.packed ∧ e1.locals = e.locals := by
      rw [he1]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hslot, hext, hcl', hok', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2⟩

private theorem borrow_arc :
    KernelModel.BorrowSpec (core.borrow.Borrow.Blanket (alloc.sync.Arc num_bigint.biguint.BigUint))
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global num_bigint.biguint.BigUint.Insts.CoreCmpEq) id :=
  ⟨fun _ => rfl, eq_spec_arc_biguint⟩

theorem lookup_nat_id_mem {e : nbe.Engine} {key : alloc.sync.Arc num_bigint.biguint.BigUint} {v : nbe.V}
    (call : nbe.region.Engine.lookup_nat_id e key = ok (some v)) :
    (key, v) ∈ e.s.nat_ids.contents.entries ∨
    ∃ f, e.region = some f ∧ (key, v) ∈ f.scratch.nat_ids.contents.entries := by
  unfold nbe.region.Engine.lookup_nat_id at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    obtain ⟨k, eq, mem⟩ := hashmap_get_some_mem borrow_arc get
    subst eq
    exact .inl mem
  | none =>
    cases active : e.region with
    | none => rw [active] at call; cases Result.ok_injective call
    | some f =>
      rw [active] at call
      obtain ⟨other, read, call⟩ := bind_eq_ok call
      cases other with
      | none => cases Result.ok_injective call
      | some x =>
        cases Result.ok_injective call
        obtain ⟨k, eq, mem⟩ := hashmap_get_some_mem borrow_arc read
        subst eq
        exact .inr ⟨f, rfl, mem⟩

theorem lookup_literal_mem {e : nbe.Engine} {key : U32} {v : nbe.V}
    (call : nbe.region.Engine.lookup_literal e key = ok (some v)) :
    (key, v) ∈ e.s.literals.contents.entries ∨
    ∃ f, e.region = some f ∧ (key, v) ∈ f.scratch.literals.contents.entries := by
  unfold nbe.region.Engine.lookup_literal at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    obtain ⟨k, eq, mem⟩ := hashmap_get_some_mem borrow_spec_u32 get
    subst eq
    exact .inl mem
  | none =>
    cases active : e.region with
    | none => rw [active] at call; cases Result.ok_injective call
    | some f =>
      rw [active] at call
      obtain ⟨other, read, call⟩ := bind_eq_ok call
      cases other with
      | none => cases Result.ok_injective call
      | some x =>
        cases Result.ok_injective call
        obtain ⟨k, eq, mem⟩ := hashmap_get_some_mem borrow_spec_u32 read
        subst eq
        exact .inr ⟨f, rfl, mem⟩

/-- `nbe.Engine.nat` returns a handle whose slot stores `Val.Nat i` with `NatAt i n.val`,
preserving `StoreClearable`, `StoreExtends`, and `NatIdsOK`. -/
theorem nat_spec {e e' : nbe.Engine} {n : num_bigint.biguint.BigUint} {v : nbe.V}
    (hcl : StoreClearable e.s) (hok : NatIdsOK (EngineRd e))
    (scratch : ScratchOK e NatIdsOK)
    (h : nbe.Engine.nat e n = ok (v, e')) :
    (∃ i, (EngineRd e').slotVal v = some (.Nat i) ∧ (EngineRd e').NatAt i n.val) ∧
    ReadsVal (EngineRd e') v (.nat n.val) ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    NatIdsOK (EngineRd e') ∧
    e'.s.literals = e.s.literals ∧ e'.env = e.env ∧ e'.t = e.t ∧ e'.packed = e.packed ∧ e'.locals = e.locals := by
  simp only [nbe.Engine.nat, nbe.region.Engine.in_region, bind_ok] at h
  split at h
  · rename_i active
    obtain ⟨f, frame⟩ : ∃ f, e.region = some f := by
      cases eq : e.region with
      | none => rw [eq] at active; cases active
      | some f => exact ⟨f, rfl⟩
    simp only [lift, bind_ok] at h
    obtain ⟨o, lookup, h⟩ := bind_eq_ok h
    cases o with
    | some w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have found : ∃ i, (EngineRd e).slotVal w = some (.Nat i) ∧ (EngineRd e).NatAt i n.val := by
        rcases lookup_nat_id_mem lookup with hit | ⟨g, present, hit⟩
        · exact hok _ _ hit
        · exact scratch g present _ _ hit
      obtain ⟨i, slot, natAt⟩ := found
      exact ⟨⟨i, slot, natAt⟩, .nat slot natAt, .refl _, hcl, hok, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨i, index, h⟩ := bind_eq_ok h
      obtain ⟨nb, _, h⟩ := bind_eq_ok h
      obtain ⟨ns, appended, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, e1⟩, pushed, h⟩ := bind_eq_ok h
      obtain ⟨_, inserted, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨_, _, slot, eq, ext, clear⟩ := push_spec pushed
      have present : e1.region = some f := by rw [eq]; exact frame
      simp only [nbe.region.Engine.insert_nat_id, core.option.Option.as_mut, present, bind_ok] at inserted
      obtain ⟨⟨_, _⟩, _, inserted⟩ := bind_eq_ok inserted
      cases Result.ok_injective inserted
      have grow : StoreExtends (EngineRd e)
          (EngineRd { e with s := { e.s with nats := ns, nats_bytes := core.num.Usize.saturating_add e.s.nats_bytes nb } }) :=
        StoreExtends.of_nats_append (vec_push_eq appended) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have stable : NatIdsOK (EngineRd e1) :=
        hok.mono (grow.trans ext) (fun _ _ hk => by rw [eq] at hk; exact hk)
      have natAt : (EngineRd e1).NatAt i n.val := by
        refine ⟨alloc.sync.Arc.clone (alloc.sync.Arc.new n), ?_, rfl⟩
        have hn : e1.s.nats = ns := by rw [eq]
        have len : i.val = e.s.nats.val.length := (nbe_id_spec index).1
        simp [hn, vec_push_eq appended, len]
      refine ⟨⟨i, slot, natAt⟩, .nat slot natAt, grow.trans ext, clear { hcl with }, stable,
        ?_, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨b, hb, hmem⟩ := hashmap_get_some_mem borrow_spec_arc_biguint ho
    subst hb
    obtain ⟨i, hslot, hnat⟩ := hok b v0 hmem
    exact ⟨⟨i, hslot, hnat⟩, Reads.nat hslot hnat, .refl _, hcl, hok, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    obtain ⟨id, hid, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨nb, _, h⟩ := bind_eq_ok h
    obtain ⟨vn, hvn, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, hm⟩, hhm, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hid' : id.val = e.s.nats.val.length := (nbe_id_spec hid).1
    have hvn' : vn.val = e.s.nats.val ++ [alloc.sync.Arc.clone (alloc.sync.Arc.new n)] :=
      vec_push_eq hvn
    obtain ⟨_, _, hslot, he1, hext1, hcl1⟩ := push_spec hpush
    have hext0 : StoreExtends (EngineRd e)
        (EngineRd { e with s := { e.s with nats := vn, nats_bytes := core.num.Usize.saturating_add e.s.nats_bytes nb } }) :=
      StoreExtends.of_nats_append hvn' rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hext2 : StoreExtends (EngineRd e1) (EngineRd { e1 with s := { e1.s with nat_ids := hm } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hext : StoreExtends (EngineRd e) (EngineRd { e1 with s := { e1.s with nat_ids := hm } }) :=
      (hext0.trans hext1).trans hext2
    have hnat : (EngineRd { e1 with s := { e1.s with nat_ids := hm } }).NatAt id n.val := by
      refine ⟨alloc.sync.Arc.clone (alloc.sync.Arc.new n), ?_, rfl⟩
      have hn1 : e1.s.nats = vn := by rw [he1]
      simp [hn1, hvn', hid']
    have hclMid : StoreClearable { e.s with nats := vn, nats_bytes := core.num.Usize.saturating_add e.s.nats_bytes nb } := by
      exact { hcl with }
    have hcl1' := hcl1 hclMid
    have hcl' : StoreClearable { e1.s with nat_ids := hm } := by
      exact { hcl1' with }
    have hok' : NatIdsOK (EngineRd { e1 with s := { e1.s with nat_ids := hm } }) := by
      intro b w hmem
      rcases hashmap_insert_entries_mem eq_spec_arc_biguint hhm b w hmem with ⟨rfl, rfl⟩ | hold
      · exact ⟨id, hslot, hnat⟩
      · have hold' : (b, w) ∈ e.s.nat_ids.contents.entries := by rw [he1] at hold; exact hold
        obtain ⟨j, hsw, ⟨bn, hbn, hbv⟩⟩ := hok b w hold'
        exact ⟨j, hext.vals w _ hsw, bn, hext.nats _ _ hbn, hbv⟩
    have hmeta : e1.env = e.env ∧ e1.t = e.t ∧ e1.packed = e.packed ∧ e1.locals = e.locals := by
      rw [he1]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨⟨id, hslot, hnat⟩, Reads.nat hslot hnat, hext, hcl', hok', by rw [he1],
      hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2⟩

/-- `nbe.Engine.nat_predecessor` on a neutral returns its first spine argument unchanged, and on a
`Val.Nat` literal `n` returns a handle reading as `.nat (n - 1)` with `1 ≤ n`. -/
theorem nat_predecessor_spec {e e' : nbe.Engine} {v res : nbe.V}
    (hcl : StoreClearable e.s) (hok : NatIdsOK (EngineRd e))
    (scratch : ScratchOK e NatIdsOK)
    (h : nbe.Engine.nat_predecessor e v = ok (res, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    NatIdsOK (EngineRd e') ∧
    ((∃ head sp node, (EngineRd e).slotVal v = some (.Neutral head sp) ∧
        e.s.spines.val[sp.val]? = some node ∧ 0 < node.len.val ∧
        e.s.spine_args.val[node.start.val]? = some res ∧ e' = e) ∨
     (∃ i n, (EngineRd e).slotVal v = some (.Nat i) ∧ (EngineRd e).NatAt i n ∧
        1 ≤ n ∧ ReadsVal (EngineRd e') res (.nat (n - 1)))) := by
  unfold nbe.Engine.nat_predecessor at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨hvt, hvs, _, _, hvenv, _, _⟩ := view_spec hvw
  obtain ⟨val, hval, h⟩ := bind_eq_ok h
  have hslot : (EngineRd e).slotVal v = some val := by
    have := view_val_spec hval
    rwa [hvs, hvenv] at this
  cases val with
  | Neutral head sp =>
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨node, hnode, hlen, hargs⟩ := view_args_spec hsl
    rw [hvs] at hnode hargs
    have hv3get : sl.val[0]? = some v3 := slice_index_usize_eq hv3
    have h0lt : 0 < sl.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hv3get
      cases hv3get
    have hv3eq : sl.val[0]'h0lt = v3 := by
      rw [List.getElem?_eq_getElem h0lt] at hv3get
      exact Option.some.inj hv3get
    have harg0 : e.s.spine_args.val[node.start.val]? = some v3 := by
      simpa [hv3eq] using hargs 0 h0lt
    exact ⟨.refl _, hcl, hok, Or.inl ⟨head, sp, node, hslot, hnode, by omega, harg0, rfl⟩⟩
  | Nat i =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨one, hone, h⟩ := bind_eq_ok h
    obtain ⟨subn, hsubn, h⟩ := bind_eq_ok h
    have haIdx : e.s.nats.val[i.val]? = some a := by
      have hidx := vec_index ha
      rwa [cast_u32_usize_val] at hidx
    have honeVal : one.val = 1 := by
      unfold num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one at hone
      cases Result.ok_injective hone; rfl
    have hsubSpec : 1 ≤ a.val ∧ subn.val = a.val - 1 := by
      rw [Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec] at hsubn
      split at hsubn
      · rename_i hle
        cases Result.ok_injective hsubn
        have hle' : 1 ≤ a.val := by simpa [honeVal, alloc.sync.Arc.deref] using hle
        exact ⟨hle', by simp [honeVal, alloc.sync.Arc.deref]⟩
      · exact absurd hsubn (by simp)
    obtain ⟨_, hreads, hext, hcl', hok', _⟩ := nat_spec hcl hok scratch h
    rw [hsubSpec.2] at hreads
    exact ⟨hext, hcl', hok', Or.inr ⟨i, a.val, hslot, ⟨a, haIdx, rfl⟩, hsubSpec.1, hreads⟩⟩
  | _ => exact absurd h (by simp)

/-- Interning a universe list changes only the list arena and its lookup tables. -/
theorem list_engine_eq {e e' : nbe.Engine} {levels : Slice U32} {l : nbe.List}
    (h : nbe.Engine.list e levels = ok (l, e')) :
    e' = { e with s := { e.s with lists := e'.s.lists, lists_bytes := e'.s.lists_bytes,
                                  list1 := e'.s.list1, list2 := e'.s.list2,
                                  list_ids := e'.s.list_ids } } := by
  unfold nbe.Engine.list at h
  unwind h
  all_goals (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl)

/-- `nbe.Engine.list` interns a slice of universe-level handles into `s.lists`, preserving
`StoreClearable`, `StoreExtends`, and `ListTablesOK`. -/
theorem list_spec {e e' : nbe.Engine} {levels : Slice Std.U32} {l : nbe.List}
    (hcl : StoreClearable e.s) (hok : ListTablesOK (EngineRd e))
    (h : nbe.Engine.list e levels = ok (l, e')) :
    (∃ sl, e'.s.lists.val[l.val]? = some sl ∧ sl.val = levels.val) ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ListTablesOK (EngineRd e') ∧
    e'.env = e.env ∧ e'.t = e.t ∧ e'.packed = e.packed ∧ e'.locals = e.locals := by
  unfold nbe.Engine.list at h
  by_cases h0 : Slice.len levels = 0#usize
  · rw [ite_eq_left h0] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hnil : levels.val = [] := List.eq_nil_of_length_eq_zero (congrArg UScalar.val h0)
    exact ⟨⟨emptyU32Slice, hok.empty, by simp [emptyU32Slice, hnil, Std.Array.empty]⟩,
      .refl _, hcl, hok, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h0] at h
    by_cases h1 : Slice.len levels = 1#usize
    · rw [ite_eq_left h1] at h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      have hlen1 : levels.val.length = 1 := congrArg UScalar.val h1
      have haEq : levels.val = [a] := by
        have h0get : levels.val[0]? = some a := slice_index_usize_eq ha
        cases hlv : levels.val with
        | nil => rw [hlv] at hlen1; simp at hlen1
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hlv] at h0get; simp only [List.getElem?_cons_zero, Option.some.injEq] at h0get
            rw [h0get]
          | cons y ys => rw [hlv] at hlen1; simp at hlen1
      have hkVal : (core.convert.num.FromU64U32.from a).val = a.val := from_u64_u32_val a
      cases o with
      | some l0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨sl, hsl, hslVal⟩ := hok.list1 _ l0 a hkVal (table_get_has' ho)
        exact ⟨⟨sl, hsl, hslVal.trans haEq.symm⟩, .refl _, hcl, hok, rfl, rfl, rfl, rfl⟩
      | none =>
        obtain ⟨id, hid, h⟩ := bind_eq_ok h
        rw [box_slice_from_u32] at h
        simp only [bind_ok] at h
        obtain ⟨vl, hvl, h⟩ := bind_eq_ok h
        obtain ⟨sz, _, h⟩ := bind_eq_ok h
        obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hid' : id.val = e.s.lists.val.length := (nbe_id_spec hid).1
        have hvl' : vl.val = e.s.lists.val ++ [levels] := vec_push_eq hvl
        have hbound : vl.val.length ≤ U32.max := by
          have := (nbe_id_spec hid).2
          rw [hvl']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hext : StoreExtends (EngineRd e)
            (EngineRd { e with s := { e.s with lists := vl, lists_bytes := e.s.lists_bytes.wrapping_add sz, list1 := t1 } }) :=
          StoreExtends.of_lists_append hvl' rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hcl' : StoreClearable { e.s with lists := vl, lists_bytes := e.s.lists_bytes.wrapping_add sz, list1 := t1 } := by
          exact { hcl with list1 := hcl.list1.insert (table_key_u32_live a) ht1, listsBound := hbound }
        have hidx : vl.val[id.val]? = some levels := by simp [hvl', hid']
        have hok' : ListTablesOK (EngineRd { e with s := { e.s with lists := vl, lists_bytes := e.s.lists_bytes.wrapping_add sz, list1 := t1 } }) :=
          { empty := hext.lists _ _ hok.empty
            list1 := fun k l' a' ha' hhas => by
              rcases table_insert_has ht1 hhas with ⟨rfl, rfl⟩ | hold
              · have heq : a' = a := UScalar.eq_of_val_eq (ha'.symm.trans hkVal)
                subst heq
                exact ⟨levels, hidx, haEq⟩
              · obtain ⟨sl, hsl, hval⟩ := hok.list1 k l' a' ha' hold
                exact ⟨sl, hext.lists _ _ hsl, hval⟩
            list2 := fun k l' a' b' hp hhas =>
              let ⟨sl, hsl, hval⟩ := hok.list2 k l' a' b' hp hhas
              ⟨sl, hext.lists _ _ hsl, hval⟩
            list_ids := fun k l' hmem =>
              let ⟨sl, hsl, hval⟩ := hok.list_ids k l' hmem
              ⟨sl, hext.lists _ _ hsl, hval⟩ }
        exact ⟨⟨levels, hidx, rfl⟩, hext, hcl', hok', rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right h1] at h
      obtain ⟨route, routed, h⟩ := bind_eq_ok h
      cases route with
      | inr pair =>
        cases Result.ok_injective h
        have h2 : Slice.len levels = 2#usize := by
          by_contra unequal
          rw [ite_eq_right unequal] at routed
          cases Result.ok_injective routed
        rw [ite_eq_left h2] at routed
        obtain ⟨a, ha, routed⟩ := bind_eq_ok routed
        obtain ⟨b, hb, routed⟩ := bind_eq_ok routed
        obtain ⟨key, hkey, routed⟩ := bind_eq_ok routed
        have hlen2 : levels.val.length = 2 := congrArg UScalar.val h2
        have habEq : levels.val = [a, b] := by
          have h0get : levels.val[0]? = some a := slice_index_usize_eq ha
          have h1get : levels.val[1]? = some b := slice_index_usize_eq hb
          cases hlv : levels.val with
          | nil => rw [hlv] at hlen2; simp at hlen2
          | cons x xs =>
            cases xs with
            | nil => rw [hlv] at hlen2; simp at hlen2
            | cons y ys =>
              cases ys with
              | nil =>
                rw [hlv] at h0get h1get
                simp only [List.getElem?_cons_zero, Option.some.injEq] at h0get
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1get
                rw [h0get, h1get]
              | cons z zs => rw [hlv] at hlen2; simp at hlen2
        by_cases live : key ≠ core.num.U64.MAX
        · have branch : (key != core.num.U64.MAX) = true := bne_iff_ne.mpr live
          rw [ite_eq_left branch] at routed
          obtain ⟨o, ho, h⟩ := bind_eq_ok routed
          cases o with
          | some l0 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
            obtain ⟨sl, hsl, hslVal⟩ := hok.list2 key l0 a b hkey (table_get_has' ho)
            exact ⟨⟨sl, hsl, hslVal.trans habEq.symm⟩, .refl _, hcl, hok, rfl, rfl, rfl, rfl⟩
          | none =>
            obtain ⟨id, hid, h⟩ := bind_eq_ok h
            rw [box_slice_from_u32] at h
            simp only [bind_ok] at h
            obtain ⟨vl, hvl, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨lb, _, h⟩ := bind_eq_ok h
            obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
            have hid' : id.val = e.s.lists.val.length := (nbe_id_spec hid).1
            have hvl' : vl.val = e.s.lists.val ++ [levels] := vec_push_eq hvl
            have hbound : vl.val.length ≤ U32.max := by
              have := (nbe_id_spec hid).2
              rw [hvl']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
            have hext : StoreExtends (EngineRd e)
                (EngineRd { e with s := { e.s with lists := vl, lists_bytes := lb, list2 := t2 } }) :=
              StoreExtends.of_lists_append hvl' rfl rfl rfl rfl rfl rfl rfl rfl rfl
            have hcl' : StoreClearable { e.s with lists := vl, lists_bytes := lb, list2 := t2 } :=
              { hcl with list2 := hcl.list2.insert live ht2, listsBound := hbound }
            have hidx : vl.val[id.val]? = some levels := by simp [hvl', hid']
            have hok' : ListTablesOK (EngineRd { e with s := { e.s with lists := vl, lists_bytes := lb, list2 := t2 } }) :=
              { empty := hext.lists _ _ hok.empty
                list1 := fun k l' a' ha' hhas =>
                  let ⟨sl, hsl, hval⟩ := hok.list1 k l' a' ha' hhas
                  ⟨sl, hext.lists _ _ hsl, hval⟩
                list2 := fun k l' a' b' hp hhas => by
                  rcases table_insert_has ht2 hhas with ⟨rfl, rfl⟩ | hold
                  · have hval : a'.val * 2 ^ 32 + b'.val = a.val * 2 ^ 32 + b.val :=
                      (pack_val hp).symm.trans (pack_val hkey)
                    obtain ⟨rfl, rfl⟩ := pack_inj hval
                    exact ⟨levels, hidx, habEq⟩
                  · obtain ⟨sl, hsl, hval⟩ := hok.list2 k l' a' b' hp hold
                    exact ⟨sl, hext.lists _ _ hsl, hval⟩
                list_ids := fun k l' hmem =>
                  let ⟨sl, hsl, hval⟩ := hok.list_ids k l' hmem
                  ⟨sl, hext.lists _ _ hsl, hval⟩ }
            exact ⟨⟨levels, hidx, rfl⟩, hext, hcl', hok', rfl, rfl, rfl, rfl⟩
        · have branch : ¬ (key != core.num.U64.MAX) = true := fun yes => live (bne_iff_ne.mp yes)
          rw [ite_eq_right branch] at routed
          cases Result.ok_injective routed
      | inl _ =>
        obtain ⟨o, ho, h⟩ := bind_eq_ok h
        cases o with
        | some l0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨k, hk, hmem⟩ := hashmap_get_some_mem borrow_spec_box_slice_u32 ho
          subst hk
          obtain ⟨sl, hsl, hslVal⟩ := hok.list_ids k l0 hmem
          exact ⟨⟨sl, hsl, hslVal⟩, .refl _, hcl, hok, rfl, rfl, rfl, rfl⟩
        | none =>
          obtain ⟨id, hid, h⟩ := bind_eq_ok h
          rw [box_slice_from_u32] at h
          simp only [bind_ok] at h
          obtain ⟨vl, hvl, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, hm⟩, hhm, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨lb, _, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hid' : id.val = e.s.lists.val.length := (nbe_id_spec hid).1
          have hvl' : vl.val = e.s.lists.val ++ [levels] := vec_push_eq hvl
          have hbound : vl.val.length ≤ U32.max := by
            have := (nbe_id_spec hid).2
            rw [hvl']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have hext : StoreExtends (EngineRd e)
              (EngineRd { e with s := { e.s with lists := vl, lists_bytes := lb, list_ids := hm } }) :=
            StoreExtends.of_lists_append hvl' rfl rfl rfl rfl rfl rfl rfl rfl rfl
          have hcl' : StoreClearable { e.s with lists := vl, lists_bytes := lb, list_ids := hm } := by
            exact { hcl with listsBound := hbound }
          have hidx : vl.val[id.val]? = some levels := by simp [hvl', hid']
          have hok' : ListTablesOK (EngineRd { e with s := { e.s with lists := vl, lists_bytes := lb, list_ids := hm } }) :=
            { empty := hext.lists _ _ hok.empty
              list1 := fun k l' a' ha' hhas =>
                let ⟨sl, hsl, hval⟩ := hok.list1 k l' a' ha' hhas
                ⟨sl, hext.lists _ _ hsl, hval⟩
              list2 := fun k l' a' b' hp hhas =>
                let ⟨sl, hsl, hval⟩ := hok.list2 k l' a' b' hp hhas
                ⟨sl, hext.lists _ _ hsl, hval⟩
              list_ids := fun k l' hmem => by
                rcases hashmap_insert_entries_mem eq_spec_box_slice_u32 hhm k l' hmem with
                    ⟨rfl, rfl⟩ | hold
                · exact ⟨k, hidx, rfl⟩
                · obtain ⟨sl, hsl, hval⟩ := hok.list_ids k l' hold
                  exact ⟨sl, hext.lists _ _ hsl, hval⟩ }
          exact ⟨⟨levels, hidx, rfl⟩, hext, hcl', hok', rfl, rfl, rfl, rfl⟩

theorem list_reads {e e' : nbe.Engine} {levels : Slice Std.U32} {l : nbe.List} {us : List Lvl}
    (hcl : StoreClearable e.s) (hok : ListTablesOK (EngineRd e))
    (hr : List.Forall₂ (EngineRd e).LvlReads levels.val us)
    (h : nbe.Engine.list e levels = ok (l, e')) :
    (EngineRd e').LvlsReads l us := by
  obtain ⟨⟨sl, hsl, hslVal⟩, hext, _, _, _⟩ := list_spec hcl hok h
  exact ⟨sl, hsl, hslVal ▸ hr.imp fun _ _ h => hext.lvl h⟩

/-- `nbe.View.class` depends only on `vw.env` and `vw.decl_meta`. -/
theorem view_class_env_only {vw1 vw2 : nbe.View} {n : Std.U32}
    (henv : vw1.env = vw2.env) (hdm : vw1.decl_meta = vw2.decl_meta) :
    nbe.View.class vw1 n = nbe.View.class vw2 n := by
  unfold nbe.View.class
  rw [henv, hdm]

/-- `nbe.Engine.constant` returns a handle whose slot stores `Val.Neutral (.Const n ls c) 0#u32`
with `c` matching `nbe.View.class`, preserving `StoreClearable`, `StoreExtends`, and `HeadsTableOK`. -/
theorem constant_spec {e e' : nbe.Engine} {n : Std.U32} {ls : nbe.List} {v : nbe.V}
    (hcl : StoreClearable e.s) (hok : HeadsTableOK (EngineRd e))
    (scratch : ScratchOK e HeadsTableOK)
    (hdm : DeclMetaClassAgrees e.decl_meta e.env)
    (hls : ls.val < U32.max)
    (h : nbe.Engine.constant e n ls = ok (v, e')) :
    (∃ c, (EngineRd e').slotVal v = some (.Neutral (.Const n ls c) 0#u32) ∧
      (∀ vw, vw.env = e.env → vw.decl_meta.val = [] → nbe.View.class vw n = ok c)) ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    HeadsTableOK (EngineRd e') ∧
    e'.env = e.env ∧ e'.t = e.t ∧ e'.packed = e.packed ∧ e'.locals = e.locals := by
  unfold nbe.Engine.constant at h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have found : ∃ c, (EngineRd e).slotVal v0 = some (.Neutral (.Const n ls c) 0#u32) ∧
        (∀ vw, vw.env = e.env → vw.decl_meta.val = [] → nbe.View.class vw n = ok c) ∧
        env.Environment.contains_decl e.env n = ok true := by
      rcases lookup_head_has ho with hit | ⟨f, active, hit⟩
      · exact hok key v0 n ls hkey hit
      · exact scratch f active key v0 n ls hkey hit
    obtain ⟨c, hslot, hc, -⟩ := found
    exact ⟨⟨c, hslot, hc⟩, .refl _, hcl, hok, rfl, rfl, rfl, rfl⟩
  | none =>
    obtain ⟨declared, hdeclared, h⟩ := bind_eq_ok h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, _, hvwEnv, hvwDm, _⟩ := view_spec hvw
    have hcAll : ∀ vw', vw'.env = e.env → vw'.decl_meta.val = [] → nbe.View.class vw' n = ok c := by
      intro vw' h' hdm'
      rw [← hdm vw vw' n hvwEnv hvwDm h' hdm']
      exact hc
    obtain ⟨_, _, hslot, he1, hext1, hcl1⟩ := push_spec hpush
    have hcl1' := hcl1 hcl
    have hmeta : e1.env = e.env ∧ e1.t = e.t ∧ e1.packed = e.packed ∧ e1.locals = e.locals := by
      rw [he1]; exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases declared with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨t', ht', h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold nbe.region.Engine.insert_head at ht'
      cases active : e1.region with
      | some f =>
        simp only [core.option.Option.as_mut, active, bind_ok] at ht'
        obtain ⟨_, _, eq⟩ := bind_eq_ok ht'
        cases Result.ok_injective eq
        have stable : HeadsTableOK (EngineRd e1) :=
          hok.mono hext1 hmeta.1 (fun _ _ hk => by rw [he1] at hk; exact hk)
        exact ⟨⟨c, hslot, hcAll⟩, hext1, hcl1', stable, hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2⟩
      | none =>
        simp only [core.option.Option.as_mut, active, bind_ok] at ht'
        obtain ⟨t', ins, eq⟩ := bind_eq_ok ht'
        cases Result.ok_injective eq
        have hext2 : StoreExtends (EngineRd e1) (EngineRd { e1 with s := { e1.s with heads := t' } }) :=
          StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hext := hext1.trans hext2
        have hcl' : StoreClearable { e1.s with heads := t' } := by
          have hheads : TableClearable t' := hcl1'.heads.insert (pack_ne_empty_right hkey hls) ins
          exact { hcl1' with heads := hheads }
        have hok' : HeadsTableOK (EngineRd { e1 with s := { e1.s with heads := t' } }) := by
          intro k w n' ls' hpk hhas
          rcases table_insert_has ins hhas with ⟨rfl, rfl⟩ | hold
          · have hval : n'.val * 2 ^ 32 + ls'.val = n.val * 2 ^ 32 + ls.val :=
              (pack_val hpk).symm.trans (pack_val hkey)
            obtain ⟨rfl, rfl⟩ := pack_inj hval
            exact ⟨c, hslot, fun vw' h' hdm' => hcAll vw' (h'.trans hmeta.1) hdm', hmeta.1 ▸ hdeclared⟩
          · have hold' : TableHas e.s.heads k w := by rw [he1] at hold; exact hold
            obtain ⟨c', hsw, hc', hd'⟩ := hok k w n' ls' hpk hold'
            exact ⟨c', hext.vals w _ hsw, fun vw' h' hdm' => hc' vw' (h'.trans hmeta.1) hdm', hmeta.1 ▸ hd'⟩
        exact ⟨⟨c, hslot, hcAll⟩, hext, hcl', hok', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hok' : HeadsTableOK (EngineRd e1) :=
        hok.mono hext1 hmeta.1 (fun k w hhas => by rw [he1] at hhas; exact hhas)
      exact ⟨⟨c, hslot, hcAll⟩, hext1, hcl1', hok', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2⟩

/-- `nbe.Engine.named` interns `levels` and constructs the constant neutral value. -/
theorem named_spec {e e' : nbe.Engine} {n : Std.U32} {levels : Slice Std.U32} {v : nbe.V}
    (hcl : StoreClearable e.s) (hlist : ListTablesOK (EngineRd e))
    (hheads : HeadsTableOK (EngineRd e))
    (scratch : ScratchOK e HeadsTableOK)
    (hdm : DeclMetaClassAgrees e.decl_meta e.env)
    (h : nbe.Engine.named e n levels = ok (v, e')) :
    (∃ l sl c, e'.s.lists.val[l.val]? = some sl ∧ sl.val = levels.val ∧
      (EngineRd e').slotVal v = some (.Neutral (.Const n l c) 0#u32) ∧
      (∀ vw, vw.env = e.env → vw.decl_meta.val = [] → nbe.View.class vw n = ok c)) ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ListTablesOK (EngineRd e') ∧
    HeadsTableOK (EngineRd e') ∧
    e'.env = e.env ∧ e'.t = e.t ∧ e'.packed = e.packed ∧ e'.locals = e.locals := by
  unfold nbe.Engine.named at h
  obtain ⟨⟨l, e1⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨⟨sl, hsl, hslVal⟩, hext1, hcl1, hlist1, henv1, ht1, hnodes1, hloc1⟩ :=
    list_spec hcl hlist hl
  have hheads1 : HeadsTableOK (EngineRd e1) := by
    have hheadsEq : e1.s.heads = e.s.heads := by
      rw [list_engine_eq hl]
    exact hheads.mono hext1 henv1 (fun k w hhas => hheadsEq ▸ hhas)
  have hdm1 : DeclMetaClassAgrees e1.decl_meta e1.env := by
    rw [list_engine_eq hl]; exact hdm
  have scratch1 : ScratchOK e1 HeadsTableOK := by
    intro f active k w x y key hit
    have old : e.region = some f := by rw [list_engine_eq hl] at active; exact active
    obtain ⟨c, slot, kind, decl⟩ := scratch f old k w x y key hit
    exact ⟨c, hext1.vals w _ slot, fun vw h' hdm' => kind vw (h'.trans henv1) hdm', henv1 ▸ decl⟩
  obtain ⟨⟨c, hslot, hc⟩, hext2, hcl2, hheads2, henv2, ht2, hnodes2, hloc2⟩ :=
    constant_spec hcl1 hheads1 scratch1 hdm1 ((List.getElem?_eq_some_iff.mp hsl).1.trans_le hcl1.listsBound) h
  have hlist2 : ListTablesOK (EngineRd e') := by
    have hlistsUnch : e'.s.list1 = e1.s.list1 ∧ e'.s.list2 = e1.s.list2 ∧
        e'.s.list_ids = e1.s.list_ids := by
      unfold nbe.Engine.constant at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | some _ => obtain ⟨_, heq⟩ := Prod.mk.inj (Result.ok_injective h); rw [← heq]; exact ⟨rfl, rfl, rfl⟩
      | none =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨⟨_, e2⟩, hpush, h⟩ := bind_eq_ok h
        obtain ⟨_, _, _, he2, _, _⟩ := push_spec hpush
        split at h
        · obtain ⟨_, inserted, h⟩ := bind_eq_ok h
          obtain ⟨_, heq⟩ := Prod.mk.inj (Result.ok_injective h)
          rw [heq] at inserted
          cases active : e2.region <;>
            simp only [nbe.region.Engine.insert_head, core.option.Option.as_mut, active, bind_ok] at inserted <;>
            obtain ⟨_, _, eq⟩ := bind_eq_ok inserted <;> cases Result.ok_injective eq <;>
            rw [he2] <;> exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, heq⟩ := Prod.mk.inj (Result.ok_injective h); rw [← heq, he2]; exact ⟨rfl, rfl, rfl⟩
    exact hlist1.mono hext2 (fun k w hhas => hlistsUnch.1 ▸ hhas)
      (fun k w hhas => hlistsUnch.2.1 ▸ hhas) (fun k w hmem => hlistsUnch.2.2 ▸ hmem)
  exact ⟨⟨l, sl, c, hext2.lists _ _ hsl, hslVal, hslot, fun vw h' hdm' => hc vw (h'.trans henv1.symm) hdm'⟩,
    hext1.trans hext2, hcl2, hlist2, hheads2,
    henv2.trans henv1, ht2.trans ht1, hnodes2.trans hnodes1, hloc2.trans hloc1⟩

/-- `nbe.View.impl.packed` depends only on `vw.packed` and `vw.t`. -/
theorem view_packed_eq_of_fields {vw1 vw2 : nbe.View} {id : Std.U32}
    (hpacked : vw1.packed = vw2.packed) (ht : vw1.t = vw2.t) :
    nbe.View.impl.packed vw1 id = nbe.View.impl.packed vw2 id := by
  unfold nbe.View.impl.packed
  rw [hpacked, ht]

theorem EngineNatLit.of_fields {e1 e2 : nbe.Engine} {id : Std.U32} {n : num_bigint.biguint.BigUint}
    (ht : e2.t = e1.t) (hpacked : e2.packed = e1.packed) (h : EngineNatLit e1 id n) :
    EngineNatLit e2 id n := by
  obtain ⟨vw, p, st, idx, hvw, hp, hkind, hst, hidx, hnat⟩ := h
  obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
  refine ⟨nbe.View.mk e2.t e2.s e2.packed e2.extra e2.decl_meta e2.env e2.known,
    p, st, idx, rfl, ?_, hkind, ht ▸ hst, hidx, hnat⟩
  rw [view_packed_eq_of_fields (hpacked.trans hpv.symm) (ht.trans htv.symm)]
  exact hp

theorem insert_literal_effect {e out : nbe.Engine} {id : U32} {v : nbe.V}
    (call : nbe.region.Engine.insert_literal e id v = ok out) :
    out = { e with region := out.region, s := { e.s with literals := out.s.literals } } ∧
    ∀ x w, (x, w) ∈ out.s.literals.contents.entries →
      (x = id ∧ w = v) ∨ (x, w) ∈ e.s.literals.contents.entries := by
  cases active : e.region <;>
    simp only [nbe.region.Engine.insert_literal, core.option.Option.as_mut, active, bind_ok] at call <;>
    obtain ⟨⟨_, _⟩, inserted, call⟩ := bind_eq_ok call <;> cases Result.ok_injective call
  · exact ⟨rfl, hashmap_insert_entries_mem Leap.Refinement.Models.eqSpec_u32 inserted⟩
  · exact ⟨rfl, fun _ _ h => .inr h⟩

/-- `nbe.Engine.literal` interns a `PackedKind.Nat` literal via `nat` or pushes `Val.Str id`,
preserving `StoreClearable`, `StoreExtends`, `NatIdsOK`, and `LiteralsMapOK`. -/
theorem literal_spec {e e' : nbe.Engine} {id : Std.U32} {v : nbe.V}
    (hcl : StoreClearable e.s) (hnat : NatIdsOK (EngineRd e)) (hlit : LiteralsMapOK e)
    (scratch : ScratchOK e NatIdsOK)
    (literals : ∀ f, e.region = some f → LiteralsMapOK { e with s := { e.s with literals := f.scratch.literals } })
    (h : nbe.Engine.literal e id = ok (v, e')) :
    ((∃ n i, EngineNatLit e id n ∧
        (EngineRd e').slotVal v = some (.Nat i) ∧ (EngineRd e').NatAt i n.val) ∨
      (EngineRd e').slotVal v = some (.Str id)) ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    NatIdsOK (EngineRd e') ∧
    LiteralsMapOK e' ∧
    e'.env = e.env ∧ e'.t = e.t ∧ e'.packed = e.packed ∧ e'.locals = e.locals := by
  unfold nbe.Engine.literal at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_, .refl _, hcl, hnat, hlit, rfl, rfl, rfl, rfl⟩
    rcases lookup_literal_mem ho with hit | ⟨f, active, hit⟩
    · exact hlit _ _ hit
    · rcases literals f active _ _ hit with ⟨n, i, lit, slot, natAt⟩ | str
      · exact .inl ⟨n, i, EngineNatLit.of_fields (e1 := { e with s := { e.s with literals := f.scratch.literals } }) (e2 := e) rfl rfl lit, slot, natAt⟩
      · exact .inr str
  | none =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
    have hlitMono : ∀ (e2 : nbe.Engine),
        StoreExtends (EngineRd e) (EngineRd e2) →
        e2.t = e.t → e2.packed = e.packed →
        ∀ k w, (k, w) ∈ e.s.literals.contents.entries →
          (∃ n i, EngineNatLit e2 k n ∧
            (EngineRd e2).slotVal w = some (.Nat i) ∧ (EngineRd e2).NatAt i n.val) ∨
          (EngineRd e2).slotVal w = some (.Str k) := by
      intro e2 hext ht2 hp2 k w hmem
      rcases hlit k w hmem with ⟨n, i, hnl, hsw, ⟨bn, hbn, hbv⟩⟩ | hstr
      · exact Or.inl ⟨n, i, hnl.of_fields ht2 hp2, hext.vals w _ hsw, bn, hext.nats _ _ hbn, hbv⟩
      · exact Or.inr (hext.vals w _ hstr)
    cases pk with
    | Nat =>
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
      obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
      obtain ⟨n2, hn2, h⟩ := bind_eq_ok h
      rw [num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone_spec] at hn2
      cases Result.ok_injective hn2
      obtain ⟨⟨v1, e1⟩, hnatCall, h⟩ := bind_eq_ok h
      obtain ⟨e2, put, h⟩ := bind_eq_ok h
      obtain ⟨shape, entries⟩ := insert_literal_effect put
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨⟨i, hslot, hnatAt⟩, _, hext1, hcl1, hnat1, hlitsEq, henv1, ht1, hpacked1, hloc1⟩ :=
        nat_spec hcl hnat scratch hnatCall
      have hext2 : StoreExtends (EngineRd e1)
          (EngineRd { e1 with s := { e1.s with literals := e2.s.literals } }) :=
        StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hext := hext1.trans hext2
      have hcl' : StoreClearable { e1.s with literals := e2.s.literals } := by
        exact { hcl1 with }
      have hnat' : NatIdsOK (EngineRd { e1 with s := { e1.s with literals := e2.s.literals } }) :=
        hnat1.mono hext2 (fun _ _ hm' => hm')
      have hnl : EngineNatLit e id bu := ⟨vw, p, st, idx, hvw, hp, hpk, hst, hidx, hbu⟩
      have hlit' : LiteralsMapOK { e1 with s := { e1.s with literals := e2.s.literals } } := by
        intro k w hmem
        rcases entries k w hmem with ⟨rfl, rfl⟩ | hold
        · exact Or.inl ⟨bu, i, hnl.of_fields ht1 hpacked1, hslot, hnatAt⟩
        · exact hlitMono _ hext ht1 hpacked1 k w (hlitsEq ▸ hold)
      rw [shape]
      exact ⟨Or.inl ⟨bu, i, hnl, hslot, hnatAt⟩,
        hext, hcl', hnat', hlit', henv1, ht1, hpacked1, hloc1⟩
    | _ =>
      obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
      obtain ⟨e2, put, h⟩ := bind_eq_ok h
      obtain ⟨shape, entries⟩ := insert_literal_effect put
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨_, _, hslot, he1, hext1, hcl1⟩ := push_spec hpush
      have hext2 : StoreExtends (EngineRd e1)
          (EngineRd { e1 with s := { e1.s with literals := e2.s.literals } }) :=
        StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hext := hext1.trans hext2
      have hcl1' := hcl1 hcl
      have hcl' : StoreClearable { e1.s with literals := e2.s.literals } := by
        exact { hcl1' with }
      have hmeta : e1.env = e.env ∧ e1.t = e.t ∧ e1.packed = e.packed ∧ e1.locals = e.locals := by
        rw [he1]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hnat' : NatIdsOK (EngineRd { e1 with s := { e1.s with literals := e2.s.literals } }) :=
        hnat.mono hext (fun _ _ hm' => by rw [he1] at hm'; exact hm')
      have hlit' : LiteralsMapOK { e1 with s := { e1.s with literals := e2.s.literals } } := by
        intro k w hmem
        rcases entries k w hmem with ⟨rfl, rfl⟩ | hold
        · exact Or.inr hslot
        · exact hlitMono _ hext hmeta.2.1 hmeta.2.2.1 k w (by rw [he1] at hold; exact hold)
      rw [shape]
      exact ⟨Or.inr hslot, hext, hcl', hnat', hlit',
        hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2⟩

end Layered.Nbe
