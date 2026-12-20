import Layered.Terms.Store

/-!
# Hash-consed writes of bound variables and binary nodes (`Storage::intern_bound`, `Storage::intern_binary`)

`intern_bound` and `intern_binary` look a node up in the hint chains (and the packed base hints)
and otherwise write it inline or through `push_node_slow`, recording the new handle in the hint
table. Either way they satisfy `NodeSpec`, keep the caches, and keep `TermStoreOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-- The node `intern_binary` writes for a packed kind. -/
def binNode (kind : scope_backend.PackedKind) (a b : U32) : expr_ast.Node :=
  match kind with
  | .App => .App a b
  | .Lam => .Lam a b
  | _ => .Pi a b

/-- The kinds `intern_binary` is called with. -/
def BinKind (kind : scope_backend.PackedKind) : Prop := kind = .App ∨ kind = .Lam ∨ kind = .Pi

theorem binNode_packed {kind : scope_backend.PackedKind} (hk : BinKind kind) (a b : U32) :
    ∀ S u flags rng, packedTerm S ⟨a, b, u, kind, flags, rng⟩ = some (binNode kind a b) := by
  intro S u flags rng
  rcases hk with rfl | rfl | rfl <;> rfl

theorem binNode_match {kind : scope_backend.PackedKind} (a b : U32) :
    (match kind with
      | scope_backend.PackedKind.App => (ok (expr_ast.Node.App a b) : Result expr_ast.Node)
      | scope_backend.PackedKind.Lam => ok (expr_ast.Node.Lam a b)
      | _ => ok (expr_ast.Node.Pi a b)) = ok (binNode kind a b) := by
  cases kind <;> rfl

theorem bound_found {s : scope_backend.Storage} {id i : U32} {p : scope_backend.PackedNode}
    (hwp : ArenaWF s.packed)
    (ho : scope_backend.Storage.try_packed_uncached s (UScalar.cast .Usize id) = ok (some p))
    (hk : p.kind = .Bound) (ha : p.a = i) :
    Found s (.Bound i) id := by
  have hcell : arenaCell s.packed (UScalar.cast .Usize id).val = some p :=
    Result.ok_injective ((hwp.try_packed_uncached_eq _).symm.trans ho)
  rw [cast_usize_val] at hcell
  refine ⟨_, ?_, NodeSame.refl _⟩
  rw [termCell_eq, hcell]
  simp [packedTerm, hk, ha]

theorem binary_found {s : scope_backend.Storage} {id a b : U32} {kind : scope_backend.PackedKind}
    {p : scope_backend.PackedNode} (hwp : ArenaWF s.packed) (hbk : BinKind kind)
    (ho : scope_backend.Storage.try_packed_uncached s (UScalar.cast .Usize id) = ok (some p))
    (hk : p.kind = kind) (ha : p.a = a)
    (hb : p.b = b) : Found s (binNode kind a b) id := by
  have hcell : arenaCell s.packed (UScalar.cast .Usize id).val = some p :=
    Result.ok_injective ((hwp.try_packed_uncached_eq _).symm.trans ho)
  rw [cast_usize_val] at hcell
  refine ⟨_, ?_, NodeSame.refl _⟩
  rw [termCell_eq, hcell]
  obtain ⟨a', b', u, k, f, r⟩ := p
  simp only at hk ha hb
  subst hk ha hb
  exact binNode_packed hbk _ _ _ _ _ _

theorem try_from_result_ok {n : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError}
    {x : U32} (h1 : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok r)
    (h2 : core.result.Result.ok r = ok (some x)) : x.val = n.val ∧ n.val ≤ U32.max := by
  cases r with
  | Ok y =>
    unfold core.result.Result.ok at h2
    cases Result.ok_injective h2
    exact try_from_ok h1
  | Err e =>
    unfold core.result.Result.ok at h2
    cases Result.ok_injective h2

/-! ### `NodeSpec` of the two writes -/

private theorem bound_candidates_found (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (i1 : U32) (hi : hint_index.HintIndex)
    (hwp : ArenaWF s.packed) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi = ok out →
      ∀ id s', out = .inr (id, s') → s' = s ∧ Found s (.Bound i) id := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out h id s' hout
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; cases hout
  | some id0 =>
    simp only [lift, bind_ok] at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact ih _ _ h id s' hout
    | some p =>
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      cases b with
      | false => rw [ite_eq_right Bool.false_ne_true] at h; exact ih _ _ h id s' hout
      | true =>
        rw [ite_eq_left rfl] at h
        split at h
        · rename_i hpa
          cases Result.ok_injective h
          cases hout
          exact ⟨rfl, bound_found hwp ho1 (packedKind_eq_true hb) hpa⟩
        · exact ih _ _ h id s' hout

/-- After a slow write, the hint table records the handle; no arena reads it. -/
private theorem slow_tail {sc self : scope_backend.Storage} {node : expr_ast.Node} {val : U32}
    (hn : NodeSpec sc node (some val, self)) (th : scope_backend.TermHints) :
    NodeSpec sc node (some val, { self with hints := th }) :=
  nodeSpec_transfer (S := self) rfl rfl rfl rfl rfl rfl rfl hn

theorem intern_bound_loop0_spec (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (hwf : TermStoreWF s) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = ok r →
      NodeSpec s (.Bound i) r := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  cases next with
  | none =>
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs1
      | some ph =>
        simp only [lift, bind_ok] at hs1
        obtain ⟨iter, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases s2 with
        | inl _ => cases Result.ok_injective hs1
        | inr q =>
          obtain ⟨i1, s3⟩ := q
          cases Result.ok_injective hs1
          obtain ⟨rfl, hf⟩ := bound_candidates_found s i hash tag ph i _ hwf.packed _ _ hs2 i1 s3 rfl
          exact nodeSpec_reuse hwf hf
    | inl _ =>
      simp only at h
      rcases ite_ok h with ⟨h31, h⟩ | ⟨h31, h⟩
      · wind h
        all_goals first
          | (cases Result.ok_injective h; rfl)
          | (cases Result.ok_injective h; exact nodeSpec_of_fresh (by commit_close hwf (inline_dec hwf)))
      · rcases ite_ok h with ⟨h64, h⟩ | ⟨h64, h⟩
        · clear hs1
          wind h
          all_goals try (cases Result.ok_injective h; rfl)
          cases Result.ok_injective h
          clear ih
          obtain ⟨hxw, -⟩ := try_from_result_ok (by assumption) (by assumption)
          have hwb := hwf.wideMasksBound
          gather_store_facts hwf
          have hu := u32_max_le_usize_max
          have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
          refine nodeSpec_of_fresh (commit_packed' hwf (by omega) (by omega) (by assumption)
            (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
            ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ ?_ rfl ⟨_, rfl, NodeSame.refl _⟩)
          subst_vars
          simp only [u32_wide_sub_one, u32_wide_low_val, ge_iff_le, UScalar.le_equiv, not_le] at *
          obtain ⟨st, -, hl⟩ := SideStep.push hwf.wide_masks (by omega) (by assumption)
          exact ⟨st.wf, st.ext, by simp at *; omega⟩
        · simp only [lift, bind_ok] at h
          rcases ite_ok h with ⟨hm, h⟩ | ⟨hm, h⟩
          · wind h
            all_goals first
              | (cases Result.ok_injective h; rfl)
              | (cases Result.ok_injective h; exact nodeSpec_of_fresh (by commit_close hwf (inline_dec hwf)))
          · obtain ⟨⟨o1, self⟩, hslow, h⟩ := bind_eq_ok h
            have hn := push_node_slow_spec hwf hslow
            cases o1 with
            | none => cases Result.ok_injective h; exact hn
            | some val =>
              obtain ⟨th, -, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact slow_tail hn th
  | some id =>
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs1
      | some pk =>
        obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases b with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hs2
          cases Result.ok_injective hs2
          cases Result.ok_injective hs1
        | true =>
          rw [ite_eq_left rfl] at hs2
          split at hs2
          · rename_i hpa
            cases Result.ok_injective hs2
            cases Result.ok_injective hs1
            exact nodeSpec_reuse hwf (bound_found hwf.packed ho (packedKind_eq_true hb) hpa)
          · cases Result.ok_injective hs2
            cases Result.ok_injective hs1
    | inl _ =>
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨next1, -, h⟩ := bind_eq_ok h
      exact ih _ _ h

/-- `Storage::intern_bound` (`scope_backend.rs`) satisfies `NodeSpec` for `Bound i`. -/
theorem intern_bound_spec {s : scope_backend.Storage} {i : U32} {r : Option U32 × scope_backend.Storage}
    (hwf : TermStoreWF s) (h : scope_backend.Storage.intern_bound s i = ok r) :
    NodeSpec s (.Bound i) r := by
  unfold scope_backend.Storage.intern_bound at h
  simp only [lift, bind_ok] at h
  obtain ⟨hash, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  obtain ⟨next, -, h⟩ := bind_eq_ok h
  exact intern_bound_loop0_spec s i hash _ hwf _ _ h

private theorem binary_candidates_found (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool)
    (ph : alloc.sync.Arc hint_index.HintIndex) (node : expr_ast.Node) (hi : hint_index.HintIndex)
    (hwp : ArenaWF s.packed) (hbk : BinKind kind) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
        ph node hi = ok out →
      ∀ id s', out = .inr (id, s') → s' = s ∧ Found s (binNode kind a b) id := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out h id s' hout
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; cases hout
  | some id0 =>
    simp only [lift, bind_ok] at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact ih _ _ h id s' hout
    | some p =>
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      cases b1 with
      | false => rw [ite_eq_right Bool.false_ne_true] at h; exact ih _ _ h id s' hout
      | true =>
        rw [ite_eq_left rfl] at h
        split at h
        · rename_i hpa
          split at h
          · rename_i hpb
            cases Result.ok_injective h
            cases hout
            exact ⟨rfl, binary_found hwp hbk ho1 (packedKind_eq_true hb1) hpa hpb⟩
          · exact ih _ _ h id s' hout
        · exact ih _ _ h id s' hout

/-- What one round of `intern_binary`'s lookup loop returns: a final outcome, or a handle and store. -/
def BinLoopOut (s : scope_backend.Storage) (node : expr_ast.Node) :
    _root_.Sum (Option U32 × scope_backend.Storage) (U32 × scope_backend.Storage) → Prop
  | .inl p => NodeSpec s node p
  | .inr p => NodeSpec s node (some p.1, p.2)

theorem intern_binary_loop0_spec (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool)
    (hbk : BinKind kind) (hwf : TermStoreWF s) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
        ok out → BinLoopOut s (binNode kind a b) out := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    cases s2 with
    | inr p =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      rcases ite_ok hs2 with ⟨-, hs2⟩ | ⟨-, hs2⟩
      · obtain ⟨o, -, hs2⟩ := bind_eq_ok hs2
        cases o with
        | none => cases Result.ok_injective hs2
        | some ph =>
          simp only [lift, bind_ok] at hs2
          obtain ⟨nd, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨iter, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
          cases s3 with
          | inl _ => cases Result.ok_injective hs2
          | inr q =>
            obtain ⟨i, s4⟩ := q
            cases Result.ok_injective hs2
            obtain ⟨rfl, hf⟩ := binary_candidates_found s kind binder tw a b len hash tag ib ph nd _ hwf.packed hbk
              _ _ hs3 i s4 rfl
            exact nodeSpec_reuse hwf hf
      · cases Result.ok_injective hs2
    | inl kind1 =>
      have hk1 : kind1 = kind := by
        rcases ite_ok hs2 with ⟨-, hq2⟩ | ⟨-, hq2⟩
        · obtain ⟨o, -, hq3⟩ := bind_eq_ok hq2
          cases o with
          | none => cases Result.ok_injective hq3; rfl
          | some ph =>
            simp only [lift, bind_ok] at hq3
            obtain ⟨nd, -, hq4⟩ := bind_eq_ok hq3
            obtain ⟨iter, -, hq5⟩ := bind_eq_ok hq4
            obtain ⟨s3, -, hq6⟩ := bind_eq_ok hq5
            cases s3 with
            | inl _ => cases Result.ok_injective hq6; rfl
            | inr q => obtain ⟨i, s4⟩ := q; cases Result.ok_injective hq6
        · cases Result.ok_injective hq2; rfl
      clear hs2
      simp only [hk1] at hs1
      obtain ⟨⟨o, self⟩, hpush, hc1⟩ := bind_eq_ok hs1
      have hpr := push_binary_inline_spec hwf (binNode_packed hbk a b) hpush
      obtain ⟨s3, hs3, hc2⟩ := bind_eq_ok hc1
      obtain ⟨s4, hs4, hc3⟩ := bind_eq_ok hc2
      have key : (∀ self1 index, s3 = .inl (self1, index) →
            NodeSpec s (binNode kind a b) (some index, self1)) ∧
          (∀ p, s3 = .inr p → NodeSpec s (binNode kind a b) p) := by
        cases o with
        | none =>
          cases (hpr : self = s)
          simp only at hs3
          obtain ⟨nd, hnd, hq7⟩ := bind_eq_ok hs3
          have hnd' : nd = binNode kind a b := by
            rcases hbk with rfl | rfl | rfl <;> exact (Result.ok_injective hnd).symm
          subst hnd'
          obtain ⟨⟨o1, self1⟩, hslow, hq8⟩ := bind_eq_ok hq7
          have hn := push_node_slow_spec hwf hslow
          cases o1 with
          | none =>
            cases Result.ok_injective hq8
            exact ⟨fun _ _ he => (by cases he), fun p hp => by cases hp; exact hn⟩
          | some val =>
            cases Result.ok_injective hq8
            exact ⟨fun _ _ he => by cases he; exact hn, fun p hp => by cases hp⟩
        | some res =>
          cases res with
          | none =>
            cases (hpr : self = s)
            cases Result.ok_injective hs3
            exact ⟨fun _ _ he => (by cases he), fun p hp => by cases hp; rfl⟩
          | some val =>
            cases Result.ok_injective hs3
            exact ⟨fun _ _ he => by cases he; exact nodeSpec_of_push hpr, fun p hp => by cases hp⟩
      cases s3 with
      | inl q =>
        obtain ⟨self1, index⟩ := q
        obtain ⟨th, -, hq9⟩ := bind_eq_ok hs4
        cases Result.ok_injective hq9
        cases Result.ok_injective hc3
        cases Result.ok_injective h
        exact slow_tail (key.1 _ _ rfl) th
      | inr q =>
        cases Result.ok_injective hs4
        cases Result.ok_injective hc3
        cases Result.ok_injective h
        exact key.2 _ rfl
  | some id =>
    simp only [lift, bind_ok] at hs1
    obtain ⟨o, ho, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    cases s2 with
    | inr p =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs2
      | some pk =>
        obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
        cases b1 with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hs3
          cases Result.ok_injective hs3
          cases Result.ok_injective hs2
        | true =>
          rw [ite_eq_left rfl] at hs3
          obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
          split at hs4
          · rename_i hpa
            split at hs4
            · rename_i hpb
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs2
              exact nodeSpec_reuse hwf (binary_found hwf.packed hbk ho (packedKind_eq_true hb1) hpa hpb)
            · cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs2
          · cases Result.ok_injective hs4
            cases Result.ok_injective hs3
            cases Result.ok_injective hs2
    | inl _ =>
      simp only at hs1
      obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨next1, -, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      exact ih _ _ h

/-- `Storage::intern_binary` (`scope_backend.rs`) satisfies `NodeSpec` for the node its kind
describes. -/
theorem intern_binary_spec {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {tw : U64} {a b : U32} {r : Option U32 × scope_backend.Storage} (hbk : BinKind kind)
    (hwf : TermStoreWF s) (h : scope_backend.Storage.intern_binary s kind binder tw a b = ok r) :
    NodeSpec s (binNode kind a b) r := by
  unfold scope_backend.Storage.intern_binary at h
  simp only [lift, bind_ok] at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · cases Result.ok_injective h; rfl
  · rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · cases Result.ok_injective h; rfl
    · obtain ⟨i3, -, h⟩ := bind_eq_ok h
      obtain ⟨hash, -, h⟩ := bind_eq_ok h
      obtain ⟨ib, -, h⟩ := bind_eq_ok h
      obtain ⟨next, -, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hl := intern_binary_loop0_spec s kind binder tw a b len hash _ ib hbk hwf _ _ hsm
      cases sm with
      | inl p => cases Result.ok_injective h; exact hl
      | inr p =>
        obtain ⟨i5, s1⟩ := p
        cases Result.ok_injective h
        exact hl

/-! ### The caches and `TermStoreOK` -/

/-- What a write keeps: the caches, and `TermStoreOK` whenever it returns a handle. -/
def InternOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage)
    (r : Option U32 × scope_backend.Storage) : Prop :=
  KeepsCaches s r.2 ∧ ∀ j, r.1 = some j → TermStoreOK L r.2

theorem internOK_same {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hok : TermStoreOK L s) (o : Option U32) : InternOK L s (o, s) :=
  ⟨.refl _, fun _ _ => hok⟩

/-- `push_node_slow` keeps `TermStoreOK` for a node whose children are cells of the store. -/
theorem push_node_slow_ok {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {i : U32} (hok : TermStoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node) (hcb : NodeChildrenBefore node (termLen s))
    (h : scope_backend.Storage.push_node_slow s node leaf = ok (some i, s')) : TermStoreOK L s' := by
  have hwf := hok.store
  obtain ⟨raw0, hraw0⟩ := rawOfNode_exists hcb hok.decodes
  unfold scope_backend.Storage.push_node_slow at h
  obtain ⟨om, hom, h'⟩ := bind_eq_ok h
  cases om with
  | none => cases (Prod.mk.inj (Result.ok_injective h')).1
  | some mt =>
    simp only at h'
    obtain ⟨hwf', hx', hf', hlen', hi', -⟩ := pack_and_push_spec hwf h'
    obtain ⟨hk, -⟩ := pack_and_push_meta (L := L) hwf hok.tailBase hraw0 (meta_of_exact hok hom hraw0)
      (meta_of_poly hok hleaf hom hraw0) h'
    exact hok.push_cell (hshape := hk.shape) (hend := hk.tailEnd hok.freeBounds.tailEnd) (hbl := hk.baseLen) hwf' hx' hlen' hi' hf' hcb hin hk.bounds hk.older
      (fun hne => by rw [hlen']; exact hk.base hne)
      (fun p raw hp hr => (pack_and_push_meta hwf hok.tailBase hr (meta_of_exact hok hom hr)
        (meta_of_poly hok hleaf hom hr) h').2 p hp)

theorem slow_internOK {L : verified_arena.Arena level_ast.Univ} {s self : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {val : U32} (hok : TermStoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node) (hcb : NodeChildrenBefore node (termLen s))
    (hslow : scope_backend.Storage.push_node_slow s node leaf = ok (some val, self))
    (th : scope_backend.TermHints) : InternOK L s (some val, { self with hints := th }) :=
  ⟨(push_node_slow_keeps hok.store hslow : KeepsCaches s self), fun _ _ =>
    (push_node_slow_ok hok hleaf hin hcb hslow).congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- An inline `Bound` cell committed at the end of the packed arena keeps `TermStoreOK`. -/
theorem bound_push_ok {L : verified_arena.Arena level_ast.Univ} {s S : scope_backend.Storage}
    {pn : scope_backend.PackedNode} {val i : U32} (hok : TermStoreOK L s)
    (hk : TermStoreWF S ∧ TermArenasExtend s S ∧ Found S (.Bound i) val ∧ termLen S = termLen s + 1 ∧
      val.val = termLen s)
    (hpush : verified_arena.Arena.push s.packed pn = ok S.packed) (hroom : arenaLen s.packed < Usize.max)
    (hfb : S.free_bounds = s.free_bounds) (hft : S.free_tail = s.free_tail)
    (hftb : S.free_tail_base = s.free_tail_base) (hbl : S.base_len = s.base_len) (hmeta : CellMetaOK L S val pn (.bound i.val)) :
    TermStoreOK L S := by
  obtain ⟨hwf', hx, hf, hlen, hidx⟩ := hk
  obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hok.store.packed hroom hpush
  have hkept := tailKept_plain hok.tailBase hfb hft hftb hbl
  refine hok.push_cell (hshape := hkept.shape) (hend := hkept.tailEnd hok.freeBounds.tailEnd) (hbl := hkept.baseLen) hwf' hx hlen hidx hf trivial trivial hkept.bounds hkept.older
    (fun hne => by rw [hlen]; exact hkept.base hne) (fun p raw hp hr => ?_)
  simp only [RawOfNode] at hr
  subst hr
  rw [hidx] at hp
  change arenaCell S.packed (arenaLen s.packed) = some p at hp
  rw [hc1] at hp
  cases hp
  exact hmeta

theorem intern_bound_loop0_ok {L : verified_arena.Arena level_ast.Univ} (s : scope_backend.Storage)
    (i : U32) (hash : U64) (tag : U32) (hok : TermStoreOK L s) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = ok r → InternOK L s r := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  have hwf := hok.store
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  cases next with
  | none =>
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs1
      | some ph =>
        simp only [lift, bind_ok] at hs1
        obtain ⟨iter, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases s2 with
        | inl _ => cases Result.ok_injective hs1
        | inr q =>
          obtain ⟨i1, s3⟩ := q
          cases Result.ok_injective hs1
          obtain ⟨rfl, -⟩ := bound_candidates_found s i hash tag ph i _ hwf.packed _ _ hs2 i1 s3 rfl
          exact internOK_same hok _
    | inl _ =>
      simp only at h
      clear hs1
      rcases ite_ok h with ⟨h31, h⟩ | ⟨h31, h⟩
      · have h31' : i.val < 31 := by have := (UScalar.lt_equiv _ _).mp h31; simpa using this
        simp only [lift, bind_ok] at h
        obtain ⟨len, hlen, h⟩ := bind_eq_ok h
        have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
        obtain ⟨o1, hno, h⟩ := bind_eq_ok h
        cases o1 with
        | none => cases Result.ok_injective h; exact internOK_same hok _
        | some val =>
          obtain ⟨hidx, -, hroom⟩ := next_index_some hno
          rw [hlenv] at hidx hroom
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨th, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ?_⟩
          refine bound_push_ok (val := val) hok ?_ ha1 (by omega) rfl rfl rfl rfl (bound_short_cell h31')
          exact commit_packed' hwf hidx hroom ha1 (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
            ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩
            rfl ⟨_, rfl, NodeSame.refl _⟩
      · rcases ite_ok h with ⟨h64, h⟩ | ⟨h64, h⟩
        · have hge' : 31 ≤ i.val := by
            have := (UScalar.lt_equiv _ _).not.mp h31; simp at this; omega
          have h64' : i.val < 64 := by have := (UScalar.lt_equiv _ _).mp h64; simpa using this
          obtain ⟨len, hlen, h⟩ := bind_eq_ok h
          have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
          obtain ⟨o1, hno, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h; exact internOK_same hok _
          | some val =>
            obtain ⟨hidx, -, hroom⟩ := next_index_some hno
            rw [hlenv] at hidx hroom
            obtain ⟨wl, hwl, h⟩ := bind_eq_ok h
            have hwlv := arena_len_of_bounded hwf.wide_masks.bounded hwl
            obtain ⟨rr, hr, h⟩ := bind_eq_ok h
            obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
            cases o2 with
            | none => cases Result.ok_injective h; exact internOK_same hok _
            | some widx =>
              obtain ⟨hwidx, -⟩ := try_from_result_ok hr ho2
              simp only [wide_bit_eq, lift, bind_ok] at h
              have hwb : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by
                rw [U32.wrapping_sub_val_eq, UScalar.size_def]; rfl
              rcases ite_ok h with ⟨-, h⟩ | ⟨hwlt, h⟩
              · cases Result.ok_injective h; exact internOK_same hok _
              · have hwlt' : widx.val < 2 ^ 31 - 1 := by
                  have : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ widx.val := hwlt
                  omega
                obtain ⟨wa, hwa, h⟩ := bind_eq_ok h
                obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
                obtain ⟨th, -, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                have hwbd := hwf.wideMasksBound
                obtain ⟨hwst, hwc, hwl1⟩ := SideStep.push hwf.wide_masks (by omega) hwa
                refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ?_⟩
                refine bound_push_ok (val := val) hok ?_ ha1 (by omega) rfl rfl rfl rfl (bound_wide_cell hge' h64' hwlt'
                  (by change arenaCell wa widx.val = _; rw [hwidx, hwlv]; exact hwc))
                exact commit_packed' hwf hidx hroom ha1 (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
                  ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩
                  ⟨hwst.wf, hwst.ext, by change arenaLen wa < 2 ^ 31; omega⟩ rfl ⟨_, rfl, NodeSame.refl _⟩
        · simp only [lift, bind_ok] at h
          rcases ite_ok h with ⟨hm, h⟩ | ⟨hm, h⟩
          · have hm' : i.val < 65534 := by
              have := (UScalar.lt_equiv _ _).mp hm; rw [u16_max_minus_one_val] at this; simpa using this
            obtain ⟨len, hlen, h⟩ := bind_eq_ok h
            have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
            obtain ⟨o1, hno, h⟩ := bind_eq_ok h
            cases o1 with
            | none => cases Result.ok_injective h; exact internOK_same hok _
            | some val =>
              obtain ⟨hidx, -, hroom⟩ := next_index_some hno
              rw [hlenv] at hidx hroom
              obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨th, -, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ?_⟩
              refine bound_push_ok (val := val) hok ?_ ha1 (by omega) rfl rfl rfl rfl (bound_all_cell hm')
              exact commit_packed' hwf hidx hroom ha1 (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
                ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩
                rfl ⟨_, rfl, NodeSame.refl _⟩
          · obtain ⟨⟨o1, self⟩, hslow, h⟩ := bind_eq_ok h
            cases o1 with
            | none =>
              cases Result.ok_injective h
              have hn := push_node_slow_spec hwf hslow
              cases (hn : self = s)
              exact internOK_same hok _
            | some val =>
              obtain ⟨th, -, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact slow_internOK (node := .Bound i) hok (fun _ => trivial) trivial trivial hslow th
  | some id =>
    simp only [lift, bind_ok] at h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs1
      | some pk =>
        obtain ⟨b, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases b with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hs2
          cases Result.ok_injective hs2
          cases Result.ok_injective hs1
        | true =>
          rw [ite_eq_left rfl] at hs2
          split at hs2
          · cases Result.ok_injective hs2
            cases Result.ok_injective hs1
            exact internOK_same hok _
          · cases Result.ok_injective hs2
            cases Result.ok_injective hs1
    | inl _ =>
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨next1, -, h⟩ := bind_eq_ok h
      exact ih _ _ h

/-- `Storage::intern_bound` keeps the caches, and `TermStoreOK` when it returns a handle. -/
theorem intern_bound_ok {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {i : U32}
    {r : Option U32 × scope_backend.Storage} (hok : TermStoreOK L s)
    (h : scope_backend.Storage.intern_bound s i = ok r) : InternOK L s r := by
  unfold scope_backend.Storage.intern_bound at h
  simp only [lift, bind_ok] at h
  obtain ⟨hash, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  obtain ⟨next, -, h⟩ := bind_eq_ok h
  exact intern_bound_loop0_ok s i hash _ hok _ _ h

/-- The binder flag `intern_binary` is called with for each kind. -/
def BinFlags (kind : scope_backend.PackedKind) (binder : Bool) : Prop :=
  (kind = .App ∧ binder = false) ∨ (kind = .Lam ∧ binder = true) ∨ (kind = .Pi ∧ binder = true)

theorem BinFlags.kind {kind : scope_backend.PackedKind} {binder : Bool} (h : BinFlags kind binder) :
    BinKind kind := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- An inline binary cell keeps `TermStoreOK` when both children are cells of the store. -/
theorem bin_inline_ok {L : verified_arena.Arena level_ast.Univ} {s self : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b val : U32} (hok : TermStoreOK L s)
    (hf : BinFlags kind binder) (ha : a.val < termLen s) (hb : b.val < termLen s)
    (h : scope_backend.Storage.push_binary_inline s kind binder a b = ok (some (some val), self)) :
    TermStoreOK L self ∧ KeepsCaches s self := by
  have hwf := hok.store
  obtain ⟨hwf', hx', hf', hlen', hi', hkc⟩ := push_binary_inline_spec hwf (binNode_packed hf.kind a b) h
  have hcb : NodeChildrenBefore (binNode kind a b) (termLen s) := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨ha, hb⟩
  have hin : NodeLevelsOK (fun l => l.val < arenaLen L) (binNode kind a b) := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
  have hmeta : ∀ raw, RawOfNode (termCell s) (binNode kind a b) raw →
      TailKept s self ∧ ∀ p, arenaCell self.packed val.val = some p → CellMetaOK L self val p raw := by
    intro raw hr
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> obtain ⟨ra, rb, rfl, hra, hrb⟩ := hr <;>
      exact push_binary_inline_meta hok hra hrb (by simp [RawTerm.looseBound])
        (fun k => by simp [RawTerm.Occurs]) (by simp [RawTerm.freeBound]) (fun h1 h2 => ⟨h1, h2⟩)
        (fun h => by rcases h with h | h | h | h | h <;> cases h) (fun _ h => nomatch h) h
  obtain ⟨raw0, hraw0⟩ := rawOfNode_exists hcb hok.decodes
  obtain ⟨hk, -⟩ := hmeta raw0 hraw0
  exact ⟨hok.push_cell (hshape := hk.shape) (hend := hk.tailEnd hok.freeBounds.tailEnd) (hbl := hk.baseLen) hwf' hx' hlen' hi' hf' hcb hin hk.bounds hk.older
    (fun hne => by rw [hlen']; exact hk.base hne) (fun p raw hp hr => (hmeta raw hr).2 p hp), hkc⟩

/-- What one round of `intern_binary`'s lookup loop keeps. -/
def BinLoopOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) :
    _root_.Sum (Option U32 × scope_backend.Storage) (U32 × scope_backend.Storage) → Prop
  | .inl p => InternOK L s p
  | .inr p => InternOK L s (some p.1, p.2)

theorem intern_binary_loop0_ok {L : verified_arena.Arena level_ast.Univ} (s : scope_backend.Storage)
    (kind : scope_backend.PackedKind) (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64)
    (tag : U32) (ib : Bool) (hf : BinFlags kind binder) (ha : a.val < termLen s) (hb : b.val < termLen s)
    (hok : TermStoreOK L s) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
        ok out → BinLoopOK L s out := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out h
  have hwf := hok.store
  have hbk := hf.kind
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    cases s2 with
    | inr p =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      rcases ite_ok hs2 with ⟨-, hs2⟩ | ⟨-, hs2⟩
      · obtain ⟨o, -, hs2⟩ := bind_eq_ok hs2
        cases o with
        | none => cases Result.ok_injective hs2
        | some ph =>
          simp only [lift, bind_ok] at hs2
          obtain ⟨nd, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨iter, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
          cases s3 with
          | inl _ => cases Result.ok_injective hs2
          | inr q =>
            obtain ⟨i, s4⟩ := q
            cases Result.ok_injective hs2
            obtain ⟨rfl, -⟩ := binary_candidates_found s kind binder tw a b len hash tag ib ph nd _ hwf.packed hbk
              _ _ hs3 i s4 rfl
            exact internOK_same hok _
      · cases Result.ok_injective hs2
    | inl kind1 =>
      have hk1 : kind1 = kind := by
        rcases ite_ok hs2 with ⟨-, hq2⟩ | ⟨-, hq2⟩
        · obtain ⟨o, -, hq3⟩ := bind_eq_ok hq2
          cases o with
          | none => cases Result.ok_injective hq3; rfl
          | some ph =>
            simp only [lift, bind_ok] at hq3
            obtain ⟨nd, -, hq4⟩ := bind_eq_ok hq3
            obtain ⟨iter, -, hq5⟩ := bind_eq_ok hq4
            obtain ⟨s3, -, hq6⟩ := bind_eq_ok hq5
            cases s3 with
            | inl _ => cases Result.ok_injective hq6; rfl
            | inr q => obtain ⟨i, s4⟩ := q; cases Result.ok_injective hq6
        · cases Result.ok_injective hq2; rfl
      clear hs2
      simp only [hk1] at hs1
      obtain ⟨⟨o, self⟩, hpush, hc1⟩ := bind_eq_ok hs1
      have hpr := push_binary_inline_spec hwf (binNode_packed hbk a b) hpush
      obtain ⟨s3, hs3, hc2⟩ := bind_eq_ok hc1
      obtain ⟨s4, hs4, hc3⟩ := bind_eq_ok hc2
      have hcb : NodeChildrenBefore (binNode kind a b) (termLen s) := by
        rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨ha, hb⟩
      have hin : NodeLevelsOK (fun l => l.val < arenaLen L) (binNode kind a b) := by
        rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
      have hleaf : false = false → NodeLevelsOK (LevelClosedA (arenaCell L)) (binNode kind a b) := by
        intro _; rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
      have key : (∀ self1 index, s3 = .inl (self1, index) → KeepsCaches s self1 ∧ TermStoreOK L self1) ∧
          (∀ p, s3 = .inr p → InternOK L s p) := by
        cases o with
        | none =>
          cases (hpr : self = s)
          simp only at hs3
          obtain ⟨nd, hnd, hq7⟩ := bind_eq_ok hs3
          have hnd' : nd = binNode kind a b := by
            rcases hbk with rfl | rfl | rfl <;> exact (Result.ok_injective hnd).symm
          subst hnd'
          obtain ⟨⟨o1, self1⟩, hslow, hq8⟩ := bind_eq_ok hq7
          cases o1 with
          | none =>
            cases Result.ok_injective hq8
            have hn := push_node_slow_spec hwf hslow
            cases (hn : self1 = s)
            exact ⟨fun _ _ he => (by cases he), fun p hp => by cases hp; exact internOK_same hok _⟩
          | some val =>
            cases Result.ok_injective hq8
            exact ⟨fun _ _ he => by
              cases he
              exact ⟨(push_node_slow_keeps hwf hslow : KeepsCaches s self1),
                push_node_slow_ok hok hleaf hin hcb hslow⟩, fun p hp => by cases hp⟩
        | some res =>
          cases res with
          | none =>
            cases (hpr : self = s)
            cases Result.ok_injective hs3
            exact ⟨fun _ _ he => (by cases he), fun p hp => by cases hp; exact internOK_same hok _⟩
          | some val =>
            cases Result.ok_injective hs3
            obtain ⟨hst, hkc⟩ := bin_inline_ok hok hf ha hb hpush
            exact ⟨fun _ _ he => by cases he; exact ⟨hkc, hst⟩, fun p hp => by cases hp⟩
      cases s3 with
      | inl q =>
        obtain ⟨self1, index⟩ := q
        obtain ⟨th, -, hq9⟩ := bind_eq_ok hs4
        cases Result.ok_injective hq9
        cases Result.ok_injective hc3
        cases Result.ok_injective h
        obtain ⟨hkc, hst⟩ := key.1 _ _ rfl
        exact ⟨hkc, fun _ _ => hst.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
      | inr q =>
        cases Result.ok_injective hs4
        cases Result.ok_injective hc3
        cases Result.ok_injective h
        exact key.2 _ rfl
  | some id =>
    simp only [lift, bind_ok] at hs1
    obtain ⟨o, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    cases s2 with
    | inr p =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs2
      | some pk =>
        obtain ⟨b1, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
        cases b1 with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hs3
          cases Result.ok_injective hs3
          cases Result.ok_injective hs2
        | true =>
          rw [ite_eq_left rfl] at hs3
          obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
          split at hs4
          · split at hs4
            · cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs2
              exact internOK_same hok _
            · cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs2
          · cases Result.ok_injective hs4
            cases Result.ok_injective hs3
            cases Result.ok_injective hs2
    | inl _ =>
      simp only at hs1
      obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨next1, -, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      exact ih _ _ h

/-- `Storage::intern_binary` keeps the caches, and `TermStoreOK` when it returns a handle. -/
theorem intern_binary_ok {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {tw : U64} {a b : U32}
    {r : Option U32 × scope_backend.Storage} (hf : BinFlags kind binder) (hok : TermStoreOK L s)
    (h : scope_backend.Storage.intern_binary s kind binder tw a b = ok r) : InternOK L s r := by
  unfold scope_backend.Storage.intern_binary at h
  simp only [lift, bind_ok] at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlenv := arena_len_of_bounded hok.store.packed.bounded hlen
  rcases ite_ok h with ⟨-, h⟩ | ⟨hla, h⟩
  · cases Result.ok_injective h; exact internOK_same hok _
  · rcases ite_ok h with ⟨-, h⟩ | ⟨hlb, h⟩
    · cases Result.ok_injective h; exact internOK_same hok _
    · have ha : a.val < termLen s := by
        have : ¬ len.val ≤ (UScalar.cast .Usize a).val := hla
        rw [cast_usize_val] at this; simp only [termLen]; omega
      have hb : b.val < termLen s := by
        have : ¬ len.val ≤ (UScalar.cast .Usize b).val := hlb
        rw [cast_usize_val] at this; simp only [termLen]; omega
      obtain ⟨i3, -, h⟩ := bind_eq_ok h
      obtain ⟨hash, -, h⟩ := bind_eq_ok h
      obtain ⟨ib, -, h⟩ := bind_eq_ok h
      obtain ⟨next, -, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hl := intern_binary_loop0_ok s kind binder tw a b len hash _ ib hf ha hb hok _ _ hsm
      cases sm with
      | inl p => cases Result.ok_injective h; exact hl
      | inr p =>
        obtain ⟨i5, s1⟩ := p
        cases Result.ok_injective h
        exact hl

private theorem u64_from_u32_eq_cast (x : U32) :
    core.convert.num.FromU64U32.from x = UScalar.cast .U64 x := by
  apply UScalar.eq_of_val_eq
  simp only [core.convert.num.FromU64U32.from, UScalar.cast, UScalar.val, BitVec.toNat_setWidth]

theorem intern_bound_loop0_hints (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (hwf : TermStoreWF s) (hc : HintChainsOK s)
    (hfp : verified_node_eq.fingerprint (.Bound i) = ok hash) (htag : UScalar.cast .U32 hash = tag) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = ok r → HintChainsOK r.2 := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  cases next with
  | none =>
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs1
      | some ph =>
        simp only [lift, bind_ok] at hs1
        obtain ⟨iter, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases s2 with
        | inl _ => cases Result.ok_injective hs1
        | inr q =>
          obtain ⟨i1, s3⟩ := q
          cases Result.ok_injective hs1
          obtain ⟨rfl, -⟩ := bound_candidates_found s i hash tag ph i _ hwf.packed _ _ hs2 i1 s3 rfl
          exact hc
    | inl _ =>
      simp only at h
      clear hs1
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · simp only [lift, bind_ok] at h
        obtain ⟨len, hlen, h⟩ := bind_eq_ok h
        have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
        obtain ⟨o1, hno, h⟩ := bind_eq_ok h
        cases o1 with
        | none => cases Result.ok_injective h; exact hc
        | some val =>
          obtain ⟨hidx, -, hroom⟩ := next_index_some hno
          rw [hlenv] at hidx hroom
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨th, hth, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨hwf1, hx1, ⟨old, hold, hsame⟩, hlen1, hval1⟩ :=
            commit_packed' (node := .Bound i) (S := { s with packed := a1 })
              hwf hidx hroom ha1 (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
              ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩
              rfl ⟨_, rfl, NodeSame.refl _⟩
          exact HintChainsOK.of_insert hc hwf hwf1 hx1 (by omega) (by omega) rfl rfl
            (fingerprint_packed_eq_node hwf1 hold hsame hfp) htag hth rfl
      · rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
        · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
          have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
          obtain ⟨o1, hno, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h; exact hc
          | some val =>
            obtain ⟨hidx, -, hroom⟩ := next_index_some hno
            rw [hlenv] at hidx hroom
            obtain ⟨wl, hwl, h⟩ := bind_eq_ok h
            have hwlv := arena_len_of_bounded hwf.wide_masks.bounded hwl
            obtain ⟨rr, hr, h⟩ := bind_eq_ok h
            obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
            cases o2 with
            | none => cases Result.ok_injective h; exact hc
            | some widx =>
              obtain ⟨hwidx, -⟩ := try_from_result_ok hr ho2
              simp only [wide_bit_eq, lift, bind_ok] at h
              have hwb : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by
                rw [U32.wrapping_sub_val_eq, UScalar.size_def]; rfl
              rcases ite_ok h with ⟨-, h⟩ | ⟨hwlt, h⟩
              · cases Result.ok_injective h; exact hc
              · have hwlt' : widx.val < 2 ^ 31 - 1 := by
                  have : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ widx.val := hwlt
                  omega
                obtain ⟨wa, hwa, h⟩ := bind_eq_ok h
                obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
                obtain ⟨th, hth, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                have hwbd := hwf.wideMasksBound
                obtain ⟨hwst, -, hwl1⟩ := SideStep.push hwf.wide_masks (by omega) hwa
                obtain ⟨hwf1, hx1, ⟨old, hold, hsame⟩, hlen1, hval1⟩ :=
                  commit_packed' (node := .Bound i) (S := { s with packed := a1, wide_masks := wa })
                    hwf hidx hroom ha1 (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
                    ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩
                    ⟨hwst.wf, hwst.ext, by change arenaLen wa < 2 ^ 31; omega⟩
                    rfl ⟨_, rfl, NodeSame.refl _⟩
                exact HintChainsOK.of_insert hc hwf hwf1 hx1 (by omega) (by omega) rfl rfl
                  (fingerprint_packed_eq_node hwf1 hold hsame hfp) htag hth rfl
        · simp only [lift, bind_ok] at h
          rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
          · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
            have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
            obtain ⟨o1, hno, h⟩ := bind_eq_ok h
            cases o1 with
            | none => cases Result.ok_injective h; exact hc
            | some val =>
              obtain ⟨hidx, -, hroom⟩ := next_index_some hno
              rw [hlenv] at hidx hroom
              obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨th, hth, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              obtain ⟨hwf1, hx1, ⟨old, hold, hsame⟩, hlen1, hval1⟩ :=
                commit_packed' (node := .Bound i) (S := { s with packed := a1 })
                  hwf hidx hroom ha1 (.same hwf.extra) (.same hwf.nats) (.same hwf.strs)
                  ⟨hwf.level_args, .refl _, hwf.levelArgsBound⟩ ⟨hwf.wide_masks, .refl _, hwf.wideMasksBound⟩
                  rfl ⟨_, rfl, NodeSame.refl _⟩
              exact HintChainsOK.of_insert hc hwf hwf1 hx1 (by omega) (by omega) rfl rfl
                (fingerprint_packed_eq_node hwf1 hold hsame hfp) htag hth rfl
          · obtain ⟨⟨o1, self⟩, hslow, h⟩ := bind_eq_ok h
            have hns := push_node_slow_spec hwf hslow
            cases o1 with
            | none =>
              cases Result.ok_injective h
              cases (hns : self = s)
              exact hc
            | some val =>
              obtain ⟨th, hth, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              have hkh := push_node_slow_hints hslow
              unfold scope_backend.Storage.push_node_slow at hslow
              obtain ⟨om, -, hslow⟩ := bind_eq_ok hslow
              cases om with
              | none => cases (Prod.mk.inj (Result.ok_injective hslow)).1
              | some mt =>
                obtain ⟨hwf1, hx1, ⟨old, hold, hsame⟩, hlen1, hval1, -⟩ := pack_and_push_spec hwf hslow
                exact HintChainsOK.of_insert hc hwf hwf1 hx1 (by omega) (by omega) hkh.1 hkh.2
                  (fingerprint_packed_eq_node hwf1 hold hsame hfp) htag hth rfl
  | some id =>
    simp only [lift, bind_ok] at h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs1
      | some pk =>
        obtain ⟨b, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases b with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hs2
          cases Result.ok_injective hs2
          cases Result.ok_injective hs1
        | true =>
          rw [ite_eq_left rfl] at hs2
          split at hs2
          · cases Result.ok_injective hs2
            cases Result.ok_injective hs1
            exact hc
          · cases Result.ok_injective hs2
            cases Result.ok_injective hs1
    | inl _ =>
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨next1, -, h⟩ := bind_eq_ok h
      exact ih _ _ h

/-- `Storage::intern_bound` preserves `HintChainsOK`. -/
theorem intern_bound_hints {s : scope_backend.Storage} {i : U32} {r : Option U32 × scope_backend.Storage}
    (hwf : TermStoreWF s) (hc : HintChainsOK s)
    (h : scope_backend.Storage.intern_bound s i = ok r) : HintChainsOK r.2 := by
  unfold scope_backend.Storage.intern_bound at h
  simp only [lift, bind_ok] at h
  obtain ⟨hash, hhash, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  obtain ⟨next, -, h⟩ := bind_eq_ok h
  have hfp : verified_node_eq.fingerprint (.Bound i) = ok hash := by
    unfold verified_node_eq.fingerprint
    simp only [lift, bind_ok, ← u64_from_u32_eq_cast]
    exact hhash
  exact intern_bound_loop0_hints s i hash _ hwf hc hfp rfl _ _ h

private def BinHintsOut :
    _root_.Sum (Option U32 × scope_backend.Storage) (U32 × scope_backend.Storage) → Prop
  | .inl p => HintChainsOK p.2
  | .inr p => HintChainsOK p.2

theorem intern_binary_loop0_hints (s : scope_backend.Storage)
    (kind : scope_backend.PackedKind) (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64)
    (tag : U32) (ib : Bool) (hbk : BinKind kind) (hwf : TermStoreWF s) (hc : HintChainsOK s)
    (hfp : verified_node_eq.fingerprint (binNode kind a b) = ok hash)
    (htag : UScalar.cast .U32 hash = tag) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
        ok out → BinHintsOut out := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    cases s2 with
    | inr p =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      rcases ite_ok hs2 with ⟨-, hs2⟩ | ⟨-, hs2⟩
      · obtain ⟨o, -, hs2⟩ := bind_eq_ok hs2
        cases o with
        | none => cases Result.ok_injective hs2
        | some ph =>
          simp only [lift, bind_ok] at hs2
          obtain ⟨nd, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨iter, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
          cases s3 with
          | inl _ => cases Result.ok_injective hs2
          | inr q =>
            obtain ⟨i, s4⟩ := q
            cases Result.ok_injective hs2
            obtain ⟨rfl, -⟩ := binary_candidates_found s kind binder tw a b len hash tag ib ph nd _ hwf.packed hbk
              _ _ hs3 i s4 rfl
            exact hc
      · cases Result.ok_injective hs2
    | inl kind1 =>
      have hk1 : kind1 = kind := by
        rcases ite_ok hs2 with ⟨-, hq2⟩ | ⟨-, hq2⟩
        · obtain ⟨o, -, hq3⟩ := bind_eq_ok hq2
          cases o with
          | none => cases Result.ok_injective hq3; rfl
          | some ph =>
            simp only [lift, bind_ok] at hq3
            obtain ⟨nd, -, hq4⟩ := bind_eq_ok hq3
            obtain ⟨iter, -, hq5⟩ := bind_eq_ok hq4
            obtain ⟨s3, -, hq6⟩ := bind_eq_ok hq5
            cases s3 with
            | inl _ => cases Result.ok_injective hq6; rfl
            | inr q => obtain ⟨i, s4⟩ := q; cases Result.ok_injective hq6
        · cases Result.ok_injective hq2; rfl
      clear hs2
      simp only [hk1] at hs1
      obtain ⟨⟨o, self⟩, hpush, hc1⟩ := bind_eq_ok hs1
      have hpr := push_binary_inline_spec hwf (binNode_packed hbk a b) hpush
      obtain ⟨s3, hs3, hc2⟩ := bind_eq_ok hc1
      obtain ⟨s4, hs4, hc3⟩ := bind_eq_ok hc2
      have key : (∀ self1 index, s3 = .inl (self1, index) →
          TermStoreWF self1 ∧ TermArenasExtend s self1 ∧ termLen s ≤ index.val ∧ index.val < termLen self1 ∧
          KeepsHints s self1 ∧ Found self1 (binNode kind a b) index) ∧
          (∀ p, s3 = .inr p → HintChainsOK p.2) := by
        cases o with
        | none =>
          cases (hpr : self = s)
          simp only at hs3
          obtain ⟨nd, hnd, hq7⟩ := bind_eq_ok hs3
          have hnd' : nd = binNode kind a b := by
            rcases hbk with rfl | rfl | rfl <;> exact (Result.ok_injective hnd).symm
          subst hnd'
          obtain ⟨⟨o1, self1⟩, hslow, hq8⟩ := bind_eq_ok hq7
          have hns := push_node_slow_spec hwf hslow
          cases o1 with
          | none =>
            cases Result.ok_injective hq8
            cases (hns : self1 = s)
            exact ⟨(fun _ _ he => nomatch he), (fun p hp => by cases hp; exact hc)⟩
          | some val =>
            cases Result.ok_injective hq8
            have hkh := push_node_slow_hints hslow
            unfold scope_backend.Storage.push_node_slow at hslow
            obtain ⟨om, -, hslow⟩ := bind_eq_ok hslow
            cases om with
            | none => cases (Prod.mk.inj (Result.ok_injective hslow)).1
            | some mt =>
              obtain ⟨hwf1, hx1, hf1, hlen1, hval1, -⟩ := pack_and_push_spec hwf hslow
              exact ⟨fun _ _ he => by cases he; exact ⟨hwf1, hx1, by omega, by omega, hkh, hf1⟩,
                fun _ hp => by cases hp⟩
        | some res =>
          cases res with
          | none =>
            cases (hpr : self = s)
            cases Result.ok_injective hs3
            exact ⟨(fun _ _ he => nomatch he), (fun p hp => by cases hp; exact hc)⟩
          | some val =>
            cases Result.ok_injective hs3
            obtain ⟨hwf1, hx1, hf1, hlen1, hval1, -⟩ := hpr
            exact ⟨fun _ _ he => by
              cases he
              exact ⟨hwf1, hx1, by omega, by omega, push_binary_inline_hints hpush, hf1⟩,
              fun _ hp => by cases hp⟩
      cases s3 with
      | inl q =>
        obtain ⟨self1, index⟩ := q
        obtain ⟨th, hth, hq9⟩ := bind_eq_ok hs4
        cases Result.ok_injective hq9
        cases Result.ok_injective hc3
        cases Result.ok_injective h
        obtain ⟨hwf1, hx1, hge1, hlt1, hkh1, ⟨old, hold, hsame⟩⟩ := key.1 _ _ rfl
        exact HintChainsOK.of_insert hc hwf hwf1 hx1 hge1 hlt1 hkh1.1 hkh1.2
          (fingerprint_packed_eq_node hwf1 hold hsame hfp) htag hth rfl
      | inr q =>
        cases Result.ok_injective hs4
        cases Result.ok_injective hc3
        cases Result.ok_injective h
        exact key.2 _ rfl
  | some id =>
    simp only [lift, bind_ok] at hs1
    obtain ⟨o, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    cases s2 with
    | inr p =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      cases o with
      | none => cases Result.ok_injective hs2
      | some pk =>
        obtain ⟨b1, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
        cases b1 with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hs3
          cases Result.ok_injective hs3
          cases Result.ok_injective hs2
        | true =>
          rw [ite_eq_left rfl] at hs3
          obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
          split at hs4
          · split at hs4
            · cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs2
              exact hc
            · cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs2
          · cases Result.ok_injective hs4
            cases Result.ok_injective hs3
            cases Result.ok_injective hs2
    | inl _ =>
      simp only at hs1
      obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨next1, -, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      exact ih _ _ h

/-- `Storage::intern_binary` preserves `HintChainsOK` when `tw` matches `kind`'s fingerprint tag. -/
theorem intern_binary_hints {s : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {tw : U64} {a b : U32}
    {r : Option U32 × scope_backend.Storage}
    (htw : (kind = .App ∧ tw = 5#u64) ∨ (kind = .Lam ∧ tw = 6#u64) ∨ (kind = .Pi ∧ tw = 7#u64))
    (hwf : TermStoreWF s) (hc : HintChainsOK s)
    (h : scope_backend.Storage.intern_binary s kind binder tw a b = ok r) : HintChainsOK r.2 := by
  have hbk : BinKind kind := by
    rcases htw with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  unfold scope_backend.Storage.intern_binary at h
  simp only [lift, bind_ok] at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · cases Result.ok_injective h; exact hc
  · rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · cases Result.ok_injective h; exact hc
    · obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨hash, hhash, h⟩ := bind_eq_ok h
      obtain ⟨ib, -, h⟩ := bind_eq_ok h
      obtain ⟨next, -, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hfp : verified_node_eq.fingerprint (binNode kind a b) = ok hash := by
        rcases htw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (unfold binNode verified_node_eq.fingerprint;
           simp only [lift, bind_ok, ← u64_from_u32_eq_cast, hi3]; exact hhash)
      have hl := intern_binary_loop0_hints s kind binder tw a b len hash _ ib hbk hwf hc hfp rfl _ _ hsm
      cases sm with
      | inl p => cases Result.ok_injective h; exact hl
      | inr p => cases Result.ok_injective h; exact hl

/-! ### `StoreOK` after `Store::intern` -/

private theorem cell_of_denotes' {f : Nat → Option expr_ast.Node} {e : U32} {raw : RawTerm}
    (h : RawTermDenotes f e raw) : ∃ n, f e.val = some n := by
  cases h <;> exact ⟨_, by assumption⟩

/-- A write that returns its only new handle, for a node other than a free variable, keeping the
caches, `TermStoreOK`, and `HintChainsOK`, keeps `StoreOK`. -/
theorem storeOK_of_write {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {i : U32} (hok : StoreOK L s) (hnf : ∀ v, node ≠ .Free v)
    (hn : NodeSpec s node (some i, s')) (hk : KeepsCaches s s') (hterms : TermStoreOK L s')
    (hhints : HintChainsOK s') :
    StoreOK L s' ∧ TermArenasExtend s s' := by
  obtain ⟨-, hx, ⟨old, hold, hsame⟩, hnew⟩ := hn
  refine ⟨⟨hterms, ⟨fun v idx hh => ?_, fun e v he => ?_⟩, hok.abstracts.mono hx hk.2.2.1,
    hok.substs.mono hx hk.2.1, hok.blocks.mono hx hk.2.2.2.1 hk.2.2.2.2,
    hok.values.mono hx hk.2.2.2.2, hhints⟩, hx⟩
  · rw [hk.1] at hh
    exact hx.cells _ _ (hok.freeNames.sound v idx hh)
  · rw [hk.1]
    by_cases hlt : e.val < termLen s
    · obtain ⟨raw, hr⟩ := hok.terms.decodes e hlt
      obtain ⟨n, hn⟩ := cell_of_denotes' hr
      rw [hx.cells _ _ hn] at he
      cases he
      exact hok.freeNames.complete e v hn
    · have hei : e = i := UScalar.eq_of_val_eq
        (hnew e.val (by omega) (termCell_some_lt hterms.store.packed he))
      subst hei
      rw [hold] at he
      cases he
      exfalso
      cases node with
      | Free w => exact hnf w rfl
      | _ => simp [NodeSame] at hsame

/-- The outcome of a write: `StoreOK` and the arenas kept, and a returned handle reads the node. -/
def WriteOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) (node : expr_ast.Node) :
    Option U32 × scope_backend.Storage → Prop
  | (o, s') => StoreOK L s' ∧ TermArenasExtend s s' ∧ ∀ r, o = some r → Found s' node r

theorem writeOK_of {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {o : Option U32} (hok : StoreOK L s) (hnf : ∀ v, node ≠ .Free v)
    (hn : NodeSpec s node (o, s')) (hk : InternOK L s (o, s')) (hh : HintChainsOK s') :
    WriteOK L s node (o, s') := by
  cases o with
  | none =>
    cases (hn : s' = s)
    exact ⟨hok, .refl _, fun _ h => by cases h⟩
  | some i =>
    obtain ⟨hst, hx⟩ := storeOK_of_write hok hnf hn hk.1 (hk.2 i rfl) hh
    exact ⟨hst, hx, fun r hr => by cases hr; exact hn.2.2.1⟩

/-- `Store::intern` of a shape with a node (every shape but `Rigid`) writes that node. -/
theorem intern_ok {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {sh : scope_store.Shape} {node : expr_ast.Node} {r : Option U32 × scope_backend.Storage}
    (hok : StoreOK L s) (hmk : scope_backend.make_node sh = ok (some node))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok r) :
    WriteOK L s node r := by
  obtain ⟨o, s'⟩ := r
  have hwf := hok.terms.store
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  cases sh with
  | Bound i =>
    cases Result.ok_injective hmk
    exact writeOK_of hok (fun v hv => by cases hv) (intern_bound_spec hwf h) (intern_bound_ok hok.terms h)
      (intern_bound_hints hwf hok.hints h)
  | Rigid k => cases Result.ok_injective hmk
  | App a b =>
    cases Result.ok_injective hmk
    have hf : BinFlags .App false := .inl ⟨rfl, rfl⟩
    exact writeOK_of hok (fun v hv => by cases hv) (intern_binary_spec hf.kind hwf h)
      (intern_binary_ok hf hok.terms h) (intern_binary_hints (.inl ⟨rfl, rfl⟩) hwf hok.hints h)
  | Bind k a b =>
    cases k with
    | true =>
      cases Result.ok_injective hmk
      have hf : BinFlags .Lam true := .inr (.inl ⟨rfl, rfl⟩)
      exact writeOK_of hok (fun v hv => by cases hv) (intern_binary_spec hf.kind hwf h)
        (intern_binary_ok hf hok.terms h) (intern_binary_hints (.inr (.inl ⟨rfl, rfl⟩)) hwf hok.hints h)
    | false =>
      cases Result.ok_injective hmk
      have hf : BinFlags .Pi true := .inr (.inr ⟨rfl, rfl⟩)
      exact writeOK_of hok (fun v hv => by cases hv) (intern_binary_spec hf.kind hwf h)
        (intern_binary_ok hf hok.terms h) (intern_binary_hints (.inr (.inr ⟨rfl, rfl⟩)) hwf hok.hints h)
  | Let x v y =>
    rw [hmk] at h
    simp only [bind_ok] at h
    have hn := storage_node_spec hwf h
    cases o with
    | none =>
      cases (hn : s' = s)
      exact ⟨hok, .refl _, fun _ h => by cases h⟩
    | some i =>
      cases Result.ok_injective hmk
      obtain ⟨hst, hx⟩ := storage_node_store_ok (node := .Let x v y) hok (fun _ => trivial) trivial h
      exact ⟨hst, hx, fun r hr => by cases hr; exact hn.2.2.1⟩
  | Proj n k x =>
    rw [hmk] at h
    simp only [bind_ok] at h
    have hn := storage_node_spec hwf h
    cases o with
    | none =>
      cases (hn : s' = s)
      exact ⟨hok, .refl _, fun _ h => by cases h⟩
    | some i =>
      cases Result.ok_injective hmk
      obtain ⟨hst, hx⟩ := storage_node_store_ok (node := .Proj n k x) hok (fun _ => trivial) trivial h
      exact ⟨hst, hx, fun r hr => by cases hr; exact hn.2.2.1⟩

end Layered.Terms
