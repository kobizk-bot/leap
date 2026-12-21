import Layered.Nbe.Physical.CacheOK

/-! # Changes to the two layers of the interning cache

Each operation has one write destination. When a frame is present, the
base index remains intact and every scratch entry outside the inserted
binding already belonged to the same frame.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-- Frame identity, the saved lengths, and the checkpoint counters are
unchanged by an interning operation. -/
def ScratchEdit (before after : Option nbe.region.RegionFrame)
    (change : nbe.region.ScratchTables → nbe.region.ScratchTables → Prop) : Prop :=
  match before with
  | none => after = none
  | some f => ∃ t, after = some { f with scratch := t } ∧ change f.scratch t

theorem ScratchEdit.refl {before : Option nbe.region.RegionFrame}
    {change : nbe.region.ScratchTables → nbe.region.ScratchTables → Prop}
    (h : ∀ t, change t t) : ScratchEdit before before change := by
  cases before with
  | none => rfl
  | some f => exact ⟨_, rfl, h _⟩

private theorem eq_spec_biguint :
    KernelModel.EqSpec num_bigint.biguint.BigUint.Insts.CoreCmpEq := fun k q => by
  cases k with | mk a => cases q with | mk b =>
  by_cases h : a = b <;> simp [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq, h]

private theorem borrow_spec_arc_biguint :
    KernelModel.BorrowSpec (core.borrow.BorrowArc num_bigint.biguint.BigUint)
      num_bigint.biguint.BigUint.Insts.CoreCmpEq id :=
  ⟨fun _ => rfl, eq_spec_biguint⟩

theorem hashmap_get_some_mem {K V S A Q H : Type}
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

/-- If an old substitution ID is reused, the current key replaces every
entry for that ID, including any left behind by a rollback. -/
theorem hashmap_insert_distinct {K V S A H : Type}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    (hEq : KernelModel.EqSpec eqK)
    {m m' : std.collections.hash.map.HashMap K V S A} {old : Option V} {k : K} {v : V}
    (h : std.collections.hash.map.HashMap.insert eqK hashK build m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = k ∧ v' = v) ∨ (k' ≠ k ∧ (k', v') ∈ m.contents.entries) := by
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
    rcases hmem with ⟨rfl, rfl⟩ | ⟨hmem', ne⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by simpa using ne, hmem'⟩
  · exact absurd hput (by simp)

theorem hashmap_insert_entries_mem {K V S A H : Type}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    (hEq : KernelModel.EqSpec eqK)
    {m m' : std.collections.hash.map.HashMap K V S A} {old : Option V} {k : K} {v : V}
    (h : std.collections.hash.map.HashMap.insert eqK hashK build m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries := by
  intro k' v' mem
  exact (hashmap_insert_distinct hEq h k' v' mem).imp_right And.right

theorem sort_engine_eq {e e' : nbe.Engine} {l : U32} {v : nbe.V}
    (h : nbe.Engine.sort e l = ok (v, e')) :
    e' = { e with s := { e.s with vals := e'.s.vals, sorts := e'.s.sorts }, region := e'.region } ∧
    (∀ k w, TableHas e'.s.sorts k w → (k.val = l.val ∧ w = v) ∨ TableHas e.s.sorts k w) ∧
    ScratchEdit e.region e'.region (fun t u =>
      e'.s.sorts = e.s.sorts ∧ u = { t with sorts := u.sorts } ∧
      (TableClearable t.sorts → TableClearable u.sorts) ∧
      ∀ k w, TableHas u.sorts k w → (k.val = l.val ∧ w = v) ∨ TableHas t.sorts k w) ∧
    ((e' = e ∧ (TableHas e.s.sorts (core.convert.num.FromU64U32.from l) v ∨
      ∃ f, e.region = some f ∧ TableHas f.scratch.sorts (core.convert.num.FromU64U32.from l) v)) ∨
     (v.val = e.s.vals.val.length ∧
      e'.s.vals.val = e.s.vals.val ++ [{ val := .«Sort» l, whnf_or_domain := nbe.NONE, red := nbe.NONE }])) := by
  unfold nbe.Engine.sort at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun _ _ hk => .inr hk, .refl (fun _ => ⟨rfl, rfl, id, fun _ _ h => .inr h⟩),
      .inl ⟨rfl, lookup_sort_has ho⟩⟩
  | none =>
    obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hvLen, hvalsEq, _, he1, _, _⟩ := push_spec hpush
    have frame : e1.region = e.region := by rw [he1]
    cases active : e.region <;>
      simp only [nbe.region.Engine.insert_sort, core.option.Option.as_mut, frame, active, bind_ok] at ht' <;>
      obtain ⟨_, ins, eq⟩ := bind_eq_ok ht' <;> cases Result.ok_injective eq
    · refine ⟨by rw [he1], ?_, rfl, .inr ⟨hvLen, hvalsEq⟩⟩
      intro k w hk
      rcases table_insert_has ins hk with ⟨rfl, rfl⟩ | hold
      · exact .inl ⟨from_u64_u32_val l, rfl⟩
      · rw [he1] at hold; exact .inr hold
    · refine ⟨by rw [he1], fun _ _ hk => .inr (by rw [he1] at hk; exact hk), ?_,
        .inr ⟨hvLen, hvalsEq⟩⟩
      refine ⟨_, rfl, by rw [he1], rfl, fun ready => ready.insert (table_key_u32_live l) ins, ?_⟩
      intro k w hk
      rcases table_insert_has ins hk with ⟨rfl, rfl⟩ | hold
      · exact .inl ⟨from_u64_u32_val l, rfl⟩
      · exact .inr hold

theorem nat_engine_eq {e e' : nbe.Engine} {n : num_bigint.biguint.BigUint} {v : nbe.V}
    (h : nbe.Engine.nat e n = ok (v, e')) :
    e' = { e with s := { e.s with vals := e'.s.vals, nats := e'.s.nats, nats_bytes := e'.s.nats_bytes, nat_ids := e'.s.nat_ids }, region := e'.region } ∧
    (∀ b w, (b, w) ∈ e'.s.nat_ids.contents.entries →
      w = v ∨ (b, w) ∈ e.s.nat_ids.contents.entries) ∧
    ScratchEdit e.region e'.region (fun t u =>
      e'.s.nat_ids = e.s.nat_ids ∧ u = { t with nat_ids := u.nat_ids } ∧
      ∀ b w, (b, w) ∈ u.nat_ids.contents.entries →
        (b = alloc.sync.Arc.new n ∧ w = v) ∨ (b, w) ∈ t.nat_ids.contents.entries) ∧
    ((e' = e ∧ ∃ b, (b, v) ∈ e.s.nat_ids.contents.entries ∨
       ∃ f, e.region = some f ∧ (b, v) ∈ f.scratch.nat_ids.contents.entries) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ i, e'.s.vals.val = e.s.vals.val ++ [{ val := .Nat i, whnf_or_domain := nbe.NONE, red := nbe.NONE }])) := by
  simp only [nbe.Engine.nat, nbe.region.Engine.in_region, bind_ok] at h
  cases active : e.region with
  | some f =>
    rw [← active]
    simp only [active, core.option.Option.is_some, lift, bind_ok] at h
    obtain ⟨o, lookup, h⟩ := bind_eq_ok h
    cases o with
    | some w =>
      cases Result.ok_injective h
      exact ⟨rfl, fun _ _ hm => .inr hm, .refl (fun _ => ⟨rfl, rfl, fun _ _ h => .inr h⟩),
        .inl ⟨rfl, _, lookup_nat_id_mem lookup⟩⟩
    | none =>
      obtain ⟨i, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨ns, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, e1⟩, pushed, h⟩ := bind_eq_ok h
      obtain ⟨_, inserted, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hvLen, hvalsEq, _, he1, _, _⟩ := push_spec pushed
      have present : e1.region = some f := by rw [he1]
      simp only [nbe.region.Engine.insert_nat_id, core.option.Option.as_mut, present, bind_ok] at inserted
      obtain ⟨⟨_, _⟩, ins, inserted⟩ := bind_eq_ok inserted
      cases Result.ok_injective inserted
      refine ⟨by rw [he1], fun _ _ hk => .inr (by rw [he1] at hk; exact hk), ?_,
        .inr ⟨hvLen, i, hvalsEq⟩⟩
      rw [active]
      exact ⟨_, rfl, by rw [he1], rfl, hashmap_insert_entries_mem eq_spec_biguint ins⟩
  | none =>
    rw [← active]
    simp only [active, core.option.Option.is_some] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some v0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨b, _, hmem⟩ := hashmap_get_some_mem borrow_spec_arc_biguint ho
      exact ⟨rfl, fun _ _ hm => .inr hm, .refl (fun _ => ⟨rfl, rfl, fun _ _ h => .inr h⟩), .inl ⟨rfl, b, .inl hmem⟩⟩
    | none =>
      obtain ⟨i, _, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨v1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨v2, e1⟩, hpush, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, hm⟩, hhm, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hvLen, hvalsEq, _, he1, _, _⟩ := push_spec hpush
      refine ⟨by rw [he1], ?_, by rw [he1, active]; rfl, .inr ⟨hvLen, i, hvalsEq⟩⟩
      intro b w hmem
      rcases hashmap_insert_entries_mem eq_spec_biguint hhm b w hmem with ⟨_, rfl⟩ | hold
      · exact .inl rfl
      · rw [he1] at hold; exact .inr hold

theorem constant_engine_eq {e e' : nbe.Engine} {n : U32} {levels : nbe.List} {v : nbe.V}
    (bound : levels.val < U32.max) (h : nbe.Engine.constant e n levels = ok (v, e')) :
    e' = { e with s := { e.s with vals := e'.s.vals, heads := e'.s.heads }, region := e'.region } ∧
    (∀ k w, TableHas e'.s.heads k w → w = v ∨ TableHas e.s.heads k w) ∧
    ScratchEdit e.region e'.region (fun t u =>
      e'.s.heads = e.s.heads ∧ u = { t with heads := u.heads } ∧
      (TableClearable t.heads → TableClearable u.heads) ∧
      ∀ k w, TableHas u.heads k w →
        (table.pack n levels = ok k ∧ w = v ∧ env.Environment.contains_decl e.env n = ok true) ∨
        TableHas t.heads k w) ∧
    ((e' = e ∧ ∃ k, TableHas e.s.heads k v ∨
      ∃ f, e.region = some f ∧ TableHas f.scratch.heads k v) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ c, (∀ vw, vw.env = e.env → vw.decl_meta = e.decl_meta → nbe.View.class vw n = ok c) ∧
        e'.s.vals.val = e.s.vals.val ++
          [{ val := .Neutral (.Const n levels c) 0#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE }])) := by
  unfold nbe.Engine.constant at h
  obtain ⟨key, packed, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun _ _ hk => .inr hk, .refl (fun _ => ⟨rfl, rfl, id, fun _ _ h => .inr h⟩),
      .inl ⟨rfl, key, lookup_head_has ho⟩⟩
  | none =>
    obtain ⟨declared, tested, h⟩ := bind_eq_ok h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, _, hvwEnv, hvwDm, _⟩ := view_spec hvw
    have hcAll : ∀ vw', vw'.env = e.env → vw'.decl_meta = e.decl_meta → nbe.View.class vw' n = ok c := by
      intro vw' h' hdm'; rw [view_class_env_only (h'.trans hvwEnv.symm) (hdm'.trans hvwDm.symm)]; exact hc
    obtain ⟨hvLen, hvalsEq, _, he1, _, _⟩ := push_spec hpush
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases declared with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      refine ⟨by rw [he1], fun _ _ hk => .inr (by rw [he1] at hk; exact hk), ?_,
        .inr ⟨hvLen, c, hcAll, hvalsEq⟩⟩
      rw [he1]
      exact .refl (fun _ => ⟨rfl, rfl, id, fun _ _ h => .inr h⟩)
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, inserted, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have frame : e1.region = e.region := by rw [he1]
      cases active : e.region <;>
        simp only [nbe.region.Engine.insert_head, core.option.Option.as_mut, frame, active, bind_ok] at inserted <;>
        obtain ⟨_, ins, eq⟩ := bind_eq_ok inserted <;> cases Result.ok_injective eq
      · refine ⟨by rw [he1], ?_, rfl, .inr ⟨hvLen, c, hcAll, hvalsEq⟩⟩
        intro k w hk
        rcases table_insert_has ins hk with ⟨_, rfl⟩ | hold
        · exact .inl rfl
        · rw [he1] at hold; exact .inr hold
      · refine ⟨by rw [he1], fun _ _ hk => .inr (by rw [he1] at hk; exact hk), ?_,
          .inr ⟨hvLen, c, hcAll, hvalsEq⟩⟩
        refine ⟨_, rfl, by rw [he1], rfl, fun ready => ready.insert (pack_ne_empty_right packed bound) ins, ?_⟩
        intro k w hk
        rcases table_insert_has ins hk with ⟨rfl, rfl⟩ | hold
        · exact .inl ⟨packed, rfl, tested⟩
        · exact .inr hold

theorem literal_engine_eq {e e' : nbe.Engine} {id : U32} {v : nbe.V}
    (h : nbe.region.Engine.insert_literal e id v = ok e') :
    e' = { e with s := { e.s with literals := e'.s.literals }, region := e'.region } ∧
    (∀ k w, (k, w) ∈ e'.s.literals.contents.entries →
      (k = id ∧ w = v) ∨ (k, w) ∈ e.s.literals.contents.entries) ∧
    ScratchEdit e.region e'.region (fun t u =>
      e'.s.literals = e.s.literals ∧ u = { t with literals := u.literals } ∧
      ∀ k w, (k, w) ∈ u.literals.contents.entries →
        (k = id ∧ w = v) ∨ (k, w) ∈ t.literals.contents.entries) := by
  obtain ⟨eq, mem⟩ := insert_literal_effect h
  refine ⟨eq, mem, ?_⟩
  cases active : e.region <;>
    simp only [nbe.region.Engine.insert_literal, core.option.Option.as_mut, active, bind_ok] at h <;>
    obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h <;> cases Result.ok_injective h
  · rfl
  · exact ⟨_, rfl, rfl, rfl, hashmap_insert_entries_mem Leap.Refinement.Models.eqSpec_u32 ins⟩

end Layered.Nbe.Physical
