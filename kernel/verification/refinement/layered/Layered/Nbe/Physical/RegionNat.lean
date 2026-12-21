import Layered.Nbe.Physical.RegionValue

/-! # Reinstalling interned numerals

The installer already owns the shared payload and looks it up by its Arc.
Every surviving entry comes from the same table or the newly appended slot. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}
  {ns : alloc.vec.Vec Payload} {iter rest : Cursor} {v w : U32}

private theorem payload_eq :
    KernelModel.EqSpec num_bigint.biguint.BigUint.Insts.CoreCmpEq := fun k q => by
  cases k with | mk a => cases q with | mk b =>
  by_cases h : a = b <;> simp [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq, h]

theorem numeral_insert {n : Payload}
    (call : nbe.region.Engine.insert_nat_id en n v = ok out) :
    out = { en with s := { en.s with nat_ids := out.s.nat_ids }, region := out.region } ∧
    (∀ b w, (b, w) ∈ out.s.nat_ids.contents.entries →
      (b = n ∧ w = v) ∨ (b, w) ∈ en.s.nat_ids.contents.entries) ∧
    ScratchEdit en.region out.region (fun t u =>
      out.s.nat_ids = en.s.nat_ids ∧ u = { t with nat_ids := u.nat_ids } ∧
      ∀ b w, (b, w) ∈ u.nat_ids.contents.entries →
        (b = n ∧ w = v) ∨ (b, w) ∈ t.nat_ids.contents.entries) := by
  cases active : en.region <;>
    simp only [nbe.region.Engine.insert_nat_id, core.option.Option.as_mut, active, bind_ok] at call <;>
    obtain ⟨⟨_, _⟩, ins, call⟩ := bind_eq_ok call <;>
    cases Result.ok_injective call
  · exact ⟨rfl, hashmap_insert_entries_mem payload_eq ins, rfl⟩
  · exact ⟨rfl, fun _ _ h => .inr h, _, rfl, rfl, rfl, hashmap_insert_entries_mem payload_eq ins⟩

theorem numeral_push {n : Payload} {i : U32} {nb : Usize} {ns' : alloc.vec.Vec Payload} {mid : nbe.Engine}
    (valid : Inv W H Δ en)
    (id : nbe.id (alloc.vec.Vec.len en.s.nats) = ok i)
    (append : alloc.vec.Vec.push en.s.nats (alloc.sync.Arc.clone n) = ok ns')
    (push : nbe.Engine.push { en with s := { en.s with nats := ns', nats_bytes := nb } } (.Nat i) = ok (w, mid))
    (insert : nbe.region.Engine.insert_nat_id mid n w = ok out) :
    out.first_trial_env = en.first_trial_env ∧
    ∃ J, EnginePost W H Δ en out J ∧ ReadsVal (EngineRd out) w (.nat n.val) ∧
      J.handles.val w = .independent := by
  obtain ⟨idx, slots, hit, eq, ext, clear⟩ := push_spec push
  obtain ⟨shape, entries, edit⟩ := numeral_insert insert
  have grow : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with nats := ns', nats_bytes := nb } }) :=
    StoreExtends.of_nats_append (vec_push_eq append) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hx : StoreExtends (EngineRd en) (EngineRd out) := by
    rw [shape]
    exact (grow.trans ext).trans (StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have slot : (EngineRd out).slotVal w = some (.Nat i) := by rw [shape]; exact hit
  have payload : (EngineRd out).NatAt i n.val := by
    refine ⟨alloc.sync.Arc.clone n, ?_, rfl⟩
    have hn : out.s.nats = ns' := by rw [shape, eq]
    have len : i.val = en.s.nats.val.length := (nbe_id_spec id).1
    simp [hn, vec_push_eq append, len]
  have okTable : NatIdsOK (EngineRd out) := by
    intro b x mem
    rcases entries b x mem with ⟨rfl, rfl⟩ | keep
    · exact ⟨i, slot, payload⟩
    · rw [eq] at keep
      obtain ⟨j, stored, data, atIdx, same⟩ := valid.cache.natIds b x keep
      exact ⟨j, hx.vals x _ stored, data, hx.nats _ _ atIdx, same⟩
  refine ⟨by rw [shape, eq], valid.natAllocation (n := n) slot payload hx ?_ okTable ?_ ?_ ?_ idx
    (i0 := i) ?_⟩
  · rw [shape]
    exact { (clear { valid.clearable with }) with }
  · rw [shape, eq]
  · intro b x mem
    rcases entries b x mem with ⟨_, h⟩ | keep
    · exact .inl h
    · rw [eq] at keep; exact .inr keep
  · rw [eq] at edit
    exact edit
  · rw [shape]; exact slots

theorem install_nat {i : U32} {j : Usize} {n : Payload}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (ge : ¬ UScalar.cast .Usize v < frame.vals_mark)
    (slot : (EngineRd old).slotVal v = some (.Nat i))
    (source : old.s.nats.val[i.val]? = some n)
    (item : ns.val[j.val]? = some (alloc.sync.Arc.clone n))
    (call : installValue en ns vs es iter (.Nat j) = ok (out, rest, w)) :
    ValResult W Δ old en G H v iter out rest w := by
  have origin := snap.scalars v _ ge slot trivial
  have valid := state.post.inv
  have read : ReadsVal (EngineRd old) v (.nat n.val) := .nat slot ⟨n, source, rfl⟩
  unfold installValue at call
  obtain ⟨a, index, call⟩ := bind_eq_ok call
  cases Option.some.inj ((vec_index index).symm.trans item)
  simp only [lift, bind_ok] at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    have found : (∃ k, (EngineRd en).slotVal w = some (.Nat k) ∧ (EngineRd en).NatAt k n.val) ∧
        H.handles.val w = .independent := by
      rcases lookup_nat_id_mem get with mem | ⟨f, active, mem⟩
      · exact ⟨valid.cache.natIds _ _ mem, valid.cache.natIdsOrigin _ _ mem⟩
      · exact (valid.intern f active).nats _ _ mem
    obtain ⟨⟨_, stored, payload⟩, eq⟩ := found
    exact ⟨rfl, rfl, H, .refl valid, eq.trans origin.symm, _, read, .nat stored payload⟩
  | none =>
    obtain ⟨_, id, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, append, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, push, call⟩ := bind_eq_ok call
    obtain ⟨_, insert, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨trial, J, post, result, eq⟩ := numeral_push (n := n) valid id append push insert
    exact ⟨rfl, trial, J, post, eq.trans origin.symm, _, read, result⟩

end Layered.Nbe.Physical.Region
