import Layered.Nbe.Physical.RegionCopy

/-! # Reinstalling a substitution and its root

The reverse key is valid in the captured suffix. The source root supplies
the level-list reading needed for allocation, even on a scratch miss. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}
  {ns : alloc.vec.Vec Payload} {iter rest : Cursor} {k : U32} {key : U64} {sb : nbe.Subst}

private theorem root_levels (valid : Inv W G Δ old) (live : k ≠ nbe.NONE)
    (stored : old.s.substs.val[k.val]? = some sb) :
    ∃ us, (EngineRd old).LvlsReads sb.levels us := by
  obtain ⟨node, atNode, _, _, same⟩ := valid.cache.substRoots.2 _ _ stored
  obtain ⟨_, read⟩ := valid.envsRead.1 _ _ atNode
  obtain ⟨_, raw, sub, _⟩ := read.nodeOpt
  cases Option.some.inj (raw.symm.trans atNode)
  rw [show node.subst = k from UScalar.eq_of_val_eq same] at sub
  rcases sub with ⟨eq, _⟩ | ⟨_, _, us, get, levels, _⟩
  · exact False.elim (live eq)
  cases Option.some.inj (get.symm.trans stored)
  exact ⟨us, levels⟩

private theorem restore_subst {sid : U32} {existing : Option U32}
    (snap : Snapshot W Δ old start G frame) (state : CursorOK W Δ old start G xs en H vs es ss)
    (source : SubstEntry W (EngineRd old) key k)
    (stored : old.s.substs.val[k.val]? = some sb)
    (get : nbe.region.Engine.lookup_subst_id en key = ok existing)
    (call : (match (generalizing := false) existing with
      | none => do
        let s ← nbe.id (alloc.vec.Vec.len en.s.substs)
        let r ← nbe.env_id (alloc.vec.Vec.len en.s.envs)
        let envs ← alloc.vec.Vec.push en.s.envs ⟨r, 0#u32, 0#u32, s, r, nbe.ROOT, 0#u64⟩
        let substs ← alloc.vec.Vec.push en.s.substs ⟨alloc.sync.Arc.clone sb.params, sb.levels, r⟩
        let e ← nbe.region.Engine.insert_subst_id
          { en with s := { en.s with envs, substs } } key s
        ok (e, s)
      | some s => ok (en, s)) = ok (out, sid)) :
    ∃ J, EnginePost W H Δ en out J ∧ out.first_trial_env = en.first_trial_env ∧
      SubstEntry W (EngineRd out) key sid := by
  cases existing with
  | some i =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨H, .refl state.post.inv, rfl, state.post.inv.intern.substId state.post.inv.cache.substIds get⟩
  | none =>
    obtain ⟨s, hs, call⟩ := bind_eq_ok call
    obtain ⟨r, hr, call⟩ := bind_eq_ok call
    obtain ⟨_, envs, call⟩ := bind_eq_ok call
    obtain ⟨_, substs, call⟩ := bind_eq_ok call
    obtain ⟨_, put, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    obtain ⟨n, ls, d, _, packed, live, decl, hit, params, levels⟩ := source
    cases Option.some.inj (hit.symm.trans stored)
    obtain ⟨us, values⟩ := root_levels snap.valid live stored
    have encode : table.pack n sb.levels = ok key := by
      obtain ⟨code, h⟩ : ∃ code, table.pack n sb.levels = ok code := by
        simp only [table.pack, lift, bind_ok]
        exact ⟨_, rfl⟩
      rw [levels] at h ⊢
      exact (UScalar.eq_of_val_eq ((pack_val h).trans packed.symm) : code = key) ▸ h
    obtain ⟨J, post, trial, entry, _⟩ :=
      state.post.inv.allocateSubst decl (state.post.ext.lvls (snap.lists _ _ values))
        encode (aArc := alloc.sync.Arc.clone sb.params) params hs hr envs substs put
    exact ⟨J, post, trial, entry⟩

theorem substitution_step {v0 e0 k0 env ctx stamps refs count} {idx : Usize}
    {ws fs ts : alloc.vec.Vec U32}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (ge : ¬ UScalar.cast .Usize k < frame.substs_mark)
    (stored : old.s.substs.val[k.val]? = some sb)
    (keyed : (k, key) ∈ old.region_subst_keys.contents.entries)
    (position : idx.val = xs.length)
    (call : installOne en ns stamps refs count vs es ss v0 e0 k0 env ctx iter idx
      (.SubstRoot key (alloc.sync.Arc.clone sb.params) sb.levels) = ok (out, ws, fs, ts, rest)) :
    rest = iter ∧ ∃ J, CursorOK W Δ old start G (xs ++ [.substitution k sb.root]) out J ws fs ts := by
  have source := snap.valid.reverseKeys frame.substs_mark (by rw [snap.active]; rfl)
    k key ge (List.getElem?_eq_some_iff.mp stored).1 keyed
  unfold installOne at call
  obtain ⟨opt, get, call⟩ := bind_eq_ok call
  obtain ⟨⟨next, sid⟩, alloc, call⟩ := bind_eq_ok call
  obtain ⟨J, post, trial, entry⟩ := restore_subst snap state source stored get alloc
  obtain ⟨⟨_, _⟩, write, call⟩ := bind_eq_ok call
  obtain ⟨_, cast, call⟩ := bind_eq_ok call
  cases Result.ok_injective cast
  obtain ⟨sb', read, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, write', call⟩ := bind_eq_ok call
  have same := Result.ok_injective call
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  have hit := vec_index read
  rw [cast_u32_usize_val] at hit
  have copy := CopiedSubst.of_key source entry
    (fun l us h => (state.post.trans post).ext.lvls (snap.lists l us h))
  have root := CopiedEnv.substRoot snap.valid.envsRead snap.valid.cache post.inv.cache stored hit copy
  obtain ⟨_, atRoot, cons, empty, _⟩ := post.inv.cache.substRoots.2 _ _ hit
  exact ⟨rfl, J, (state.advance post trial).substitution position write' write
    ⟨root, .root atRoot cons empty⟩ copy⟩

end Layered.Nbe.Physical.Region
