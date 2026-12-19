import Layered.Nbe.Physical.RegionIndexed
import Layered.Nbe.Physical.KeyEnv

/-! # Unindexed environment nodes

Direct copies inherit the old handle's context. Recomputing a cons base
uses only the length and chain of the new parent. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old en out : nbe.Engine} {G H J : Ghost}
  {R S : Rd} {a b : Rd.EnvCore} {e f p : nbe.EnvId} {node : nbe.EnvNode}
  {envs : alloc.vec.Vec nbe.EnvNode}

def NodeResult (W : World) (Δ : Ctx) (old en out : nbe.Engine)
    (G H : Ghost) (e f : nbe.EnvId) : Prop :=
  ∃ J, EnginePost W H Δ en out J ∧ out.first_trial_env = en.first_trial_env ∧
    CopiedFrame (EngineRd old) (EngineRd out) G J e f

theorem NodeResult.before {mid : nbe.Engine}
    (result : NodeResult W Δ old mid out G J e f)
    (post : EnginePost W H Δ en mid J) (trial : mid.first_trial_env = en.first_trial_env) :
    NodeResult W Δ old en out G H e f := by
  obtain ⟨K, next, eq, copy⟩ := result
  exact ⟨K, post.trans next, eq.trans trial, copy⟩

theorem append_node (valid : Inv W G Δ old) (current : Inv W H Δ en)
    (src : (EngineRd old).envAt e = some a)
    (fresh : nbe.env_id (alloc.vec.Vec.len en.s.envs) = ok f)
    (push : alloc.vec.Vec.push en.s.envs node = ok envs)
    (clear : node.pruned = nbe.ROOT)
    (short : frameWord node.link ≠ nbe.NONE → isDenseFrameWord (frameWord node.link) = false →
      node.len.val ≤ 64 → ∃ pn, (EngineRd en).envAt node.parent = some pn ∧ pn.len = 0#u32) :
    let next : nbe.Engine := { en with s := { en.s with envs } }
    let B := Rd.EnvCore.ofNode node
    (∀ S J, StoreExtends (EngineRd en) S → GhostExtends H J (EngineRd en) →
      J.handles.env f = G.handles.env e → S.envAt f = some B →
      S.s.frame_values = en.s.frame_values →
      ChainLink S B ∧ CopiedFrame (EngineRd old) S G J e f) →
    NodeResult W Δ old en next G H e f := by
  intro next B build
  have pos : f.val = en.s.envs.val.length := by simpa [alloc.vec.Vec.len] using (env_id_spec fresh).1
  have append := vec_push_val_ke push
  obtain ⟨ext, ghost, origin, slot⟩ :=
    appended_env (en := en) H (G.handles.env e) pos append
  obtain ⟨chain, copy⟩ := build _ _ ext ghost origin slot rfl
  obtain ⟨_, _, rep⟩ := copy.env.2
  have cells := copy.cells.origin valid.envOrigin valid.envsRead src
  exact ⟨_, (current.appendEnv fresh append clear short chain rep cells).1, rfl, copy⟩

theorem CopiedFrame.parentLength (parent : CopiedFrame R S G H e f)
    (slot : S.envAt f = some b) : ∃ n, R.envAt e = some n ∧ n.len.val = b.len.val := by
  obtain ⟨_, _, src, dst⟩ := parent.env
  obtain ⟨n, sn, _, ln⟩ := src.node
  obtain ⟨_, sb, _, lb⟩ := dst.node
  cases Option.some.inj (sb.symm.trans slot)
  exact ⟨n, sn, ln.trans lb.symm⟩

theorem CopiedFrame.shortParent (parent : CopiedFrame R S G H e f)
    (empty : ∃ n, R.envAt e = some n ∧ n.len = 0#u32) :
    ∃ n, S.envAt f = some n ∧ n.len = 0#u32 := by
  obtain ⟨n, slot, zero⟩ := empty
  obtain ⟨_, _, _, dst⟩ := parent.env
  obtain ⟨b, sb, _⟩ := dst.node
  obtain ⟨_, sn, len⟩ := parent.parentLength sb
  cases Option.some.inj (sn.symm.trans slot)
  exact ⟨b, sb, (UScalar.eq_of_val_eq len.symm).trans zero⟩

def BaseOf (p : nbe.EnvId) (n : Rd.EnvCore) (base : nbe.EnvId) : Prop :=
  (base = p ∧ (n.len = 0#u32 ∨ n.frame_start ≠ nbe.NONE)) ∨
    (base = n.base ∧ n.len ≠ 0#u32 ∧ n.frame_start = nbe.NONE)

theorem base_of_cons {flag : Bool} {base : nbe.EnvId} {n m : nbe.EnvNode}
    (test : nbe.EnvNode.is_frame n = ok flag)
    (choose : (if flag then ok (n, p) else if n.len = 0#u32 then ok (n, p) else do
      let i ← nbe.EnvNode.base_env n
      ok (n, i)) = ok (m, base)) :
    m = n ∧ BaseOf p (Rd.EnvCore.ofNode n) base := by
  rw [env_node_is_frame_spec test] at choose
  by_cases fr : frameWord n.link = nbe.NONE
  · by_cases zero : n.len = 0#u32
    · simp only [fr, zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at choose
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective choose)
      exact ⟨rfl, .inl ⟨rfl, .inl zero⟩⟩
    · simp only [fr, zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, nbe.EnvNode.base_env, bind_ok] at choose
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective choose)
      exact ⟨rfl, .inr ⟨rfl, zero, fr⟩⟩
  · simp only [decide_eq_true fr, ↓reduceIte] at choose
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective choose)
    exact ⟨rfl, .inl ⟨rfl, .inr fr⟩⟩

theorem cons_length (chain : EnvChainOK R) (src : R.envAt e = some a)
    (kind : a.frame_start = nbe.NONE) (parent : R.envAt a.parent = some b)
    (ne : a.len ≠ 0#u32) : b.len.val + 1 = a.len.val := by
  obtain ⟨_, base, _, _, direct | next⟩ := chain _ _ src kind ne
  · rw [direct.1] at parent
    cases Option.some.inj (base.symm.trans parent)
    exact direct.2
  · obtain ⟨_, hit, _, _, len, _⟩ := next
    cases Option.some.inj (hit.symm.trans parent)
    exact len

theorem cons_chain {n : Rd.EnvCore} (chain : EnvChainOK R) (ext : StoreExtends R S)
    (hit : R.envAt n.parent = some b) (base : BaseOf n.parent b n.base)
    (size : n.len ≠ 0#u32 → b.len.val + 1 = n.len.val) :
    (∃ x, R.envAt n.base = some x) ∧ ChainLink S n := by
  rcases base with ⟨eq, root⟩ | ⟨eq, pos, kind⟩
  · rw [← eq] at hit
    exact ⟨⟨b, hit⟩, fun _ ne => ⟨b, ext.envs _ _ hit, by have := size ne; omega,
      root, .inl ⟨eq.symm, size ne⟩⟩⟩
  · obtain ⟨x, bx, lt, root, _⟩ := chain _ _ hit kind pos
    rw [← eq] at bx
    exact ⟨⟨x, bx⟩, fun _ ne => ⟨x, ext.envs _ _ bx, by have := size ne; omega,
      root, .inr ⟨b, ext.envs _ _ hit, kind, lt, size ne, eq.symm⟩⟩⟩

theorem cons_slot {n : Rd.EnvCore} (valid : Inv W G Δ old)
    (current : Inv W H Δ en) (src : (EngineRd old).envAt e = some a)
    (kind : a.frame_start = nbe.NONE) (size : n.len = a.len)
    (parent : CopiedFrame (EngineRd old) (EngineRd en) G H a.parent n.parent)
    (hit : (EngineRd en).envAt n.parent = some b) (base : BaseOf n.parent b n.base)
    (room : en.s.envs.val.length < 2 ^ 30) :
    frameWord n.base = nbe.NONE ∧ ∀ T, StoreExtends (EngineRd en) T → ChainLink T n := by
  obtain ⟨_, prev, eq⟩ := parent.parentLength hit
  have length : n.len ≠ 0#u32 → b.len.val + 1 = n.len.val := by
    intro ne
    rw [← eq, size]
    exact cons_length valid.cache.envChain src kind prev (size ▸ ne)
  have link := fun T (ext : StoreExtends (EngineRd en) T) =>
    cons_chain (n := n) current.cache.envChain ext hit base length
  obtain ⟨_, atBase⟩ := (link _ (.refl _)).1
  obtain ⟨_, entry, _⟩ := Option.map_eq_some_iff.mp atBase
  exact ⟨frameWord_of_lt ((List.getElem?_eq_some_iff.mp entry).1.trans room),
    fun _ ext => (link _ ext).2⟩

theorem cons_alloc (valid : Inv W G Δ old) (current : Inv W H Δ en)
    (src : (EngineRd old).envAt e = some a) (kind : a.frame_start = nbe.NONE)
    (size : node.len = a.len) (clear : node.pruned = nbe.ROOT)
    (parent : CopiedFrame (EngineRd old) (EngineRd en) G H a.parent node.parent)
    (hit : (EngineRd en).envAt node.parent = some b) (base : BaseOf node.parent b node.link)
    (value : CopiedVal (EngineRd old) (EngineRd en) G H a.value node.value)
    (subst : CopiedSubst (EngineRd old) (EngineRd en) a.subst node.subst)
    (fresh : nbe.env_id (alloc.vec.Vec.len en.s.envs) = ok f)
    (push : alloc.vec.Vec.push en.s.envs node = ok envs) :
    NodeResult W Δ old en { en with s := { en.s with envs } } G H e f := by
  obtain ⟨pos, lt⟩ := env_id_spec fresh
  obtain ⟨kind', chain⟩ := cons_slot (n := Rd.EnvCore.ofNode node) valid current src kind size
    parent hit base (show (alloc.vec.Vec.len en.s.envs).val < 2 ^ 30 from pos ▸ lt)
  apply append_node valid current src fresh push clear (fun ne => (ne kind').elim)
  intro S J ext ghost origin slot _
  have par := parent.mono ext ghost
  have val := value.mono ext ghost
  refine ⟨chain _ ext, ?_, .cons src slot kind kind' size val.1 par.cells⟩
  by_cases zero : a.len = 0#u32
  · exact .root valid.envsRead src slot kind zero kind' (size.trans zero) (subst.mono ext) origin
  · exact .cons valid.envsRead src slot kind zero kind' size (subst.mono ext) origin val par.env

theorem appended_capture {buf cells : alloc.vec.Vec nbe.V} {ys : List nbe.V} {start : U32}
    (loc : nbe.frame_id (alloc.vec.Vec.len buf) = ok start)
    (append : cells.val = buf.val ++ ys) (i : Nat) (hi : i < ys.length) :
    cells.val[start.val + i]? = some (ys[i]'hi) := by
  have pos : start.val = buf.val.length := by simpa [alloc.vec.Vec.len] using (frame_id_spec loc).1
  rw [append, pos, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi]

theorem dense_alloc {start : U32} {cells : alloc.vec.Vec nbe.V} {xs ys : List nbe.V}
    (valid : Inv W G Δ old) (current : Inv W H Δ en)
    (src : (EngineRd old).envAt e = some a)
    (frame : a.frame_start ≠ nbe.NONE) (dense : isDenseFrameWord a.frame_start = true)
    (size : node.len = a.len) (clear : node.pruned = nbe.ROOT)
    (subst : CopiedSubst (EngineRd old) (EngineRd en) a.subst node.subst)
    (length : xs.length = a.len.val)
    (values : ∀ i (hi : i < xs.length), denseFrameValue old.s a.frame_start i = some (xs[i]'hi))
    (copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) xs ys)
    (loc : nbe.frame_id (alloc.vec.Vec.len en.s.frame_values) = ok start)
    (append : cells.val = en.s.frame_values.val ++ ys)
    (link : node.link = start ||| DENSE_FRAME_MASK)
    (fresh : nbe.env_id (alloc.vec.Vec.len en.s.envs) = ok f)
    (push : alloc.vec.Vec.push en.s.envs node = ok envs) :
    NodeResult W Δ old en { en with s := { en.s with envs, frame_values := cells } } G H e f := by
  have mid := current.appendCaptures append
  have bound := (frame_id_spec loc).2
  have mask : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
  obtain ⟨ne, kind, high, pos⟩ := dense_word_or_props (start := start) (by omega)
  have eq : frameWord node.link = start ||| DENSE_FRAME_MASK := by rw [link, frameWord_dense_or bound]
  have frame' : frameWord node.link ≠ nbe.NONE := by rw [eq]; exact ne
  have dense' : isDenseFrameWord (frameWord node.link) = true := by rw [eq]; exact kind
  refine NodeResult.before ?_ mid rfl
  apply append_node valid mid.inv src fresh push clear (fun _ sparse => by rw [dense'] at sparse; cases sparse)
  intro S J ext ghost origin slot fv
  have copies' : List.Forall₂ (CopiedVal (EngineRd old) S G J) xs ys :=
    copies.imp (fun _ _ copy => (copy.mono mid.ext mid.ghost).mono ext ghost)
  have stored : ∀ i (hi : i < ys.length), denseFrameValue S.s (frameWord node.link) i =
      some (ys[i]'hi) := by
    intro i hi
    rw [denseFrameValue, eq, pos, fv]
    exact appended_capture loc append i hi
  refine ⟨fun h => (frame' h).elim, .dense valid.envsRead src slot frame dense frame' dense'
    ?_ ?_ size ((subst.mono mid.ext).mono ext) origin length values stored copies',
    .dense src slot frame dense frame' dense' size length values stored copies'⟩
  · change DENSE_FRAME_MASK.val ≤ (frameWord node.link).val
    rw [eq]; exact high
  · obtain ⟨_, rep⟩ := valid.envsRead.1 _ _ src
    have := (rep.denseBound src dense).2
    change (frameWord node.link).val - DENSE_FRAME_MASK.val + node.len.val < DENSE_FRAME_MASK.val
    rw [eq, pos, size]; omega

end Layered.Nbe.Physical.Region
