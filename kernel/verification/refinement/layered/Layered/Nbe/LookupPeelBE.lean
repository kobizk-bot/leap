import Layered.Nbe.EnvPrimitiveBE

/-!
# Environment Lookup and Application-Peeling Specs (`LookupPeelBE`)

Proves sound specifications for two read-only `nbe.View` helpers used by Batch A:
1. `nbe.View.lookup` → `EnvHasCell` and `σ.cell i = some a ∧ ReadsVal R v a`
   (handling all five `EnvNode` layouts: `root`, `cons` + `base`-jump, `dense`,
   `frame` with `U64.count_ones`, and `chain`).
2. `nbe.View.peel_apps_from` → `PeelApps W e head args` (outermost-first argument slice)
   plus `Derives.eval_of_peelApps` to reconstruct `Derives W Δ (.eval σ e R)` from
   evaluating `head`, evaluating `args.reverse`, and `Derives W Δ (.applySpine ...)`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Nbe

/-! ### 1. Bit-counting and dense-frame word helpers -/

private theorem countOnes_eq_bitsBelow : ∀ (w n : Nat),
    StdModel.countOnes w n = bitsBelow n w
  | 0, _ => by simp [StdModel.countOnes, bitsBelow]
  | w + 1, n => by
    rw [StdModel.countOnes, countOnes_eq_bitsBelow w (n / 2)]
    unfold bitsBelow
    rw [List.range_succ_eq_map, List.filter_cons]
    have hmap : (List.map (· + 1) (List.range w)).filter (fun x => n.testBit x) =
        ((List.range w).filter (fun x => (n / 2).testBit x)).map (· + 1) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp [Nat.testBit_succ]
    rw [hmap, Nat.testBit_zero]
    by_cases hmod : n % 2 = 1
    · simp [hmod, List.length_map, Nat.add_comm]
    · have h0 : n % 2 = 0 := by omega
      simp [h0, List.length_map]

private theorem testBit_two_pow_sub_one (i j : Nat) :
    (2 ^ i - 1).testBit j = decide (j < i) := by
  have hlt : 2 ^ i - 1 < 2 ^ i := by
    have := Nat.two_pow_pos i; omega
  by_cases hj : j < i
  · simp only [hj, decide_true]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
    have hpos : 0 < 2 ^ (i - j) := Nat.two_pow_pos _
    have hge2 : 2 ≤ 2 ^ (i - j) := by
      have : 1 ≤ i - j := by omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (i - j) := Nat.pow_le_pow_right (by omega) this
    have hdiv : (2 ^ i - 1) / 2 ^ j = 2 ^ (i - j) - 1 := by
      have h1 : 2 ^ i - 1 = (2 ^ j - 1) + (2 ^ (i - j) - 1) * 2 ^ j := by
        have hposj := Nat.two_pow_pos j
        have hmul : (2 ^ (i - j) - 1) * 2 ^ j = 2 ^ (i - j) * 2 ^ j - 2 ^ j := by
          rw [Nat.sub_mul, Nat.one_mul]
        rw [hmul, Nat.mul_comm (2 ^ (i - j)), ← hpow]
        have hle : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hj)
        omega
      rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (by have := Nat.two_pow_pos j; omega), Nat.zero_add]
    rw [hdiv]
    have heven : 2 ^ (i - j) % 2 = 0 := by
      have : i - j = (i - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hodd : (2 ^ (i - j) - 1) % 2 = 1 := by omega
    rw [Nat.and_comm, Nat.and_one_is_mod, hodd]; decide
  · simp only [hj, decide_false]
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))

private theorem bitsBelow_mask_eq (m i w : Nat) (hiw : i ≤ w) :
    bitsBelow (m &&& (2 ^ i - 1)) w = bitsBelow m i := by
  unfold bitsBelow
  have hsplit : List.range w = List.range i ++ (List.range (w - i)).map (· + i) := by
    have h1 : w = i + (w - i) := by omega
    conv_lhs => rw [h1, List.range_add]
    congr 1
    apply List.map_congr_left
    intro x _; omega
  rw [hsplit, List.filter_append, List.length_append]
  have hleft : (List.range i).filter (fun x => (m &&& (2 ^ i - 1)).testBit x) =
      (List.range i).filter (fun x => m.testBit x) := by
    apply List.filter_congr
    intro x hx
    have hxi : x < i := List.mem_range.mp hx
    rw [Nat.testBit_and, testBit_two_pow_sub_one, decide_eq_true hxi, Bool.and_true]
  have hright : ((List.range (w - i)).map (· + i)).filter (fun x => (m &&& (2 ^ i - 1)).testBit x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    have hnot : ¬ (y + i < i) := by omega
    rw [Nat.testBit_and, testBit_two_pow_sub_one, decide_eq_false hnot, Bool.and_false]
    decide
  rw [hleft, hright, List.length_nil, Nat.add_zero]

private theorem u64_count_ones_val {x : U64} {r : U32}
    (h : core.num.U64.count_ones x = ok r) :
    r.val = bitsBelow x.val 64 := by
  unfold core.num.U64.count_ones at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact countOnes_eq_bitsBelow 64 x.val
  · simp at h

theorem u64_shift_one_val {i : U32} (hi : i.val < 64) :
    (U64.wrapping_shl 1#u64 i).val = 2 ^ i.val := by
  change (U64.wrapping_shl 1#u64 i).bv.toNat = _
  rw [U64.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hi]
  change (((1#u64).bv) <<< i.val).toNat = 2 ^ i.val
  rw [BitVec.toNat_shiftLeft]
  have fit : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi
  change (1 <<< i.val) % 2 ^ 64 = 2 ^ i.val
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt fit]

private theorem dense_word_clear_mask_val {fs : U32}
    (h : isDenseFrameWord fs = true) :
    (fs &&& ~~~DENSE_FRAME_MASK).val = fs.val - DENSE_FRAME_MASK.val := by
  have hge := dense_word_ge_mask h
  have hlt : fs.val < 2 ^ 32 := fs.hBounds
  have hsubLt : fs.val - 2 ^ 31 < 2 ^ 31 := by
    have : DENSE_FRAME_MASK.val = 2 ^ 31 := by decide
    omega
  have hnotMask : (~~~DENSE_FRAME_MASK).val = 2 ^ 31 - 1 := by decide
  change fs.val &&& (~~~DENSE_FRAME_MASK).val = fs.val - DENSE_FRAME_MASK.val
  rw [hnotMask]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_two_pow_sub_one]
  by_cases hk : k < 31
  · simp only [hk, decide_true, Bool.and_true]
    have hpow : fs.val = (fs.val - 2 ^ 31) + 2 ^ 31 := by
      have : DENSE_FRAME_MASK.val = 2 ^ 31 := by decide
      omega
    have hsub : fs.val - DENSE_FRAME_MASK.val = fs.val - 2 ^ 31 := rfl
    rw [hsub]
    conv_lhs => rw [hpow]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdivPow : 2 ^ 31 = 2 ^ (31 - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    rw [hdivPow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have heven : 2 ^ (31 - k) % 2 = 0 := by
      have : 31 - k = (31 - k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    simp [Nat.add_mod, heven]
  · simp only [hk, decide_false, Bool.and_false]
    symm
    apply Nat.testBit_lt_two_pow
    have hsub : fs.val - DENSE_FRAME_MASK.val = fs.val - 2 ^ 31 := rfl
    rw [hsub]
    exact Nat.lt_of_lt_of_le hsubLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk))

/-! ### 2. `nbe.View.lookup_loop` and `nbe.View.lookup` -/

private theorem env_node_is_cons_spec {n : nbe.EnvNode} {b : Bool}
    (h : nbe.EnvNode.is_cons n = ok b) :
    b = decide (frameWord n.link = nbe.NONE) := by
  unfold nbe.EnvNode.is_cons at h
  rw [env_pruned_val, bind_ok] at h
  cases Result.ok_injective h
  by_cases hlt : n.link.val < 2 ^ 30
  · have hlt' : n.link < 1073741824#u32 := by change n.link.val < 1073741824; omega
    simp [hlt', frameWord_of_lt hlt]
  · have hge : ¬ (n.link < 1073741824#u32) := by change ¬ (n.link.val < 1073741824); omega
    have hne : frameWord n.link ≠ nbe.NONE := by
      have hf := env_node_is_frame_spec (n := n) (b := decide (n.link ≥ 1073741824#u32)) (by
        unfold nbe.EnvNode.is_frame; rw [env_pruned_val, bind_ok])
      have hge' : n.link ≥ 1073741824#u32 := by change 1073741824 ≤ n.link.val; omega
      simp [hge'] at hf
      exact fun heq => hf (congrArg UScalar.val heq)
    simp [hge, hne]

private theorem env_node_frame_start_sparse_spec {n : nbe.EnvNode} {s : U32}
    (h : nbe.EnvNode.frame_start n = ok s)
    (hnf : frameWord n.link ≠ nbe.NONE)
    (hd : isDenseFrameWord (frameWord n.link) = false) :
    s = frameWord n.link := by
  unfold nbe.EnvNode.frame_start at h
  rw [env_link_mask_val, bind_ok] at h
  cases Result.ok_injective h
  have hge : ¬ n.link.val < 2 ^ 30 := fun hlt => hnf (frameWord_of_lt hlt)
  have hnd : ¬ ((n.link &&& DENSE_FRAME_MASK) ≠ 0#u32) := by
    intro hne
    have hd' := env_node_is_dense_spec (n := n) (b := (n.link &&& DENSE_FRAME_MASK) != 0#u32) (by
      unfold nbe.EnvNode.is_dense; rw [env_dense_val, bind_ok]; simp [lift])
    rw [hd] at hd'
    exact hne (bne_eq_false_iff_eq.mp hd')
  unfold frameWord
  split_ifs
  rfl

private theorem lookup_loop_spec (self : nbe.View) :
    ∀ (t : term.Terms) (s : nbe.Store) (e : env.Environment)
      (k : nbe.Known) (i0 i1 : U32) (node : nbe.EnvNode)
      (res : _root_.Sum (core.result.Result nbe.V nbe.LookupErr) nbe.V),
      nbe.View.lookup_loop self t s e k i0 i1 node = ok res →
      s = self.s → e = self.env →
      ∀ (cur : nbe.EnvId) (σ : CEnv),
        (⟨self.s, self.env⟩ : Rd).envAt cur = some (Rd.EnvCore.ofNode node) →
        EnvRep ⟨self.s, self.env⟩ cur σ →
        i1.val < node.len.val →
        (∀ v, (res = Sum.inl (.Ok v) ∨ res = Sum.inr v) →
          EnvHasCell ⟨self.s, self.env⟩ cur i1.val v) := by
  partial_induct nbe.View.lookup_loop
  intro f ih t s e k i0 i1 node res h hs he cur σ hcur hrep hlt v hres
  subst hs; subst he
  obtain ⟨bfr, hbfr, h⟩ := bind_eq_ok h
  have hbfrEq := env_node_is_frame_spec hbfr
  cases bfr with
  | true =>
    have hnf : frameWord node.link ≠ nbe.NONE := by
      have : decide (frameWord node.link ≠ nbe.NONE) = true := hbfrEq.symm
      exact of_decide_eq_true this
    simp only [↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hbEq : b = isDenseFrameWord (frameWord node.link) := env_node_is_dense_spec hb
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hres_s1 : s1 = Sum.inl (.Ok v) ∨ ∃ t1, s1 = Sum.inr t1 ∧
        f t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1 t1.2.2.2.2.1 t1.2.2.2.2.2.1 t1.2.2.2.2.2.2 = ok res := by
      cases s1 with
      | inl r =>
        have hok := Result.ok_injective h
        rcases hres with h1 | h1
        · rw [h1] at hok; cases hok; exact .inl rfl
        · rw [h1] at hok; cases hok
      | inr t1 => exact .inr ⟨t1, rfl, h⟩
    cases b with
    | true =>
      have hd : isDenseFrameWord (frameWord node.link) = true := hbEq.symm
      simp only [↓reduceIte] at hs1
      obtain ⟨start, hstart, hs1⟩ := bind_eq_ok hs1
      have hstartEq : start = frameWord node.link &&& ~~~DENSE_FRAME_MASK :=
        env_node_frame_start_spec hstart hd
      subst hstartEq
      simp only [lift, bind_ok] at hs1
      let i4 := U32.wrapping_add (frameWord node.link &&& ~~~DENSE_FRAME_MASK) i1
      obtain ⟨v0, hv0, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      rcases hres_s1 with h1 | ⟨_, h1, _⟩
      · cases h1
        rw [alloc.vec.Vec.index_slice_index] at hv0
        unfold alloc.vec.Vec.index_usize at hv0
        split at hv0
        · simp at hv0
        · rename_i hget
          cases Result.ok_injective hv0
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
          change self.s.frame_values.val[i4.val]? = some v at hget
          have hi4Val : i4.val = (frameWord node.link &&& ~~~DENSE_FRAME_MASK).val + i1.val := by
            have bound := (hrep.denseBound hcur hd).1
            change (frameWord node.link).val - DENSE_FRAME_MASK.val + node.len.val < DENSE_FRAME_MASK.val at bound
            apply u32_wrapping_add_val
            rw [dense_word_clear_mask_val hd]
            have half : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
            omega
          rw [hi4Val, dense_word_clear_mask_val hd] at hget
          exact .dense hcur hnf hd hlt hget
      · cases h1
    | false =>
      have hd : isDenseFrameWord (frameWord node.link) = false := hbEq.symm
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      by_cases hge64 : i1 ≥ 64#u32
      · simp only [hge64, ↓reduceIte] at hs1
        simp only [lift, bind_ok] at hs1
        obtain ⟨en, hen, hs1⟩ := bind_eq_ok hs1
        rw [alloc.vec.Vec.index_slice_index] at hen
        unfold alloc.vec.Vec.index_usize at hen
        split at hen
        · simp at hen
        · rename_i henGet
          cases Result.ok_injective hen
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at henGet
          have hparAt : (⟨self.s, self.env⟩ : Rd).envAt node.parent = some (Rd.EnvCore.ofNode en) := by
            simp [Rd.envAt, henGet]
          let width := U32.wrapping_sub node.len en.len
          have hwidthVal : width.val = node.len.val - en.len.val := by
            apply uscalar_wrapping_sub_val
            cases hrep with
            | root at0 frame _ _ => rw [hcur] at at0; cases at0; exact absurd frame hnf
            | cons at0 frame _ _ _ _ => rw [hcur] at at0; cases at0; exact absurd frame hnf
            | dense at0 _ dense0 =>
              rw [hcur] at at0; cases at0
              change isDenseFrameWord (frameWord node.link) = true at dense0
              rw [hd] at dense0; cases dense0
            | frame at0 _ _ _ _ _ _ _ _ _ hle64 =>
              rw [hcur] at at0; cases at0
              change node.len.val ≤ 64 at hle64
              have : 64 ≤ i1.val := hge64
              omega
            | @chain _ _ _ _ _ _ tail w at0 _ _ _ _ _ parRep _ _ total _ _ _ =>
              rw [hcur] at at0; cases at0
              obtain ⟨p, read, _, len⟩ := EnvRep.node parRep
              change (⟨self.s, self.env⟩ : Rd).envAt node.parent = some p at read
              rw [hparAt] at read; cases read
              change en.len.val = tail.length at len
              change node.len.val = w + tail.length at total
              omega
          by_cases hltw : i1 < width
          · dsimp only [width] at hltw
            simp only [hltw, ↓reduceIte] at hs1
            cases Result.ok_injective hs1
            rcases hres_s1 with h1 | ⟨_, h1, _⟩ <;> cases h1
          · dsimp only [width] at hltw
            simp only [hltw, ↓reduceIte] at hs1
            let i4 := U32.wrapping_sub i1 width
            have hi4Val : i4.val = i1.val - width.val :=
              uscalar_wrapping_sub_val i1 width (Nat.not_lt.mp hltw)
            obtain ⟨node1, hnode1, hs1⟩ := bind_eq_ok hs1
            rw [alloc.vec.Vec.index_slice_index] at hnode1
            unfold alloc.vec.Vec.index_usize at hnode1
            split at hnode1
            · simp at hnode1
            · rename_i hnode1Get
              cases Result.ok_injective hnode1
              rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnode1Get
              rw [henGet] at hnode1Get; cases hnode1Get
              cases Result.ok_injective hs1
              rcases hres_s1 with h1 | ⟨_, h1, hfCall⟩
              · cases h1
              · cases h1
                cases hrep with
                | root he0 hf0 _ _ => rw [hcur] at he0; cases he0; exact absurd hf0 hnf
                | cons he0 hf0 _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hf0 hnf
                | dense he0 _ hd0 _ _ _ _ _ _ =>
                  rw [hcur] at he0; cases he0
                  change isDenseFrameWord (frameWord node.link) = true at hd0
                  rw [hd] at hd0; cases hd0
                | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
                  rw [hcur] at he0; cases he0
                  change node.len.val ≤ 64 at hle64
                  have : 64 ≤ i1.val := hge64
                  omega
                | @chain _ _ _ _ _ _ tail w0 he0 _ _ _ hw64 _ hparRep htailPos hclen hlen0 _ _ _ =>
                  rw [hcur] at he0; cases he0
                  obtain ⟨pn0, hpn0, _, hplen0⟩ := EnvRep.node hparRep
                  change (⟨self.s, self.env⟩ : Rd).envAt node.parent = some pn0 at hpn0
                  rw [hparAt] at hpn0; cases hpn0
                  change en.len.val = tail.length at hplen0
                  change node.len.val = w0 + tail.length at hlen0
                  have hltPar : i4.val < en.len.val := by
                    have : width.val ≤ i1.val := Nat.not_lt.mp hltw
                    omega
                  have hparCell := ih t self.s self.env k i0 i4 en res hfCall rfl rfl
                    node.parent _ hparAt hparRep hltPar v hres
                  have hchain := EnvHasCell.chain hcur hnf hd hparAt
                    (by change 0 < en.len.val; omega)
                    (by change 64 + en.len.val ≤ node.len.val; omega)
                    hparCell
                  change EnvHasCell ⟨self.s, self.env⟩ cur (i4.val + (node.len.val - en.len.val)) v at hchain
                  have hiEq : i4.val + (node.len.val - en.len.val) = i1.val := by
                    have : width.val ≤ i1.val := Nat.not_lt.mp hltw
                    omega
                  rwa [hiEq] at hchain
      · simp only [hge64, ↓reduceIte] at hs1
        have hi64 : i1.val < 64 := Nat.lt_of_not_ge hge64
        obtain ⟨bit, hbit, hs1⟩ := bind_eq_ok hs1
        have hbitEq : bit = U64.wrapping_shl 1#u64 i1 := (Result.ok_injective hbit).symm
        have hbitVal : bit.val = 2 ^ i1.val := hbitEq.symm ▸ u64_shift_one_val hi64
        simp only [lift, bind_ok] at hs1
        by_cases hzero : (node.presence &&& bit) = 0#u64
        · simp only [hzero, ↓reduceIte] at hs1
          cases Result.ok_injective hs1
          rcases hres_s1 with h1 | ⟨_, h1, _⟩ <;> cases h1
        · simp only [hzero, ↓reduceIte] at hs1
          have htb : node.presence.val.testBit i1.val = true := by
            by_contra htf
            apply hzero
            apply UScalar.eq_of_val_eq
            change node.presence.val &&& bit.val = 0
            rw [hbitVal]
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hj : i1.val = j
            · subst hj; simp [Bool.eq_false_iff.mpr htf]
            · simp [hj]
          by_cases hsingle : node.presence = bit
          · simp only [hsingle, ↓reduceIte] at hs1
            cases Result.ok_injective hs1
            rcases hres_s1 with h1 | ⟨_, h1, _⟩
            · cases h1
              have hfv : frameValue self.s (Rd.EnvCore.ofNode node).region i1.val = some node.value := by
                unfold frameValue Rd.EnvCore.region Rd.EnvCore.ofNode
                have hmask : node.presence.val = 2 ^ i1.val := hsingle ▸ hbitVal
                simp [hmask]
              exact .frame hcur hnf hd hi64 hlt htb hfv
            · cases h1
          · simp only [hsingle, ↓reduceIte] at hs1
            have hnePow : node.presence.val ≠ 2 ^ i1.val := fun heq =>
              hsingle (UScalar.eq_of_val_eq (heq.trans hbitVal.symm))
            let i3 := U64.wrapping_sub bit 1#u64
            have hi3Val : i3.val = 2 ^ i1.val - 1 := by
              have pos : 1 ≤ bit.val := by rw [hbitVal]; exact Nat.one_le_pow _ _ (by decide)
              rw [show i3.val = bit.val - (1#u64).val from uscalar_wrapping_sub_val _ _ pos, hbitVal]
              rfl
            obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
            have hi4Eq : i4 = frameWord node.link := env_node_frame_start_sparse_spec hi4 hnf hd
            subst hi4Eq
            obtain ⟨i5, hi5, hs1⟩ := bind_eq_ok hs1
            have hi5Val : i5.val = bitsBelow node.presence.val i1.val := by
              rw [u64_count_ones_val hi5]
              change bitsBelow (node.presence.val &&& i3.val) 64 = bitsBelow node.presence.val i1.val
              rw [hi3Val]
              exact bitsBelow_mask_eq node.presence.val i1.val 64 (Nat.le_of_lt hi64)
            let i6 := U32.wrapping_add (frameWord node.link) i5
            have hi6Val : i6.val = (frameWord node.link).val + bitsBelow node.presence.val i1.val := by
              have frameRoom := sparse_word_lt_mask hnf hd
              have offsetRoom : i5.val ≤ i1.val := by
                rw [hi5Val]
                simpa [bitsBelow] using List.length_filter_le (node.presence.val.testBit ·) (List.range i1.val)
              have half : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
              rw [u32_wrapping_add_val _ _ (by omega), hi5Val]
            obtain ⟨v0, hv0, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            rcases hres_s1 with h1 | ⟨_, h1, _⟩
            · cases h1
              rw [alloc.vec.Vec.index_slice_index] at hv0
              unfold alloc.vec.Vec.index_usize at hv0
              split at hv0
              · simp at hv0
              · rename_i hget
                cases Result.ok_injective hv0
                rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val, hi6Val] at hget
                have hfv : frameValue self.s (Rd.EnvCore.ofNode node).region i1.val = some v := by
                  unfold frameValue Rd.EnvCore.region Rd.EnvCore.ofNode
                  simp only [hnePow, ↓reduceIte]
                  exact hget
                exact .frame hcur hnf hd hi64 hlt htb hfv
            · cases h1
  | false =>
    have hfs : frameWord node.link = nbe.NONE := by
      have : decide (frameWord node.link ≠ nbe.NONE) = false := hbfrEq.symm
      exact Decidable.of_not_not (of_decide_eq_false this)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hlne : node.len ≠ 0#u32 := fun h0 => by rw [h0] at hlt; cases hlt
    by_cases hi0z : i1 = 0#u32
    · simp only [hi0z, ↓reduceIte] at h
      have hok := Result.ok_injective h
      subst hi0z
      rcases hres with h1 | h1
      · rw [h1] at hok; cases hok
      · rw [h1] at hok; cases hok
        exact .consZero hcur hfs hlne
    · simp only [hi0z, ↓reduceIte] at h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi1Pos : 0 < i1.val := by
        by_contra hle; apply hi0z; exact UScalar.eq_of_val_eq (by change i1.val = 0; omega)
      have hi2Val : i2.val = i1.val - 1 := by
        rw [← Result.ok_injective hi2]
        exact uscalar_wrapping_sub_val _ _ (show 1 ≤ i1.val by omega)
      simp only [lift, bind_ok] at h
      obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
      rw [alloc.vec.Vec.index_slice_index] at hnode1
      unfold alloc.vec.Vec.index_usize at hnode1
      split at hnode1
      · simp at hnode1
      · rename_i hnode1Get
        cases Result.ok_injective hnode1
        rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnode1Get
        have hparAt : (⟨self.s, self.env⟩ : Rd).envAt node.parent = some (Rd.EnvCore.ofNode node1) := by
          simp [Rd.envAt, hnode1Get]
        cases hrep with
        | root he0 _ hl0 _ => rw [hcur] at he0; cases he0; exact absurd hl0 hlne
        | dense he0 hf0 _ _ _ _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hfs hf0
        | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hfs hf0
        | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hfs hf0
        | @cons _ _ _ _ _ cells he0 _ hlen0 _ _ hparRep =>
          rw [hcur] at he0; cases he0
          obtain ⟨pn0, hpn0, _, hplen0⟩ := EnvRep.node hparRep
          change (⟨self.s, self.env⟩ : Rd).envAt node.parent = some pn0 at hpn0
          rw [hparAt] at hpn0; cases hpn0
          change node1.len.val = cells.length at hplen0
          have hltPar : i2.val < node1.len.val := by
            change node.len.val = cells.length + 1 at hlen0; omega
          have hparCell := ih t self.s self.env k i0 i2 node1 res h rfl rfl
            node.parent _ hparAt hparRep hltPar v hres
          have hsucc := EnvHasCell.consSucc hcur hfs hlne hparCell
          have hiEq : i2.val + 1 = i1.val := by omega
          rwa [hiEq] at hsucc

/-- `nbe.View.lookup` returning `Ok v` certifies both physical cell membership
(`EnvHasCell`) and semantic cell reading (`σ.cell i = some a ∧ ReadsVal R v a`). -/
theorem view_lookup_spec {e : nbe.Engine} {vw : nbe.View} {env1 : nbe.EnvId} {i : U32}
    {v : nbe.V} {σ : CEnv}
    (hvw : nbe.Engine.view e = ok vw)
    (hch : EnvChainOK (EngineRd e))
    (henv : EnvRep (EngineRd e) env1 σ)
    (h : nbe.View.lookup vw env1 i = ok (.Ok v)) :
    EnvHasCell (EngineRd e) env1 i.val v ∧
    ∃ a, σ.cell i.val = some a ∧ ReadsVal (EngineRd e) v a := by
  cases Result.ok_injective hvw
  unfold nbe.View.lookup at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  rw [alloc.vec.Vec.index_slice_index] at hnode
  unfold alloc.vec.Vec.index_usize at hnode
  split at hnode
  · simp at hnode
  · rename_i hnodeGet
    cases Result.ok_injective hnode
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnodeGet
    have hcurAt : (EngineRd e).envAt env1 = some (Rd.EnvCore.ofNode node) := by
      simp [Rd.envAt, hnodeGet]
    by_cases hge : i ≥ node.len
    · simp only [hge, ↓reduceIte] at h
      cases Result.ok_injective h
    · simp only [hge, ↓reduceIte] at h
      have hlt : i.val < node.len.val := Nat.lt_of_not_ge hge
      have hcell : EnvHasCell (EngineRd e) env1 i.val v := by
        obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
        cases s0 with
        | inr r =>
          have hok : r = .Ok v := Result.ok_injective h
          subst hok
          split at hs0
          · rename_i hi0
            obtain ⟨bcons, hbcons, hs0⟩ := bind_eq_ok hs0
            have hbconsEq := env_node_is_cons_spec hbcons
            cases bcons with
            | true =>
              have hfs : frameWord node.link = nbe.NONE := of_decide_eq_true hbconsEq.symm
              simp only [↓reduceIte] at hs0
              have hr := Sum.inr.inj (Result.ok_injective hs0)
              cases hr
              subst hi0
              exact .consZero hcurAt hfs (fun h0 => by change node.len = 0#u32 at h0; rw [h0] at hlt; cases hlt)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs0
              cases Result.ok_injective hs0
          · cases Result.ok_injective hs0
        | inl _ =>
          obtain ⟨⟨i2, en⟩, hjmp, h⟩ := bind_eq_ok h
          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
          have hres : s1 = Sum.inl (.Ok v) ∨ s1 = Sum.inr v := by
            cases s1 with
            | inl r =>
              have hok := Result.ok_injective h
              exact .inl (congrArg Sum.inl hok)
            | inr v0 =>
              have hok := Result.ok_injective h
              cases hok; exact .inr rfl
          by_cases hge4 : i ≥ 4#u32
          · simp only [hge4, ↓reduceIte] at hjmp
            obtain ⟨bcons, hbcons, hjmp⟩ := bind_eq_ok hjmp
            have hbconsEq := env_node_is_cons_spec hbcons
            cases bcons with
            | true =>
              have hfs : frameWord node.link = nbe.NONE := of_decide_eq_true hbconsEq.symm
              simp only [↓reduceIte] at hjmp
              obtain ⟨ei, hei, hjmp⟩ := bind_eq_ok hjmp
              have heiEq : ei = node.link := (Result.ok_injective hei).symm
              subst heiEq
              obtain ⟨base, hbase, hjmp⟩ := bind_eq_ok hjmp
              rw [alloc.vec.Vec.index_slice_index] at hbase
              unfold alloc.vec.Vec.index_usize at hbase
              split at hbase
              · simp at hbase
              · rename_i hbaseGet
                cases Result.ok_injective hbase
                rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hbaseGet
                have hbaseAt : (EngineRd e).envAt node.link = some (Rd.EnvCore.ofNode base) := by
                  simp [Rd.envAt, hbaseGet]
                have hlne : node.len ≠ 0#u32 := fun h0 => by rw [h0] at hlt; cases hlt
                obtain ⟨baseNode, read, smaller, _⟩ := hch env1 _ hcurAt hfs hlne
                change (EngineRd e).envAt node.link = some baseNode at read
                rw [hbaseAt] at read
                cases read
                let run := U32.wrapping_sub node.len base.len
                have hrunVal : run.val = node.len.val - base.len.val :=
                  uscalar_wrapping_sub_val _ _ (Nat.le_of_lt smaller)
                by_cases hgerun : i ≥ run
                · dsimp only [run] at hgerun
                  simp only [hgerun, ↓reduceIte] at hjmp
                  let i5 := U32.wrapping_sub i run
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hjmp)
                  have hi5Val : i5.val = i.val - run.val :=
                    uscalar_wrapping_sub_val _ _ hgerun
                  obtain ⟨⟨_, hbaseRep⟩, hlift⟩ :=
                    envChain_base_walk hch (node.len.val - base.len.val)
                      hcurAt hfs hlne hbaseAt rfl henv
                  have hltBase : i5.val < base.len.val := by
                    have : run.val ≤ i.val := hgerun
                    omega
                  have hbaseCell := lookup_loop_spec _ _ _ _ _ _ _ _ _ hs1 rfl rfl
                    node.link _ hbaseAt hbaseRep hltBase v hres
                  have hlifted := hlift i5.val v hbaseCell
                  have hiEq : i5.val + (node.len.val - base.len.val) = i.val := by
                    have : run.val ≤ i.val := hgerun
                    omega
                  rwa [hiEq] at hlifted
                · dsimp only [run] at hgerun
                  simp only [hgerun, ↓reduceIte] at hjmp
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hjmp)
                  exact lookup_loop_spec _ _ _ _ _ _ _ _ _ hs1 rfl rfl
                    env1 σ hcurAt henv hlt v hres
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hjmp
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hjmp)
              exact lookup_loop_spec _ _ _ _ _ _ _ _ _ hs1 rfl rfl
                env1 σ hcurAt henv hlt v hres
          · simp only [hge4, ↓reduceIte] at hjmp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hjmp)
            exact lookup_loop_spec _ _ _ _ _ _ _ _ _ hs1 rfl rfl
              env1 σ hcurAt henv hlt v hres
      exact ⟨hcell, hcell.reads henv⟩

/-! ### 3. Application spine peeling (`PeelApps` and `nbe.View.peel_apps_from`) -/

/-- `PeelApps W e head args` holds when `e` is the iterated application of `head`
to `args.reverse` (so `args` is outermost-first, matching `nbe.View.peel_apps_from`). -/
inductive PeelApps (W : World) : U32 → U32 → List U32 → Prop where
  | refl (e : U32) : PeelApps W e e []
  | step {e f a head args} :
      W.node e = some (.App f a) →
      PeelApps W f head args →
      PeelApps W e head (a :: args)

theorem PeelApps.trans {W : World} {e1 e2 e3 : U32} {xs ys : List U32}
    (h1 : PeelApps W e1 e2 xs) (h2 : PeelApps W e2 e3 ys) :
    PeelApps W e1 e3 (xs ++ ys) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hn _ ih => exact .step hn (ih h2)

theorem Derives.applySpine_append_inv {W : World} {Δ : Ctx} {f : CVal}
    {xs ys : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine f (xs ++ ys) r)) :
    ∃ mid, Derives W Δ (.applySpine f xs mid) ∧ Derives W Δ (.applySpine mid ys r) := by
  induction xs generalizing f with
  | nil => exact ⟨f, .applySpineNil, h⟩
  | cons a xs ih =>
    simp only [List.cons_append] at h
    cases h with
    | applySpineCons happ hrest =>
      obtain ⟨mid, h1, h2⟩ := ih hrest
      exact ⟨mid, .applySpineCons happ h1, h2⟩

private theorem forall₂_snoc_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [a]) ys) :
    ∃ ysInit b, ys = ysInit ++ [b] ∧ List.Forall₂ R xs ysInit ∧ R a b := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons ha hnil =>
      cases hnil
      exact ⟨[], _, rfl, .nil, ha⟩
  | cons x xs ih =>
    cases h with
    | cons hx hrest =>
      obtain ⟨ysInit, b, rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: ysInit, b, rfl, .cons hx h1, h2⟩

/-- Reconstruct `Derives W Δ (.eval σ e R)` from `PeelApps W e head revArgs`,
evaluating `head` to `F`, evaluating `revArgs.reverse` pointwise to `vals`,
and applying `applySpine F vals R`. -/
theorem Derives.eval_of_peelApps {W : World} {Δ : Ctx} {σ : CEnv}
    {e head : U32} {revArgs : List U32} {F R : CVal} {vals : List CVal}
    (hpeel : PeelApps W e head revArgs)
    (hhead : Derives W Δ (.eval σ head F))
    (hargs : List.Forall₂ (fun a v => Derives W Δ (.eval σ a v)) revArgs.reverse vals)
    (hsp : Derives W Δ (.applySpine F vals R)) :
    Derives W Δ (.eval σ e R) := by
  induction hpeel generalizing R vals with
  | refl _ =>
    cases hargs
    cases hsp
    exact hhead
  | @step e f a head rest hn _ ih =>
    rw [List.reverse_cons] at hargs
    obtain ⟨valsInit, A, rfl, hinit, hA⟩ := forall₂_snoc_inv hargs
    obtain ⟨F', hspInit, hspLast⟩ := Derives.applySpine_append_inv hsp
    have hF' : Derives W Δ (.eval σ f F') := ih hhead hinit hspInit
    cases hspLast with
    | applySpineCons happ hnil =>
      cases hnil
      exact .app hn hF' hA happ

private theorem packedKind_ne_app_spec (pk : scope_backend.PackedKind) {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind pk .App = ok b) :
    (b = true → pk ≠ .App) ∧ (b = false → pk = .App) := by
  unfold core.cmp.PartialEq.ne.trait_default
    scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
    scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective he
  cases Result.ok_injective h
  cases pk <;> simp <;> decide

private theorem peel_apps_from_loop0_loop0_spec {W : World} (self : nbe.View)
    (hpacked : ∀ x p, nbe.View.impl.packed self x = ok p →
      ∃ nd, W.node x = some nd ∧
        (p.kind = .App → nd = .App p.a p.b) ∧
        (p.kind ≠ .App → ∀ f a, nd ≠ .App f a))
    (t : term.Terms) (s : nbe.Store) (e1 : env.Environment) (k : nbe.Known)
    (ht : t = self.t) (hs : s = self.s) (he1 : e1 = self.env) (hk : k = self.known) :
    ∀ (e : U32) (spill : alloc.vec.Vec U32)
      (res : U32 × alloc.vec.Vec U32 × scope_backend.PackedNode),
      nbe.View.peel_apps_from_loop0_loop0 self t s e1 k e spill = ok res →
      ∃ extra : List U32,
        res.2.1.val = spill.val ++ extra ∧
        PeelApps W e res.1 extra ∧
        nbe.View.impl.packed self res.1 = ok res.2.2 ∧
        res.2.2.kind ≠ .App ∧
        (∃ nd, W.node res.1 = some nd ∧ ∀ f a, nd ≠ .App f a) := by
  subst ht; subst hs; subst he1; subst hk
  partial_induct nbe.View.peel_apps_from_loop0_loop0
  intro fn ih e spill res h
  obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
  have hpnSelf : nbe.View.impl.packed self e = ok pn := by
    rwa [view_packed_eq_of_fields rfl rfl] at hpn
  obtain ⟨nd, hwn, hApp, hNotApp⟩ := hpacked e pn hpnSelf
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  have hpkEq : pk = pn.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hne := packedKind_ne_app_spec pn.kind hb
  cases b with
  | true =>
    have hkind : pn.kind ≠ .App := hne.1 rfl
    simp only [↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨[], by simp, .refl e, hpnSelf, hkind, nd, hwn, hNotApp hkind⟩
  | false =>
    have hkindEq : pn.kind = .App := hne.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨f, a⟩, hbin, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
    obtain ⟨spill1, hpush, h⟩ := bind_eq_ok h
    have hsp1Val : spill1.val = spill.val ++ [pn.b] := by
      unfold alloc.vec.Vec.push at hpush
      dsimp only at hpush
      split at hpush
      · cases Result.ok_injective hpush; simp
      · simp at hpush
    obtain ⟨extra, hval, hpeel, hheadP, hheadNe, hnotApp⟩ := ih pn.a spill1 res h
    refine ⟨pn.b :: extra, ?_, .step (hApp hkindEq ▸ hwn) hpeel, hheadP, hheadNe, hnotApp⟩
    rw [hval, hsp1Val, List.append_assoc, List.singleton_append]

private theorem array_update_take {α : Type} {m : Usize} {buf buf1 : Array α m} {n : Usize} {a : α}
    (hlt : n.val < m.val)
    (h : Array.update buf n a = ok buf1) :
    buf1.val.take (n.val + 1) = buf.val.take n.val ++ [a] := by
  unfold Array.update at h
  have hlen : buf.val.length = m.val := buf.property
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp only [Array.from_val]
    apply List.ext_getElem
    · simp [List.length_take, hlen, Nat.min_eq_left (Nat.le_of_lt hlt),
        Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    · intro i hi1 hi2
      rw [List.getElem_take, List.getElem_set]
      have hlenTake : (buf.val.take n.val).length = n.val :=
        List.length_take_of_le (Nat.le_of_lt (hlt.trans_eq hlen.symm))
      by_cases hni : n.val = i
      · subst hni
        simp only [↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp [hlenTake]
      · simp only [hni, ↓reduceIte]
        have hiLt : i < n.val := by
          simp only [List.length_take, List.length_set, hlen] at hi1; omega
        rw [List.getElem_append_left (by omega), List.getElem_take]

private theorem peel_apps_from_loop0_spec {W : World} (self : nbe.View)
    (hpacked : ∀ x p, nbe.View.impl.packed self x = ok p →
      ∃ nd, W.node x = some nd ∧
        (p.kind = .App → nd = .App p.a p.b) ∧
        (p.kind ≠ .App → ∀ f a, nd ≠ .App f a))
    (t : term.Terms) (s : nbe.Store) (e1 : env.Environment) (k : nbe.Known)
    (spill : alloc.vec.Vec U32)
    (ht : t = self.t) (hs : s = self.s) (he1 : e1 = self.env)
    (hk : k = self.known) (hspill : spill.val = []) :
    ∀ (e : U32) (n : Usize) (buf : Array U32 16#usize)
      (res : U32 × scope_backend.PackedNode × Slice U32 × Array U32 16#usize × alloc.vec.Vec U32),
      nbe.View.peel_apps_from_loop0 self t s e1 k e n buf spill = ok res →
      n.val ≤ 16 →
      ∃ extra : List U32,
        res.2.2.1.val = buf.val.take n.val ++ extra ∧
        PeelApps W e res.1 extra ∧
        nbe.View.impl.packed self res.1 = ok res.2.1 ∧
        res.2.1.kind ≠ .App ∧
        (∃ nd, W.node res.1 = some nd ∧ ∀ f a, nd ≠ .App f a) := by
  subst ht; subst hs; subst he1; subst hk
  partial_induct nbe.View.peel_apps_from_loop0
  intro fn ih e n buf res h hle
  obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
  have hpnSelf : nbe.View.impl.packed self e = ok pn := by
    rwa [view_packed_eq_of_fields rfl rfl] at hpn
  obtain ⟨nd, hwn, hApp, hNotApp⟩ := hpacked e pn hpnSelf
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  have hpkEq : pk = pn.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hne := packedKind_ne_app_spec pn.kind hb
  cases b with
  | true =>
    have hkind : pn.kind ≠ .App := hne.1 rfl
    simp only [↓reduceIte] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs1Val : s1.val = buf.val.take n.val := by
      rw [Array.index_SliceIndexRangeToUsizeSlice] at hs1
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hs1
      split at hs1
      · cases Result.ok_injective hs1
        simp [Array.to_slice, List.slice]
      · simp at hs1
    exact ⟨[], by simpa using hs1Val, .refl e, hpnSelf, hkind, nd, hwn, hNotApp hkind⟩
  | false =>
    have hkindEq : pn.kind = .App := hne.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨f, a⟩, hbin, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
    by_cases hfull : n = nbe.SPINE
    · simp only [hfull, ↓reduceIte, lift, bind_ok] at h
      have hn16 : n.val = 16 := by rw [hfull]; unfold nbe.SPINE; rfl
      obtain ⟨spill1, hext, h⟩ := bind_eq_ok h
      have hsp1Val : spill1.val = buf.val := by
        unfold alloc.vec.Vec.extend_from_slice at hext
        split at hext
        · obtain ⟨cloned, hcl, hext⟩ := bind_eq_ok hext
          cases Result.ok_injective hext
          have hclEq : ∀ (xs : List U32) (ys : { l' : List U32 // l'.length = xs.length }),
              List.clone core.clone.CloneU32.clone xs = ok ys → ys.val = xs := by
            intro xs
            induction xs with
            | nil => intro ys h0; cases Result.ok_injective h0; rfl
            | cons x xs ihx =>
              intro ys h0
              unfold List.clone List.mapM_with_length at h0
              obtain ⟨ys', hys', h0⟩ := bind_eq_ok h0
              obtain ⟨y, hy, h0⟩ := bind_eq_ok h0
              have hyEq : y = x := (Result.ok_injective hy).symm
              cases Result.ok_injective h0
              exact congrArg₂ List.cons hyEq (ihx ys' hys')
          have hclVal := hclEq (Array.to_slice buf).val cloned hcl
          simp [hspill, hclVal, Array.to_slice]
        · simp at hext
      obtain ⟨⟨e2, spill2, p1⟩, hloop, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨extra, hval, hpeel, hheadP, hheadNe, hnotApp⟩ :=
        peel_apps_from_loop0_loop0_spec self hpacked self.t self.s self.env self.known
          rfl rfl rfl rfl e spill1 (e2, spill2, p1) hloop
      have htake16 : buf.val.take n.val = buf.val := by
        rw [hn16, List.take_of_length_le (by rw [buf.property]; rfl)]
      refine ⟨extra, ?_, hpeel, hheadP, hheadNe, hnotApp⟩
      simpa [alloc.vec.Vec.deref, htake16, hsp1Val] using hval
    · simp only [hfull, ↓reduceIte] at h
      have hlt16 : n.val < 16 := by
        have hne : n.val ≠ 16 := fun h16 =>
          hfull (UScalar.eq_of_val_eq (h16.trans (by unfold nbe.SPINE; rfl)))
        omega
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
      obtain ⟨n2, hn2, h⟩ := bind_eq_ok h
      have hn2Val : n2.val = n.val + 1 := by
        rw [← Result.ok_injective hn2]
        apply usize_wrapping_succ_val n hlt16
        rcases System.Platform.numBits_eq with hbits | hbits <;>
          simp [Usize.max, Usize.numBits, hbits]
      have htake := array_update_take hlt16 ha1
      obtain ⟨extra, hval, hpeel, hheadP, hheadNe, hnotApp⟩ :=
        ih pn.a n2 a1 res h (by omega)
      refine ⟨pn.b :: extra, ?_, .step (hApp hkindEq ▸ hwn) hpeel, hheadP, hheadNe, hnotApp⟩
      rw [hval, hn2Val, htake, List.append_assoc, List.singleton_append]

/-- `nbe.View.peel_apps_from` with empty `spill` and `n ≤ 16` returns `(head, p, args)`
where `args.val = buf.val.take n.val ++ extra`, `PeelApps W e head extra`, `p` is the
packed node at `head` with `p.kind ≠ .App`, and `W.node head` is not an `App` node. -/
theorem view_peel_apps_from_spec {W : World} {vw : nbe.View} {e head : U32} {n : Usize}
    {p : scope_backend.PackedNode}
    {buf buf1 : Array U32 16#usize} {spill spill1 : alloc.vec.Vec U32}
    {args : Slice U32}
    (hpacked : ∀ x pn, nbe.View.impl.packed vw x = ok pn →
      ∃ nd, W.node x = some nd ∧
        (pn.kind = .App → nd = .App pn.a pn.b) ∧
        (pn.kind ≠ .App → ∀ f a, nd ≠ .App f a))
    (hspill : spill.val = [])
    (hn : n.val ≤ 16)
    (h : nbe.View.peel_apps_from vw e n buf spill = ok ((head, p, args), (buf1, spill1))) :
    ∃ extra : List U32,
      args.val = buf.val.take n.val ++ extra ∧
      PeelApps W e head extra ∧
      nbe.View.impl.packed vw head = ok p ∧
      p.kind ≠ .App ∧
      (∃ nd, W.node head = some nd ∧ ∀ f a, nd ≠ .App f a) := by
  unfold nbe.View.peel_apps_from at h
  obtain ⟨⟨head0, p0, args0, buf0, spill0⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact peel_apps_from_loop0_spec vw hpacked vw.t vw.s vw.env vw.known spill
    rfl rfl rfl rfl hspill e n buf (head0, p0, args0, buf0, spill0) hloop hn

end Layered.Nbe
