import Layered.Nbe.Physical.Contracts
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import Layered.Nbe.Physical.CoreBodiesC1
import Layered.Nbe.Physical.InvBatchE

/-!
# Batch C1 Group 3: Delta Unfolding and Native Arithmetic (`DeltaArith`)

Proves all 8 `Proof.Core` step theorems for delta reduction and native `Nat` arithmetic:
- `definition_step`
- `unfold_body_step`
- `increment_operand_loop_step`
- `increment_operand_step`
- `native_arithmetic_step`
- `unfold_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem lvlsReads_functional {R : Rd} {l : nbe.List} {us₁ us₂ : List Lvl}
    (h₁ : R.LvlsReads l us₁) (h₂ : R.LvlsReads l us₂) : us₁ = us₂ := by
  obtain ⟨sl₁, hsl₁, hf₁⟩ := h₁
  obtain ⟨sl₂, hsl₂, hf₂⟩ := h₂
  rw [hsl₁] at hsl₂; cases hsl₂
  generalize hslv : sl₁.val = ls at hf₁ hf₂
  clear hslv
  induction hf₁ generalizing us₂ with
  | nil => cases hf₂; rfl
  | cons ha _ ih =>
    cases hf₂ with
    | cons hb hrest => rw [ha.functional hb, ih hrest]

private theorem usableBy_indep_eq {o : LocalOrigin} (h : UsableBy .independent o) :
    o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have h1 := h { depth := 0, params := [], scope := 0, context := c + 1, unsafe_ := false, partial_ := false, locals := fun _ => none } trivial
    change c + 1 = c at h1
    omega

private theorem origin_join_refines_of_parts {a b o : LocalOrigin}
    (ha : a.Refines o) (hb : b.Refines o) :
    (a.join b).Refines o := fun Δ' hΔ' =>
  (LocalOrigin.join_allows_refines (ha Δ' hΔ') (hb Δ' hΔ')).1

private theorem origin_joinList_refines_of_parts {os : List LocalOrigin} {o : LocalOrigin}
    (hos : ∀ x ∈ os, x.Refines o) :
    (LocalOrigin.joinList os).Refines o := by
  induction os with
  | nil => exact LocalOrigin.Refines.independent o
  | cons x xs ih =>
    exact origin_join_refines_of_parts (hos x (List.mem_cons_self ..))
      (ih (fun y hy => hos y (List.mem_cons_of_mem _ hy)))

private theorem origin_joinList_pair (o0 o1 : LocalOrigin) :
    LocalOrigin.joinList [o0, o1] = o0.join o1 := by
  simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]

private theorem origin_join_refines_left (o0 o1 : LocalOrigin) :
    o0.Refines (o0.join o1) := fun _ h => LocalOrigin.join_allows_left h

private theorem origin_join_refines_right_of_allows {Δ : Ctx} {o0 o1 : LocalOrigin}
    (h0 : o0.Allows Δ) (h1 : o1.Allows Δ) :
    o1.Refines (o0.join o1) := fun _ h =>
  LocalOrigin.join_allows_right h (fun c1 c2 hc1 hc2 => by
    rw [hc1] at h0; rw [hc2] at h1; exact h0.symm.trans h1)

private theorem array_empty_to_slice_val_da :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  simp [Array.to_slice, Std.Array.empty]

private theorem slice_index_0_2 {α : Type} {sl : Slice α} {x0 x1 y : α}
    (hsl : sl.val = [x0, x1]) (h : Slice.index_usize sl 0#usize = ok y) : y = x0 := by
  have hsp := Slice.index_usize_spec sl 0#usize (by simp [hsl])
  rw [h, WP.spec_ok] at hsp
  simp only [hsl] at hsp
  exact hsp

private theorem slice_index_1_2 {α : Type} {sl : Slice α} {x0 x1 y : α}
    (hsl : sl.val = [x0, x1]) (h : Slice.index_usize sl 1#usize = ok y) : y = x1 := by
  have hsp := Slice.index_usize_spec sl 1#usize (by simp [hsl])
  rw [h, WP.spec_ok] at hsp
  simp only [hsl] at hsp
  exact hsp

private theorem list_len_two_elim {α : Type} {l : List α} (h : l.length = 2) :
    ∃ x0 x1, l = [x0, x1] := by
  cases l with
  | nil => simp at h
  | cons x0 l1 =>
    cases l1 with
    | nil => simp at h
    | cons x1 l2 =>
      cases l2 with
      | nil => exact ⟨x0, x1, rfl⟩
      | cons _ _ => simp at h

private theorem nat_op_eq_add {op : native.Op}
    (h : native.Op.Insts.CoreCmpPartialEqOp.eq op native.Op.Add = ok true) :
    op = .Add := by
  cases op <;> simp [native.Op.Insts.CoreCmpPartialEqOp.eq, native.Op.read_discriminant] at h; rfl

private theorem biguint_is_zero_iff {b : num_bigint.biguint.BigUint} {res : Bool}
    (h : num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero b = ok res) :
    res = true ↔ b.val = 0 := by
  simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero_spec,
    Result.ok.injEq] at h
  subst h; simp

private theorem biguint_eq_iff {a b : num_bigint.biguint.BigUint} {res : Bool}
    (h : num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq a b = ok res) :
    res = true ↔ a.val = b.val := by
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec,
    Result.ok.injEq] at h
  subst h; simp

private theorem biguint_ge_iff {a b : num_bigint.biguint.BigUint} {res : Bool}
    (h : core.cmp.PartialOrd.ge.trait_default
      num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint a b = ok res) :
    res = true ↔ b.val ≤ a.val := by
  unfold core.cmp.PartialOrd.ge.trait_default core.cmp.PartialOrd.ge.default
    core.cmp.PartialOrd.ge_body num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint at h
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp_spec] at h
  cases hcmp : compare a.val b.val <;> rw [hcmp] at h <;> simp at h
  · have hlt : a.val < b.val := Nat.compare_eq_lt.mp hcmp
    subst h; constructor <;> intro h1 <;> [cases h1; omega]
  · have heq : a.val = b.val := Nat.compare_eq_eq.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]
  · have hgt : b.val < a.val := Nat.compare_eq_gt.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]

private theorem biguint_le_iff {a b : num_bigint.biguint.BigUint} {res : Bool}
    (h : core.cmp.PartialOrd.le.trait_default
      num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint a b = ok res) :
    res = true ↔ a.val ≤ b.val := by
  unfold core.cmp.PartialOrd.le.trait_default core.cmp.PartialOrd.le.default
    core.cmp.PartialOrd.le_body num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint at h
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp_spec] at h
  cases hcmp : compare a.val b.val <;> rw [hcmp] at h <;> simp at h
  · have hlt : a.val < b.val := Nat.compare_eq_lt.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]
  · have heq : a.val = b.val := Nat.compare_eq_eq.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]
  · have hgt : b.val < a.val := Nat.compare_eq_gt.mp hcmp
    subst h; constructor <;> intro h1 <;> [cases h1; omega]

private theorem v_eq_true {x y : nbe.V}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq x y = ok true) : x = y := by
  unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
  simpa [core.cmp.impls.PartialEqU32.eq] using Result.ok_injective h

private theorem neutral_slot_of_val {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head} {sp : U32}
    (h : (EngineRd en).slotVal v = some (.Neutral hd sp)) :
    ∃ sl, en.s.vals.val[v.val]? = some sl ∧ sl.val = .Neutral hd sp := by
  unfold Rd.slotVal at h
  cases hg : en.s.vals.val[v.val]? with
  | none => simp [hg] at h
  | some sl => simp [hg] at h; exact ⟨sl, rfl, h⟩

private theorem pendingChain_origRoot_usable {W G Δ en add one vOne origRoot aOrig curRoot aCur revP}
    (hinv : Inv W G Δ en)
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP) :
    UsableBy (G.handles.val origRoot) (G.handles.val curRoot) := by
  induction h with
  | nil => exact fun _ h => h
  | @cons curR _ op _ app ls sp _ _ _ _ hAppNeu _ hsp _ huOpApp _ _ _ ih =>
    obtain ⟨slApp, hgetApp, hslApp⟩ := hAppNeu
    have hsvApp : (EngineRd en).slotVal app = some (.Neutral (.Const add ls .Definition) sp) := by
      simp [Rd.slotVal, hgetApp, hslApp]
    have huAppCur : UsableBy (G.handles.val app) (G.handles.val curR) :=
      (hinv.neuOrigin app (.Const add ls .Definition) sp [curR, one] hsvApp hsp).2 curR (by simp)
    exact (huAppCur.trans huOpApp).trans ih

private theorem pendingChain_below {W G en add one vOne origRoot aOrig curRoot aCur revP k}
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP)
    (hOrig : aOrig.Below k) : aCur.Below k := by
  induction h with
  | nil => exact hOrig
  | cons _ _ _ _ _ _ _ hsc _ _ ih =>
    exact (CVal.Below.neutral_inv (hsc k ih)).2 _ (by simp)

/-- `native_count` changes the engine only by recording its refusal. -/
private theorem native_count_post {W G Δ} {en en' : nbe.Engine} {n : num_bigint.biguint.BigUint} {op : Str}
    {r : core.result.Result U32 nbe.Fail} (hinv : Inv W G Δ en)
    (h : nbe.Engine.native_count en n op = ok (r, en')) : EnginePost W G Δ en en' G := by
  unfold nbe.Engine.native_count at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact EnginePost.refl hinv
  | none =>
    iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨u1, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact EnginePost.of_fail hinv hf

/-! ### 1. `definition` -/

theorem definition_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    DefinitionSpec W (Proof.Core.definition (Proof.Core.body fs)) := by
  rw [Proof.Core.definition.eq_body]
  intro G Δ en en' n lvls us r hinv hlvls hcall
  core_opaque dsimp only [Proof.Core.definition.body] at hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have hmem := hashmap_get_mem_u32_list ho
    obtain ⟨us0, d, val, hints, a, σ₀, hl0, hd, hkind, hsafe, hlen, ha, hcl, hGv, hroot, hev⟩ :=
      hinv.cache.unfolded n lvls v hmem
    have husEq : us0 = us := lvlsReads_functional hl0 hlvls
    subst husEq
    exact ⟨G, EnginePost.refl hinv, d, val, hints, σ₀, a, hd, hkind, hsafe, hlen, hroot, ha, hcl, hGv, hev⟩
  | none =>
    obtain ⟨⟨rd, en1⟩, hrd, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hpD, hokD⟩ := hinv.of_decl hrd
    cases rd with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hpD, (by receipt)⟩
    | Ok val =>
      obtain ⟨hen1, hget⟩ := hokD val rfl
      subst en1
      obtain ⟨vw, hvw⟩ : ∃ vw, nbe.Engine.view en = ok vw := ⟨_, rfl⟩
      have hrd : nbe.View.decl vw n = ok (some val) := by
        unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
      dsimp only [uncurry] at hcall
      obtain ⟨di, hdi, hdiP, _, hdiK, hdiU, hdiPa⟩ := hinv.world.decl vw n val hvw hrd
      cases hvk : val.kind with
      | Definition value hints =>
        rw [hvk] at hcall
        have hkind : di.kind = .Definition value hints := hdiK.trans hvk
        cases hu : val.unsafe_ with
        | true =>
          rw [hu] at hcall; simp only [↓reduceIte] at hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | false =>
          rw [hu] at hcall; simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hpa : val.«partial» with
          | true =>
            rw [hpa] at hcall; simp only [↓reduceIte] at hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G, EnginePost.refl hinv, trivial⟩
          | false =>
            rw [hpa] at hcall; simp only [Bool.false_eq_true, ↓reduceIte] at hcall
            simp only [hvw, bind_ok] at hcall
            obtain ⟨sl, hsl, hcall⟩ := bind_eq_ok hcall
            by_cases hne : (alloc.vec.Vec.len val.params != Slice.len sl) = true
            · simp only [hne, ↓reduceIte] at hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
            · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcall
              have hlenVal : val.params.val.length = sl.val.length := by
                simpa [bne_iff_ne] using hne
              have ⟨sl0, hsl0, hfor0⟩ := hlvls
              have hslEq : sl = sl0 := by
                obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
                unfold nbe.View.levels at hsl
                simp only [lift, bind_ok] at hsl
                have hg := vec_index_usize_eq hsl
                rw [hs, cast_u32_usize_val, hsl0] at hg
                exact (Option.some.inj hg).symm
              subst hslEq
              have hlen : di.params.length = us.length := by
                rw [hdiP, hlenVal, hfor0.length_eq]
              have hsafe : di.Safe := ⟨hdiU.trans hu, hdiPa.trans hpa⟩
              obtain ⟨⟨r1, self1⟩, hsr, hcall⟩ := bind_eq_ok hcall
              obtain ⟨G1, hp1, hsrOut⟩ := Inv.of_subst_root hinv hdi hlvls hlen hsr
              cases r1 with
              | Err e =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G1, hp1, (by receipt)⟩
              | Ok val1 =>
                obtain ⟨σ, hrep1, hroot1, hOrig1⟩ := hsrOut
                have hσBelAll : ∀ k, σ.Below k := by
                  intro k
                  cases σ with
                  | mk f cells =>
                    have hnil : cells = [] := hroot1.1
                    subst hnil; exact CEnv.Below.root
                obtain ⟨⟨r2, self2⟩, heval, hcall⟩ := bind_eq_ok hcall
                obtain ⟨G2, hp2, hevOut⟩ := hc.eval hp1.inv hrep1 (hσBelAll _)
                  (by rw [hOrig1]; trivial) heval
                have hp02 := hp1.trans hp2
                cases r2 with
                | Err e =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G2, hp02, (by receipt)⟩
                | Ok val2 =>
                  obtain ⟨a, haR, haSc, haU, haEv⟩ := hevOut
                  have hNoFree : ¬ HasFree W value := (hinv.world.declNoFree n di hdi).2.1 value hints hkind
                  have hevOrig : evalOrigin W Δ G2.handles val1 value = .independent := by
                    rw [evalOrigin_no_free hNoFree, hp2.ghost.envOrigin hrep1, hOrig1]
                  rw [hevOrig] at haU haEv
                  have haCl : Closed a := fun k => haSc k (hσBelAll k)
                  have haO : G2.handles.val val2 = .independent := usableBy_indep_eq haU
                  obtain ⟨⟨_, hm⟩, hhm, hcall⟩ := bind_eq_ok hcall
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  have hp3 := Inv.setUnfolded hp2.inv (hashmap_insert_mem_u32_list hhm)
                    (hp02.ext.lvls hlvls) hdi hkind hsafe hlen haR haCl haO hroot1 haEv
                  exact ⟨G2, hp02.trans hp3, di, value, hints, σ, a, hdi, hkind, hsafe, hlen,
                    hroot1, haR.mono hp3.ext, haCl, haO, haEv⟩
      | _ =>
        rw [hvk] at hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, EnginePost.refl hinv, trivial⟩

/-! ### 2. `unfold_body` -/

private def UnfoldBodyPost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (n : U32) (us : List Lvl) (args : List CVal) (vs : List nbe.V)
    (r : core.result.Result (Option nbe.V) nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok none => True
    | .Ok (some out) =>
      ∃ b, ReadsVal (EngineRd en') out b ∧
        ScopedBy (CVal.neutral (.const n us .Definition) args).Below b ∧
        UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
        Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
          (.step (.neutral (.const n us .Definition) args) b)

private theorem unfold_body_common {W G Δ} {fs : Proof.Core.Functions}
    {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hc : CoreContract W fs)
    (hinv : Inv W G Δ en)
    (hlvls : (EngineRd en).LvlsReads lvls us)
    (hspR : Reads (EngineRd en) .spine sp args)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hargsBel : ∀ a ∈ args, a.Below en.d.val)
    (hvsAllow : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hcall : (do
      let (r0, self1) ← Proof.Core.definition fs en n lvls
      match r0 with
      | core.result.Result.Ok val =>
        match val with
        | none => ok (r0, self1)
        | some h =>
          let (r1, self2) ← Proof.Core.apply_spine fs self1 h sp
          let r2 ← core.result.Result.map
            (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption nbe.V) r1 ()
          ok (r2, self2)
      | core.result.Result.Err _ => ok (r0, self1)) = ok (r, en')) :
    UnfoldBodyPost W G Δ en en' n us args vs r := by
  obtain ⟨⟨r0, self1⟩, hdef, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hdefPost⟩ := hc.definition hinv hlvls hdef
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hdefPost⟩
  | Ok opt =>
    cases opt with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
    | some h =>
      obtain ⟨d, value, hints, σ₀, hval, hd, hkind, hsafe, hlen, hroot, hhR, hhCl, hhO, hhEv⟩ := hdefPost
      obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
      have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
      subst vs0
      have hmapEq : vs.map G1.handles.val = vs.map G.handles.val :=
        List.map_congr_left (fun u hu => forall₂_valOrigin_eq hp1.ghost hfor u hu)
      obtain ⟨⟨r1, self2⟩, happ, hcall⟩ := bind_eq_ok hcall
      obtain ⟨r2, hr2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨G2, hp2, happPost⟩ := hc.apply_spine hp1.inv hhR
        (hspR.mono hp1.ext) (hspH.mono hp1.ext) (hhCl _)
        (fun a ha => hp1.sameD.symm ▸ hargsBel a ha)
        (by rw [hhO]; trivial)
        (fun u hu => by rw [forall₂_valOrigin_eq hp1.ghost hfor u hu]; exact hvsAllow u hu) happ
      have hp02 := hp1.trans hp2
      cases r1 with
      | Err e =>
        unfold core.result.Result.map at hr2
        cases Result.ok_injective hr2
        exact ⟨G2, hp02, happPost⟩
      | Ok out =>
        unfold core.result.Result.map
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr2
        simp only [bind_ok] at hr2
        cases Result.ok_injective hr2
        obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := happPost
        rw [hhO, LocalOrigin.join_independent_left, hmapEq] at hbU hbEv
        refine ⟨G2, hp02, b, hbR,
          fun k hk => hbSc k ⟨hhCl k, (CVal.Below.neutral_inv hk).2⟩, hbU, ?_⟩
        intro Δ' hL hO
        exact .stepDelta hd hkind hsafe hlen hroot
          (Evidence.mono_locals hp2.ghost.locals hhEv Δ' hL trivial)
          (hbEv Δ' hL hO)

theorem unfold_body_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnfoldBodySpec W (Proof.Core.unfold_body (Proof.Core.body fs)) := by
  rw [Proof.Core.unfold_body.eq_body]
  intro G Δ en en' n lvls sp us args vs r hinv hlvls hspR hspH hargsBel hvsAllow hcall
  core_opaque dsimp only [Proof.Core.unfold_body.body] at hcall
  exact unfold_body_common hc hinv hlvls hspR hspH hargsBel hvsAllow hcall

/-! ### 4. `increment_operand_loop` and `increment_operand` -/

#decompose Proof.Core.increment_operand_loop.body IncLoop.split
  letAt 2 (branch 0 (letAt 2 (branch 1 (letAt 0 (branch 0 (letAt 1 (branch 0 (letAt 2 (branch 0 (letAt 5 (full))))))))))) => IncLoop.push
  letAt 2 (branch 0 (letAt 2 (branch 1 (letAt 0 (branch 0 (letAt 1 (branch 0 (letAt 2 (full))))))))) => IncLoop.spine
  letAt 2 (branch 0 (letAt 2 (branch 1 (letAt 0 (full))))) => IncLoop.descend
  letAt 2 (branch 0 (full)) => IncLoop.neutral
  letAt 3 (branch 0 (full)) => IncLoop.found

#decompose IncLoop.found IncFound.split
  letAt 2 (branch 0 (letAt 1 (branch 0 (letAt 3 (branch 1 (afterLets (branch 0 (letAt 1 (branch 1 (full)))))))))) => IncLoop.popped
  letAt 2 (branch 0 (letAt 1 (branch 0 (letAt 3 (branch 1 (letAt 0 (full))))))) => IncLoop.finish
  letAt 2 (branch 0 (letAt 1 (branch 0 (letAt 1 (full))))) => IncLoop.stamp
  letAt 2 (branch 0 (letAt 0 (full))) => IncLoop.number
  letAt 2 (branch 0 (letAt 1 (branch 0 (full)))) => IncLoop.publish

/-- Loop arguments that continue `increment_operand_loop` at `en1` from the neutral `root1`, whose
pending chain `pending1` leads back to `origRoot`. -/
private def IncNext (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (add : U32) (one : nbe.V)
    (vOne : CVal) (origRoot : nbe.V) (aOrig : CVal) (en1 : nbe.Engine) (root1 cur1 : nbe.V)
    (pending1 : alloc.vec.Vec (nbe.V × nbe.V)) : Prop :=
  ∃ G1 aRoot1 aCur1,
    EnginePost W G Δ en en1 G1 ∧
    (∃ sl hd sp, en1.s.vals.val[root1.val]? = some sl ∧ sl.val = .Neutral hd sp) ∧
    ReadsVal (EngineRd en1) root1 aRoot1 ∧ aRoot1.Below en1.d.val ∧ (G1.handles.val root1).Allows Δ ∧
    ReadsVal (EngineRd en1) cur1 aCur1 ∧ aCur1.Below en1.d.val ∧ (G1.handles.val cur1).Allows Δ ∧
    ScopedBy aRoot1.Below aCur1 ∧ UsableBy (G1.handles.val root1) (G1.handles.val cur1) ∧
    Evidence W G1.locals (G1.handles.val root1) (.whnf aRoot1 aCur1) ∧
    PendingChain W G1 en1 add one vOne origRoot aOrig root1 aRoot1 pending1.val.reverse

/-- The result `r` of `increment_operand_loop` at `en'` under `G'`, as `IncrementOperandLoopSpec`
states it for a run started under `G`. -/
private def IncOut (W : World) (G G' : Ghost) (Δ : Ctx) (en' : nbe.Engine) (origRoot one : nbe.V)
    (aOrig : CVal) (r : core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) : Prop :=
  match r with
  | .Err f => FailureIn W G' Δ en' f
  | .Ok none => True
  | .Ok (some bu) =>
    Evidence W G'.locals ((G.handles.val origRoot).join (G.handles.val one)) (.asNat aOrig bu.val)

/-- Outcome of the pending-push probe: nothing pushed, or loop arguments in the unchanged engine. -/
private def IncPushed (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (add : U32) (one : nbe.V)
    (vOne : CVal) (origRoot : nbe.V) (aOrig : CVal) (i : U32) (e : env.Environment)
    (c : synthetic.Context)
    (s : Unit ⊕ (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool ×
      U32 × env.Environment × synthetic.Context)) : Prop :=
  s = .inl () ∨
  ∃ root1 cur1 pending1 sr1, s = .inr (en, root1, add, one, cur1, pending1, sr1, i, e, c) ∧
    IncNext W G Δ en add one vOne origRoot aOrig en root1 cur1 pending1

/-- Outcome of one scan step from `cur`: a weak head normal form `cur1` of the root, loop
arguments, or a failure. -/
private def IncScan (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (root : nbe.V) (aRoot : CVal)
    (add : U32) (one : nbe.V) (vOne : CVal) (origRoot : nbe.V) (aOrig : CVal) (i : U32)
    (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Engine × nbe.V ⊕
      ((nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context) ⊕
      (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine))) : Prop :=
  (∃ self1 cur1 G1 aCur1, s = .inl (self1, cur1) ∧
    EnginePost W G Δ en self1 G1 ∧
    ReadsVal (EngineRd self1) cur1 aCur1 ∧
    ScopedBy aRoot.Below aCur1 ∧
    UsableBy (G.handles.val root) (G1.handles.val cur1) ∧
    Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1)) ∨
  (∃ en1 root1 cur1 pending1 sr1,
    s = .inr (.inl (en1, root1, add, one, cur1, pending1, sr1, i, e, c)) ∧
    IncNext W G Δ en add one vOne origRoot aOrig en1 root1 cur1 pending1) ∨
  (∃ err self1 G1, s = .inr (.inr (.Err err, self1)) ∧
    EnginePost W G Δ en self1 G1 ∧ FailureIn W G1 Δ self1 err)

/-- Outcome of one loop body: a final result, or loop arguments. -/
private def IncDone (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (add : U32) (one : nbe.V)
    (vOne : CVal) (origRoot : nbe.V) (aOrig : CVal) (i : U32) (e : env.Environment)
    (c : synthetic.Context)
    (s : (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context)) : Prop :=
  (∃ r en', s = .inl (r, en') ∧
    ∃ G', EnginePost W G Δ en en' G' ∧ IncOut W G G' Δ en' origRoot one aOrig r) ∨
  (∃ en1 root1 cur1 pending1 sr1, s = .inr (en1, root1, add, one, cur1, pending1, sr1, i, e, c) ∧
    IncNext W G Δ en add one vOne origRoot aOrig en1 root1 cur1 pending1)

private theorem inc_push {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {root : nbe.V}
    {add : U32} {one cur a0 : nbe.V} {pending : alloc.vec.Vec (nbe.V × nbe.V)} {i : U32}
    {e : env.Environment} {c : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur vOne : CVal}
    {slot : nbe.Slot} {ls : nbe.List} {sp : U32} {vw2 : nbe.View} {argsSl : Slice nbe.V}
    {s : Unit ⊕ (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool ×
      U32 × env.Environment × synthetic.Context)}
    (hinv : Inv W G Δ en) (hOneR : ReadsVal (EngineRd en) one vOne)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot)
    (hCurR : ReadsVal (EngineRd en) cur aCur) (hCurBel : aCur.Below en.d.val)
    (hCurAllow : (G.handles.val cur).Allows Δ)
    (hScRC : ScopedBy aRoot.Below aCur) (hURC : UsableBy (G.handles.val root) (G.handles.val cur))
    (hWhnfRC : Evidence W G.locals (G.handles.val root) (.whnf aRoot aCur))
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hgetCur : en.s.vals.val[cur.val]? = some slot)
    (hslCurVal : slot.val = .Neutral (.Const add ls .Definition) sp)
    (hsvCur : (EngineRd en).slotVal cur = some (.Neutral (.Const add ls .Definition) sp))
    (hvw2 : en.view = ok vw2) (hi2 : vw2.spine_len sp = ok 2#u32)
    (hargsSl : vw2.args sp = ok argsSl)
    (ha0 : Slice.index_usize argsSl 0#usize = ok a0) (ha1 : Slice.index_usize argsSl 1#usize = ok one)
    (hs : IncLoop.push en root add one cur pending i e c a0 true = ok s) :
    IncPushed W G Δ en add one vOne origRoot aOrig i e c s := by
  unfold IncLoop.push at hs
  simp only [↓reduceIte, lift, bind_ok] at hs
  obtain ⟨vw4, hvw4, hs⟩ := bind_eq_ok hs
  obtain ⟨v3, hv3, hs⟩ := bind_eq_ok hs
  obtain ⟨b2, hb2, hs⟩ := bind_eq_ok hs
  cases b2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    cases Result.ok_injective hs
    exact Or.inl rfl
  | true =>
    simp only [↓reduceIte] at hs
    obtain ⟨pending1, hpush, hs⟩ := bind_eq_ok hs
    obtain ⟨s6, hs6, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨slA0, hgetA0, hslA0Val, _⟩ := view_val_spec hvw4 hv3
    have hA0Neu : ∃ hd0 sp0, slA0.val = .Neutral hd0 sp0 := by
      cases hv3c : v3 with
      | Neutral hd0 sp0 => exact ⟨hd0, sp0, hslA0Val.trans hv3c⟩
      | _ => rw [hv3c] at hb2; cases Result.ok_injective hb2
    obtain ⟨hd0, sp0, hslA0Neu⟩ := hA0Neu
    cases hCurR with
    | neutral hv hh hspR =>
      rw [hsvCur] at hv; cases hv
      cases hh with
      | const hlsR =>
        obtain ⟨vs, hspH, hfor⟩ := SpineHandles.of_reads hspR
        have hvsLen : vs.length = 2 := (view_spine_len_spec hvw2 hspH hi2).symm
        obtain ⟨x0, x1, hvsEq⟩ := list_len_two_elim hvsLen
        subst hvsEq
        have hslArgsEq : argsSl.val = [x0, x1] := view_args_spec hvw2 hspH hargsSl
        have hx0 : a0 = x0 := slice_index_0_2 hslArgsEq ha0
        have hx1 : x1 = one := (slice_index_1_2 hslArgsEq ha1).symm
        subst hx0; subst x1
        cases hfor with
        | cons hA0R hfor1 =>
          cases hfor1 with
          | cons hOneR' hfor2 =>
            cases hfor2 with
            | nil =>
              rename_i va0 vOne'
              have hvOneEq : vOne' = vOne := Reads.functional hOneR' hOneR
              subst vOne'
              have hA0Bel : va0.Below en.d.val :=
                (CVal.Below.neutral_inv hCurBel).2 va0 (by simp)
              have hA0Allow : (G.handles.val a0).Allows Δ :=
                (hinv.neuOrigin cur (.Const add ls .Definition) sp [a0, one]
                  hsvCur hspH).2 a0 (by simp) Δ hCurAllow
              have hRevEq : pending1.val.reverse = (root, cur) :: pending.val.reverse := by
                rw [vec_push_eq hpush, List.reverse_append]; rfl
              have hCurR' : ReadsVal (EngineRd en) cur
                  (.neutral (.const add _ .Definition) [va0, vOne]) :=
                .neutral hsvCur (.const hlsR) hspR
              have hChain' : PendingChain W G en add one vOne origRoot aOrig a0 va0
                  pending1.val.reverse := by
                rw [hRevEq]
                exact .cons hRootNeu hRootR ⟨slot, hgetCur, hslCurVal⟩
                  hlsR hspH hCurR' hURC hScRC hWhnfRC hChain
              exact Or.inr ⟨a0, a0, pending1, _, rfl, G, va0, va0, EnginePost.refl hinv,
                ⟨slA0, hd0, sp0, hgetA0, hslA0Neu⟩, hA0R, hA0Bel, hA0Allow,
                hA0R, hA0Bel, hA0Allow, fun _ hk => hk, fun _ h => h,
                fun _ _ _ => .whnfRefl, hChain'⟩
    | lam hv _ => rw [hsvCur] at hv; cases hv
    | pi hv _ => rw [hsvCur] at hv; cases hv
    | lamType hv _ _ => rw [hsvCur] at hv; cases hv
    | sort hv _ => rw [hsvCur] at hv; cases hv
    | nat hv => rw [hsvCur] at hv; cases hv
    | str hv => rw [hsvCur] at hv; cases hv
    | unused hv => rw [hsvCur] at hv; cases hv

private theorem inc_spine {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {root : nbe.V}
    {add : U32} {one cur : nbe.V} {pending : alloc.vec.Vec (nbe.V × nbe.V)} {i : U32}
    {e : env.Environment} {c : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur vOne : CVal}
    {slot : nbe.Slot} {ls : nbe.List} {sp i2 : U32} {vw2 : nbe.View}
    {s : Unit ⊕ (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool ×
      U32 × env.Environment × synthetic.Context)}
    (hinv : Inv W G Δ en) (hOneR : ReadsVal (EngineRd en) one vOne)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot)
    (hCurR : ReadsVal (EngineRd en) cur aCur) (hCurBel : aCur.Below en.d.val)
    (hCurAllow : (G.handles.val cur).Allows Δ)
    (hScRC : ScopedBy aRoot.Below aCur) (hURC : UsableBy (G.handles.val root) (G.handles.val cur))
    (hWhnfRC : Evidence W G.locals (G.handles.val root) (.whnf aRoot aCur))
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hgetCur : en.s.vals.val[cur.val]? = some slot)
    (hslCurVal : slot.val = .Neutral (.Const add ls .Definition) sp)
    (hsvCur : (EngineRd en).slotVal cur = some (.Neutral (.Const add ls .Definition) sp))
    (hvw2 : en.view = ok vw2) (hi2 : vw2.spine_len sp = ok i2)
    (hs : IncLoop.spine en root add one cur pending i e c sp i2 = ok s) :
    IncPushed W G Δ en add one vOne origRoot aOrig i e c s := by
  unfold IncLoop.spine at hs
  by_cases hlen2 : i2 = 2#u32
  · simp only [hlen2, hvw2, bind_ok, ↓reduceIte] at hs
    obtain ⟨argsSl, hargsSl, hs⟩ := bind_eq_ok hs
    obtain ⟨a0, ha0, hs⟩ := bind_eq_ok hs
    obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs
    obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
    obtain ⟨s5, hs5, hs⟩ := bind_eq_ok hs
    have h5 : IncPushed W G Δ en add one vOne origRoot aOrig i e c s5 := by
      cases b1 with
      | false =>
        unfold IncLoop.push at hs5
        simp only [Bool.false_eq_true, ↓reduceIte] at hs5
        cases Result.ok_injective hs5
        exact Or.inl rfl
      | true =>
        have ha1Eq : a1 = one := v_eq_true hb1
        subst a1
        exact inc_push hinv hOneR hRootNeu hRootR hCurR hCurBel hCurAllow hScRC hURC hWhnfRC hChain
          hgetCur hslCurVal hsvCur hvw2 (hlen2 ▸ hi2) hargsSl ha0 ha1 hs5
    rcases h5 with rfl | ⟨root1, cur1, pending1, sr1, rfl, hn⟩
    · cases Result.ok_injective hs
      exact Or.inl rfl
    · cases Result.ok_injective hs
      exact Or.inr ⟨root1, cur1, pending1, sr1, rfl, hn⟩
  · simp only [hlen2, ↓reduceIte] at hs
    cases Result.ok_injective hs
    exact Or.inl rfl

private theorem inc_descend {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {root : nbe.V}
    {add : U32} {one cur : nbe.V} {pending : alloc.vec.Vec (nbe.V × nbe.V)} {i : U32}
    {e : env.Environment} {c : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur vOne : CVal}
    {slot : nbe.Slot} {head : nbe.Head} {sp : U32}
    {s : Unit ⊕ (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool ×
      U32 × env.Environment × synthetic.Context)}
    (hinv : Inv W G Δ en) (hOneR : ReadsVal (EngineRd en) one vOne)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot)
    (hCurR : ReadsVal (EngineRd en) cur aCur) (hCurBel : aCur.Below en.d.val)
    (hCurAllow : (G.handles.val cur).Allows Δ)
    (hScRC : ScopedBy aRoot.Below aCur) (hURC : UsableBy (G.handles.val root) (G.handles.val cur))
    (hWhnfRC : Evidence W G.locals (G.handles.val root) (.whnf aRoot aCur))
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hgetCur : en.s.vals.val[cur.val]? = some slot)
    (hslCurVal : slot.val = .Neutral head sp)
    (hsvCur : (EngineRd en).slotVal cur = some (.Neutral head sp))
    (hs : IncLoop.descend en root add one cur pending i e c head sp slot = ok s) :
    IncPushed W G Δ en add one vOne origRoot aOrig i e c s := by
  unfold IncLoop.descend at hs
  by_cases hred : slot.red = nbe.NONE
  · simp only [hred, ↓reduceIte] at hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    obtain ⟨s3, hs3, hs⟩ := bind_eq_ok hs
    have h3 : IncPushed W G Δ en add one vOne origRoot aOrig i e c s3 := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs3
        cases Result.ok_injective hs3
        exact Or.inl rfl
      | true =>
        simp only [↓reduceIte] at hs3
        have hHeadAdd : ∃ ls, head = .Const add ls .Definition := by
          cases head with
          | Const n ls c0 =>
            cases c0 with
            | Definition =>
              dsimp only at hb
              split at hb
              · rename_i heqn; subst heqn; exact ⟨ls, rfl⟩
              · cases Result.ok_injective hb
            | _ => cases Result.ok_injective hb
          | _ => cases Result.ok_injective hb
        obtain ⟨ls, rfl⟩ := hHeadAdd
        obtain ⟨vw2, hvw2, hs3⟩ := bind_eq_ok hs3
        obtain ⟨i2, hi2, hs3⟩ := bind_eq_ok hs3
        obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
        rcases inc_spine hinv hOneR hRootNeu hRootR hCurR hCurBel hCurAllow hScRC hURC hWhnfRC hChain
            hgetCur hslCurVal hsvCur hvw2 hi2 hs4 with rfl | ⟨root1, cur1, pending1, sr1, rfl, hn⟩
        · cases Result.ok_injective hs3
          exact Or.inl rfl
        · cases Result.ok_injective hs3
          exact Or.inr ⟨root1, cur1, pending1, sr1, rfl, hn⟩
    rcases h3 with rfl | ⟨root1, cur1, pending1, sr1, rfl, hn⟩
    · cases Result.ok_injective hs
      exact Or.inl rfl
    · cases Result.ok_injective hs
      exact Or.inr ⟨root1, cur1, pending1, sr1, rfl, hn⟩
  · simp only [hred, ↓reduceIte] at hs
    cases Result.ok_injective hs
    exact Or.inl rfl

private theorem inc_neutral {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {root : nbe.V} {add : U32} {one cur : nbe.V}
    {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool} {i : U32} {e : env.Environment}
    {c : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur vOne : CVal} {slCur : nbe.Slot}
    {head : nbe.Head} {sp : U32}
    {s : nbe.Engine × nbe.V ⊕
      ((nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context) ⊕
      (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine))}
    (hinv : Inv W G Δ en) (hOneR : ReadsVal (EngineRd en) one vOne)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot) (hRootBel : aRoot.Below en.d.val)
    (hRootAllow : (G.handles.val root).Allows Δ)
    (hCurR : ReadsVal (EngineRd en) cur aCur) (hCurBel : aCur.Below en.d.val)
    (hCurAllow : (G.handles.val cur).Allows Δ)
    (hScRC : ScopedBy aRoot.Below aCur) (hURC : UsableBy (G.handles.val root) (G.handles.val cur))
    (hWhnfRC : Evidence W G.locals (G.handles.val root) (.whnf aRoot aCur))
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hgetCur : en.s.vals.val[cur.val]? = some slCur)
    (hslCurVal : slCur.val = .Neutral head sp)
    (hsvCur : (EngineRd en).slotVal cur = some (.Neutral head sp))
    (hs : IncLoop.neutral fs en root add one cur pending stamp_root i e c head sp = ok s) :
    IncScan W G Δ en root aRoot add one vOne origRoot aOrig i e c s := by
  unfold IncLoop.neutral at hs
  simp only [lift, bind_ok] at hs
  obtain ⟨slot, hslot, hs⟩ := bind_eq_ok hs
  have hslotEq : slot = slCur := by
    have hg := vec_index_usize_eq hslot
    rw [cast_u32_usize_val, hgetCur] at hg
    exact (Option.some.inj hg).symm
  subst hslotEq
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  by_cases hwh : (slot.whnf_or_domain != nbe.NONE) = true
  · simp only [hwh, ↓reduceIte] at hs1
    cases Result.ok_injective hs1
    cases Result.ok_injective hs
    have hne : slot.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hwh
    have hmemoEq : slot.whnfMemo = slot.whnf_or_domain := by
      simp [nbe.Slot.whnfMemo, hslCurVal]
    obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ :=
      hinv.cache.whnf cur slot hgetCur (hmemoEq.symm ▸ hne)
    rw [hmemoEq] at hb0 hu0
    have haEq : a0 = aCur := Reads.functional ha0 hCurR
    subst haEq
    have hevCom : Evidence W G.locals (G.handles.val root) (.whnf aRoot b0) :=
      hWhnfRC.whnf_trans (fun Δ' hL hO => hev0 Δ' hL (hURC Δ' hO))
    exact Or.inl ⟨en, slot.whnf_or_domain, G, b0, rfl, EnginePost.refl hinv, hb0,
      fun k hk => hsc0 k (hScRC k hk), hu0.trans hURC, hevCom⟩
  · simp only [hwh, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    rcases inc_descend hinv hOneR hRootNeu hRootR hCurR hCurBel hCurAllow hScRC hURC hWhnfRC hChain
        hgetCur hslCurVal hsvCur hs2 with rfl | ⟨root1, cur1, pending1, sr1, rfl, hn⟩
    · obtain ⟨⟨r0, self1⟩, hstep, hs1⟩ := bind_eq_ok hs1
      obtain ⟨G1, hp1, hstepPost⟩ := hc.step hinv hCurR hCurBel hCurAllow hstep
      cases r0 with
      | Err err =>
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        exact Or.inr (Or.inr ⟨err, self1, G1, rfl, hp1, hstepPost⟩)
      | Ok opt =>
        cases opt with
        | none =>
          cases Result.ok_injective hs1
          cases Result.ok_injective hs
          exact Or.inl ⟨self1, cur, G1, aCur, rfl, hp1, hCurR.mono hp1.ext, hScRC,
            by rw [hp1.ghost.valOrigin hCurR]; exact hURC,
            Evidence.mono_locals hp1.ghost.locals hWhnfRC⟩
        | some next =>
          cases Result.ok_injective hs1
          cases Result.ok_injective hs
          obtain ⟨aNext, hNextR, hNextSc, hNextU, hNextEv⟩ := hstepPost
          have hRootO1 : G1.handles.val root = G.handles.val root := hp1.ghost.valOrigin hRootR
          have hWhnfRN : Evidence W G1.locals (G1.handles.val root) (.whnf aRoot aNext) := by
            rw [hRootO1]
            exact (Evidence.mono_locals hp1.ghost.locals hWhnfRC).whnf_trans
              (fun Δ' hL hO => .whnfStep (hNextEv Δ' hL (hURC Δ' hO)) .whnfRefl)
          have hNextAllow : (G1.handles.val next).Allows Δ := hNextU Δ hCurAllow
          have hRootNeu1 : ∃ sl hd sp, self1.s.vals.val[root.val]? = some sl ∧
              sl.val = .Neutral hd sp := by
            obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hRootNeu
            obtain ⟨sl1, hg1, hv1'⟩ := neutral_slot_of_val
              (hp1.ext.vals root (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0]))
            exact ⟨sl1, hd0, sp0, hg1, hv1'⟩
          exact Or.inr (Or.inl ⟨self1, root, next, pending, stamp_root, rfl, G1, aRoot, aNext, hp1,
            hRootNeu1, hRootR.mono hp1.ext, hp1.sameD.symm ▸ hRootBel, hRootO1 ▸ hRootAllow,
            hNextR, hNextSc _ (hp1.sameD.symm ▸ hCurBel), hNextAllow,
            fun k hk => hNextSc k (hScRC k hk),
            hRootO1 ▸ (hNextU.trans hURC), hWhnfRN, hChain.mono hp1.ext hp1.ghost⟩)
    · cases Result.ok_injective hs1
      cases Result.ok_injective hs
      exact Or.inr (Or.inl ⟨en, root1, cur1, pending1, sr1, rfl, hn⟩)

private theorem inc_loop_next {W : World}
    {f : nbe.Engine → nbe.V → U32 → nbe.V → nbe.V → alloc.vec.Vec (nbe.V × nbe.V) → Bool → U32 →
      env.Environment → synthetic.Context →
      Result ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine)}
    (hf : IncrementOperandLoopSpec W f)
    {G : Ghost} {Δ : Ctx} {en en' en1 : nbe.Engine} {root1 : nbe.V} {add : U32} {one cur1 : nbe.V}
    {pending1 : alloc.vec.Vec (nbe.V × nbe.V)} {sr1 : Bool} {i : U32} {e : env.Environment}
    {c : synthetic.Context} {origRoot : nbe.V} {aOrig vOne : CVal}
    {r : core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail}
    (hClsAdd : W.ClassIs add .Definition) (hOpAdd : W.natOp add = some .Add)
    (hAuthAdd : W.authorized add)
    (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ)
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hOrigBel : aOrig.Below en.d.val)
    (hOrigAllow : (G.handles.val origRoot).Allows Δ)
    (hn : IncNext W G Δ en add one vOne origRoot aOrig en1 root1 cur1 pending1)
    (hcall : f en1 root1 add one cur1 pending1 sr1 i e c = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ IncOut W G G' Δ en' origRoot one aOrig r := by
  obtain ⟨G1, aRoot1, aCur1, hp01, hRootNeu1, hRoot1R, hRoot1Bel, hRoot1Allow,
    hCur1R, hCur1Bel, hCur1Allow, hSc1, hU1, hWhnf1, hChain1⟩ := hn
  have hOneO1 : G1.handles.val one = G.handles.val one := hp01.ghost.valOrigin hOneR
  have hOrigO1 : G1.handles.val origRoot = G.handles.val origRoot := hp01.ghost.valOrigin hOrigR
  obtain ⟨G2, hp12, hRec⟩ := hf hp01.inv hClsAdd hOpAdd hAuthAdd
    (hOneR.mono hp01.ext) (hp01.sameD.symm ▸ hOneBel) (hOneO1 ▸ hOneAllow)
    (hOrigR.mono hp01.ext) (hp01.sameD.symm ▸ hOrigBel) (hOrigO1 ▸ hOrigAllow)
    hRootNeu1 hRoot1R hRoot1Bel hRoot1Allow hCur1R hCur1Bel hCur1Allow hSc1 hU1 hWhnf1 hChain1 hcall
  refine ⟨G2, hp01.trans hp12, ?_⟩
  cases r with
  | Err _ => exact hRec
  | Ok opt =>
    cases opt with
    | none => exact trivial
    | some bu => rw [hOrigO1, hOneO1] at hRec; exact hRec

private theorem inc_stamp {W : World} {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine}
    {root cur1 : nbe.V} {stamp_root : Bool} {aRoot aCur1 : CVal} {s2 : nbe.Store}
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot)
    (hp01 : EnginePost W G Δ en self1 G1) (hCur1R : ReadsVal (EngineRd self1) cur1 aCur1)
    (hScRC1 : ScopedBy aRoot.Below aCur1)
    (hURC1 : UsableBy (G.handles.val root) (G1.handles.val cur1))
    (hWhnfRC1 : Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1))
    (hs2 : IncLoop.stamp root stamp_root cur1 self1 = ok s2) :
    EnginePost W G1 Δ self1 { self1 with s := s2 } G1 := by
  unfold IncLoop.stamp at hs2
  cases stamp_root with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs2
    cases Result.ok_injective hs2
    exact EnginePost.refl hp01.inv
  | true =>
    simp only [↓reduceIte] at hs2
    simp only [lift, bind_ok] at hs2
    obtain ⟨⟨s3, back⟩, hidx, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2
    obtain ⟨hgetR1, rfl⟩ := vec_index_mut_u32_ok hidx
    obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hRootNeu
    have hsvR1 := hp01.ext.vals root (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0])
    have hsl3Val : s3.val = .Neutral hd0 sp0 := by
      simp only [Rd.slotVal, hgetR1, Option.map_some, Option.some.injEq] at hsvR1
      exact hsvR1
    have hRootO1 : G1.handles.val root = G.handles.val root := hp01.ghost.valOrigin hRootR
    exact Inv.setWhnf hp01.inv hgetR1 hsl3Val (hRootR.mono hp01.ext) hCur1R hScRC1
      (hRootO1 ▸ hURC1) (hRootO1 ▸ hWhnfRC1)

private theorem inc_finish {W : World} {G G1 G2 : Ghost} {Δ : Ctx} {en self1 self2 self3 : nbe.Engine}
    {root : nbe.V} {add : U32} {one cur1 : nbe.V} {pending pending' : alloc.vec.Vec (nbe.V × nbe.V)}
    {origRoot : nbe.V} {aOrig aRoot aCur1 vOne : CVal} {number byN bu : num_bigint.biguint.BigUint}
    (hClsAdd : W.ClassIs add .Definition) (hOpAdd : W.natOp add = some .Add)
    (hAuthAdd : W.authorized add)
    (hOneR : ReadsVal (EngineRd en) one vOne)
    (hOneNat : Evidence W G2.locals (G2.handles.val one) (.asNat vOne byN.val))
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hRootR : ReadsVal (EngineRd en) root aRoot)
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hp03 : EnginePost W G Δ en self2 G2) (hp13 : EnginePost W G1 Δ self1 self2 G2)
    (hURC1 : UsableBy (G.handles.val root) (G1.handles.val cur1))
    (hWhnfRC1 : Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1))
    (hnatSome : Evidence W G2.locals (G1.handles.val cur1) (.asNat aCur1 number.val))
    (hfin : self2.finish_increment_pending number byN pending = ok (bu, self3, pending')) :
    ∃ G3, EnginePost W G Δ en self3 G3 ∧
      IncOut W G G3 Δ self3 origRoot one aOrig (.Ok (some bu)) := by
  have hRootO3 : G2.handles.val root = G.handles.val root := hp03.ghost.valOrigin hRootR
  have hRootNat : Evidence W G2.locals (G2.handles.val root) (.asNat aRoot number.val) := by
    rw [hRootO3]
    exact (Evidence.mono_locals hp13.ghost.locals hWhnfRC1).asNat_of_whnf
      (fun Δ' hL hO => hnatSome Δ' hL (hURC1 Δ' hO))
  have hOrigO3 : G2.handles.val origRoot = G.handles.val origRoot := hp03.ghost.valOrigin hOrigR
  obtain ⟨G3, hp34, hFinEv⟩ := finish_increment_pending_spec hClsAdd hOpAdd hAuthAdd
    hp03.inv (hOneR.mono hp03.ext) hOneNat
    (hRootR.mono hp03.ext) hRootNat (hChain.mono hp03.ext hp03.ghost) hfin
  have hOut : Evidence W G3.locals ((G.handles.val origRoot).join (G.handles.val one))
      (.asNat aOrig bu.val) := fun Δ' hL hO => hFinEv Δ' hL (by
    rw [hOrigO3]
    exact origin_join_refines_left _ _ Δ' hO)
  exact ⟨G3, hp03.trans hp34, hOut⟩

/-- After `unfold_body` reduced the pending application, its slot records the reduct and the loop
continues at the operand. -/
private theorem inc_after_unfold {W : World} {G G2 G3 : Ghost} {Δ : Ctx}
    {en self2 self3 : nbe.Engine} {root : nbe.V} {add : U32} {one operand application : nbe.V}
    {pending1 : alloc.vec.Vec (nbe.V × nbe.V)} {rest : List (nbe.V × nbe.V)}
    {origRoot : nbe.V} {aOrig aRoot aOp vOne : CVal} {ls : nbe.List} {sp : U32} {us : List Lvl}
    {slApp s4 : nbe.Slot} {val1 : Option nbe.V} {i1 : nbe.V}
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hOrigBel : aOrig.Below en.d.val)
    (hOrigAllow : (G.handles.val origRoot).Allows Δ)
    (hp03 : EnginePost W G Δ en self2 G2)
    (hOpNeu : ∃ sl hdOp spOp, self2.s.vals.val[operand.val]? = some sl ∧
      sl.val = .Neutral hdOp spOp)
    (hOpR : ReadsVal (EngineRd self2) operand aOp)
    (hgetApp : self2.s.vals.val[application.val]? = some slApp)
    (hslApp : slApp.val = .Neutral (.Const add ls .Definition) sp)
    (hsp : SpineHandles (EngineRd self2) sp [root, one])
    (hAppR : ReadsVal (EngineRd self2) application
      (.neutral (.const add us .Definition) [aRoot, vOne]))
    (huOpApp : UsableBy (G2.handles.val operand) (G2.handles.val application))
    (hscOpApp : ScopedBy aOp.Below (.neutral (.const add us .Definition) [aRoot, vOne]))
    (hevOpApp : Evidence W G2.locals (G2.handles.val operand)
      (.whnf aOp (.neutral (.const add us .Definition) [aRoot, vOne])))
    (hRest : PendingChain W G2 self2 add one vOne origRoot aOrig operand aOp rest)
    (hp1Rev : pending1.val.reverse = rest)
    (hp34 : EnginePost W G2 Δ self2 self3 G3)
    (hunfSome : ∀ v4, val1 = some v4 → ∃ b, ReadsVal (EngineRd self3) v4 b ∧
      ScopedBy (CVal.neutral (.const add us .Definition) [aRoot, vOne]).Below b ∧
      UsableBy (LocalOrigin.joinList ([root, one].map G2.handles.val)) (G3.handles.val v4) ∧
      Evidence W G3.locals (LocalOrigin.joinList ([root, one].map G2.handles.val))
        (.step (.neutral (.const add us .Definition) [aRoot, vOne]) b))
    (hi1 : val1 = none → i1 = STUCK_VAL) (hi1' : ∀ v4, val1 = some v4 → i1 = v4)
    (hgetApp4 : self3.s.vals.val[application.val]? = some s4) :
    IncNext W G Δ en add one vOne origRoot aOrig
      { self3 with s := { self3.s with
        vals := self3.s.vals.set (UScalar.cast .Usize application) { s4 with red := i1 } } }
      operand (core.option.Option.unwrap_or val1 application) pending1 := by
  have hOrigUsOp : UsableBy (G2.handles.val origRoot) (G2.handles.val operand) :=
    pendingChain_origRoot_usable hp03.inv hRest
  have hOrigO3 : G2.handles.val origRoot = G.handles.val origRoot := hp03.ghost.valOrigin hOrigR
  have hOpAllow : (G2.handles.val operand).Allows Δ := hOrigUsOp Δ (hOrigO3 ▸ hOrigAllow)
  have hAppAllow : (G2.handles.val application).Allows Δ := huOpApp Δ hOpAllow
  have hp04 := hp03.trans hp34
  have hOpBel : aOp.Below self3.d.val :=
    hp04.sameD.symm ▸ pendingChain_below hRest (hp03.sameD.symm ▸ hOrigBel)
  have hOpO4 : G3.handles.val operand = G2.handles.val operand := hp34.ghost.valOrigin hOpR
  have hAppO4 : G3.handles.val application = G2.handles.val application :=
    hp34.ghost.valOrigin hAppR
  have hOpNeu4 : ∃ sl hd sp', self3.s.vals.val[operand.val]? = some sl ∧
      sl.val = .Neutral hd sp' := by
    obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hOpNeu
    obtain ⟨sl1, hg1, hv1'⟩ := neutral_slot_of_val
      (hp34.ext.vals operand (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0]))
    exact ⟨sl1, hd0, sp0, hg1, hv1'⟩
  -- Set `vals[application].red := i1` via `Inv.setRed`
  let enNext : nbe.Engine := { self3 with s := { self3.s with
    vals := self3.s.vals.set (UScalar.cast .Usize application) { s4 with red := i1 } } }
  have hStepCase : EnginePost W G3 Δ self3 enNext G3 ∧
      ∃ aCur3, ReadsVal (EngineRd enNext) (core.option.Option.unwrap_or val1 application) aCur3 ∧
        aCur3.Below enNext.d.val ∧
        (G3.handles.val (core.option.Option.unwrap_or val1 application)).Allows Δ ∧
        ScopedBy aOp.Below aCur3 ∧
        UsableBy (G3.handles.val operand)
          (G3.handles.val (core.option.Option.unwrap_or val1 application)) ∧
        Evidence W G3.locals (G3.handles.val operand) (.whnf aOp aCur3) := by
    cases val1 with
    | none =>
      have hi1Eq : i1 = STUCK_VAL := hi1 rfl
      subst i1
      have hp45 : EnginePost W G3 Δ self3 enNext G3 :=
        Inv.setRed hp34.inv hgetApp4 (fun _ hneSt => absurd rfl hneSt)
      exact ⟨hp45, .neutral (.const add us .Definition) [aRoot, vOne],
        (hAppR.mono hp34.ext).mono hp45.ext, hscOpApp _ hOpBel,
        hAppO4 ▸ hAppAllow, hscOpApp, hOpO4 ▸ hAppO4 ▸ huOpApp,
        hOpO4 ▸ Evidence.mono_locals hp34.ghost.locals hevOpApp⟩
    | some v4 =>
      have hi1Eq : i1 = v4 := hi1' v4 rfl
      subst i1
      obtain ⟨b4, hb4R, hb4Sc, hb4U, hb4Ev⟩ := hunfSome v4 rfl
      have hsvApp2 : (EngineRd self2).slotVal application =
          some (.Neutral (.Const add ls .Definition) sp) := by
        simp [Rd.slotVal, hgetApp, hslApp]
      have hAppUsParts : ∀ u ∈ [root, one],
          UsableBy (G2.handles.val application) (G2.handles.val u) :=
        (hp03.inv.neuOrigin application (.Const add ls .Definition) sp [root, one]
          hsvApp2 hsp).2
      have hJoinRefApp : (LocalOrigin.joinList ([root, one].map G2.handles.val)).Refines
          (G2.handles.val application) :=
        origin_joinList_refines_of_parts (fun o ho => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
          exact hAppUsParts u hu)
      have hb4UApp : UsableBy (G3.handles.val application) (G3.handles.val v4) :=
        hAppO4 ▸ hb4U.trans hJoinRefApp
      have hb4EvApp : Evidence W G3.locals (G3.handles.val application)
          (.step (.neutral (.const add us .Definition) [aRoot, vOne]) b4) := by
        rw [hAppO4]
        exact fun Δ' hL hO => hb4Ev Δ' hL (hJoinRefApp Δ' hO)
      have hp45 : EnginePost W G3 Δ self3 enNext G3 :=
        Inv.setRed hp34.inv hgetApp4 (fun _ _ =>
          ⟨.neutral (.const add us .Definition) [aRoot, vOne], b4,
            hAppR.mono hp34.ext, hb4R, hb4Sc, hb4UApp, hb4EvApp⟩)
      have hb4UOp : UsableBy (G3.handles.val operand) (G3.handles.val v4) :=
        hb4UApp.trans (hOpO4 ▸ hAppO4 ▸ huOpApp)
      have hWhnfOpB4 : Evidence W G3.locals (G3.handles.val operand) (.whnf aOp b4) := by
        have h1 : Evidence W G3.locals (G3.handles.val operand)
            (.whnf aOp (.neutral (.const add us .Definition) [aRoot, vOne])) :=
          hOpO4 ▸ Evidence.mono_locals hp34.ghost.locals hevOpApp
        exact h1.whnf_trans (fun Δ' hL hO =>
          .whnfStep (hb4EvApp Δ' hL ((hOpO4 ▸ hAppO4 ▸ huOpApp) Δ' hO)) .whnfRefl)
      exact ⟨hp45, b4, hb4R.mono hp45.ext, hb4Sc _ (hscOpApp _ hOpBel),
        hb4UOp Δ (hOpO4 ▸ hOpAllow), fun k hk => hb4Sc k (hscOpApp k hk),
        hb4UOp, hWhnfOpB4⟩
  obtain ⟨hp45, aCur3, hCur3R, hCur3Bel, hCur3Allow, hScOp3, hUOp3, hWhnfOp3⟩ := hStepCase
  have hOpNeu5 : ∃ sl hd sp', enNext.s.vals.val[operand.val]? = some sl ∧
      sl.val = .Neutral hd sp' := by
    obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hOpNeu4
    obtain ⟨sl1, hg1, hv1'⟩ := neutral_slot_of_val
      (hp45.ext.vals operand (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0]))
    exact ⟨sl1, hd0, sp0, hg1, hv1'⟩
  have hRest5 : PendingChain W G3 enNext add one vOne origRoot aOrig operand aOp
      pending1.val.reverse :=
    hp1Rev ▸ hRest.mono (hp34.trans hp45).ext (hp34.trans hp45).ghost
  exact ⟨G3, aOp, aCur3, hp04.trans hp45, hOpNeu5, (hOpR.mono hp34.ext).mono hp45.ext, hOpBel,
    hOpO4 ▸ hOpAllow, hCur3R, hCur3Bel, hCur3Allow, hScOp3, hUOp3, hWhnfOp3, hRest5⟩

/-- The facts the pending chain records for the pending application popped next. -/
private theorem inc_pop_prep {W : World} {G G2 : Ghost} {Δ : Ctx} {en self2 : nbe.Engine}
    {root : nbe.V} {add : U32} {one operand application : nbe.V}
    {pending : alloc.vec.Vec (nbe.V × nbe.V)} {rest : List (nbe.V × nbe.V)}
    {origRoot : nbe.V} {aOrig aRoot vOne : CVal}
    (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ)
    (hRootR : ReadsVal (EngineRd en) root aRoot) (hRootBel : aRoot.Below en.d.val)
    (hRootAllow : (G.handles.val root).Allows Δ)
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hp03 : EnginePost W G Δ en self2 G2)
    (hrev : pending.val.reverse = (operand, application) :: rest) :
    ∃ aOp ls sp us slApp,
      (∃ sl hdOp spOp, self2.s.vals.val[operand.val]? = some sl ∧ sl.val = .Neutral hdOp spOp) ∧
      ReadsVal (EngineRd self2) operand aOp ∧
      self2.s.vals.val[application.val]? = some slApp ∧
      slApp.val = .Neutral (.Const add ls .Definition) sp ∧
      (EngineRd self2).LvlsReads ls us ∧
      SpineHandles (EngineRd self2) sp [root, one] ∧
      ReadsVal (EngineRd self2) application (.neutral (.const add us .Definition) [aRoot, vOne]) ∧
      UsableBy (G2.handles.val operand) (G2.handles.val application) ∧
      ScopedBy aOp.Below (.neutral (.const add us .Definition) [aRoot, vOne]) ∧
      Evidence W G2.locals (G2.handles.val operand)
        (.whnf aOp (.neutral (.const add us .Definition) [aRoot, vOne])) ∧
      PendingChain W G2 self2 add one vOne origRoot aOrig operand aOp rest ∧
      (EngineRd self2).slotVal application = some (.Neutral (.Const add ls .Definition) sp) ∧
      Reads (EngineRd self2) .spine sp [aRoot, vOne] ∧
      (∀ u ∈ [root, one], (G2.handles.val u).Allows Δ) ∧
      (∀ a ∈ [aRoot, vOne], a.Below self2.d.val) := by
  have hChain3 := hChain.mono hp03.ext hp03.ghost
  rw [hrev] at hChain3
  cases hChain3 with
  | @cons _ _ _ aOp _ ls sp us _ hOpNeu hOpR hAppNeu hls hsp hAppR huOpApp hscOpApp hevOpApp hRest =>
    obtain ⟨slApp, hgetApp, hslApp⟩ := hAppNeu
    have hsvApp : (EngineRd self2).slotVal application =
        some (.Neutral (.Const add ls .Definition) sp) := by
      simp [Rd.slotVal, hgetApp, hslApp]
    have hSpR : Reads (EngineRd self2) .spine sp [aRoot, vOne] := by
      cases hAppR with
      | neutral hv0 _ hsp0 => rw [hv0] at hsvApp; cases hsvApp; exact hsp0
    have hSpAllow : ∀ u ∈ [root, one], (G2.handles.val u).Allows Δ := fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hp03.ghost.valOrigin hRootR ▸ hRootAllow
      · exact hp03.ghost.valOrigin hOneR ▸ hOneAllow
    have hSpBel : ∀ a ∈ [aRoot, vOne], a.Below self2.d.val := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hp03.sameD.symm ▸ hRootBel
      · exact hp03.sameD.symm ▸ hOneBel
    exact ⟨aOp, ls, sp, us, slApp, hOpNeu, hOpR, hgetApp, hslApp, hls, hsp, hAppR, huOpApp,
      hscOpApp, hevOpApp, hRest, hsvApp, hSpR, hSpAllow, hSpBel⟩

private theorem inc_popped {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G G2 : Ghost} {Δ : Ctx} {en self2 self0 : nbe.Engine} {s0 : nbe.Store} {root : nbe.V} {add : U32}
    {one operand application : nbe.V} {pending1 : alloc.vec.Vec (nbe.V × nbe.V)}
    {rest : List (nbe.V × nbe.V)} {i : U32} {e : env.Environment} {c : synthetic.Context}
    {origRoot : nbe.V} {aOrig aRoot aOp vOne : CVal} {ls : nbe.List} {sp : U32} {us : List Lvl}
    {slApp : nbe.Slot}
    {s3 : (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context)}
    (hself2 : self2 = { self0 with s := s0 })
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hOrigBel : aOrig.Below en.d.val)
    (hOrigAllow : (G.handles.val origRoot).Allows Δ)
    (hp03 : EnginePost W G Δ en self2 G2)
    (hOpNeu : ∃ sl hdOp spOp, self2.s.vals.val[operand.val]? = some sl ∧
      sl.val = .Neutral hdOp spOp)
    (hOpR : ReadsVal (EngineRd self2) operand aOp)
    (hgetApp : self2.s.vals.val[application.val]? = some slApp)
    (hslApp : slApp.val = .Neutral (.Const add ls .Definition) sp)
    (hls : (EngineRd self2).LvlsReads ls us)
    (hsp : SpineHandles (EngineRd self2) sp [root, one])
    (hAppR : ReadsVal (EngineRd self2) application
      (.neutral (.const add us .Definition) [aRoot, vOne]))
    (huOpApp : UsableBy (G2.handles.val operand) (G2.handles.val application))
    (hscOpApp : ScopedBy aOp.Below (.neutral (.const add us .Definition) [aRoot, vOne]))
    (hevOpApp : Evidence W G2.locals (G2.handles.val operand)
      (.whnf aOp (.neutral (.const add us .Definition) [aRoot, vOne])))
    (hRest : PendingChain W G2 self2 add one vOne origRoot aOrig operand aOp rest)
    (hsvApp : (EngineRd self2).slotVal application = some (.Neutral (.Const add ls .Definition) sp))
    (hSpR : Reads (EngineRd self2) .spine sp [aRoot, vOne])
    (hSpAllow : ∀ u ∈ [root, one], (G2.handles.val u).Allows Δ)
    (hSpBel : ∀ a ∈ [aRoot, vOne], a.Below self2.d.val)
    (hp1Rev : pending1.val.reverse = rest)
    (hs3 : IncLoop.popped fs add one i e c self0 s0 pending1 (operand, application) = ok s3) :
    IncDone W G Δ en add one vOne origRoot aOrig i e c s3 := by
  subst hself2
  unfold IncLoop.popped at hs3
  obtain ⟨vw2, hvw2, hs3⟩ := bind_eq_ok hs3
  obtain ⟨v3, hv3, hs3⟩ := bind_eq_ok hs3
  obtain ⟨_, _, _, hsv3⟩ := view_val_spec hvw2 hv3
  have hv3Eq : v3 = .Neutral (.Const add ls .Definition) sp := by
    rw [hsv3] at hsvApp; exact Option.some.inj hsvApp
  subst hv3Eq
  obtain ⟨⟨r1, self3⟩, hunf, hs3⟩ := bind_eq_ok hs3
  obtain ⟨G3, hp34, hunfPost⟩ := hc.unfold_body hp03.inv hls hSpR hsp hSpBel hSpAllow hunf
  cases r1 with
  | Err err =>
    cases Result.ok_injective hs3
    exact Or.inl ⟨_, _, rfl, G3, hp03.trans hp34, hunfPost⟩
  | Ok val1 =>
    obtain ⟨i1, hi1, hs3⟩ := bind_eq_ok hs3
    simp only [lift, bind_ok] at hs3
    obtain ⟨⟨s4, back4⟩, hidx4, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3
    obtain ⟨hgetApp4, rfl⟩ := vec_index_mut_u32_ok hidx4
    exact Or.inr ⟨_, operand, _, pending1, true, rfl,
      inc_after_unfold hOrigR hOrigBel hOrigAllow hp03 hOpNeu hOpR hgetApp hslApp hsp hAppR
        huOpApp hscOpApp hevOpApp hRest hp1Rev hp34 (fun _ h => by subst h; exact hunfPost)
        (fun h => by subst h; rw [nbe_stuck_eq] at hi1; exact (Result.ok_injective hi1).symm)
        (fun _ h => by subst h; exact (Result.ok_injective hi1).symm) hgetApp4⟩

/-- Outcome of the numeral tail before publishing: the numeral `val` itself with the right
operand's numeral when one is needed, or a failure. -/
private def IncNumber (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (one : nbe.V) (vOne : CVal)
    (val : Option num_bigint.biguint.BigUint)
    (s : (nbe.Engine × Option num_bigint.biguint.BigUint × Option num_bigint.biguint.BigUint) ⊕
      (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine)) : Prop :=
  (∃ en3 G3 inc, s = .inl (en3, val, inc) ∧ EnginePost W G Δ en en3 G3 ∧
    ∀ b, inc = some b → Evidence W G3.locals (G.handles.val one) (.asNat vOne b.val)) ∨
  (∃ f en3 G3, s = .inr (.Err f, en3) ∧ EnginePost W G Δ en en3 G3 ∧ FailureIn W G3 Δ en3 f)

private theorem inc_number {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {one : nbe.V} {vOne : CVal}
    {pending : alloc.vec.Vec (nbe.V × nbe.V)} {val : Option num_bigint.biguint.BigUint}
    {s : (nbe.Engine × Option num_bigint.biguint.BigUint × Option num_bigint.biguint.BigUint) ⊕
      (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine)}
    (hinv : Inv W G Δ en) (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ) (hNatRes : NatReservedOK W)
    (hs : IncLoop.number fs one pending en val = ok s) :
    IncNumber W G Δ en one vOne val s := by
  unfold IncLoop.number at hs
  cases val with
  | none =>
    cases Result.ok_injective hs
    exact Or.inl ⟨en, G, none, rfl, EnginePost.refl hinv, fun _ h => by cases h⟩
  | some n =>
    obtain ⟨b, -, hs⟩ := bind_eq_ok hs
    cases b with
    | true =>
      cases Result.ok_injective hs
      exact Or.inl ⟨en, G, none, rfl, EnginePost.refl hinv, fun _ h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨⟨r1, self3⟩, has, hs⟩ := bind_eq_ok hs
      obtain ⟨G3, hp3, hpost⟩ := hc.as_nat hinv hOneR hOneBel hOneAllow has
      obtain ⟨s4, hs4, hs⟩ := bind_eq_ok hs
      cases r1 with
      | Err f =>
        cases Result.ok_injective hs4
        cases Result.ok_injective hs
        exact Or.inr ⟨f, self3, G3, rfl, hp3, hpost⟩
      | Ok val1 =>
        obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
        cases val1 with
        | none =>
          cases Result.ok_injective hs5
          cases Result.ok_injective hs4
          cases Result.ok_injective hs
          exact Or.inl ⟨self3, G3, none, rfl, hp3, fun _ h => by cases h⟩
        | some b1 =>
          iterate 7 obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
          split at hs5
          · obtain ⟨⟨f, self4⟩, hov, hs5⟩ := bind_eq_ok hs5
            cases Result.ok_injective hs5
            cases Result.ok_injective hs4
            cases Result.ok_injective hs
            obtain ⟨hpov, hfov⟩ := oversized_nat_post hp3.inv hov
            exact Or.inr ⟨f, self4, G3, rfl, hp3.trans hpov, hfov⟩
          · cases Result.ok_injective hs5
            cases Result.ok_injective hs4
            cases Result.ok_injective hs
            exact Or.inl ⟨self3, G3, some b1, rfl, hp3, fun _ h => by cases h; exact hpost hNatRes⟩

/-- Publishing the tail: the root stamp, then a numeral for an empty chain, the completed chain,
or the next pending application. -/
private theorem inc_publish {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G G1 G3 : Ghost} {Δ : Ctx} {en self1 self3 : nbe.Engine} {root : nbe.V} {add : U32}
    {one cur1 : nbe.V} {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool} {i : U32}
    {e : env.Environment} {c : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur1 vOne : CVal}
    {number increment : Option num_bigint.biguint.BigUint}
    {s : (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context)}
    (hClsAdd : W.ClassIs add .Definition) (hOpAdd : W.natOp add = some .Add)
    (hAuthAdd : W.authorized add)
    (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ)
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hOrigBel : aOrig.Below en.d.val)
    (hOrigAllow : (G.handles.val origRoot).Allows Δ)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot) (hRootBel : aRoot.Below en.d.val)
    (hRootAllow : (G.handles.val root).Allows Δ)
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hp01 : EnginePost W G Δ en self1 G1) (hp13 : EnginePost W G1 Δ self1 self3 G3)
    (hCur1R : ReadsVal (EngineRd self1) cur1 aCur1) (hScRC1 : ScopedBy aRoot.Below aCur1)
    (hURC1 : UsableBy (G.handles.val root) (G1.handles.val cur1))
    (hWhnfRC1 : Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1))
    (hnum : ∀ bu, number = some bu → Evidence W G3.locals (G1.handles.val cur1) (.asNat aCur1 bu.val))
    (hinc : ∀ b, increment = some b → Evidence W G3.locals (G.handles.val one) (.asNat vOne b.val))
    (hs : IncLoop.publish fs root add one pending stamp_root i e c cur1 (self3, number, increment) = ok s) :
    IncDone W G Δ en add one vOne origRoot aOrig i e c s := by
  unfold IncLoop.publish at hs
  obtain ⟨s5, hs5, hs⟩ := bind_eq_ok hs
  have hp03 := hp01.trans hp13
  have hp35 : EnginePost W G3 Δ self3 { self3 with s := s5 } G3 :=
    inc_stamp hRootNeu hRootR hp03 (hCur1R.mono hp13.ext) hScRC1
      (by rw [hp13.ghost.valOrigin hCur1R]; exact hURC1)
      (Evidence.mono_locals hp13.ghost.locals hWhnfRC1) hs5
  have hp05 := hp03.trans hp35
  have hp15 := hp13.trans hp35
  obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  obtain ⟨s6, hs6, hs⟩ := bind_eq_ok hs
  have hRootNat : ∀ bu, number = some bu →
      Evidence W G3.locals (G.handles.val root) (.asNat aRoot bu.val) := fun bu hbu =>
    (Evidence.mono_locals hp13.ghost.locals hWhnfRC1).asNat_of_whnf
      (fun Δ' hL hO => hnum bu hbu Δ' hL (hURC1 Δ' hO))
  have h6 : IncDone W G Δ en add one vOne origRoot aOrig i e c s6 := by
    split at hs6
    · rename_i hemp
      cases Result.ok_injective hs6
      have hrev : pending.val.reverse = [] := by rw [List.isEmpty_iff.mp hemp]; rfl
      rw [hrev] at hChain
      cases hChain
      refine Or.inl ⟨_, _, rfl, G3, hp05, ?_⟩
      cases number with
      | none => trivial
      | some bu => exact fun Δ' hL hO => hRootNat bu rfl Δ' hL (origin_join_refines_left _ _ Δ' hO)
    · obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
      unfold IncLoop.finish at hs7
      have hfinCase : s7 = .inl () ∨ ∃ number1 byN bu self4 p', number = some number1 ∧
          increment = some byN ∧
          ({ self3 with s := s5 } : nbe.Engine).finish_increment_pending number1 byN pending =
            ok (bu, self4, p') ∧ s7 = .inr (.Ok (some bu), self4) := by
        cases number with
        | none => exact Or.inl (Result.ok_injective hs7).symm
        | some number1 =>
          cases increment with
          | none => exact Or.inl (Result.ok_injective hs7).symm
          | some byN =>
            obtain ⟨⟨bu, self4, p'⟩, hfin, hs7⟩ := bind_eq_ok hs7
            exact Or.inr ⟨number1, byN, bu, self4, p', rfl, rfl, hfin, (Result.ok_injective hs7).symm⟩
      rcases hfinCase with rfl | ⟨number1, byN, bu, self4, p', rfl, rfl, hfin, rfl⟩
      · obtain ⟨⟨oPop, pending1⟩, hpop, hs6⟩ := bind_eq_ok hs6
        unfold alloc.vec.Vec.pop at hpop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
        cases hrev : pending.val.reverse with
        | nil =>
          have hnil : pending.val = [] := List.reverse_eq_nil_iff.mp hrev
          simp only [hnil, List.getLast?_nil] at hs6
          cases Result.ok_injective hs6
          exact Or.inl ⟨_, _, rfl, G3, hp05, trivial⟩
        | cons pPop rest =>
          have hpVal : pending.val = rest.reverse ++ [pPop] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_cons] using this
          have hlast : pending.val.getLast? = some pPop := by rw [hpVal, List.getLast?_concat]
          have hp1Rev : (alloc.vec.Vec.from (pending.val.take (pending.val.length - 1))
              (by have := pending.property; simp; omega)).val.reverse = rest := by
            simp [hpVal]
          rw [hlast] at hs6
          rcases pPop with ⟨operand, application⟩
          obtain ⟨aOp, ls, sp, us, slApp, hOpNeu, hOpR, hgetApp, hslApp, hls, hsp, hAppR, huOpApp,
            hscOpApp, hevOpApp, hRest, hsvApp, hSpR, hSpAllow, hSpBel⟩ :=
            inc_pop_prep hOneR hOneBel hOneAllow hRootR hRootBel hRootAllow hChain hp05 hrev
          exact inc_popped hc rfl hOrigR hOrigBel hOrigAllow hp05 hOpNeu hOpR hgetApp hslApp hls hsp
            hAppR huOpApp hscOpApp hevOpApp hRest hsvApp hSpR hSpAllow hSpBel hp1Rev hs6
      · cases Result.ok_injective hs6
        have hOneO : G3.handles.val one = G.handles.val one := hp05.ghost.valOrigin hOneR
        exact Or.inl ⟨_, _, rfl, inc_finish hClsAdd hOpAdd hAuthAdd hOneR
          (hOneO ▸ hinc byN rfl) hOrigR hRootR hChain hp05 hp15 hURC1 hWhnfRC1
          (hnum number1 rfl) hfin⟩
  cases s6 <;> cases Result.ok_injective hs <;> exact h6

private theorem inc_found {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {root : nbe.V} {add : U32} {one cur1 : nbe.V}
    {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool} {i : U32} {e : env.Environment}
    {c : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur1 vOne : CVal}
    {s1 : (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context)}
    (hinv : Inv W G Δ en)
    (hClsAdd : W.ClassIs add .Definition) (hOpAdd : W.natOp add = some .Add)
    (hAuthAdd : W.authorized add)
    (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ)
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hOrigBel : aOrig.Below en.d.val)
    (hOrigAllow : (G.handles.val origRoot).Allows Δ)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot) (hRootBel : aRoot.Below en.d.val)
    (hRootAllow : (G.handles.val root).Allows Δ)
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hp01 : EnginePost W G Δ en self1 G1) (hCur1R : ReadsVal (EngineRd self1) cur1 aCur1)
    (hScRC1 : ScopedBy aRoot.Below aCur1)
    (hURC1 : UsableBy (G.handles.val root) (G1.handles.val cur1))
    (hWhnfRC1 : Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1))
    (hs1 : IncLoop.found fs root add one pending stamp_root i e c (self1, cur1) = ok s1) :
    IncDone W G Δ en add one vOne origRoot aOrig i e c s1 := by
  rw [IncFound.split] at hs1
  have hNatRes : NatReservedOK W := hinv.world.authorizedNatReserved add hAuthAdd
  obtain ⟨⟨r0, self2⟩, hnat, hs1⟩ := bind_eq_ok hs1
  obtain ⟨G2, hp12, hnatPost⟩ := hc.nat_from_whnf hp01.inv hCur1R
    (hScRC1 _ (hp01.sameD.symm ▸ hRootBel)) (hURC1 Δ hRootAllow) hnat
  have hp02 := hp01.trans hp12
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  have h2 : IncDone W G Δ en add one vOne origRoot aOrig i e c s2 := by
    cases r0 with
    | Err err =>
      cases Result.ok_injective hs2
      exact Or.inl ⟨_, _, rfl, G2, hp02, hnatPost⟩
    | Ok val =>
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
      have hOneO2 : G2.handles.val one = G.handles.val one := hp02.ghost.valOrigin hOneR
      have h4 : IncDone W G Δ en add one vOne origRoot aOrig i e c s4 := by
        rcases inc_number hc hp02.inv (hOneR.mono hp02.ext) (hp02.sameD.symm ▸ hOneBel)
            (hOneO2 ▸ hOneAllow) hNatRes hs3 with
          ⟨self3, G3, inc, rfl, hp23, hinc⟩ | ⟨f, self3, G3, rfl, hp23, hf⟩
        · exact inc_publish hc hClsAdd hOpAdd hAuthAdd hOneR hOneBel hOneAllow hOrigR hOrigBel
            hOrigAllow hRootNeu hRootR hRootBel hRootAllow hChain hp01 (hp12.trans hp23) hCur1R
            hScRC1 hURC1 hWhnfRC1
            (fun bu hbu => by subst hbu; exact Evidence.mono_locals hp23.ghost.locals (hnatPost hNatRes))
            (fun b hb => hOneO2 ▸ hinc b hb) hs4
        · cases Result.ok_injective hs4
          exact Or.inl ⟨_, _, rfl, G3, hp02.trans hp23, hf⟩
      cases s4 <;> cases Result.ok_injective hs2 <;> exact h4
  cases s2 <;> cases Result.ok_injective hs1 <;> exact h2

theorem increment_operand_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IncrementOperandLoopSpec W (Proof.Core.increment_operand_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.increment_operand_loop.eq_body]
  intro G Δ en en' root add one cur pending stamp_root i e1 c1 origRoot aOrig aRoot aCur vOne r
    hinv hClsAdd hOpAdd hAuthAdd hOneR hOneBel hOneAllow
    hOrigR hOrigBel hOrigAllow hRootNeu hRootR hRootBel hRootAllow
    hCurR hCurBel hCurAllow hScRC hURC hWhnfRC hChain hcall
  rw [IncLoop.split] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨slCur, hgetCur, hslCurVal, hsvCur⟩ := view_val_spec hvw hv1
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hsCase : IncScan W G Δ en root aRoot add one vOne origRoot aOrig i e1 c1 s := by
    cases v1 with
    | Neutral head sp =>
      exact inc_neutral hc hinv hOneR hRootNeu hRootR hRootBel hRootAllow hCurR hCurBel hCurAllow
        hScRC hURC hWhnfRC hChain hgetCur hslCurVal hsvCur hs
    | _ =>
      cases Result.ok_injective hs
      exact Or.inl ⟨en, cur, G, aCur, rfl, EnginePost.refl hinv, hCurR, hScRC, hURC, hWhnfRC⟩
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  have hs1Case : IncDone W G Δ en add one vOne origRoot aOrig i e1 c1 s1 := by
    rcases hsCase with ⟨self1, cur1, G1, aCur1, rfl, hp01, hCur1R, hScRC1, hURC1, hWhnfRC1⟩ |
        ⟨en1, root1, cur1, pending1, sr1, rfl, hn⟩ | ⟨err, self1, G1, rfl, hp01, hf01⟩
    · exact inc_found hc hinv hClsAdd hOpAdd hAuthAdd hOneR hOneBel hOneAllow hOrigR
        hOrigBel hOrigAllow hRootNeu hRootR hRootBel hRootAllow hChain hp01 hCur1R hScRC1 hURC1
        hWhnfRC1 hs1
    · cases Result.ok_injective hs1
      exact Or.inr ⟨en1, root1, cur1, pending1, sr1, rfl, hn⟩
    · cases Result.ok_injective hs1
      exact Or.inl ⟨_, _, rfl, G1, hp01, hf01⟩
  rcases hs1Case with ⟨r', en'', rfl, hpost⟩ | ⟨en1, root1, cur1, pending1, sr1, rfl, hn⟩
  · cases Result.ok_injective hcall
    exact hpost
  · exact inc_loop_next hc.increment_operand_loop (sr1 := sr1) (i := i) (e := e1) (c := c1) hClsAdd
      hOpAdd hAuthAdd hOneR hOneBel hOneAllow hOrigR hOrigBel hOrigAllow hn hcall

theorem increment_operand_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IncrementOperandSpec W (Proof.Core.increment_operand (Proof.Core.body fs)) := by
  rw [Proof.Core.increment_operand.eq_body]
  intro G Δ en en' root add one aRoot vOne r hinv hClsAdd hOpAdd hAuthAdd
    hOneR hOneBel hOneAllow hRootNeu hRootR hRootBel hRootAllow hcall
  core_opaque dsimp only [Proof.Core.increment_operand.body] at hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hPendNil : (alloc.vec.Vec.new (nbe.V × nbe.V)).val.reverse = [] := rfl
  exact hc.increment_operand_loop hinv hClsAdd hOpAdd hAuthAdd
    hOneR hOneBel hOneAllow
    hRootR hRootBel hRootAllow hRootNeu hRootR hRootBel hRootAllow
    hRootR hRootBel hRootAllow (fun _ hk => hk) (fun _ h => h)
    (fun _ _ _ => .whnfRefl) (hPendNil ▸ .nil) hcall

/-! ### 5. `native_arithmetic` and `unfold` -/

private def NativeArithPost (W : World) (G0 : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (n : U32) (us : List Lvl) (a0 a1 : CVal) (v0 v1 : nbe.V)
    (r : core.result.Result (Option nbe.V) nbe.Fail) : Prop :=
  ∃ G', EnginePost W G0 Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok none => True
    | .Ok (some out) =>
      ∃ b, ReadsVal (EngineRd en') out b ∧ Closed b ∧
        G'.handles.val out = .independent ∧
        Evidence W G'.locals (LocalOrigin.joinList ([v0, v1].map G0.handles.val))
          (.step (.neutral (.const n us .Definition) [a0, a1]) b)

private theorem native_finish_nat {W G0 G2 Δ} {en en2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {v0 v1 : nbe.V}
    {op : native.Op} {x y : Nat} {res : num_bigint.biguint.BigUint}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hp02 : EnginePost W G0 Δ en en2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a0 x))
    (hEv1 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a1 y))
    (hNatRes : NativeResult W op x y (.nat res.val))
    (hcall : (do
      let (v2, self3) ← nbe.Engine.nat en2 res
      ok (core.result.Result.Ok (some v2), self3)) = ok (r, en')) :
    NativeArithPost W G0 Δ en en' n us a0 a1 v0 v1 r := by
  obtain ⟨⟨v2, self3⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  obtain ⟨G3, hp23, hv2R, hv2O⟩ := Inv.of_nat hp02.inv hnat
  refine ⟨G3, hp02.trans hp23, .nat res.val, hv2R, fun _ => .nat, hv2O, ?_⟩
  simp only [List.map_cons, List.map_nil, origin_joinList_pair]
  intro Δ' hL hO
  exact .stepNative hCls hOp hAuth
    (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
    (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO) hNatRes

private theorem native_finish_bool {W G0 G2 Δ} {en en2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {v0 v1 : nbe.V}
    {op : native.Op} {x y : Nat} {yes : Bool}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    {s2 : nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
      core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine}
    (hp02 : EnginePost W G0 Δ en en2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a0 x))
    (hEv1 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a1 y))
    (hTrue : yes = true → ∀ b c, W.ReservedSafe W.known.bool_true b → W.Named b [] c →
      NativeResult W op x y c)
    (hFalse : yes = false → ∀ b c, W.ReservedSafe W.known.bool_false b → W.Named b [] c →
      NativeResult W op x y c)
    (hcall : (if yes then do
      let (r1, self3) ← nbe.Engine.impl.known en2 en2.known.bool_true (toStr "Bool.true")
      match r1 with
      | core.result.Result.Ok val1 =>
        let s3 ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let (v3, self4) ← nbe.Engine.named self3 val1 s3
        ok (Sum.inr (core.result.Result.Ok (some v3), self4))
      | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self3))
    else do
      let (r1, self3) ← nbe.Engine.impl.known en2 en2.known.bool_false (toStr "Bool.false")
      match r1 with
      | core.result.Result.Ok val1 =>
        let s3 ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let (v3, self4) ← nbe.Engine.named self3 val1 s3
        ok (Sum.inr (core.result.Result.Ok (some v3), self4))
      | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self3))) = ok s2)
    (hk : ∀ p, s2 = .inr p → p = (r, en')) :
    NativeArithPost W G0 Δ en en' n us a0 a1 v0 v1 r := by
  cases yes with
  | true =>
    simp only [↓reduceIte] at hcall
    obtain ⟨⟨r1, en3⟩, hr1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hp3, hok3⟩ := hp02.inv.of_known hr1
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall).symm)
      exact ⟨G2, hp02.trans hp3, (by receipt)⟩
    | Ok val1 =>
      have hen3 : en3 = en2 := hok3 val1 rfl
      subst en3
      dsimp only [uncurry] at hcall
      simp only [lift, bind_ok] at hcall
      obtain ⟨⟨v3, self3⟩, hnm, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall).symm)
      have hRes := hp02.inv.world.knownReserved en2.known.bool_true (toStr "Bool.true") val1 en2
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr1
      rw [hp02.inv.world.known] at hRes
      obtain ⟨G3, cB, hp23, hFitsB, hv3R, hv3O⟩ :=
        Inv.of_named_empty hp02.inv array_empty_to_slice_val_da hnm
      refine ⟨G3, hp02.trans hp23, .neutral (.const val1 [] cB) [], hv3R,
        fun _ => .neutral .const (fun _ h => by cases h), hv3O, ?_⟩
      simp only [List.map_cons, List.map_nil, origin_joinList_pair]
      intro Δ' hL hO
      exact .stepNative hCls hOp hAuth
        (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
        (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO)
        (hTrue rfl val1 _ hRes ⟨cB, hFitsB, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    obtain ⟨⟨r1, en3⟩, hr1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hp3, hok3⟩ := hp02.inv.of_known hr1
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall).symm)
      exact ⟨G2, hp02.trans hp3, (by receipt)⟩
    | Ok val1 =>
      have hen3 : en3 = en2 := hok3 val1 rfl
      subst en3
      dsimp only [uncurry] at hcall
      simp only [lift, bind_ok] at hcall
      obtain ⟨⟨v3, self3⟩, hnm, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall).symm)
      have hRes := hp02.inv.world.knownReserved en2.known.bool_false (toStr "Bool.false") val1 en2
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hr1
      rw [hp02.inv.world.known] at hRes
      obtain ⟨G3, cB, hp23, hFitsB, hv3R, hv3O⟩ :=
        Inv.of_named_empty hp02.inv array_empty_to_slice_val_da hnm
      refine ⟨G3, hp02.trans hp23, .neutral (.const val1 [] cB) [], hv3R,
        fun _ => .neutral .const (fun _ h => by cases h), hv3O, ?_⟩
      simp only [List.map_cons, List.map_nil, origin_joinList_pair]
      intro Δ' hL hO
      exact .stepNative hCls hOp hAuth
        (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
        (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO)
        (hFalse rfl val1 _ hRes ⟨cB, hFitsB, rfl⟩)

/-- Recover the two natural operands while preserving the engine state and failure receipt. -/
theorem native_operands_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NativeOperandsSpec W (Proof.Core.native_operands (Proof.Core.body fs)) := by
  rw [Proof.Core.native_operands.eq_body]
  intro G Δ en en' op n v0 v1 a0 a1 whnfFlag r
    hinv hclass hop hauth hread0 hbelow0 hallow0 hread1 hbelow1 hallow1 h
  core_opaque dsimp only [Proof.Core.native_operands.body] at h
  have hreserved : NatReservedOK W := hinv.world.authorizedNatReserved n hauth
  obtain ⟨isAdd, hisAdd, h⟩ := bind_eq_ok h
  obtain ⟨choice, hchoice, h⟩ := bind_eq_ok h
  have choicePost : choice = .inl () ∨
      (∃ en2 G2 err, choice = .inr (.inl (.Err err, en2)) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err) ∨
      (∃ en2 G2 left, choice = .inr (.inr (en2, left)) ∧ EnginePost W G Δ en en2 G2 ∧
        ∀ x, left = some x →
          Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1)) (.asNat a0 x.val)) := by
    by_cases hadd : isAdd = true
    · simp only [hadd, ↓reduceIte] at hchoice
      obtain ⟨s1, hs1, hchoice⟩ := bind_eq_ok hchoice
      have h1 : s1 = .inl () ∨
          (∃ en2 G2 err, s1 = .inr (.inl (.Err err, en2)) ∧ EnginePost W G Δ en en2 G2 ∧
            FailureIn W G2 Δ en2 err) ∨
          (∃ en2 G2 left, s1 = .inr (.inr (en2, left)) ∧ EnginePost W G Δ en en2 G2 ∧
            ∀ x, left = some x →
              Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1)) (.asNat a0 x.val)) := by
        cases whnfFlag with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          exact .inl (Result.ok_injective hs1).symm
        | true =>
          simp only [↓reduceIte] at hs1
          obtain ⟨fast, hfast, hs1⟩ := bind_eq_ok hs1
          have hf : fast = .inl () ∨
              (∃ en2 G2 err, fast = .inr (.inl (.Err err, en2)) ∧ EnginePost W G Δ en en2 G2 ∧
                FailureIn W G2 Δ en2 err) ∨
              (∃ en2 G2 left, fast = .inr (.inr (en2, left)) ∧ EnginePost W G Δ en en2 G2 ∧
                ∀ x, left = some x →
                  Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1))
                    (.asNat a0 x.val)) := by
            by_cases hprobe : core.option.Option.is_none en.probe = true
            · simp only [hprobe] at hfast
              obtain ⟨view, hview, hfast⟩ := bind_eq_ok hfast
              obtain ⟨head, hhead, hfast⟩ := bind_eq_ok hfast
              obtain ⟨recursor, hrecursor, hfast⟩ := bind_eq_ok hfast
              by_cases hrec : recursor = true
              · simp only [hrec] at hfast
                obtain ⟨slot, hslot, hvalue, _⟩ := view_val_spec hview hhead
                have hneutral : ∃ hd sp, slot.val = .Neutral hd sp := by
                  cases hhead' : head with
                  | Neutral hd sp => exact ⟨hd, sp, hvalue.trans hhead'⟩
                  | _ => rw [hhead', hrec] at hrecursor; cases Result.ok_injective hrecursor
                obtain ⟨hd, sp, hslotValue⟩ := hneutral
                obtain ⟨⟨left, en2⟩, hinc, hfast⟩ := bind_eq_ok hfast
                obtain ⟨G2, hp12, hleft⟩ := hc.increment_operand hinv hclass
                  (nat_op_eq_add (hadd ▸ hisAdd) ▸ hop) hauth
                  hread1 hbelow1 hallow1
                  ⟨slot, hd, sp, hslot, hslotValue⟩
                  hread0 hbelow0 hallow0 hinc
                cases left with
                | Err err =>
                  cases Result.ok_injective hfast
                  exact .inr (.inl ⟨en2, G2, err, rfl, hp12, hleft⟩)
                | Ok opt =>
                  cases Result.ok_injective hfast
                  refine .inr (.inr ⟨en2, G2, opt, rfl, hp12, fun x hx => ?_⟩)
                  subst hx
                  exact hleft
              · simp only [hrec] at hfast
                exact .inl (Result.ok_injective hfast).symm
            · simp only [hprobe] at hfast
              exact .inl (Result.ok_injective hfast).symm
          rcases hf with rfl | ⟨en2, G2, err, rfl, hp, hfl⟩ | ⟨en2, G2, left, rfl, hp, hl⟩
          · exact .inl (Result.ok_injective hs1).symm
          · cases Result.ok_injective hs1
            exact .inr (.inl ⟨en2, G2, err, rfl, hp, hfl⟩)
          · cases Result.ok_injective hs1
            exact .inr (.inr ⟨en2, G2, left, rfl, hp, hl⟩)
      rcases h1 with rfl | ⟨en2, G2, err, rfl, hp, hfl⟩ | ⟨en2, G2, left, rfl, hp, hl⟩
      · exact .inl (Result.ok_injective hchoice).symm
      · cases Result.ok_injective hchoice
        exact .inr (.inl ⟨en2, G2, err, rfl, hp, hfl⟩)
      · cases Result.ok_injective hchoice
        exact .inr (.inr ⟨en2, G2, left, rfl, hp, hl⟩)
    · simp only [hadd, Bool.false_eq_true, ↓reduceIte] at hchoice
      exact .inl (Result.ok_injective hchoice).symm
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have leftPost : (∃ en2 G2 err, s1 = .inr (.Err err, en2) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err) ∨
      (∃ en2 G2 left, s1 = .inl (en2, left) ∧ EnginePost W G Δ en en2 G2 ∧
        ∀ x, left = some x →
          Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1)) (.asNat a0 x.val)) := by
    rcases choicePost with rfl | ⟨en2, G2, err, rfl, hp, hfl⟩ | ⟨en2, G2, left, rfl, hp, hl⟩
    · obtain ⟨⟨left, en2⟩, hleft, hs1⟩ := bind_eq_ok hs1
      obtain ⟨G2, hp02, hl⟩ := hc.as_nat hinv hread0 hbelow0 hallow0 hleft
      cases left with
      | Err err =>
        cases Result.ok_injective hs1
        exact .inl ⟨en2, G2, err, rfl, hp02, hl⟩
      | Ok opt =>
        cases Result.ok_injective hs1
        refine .inr ⟨en2, G2, opt, rfl, hp02, fun x hx => ?_⟩
        subst hx
        exact fun Δ' hlocals hallow => hl hreserved Δ' hlocals (origin_join_refines_left _ _ Δ' hallow)
    · cases Result.ok_injective hs1
      exact .inl ⟨en2, G2, err, rfl, hp, hfl⟩
    · cases Result.ok_injective hs1
      exact .inr ⟨en2, G2, left, rfl, hp, hl⟩
  rcases leftPost with ⟨en2, G2, err, rfl, hp02, hfl⟩ | ⟨en2, G2, left, rfl, hp02, hl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp02, hfl⟩
  · have horigin1 := hp02.ghost.valOrigin hread1
    cases left with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp02, trivial⟩
    | some x =>
      obtain ⟨⟨right, en3⟩, hright, h⟩ := bind_eq_ok h
      obtain ⟨G3, hp23, rightPost⟩ := hc.as_nat hp02.inv (hread1.mono hp02.ext)
        (hp02.sameD.symm ▸ hbelow1) (horigin1 ▸ hallow1) hright
      cases right with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G3, hp02.trans hp23, rightPost⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨pair, hpair, h⟩ := bind_eq_ok h
          cases Result.ok_injective (show Result.ok none = Result.ok pair from hpair)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp02.trans hp23, trivial⟩
        | some y =>
          obtain ⟨pair, hpair, h⟩ := bind_eq_ok h
          simp only [core.option.Option.map_some,
            nbe.Engine.native_operands.closure.Insts.CoreOpsFunctionFnOnceTupleBigUintPairBigUintBigUint,
            nbe.Engine.native_operands.closure.Insts.CoreOpsFunctionFnOnceTupleBigUintPairBigUintBigUint.call_once] at hpair
          obtain ⟨_, hvalue, hpair⟩ := bind_eq_ok hpair
          cases Result.ok_injective hvalue
          cases Result.ok_injective hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp02.trans hp23, Evidence.mono_locals hp23.ghost.locals (hl x rfl),
            horigin1 ▸ rightPost hreserved⟩

#decompose Proof.Core.native_arithmetic.body NatArith.split
  letAt 1 (branch 1 (letAt 2 (branch 1 (letAt 3 (branch 1 (letAt 1 (branch 1 (branch 0 (letAt 9
    (branch 0 (branch 0 (branch 1 (afterLets (branch 0 (full))))))))))))))) => NatArith.finish
  letAt 1 (branch 1 (letAt 2 (branch 1 (letAt 3 (branch 1 (letAt 1 (branch 1 (branch 0 (letAt 9
    (branch 0 (branch 0 (branch 1 (letAt 1 (full)))))))))))))) => NatArith.compute

/-- The published result of an arithmetic operation, refused when an addition, subtraction or
multiplication exceeds the numeral size limit. -/
private theorem native_finish_res {W G0 G2 Δ} {en en2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {v0 v1 : nbe.V}
    {op op' : native.Op} {x y : Nat} {res : num_bigint.biguint.BigUint}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hp02 : EnginePost W G0 Δ en en2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a0 x))
    (hEv1 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a1 y))
    (hNatRes : NativeResult W op x y (.nat res.val))
    (hcall : NatArith.finish (en2, op', res) = ok (r, en')) :
    NativeArithPost W G0 Δ en en' n us a0 a1 v0 v1 r := by
  unfold NatArith.finish at hcall
  obtain ⟨b3, -, hcall⟩ := bind_eq_ok hcall
  split at hcall
  · obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
    split at hcall
    · obtain ⟨⟨f, self3⟩, hov, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨hpov, hfov⟩ := oversized_nat_post hp02.inv hov
      exact ⟨G2, hp02.trans hpov, hfov⟩
    · exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 hNatRes hcall
  · exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 hNatRes hcall

/-- The arithmetic step on the operands `a` and `b` of the authorized native `n`. -/
private theorem native_compute2 {W : World} {G G2 : Ghost} {Δ : Ctx} {en self2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {arg0 arg1 : nbe.V} {op : native.Op}
    {a b : num_bigint.biguint.BigUint} {r : core.result.Result (Option nbe.V) nbe.Fail}
    {s2 : nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
      core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine}
    (hp02 : EnginePost W G Δ en self2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1)) (.asNat a0 a.val))
    (hEv1 : Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1)) (.asNat a1 b.val))
    (hk : (match s2 with
      | Sum.inl t => NatArith.finish t
      | Sum.inr p => ok p) = ok (r, en'))
    (hcall : NatArith.compute op self2 a b = ok s2) :
    NativeArithPost W G Δ en en' n us a0 a1 arg0 arg1 r := by
  have hfin : ∀ (op' : native.Op) (res : num_bigint.biguint.BigUint),
      NativeResult W op a.val b.val (.nat res.val) → s2 = .inl (self2, op', res) →
      NativeArithPost W G Δ en en' n us a0 a1 arg0 arg1 r := fun op' res hR hs => by
    subst hs
    exact native_finish_res hp02 hCls hOp hAuth hEv0 hEv1 hR hk
  have hinr : ∀ p, s2 = .inr p → p = (r, en') := fun p hs => by
    subst hs
    exact Result.ok_injective hk
  clear hk
  unfold NatArith.compute at hcall
  cases op with
  | Add =>
    obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
    simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec,
      Result.ok.injEq] at hres
    subst hres
    exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | Sub =>
    obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
    have hge := biguint_ge_iff hb2
    cases b2 with
    | true =>
      simp only [↓reduceIte] at hcall
      obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
      have hle : b.val ≤ a.val := hge.mp rfl
      simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec,
        hle, ↓reduceIte, Result.ok.injEq] at hres
      subst hres
      exact hfin _ _ rfl (Result.ok_injective hcall).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
      simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
        Result.ok.injEq] at hres
      subst hres
      have hlt : ¬ (b.val ≤ a.val) := fun h => by cases hge.mpr h
      have hsub0 : a.val - b.val = 0 := by omega
      exact hfin _ _ (by simp [NativeResult, hsub0]) (Result.ok_injective hcall).symm
  | Mul =>
    obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
    simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul_spec,
      Result.ok.injEq] at hres
    subst hres
    exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | Pow =>
    obtain ⟨⟨rPow, en3⟩, hrPow, hcall⟩ := bind_eq_ok hcall
    cases rPow with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinr _ (Result.ok_injective hcall).symm)
      exact ⟨G2, hp02.trans (native_count_post hp02.inv hrPow), FailureIn.of_plain (native_count_err hrPow)⟩
    | Ok val1 =>
      obtain ⟨hen3, hval1Eq⟩ := native_count_spec hrPow
      subst en3
      dsimp only [uncurry] at hcall
      obtain ⟨bu, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨b2, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
      have hPowFinish : s3 = .inl self2 → NativeArithPost W G Δ en en' n us a0 a1 arg0 arg1 r := by
        intro hs; subst hs
        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
        simp only [num_bigint.biguint.BigUint.pow_spec, Result.ok.injEq] at hres
        subst hres
        exact hfin _ _ (by simp [NativeResult, hval1Eq]) (Result.ok_injective hcall).symm
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs3
        exact hPowFinish (Result.ok_injective hs3).symm
      | true =>
        simp only [↓reduceIte] at hs3
        split at hs3
        · obtain ⟨i1, _, hs3⟩ := bind_eq_ok hs3
          simp only [lift, bind_ok] at hs3
          obtain ⟨i3, _, hs3⟩ := bind_eq_ok hs3
          obtain ⟨i4, _, hs3⟩ := bind_eq_ok hs3
          split at hs3
          · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨_, en4⟩, hf4, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinr _ (Result.ok_injective hcall).symm)
            exact ⟨G2, hp02.trans (EnginePost.of_fail hp02.inv hf4), FailureIn.of_plain (fail_from_diag_plain hf4)⟩
          · exact hPowFinish (Result.ok_injective hs3).symm
        · exact hPowFinish (Result.ok_injective hs3).symm
  | Div =>
    obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
    have hz := biguint_is_zero_iff hb2
    cases b2 with
    | true =>
      simp only [↓reduceIte] at hcall
      obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
      simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
        Result.ok.injEq] at hres
      subst hres
      have hb0 : b.val = 0 := hz.mp rfl
      exact hfin _ _
        (by simp [NativeResult, hb0]) (Result.ok_injective hcall).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
      have hne0 : b.val ≠ 0 := fun h => by cases hz.mpr h
      simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div_spec,
        hne0, ↓reduceIte, Result.ok.injEq] at hres
      subst hres
      exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | Mod =>
    obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
    have hz := biguint_is_zero_iff hb2
    cases b2 with
    | true =>
      simp only [↓reduceIte] at hcall
      have hb0 : b.val = 0 := hz.mp rfl
      exact hfin _ _
        (by simp [NativeResult, hb0]) (Result.ok_injective hcall).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
      have hne0 : b.val ≠ 0 := fun h => by cases hz.mpr h
      simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem_spec,
        hne0, ↓reduceIte, Result.ok.injEq] at hres
      subst hres
      exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | Gcd =>
    obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
    simp only [num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd_spec,
      Result.ok.injEq] at hres
    subst hres
    exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | Beq =>
    obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
    have hb2T : b2 = true := by
      simp [native.Op.Insts.CoreCmpPartialEqOp.eq, native.Op.read_discriminant] at hb2
      exact hb2
    subst hb2T
    simp only [↓reduceIte] at hcall
    obtain ⟨yes, hyes, hcall⟩ := bind_eq_ok hcall
    have heqIff := biguint_eq_iff hyes
    exact native_finish_bool hp02 hCls hOp hAuth hEv0 hEv1
      (fun ht b0 c0 hRes hNm => by
        have hEq : a.val = b.val := heqIff.mp ht
        simp only [NativeResult, beq_iff_eq, hEq, ↓reduceIte]
        exact ⟨b0, hRes, hNm⟩)
      (fun hf b0 c0 hRes hNm => by
        have hNe : a.val ≠ b.val := fun h => by cases heqIff.mpr h; cases hf
        simp only [NativeResult, beq_iff_eq, hNe, ↓reduceIte]
        exact ⟨b0, hRes, hNm⟩) hcall hinr
  | Ble =>
    obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
    have hb2F : b2 = false := by
      simp [native.Op.Insts.CoreCmpPartialEqOp.eq, native.Op.read_discriminant] at hb2
      exact hb2
    subst hb2F
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    obtain ⟨yes, hyes, hcall⟩ := bind_eq_ok hcall
    have hleIff := biguint_le_iff hyes
    exact native_finish_bool hp02 hCls hOp hAuth hEv0 hEv1
      (fun ht b0 c0 hRes hNm => by
        have hLe : a.val ≤ b.val := hleIff.mp ht
        simp only [NativeResult, hLe, ↓reduceIte]
        exact ⟨b0, hRes, hNm⟩)
      (fun hf b0 c0 hRes hNm => by
        have hNle : ¬ (a.val ≤ b.val) := fun h => by cases hleIff.mpr h; cases hf
        simp only [NativeResult, hNle, ↓reduceIte]
        exact ⟨b0, hRes, hNm⟩) hcall hinr
  | Land =>
    obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
    simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand_spec,
      Result.ok.injEq] at hres
    subst hres
    exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | Lor =>
    obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
    simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor_spec,
      Result.ok.injEq] at hres
    subst hres
    exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | Xor =>
    obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
    simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor_spec,
      Result.ok.injEq] at hres
    subst hres
    exact hfin _ _ rfl (Result.ok_injective hcall).symm
  | ShiftLeft =>
    obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
    have hz := biguint_is_zero_iff hb2
    obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
    cases b2 with
    | true =>
      simp only [↓reduceIte] at hs3
      cases Result.ok_injective hs3
      have ha0 : a.val = 0 := hz.mp rfl
      exact hfin _ _ (by simp [NativeResult, ha0]) (Result.ok_injective hcall).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs3
      obtain ⟨⟨rShl, en3⟩, hrShl, hs3⟩ := bind_eq_ok hs3
      cases rShl with
      | Err e =>
        cases Result.ok_injective hs3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinr _ (Result.ok_injective hcall).symm)
        exact ⟨G2, hp02.trans (native_count_post hp02.inv hrShl), FailureIn.of_plain (native_count_err hrShl)⟩
      | Ok val1 =>
        obtain ⟨hen3, hval1Eq⟩ := native_count_spec hrShl
        subst en3
        dsimp only [uncurry] at hs3
        iterate 6 obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        split at hs3
        · obtain ⟨⟨f, en4⟩, hov, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinr _ (Result.ok_injective hcall).symm)
          obtain ⟨hpov, hfov⟩ := oversized_nat_post hp02.inv hov
          exact ⟨G2, hp02.trans hpov, hfov⟩
        · obtain ⟨res, hres, hs3⟩ := bind_eq_ok hs3
          simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitShlU32BigUint.shl_spec,
            Result.ok.injEq] at hres
          subst hres
          cases Result.ok_injective hs3
          exact hfin _ _ (by simp [NativeResult, Nat.shiftLeft_eq, hval1Eq]) (Result.ok_injective hcall).symm
  | ShiftRight =>
    obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
    have hsr := verified_shift_right_spec hres
    exact hfin _ _
      (by simp [NativeResult, hsr]) (Result.ok_injective hcall).symm

private theorem native_compute {W : World} {G G2 : Ghost} {Δ : Ctx} {en self2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {arg0 arg1 : nbe.V} {op : native.Op}
    {a b : num_bigint.biguint.BigUint} {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hp02 : EnginePost W G Δ en self2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1)) (.asNat a0 a.val))
    (hEv1 : Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1)) (.asNat a1 b.val))
    (hcall : (do
      let s2 ← NatArith.compute op self2 a b
      match s2 with
      | Sum.inl t => NatArith.finish t
      | Sum.inr p => ok p) = ok (r, en')) :
    NativeArithPost W G Δ en en' n us a0 a1 arg0 arg1 r := by
  obtain ⟨s2, hcall, hk⟩ := bind_eq_ok hcall
  exact native_compute2 hp02 hCls hOp hAuth hEv0 hEv1 hk hcall

theorem native_arithmetic_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NativeArithmeticSpec W (Proof.Core.native_arithmetic (Proof.Core.body fs)) := by
  rw [Proof.Core.native_arithmetic.eq_body]
  intro G Δ en en' n sp whnfFlag us args vs r hinv hspR hspH hargsBel hCls hvsAllow hcall
  rw [NatArith.split] at hcall
  obtain ⟨off, _, hcall⟩ := bind_eq_ok hcall
  cases off
  case true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  simp only [hvw, bind_ok] at hcall
  obtain ⟨iLen, hiLen, hcall⟩ := bind_eq_ok hcall
  by_cases hne2 : (iLen != 2#u32) = true
  · simp only [hne2, ↓reduceIte] at hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  · simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hcall
    have hiLen2 : iLen = 2#u32 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne2)
    have hvsLen : vs.length = 2 := by
      have := view_spine_len_spec hvw hspH hiLen
      rw [hiLen2] at this; exact this.symm
    obtain ⟨sName, hsName, hcall⟩ := bind_eq_ok hcall
    obtain ⟨oOp, hoOp, hcall⟩ := bind_eq_ok hcall
    cases oOp with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | some op =>
      have hOp : W.natOp n = some op := hinv.world.natOpMatch vw n sName op hvw hsName hoOp
      obtain ⟨oAuth, hoAuth, hcall⟩ := bind_eq_ok hcall
      cases oAuth with
      | none =>
        obtain ⟨demand, _, hcall⟩ := bind_eq_ok hcall
        cases demand with
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | true =>
          obtain ⟨budget, _, hcall⟩ := bind_eq_ok hcall
          obtain ⟨⟨answer, next⟩, hbeat, hcall⟩ := bind_eq_ok hcall
          have hp : EnginePost W G Δ en { en with wanted := some n, budget := budget } G :=
            hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
          have hn := hp.trans (Inv.of_heartbeat hp.inv hbeat)
          cases answer with
          | Ok _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G, hn, trivial⟩
          | Err u =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G, hn, FailureIn.of_plain (heartbeat_err hbeat)⟩
      | some authorized =>
        cases authorized
        case false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        have hAuth : W.authorized n := hinv.extra.native n true (hashmap_get_mem_u32 hoAuth) rfl op hOp
        obtain ⟨argsSl, hargsSl, hcall⟩ := bind_eq_ok hcall
        obtain ⟨arg0, harg0, hcall⟩ := bind_eq_ok hcall
        obtain ⟨arg1, harg1, hcall⟩ := bind_eq_ok hcall
        -- Unpack `vs = [arg0, arg1]` and `args = [a0, a1]`
        obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
        have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
        subst hvsEq
        obtain ⟨x0, x1, hvsPair⟩ := list_len_two_elim hvsLen
        subst hvsPair
        have hslArgsEq : argsSl.val = [x0, x1] := view_args_spec hvw hspH hargsSl
        have hx0 : arg0 = x0 := slice_index_0_2 hslArgsEq harg0
        have hx1 : arg1 = x1 := slice_index_1_2 hslArgsEq harg1
        subst hx0; subst hx1
        cases hfor with
        | cons hArg0R hfor1 =>
          cases hfor1 with
          | cons hArg1R hfor2 =>
            cases hfor2 with
            | nil =>
              rename_i a0 a1
              have hA0Bel : a0.Below en.d.val := hargsBel a0 (by simp)
              have hA1Bel : a1.Below en.d.val := hargsBel a1 (by simp)
              have hA0Allow : (G.handles.val arg0).Allows Δ := hvsAllow arg0 (by simp)
              have hA1Allow : (G.handles.val arg1).Allows Δ := hvsAllow arg1 (by simp)
              obtain ⟨⟨en0, isOpen⟩, hclosed, hcall⟩ := bind_eq_ok hcall
              have hp0 : EnginePost W G Δ en en0 G := by
                by_cases he : en.eager = true
                · simp only [he, ↓reduceIte] at hclosed
                  cases Result.ok_injective hclosed
                  exact EnginePost.refl hinv
                · simp only [he] at hclosed
                  obtain ⟨⟨closed0, en1⟩, hclose0, hclosed⟩ := bind_eq_ok hclosed
                  have hp1 := (hinv.of_closed hclose0).1
                  cases closed0 with
                  | false =>
                    obtain ⟨⟨middle, _⟩, hmiddle, hclosed⟩ := bind_eq_ok hclosed
                    cases Result.ok_injective hmiddle
                    cases Result.ok_injective hclosed
                    exact hp1
                  | true =>
                    obtain ⟨⟨middle, b⟩, hmiddle, hclosed⟩ := bind_eq_ok hclosed
                    obtain ⟨⟨closed1, en2⟩, hclose1, hmiddle⟩ := bind_eq_ok hmiddle
                    cases Result.ok_injective hmiddle
                    cases Result.ok_injective hclosed
                    exact hp1.trans (hp1.inv.of_closed hclose1).1
              obtain ⟨probed, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨budget, _, hcall⟩ := bind_eq_ok hcall
              have hpProbe := hp0.trans (Inv.withProbe hp0.inv budget)
              obtain ⟨⟨operands, en1⟩, hoperands, hcall⟩ := bind_eq_ok hcall
              obtain ⟨G2, hp1, hOper⟩ := hc.native_operands hpProbe.inv hCls hOp hAuth
                (hArg0R.mono hpProbe.ext) (hpProbe.sameD.symm ▸ hA0Bel)
                (hpProbe.ghost.valOrigin hArg0R ▸ hA0Allow)
                (hArg1R.mono hpProbe.ext) (hpProbe.sameD.symm ▸ hA1Bel)
                (hpProbe.ghost.valOrigin hArg1R ▸ hA1Allow) hoperands
              have hp01 := hpProbe.trans hp1
              obtain ⟨choice, hchoice, hcall⟩ := bind_eq_ok hcall
              have hchoicePost :
                  (∃ next, choice = .inl next ∧ EnginePost W G2 Δ en1 next G2 ∧ next.failure = en1.failure) ∨
                  (∃ next, choice = .inr (.Ok none, next) ∧ EnginePost W G2 Δ en1 next G2) := by
                cases probed with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hchoice
                  cases Result.ok_injective hchoice
                  exact .inl ⟨en1, rfl, EnginePost.refl hp1.inv, rfl⟩
                | true =>
                  simp only [↓reduceIte] at hchoice
                  obtain ⟨⟨aborted, reset⟩, _, hchoice⟩ := bind_eq_ok hchoice
                  have hpAborted := hp1.inv.withProbeAborted none reset
                  cases aborted with
                  | false =>
                    cases Result.ok_injective hchoice
                    exact .inl ⟨_, rfl, hpAborted, rfl⟩
                  | true =>
                    cases Result.ok_injective hchoice
                    exact .inr ⟨_, rfl, hpAborted.trans (EnginePost.of_failure hpAborted.inv)⟩
              rcases hchoicePost with ⟨self2, rfl, hp2, hfail⟩ | ⟨_, rfl, hp2⟩
              · have hp02 := hp01.trans hp2
                cases operands with
                | Err err =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G2, hp02, hOper.post hp2 hfail⟩
                | Ok pair =>
                  cases pair with
                  | none =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                    exact ⟨G2, hp02, trivial⟩
                  | some p =>
                    obtain ⟨a, b⟩ := p
                    obtain ⟨left, right⟩ := hOper
                    have hEv0 := left
                    have hEv1 : Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1))
                        (.asNat a1 b.val) := fun Δ' hlocals hallow =>
                      right Δ' hlocals (origin_join_refines_right_of_allows hA0Allow hA1Allow Δ' hallow)
                    exact native_compute hp02 hCls hOp hAuth hEv0 hEv1 hcall
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G2, hp01.trans hp2, trivial⟩

theorem unfold_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnfoldSpec W (Proof.Core.unfold (Proof.Core.body fs)) := by
  rw [Proof.Core.unfold.eq_body]
  intro G Δ en en' n lvls sp whnfFlag us args vs r hinv hlvls hspR hspH hargsBel hCls hvsAllow hcall
  core_opaque dsimp only [Proof.Core.unfold.body] at hcall
  obtain ⟨⟨r0, self1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hnatPost⟩ := hc.native_arithmetic hinv hspR hspH hargsBel hCls hvsAllow hnat
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok opt =>
    cases opt with
    | some out =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨b, hbR, hbCl, hbO, hbEv⟩ := hnatPost
      exact ⟨G1, hp1, b, hbR, fun k _ => hbCl k, by rw [hbO]; exact fun _ _ => trivial, hbEv⟩
    | none =>
      obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
      have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
      subst vs0
      have hmapEq : vs.map G1.handles.val = vs.map G.handles.val :=
        List.map_congr_left (fun u hu => forall₂_valOrigin_eq hp1.ghost hfor u hu)
      obtain ⟨G2, hp2, hubPost⟩ := hc.unfold_body hp1.inv (hp1.ext.lvls hlvls)
        (hspR.mono hp1.ext) (hspH.mono hp1.ext)
        (fun a ha => hp1.sameD.symm ▸ hargsBel a ha)
        (fun u hu => by rw [forall₂_valOrigin_eq hp1.ghost hfor u hu]; exact hvsAllow u hu) hcall
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok opt2 =>
        cases opt2 with
        | none => trivial
        | some out =>
          obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hubPost
          rw [hmapEq] at hbU hbEv
          exact ⟨b, hbR, hbSc, hbU, hbEv⟩

end Layered.Nbe.Physical

/-! ### Pure-run replay (`L014_0` twin members) -/

namespace Layered.Nbe.Physical.PureTrial

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

private abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private noncomputable abbrev Oracle :=
  ∀ i : Fin 147, In i → Core pureSignature (Out i)

private noncomputable abbrev definitionMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.definition.member

/-- `definition_step` over the twin's pure member. -/
theorem definition_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hSubstRootSrc : ∀ {G Δ} q en n ls, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n ls).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n ls).entry q = ok (v, mid) →
        nbe.Engine.subst_root en n ls = ok v)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      DefinitionSpec W (fun en n lvls =>
        atCursor (fun arg => (definitionMember arg).evalWith cc (definitionMember arg).entry) q (en, n, lvls)) := by
  intro q hleg G Δ en en' n lvls us r hinv hlvls h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [definitionMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.definition.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
  cases o with
  | some v =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    have hmem := hashmap_get_mem_u32_list ho
    obtain ⟨us0, d, val, hints, a, σ₀, hl0, hd, hkind, hsafe, hlen, ha, hcl, hGv, hroot, hev⟩ :=
      hinv.cache.unfolded n lvls v hmem
    have husEq : us0 = us := lvlsReads_functional hl0 hlvls
    subst husEq
    exact ⟨G, EnginePost.refl hinv, d, val, hints, σ₀, a, hd, hkind, hsafe, hlen, hroot, ha, hcl, hGv, hev⟩
  | none =>
    obtain ⟨⟨rd, en1⟩, q1, hrdT, hcall⟩ := bind_body_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hrdT; exact allReplies_suffix hleg
    have hrd := hDeclSrc q en n hinv hleg _ _ hrdT
    obtain ⟨hpD, hokD⟩ := hinv.of_decl hrd
    cases rd with
    | Err e =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G, hpD, (by receipt)⟩
    | Ok val =>
      obtain ⟨hen1, hget⟩ := hokD val rfl
      subst en1
      dsimp only at hcall
      obtain ⟨vw, hvw⟩ : ∃ vw, nbe.Engine.view en = ok vw := ⟨_, rfl⟩
      have hrd' : nbe.View.decl vw n = ok (some val) := by
        unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
      obtain ⟨di, hdi, hdiP, _, hdiK, hdiU, hdiPa⟩ := hinv.world.decl vw n val hvw hrd'
      cases hvk : val.kind with
      | Definition value hints =>
        rw [hvk] at hcall
        dsimp only at hcall
        have hkind : di.kind = .Definition value hints := hdiK.trans hvk
        cases hu : val.unsafe_ with
        | true =>
          rw [hu] at hcall
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hcall
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | false =>
          rw [hu] at hcall
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hcall
          cases hpa : val.«partial» with
          | true =>
            rw [hpa] at hcall
            rw [evalWith_dite_pos (p := (true = true)) rfl] at hcall
            obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            exact ⟨G, EnginePost.refl hinv, trivial⟩
          | false =>
            rw [hpa] at hcall
            rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hcall
            obtain ⟨vw1, hvw1, hcall⟩ := bind_lift_ok hcall
            have hvwEq : vw1 = vw := (Result.ok_injective (hvw.symm.trans hvw1)).symm
            subst hvwEq
            obtain ⟨sl, hsl, hcall⟩ := bind_lift_ok hcall
            by_cases hne : (alloc.vec.Vec.len val.params != Slice.len sl) = true
            · rw [evalWith_dite_pos (p := ((alloc.vec.Vec.len val.params != Slice.len sl) = true)) hne] at hcall
              obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
              exact ⟨G, EnginePost.refl hinv, trivial⟩
            · rw [evalWith_dite_neg (p := ((alloc.vec.Vec.len val.params != Slice.len sl) = true)) hne] at hcall
              have hlenVal : val.params.val.length = sl.val.length := by
                simpa [bne_iff_ne] using hne
              have ⟨sl0, hsl0, hfor0⟩ := hlvls
              have hslEq : sl = sl0 := by
                obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
                unfold nbe.View.levels at hsl
                simp only [lift, bind_ok] at hsl
                have hg := vec_index_usize_eq hsl
                rw [hs, cast_u32_usize_val, hsl0] at hg
                exact (Option.some.inj hg).symm
              subst hslEq
              have hlen : di.params.length = us.length := by
                rw [hdiP, hlenVal, hfor0.length_eq]
              have hsafe : di.Safe := ⟨hdiU.trans hu, hdiPa.trans hpa⟩
              obtain ⟨⟨r1, self1⟩, q2, hsrT, hcall⟩ := bind_body_ok hcall
              have hq2 : AllReplies (LegalReply cl own) q2 := by
                obtain ⟨u, rfl⟩ := body_prefix _ _ hsrT; exact allReplies_suffix hq1
              have hsr := hSubstRootSrc q1 en n lvls hinv hq1 _ _ hsrT
              obtain ⟨G1, hp1, hsrOut⟩ := Inv.of_subst_root hinv hdi hlvls hlen hsr
              cases r1 with
              | Err e =>
                obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                exact ⟨G1, hp1, (by receipt)⟩
              | Ok val1 =>
                obtain ⟨σ, hrep1, hroot1, hOrig1⟩ := hsrOut
                have hσBelAll : ∀ k, σ.Below k := by
                  intro k
                  cases σ with
                  | mk f cells =>
                    have hnil : cells = [] := hroot1.1
                    subst hnil; exact CEnv.Below.root
                obtain ⟨⟨r2, self2⟩, q3, heval, hcall⟩ := bind_call_ok hcall
                obtain ⟨G2, hp2, hevOut⟩ := hEval q2 hq2 hp1.inv hrep1 (hσBelAll _)
                  (by rw [hOrig1]; trivial) (atCursor_of heval)
                have hp02 := hp1.trans hp2
                cases r2 with
                | Err e =>
                  obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                  exact ⟨G2, hp02, (by receipt)⟩
                | Ok val2 =>
                  obtain ⟨a, haR, haSc, haU, haEv⟩ := hevOut
                  have hNoFree : ¬ HasFree W value := (hinv.world.declNoFree n di hdi).2.1 value hints hkind
                  have hevOrig : evalOrigin W Δ G2.handles val1 value = .independent := by
                    rw [evalOrigin_no_free hNoFree, hp2.ghost.envOrigin hrep1, hOrig1]
                  rw [hevOrig] at haU haEv
                  have haCl : Closed a := fun k => haSc k (hσBelAll k)
                  have haO : G2.handles.val val2 = .independent := usableBy_indep_eq haU
                  obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
                  obtain ⟨⟨_, hm⟩, hhm, hcall'⟩ := bind_eq_ok hcall'
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                  have hp3 := Inv.setUnfolded hp2.inv (hashmap_insert_mem_u32_list hhm)
                    (hp02.ext.lvls hlvls) hdi hkind hsafe hlen haR haCl haO hroot1 haEv
                  exact ⟨G2, hp02.trans hp3, di, value, hints, σ, a, hdi, hkind, hsafe, hlen,
                    hroot1, haR.mono hp3.ext, haCl, haO, haEv⟩
      | _ =>
        rw [hvk] at hcall
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G, EnginePost.refl hinv, trivial⟩

private noncomputable abbrev unfoldBodyMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold_body.member

/-- `unfold_body_step` over the twin's pure member. -/
theorem unfold_body_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hDef : ∀ q, AllReplies (LegalReply cl own) q →
      DefinitionSpec W (fun en n lvls =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.definition.index) q (en, n, lvls)))
    (hApplySpine : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpineSpec W (fun en f sp =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine.index) q (en, f, sp))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnfoldBodySpec W (fun en n lvls sp =>
        atCursor (fun arg => (unfoldBodyMember arg).evalWith cc (unfoldBodyMember arg).entry) q (en, n, lvls, sp)) := by
  intro q hleg G Δ en en' n lvls sp us args vs r hinv hlvls hspR hspH hargsBel hvsAllow h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [unfoldBodyMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold_body.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨r0, self1⟩, q1, hdef, hcall⟩ := bind_call_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdef; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hdefPost⟩ := hDef q hleg hinv hlvls (atCursor_of hdef)
  cases r0 with
  | Err e =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok opt =>
    cases opt with
    | none =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1, trivial⟩
    | some h =>
      obtain ⟨d, value, hints, σ₀, hval, hd, hkind, hsafe, hlen, hroot, hhR, hhCl, hhO, hhEv⟩ := hdefPost
      obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
      have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
      subst vs0
      have hmapEq : vs.map G1.handles.val = vs.map G.handles.val :=
        List.map_congr_left (fun u hu => forall₂_valOrigin_eq hp1.ghost hfor u hu)
      obtain ⟨⟨r1, self2⟩, q2, happ, hcall⟩ := bind_call_ok hcall
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨r2, hr2, hcall'⟩ := bind_eq_ok hcall'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      obtain ⟨G2, hp2, happPost⟩ := hApplySpine q1 hq1 hp1.inv hhR
        (hspR.mono hp1.ext) (hspH.mono hp1.ext) (hhCl _)
        (fun a ha => hp1.sameD.symm ▸ hargsBel a ha)
        (by rw [hhO]; trivial)
        (fun u hu => by rw [forall₂_valOrigin_eq hp1.ghost hfor u hu]; exact hvsAllow u hu)
        (atCursor_of happ)
      have hp02 := hp1.trans hp2
      cases r1 with
      | Err e =>
        unfold core.result.Result.map at hr2
        cases Result.ok_injective hr2
        exact ⟨G2, hp02, (by receipt)⟩
      | Ok out =>
        unfold core.result.Result.map
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr2
        simp only [bind_ok] at hr2
        cases Result.ok_injective hr2
        obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := happPost
        rw [hhO, LocalOrigin.join_independent_left, hmapEq] at hbU hbEv
        refine ⟨G2, hp02, b, hbR,
          fun k hk => hbSc k ⟨hhCl k, (CVal.Below.neutral_inv hk).2⟩, hbU, ?_⟩
        intro Δ' hL hO
        exact .stepDelta hd hkind hsafe hlen hroot
          (Evidence.mono_locals hp2.ghost.locals hhEv Δ' hL trivial)
          (hbEv Δ' hL hO)

private noncomputable abbrev incrementOperandLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.increment_operand_loop.member

#decompose Leap.Host.Twin.Body.Kernel.nbe.Engine.increment_operand_loop.member IncLoopT.split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))))) =>
    IncLoopT.found
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (full))))) => IncLoopT.scan

#decompose IncLoopT.found IncFoundT.split
  argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full)))))))))) => IncLoopT.publish
  argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (argArg 6 (full)))))) => IncLoopT.number

/-- One scan step of the twin `increment_operand_loop` member. -/
private theorem inc_scanP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun en v wf =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (en, v, wf)))
    {q qs : Cursor pureSignature}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {root : nbe.V} {add : U32} {one cur : nbe.V}
    {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool} {i : U32} {e1 : env.Environment}
    {c1 : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur vOne : CVal} {slCur : nbe.Slot}
    {v1 : nbe.Val}
    {s : nbe.Engine × nbe.V ⊕
      ((nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context) ⊕
      (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine))}
    (hleg : AllReplies (LegalReply cl own) q)
    (hinv : Inv W G Δ en) (hOneR : ReadsVal (EngineRd en) one vOne)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot) (hRootBel : aRoot.Below en.d.val)
    (hRootAllow : (G.handles.val root).Allows Δ)
    (hCurR : ReadsVal (EngineRd en) cur aCur) (hCurBel : aCur.Below en.d.val)
    (hCurAllow : (G.handles.val cur).Allows Δ)
    (hScRC : ScopedBy aRoot.Below aCur) (hURC : UsableBy (G.handles.val root) (G.handles.val cur))
    (hWhnfRC : Evidence W G.locals (G.handles.val root) (.whnf aRoot aCur))
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hgetCur : en.s.vals.val[cur.val]? = some slCur) (hslCurVal : slCur.val = v1)
    (hsvCur : (EngineRd en).slotVal cur = some v1)
    (hs : (IncLoopT.scan (en, root, add, one, cur, pending, stamp_root, i, e1, c1) v1).evalWith cc
      (IncLoopT.scan (en, root, add, one, cur, pending, stamp_root, i, e1, c1) v1).entry q =
        ok (s, qs)) :
    AllReplies (LegalReply cl own) qs ∧
      IncScan W G Δ en root aRoot add one vOne origRoot aOrig i e1 c1 s := by
  unfold IncLoopT.scan at hs
  dsimp only at hs
  cases v1 with
  | Neutral head sp =>
    obtain ⟨idxCur, hidxCur, hs⟩ := bind_lift_ok hs
    have hidxCurEq : idxCur = UScalar.cast .Usize cur := (Result.ok_injective hidxCur).symm
    subst hidxCurEq
    obtain ⟨slot, hslot, hs⟩ := bind_lift_ok hs
    have hslotEq : slot = slCur := by
      have hg := vec_index_usize_eq hslot
      rw [cast_u32_usize_val, hgetCur] at hg
      exact (Option.some.inj hg).symm
    subst hslotEq
    obtain ⟨s1, qs1, hs1, hs_s1⟩ := MBody.evalWith_bind_ok hs
    by_cases hwh : (slot.whnf_or_domain != nbe.NONE) = true
    · rw [evalWith_dite_pos (p := ((slot.whnf_or_domain != nbe.NONE) = true)) hwh] at hs1
      obtain ⟨hs1', hqs1Eq⟩ := MBody.evalWith_lift_ok hs1
      cases Result.ok_injective hs1'
      obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs_s1
      cases Result.ok_injective hs'
      have hne : slot.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hwh
      have hmemoEq : slot.whnfMemo = slot.whnf_or_domain := by
        simp [nbe.Slot.whnfMemo, hslCurVal]
      obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ :=
        hinv.cache.whnf cur slot hgetCur (hmemoEq.symm ▸ hne)
      rw [hmemoEq] at hb0 hu0
      have haEq : a0 = aCur := Reads.functional ha0 hCurR
      subst haEq
      have hevCom : Evidence W G.locals (G.handles.val root) (.whnf aRoot b0) :=
        hWhnfRC.whnf_trans (fun Δ' hL hO => hev0 Δ' hL (hURC Δ' hO))
      exact ⟨by rw [hqsEq, hqs1Eq]; exact hleg,
        Or.inl ⟨en, slot.whnf_or_domain, G, b0, rfl, EnginePost.refl hinv, hb0,
          fun k hk => hsc0 k (hScRC k hk), hu0.trans hURC, hevCom⟩⟩
    · rw [evalWith_dite_neg (p := ((slot.whnf_or_domain != nbe.NONE) = true)) hwh] at hs1
      obtain ⟨s2, qs2, hs2, hs1_s2⟩ := MBody.evalWith_bind_ok hs1
      obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
      have hs2Case := inc_descend hinv hOneR hRootNeu hRootR hCurR hCurBel hCurAllow hScRC hURC
        hWhnfRC hChain hgetCur hslCurVal hsvCur hs2'
      rcases hs2Case with rfl | ⟨root1, cur1, pending1, sr1, rfl, hn⟩
      · obtain ⟨⟨r0, self1⟩, qSt, hstep, hs1_r0⟩ := bind_call_ok hs1_s2
        have hqSt : AllReplies (LegalReply cl own) qSt := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hstep; exact allReplies_suffix (hqs2Eq ▸ hleg)
        obtain ⟨G1, hp1, hstepPost⟩ := hStep qs2 (hqs2Eq ▸ hleg) hinv hCurR hCurBel hCurAllow (atCursor_of hstep)
        cases r0 with
        | Err err =>
          obtain ⟨hs1', hqs1Eq⟩ := MBody.evalWith_lift_ok hs1_r0
          cases Result.ok_injective hs1'
          obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs_s1
          cases Result.ok_injective hs'
          exact ⟨by rw [hqsEq, hqs1Eq]; exact hqSt,
            Or.inr (Or.inr ⟨err, self1, G1, rfl, hp1, hstepPost⟩)⟩
        | Ok opt =>
          cases opt with
          | none =>
            obtain ⟨hs1', hqs1Eq⟩ := MBody.evalWith_lift_ok hs1_r0
            cases Result.ok_injective hs1'
            obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs_s1
            cases Result.ok_injective hs'
            exact ⟨by rw [hqsEq, hqs1Eq]; exact hqSt,
              Or.inl ⟨self1, cur, G1, aCur, rfl, hp1, hCurR.mono hp1.ext, hScRC,
                by rw [hp1.ghost.valOrigin hCurR]; exact hURC,
                Evidence.mono_locals hp1.ghost.locals hWhnfRC⟩⟩
          | some next =>
            obtain ⟨hs1', hqs1Eq⟩ := MBody.evalWith_lift_ok hs1_r0
            cases Result.ok_injective hs1'
            obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs_s1
            cases Result.ok_injective hs'
            obtain ⟨aNext, hNextR, hNextSc, hNextU, hNextEv⟩ := hstepPost
            have hRootO1 : G1.handles.val root = G.handles.val root := hp1.ghost.valOrigin hRootR
            have hWhnfRN : Evidence W G1.locals (G1.handles.val root) (.whnf aRoot aNext) := by
              rw [hRootO1]
              exact (Evidence.mono_locals hp1.ghost.locals hWhnfRC).whnf_trans
                (fun Δ' hL hO => .whnfStep (hNextEv Δ' hL (hURC Δ' hO)) .whnfRefl)
            have hNextAllow : (G1.handles.val next).Allows Δ := hNextU Δ hCurAllow
            exact ⟨by rw [hqsEq, hqs1Eq]; exact hqSt,
              Or.inr (Or.inl ⟨self1, root, next, pending, stamp_root, rfl, G1, aRoot, aNext, hp1,
                by
                  obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hRootNeu
                  obtain ⟨sl1, hg1, hv1'⟩ := neutral_slot_of_val (hp1.ext.vals root (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0]))
                  exact ⟨sl1, hd0, sp0, hg1, hv1'⟩,
                hRootR.mono hp1.ext, hp1.sameD.symm ▸ hRootBel, hRootO1 ▸ hRootAllow,
                hNextR, hNextSc _ (hp1.sameD.symm ▸ hCurBel), hNextAllow,
                fun k hk => hNextSc k (hScRC k hk),
                hRootO1 ▸ (hNextU.trans hURC), hWhnfRN, hChain.mono hp1.ext hp1.ghost⟩)⟩
      · obtain ⟨hs1', hqs1Eq⟩ := MBody.evalWith_lift_ok hs1_s2
        cases Result.ok_injective hs1'
        obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs_s1
        cases Result.ok_injective hs'
        exact ⟨by rw [hqsEq, hqs1Eq, hqs2Eq]; exact hleg,
          Or.inr (Or.inl ⟨en, root1, cur1, pending1, sr1, rfl, hn⟩)⟩
  | _ =>
    obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs'
    exact ⟨hqsEq ▸ hleg, Or.inl ⟨en, cur, G, aCur, rfl, EnginePost.refl hinv, hCurR, hScRC, hURC, hWhnfRC⟩⟩

/-- The twin numeral tail before publishing (`IncNumber`). -/
private theorem inc_numberP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hAsNat : ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.index) q (en, v)))
    {q qn : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en en0 : nbe.Engine} {root : nbe.V}
    {add : U32} {one cur : nbe.V} {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool}
    {i : U32} {e1 : env.Environment} {c1 : synthetic.Context} {vOne : CVal}
    {r0 : core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail}
    {val : Option num_bigint.biguint.BigUint}
    {s : (nbe.Engine × Option num_bigint.biguint.BigUint × Option num_bigint.biguint.BigUint) ⊕
      (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine)}
    (hleg : AllReplies (LegalReply cl own) q)
    (hinv : Inv W G Δ en) (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ) (hNatRes : NatReservedOK W)
    (hs : (IncLoopT.number (en0, root, add, one, cur, pending, stamp_root, i, e1, c1) (r0, en) val).evalWith cc
      (IncLoopT.number (en0, root, add, one, cur, pending, stamp_root, i, e1, c1) (r0, en) val).entry q =
        ok (s, qn)) :
    AllReplies (LegalReply cl own) qn ∧ IncNumber W G Δ en one vOne val s := by
  unfold IncLoopT.number at hs
  dsimp only at hs
  cases val with
  | none =>
    obtain ⟨hsv, hq⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hsv
    exact ⟨hq ▸ hleg, Or.inl ⟨en, G, none, rfl, EnginePost.refl hinv, fun _ h => by cases h⟩⟩
  | some n =>
    obtain ⟨b, -, hs⟩ := bind_lift_ok hs
    cases b with
    | true =>
      rw [evalWith_dite_pos (p := (true = true)) rfl] at hs
      obtain ⟨hsv, hq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hsv
      exact ⟨hq ▸ hleg, Or.inl ⟨en, G, none, rfl, EnginePost.refl hinv, fun _ h => by cases h⟩⟩
    | false =>
      rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs
      obtain ⟨⟨r1, self3⟩, q1, has, hs⟩ := bind_call_ok hs
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ has; exact allReplies_suffix hleg
      obtain ⟨G3, hp3, hpost⟩ := hAsNat q hleg hinv hOneR hOneBel hOneAllow (atCursor_of has)
      obtain ⟨hs, hq⟩ := MBody.evalWith_lift_ok hs
      refine ⟨hq ▸ hq1, ?_⟩
      obtain ⟨s4, hs4, hs⟩ := bind_eq_ok hs
      cases r1 with
      | Err f =>
        cases Result.ok_injective hs4
        cases Result.ok_injective hs
        exact Or.inr ⟨f, self3, G3, rfl, hp3, hpost⟩
      | Ok val1 =>
        obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
        cases val1 with
        | none =>
          cases Result.ok_injective hs5
          cases Result.ok_injective hs4
          cases Result.ok_injective hs
          exact Or.inl ⟨self3, G3, none, rfl, hp3, fun _ h => by cases h⟩
        | some b1 =>
          iterate 7 obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
          split at hs5
          · obtain ⟨⟨f, self4⟩, hov, hs5⟩ := bind_eq_ok hs5
            cases Result.ok_injective hs5
            cases Result.ok_injective hs4
            cases Result.ok_injective hs
            obtain ⟨hpov, hfov⟩ := oversized_nat_post hp3.inv hov
            exact Or.inr ⟨f, self4, G3, rfl, hp3.trans hpov, hfov⟩
          · cases Result.ok_injective hs5
            cases Result.ok_injective hs4
            cases Result.ok_injective hs
            exact Or.inl ⟨self3, G3, some b1, rfl, hp3, fun _ h => by cases h; exact hpost hNatRes⟩

/-- The twin publish step (`inc_publish`). -/
private theorem inc_publishP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hUnfoldBody : ∀ q, AllReplies (LegalReply cl own) q →
      UnfoldBodySpec W (fun en n lvls sp =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold_body.index) q (en, n, lvls, sp)))
    {q qs : Cursor pureSignature}
    {G G1 G3 : Ghost} {Δ : Ctx} {en en0 self1 self3 : nbe.Engine} {root : nbe.V} {add : U32}
    {one cur cur1 : nbe.V} {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool} {i : U32}
    {e1 : env.Environment} {c1 : synthetic.Context} {origRoot : nbe.V} {aOrig aRoot aCur1 vOne : CVal}
    {number increment : Option num_bigint.biguint.BigUint}
    {s : (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context)}
    (hleg : AllReplies (LegalReply cl own) q)
    (hClsAdd : W.ClassIs add .Definition) (hOpAdd : W.natOp add = some .Add)
    (hAuthAdd : W.authorized add)
    (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ)
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hOrigBel : aOrig.Below en.d.val)
    (hOrigAllow : (G.handles.val origRoot).Allows Δ)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot) (hRootBel : aRoot.Below en.d.val)
    (hRootAllow : (G.handles.val root).Allows Δ)
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hp01 : EnginePost W G Δ en self1 G1) (hp13 : EnginePost W G1 Δ self1 self3 G3)
    (hCur1R : ReadsVal (EngineRd self1) cur1 aCur1) (hScRC1 : ScopedBy aRoot.Below aCur1)
    (hURC1 : UsableBy (G.handles.val root) (G1.handles.val cur1))
    (hWhnfRC1 : Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1))
    (hnum : ∀ bu, number = some bu → Evidence W G3.locals (G1.handles.val cur1) (.asNat aCur1 bu.val))
    (hinc : ∀ b, increment = some b → Evidence W G3.locals (G.handles.val one) (.asNat vOne b.val))
    (hs : (IncLoopT.publish (en0, root, add, one, cur, pending, stamp_root, i, e1, c1) (self1, cur1)
      (self3, number, increment)).evalWith cc
      (IncLoopT.publish (en0, root, add, one, cur, pending, stamp_root, i, e1, c1) (self1, cur1)
        (self3, number, increment)).entry q = ok (s, qs)) :
    AllReplies (LegalReply cl own) qs ∧ IncDone W G Δ en add one vOne origRoot aOrig i e1 c1 s := by
  unfold IncLoopT.publish at hs
  dsimp only at hs
  obtain ⟨s5, hs5, hs⟩ := bind_lift_ok hs
  have hp03 := hp01.trans hp13
  have hp35 : EnginePost W G3 Δ self3 { self3 with s := s5 } G3 :=
    inc_stamp (stamp_root := stamp_root) hRootNeu hRootR hp03 (hCur1R.mono hp13.ext) hScRC1
      (by rw [hp13.ghost.valOrigin hCur1R]; exact hURC1)
      (Evidence.mono_locals hp13.ghost.locals hWhnfRC1) hs5
  have hp05 := hp03.trans hp35
  have hp15 := hp13.trans hp35
  obtain ⟨b, hb, hs⟩ := bind_lift_ok hs
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  obtain ⟨s6, q6, hs6, hs⟩ := MBody.evalWith_bind_ok hs
  obtain ⟨hs, hq⟩ := MBody.evalWith_lift_ok hs
  have hRootNat : ∀ bu, number = some bu →
      Evidence W G3.locals (G.handles.val root) (.asNat aRoot bu.val) := fun bu hbu =>
    (Evidence.mono_locals hp13.ghost.locals hWhnfRC1).asNat_of_whnf
      (fun Δ' hL hO => hnum bu hbu Δ' hL (hURC1 Δ' hO))
  have h6 : AllReplies (LegalReply cl own) q6 ∧ IncDone W G Δ en add one vOne origRoot aOrig i e1 c1 s6 := by
    by_cases hemp : pending.val.isEmpty = true
    · rw [evalWith_dite_pos (p := (pending.val.isEmpty = true)) hemp] at hs6
      obtain ⟨hs6v, hq6⟩ := MBody.evalWith_lift_ok hs6
      cases Result.ok_injective hs6v
      refine ⟨hq6 ▸ hleg, ?_⟩
      have hrev : pending.val.reverse = [] := by rw [List.isEmpty_iff.mp hemp]; rfl
      rw [hrev] at hChain
      cases hChain
      refine Or.inl ⟨_, _, rfl, G3, hp05, ?_⟩
      cases number with
      | none => trivial
      | some bu => exact fun Δ' hL hO => hRootNat bu rfl Δ' hL (origin_join_refines_left _ _ Δ' hO)
    · rw [evalWith_dite_neg (p := (pending.val.isEmpty = true)) hemp] at hs6
      obtain ⟨s7, hs7, hs6⟩ := bind_lift_ok hs6
      have hs7' : IncLoop.finish pending self3 number increment s5 = ok s7 := hs7
      unfold IncLoop.finish at hs7'
      have hfinCase : s7 = .inl () ∨ ∃ number1 byN bu self4 p', number = some number1 ∧
          increment = some byN ∧
          ({ self3 with s := s5 } : nbe.Engine).finish_increment_pending number1 byN pending =
            ok (bu, self4, p') ∧ s7 = .inr (.Ok (some bu), self4) := by
        cases number with
        | none => exact Or.inl (Result.ok_injective hs7').symm
        | some number1 =>
          cases increment with
          | none => exact Or.inl (Result.ok_injective hs7').symm
          | some byN =>
            obtain ⟨⟨bu, self4, p'⟩, hfin, hs7'⟩ := bind_eq_ok hs7'
            exact Or.inr ⟨number1, byN, bu, self4, p', rfl, rfl, hfin, (Result.ok_injective hs7').symm⟩
      clear hs7 hs7'
      rcases hfinCase with rfl | ⟨number1, byN, bu, self4, p', rfl, rfl, hfin, rfl⟩
      · obtain ⟨⟨oPop, pending1⟩, hpop, hs6⟩ := bind_lift_ok hs6
        unfold alloc.vec.Vec.pop at hpop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
        dsimp only at hs6
        cases hrev : pending.val.reverse with
        | nil =>
          have hnil : pending.val = [] := List.reverse_eq_nil_iff.mp hrev
          have hlast : pending.val.getLast? = none := by simp [hnil]
          rw [hlast] at hs6
          obtain ⟨hs6v, hq6⟩ := MBody.evalWith_lift_ok hs6
          cases Result.ok_injective hs6v
          exact ⟨hq6 ▸ hleg, Or.inl ⟨_, _, rfl, G3, hp05, trivial⟩⟩
        | cons pPop restP =>
          have hpVal : pending.val = restP.reverse ++ [pPop] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_cons] using this
          have hlast : pending.val.getLast? = some pPop := by rw [hpVal, List.getLast?_concat]
          have hp1Rev : (alloc.vec.Vec.from (pending.val.take (pending.val.length - 1))
              (by have := pending.property; simp; omega)).val.reverse = restP := by
            simp [hpVal]
          rw [hlast] at hs6
          rcases pPop with ⟨operand, application⟩
          obtain ⟨aOp, ls, sp, us, slApp, hOpNeu, hOpR, hgetApp, hslApp, hls, hsp, hAppR, huOpApp,
            hscOpApp, hevOpApp, hRest, hsvApp, hSpR, hSpAllow, hSpBel⟩ :=
            inc_pop_prep hOneR hOneBel hOneAllow hRootR hRootBel hRootAllow hChain hp05 hrev
          obtain ⟨vw2, hvw2, hs6⟩ := bind_lift_ok hs6
          obtain ⟨v3, hv3, hs6⟩ := bind_lift_ok hs6
          obtain ⟨_, _, _, hsv3⟩ := view_val_spec hvw2 hv3
          have hv3Eq : v3 = .Neutral (.Const add ls .Definition) sp := by
            rw [hsv3] at hsvApp; exact Option.some.inj hsvApp
          subst hv3Eq
          obtain ⟨⟨r1, self5⟩, qUnf, hunf, hs6⟩ := bind_call_ok hs6
          have hqUnf : AllReplies (LegalReply cl own) qUnf := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hunf; exact allReplies_suffix hleg
          obtain ⟨G4, hp34, hunfPost⟩ := hUnfoldBody q hleg hp05.inv hls hSpR hsp hSpBel hSpAllow
            (atCursor_of hunf)
          obtain ⟨hs6v, hq6⟩ := MBody.evalWith_lift_ok hs6
          refine ⟨hq6 ▸ hqUnf, ?_⟩
          cases r1 with
          | Err err =>
            cases Result.ok_injective hs6v
            exact Or.inl ⟨_, _, rfl, G4, hp05.trans hp34, hunfPost⟩
          | Ok val1 =>
            obtain ⟨i1, hi1, hs6v⟩ := bind_eq_ok hs6v
            simp only [lift, bind_ok] at hs6v
            obtain ⟨⟨s4, back4⟩, hidx4, hs6v⟩ := bind_eq_ok hs6v
            cases Result.ok_injective hs6v
            obtain ⟨hgetApp4, rfl⟩ := vec_index_mut_u32_ok hidx4
            exact Or.inr ⟨_, operand, _, _, true, rfl,
              inc_after_unfold hOrigR hOrigBel hOrigAllow hp05 hOpNeu hOpR hgetApp hslApp hsp hAppR
                huOpApp hscOpApp hevOpApp hRest hp1Rev hp34 (fun _ h => by subst h; exact hunfPost)
                (fun h => by subst h; rw [nbe_stuck_eq] at hi1; exact (Result.ok_injective hi1).symm)
                (fun _ h => by subst h; exact (Result.ok_injective hi1).symm) hgetApp4⟩
      · obtain ⟨hs6v, hq6⟩ := MBody.evalWith_lift_ok hs6
        cases Result.ok_injective hs6v
        have hOneO : G3.handles.val one = G.handles.val one := hp05.ghost.valOrigin hOneR
        exact ⟨hq6 ▸ hleg, Or.inl ⟨_, _, rfl, inc_finish hClsAdd hOpAdd hAuthAdd hOneR
          (hOneO ▸ hinc byN rfl) hOrigR hRootR hChain hp05 hp15 hURC1 hWhnfRC1
          (hnum number1 rfl) hfin⟩⟩
  obtain ⟨hq6, h6⟩ := h6
  refine ⟨hq ▸ hq6, ?_⟩
  cases s6 <;> cases Result.ok_injective hs <;> exact h6

/-- The twin `increment_operand_loop` member once the scan reached a weak head normal form. -/
private theorem inc_foundP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hNatFromWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.index) q (en, v)))
    (hAsNat : ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.index) q (en, v)))
    (hUnfoldBody : ∀ q, AllReplies (LegalReply cl own) q →
      UnfoldBodySpec W (fun en n lvls sp =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold_body.index) q (en, n, lvls, sp)))
    {qs qs1 : Cursor pureSignature}
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {root : nbe.V} {add : U32}
    {one cur cur1 : nbe.V} {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool} {i : U32}
    {e1 : env.Environment} {c1 : synthetic.Context} {origRoot : nbe.V}
    {aOrig aRoot aCur1 vOne : CVal}
    {s1 : (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × nbe.V × U32 × nbe.V × nbe.V × alloc.vec.Vec (nbe.V × nbe.V) × Bool × U32 ×
        env.Environment × synthetic.Context)}
    (hqsLeg : AllReplies (LegalReply cl own) qs)
    (hinv : Inv W G Δ en)
    (hClsAdd : W.ClassIs add .Definition) (hOpAdd : W.natOp add = some .Add)
    (hAuthAdd : W.authorized add)
    (hOneR : ReadsVal (EngineRd en) one vOne) (hOneBel : vOne.Below en.d.val)
    (hOneAllow : (G.handles.val one).Allows Δ)
    (hOrigR : ReadsVal (EngineRd en) origRoot aOrig) (hOrigBel : aOrig.Below en.d.val)
    (hOrigAllow : (G.handles.val origRoot).Allows Δ)
    (hRootNeu : ∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp)
    (hRootR : ReadsVal (EngineRd en) root aRoot) (hRootBel : aRoot.Below en.d.val)
    (hRootAllow : (G.handles.val root).Allows Δ)
    (hChain : PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse)
    (hp01 : EnginePost W G Δ en self1 G1) (hCur1R : ReadsVal (EngineRd self1) cur1 aCur1)
    (hScRC1 : ScopedBy aRoot.Below aCur1)
    (hURC1 : UsableBy (G.handles.val root) (G1.handles.val cur1))
    (hWhnfRC1 : Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1))
    (hs1 : (IncLoopT.found (en, root, add, one, cur, pending, stamp_root, i, e1, c1)
      (self1, cur1)).evalWith cc
      (IncLoopT.found (en, root, add, one, cur, pending, stamp_root, i, e1, c1) (self1, cur1)).entry
        qs = ok (s1, qs1)) :
    AllReplies (LegalReply cl own) qs1 ∧
      IncDone W G Δ en add one vOne origRoot aOrig i e1 c1 s1 := by
  rw [IncFoundT.split] at hs1
  dsimp only at hs1
  have hNatRes : NatReservedOK W := hinv.world.authorizedNatReserved add hAuthAdd
  obtain ⟨⟨r0, self2⟩, qNat, hnat, hs1⟩ := bind_call_ok hs1
  have hqNat : AllReplies (LegalReply cl own) qNat := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hnat; exact allReplies_suffix hqsLeg
  obtain ⟨G2, hp12, hnatPost⟩ := hNatFromWhnf qs hqsLeg hp01.inv hCur1R
    (hScRC1 _ (hp01.sameD.symm ▸ hRootBel)) (hURC1 Δ hRootAllow) (atCursor_of hnat)
  have hp02 := hp01.trans hp12
  obtain ⟨s2, q2, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
  obtain ⟨hs1v, hq1⟩ := MBody.evalWith_lift_ok hs1
  have h2 : AllReplies (LegalReply cl own) q2 ∧ IncDone W G Δ en add one vOne origRoot aOrig i e1 c1 s2 := by
    cases r0 with
    | Err err =>
      obtain ⟨hs2v, hq2⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2v
      exact ⟨hq2 ▸ hqNat, Or.inl ⟨_, _, rfl, G2, hp02, hnatPost⟩⟩
    | Ok val =>
      obtain ⟨s3, q3, hs3, hs2⟩ := MBody.evalWith_bind_ok hs2
      have hOneO2 : G2.handles.val one = G.handles.val one := hp02.ghost.valOrigin hOneR
      obtain ⟨hq3, hnum3⟩ := inc_numberP hpre hAsNat hqNat hp02.inv (hOneR.mono hp02.ext)
        (hp02.sameD.symm ▸ hOneBel) (hOneO2 ▸ hOneAllow) hNatRes hs3
      obtain ⟨s4, q4, hs4, hs2⟩ := MBody.evalWith_bind_ok hs2
      obtain ⟨hs2v, hq2⟩ := MBody.evalWith_lift_ok hs2
      have h4 : AllReplies (LegalReply cl own) q4 ∧
          IncDone W G Δ en add one vOne origRoot aOrig i e1 c1 s4 := by
        rcases hnum3 with ⟨self3, G3, inc, rfl, hp23, hinc⟩ | ⟨f, self3, G3, rfl, hp23, hf⟩
        · exact inc_publishP hpre hUnfoldBody hq3 hClsAdd hOpAdd hAuthAdd hOneR hOneBel hOneAllow
            hOrigR hOrigBel hOrigAllow hRootNeu hRootR hRootBel hRootAllow hChain hp01 (hp12.trans hp23)
            hCur1R hScRC1 hURC1 hWhnfRC1
            (fun bu hbu => by subst hbu; exact Evidence.mono_locals hp23.ghost.locals (hnatPost hNatRes))
            (fun b hb => hOneO2 ▸ hinc b hb) hs4
        · obtain ⟨hs4v, hq4⟩ := MBody.evalWith_lift_ok hs4
          cases Result.ok_injective hs4v
          exact ⟨hq4 ▸ hq3, Or.inl ⟨_, _, rfl, G3, hp02.trans hp23, hf⟩⟩
      obtain ⟨hq4, h4⟩ := h4
      refine ⟨hq2 ▸ hq4, ?_⟩
      cases s4 <;> cases Result.ok_injective hs2v <;> exact h4
  obtain ⟨hq2, h2⟩ := h2
  refine ⟨hq1 ▸ hq2, ?_⟩
  cases s2 <;> cases Result.ok_injective hs1v <;> exact h2

/-- `increment_operand_loop_step` over the twin's pure member. -/
theorem increment_operand_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun en v wf =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (en, v, wf)))
    (hNatFromWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.index) q (en, v)))
    (hAsNat : ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.index) q (en, v)))
    (hUnfoldBody : ∀ q, AllReplies (LegalReply cl own) q →
      UnfoldBodySpec W (fun en n lvls sp =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold_body.index) q (en, n, lvls, sp)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      IncrementOperandLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.increment_operand_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IncrementOperandLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
        atCursor (fun arg => (incrementOperandLoopMember arg).evalWith cc (incrementOperandLoopMember arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10)) := by
  intro q hleg G Δ en en' root add one cur pending stamp_root i e1 c1 origRoot aOrig aRoot aCur vOne r
    hinv hClsAdd hOpAdd hAuthAdd hOneR hOneBel hOneAllow
    hOrigR hOrigBel hOrigAllow hRootNeu hRootR hRootBel hRootAllow
    hCurR hCurBel hCurAllow hScRC hURC hWhnfRC hChain h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [incrementOperandLoopMember] at hcall
  rw [IncLoopT.split] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨slCur, hgetCur, hslCurVal, hsvCur⟩ := view_val_spec hvw hv1
  obtain ⟨s, qs, hs, hcall_s⟩ := MBody.evalWith_bind_ok hcall
  obtain ⟨hqsLeg, hsCase⟩ := inc_scanP hpre hStep hleg hinv hOneR hRootNeu hRootR hRootBel
    hRootAllow hCurR hCurBel hCurAllow hScRC hURC hWhnfRC hChain hgetCur hslCurVal hsvCur hs
  obtain ⟨s1, qs1, hs1, hcall_s1⟩ := MBody.evalWith_bind_ok hcall_s
  have hs1Case : AllReplies (LegalReply cl own) qs1 ∧
      IncDone W G Δ en add one vOne origRoot aOrig i e1 c1 s1 := by
    rcases hsCase with ⟨self1, cur1, G1, aCur1, rfl, hp01, hCur1R, hScRC1, hURC1, hWhnfRC1⟩ |
        ⟨en1, root1, cur1, pending1, sr1, rfl, hn⟩ | ⟨err, self1, G1, rfl, hp01, hf01⟩
    · exact inc_foundP hpre hNatFromWhnf hAsNat hUnfoldBody hqsLeg hinv hClsAdd hOpAdd hAuthAdd hOneR
        hOneBel hOneAllow hOrigR hOrigBel hOrigAllow hRootNeu hRootR hRootBel hRootAllow
        hChain hp01 hCur1R hScRC1 hURC1 hWhnfRC1 hs1
    · obtain ⟨hs1', hqs1Eq⟩ := MBody.evalWith_lift_ok hs1
      cases Result.ok_injective hs1'
      exact ⟨hqs1Eq ▸ hqsLeg, Or.inr ⟨en1, root1, cur1, pending1, sr1, rfl, hn⟩⟩
    · obtain ⟨hs1', hqs1Eq⟩ := MBody.evalWith_lift_ok hs1
      cases Result.ok_injective hs1'
      exact ⟨hqs1Eq ▸ hqsLeg, Or.inl ⟨_, _, rfl, G1, hp01, hf01⟩⟩
  obtain ⟨hqs1Leg, hs1Case⟩ := hs1Case
  rcases hs1Case with ⟨r', en'', rfl, hpost⟩ | ⟨en1, root1, cur1, pending1, sr1, rfl, hn⟩
  · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall_s1
    cases Result.ok_injective hcall'
    exact hpost
  · exact inc_loop_next (hLoop qs1 hqs1Leg) (sr1 := sr1) (i := i) (e := e1) (c := c1) hClsAdd
      hOpAdd hAuthAdd hOneR hOneBel hOneAllow hOrigR hOrigBel hOrigAllow hn
      (atCursor_of (MBody.evalWith_call_ok hcall_s1))

private noncomputable abbrev incrementOperandMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.increment_operand.member

/-- `increment_operand_step` over the twin's pure member. -/
theorem increment_operand_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      IncrementOperandLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.increment_operand_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IncrementOperandSpec W (fun en root add one =>
        atCursor (fun arg => (incrementOperandMember arg).evalWith cc (incrementOperandMember arg).entry) q (en, root, add, one)) := by
  intro q hleg G Δ en en' root add one aRoot vOne r hinv hClsAdd hOpAdd hAuthAdd
    hOneR hOneBel hOneAllow hRootNeu hRootR hRootBel hRootAllow h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [incrementOperandMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.increment_operand.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨_, _, hcall⟩ := bind_lift_ok hcall
  obtain ⟨s, hs, hcall⟩ := bind_lift_ok hcall
  have hPendNil : (alloc.vec.Vec.new (nbe.V × nbe.V)).val.reverse = [] := rfl
  exact hLoop q hleg hinv hClsAdd hOpAdd hAuthAdd
    hOneR hOneBel hOneAllow
    hRootR hRootBel hRootAllow hRootNeu hRootR hRootBel hRootAllow
    hRootR hRootBel hRootAllow (fun _ hk => hk) (fun _ h => h)
    (fun _ _ _ => .whnfRefl) (hPendNil ▸ .nil) (atCursor_of (MBody.evalWith_call_ok hcall))

private noncomputable abbrev nativeOperandsMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.native_operands.member

/-- `native_operands_step` over the twin's pure member. -/
theorem native_operands_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hAsNat : ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.index) q (en, v)))
    (hInc : ∀ q, AllReplies (LegalReply cl own) q →
      IncrementOperandSpec W (fun en root add one =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.increment_operand.index) q (en, root, add, one))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NativeOperandsSpec W (fun en op n v0 v1 whnfFlag =>
        atCursor (fun arg => (nativeOperandsMember arg).evalWith cc (nativeOperandsMember arg).entry) q
          (en, op, n, v0, v1, whnfFlag)) := by
  intro q hleg G Δ en en' op n v0 v1 a0 a1 whnfFlag r
    hinv hclass hop hauth hread0 hbelow0 hallow0 hread1 hbelow1 hallow1 h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [nativeOperandsMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.native_operands.member.eq_body] at h
  dsimp only at h
  have hreserved : NatReservedOK W := hinv.world.authorizedNatReserved n hauth
  obtain ⟨isAdd, hisAdd, h⟩ := bind_lift_ok h
  obtain ⟨choice, qCh, hchoice, h⟩ := MBody.evalWith_bind_ok h
  have hqCh : AllReplies (LegalReply cl own) qCh := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hchoice; exact allReplies_suffix hleg
  have choicePost : choice = .inl () ∨
      (∃ en2 G2 err, choice = .inr (.inl (.Err err, en2)) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err) ∨
      (∃ en2 G2 left, choice = .inr (.inr (en2, left)) ∧ EnginePost W G Δ en en2 G2 ∧
        ∀ x, left = some x →
          Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1)) (.asNat a0 x.val)) := by
    by_cases hadd : isAdd = true
    · rw [evalWith_dite_pos (p := (isAdd = true)) hadd] at hchoice
      obtain ⟨s1, q1, hs1, hchoice⟩ := MBody.evalWith_bind_ok hchoice
      obtain ⟨hchoice, -⟩ := MBody.evalWith_lift_ok hchoice
      have h1 : s1 = .inl () ∨
          (∃ en2 G2 err, s1 = .inr (.inl (.Err err, en2)) ∧ EnginePost W G Δ en en2 G2 ∧
            FailureIn W G2 Δ en2 err) ∨
          (∃ en2 G2 left, s1 = .inr (.inr (en2, left)) ∧ EnginePost W G Δ en en2 G2 ∧
            ∀ x, left = some x →
              Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1)) (.asNat a0 x.val)) := by
        cases whnfFlag with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
          exact .inl (Result.ok_injective (MBody.evalWith_lift_ok hs1).1).symm
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
          obtain ⟨fast, qF, hfast, hs1⟩ := MBody.evalWith_bind_ok hs1
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          have hf : fast = .inl () ∨
              (∃ en2 G2 err, fast = .inr (.inl (.Err err, en2)) ∧ EnginePost W G Δ en en2 G2 ∧
                FailureIn W G2 Δ en2 err) ∨
              (∃ en2 G2 left, fast = .inr (.inr (en2, left)) ∧ EnginePost W G Δ en en2 G2 ∧
                ∀ x, left = some x →
                  Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1))
                    (.asNat a0 x.val)) := by
            by_cases hprobe : core.option.Option.is_none en.probe = true
            · rw [evalWith_dite_pos (p := (core.option.Option.is_none en.probe = true)) hprobe] at hfast
              obtain ⟨view, hview, hfast⟩ := bind_lift_ok hfast
              obtain ⟨slotVal, hslotVal, hfast⟩ := bind_lift_ok hfast
              obtain ⟨isRec, hisRec, hfast⟩ := bind_lift_ok hfast
              by_cases hrec : isRec = true
              · rw [evalWith_dite_pos (p := (isRec = true)) hrec] at hfast
                obtain ⟨slot, hslot, hvalue, _⟩ := view_val_spec hview hslotVal
                have hneutral : ∃ hd sp, slot.val = .Neutral hd sp := by
                  cases hhead' : slotVal with
                  | Neutral hd sp => exact ⟨hd, sp, hvalue.trans hhead'⟩
                  | _ => rw [hhead', hrec] at hisRec; cases Result.ok_injective hisRec
                obtain ⟨hd, sp, hslotValue⟩ := hneutral
                obtain ⟨⟨left, en2⟩, qInc, hinc, hfast⟩ := bind_call_ok hfast
                obtain ⟨G2, hp12, hleft⟩ := hInc q hleg hinv hclass
                  (nat_op_eq_add (hadd ▸ hisAdd) ▸ hop) hauth
                  hread1 hbelow1 hallow1
                  ⟨slot, hd, sp, hslot, hslotValue⟩
                  hread0 hbelow0 hallow0 (atCursor_of hinc)
                obtain ⟨hfast, -⟩ := MBody.evalWith_lift_ok hfast
                cases left with
                | Err err =>
                  cases Result.ok_injective hfast
                  exact .inr (.inl ⟨en2, G2, err, rfl, hp12, hleft⟩)
                | Ok opt =>
                  cases Result.ok_injective hfast
                  refine .inr (.inr ⟨en2, G2, opt, rfl, hp12, fun x hx => ?_⟩)
                  subst hx
                  exact hleft
              · rw [evalWith_dite_neg (p := (isRec = true)) hrec] at hfast
                exact .inl (Result.ok_injective (MBody.evalWith_lift_ok hfast).1).symm
            · rw [evalWith_dite_neg (p := (core.option.Option.is_none en.probe = true)) hprobe] at hfast
              exact .inl (Result.ok_injective (MBody.evalWith_lift_ok hfast).1).symm
          rcases hf with rfl | ⟨en2, G2, err, rfl, hp, hfl⟩ | ⟨en2, G2, left, rfl, hp, hl⟩
          · exact .inl (Result.ok_injective hs1).symm
          · cases Result.ok_injective hs1
            exact .inr (.inl ⟨en2, G2, err, rfl, hp, hfl⟩)
          · cases Result.ok_injective hs1
            exact .inr (.inr ⟨en2, G2, left, rfl, hp, hl⟩)
      rcases h1 with rfl | ⟨en2, G2, err, rfl, hp, hfl⟩ | ⟨en2, G2, left, rfl, hp, hl⟩
      · exact .inl (Result.ok_injective hchoice).symm
      · cases Result.ok_injective hchoice
        exact .inr (.inl ⟨en2, G2, err, rfl, hp, hfl⟩)
      · cases Result.ok_injective hchoice
        exact .inr (.inr ⟨en2, G2, left, rfl, hp, hl⟩)
    · rw [evalWith_dite_neg (p := (isAdd = true)) hadd] at hchoice
      exact .inl (Result.ok_injective (MBody.evalWith_lift_ok hchoice).1).symm
  obtain ⟨s1, qS, hs1, h⟩ := MBody.evalWith_bind_ok h
  have leftPost : AllReplies (LegalReply cl own) qS ∧
      ((∃ en2 G2 err, s1 = .inr (.Err err, en2) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err) ∨
      (∃ en2 G2 left, s1 = .inl (en2, left) ∧ EnginePost W G Δ en en2 G2 ∧
        ∀ x, left = some x →
          Evidence W G2.locals ((G.handles.val v0).join (G.handles.val v1)) (.asNat a0 x.val))) := by
    rcases choicePost with rfl | ⟨en2, G2, err, rfl, hp, hfl⟩ | ⟨en2, G2, left, rfl, hp, hl⟩
    · obtain ⟨⟨left, en2⟩, qL, hleft, hs1⟩ := bind_call_ok hs1
      have hqL : AllReplies (LegalReply cl own) qL := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hleft; exact allReplies_suffix hqCh
      obtain ⟨G2, hp02, hl⟩ := hAsNat qCh hqCh hinv hread0 hbelow0 hallow0 (atCursor_of hleft)
      obtain ⟨hs1, hq⟩ := MBody.evalWith_lift_ok hs1
      refine ⟨hq ▸ hqL, ?_⟩
      cases left with
      | Err err =>
        cases Result.ok_injective hs1
        exact .inl ⟨en2, G2, err, rfl, hp02, hl⟩
      | Ok opt =>
        cases Result.ok_injective hs1
        refine .inr ⟨en2, G2, opt, rfl, hp02, fun x hx => ?_⟩
        subst hx
        exact fun Δ' hlocals hallow => hl hreserved Δ' hlocals (origin_join_refines_left _ _ Δ' hallow)
    · obtain ⟨hs1, hq⟩ := MBody.evalWith_lift_ok hs1
      cases Result.ok_injective hs1
      exact ⟨hq ▸ hqCh, .inl ⟨en2, G2, err, rfl, hp, hfl⟩⟩
    · obtain ⟨hs1, hq⟩ := MBody.evalWith_lift_ok hs1
      cases Result.ok_injective hs1
      exact ⟨hq ▸ hqCh, .inr ⟨en2, G2, left, rfl, hp, hl⟩⟩
  obtain ⟨hqS, leftPost⟩ := leftPost
  rcases leftPost with ⟨en2, G2, err, rfl, hp02, hfl⟩ | ⟨en2, G2, left, rfl, hp02, hl⟩
  · obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G2, hp02, hfl⟩
  · have horigin1 := hp02.ghost.valOrigin hread1
    cases left with
    | none =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G2, hp02, trivial⟩
    | some x =>
      obtain ⟨⟨right, en3⟩, qR, hright, h⟩ := bind_call_ok h
      obtain ⟨G3, hp23, rightPost⟩ := hAsNat qS hqS hp02.inv (hread1.mono hp02.ext)
        (hp02.sameD.symm ▸ hbelow1) (horigin1 ▸ hallow1) (atCursor_of hright)
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      cases right with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G3, hp02.trans hp23, rightPost⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨pair, hpair, h'⟩ := bind_eq_ok h'
          cases Result.ok_injective (show Result.ok none = Result.ok pair from hpair)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G3, hp02.trans hp23, trivial⟩
        | some y =>
          obtain ⟨pair, hpair, h'⟩ := bind_eq_ok h'
          simp only [core.option.Option.map_some,
            nbe.Engine.native_operands.closure.Insts.CoreOpsFunctionFnOnceTupleBigUintPairBigUintBigUint,
            nbe.Engine.native_operands.closure.Insts.CoreOpsFunctionFnOnceTupleBigUintPairBigUintBigUint.call_once] at hpair
          obtain ⟨_, hvalue, hpair⟩ := bind_eq_ok hpair
          cases Result.ok_injective hvalue
          cases Result.ok_injective hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G3, hp02.trans hp23, Evidence.mono_locals hp23.ghost.locals (hl x rfl),
            horigin1 ▸ rightPost hreserved⟩

private theorem native_finish_boolP {W G0 G2 Δ} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    {en en2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {v0 v1 : nbe.V}
    {op : native.Op} {x y : Nat} {yes : Bool}
    {r : core.result.Result (Option nbe.V) nbe.Fail} {q rest : Cursor pureSignature}
    {s2 : nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
      core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine}
    (hKnownSrc : ∀ {G Δ} q en o nm, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en o nm).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en o nm).entry q = ok (v, mid) →
        nbe.Engine.impl.known en o nm = ok v)
    (hNamedSrc : ∀ {G Δ} q en n ls, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n ls).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n ls).entry q = ok (v, mid) →
        nbe.Engine.named en n ls = ok v)
    (hq : AllReplies (LegalReply cl own) q)
    (hp02 : EnginePost W G0 Δ en en2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a0 x))
    (hEv1 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a1 y))
    (hTrue : yes = true → ∀ b c, W.ReservedSafe W.known.bool_true b → W.Named b [] c →
      NativeResult W op x y c)
    (hFalse : yes = false → ∀ b c, W.ReservedSafe W.known.bool_false b → W.Named b [] c →
      NativeResult W op x y c)
    (hcall : (if _ : yes = true then
        (MBody.ofBody (I := Fin 147) (In := In) (Out := Out)
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en2 en2.known.bool_true (toStr "Bool.true"))).bind
        fun p => core.result.Result.rec
          (fun val1 => (MBody.lift (lift (Array.to_slice (Std.Array.empty Std.U32)))).bind
            fun s3 => (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.named p.2 val1 s3)).bind
              fun p2 => MBody.lift (ok (Sum.inr (core.result.Result.Ok (some p2.1), p2.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine))))
          (fun e => MBody.lift (ok (Sum.inr (core.result.Result.Err e, p.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)))) p.1
      else
        (MBody.ofBody (I := Fin 147) (In := In) (Out := Out)
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en2 en2.known.bool_false (toStr "Bool.false"))).bind
        fun p => core.result.Result.rec
          (fun val1 => (MBody.lift (lift (Array.to_slice (Std.Array.empty Std.U32)))).bind
            fun s3 => (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.named p.2 val1 s3)).bind
              fun p2 => MBody.lift (ok (Sum.inr (core.result.Result.Ok (some p2.1), p2.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine))))
          (fun e => MBody.lift (ok (Sum.inr (core.result.Result.Err e, p.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)))) p.1).evalWith cc
      (if _ : yes = true then
        (MBody.ofBody (I := Fin 147) (In := In) (Out := Out)
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en2 en2.known.bool_true (toStr "Bool.true"))).bind
        fun p => core.result.Result.rec
          (fun val1 => (MBody.lift (lift (Array.to_slice (Std.Array.empty Std.U32)))).bind
            fun s3 => (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.named p.2 val1 s3)).bind
              fun p2 => MBody.lift (ok (Sum.inr (core.result.Result.Ok (some p2.1), p2.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine))))
          (fun e => MBody.lift (ok (Sum.inr (core.result.Result.Err e, p.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)))) p.1
      else
        (MBody.ofBody (I := Fin 147) (In := In) (Out := Out)
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en2 en2.known.bool_false (toStr "Bool.false"))).bind
        fun p => core.result.Result.rec
          (fun val1 => (MBody.lift (lift (Array.to_slice (Std.Array.empty Std.U32)))).bind
            fun s3 => (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.named p.2 val1 s3)).bind
              fun p2 => MBody.lift (ok (Sum.inr (core.result.Result.Ok (some p2.1), p2.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine))))
          (fun e => MBody.lift (ok (Sum.inr (core.result.Result.Err e, p.2) :
                (nbe.Engine × native.Op × num_bigint.biguint.BigUint ⊕
                core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)))) p.1).entry q = ok (s2, rest))
    (hk : ∀ p, s2 = .inr p → p = (r, en')) :
    NativeArithPost W G0 Δ en en' n us a0 a1 v0 v1 r := by
  cases yes with
  | true =>
    rw [evalWith_dite_pos (p := (true = true)) rfl] at hcall
    obtain ⟨⟨r1, en3⟩, q1, hr1T, hcall⟩ := bind_body_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hr1T; exact allReplies_suffix hq
    have hr1 := hKnownSrc q en2 en2.known.bool_true (toStr "Bool.true") hp02.inv hq _ _ hr1T
    obtain ⟨hp3, hok3⟩ := hp02.inv.of_known hr1
    cases r1 with
    | Err e =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall').symm)
      exact ⟨G2, hp02.trans hp3, (by receipt)⟩
    | Ok val1 =>
      have hen3 : en3 = en2 := hok3 val1 rfl
      subst en3
      obtain ⟨s3, hs3, hcall⟩ := bind_lift_ok hcall
      obtain ⟨⟨v3, self3⟩, q2, hnmT, hcall⟩ := bind_body_ok hcall
      have hnm := hNamedSrc q1 en2 val1 s3 hp02.inv hq1 _ _ hnmT
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall').symm)
      have hs3Eq : s3 = Array.to_slice (Std.Array.empty Std.U32) := (Result.ok_injective hs3).symm
      subst hs3Eq
      have hRes := hp02.inv.world.knownReserved en2.known.bool_true (toStr "Bool.true") val1 en2
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr1
      rw [hp02.inv.world.known] at hRes
      obtain ⟨G3, cB, hp23, hFitsB, hv3R, hv3O⟩ :=
        Inv.of_named_empty hp02.inv array_empty_to_slice_val_da hnm
      refine ⟨G3, hp02.trans hp23, .neutral (.const val1 [] cB) [], hv3R,
        fun _ => .neutral .const (fun _ h => by cases h), hv3O, ?_⟩
      simp only [List.map_cons, List.map_nil, origin_joinList_pair]
      intro Δ' hL hO
      exact .stepNative hCls hOp hAuth
        (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
        (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO)
        (hTrue rfl val1 _ hRes ⟨cB, hFitsB, rfl⟩)
  | false =>
    rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hcall
    obtain ⟨⟨r1, en3⟩, q1, hr1T, hcall⟩ := bind_body_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hr1T; exact allReplies_suffix hq
    have hr1 := hKnownSrc q en2 en2.known.bool_false (toStr "Bool.false") hp02.inv hq _ _ hr1T
    obtain ⟨hp3, hok3⟩ := hp02.inv.of_known hr1
    cases r1 with
    | Err e =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall').symm)
      exact ⟨G2, hp02.trans hp3, (by receipt)⟩
    | Ok val1 =>
      have hen3 : en3 = en2 := hok3 val1 rfl
      subst en3
      obtain ⟨s3, hs3, hcall⟩ := bind_lift_ok hcall
      obtain ⟨⟨v3, self3⟩, q2, hnmT, hcall⟩ := bind_body_ok hcall
      have hnm := hNamedSrc q1 en2 val1 s3 hp02.inv hq1 _ _ hnmT
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk _ (Result.ok_injective hcall').symm)
      have hs3Eq : s3 = Array.to_slice (Std.Array.empty Std.U32) := (Result.ok_injective hs3).symm
      subst hs3Eq
      have hRes := hp02.inv.world.knownReserved en2.known.bool_false (toStr "Bool.false") val1 en2
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hr1
      rw [hp02.inv.world.known] at hRes
      obtain ⟨G3, cB, hp23, hFitsB, hv3R, hv3O⟩ :=
        Inv.of_named_empty hp02.inv array_empty_to_slice_val_da hnm
      refine ⟨G3, hp02.trans hp23, .neutral (.const val1 [] cB) [], hv3R,
        fun _ => .neutral .const (fun _ h => by cases h), hv3O, ?_⟩
      simp only [List.map_cons, List.map_nil, origin_joinList_pair]
      intro Δ' hL hO
      exact .stepNative hCls hOp hAuth
        (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
        (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO)
        (hFalse rfl val1 _ hRes ⟨cB, hFitsB, rfl⟩)

private noncomputable abbrev nativeArithmeticMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.native_arithmetic.member

/-- `native_arithmetic_step` over the twin's pure member. -/
theorem native_arithmetic_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hNameSrc : ∀ {G Δ en} q vw n, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.View.name vw n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.name vw n).entry q = ok (v, mid) →
        nbe.View.name vw n = ok v)
    (hKnownSrc : ∀ {G Δ} q en o nm, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en o nm).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en o nm).entry q = ok (v, mid) →
        nbe.Engine.impl.known en o nm = ok v)
    (hNamedSrc : ∀ {G Δ} q en n ls, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n ls).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n ls).entry q = ok (v, mid) →
        nbe.Engine.named en n ls = ok v)
    (hNativeOperands : ∀ q, AllReplies (LegalReply cl own) q →
      NativeOperandsSpec W (fun en op n v0 v1 whnfFlag =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.native_operands.index) q
          (en, op, n, v0, v1, whnfFlag))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NativeArithmeticSpec W (fun en n sp whnfFlag =>
        atCursor (fun arg => (nativeArithmeticMember arg).evalWith cc (nativeArithmeticMember arg).entry) q
          (en, n, sp, whnfFlag)) := by
  intro q hleg G Δ en en' n sp whnfFlag us args vs r hinv hspR hspH hargsBel hCls hvsAllow h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [nativeArithmeticMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.native_arithmetic.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨off, qOff, hoffT, hcall⟩ := bind_body_ok hcall
  have hqOff : AllReplies (LegalReply cl own) qOff := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hoffT; exact allReplies_suffix hleg
  cases off with
  | true =>
    rw [evalWith_dite_pos (p := (true = true)) rfl] at hcall
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  | false =>
  rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨iLen, hiLen, hcall⟩ := bind_lift_ok hcall
  by_cases hne2 : (iLen != 2#u32) = true
  · rw [evalWith_dite_pos (p := ((iLen != 2#u32) = true)) hne2] at hcall
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  · rw [evalWith_dite_neg (p := ((iLen != 2#u32) = true)) hne2] at hcall
    have hiLen2 : iLen = 2#u32 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne2)
    have hvsLen : vs.length = 2 := by
      have := view_spine_len_spec hvw hspH hiLen
      rw [hiLen2] at this; exact this.symm
    obtain ⟨vw2, hvw2, hcall⟩ := bind_lift_ok hcall
    have hvwEq : vw2 = vw := (Result.ok_injective (hvw.symm.trans hvw2)).symm
    subst vw2
    obtain ⟨sName, qNm, hsNameT, hcall⟩ := bind_body_ok hcall
    have hqNm : AllReplies (LegalReply cl own) qNm := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hsNameT; exact allReplies_suffix hqOff
    have hsName := hNameSrc qOff vw n hinv hvw hqOff _ _ hsNameT
    obtain ⟨oOp, hoOp, hcall⟩ := bind_lift_ok hcall
    cases oOp with
    | none =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | some op =>
      have hOp : W.natOp n = some op := hinv.world.natOpMatch vw n sName op hvw hsName hoOp
      obtain ⟨oAuth, hoAuth, hcall⟩ := bind_lift_ok hcall
      cases oAuth with
      | none =>
        obtain ⟨demand, _, hcall⟩ := bind_lift_ok hcall
        cases demand with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hcall
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hcall
          obtain ⟨budget, _, hcall⟩ := bind_lift_ok hcall
          obtain ⟨⟨answer, next⟩, qHb, hbeatT, hcall⟩ := bind_body_ok hcall
          have hp : EnginePost W G Δ en { en with wanted := some n, budget := budget } G :=
            hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
          unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat at hbeatT
          obtain ⟨⟨rb, b'⟩, qB, hbeatInner, hbeatRest⟩ := body_bind_ok hbeatT
          obtain ⟨hbLift, _⟩ := body_lift_ok hbeatRest
          cases rb with
          | Ok _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbLift)
            obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            have hhbPost : EnginePost W G Δ { en with wanted := some n, budget := budget }
                { en with wanted := some n, budget := b' } G :=
              hp.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp.inv.trialEvals
            exact ⟨G, hp.trans hhbPost, trivial⟩
          | Err err =>
            obtain ⟨⟨f0, e1⟩, hfail, hbLift⟩ := bind_eq_ok hbLift
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbLift)
            obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            have hpB : EnginePost W G Δ { en with wanted := some n, budget := budget }
                { en with wanted := some n, budget := b' } G :=
              hp.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp.inv.trialEvals
            exact ⟨G, (hp.trans hpB).trans (EnginePost.of_fail hpB.inv hfail), FailureIn.of_plain (fail_from_diag_plain hfail)⟩
      | some authorized =>
        cases authorized with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hcall
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | true =>
        rw [evalWith_dite_pos (p := (true = true)) rfl] at hcall
        have hAuth : W.authorized n := hinv.extra.native n true (hashmap_get_mem_u32 hoAuth) rfl op hOp
        obtain ⟨vw3, hvw3, hcall⟩ := bind_lift_ok hcall
        have hvw3Eq : vw3 = vw := (Result.ok_injective (hvw.symm.trans hvw3)).symm
        subst vw3
        obtain ⟨argsSl, hargsSl, hcall⟩ := bind_lift_ok hcall
        obtain ⟨arg0, harg0, hcall⟩ := bind_lift_ok hcall
        obtain ⟨arg1, harg1, hcall⟩ := bind_lift_ok hcall
        obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
        have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
        subst hvsEq
        obtain ⟨x0, x1, hvsPair⟩ := list_len_two_elim hvsLen
        subst hvsPair
        have hslArgsEq : argsSl.val = [x0, x1] := view_args_spec hvw hspH hargsSl
        have hx0 : arg0 = x0 := slice_index_0_2 hslArgsEq harg0
        have hx1 : arg1 = x1 := slice_index_1_2 hslArgsEq harg1
        subst hx0; subst hx1
        cases hfor with
        | cons hArg0R hfor1 =>
          cases hfor1 with
          | cons hArg1R hfor2 =>
            cases hfor2 with
            | nil =>
              rename_i a0 a1
              have hA0Bel : a0.Below en.d.val := hargsBel a0 (by simp)
              have hA1Bel : a1.Below en.d.val := hargsBel a1 (by simp)
              have hA0Allow : (G.handles.val arg0).Allows Δ := hvsAllow arg0 (by simp)
              have hA1Allow : (G.handles.val arg1).Allows Δ := hvsAllow arg1 (by simp)
              obtain ⟨⟨en0, isOpen⟩, hclosed, hcall⟩ := bind_lift_ok hcall
              have hp0 : EnginePost W G Δ en en0 G := by
                by_cases he : en.eager = true
                · simp only [he, ↓reduceIte] at hclosed
                  cases Result.ok_injective hclosed
                  exact EnginePost.refl hinv
                · simp only [he] at hclosed
                  obtain ⟨⟨closed0, en1⟩, hclose0, hclosed⟩ := bind_eq_ok hclosed
                  have hp1 := (hinv.of_closed hclose0).1
                  cases closed0 with
                  | false =>
                    obtain ⟨⟨middle, _⟩, hmiddle, hclosed⟩ := bind_eq_ok hclosed
                    cases Result.ok_injective hmiddle
                    cases Result.ok_injective hclosed
                    exact hp1
                  | true =>
                    obtain ⟨⟨middle, b⟩, hmiddle, hclosed⟩ := bind_eq_ok hclosed
                    obtain ⟨⟨closed1, en2⟩, hclose1, hmiddle⟩ := bind_eq_ok hmiddle
                    cases Result.ok_injective hmiddle
                    cases Result.ok_injective hclosed
                    exact hp1.trans (hp1.inv.of_closed hclose1).1
              obtain ⟨probed, _, hcall⟩ := bind_lift_ok hcall
              obtain ⟨budget, _, hcall⟩ := bind_lift_ok hcall
              have hpProbe := hp0.trans (Inv.withProbe hp0.inv budget)
              obtain ⟨⟨operands, en1⟩, qOp, hoperands, hcall⟩ := bind_call_ok hcall
              have hqOp : AllReplies (LegalReply cl own) qOp := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hoperands; exact allReplies_suffix hqNm
              obtain ⟨G2, hp1, hOper⟩ := hNativeOperands qNm hqNm hpProbe.inv hCls hOp hAuth
                (hArg0R.mono hpProbe.ext) (hpProbe.sameD.symm ▸ hA0Bel)
                (hpProbe.ghost.valOrigin hArg0R ▸ hA0Allow)
                (hArg1R.mono hpProbe.ext) (hpProbe.sameD.symm ▸ hA1Bel)
                (hpProbe.ghost.valOrigin hArg1R ▸ hA1Allow) (atCursor_of hoperands)
              have hp01 := hpProbe.trans hp1
              obtain ⟨choice, hchoice, hcall⟩ := bind_lift_ok hcall
              have hchoicePost :
                  (∃ next, choice = .inl next ∧ EnginePost W G2 Δ en1 next G2 ∧ next.failure = en1.failure) ∨
                  (∃ next, choice = .inr (.Ok none, next) ∧ EnginePost W G2 Δ en1 next G2) := by
                cases probed with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hchoice
                  cases Result.ok_injective hchoice
                  exact .inl ⟨en1, rfl, EnginePost.refl hp1.inv, rfl⟩
                | true =>
                  simp only [↓reduceIte] at hchoice
                  obtain ⟨⟨aborted, reset⟩, _, hchoice⟩ := bind_eq_ok hchoice
                  have hpAborted := hp1.inv.withProbeAborted none reset
                  cases aborted with
                  | false =>
                    cases Result.ok_injective hchoice
                    exact .inl ⟨_, rfl, hpAborted, rfl⟩
                  | true =>
                    cases Result.ok_injective hchoice
                    exact .inr ⟨_, rfl, hpAborted.trans (EnginePost.of_failure hpAborted.inv)⟩
              rcases hchoicePost with ⟨self2, rfl, hp2, hfail⟩ | ⟨_, rfl, hp2⟩
              · have hp02 := hp01.trans hp2
                cases operands with
                | Err err =>
                  obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                  exact ⟨G2, hp02, hOper.post hp2 hfail⟩
                | Ok pair =>
                  cases pair with
                  | none =>
                    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                    exact ⟨G2, hp02, trivial⟩
                  | some p =>
                    obtain ⟨a, b⟩ := p
                    obtain ⟨left, right⟩ := hOper
                    have hEv0 := left
                    have hEv1 : Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1))
                        (.asNat a1 b.val) := fun Δ' hlocals hallow =>
                      right Δ' hlocals (origin_join_refines_right_of_allows hA0Allow hA1Allow Δ' hallow)
                    obtain ⟨s2, q2, hcall, hk⟩ := MBody.evalWith_bind_ok hcall
                    obtain ⟨hk, -⟩ := MBody.evalWith_lift_ok hk
                    have hinr : ∀ p, s2 = .inr p → p = (r, en') := fun p hs => by
                      subst hs; exact Result.ok_injective hk
                    cases op with
                    | Beq =>
                      obtain ⟨b2, hb2, hcall⟩ := bind_lift_ok hcall
                      have hb2T : b2 = true := by
                        simp [native.Op.Insts.CoreCmpPartialEqOp.eq, native.Op.read_discriminant] at hb2
                        exact hb2
                      subst hb2T
                      obtain ⟨yes, hyes, hcall⟩ := bind_lift_ok hcall
                      simp only [↓reduceIte] at hyes
                      have heqIff := biguint_eq_iff hyes
                      exact native_finish_boolP hKnownSrc hNamedSrc hqOp hp02 hCls hOp hAuth hEv0 hEv1
                        (fun ht b0 c0 hRes hNm => by
                          have hEq : a.val = b.val := heqIff.mp ht
                          simp only [NativeResult, beq_iff_eq, hEq, ↓reduceIte]
                          exact ⟨b0, hRes, hNm⟩)
                        (fun hf b0 c0 hRes hNm => by
                          have hNe : a.val ≠ b.val := fun h => by cases heqIff.mpr h; cases hf
                          simp only [NativeResult, beq_iff_eq, hNe, ↓reduceIte]
                          exact ⟨b0, hRes, hNm⟩) hcall hinr
                    | Ble =>
                      obtain ⟨b2, hb2, hcall⟩ := bind_lift_ok hcall
                      have hb2F : b2 = false := by
                        simp [native.Op.Insts.CoreCmpPartialEqOp.eq, native.Op.read_discriminant] at hb2
                        exact hb2
                      subst hb2F
                      obtain ⟨yes, hyes, hcall⟩ := bind_lift_ok hcall
                      simp only [Bool.false_eq_true, ↓reduceIte] at hyes
                      have hleIff := biguint_le_iff hyes
                      exact native_finish_boolP hKnownSrc hNamedSrc hqOp hp02 hCls hOp hAuth hEv0 hEv1
                        (fun ht b0 c0 hRes hNm => by
                          have hLe : a.val ≤ b.val := hleIff.mp ht
                          simp only [NativeResult, hLe, ↓reduceIte]
                          exact ⟨b0, hRes, hNm⟩)
                        (fun hf b0 c0 hRes hNm => by
                          have hNle : ¬ (a.val ≤ b.val) := fun h => by cases hleIff.mpr h; cases hf
                          simp only [NativeResult, hNle, ↓reduceIte]
                          exact ⟨b0, hRes, hNm⟩) hcall hinr
                    | _ => exact native_compute2 hp02 hCls hOp hAuth hEv0 hEv1 hk (MBody.evalWith_lift_ok hcall).1
              · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                exact ⟨G2, hp01.trans hp2, trivial⟩

private noncomputable abbrev unfoldMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold.member

/-- `unfold_step` over the twin's pure member. -/
theorem unfold_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hNativeArith : ∀ q, AllReplies (LegalReply cl own) q →
      NativeArithmeticSpec W (fun en n sp whnfFlag =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.native_arithmetic.index) q
          (en, n, sp, whnfFlag)))
    (hUnfoldBody : ∀ q, AllReplies (LegalReply cl own) q →
      UnfoldBodySpec W (fun en n lvls sp =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold_body.index) q (en, n, lvls, sp))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnfoldSpec W (fun en n lvls sp whnfFlag =>
        atCursor (fun arg => (unfoldMember arg).evalWith cc (unfoldMember arg).entry) q
          (en, n, lvls, sp, whnfFlag)) := by
  intro q hleg G Δ en en' n lvls sp whnfFlag us args vs r hinv hlvls hspR hspH hargsBel hCls hvsAllow h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [unfoldMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unfold.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨r0, self1⟩, q1, hnat, hcall⟩ := bind_call_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hnat; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hnatPost⟩ := hNativeArith q hleg hinv hspR hspH hargsBel hCls hvsAllow (atCursor_of hnat)
  cases r0 with
  | Err e =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok opt =>
    cases opt with
    | some out =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      obtain ⟨b, hbR, hbCl, hbO, hbEv⟩ := hnatPost
      exact ⟨G1, hp1, b, hbR, fun k _ => hbCl k, by rw [hbO]; exact fun _ _ => trivial, hbEv⟩
    | none =>
      obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
      have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
      subst vs0
      have hmapEq : vs.map G1.handles.val = vs.map G.handles.val :=
        List.map_congr_left (fun u hu => forall₂_valOrigin_eq hp1.ghost hfor u hu)
      obtain ⟨G2, hp2, hubPost⟩ := hUnfoldBody q1 hq1 hp1.inv (hp1.ext.lvls hlvls)
        (hspR.mono hp1.ext) (hspH.mono hp1.ext)
        (fun a ha => hp1.sameD.symm ▸ hargsBel a ha)
        (fun u hu => by rw [forall₂_valOrigin_eq hp1.ghost hfor u hu]; exact hvsAllow u hu)
        (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok opt2 =>
        cases opt2 with
        | none => trivial
        | some out =>
          obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hubPost
          rw [hmapEq] at hbU hbEv
          exact ⟨b, hbR, hbSc, hbU, hbEv⟩

end Layered.Nbe.Physical.PureTrial
