import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.InvBatchE

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem chain_bit {m : U64} {i : Usize} (hi : i.val < 64)
    (h : UScalar.wrapping_shr_UScalar m i &&& 1#u64 ≠ 0#u64) :
    m.val.testBit i.val = true := by
  have hn : (m.val >>> (i.val % 64)) &&& 1 ≠ 0 := by
    intro he
    apply h
    apply UScalar.eq_of_val_eq
    change ((m.bv >>> (i.val % 64)) &&& (1 : BitVec 64)).toNat = 0
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    exact he
  rw [Nat.mod_eq_of_lt hi, Nat.and_one_is_mod] at hn
  rw [← Nat.add_zero i.val, ← Nat.testBit_shiftRight, Nat.testBit_zero]
  exact decide_eq_true (by omega)

private theorem chain_index {en : nbe.Engine} {vw : nbe.View} {sp : U32}
    {vs : List nbe.V} {xs : List CVal} {sl : Slice nbe.V} {a : nbe.V} {i : Usize}
    (hv : nbe.Engine.view en = ok vw) (hs : SpineHandles (EngineRd en) sp vs)
    (hr : List.Forall₂ (ReadsVal (EngineRd en)) vs xs)
    (ha : nbe.View.args vw sp = ok sl) (h : Slice.index_usize sl i = ok a)
    (hi : i.val < xs.length) : ReadsVal (EngineRd en) a xs[i.val] := by
  have hvs : i.val < vs.length := by rw [hr.length_eq]; exact hi
  have hg := slice_index_usize_eq h
  rw [view_args_spec hv hs ha, List.getElem?_eq_getElem hvs, Option.some.injEq] at hg
  rw [← hg]
  exact hr.get hvs hi

private theorem chain_identical {x y : nbe.V}
    (h : core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV x y = ok false) :
    x = y := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · cases Result.ok_injective h
  change ok (decide (x = y)) = ok true at hb
  exact of_decide_eq_true (Result.ok_injective hb)

private theorem chain_absent_loop {W : World} {en : nbe.Engine} {sx sy n : U32}
    {us : List Lvl} {cls : nbe.Class} {mask : U64} {xs ys : List CVal}
    {vs ws : List nbe.V} {i : Usize} {out : Sum nbe.Engine nbe.Engine}
    (hx : SpineHandles (EngineRd en) sx vs) (hy : SpineHandles (EngineRd en) sy ws)
    (rx : List.Forall₂ (ReadsVal (EngineRd en)) vs xs)
    (ry : List.Forall₂ (ReadsVal (EngineRd en)) ws ys)
    (hlen : xs.length = ys.length)
    (hm : ∀ j < 64, mask.val.testBit j = true → AbsentArg W n j)
    (h : nbe.Engine.absent_pair_loop en sx sy mask i = ok out) :
    out = .inl en ∨ (out = .inr en ∧ ∀ Δ,
      Derives W Δ (.spines (.const n us cls) (xs.take i.val) (ys.take i.val)) →
      Derives W Δ (.spines (.const n us cls) xs ys)) := by
  rw [nbe.Engine.absent_pair_loop.eq_1] at h
  obtain ⟨vw, hv, h⟩ := bind_eq_ok h
  obtain ⟨sl, hs, h⟩ := bind_eq_ok h
  have hlen' : sl.val.length = xs.length := by rw [view_args_spec hv hx hs, rx.length_eq]
  by_cases hi : i < sl.len
  · simp only [hi, ↓reduceIte] at h
    have hlt : i.val < sl.val.length := hi
    have hix : i.val < xs.length := hlen' ▸ hlt
    have hiy : i.val < ys.length := hlen ▸ hix
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    obtain ⟨v, hv', h⟩ := bind_eq_ok h
    cases v with
    | inr e =>
      cases u
      · obtain ⟨_, _, hv'⟩ := bind_eq_ok hv'
        obtain ⟨_, _, hv'⟩ := bind_eq_ok hv'
        iterate 4 obtain ⟨_, _, hv'⟩ := bind_eq_ok hv'
        obtain ⟨b, _, hv'⟩ := bind_eq_ok hv'
        cases b <;> cases Result.ok_injective hv'
        exact Or.inl (Result.ok_injective h).symm
      · cases Result.ok_injective hv'
    | inl _ =>
      have harg : xs[i.val] = ys[i.val] ∨ (i.val < 64 ∧ AbsentArg W n i.val) := by
        cases u with
        | inl _ =>
          obtain ⟨vx, hvx, hv'⟩ := bind_eq_ok hv'
          obtain ⟨_, hsx, hv'⟩ := bind_eq_ok hv'
          obtain ⟨a, ha, hv'⟩ := bind_eq_ok hv'
          obtain ⟨vy, hvy, hv'⟩ := bind_eq_ok hv'
          obtain ⟨_, hsy, hv'⟩ := bind_eq_ok hv'
          obtain ⟨b, hb, hv'⟩ := bind_eq_ok hv'
          obtain ⟨ne, hne, hv'⟩ := bind_eq_ok hv'
          cases ne
          · have heq := chain_identical hne
            subst b
            exact .inl ((chain_index hvx hx rx hsx ha hix).functional (chain_index hvy hy ry hsy hb hiy))
          · cases Result.ok_injective hv'
        | inr _ =>
          by_cases h64 : i >= 64#usize
          · simp only [h64, ↓reduceIte] at hu
            cases Result.ok_injective hu
          simp only [h64, ↓reduceIte, lift, bind_ok] at hu
          have hi64 : i.val < 64 := Nat.lt_of_not_ge h64
          refine .inr ⟨hi64, hm _ hi64 (chain_bit hi64 ?_)⟩
          intro heq
          rw [heq] at hu
          simp at hu
      obtain ⟨j, hj, h⟩ := bind_eq_ok h
      have hj' : j.val = i.val + 1 := by
        rw [← Result.ok_injective hj]
        exact Leap.Refinement.Models.usize_wrapping_add_val i (1#usize) (hlt.trans_le sl.property)
      rcases chain_absent_loop (us := us) (cls := cls) hx hy rx ry hlen hm h with hno | ⟨hok, cont⟩
      · exact .inl hno
      refine .inr ⟨hok, fun Δ prev => cont Δ ?_⟩
      rw [hj', List.take_succ_eq_append_getElem hix, List.take_succ_eq_append_getElem hiy]
      rcases harg with heq | ⟨hlt64, hab⟩
      · rw [heq]
        exact .spinesApp (dir := true) prev (fun _ => .convRefl) (fun h => by cases h)
      · have ht := List.length_take_of_le (Nat.le_of_lt hix)
        exact .spinesAbsent prev (by rw [ht]; exact hlt64) (by rw [ht]; exact hab)
  · simp only [hi, ↓reduceIte] at h
    have hge : sl.val.length ≤ i.val := Nat.le_of_not_lt hi
    refine .inr ⟨(Result.ok_injective h).symm, fun Δ prev => ?_⟩
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at prev
    exact prev
termination_by xs.length - i.val
decreasing_by omega

private theorem chain_reads {R : Rd} {x : nbe.V} {h : nbe.Head} {sp : U32}
    {head : CHead} {args : List CVal}
    (hs : R.slotVal x = some (.Neutral h sp))
    (hr : ReadsVal R x (.neutral head args)) :
    ∃ vs, SpineHandles R sp vs ∧ List.Forall₂ (ReadsVal R) vs args := by
  cases hr with
  | neutral hsv _ hsp =>
    rw [hs] at hsv
    cases hsv
    cases hsp with
    | spine hnd hlen hl ha hv =>
      exact ⟨_, ⟨_, hnd, hlen, ha⟩, List.forall₂_iff_get.mpr ⟨hl, fun k hk _ => hv k hk⟩⟩

private theorem chain_handles {R R' : Rd} (ext : StoreExtends R R') {sp : U32} {vs : List nbe.V}
    (h : SpineHandles R sp vs) : SpineHandles R' sp vs := by
  obtain ⟨nd, hnd, hlen, ha⟩ := h
  exact ⟨nd, ext.spines _ _ hnd, hlen, fun k hk => ext.spine_args _ _ (ha k hk)⟩

private theorem chain_values {R R' : Rd} (ext : StoreExtends R R') {vs : List nbe.V} {xs : List CVal}
    (h : List.Forall₂ (ReadsVal R) vs xs) : List.Forall₂ (ReadsVal R') vs xs :=
  List.forall₂_iff_get.mpr ⟨h.length_eq, fun _ hi hj => Reads.mono ext (h.get hi hj)⟩

theorem chain_absent {W G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {b : Bool}
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay)
    (h : nbe.Engine.absent_pair en x y = ok (b, en')) :
    EnginePost W G Δ en en' G ∧ (b = true → ∀ Δ', Derives W Δ' (.conv ax ay)) := by
  unfold nbe.Engine.absent_pair at h
  obtain ⟨vw, hv, h⟩ := bind_eq_ok h
  simp only [hv, bind_ok] at h
  obtain ⟨vx, hvx, h⟩ := bind_eq_ok h
  obtain ⟨vy, hvy, h⟩ := bind_eq_ok h
  cases vx with
  | Neutral hd sx =>
    cases vy with
    | Neutral _ sy =>
      cases hd with
      | Const n lv cls =>
        cases cls <;> try exact (by cases Result.ok_injective h; exact ⟨.refl hinv, by simp⟩)
        obtain ⟨len, hlen, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact ⟨.refl hinv, by simp⟩
        simp only [hlen, bind_ok] at h
        obtain ⟨leny, hleny, h⟩ := bind_eq_ok h
        by_cases he : len = leny
        case neg =>
          simp only [bne_iff_ne.mpr he, ↓reduceIte] at h
          cases Result.ok_injective h
          exact ⟨.refl hinv, by simp⟩
        subst leny
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨same, e⟩, hsame, h⟩ := bind_eq_ok h
        obtain ⟨hp, hheads⟩ := hinv.of_same_head hx hy hsame
        cases same
        · cases Result.ok_injective h; exact ⟨hp, by simp⟩
        obtain ⟨hh, hh', xs, ys, rfl, rfl, hhd⟩ := hheads rfl
        have hsx := view_val_slot hv hvx
        obtain ⟨us, rfl⟩ : ∃ us, hh = .const n us .Definition := by
          cases hx with | neutral hsv hhx _ =>
            rw [hsx] at hsv; cases hsv; cases hhx; exact ⟨_, rfl⟩
        obtain ⟨vs, hvsp, rx⟩ := chain_reads hsx hx
        obtain ⟨ws, hwsp, ry⟩ := chain_reads (view_val_slot hv hvy) hy
        have heq : xs.length = ys.length := by
          rw [← rx.length_eq, ← ry.length_eq, ← view_spine_len_spec hv hvsp hlen,
            ← view_spine_len_spec hv hwsp hleny]
        obtain ⟨⟨mask, e'⟩, hm, hrest⟩ := bind_eq_ok h
        obtain ⟨rfl, hmask⟩ := hp.inv.of_absent_arguments hm
        obtain ⟨out, ho, hfinal⟩ := bind_eq_ok hrest
        rcases chain_absent_loop (us := us) (cls := .Definition) (chain_handles hp.ext hvsp)
          (chain_handles hp.ext hwsp) (chain_values hp.ext rx) (chain_values hp.ext ry)
          heq hmask ho with rfl | ⟨rfl, cont⟩
        · cases Result.ok_injective hfinal; exact ⟨hp, by simp⟩
        · cases Result.ok_injective hfinal
          exact ⟨hp, fun _ Δ' => .convNeutral hhd (cont Δ' .spinesNil)⟩

      | _ => cases Result.ok_injective h; exact ⟨.refl hinv, by simp⟩
    | _ => cases Result.ok_injective h; exact ⟨.refl hinv, by simp⟩
  | _ => cases Result.ok_injective h; exact ⟨.refl hinv, by simp⟩

/-- The scanned prefix is convertible once its one pending pair, if any, is. -/
private def ChainPrefix (W : World) (R : Rd) (head : CHead) (xs ys : List CVal)
    (next : Option (nbe.V × nbe.V)) : Prop :=
  match next with
  | none => ∀ Δ, Derives W Δ (.spines head xs ys)
  | some (a, b) => ∃ ax ay, ReadsVal R a ax ∧ ReadsVal R b ay ∧
      ∀ Δ, Derives W Δ (.conv ax ay) → Derives W Δ (.spines head xs ys)

private theorem ChainPrefix.extend {W R R' head xs ys next} {a b : CVal}
    (prev : ChainPrefix W R head xs ys next) (ext : StoreExtends R R')
    (arg : ∀ Δ, Derives W Δ (.conv a b)) :
    ChainPrefix W R' head (xs ++ [a]) (ys ++ [b]) next := by
  cases next with
  | none =>
    exact fun Δ => .spinesApp (dir := true) (prev Δ) (fun _ => arg Δ) (fun h => by cases h)
  | some p =>
    obtain ⟨ax, ay, hx, hy, cont⟩ := prev
    exact ⟨ax, ay, Reads.mono ext hx, Reads.mono ext hy, fun Δ h =>
      .spinesApp (dir := true) (cont Δ h) (fun _ => arg Δ) (fun h => by cases h)⟩

private def ChainScan (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (head : CHead) (xs ys : List CVal)
    (out : Sum (Bool × nbe.Engine) (nbe.Engine × nbe.V × nbe.V)) : Prop :=
  match out with
  | .inl (b, e) => EnginePost W G Δ en e G ∧
      (b = true → ∀ Δ', Derives W Δ' (.spines head xs ys))
  | .inr (e, u, v) => EnginePost W G Δ en e G ∧
      ChainPrefix W (EngineRd e) head xs ys (some (u, v))

private theorem ChainScan.trans {W G Δ en en' head xs ys out}
    (hp : EnginePost W G Δ en en' G) (h : ChainScan W G Δ en' head xs ys out) :
    ChainScan W G Δ en head xs ys out := by
  rcases out with ⟨b, e⟩ | ⟨e, u, v⟩ <;> exact ⟨hp.trans h.1, h.2⟩


private theorem chain_scan {W G Δ} {en : nbe.Engine} {x y : nbe.V} {fuel i : Usize}
    {sx sy : U32} {next : Option (nbe.V × nbe.V)}
    {e1 e2 e3 : env.Environment} {c c1 c2 : synthetic.Context}
    {s s3 : Slice scope_backend.PackedNode} {s1 s4 : Slice (Array U32 2#usize)}
    {s2 s5 : Slice env.DeclMeta} {xs ys : List CVal} {vs ws : List nbe.V}
    {head : CHead} {out : Sum (Bool × nbe.Engine) (nbe.Engine × nbe.V × nbe.V)}
    (hinv : Inv W G Δ en)
    (hx : SpineHandles (EngineRd en) sx vs) (hy : SpineHandles (EngineRd en) sy ws)
    (rx : List.Forall₂ (ReadsVal (EngineRd en)) vs xs)
    (ry : List.Forall₂ (ReadsVal (EngineRd en)) ws ys)
    (hlen : xs.length = ys.length)
    (prev : ChainPrefix W (EngineRd en) head (xs.take i.val) (ys.take i.val) next)
    (h : nbe.Engine.congruent_chain_loop0_loop0 en x y fuel sx sy next i
      e1 c s s1 s2 e2 c1 s3 s4 s5 e3 c2 = ok out) :
    ChainScan W G Δ en head xs ys out := by
  rw [nbe.Engine.congruent_chain_loop0_loop0.eq_def] at h
  obtain ⟨vw, hv, h⟩ := bind_eq_ok h
  obtain ⟨sl, hs, h⟩ := bind_eq_ok h
  have hlen' : sl.val.length = xs.length := by rw [view_args_spec hv hx hs, rx.length_eq]
  obtain ⟨step, hstep, hend⟩ := bind_eq_ok h
  by_cases hi : i < sl.len
  case neg =>
    simp only [hi, ↓reduceIte] at hstep
    have hge : sl.val.length ≤ i.val := Nat.le_of_not_lt hi
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at prev
    cases next with
    | none =>
      cases Result.ok_injective hstep
      cases Result.ok_injective hend
      exact ⟨.refl hinv, fun _ => prev⟩
    | some p =>
      cases Result.ok_injective hstep
      cases Result.ok_injective hend
      exact ⟨.refl hinv, prev⟩
  have hlt : i.val < sl.val.length := hi
  have hix : i.val < xs.length := hlen' ▸ hlt
  have hiy : i.val < ys.length := hlen ▸ hix
  simp only [hi, ↓reduceIte, hv, hs, bind_ok] at hstep
  obtain ⟨a, ha, hstep⟩ := bind_eq_ok hstep
  obtain ⟨sl', hs', hstep⟩ := bind_eq_ok hstep
  obtain ⟨b, hb, hstep⟩ := bind_eq_ok hstep
  obtain ⟨ne, hne, hstep⟩ := bind_eq_ok hstep
  obtain ⟨decision, hd, hcontinue⟩ := bind_eq_ok hstep
  have ra := chain_index hv hx rx hs ha hix
  have rb := chain_index hv hy ry hs' hb hiy
  have spec : match decision with
    | .inl (e, pending) => EnginePost W G Δ en e G ∧
        ChainPrefix W (EngineRd e) head (xs.take i.val ++ [xs[i.val]])
          (ys.take i.val ++ [ys[i.val]]) pending
    | .inr (res, e) => EnginePost W G Δ en e G ∧ res = false := by
    cases ne
    · cases Result.ok_injective hd
      have he := chain_identical hne
      subst b
      exact ⟨.refl hinv, prev.extend (EnginePost.refl hinv).ext (fun _ => by
        rw [ra.functional rb]; exact .convRefl)⟩
    obtain ⟨⟨hit, e⟩, hhit, hrest⟩ := bind_eq_ok hd
    obtain ⟨hp, arg⟩ := chain_absent hinv ra rb hhit
    obtain ⟨mid, hmid, hresolve⟩ := bind_eq_ok hrest
    cases hit
    · cases next with
      | none =>
        cases Result.ok_injective hmid; cases Result.ok_injective hresolve
        exact ⟨hp, _, _, Reads.mono hp.ext ra, Reads.mono hp.ext rb, fun Δ' harg =>
          .spinesApp (dir := true) (prev Δ') (fun _ => harg) (fun h => by cases h)⟩
      | some p =>
        cases Result.ok_injective hmid; cases Result.ok_injective hresolve
        exact ⟨hp, rfl⟩
    · cases Result.ok_injective hmid; cases Result.ok_injective hresolve
      exact ⟨hp, prev.extend hp.ext (arg rfl)⟩
  rcases decision with ⟨e, pending⟩ | ⟨res, e⟩
  · obtain ⟨hp, hprefix⟩ := spec
    obtain ⟨j, hj, hjump⟩ := bind_eq_ok hcontinue
    cases Result.ok_injective hjump
    have hj' : j.val = i.val + 1 := by
      rw [← Result.ok_injective hj]
      exact Leap.Refinement.Models.usize_wrapping_add_val i (1#usize) (hlt.trans_le sl.property)
    rw [← List.take_succ_eq_append_getElem hix, ← List.take_succ_eq_append_getElem hiy, ← hj'] at hprefix
    exact ChainScan.trans hp (chain_scan hp.inv (chain_handles hp.ext hx) (chain_handles hp.ext hy)
      (chain_values hp.ext rx) (chain_values hp.ext ry) hlen hprefix hend)
  · obtain ⟨hp, hres⟩ := spec
    cases Result.ok_injective hcontinue
    cases Result.ok_injective hend
    exact ⟨hp, by simp [hres]⟩
termination_by xs.length - i.val
decreasing_by omega


private theorem chain_fuel {fuel rest : Usize} (hn : fuel ≠ 0#usize)
    (h : lift (Usize.wrapping_sub fuel 1#usize) = ok rest) : rest.val < fuel.val := by
  have hp : fuel.val ≠ 0 := fun he => hn (UScalar.eq_of_val_eq he)
  rw [← Result.ok_injective h]
  let one : Usize := 1#usize
  change (fuel.bv - one.bv).toNat < fuel.val
  have hle : one.val ≤ fuel.val := Nat.pos_of_ne_zero hp
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hle)]
  change fuel.val - 1 < fuel.val
  omega

private theorem chain_walk {W G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {b : Bool}
    {fuel : Usize} {env' : env.Environment} {ctx : synthetic.Context}
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay)
    (h : nbe.Engine.congruent_chain_loop0 en x y fuel env' ctx = ok (b, en')) :
    EnginePost W G Δ en en' G ∧ (b = true → ∀ Δ', Derives W Δ' (.conv ax ay)) := by
  rw [nbe.Engine.congruent_chain_loop0.eq_def] at h
  obtain ⟨ne, hne, h⟩ := bind_eq_ok h
  cases ne
  · have heq := chain_identical hne
    subst y
    cases Result.ok_injective h
    rw [hx.functional hy]
    exact ⟨.refl hinv, fun _ _ => .convRefl⟩
  by_cases hz : fuel = 0#usize
  · simp only [hz, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨.refl hinv, by simp⟩
  simp only [hz, ↓reduceIte] at h
  obtain ⟨rest, hrest, h⟩ := bind_eq_ok h
  obtain ⟨vw, hv, h⟩ := bind_eq_ok h
  simp only [hv, bind_ok] at h
  obtain ⟨vx, hvx, h⟩ := bind_eq_ok h
  obtain ⟨vy, hvy, h⟩ := bind_eq_ok h
  cases vx with
  | Neutral _ sx =>
    cases vy with
    | Neutral _ sy =>
      obtain ⟨⟨same, e⟩, hsame, h⟩ := bind_eq_ok h
      obtain ⟨hp, hheads⟩ := hinv.of_same_head hx hy hsame
      cases same
      · cases Result.ok_injective h; exact ⟨hp, by simp⟩
      obtain ⟨head, head', xs, ys, rfl, rfl, hhd⟩ := hheads rfl
      obtain ⟨vs, hvsp, rx⟩ := chain_reads (view_val_slot hv hvx) hx
      obtain ⟨ws, hwsp, ry⟩ := chain_reads (view_val_slot hv hvy) hy
      obtain ⟨vw1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      obtain ⟨vw2, hv2, h⟩ := bind_eq_ok h
      obtain ⟨leny, hleny, h⟩ := bind_eq_ok h
      by_cases he : len = leny
      case neg =>
        simp only [bne_iff_ne.mpr he, ↓reduceIte] at h
        cases Result.ok_injective h
        exact ⟨hp, by simp⟩
      subst leny
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨out, ho, hend⟩ := bind_eq_ok h
      have hsx := chain_handles hp.ext hvsp
      have hsy := chain_handles hp.ext hwsp
      have heq : xs.length = ys.length := by
        rw [← rx.length_eq, ← ry.length_eq, ← view_spine_len_spec hv1 hsx hlen,
          ← view_spine_len_spec hv2 hsy hleny]
      have hscan := chain_scan (head := head) (i := 0#usize) (next := none) hp.inv hsx hsy (chain_values hp.ext rx)
        (chain_values hp.ext ry) heq (fun _ => .spinesNil) ho
      rcases out with ⟨res, e'⟩ | ⟨e', u, v⟩
      · cases Result.ok_injective hend
        exact ⟨hp.trans hscan.1, fun hb Δ' => .convNeutral hhd (hscan.2 hb Δ')⟩
      · obtain ⟨hp', au, av, ru, rv, cont⟩ := hscan
        obtain ⟨hp'', arg⟩ := chain_walk hp'.inv ru rv hend
        exact ⟨hp.trans (hp'.trans hp''), fun hb Δ' => .convNeutral hhd (cont Δ' (arg hb Δ'))⟩
    | _ => cases Result.ok_injective h; exact ⟨.refl hinv, by simp⟩
  | _ => cases Result.ok_injective h; exact ⟨.refl hinv, by simp⟩
termination_by fuel.val
decreasing_by exact chain_fuel hz hrest

theorem Inv.of_congruent_chain {W G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {b : Bool}
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay)
    (h : nbe.Engine.congruent_chain en x y = ok (b, en')) :
    EnginePost W G Δ en en' G ∧ (b = true → ∀ Δ', Derives W Δ' (.conv ax ay)) :=
  chain_walk hinv hx hy h

end Layered.Nbe.Physical
