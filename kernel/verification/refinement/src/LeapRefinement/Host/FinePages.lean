module

public import LeapRefinement.Host.Generated.Aliases
public import LeapRefinement.Host.Generated.Bodies.TwinLower
public import LeapRefinement.Host.Transfer.PageCache
public import LeapRefinement.Host.ResourceReplay
public import LeapRefinement.Host.Twin.Ops

/-! The page cache rules on the fine side, at every page record kind: a returning fine run of a page-cache key's
fine interpretation (`Twin.fineOp`) replies what the simple host's rule allows, when the fine replies it consumed
obey their own rows (`Mutex::new` holds its payload, `Arc::get_mut` is exclusive). Each kind's run is proved on its
own fine cores (namespace of the kind), and the rules are stated once over the kind. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.Transfer
open Leap.Host.Generated (PageRecordKind)

@[expose] public section

namespace Leap.Host.FinePages

/-- A fine `Mutex::new` reply holds the payload it was created with. -/
def MutexNewOK : ReplyAt Generated.signature → Prop
  | ⟨.mutexNew _, a, v, _⟩ => v.init = a
  | _ => True

section Plain

variable {σ : Signature} {α β : Type} {g : α → Body σ β} {q rest : Cursor σ} {y : β}

theorem gbind_ok {b : Body σ α} (h : (b.bind g).eval (b.bind g).entry q = ok (y, rest)) :
    ∃ a mid, b.eval b.entry q = ok (a, mid) ∧ (g a).eval (g a).entry mid = ok (y, rest) := by
  have h' := (Body.bind_eval_ok_iff b g).1 h
  unfold bindCore at h'
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := bind_eq_ok h'
  exact ⟨a, mid, h1, h2⟩

theorem glift_ok {v : Result α} {a : α} (h : (Body.lift v).eval (Body.lift v).entry q = ok (a, rest)) :
    v = ok a ∧ rest = q := by
  have h' : liftCore (σ := σ) v q = ok (a, rest) := by rw [← Body.lift_eval]; exact h
  unfold liftCore at h'
  obtain ⟨x, hx, he⟩ := bind_eq_ok h'
  cases Prod.mk.inj (Result.ok_injective he) with
  | intro h1 h2 => subst h1; subst h2; exact ⟨hx, rfl⟩

theorem gbind_lift_ok {v : Result α}
    (h : ((Body.lift v).bind g).eval ((Body.lift v).bind g).entry q = ok (y, rest)) :
    ∃ a, v = ok a ∧ (g a).eval (g a).entry q = ok (y, rest) := by
  obtain ⟨a, mid, h1, h2⟩ := gbind_ok h
  obtain ⟨hv, hq⟩ := glift_ok h1
  subst hq
  exact ⟨a, hv, h2⟩

theorem gread_ok {k : σ.Site} {arg : σ.Arg k} {v : σ.Reply k}
    (h : (Body.read k arg).eval (Body.read k arg).entry q = ok (v, rest)) : ∃ t, q = ⟨k, arg, v, t⟩ :: rest := by
  have h' : takeReply (σ := σ) k arg q = ok (v, rest) := by rw [← Body.read_eval]; exact h
  exact (takeReply_ok_iff k arg v q rest).1 h'

end Plain

private lemma usize_size_eq : UScalar.size UScalarTy.Usize = Usize.max + 1 := by
  simp only [UScalar.size, Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private lemma usize_val_le_max (x : Usize) : x.val ≤ Usize.max := by
  have := x.hBounds
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at this ⊢
  omega

private lemma usize_mod_val (x y : Usize) (hy : y.val ≠ 0) :
    ∃ r : Usize, x % y = ok r ∧ r.val = x.val % y.val := by
  have hsp := UScalar.rem_spec (x := x) (y := y) hy
  cases hr : x % y using Result.cases with
  | ret r =>
    rw [hr, WP.spec_ok] at hsp
    exact ⟨r, rfl, hsp⟩
  | vis _ _ => rw [hr] at hsp; simp at hsp
  | div => rw [hr] at hsp; simp at hsp

private lemma usize_div_val (x y : Usize) (hy : y.val ≠ 0) :
    ∃ q : Usize, x / y = ok q ∧ q.val = x.val / y.val :=
  UScalar.div_spec (x := x) (y := y) hy

private lemma usize_wrapping_mul_val (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    (Usize.wrapping_mul x y).val = x.val * y.val := by
  have hs := usize_size_eq
  rw [Usize.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

private lemma usize_wrapping_add_val (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  have hs := usize_size_eq
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

private lemma usize_wrapping_sub_val (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  have hs := usize_size_eq
  have hxb := usize_val_le_max x
  have hyb := usize_val_le_max y
  rw [Usize.wrapping_sub_val_eq]
  have h1 : x.val + (UScalar.size UScalarTy.Usize - y.val) =
      UScalar.size UScalarTy.Usize + (x.val - y.val) := by omega
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private lemma usize_wrapping_sub_underflow (x y : Usize) (h : x.val < y.val) :
    (Usize.wrapping_sub x y).val = Usize.max + 1 - (y.val - x.val) := by
  have hs := usize_size_eq
  have hyb := usize_val_le_max y
  rw [Usize.wrapping_sub_val_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma usize_min_val (x y : Usize) :
    (core.cmp.impls.OrdUsize.min x y).val = min x.val y.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases hlt : y < x
  · simp only [hlt, ↓reduceIte]
    have : y.val < x.val := hlt
    omega
  · simp only [hlt, ↓reduceIte]
    have : x.val ≤ y.val := Nat.le_of_not_lt hlt
    omega

private lemma super_pages_val : storage.page_cache.SUPER_PAGES.val = 64 := by
  unfold storage.page_cache.SUPER_PAGES; decide

private lemma usize_div_ne_zero {x d q : Usize} (h : x / d = ok q) : d.val ≠ 0 := by
  intro hz
  have h0 : d = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
  rw [h0] at h
  simp [HDiv.hDiv, UScalar.div] at h

private lemma div_ceil_val {x d q : Usize}
    (h : core.num.Usize.div_ceil x d = ok q) :
    0 < d.val ∧ q.val = (x.val + d.val - 1) / d.val := by
  unfold core.num.Usize.div_ceil at h
  obtain ⟨quot, hquot, h⟩ := bind_eq_ok h
  obtain ⟨rem, hrem, h⟩ := bind_eq_ok h
  have hdnz : d.val ≠ 0 := usize_div_ne_zero hquot
  have hdpos : 0 < d.val := Nat.pos_of_ne_zero hdnz
  obtain ⟨q', hq', hqval⟩ := usize_div_val x d hdnz
  obtain ⟨r', hr', hrval⟩ := usize_mod_val x d hdnz
  rw [hquot] at hq'; cases Result.ok_injective hq'
  rw [hrem] at hr'; cases Result.ok_injective hr'
  have hdm := Nat.div_add_mod x.val d.val
  have hrmlt : x.val % d.val < d.val := Nat.mod_lt x.val hdpos
  by_cases hz : rem = 0#usize
  · rw [ite_eq_left hz] at h
    cases Result.ok_injective h
    have hrv : x.val % d.val = 0 := by rw [← hrval, hz]; decide
    have hx : x.val + d.val - 1 = (d.val - 1) + d.val * (x.val / d.val) := by omega
    rw [hx, Nat.add_mul_div_left _ _ hdpos, Nat.div_eq_of_lt (by omega)]
    exact ⟨hdpos, by omega⟩
  · rw [ite_eq_right hz] at h
    have hrv : x.val % d.val ≠ 0 := by
      intro h0
      apply hz
      apply UScalar.eq_of_val_eq
      have : (0#usize : Usize).val = 0 := by decide
      omega
    have hdge2 : 2 ≤ d.val := by
      by_contra hlt
      have : d.val = 1 := by omega
      rw [this, Nat.mod_one] at hrv
      exact hrv rfl
    have h2le : 2 ≤ Usize.max := by
      simp only [Usize.max, Usize.numBits]
      cases System.Platform.numBits_eq <;> simp_all
    have hxb := usize_val_le_max x
    have hqle : x.val / d.val ≤ x.val / 2 := Nat.div_le_div_left hdge2 (by omega)
    have h1v : (1#usize : Usize).val = 1 := by decide
    have hmax_eq : UScalar.max UScalarTy.Usize = Usize.max := by
      simp only [UScalar.max, Usize.max, UScalarTy.numBits, Usize.numBits]
    have hsum : quot.val + (1#usize : Usize).val ≤ UScalar.max UScalarTy.Usize := by
      rw [hmax_eq, hqval, h1v]; omega
    have hsp := UScalar.add_spec (x := quot) (y := 1#usize) hsum
    rw [h, WP.spec_ok] at hsp
    have hx : x.val + d.val - 1 = (x.val % d.val - 1) + d.val * (x.val / d.val + 1) := by
      have : d.val * (x.val / d.val + 1) = d.val * (x.val / d.val) + d.val := Nat.mul_succ _ _
      omega
    rw [hx, Nat.add_mul_div_left _ _ hdpos, Nat.div_eq_of_lt (by omega)]
    exact ⟨hdpos, by omega⟩

private lemma div_ceil_64_val {x q : Usize}
    (h : core.num.Usize.div_ceil x 64#usize = ok q) :
    q.val = (x.val + 63) / 64 := by
  have h64 : (64#usize : Usize).val = 64 := by decide
  have ⟨_, hq⟩ := div_ceil_val h
  rw [h64] at hq
  omega

theorem range_next_usize {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .Usize) (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    simp_all

theorem vec_push_len {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h


theorem index_mut_back_len {α : Type} {s : Slice α} {i : Usize} {x : α} {back : α → Slice α}
    (h : Slice.index_mut_usize s i = ok (x, back)) (y : α) : (back y).val.length = s.val.length := by
  unfold Slice.index_mut_usize at h
  obtain ⟨x', _, h⟩ := bind_eq_ok h
  cases Prod.mk.inj (Result.ok_injective h) with
  | intro h1 h2 => subst h2; exact Slice.set_length s i y

theorem gdite_pos {σ : Signature} {I : Type} {In Out : I → Type} {β : Type} {cc : ∀ i, In i → Core σ (Out i)}
    {q : Cursor σ} {p : Prop} [Decidable p] {t : p → MBody σ I In Out β} {e : ¬p → MBody σ I In Out β} (hp : p) :
    (dite p t e).evalWith cc (dite p t e).entry q = (t hp).evalWith cc (t hp).entry q := by
  rw [dite_eq_left hp]

theorem gdite_neg {σ : Signature} {I : Type} {In Out : I → Type} {β : Type} {cc : ∀ i, In i → Core σ (Out i)}
    {q : Cursor σ} {p : Prop} [Decidable p] {t : p → MBody σ I In Out β} {e : ¬p → MBody σ I In Out β} (hp : ¬p) :
    (dite p t e).evalWith cc (dite p t e).entry q = (e hp).evalWith cc (e hp).entry q := by
  rw [dite_eq_right hp]

/-- A fine `Arc::get_mut` reply obeys the fine row: a unique borrow is the payload with the identity writeback, and a
shared one writes the payload back. -/
def ExclusiveOK : ReplyAt Generated.signature → Prop
  | ⟨.exclusive _, a, v, _⟩ => ArcReplyOK a v
  | _ => True

namespace ArrayU322

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArrayU322_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArrayU322.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.ArrayU322.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArrayU322_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArrayU322

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArrayU322

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArrayU322.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.ArrayU322.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.ArrayU322.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.ArrayU322.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArrayU322.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.ArrayU322.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_ArrayU322 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_ArrayU322 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.ArrayU322.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_ArrayU322 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArrayU322 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArrayU322.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArrayU322.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.ArrayU322.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArrayU322

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArrayU322.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArrayU322
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArrayU322

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArrayU322.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArrayU322.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArrayU322
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArrayU322
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArrayU322

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArrayU322.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.ArrayU322.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArrayU322.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArrayU322.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArrayU322 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArrayU322 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_ArrayU322 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArrayU322 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArrayU322.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArrayU322.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_ArrayU322 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_ArrayU322 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_ArrayU322 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArrayU322.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArrayU322 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArrayU322 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArrayU322 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArrayU322 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArrayU322.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end ArrayU322

namespace PairArcStrU32

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairArcStrU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairArcStrU32.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairArcStrU32.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairArcStrU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairArcStrU32

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairArcStrU32

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairArcStrU32.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairArcStrU32.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairArcStrU32.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairArcStrU32.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairArcStrU32 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairArcStrU32 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairArcStrU32.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairArcStrU32 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairArcStrU32 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairArcStrU32.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairArcStrU32.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairArcStrU32

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairArcStrU32
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairArcStrU32

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairArcStrU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairArcStrU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairArcStrU32
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairArcStrU32
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairArcStrU32

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairArcStrU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairArcStrU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairArcStrU32 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairArcStrU32 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairArcStrU32 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairArcStrU32 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairArcStrU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairArcStrU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairArcStrU32 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairArcStrU32 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairArcStrU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairArcStrU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairArcStrU32 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairArcStrU32 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairArcStrU32 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairArcStrU32.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairArcStrU32

namespace PairNameKeyU32

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairNameKeyU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairNameKeyU32.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairNameKeyU32.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairNameKeyU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairNameKeyU32

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairNameKeyU32

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairNameKeyU32.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairNameKeyU32.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairNameKeyU32.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairNameKeyU32.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairNameKeyU32 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairNameKeyU32 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairNameKeyU32.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairNameKeyU32 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairNameKeyU32 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairNameKeyU32.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairNameKeyU32.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairNameKeyU32

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairNameKeyU32
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairNameKeyU32

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairNameKeyU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairNameKeyU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairNameKeyU32
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairNameKeyU32
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairNameKeyU32

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairNameKeyU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairNameKeyU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairNameKeyU32 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairNameKeyU32 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairNameKeyU32 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairNameKeyU32 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairNameKeyU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairNameKeyU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairNameKeyU32 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairNameKeyU32 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairNameKeyU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairNameKeyU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairNameKeyU32 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairNameKeyU32 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairNameKeyU32 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairNameKeyU32.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairNameKeyU32

namespace PairU32ArcDecl

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32ArcDecl_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32ArcDecl.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairU32ArcDecl.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32ArcDecl_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32ArcDecl

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32ArcDecl

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairU32ArcDecl.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairU32ArcDecl.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairU32ArcDecl.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairU32ArcDecl.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcDecl image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcDecl image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairU32ArcDecl.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcDecl image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32ArcDecl image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32ArcDecl.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairU32ArcDecl.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32ArcDecl

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32ArcDecl
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32ArcDecl

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32ArcDecl.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32ArcDecl.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32ArcDecl
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32ArcDecl
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcDecl

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairU32ArcDecl.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcDecl.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcDecl p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcDecl p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcDecl p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcDecl p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcDecl.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcDecl p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcDecl p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcDecl at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcDecl.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcDecl p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcDecl p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcDecl p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32ArcDecl p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32ArcDecl.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairU32ArcDecl

namespace PairU32ArcInstalled

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32ArcInstalled_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32ArcInstalled.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairU32ArcInstalled.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32ArcInstalled_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32ArcInstalled

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32ArcInstalled

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairU32ArcInstalled.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairU32ArcInstalled.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairU32ArcInstalled.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairU32ArcInstalled.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcInstalled image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcInstalled image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairU32ArcInstalled.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcInstalled image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32ArcInstalled image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32ArcInstalled.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairU32ArcInstalled.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32ArcInstalled

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32ArcInstalled
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32ArcInstalled

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32ArcInstalled.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32ArcInstalled.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32ArcInstalled
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32ArcInstalled
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcInstalled

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairU32ArcInstalled.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcInstalled.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcInstalled p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcInstalled p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcInstalled p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcInstalled p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcInstalled.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcInstalled p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcInstalled p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcInstalled at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcInstalled.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcInstalled p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcInstalled p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcInstalled p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32ArcInstalled p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32ArcInstalled.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairU32ArcInstalled

namespace PairU32ArcStr

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32ArcStr_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32ArcStr.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairU32ArcStr.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32ArcStr_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32ArcStr

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32ArcStr

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairU32ArcStr.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairU32ArcStr.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairU32ArcStr.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairU32ArcStr.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcStr image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcStr image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairU32ArcStr.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32ArcStr image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32ArcStr image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32ArcStr.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairU32ArcStr.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32ArcStr

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32ArcStr
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32ArcStr

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32ArcStr.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32ArcStr.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32ArcStr
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32ArcStr
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcStr

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairU32ArcStr.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcStr.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcStr p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcStr p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32ArcStr p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcStr p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcStr.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcStr p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcStr p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32ArcStr at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32ArcStr.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcStr p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcStr p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32ArcStr p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32ArcStr p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32ArcStr.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairU32ArcStr

namespace PairU32U32

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32U32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32U32.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairU32U32.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32U32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32U32

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32U32

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32U32.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairU32U32.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairU32U32.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairU32U32.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32U32.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairU32U32.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32U32 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32U32 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairU32U32.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32U32 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32U32 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32U32.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32U32.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairU32U32.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32U32

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32U32.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32U32
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32U32

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32U32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32U32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32U32
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32U32
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32U32

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32U32.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairU32U32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32U32.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32U32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32U32 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32U32 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32U32 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32U32 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32U32.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32U32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32U32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32U32 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32U32 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32U32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32U32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32U32 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32U32 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32U32 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32U32.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairU32U32

namespace PairU32VecU32

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32VecU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32VecU32.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairU32VecU32.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairU32VecU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32VecU32

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32VecU32

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairU32VecU32.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairU32VecU32.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairU32VecU32.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairU32VecU32.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32VecU32 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32VecU32 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairU32VecU32.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairU32VecU32 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32VecU32 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairU32VecU32.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairU32VecU32.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32VecU32

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32VecU32
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32VecU32

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairU32VecU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairU32VecU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32VecU32
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32VecU32
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32VecU32

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairU32VecU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32VecU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32VecU32 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32VecU32 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairU32VecU32 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32VecU32 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32VecU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32VecU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32VecU32 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairU32VecU32 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairU32VecU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32VecU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32VecU32 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairU32VecU32 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32VecU32 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairU32VecU32.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairU32VecU32

namespace PairUnivU32

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairUnivU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairUnivU32.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PairUnivU32.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PairUnivU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairUnivU32

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairUnivU32

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PairUnivU32.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PairUnivU32.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PairUnivU32.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PairUnivU32.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PairUnivU32.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PairUnivU32.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PairUnivU32 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PairUnivU32 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PairUnivU32.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PairUnivU32 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairUnivU32 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PairUnivU32.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PairUnivU32.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PairUnivU32.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairUnivU32

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PairUnivU32.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairUnivU32
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairUnivU32

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PairUnivU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PairUnivU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairUnivU32
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairUnivU32
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairUnivU32

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PairUnivU32.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PairUnivU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PairUnivU32.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairUnivU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairUnivU32 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PairUnivU32 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PairUnivU32 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairUnivU32 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PairUnivU32.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairUnivU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PairUnivU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PairUnivU32 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PairUnivU32 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PairUnivU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairUnivU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairUnivU32 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PairUnivU32 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairUnivU32 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PairUnivU32.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PairUnivU32

namespace U32

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_U32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.U32.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.U32.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_U32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_U32

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_U32

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_U32.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.U32.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.U32.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.U32.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_U32.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.U32.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_U32 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_U32 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.U32.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_U32 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_U32 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_U32.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.U32.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.U32.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_U32

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_U32.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_U32
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_U32

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_U32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_U32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_U32
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_U32
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_U32

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_U32.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.U32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_U32.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.U32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_U32 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_U32 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_U32 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_U32 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_U32.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.U32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_U32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_U32 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_U32 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.U32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_U32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_U32 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_U32 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_U32 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_U32.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end U32

namespace U64

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_U64_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.U64.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.U64.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_U64_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_U64

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_U64

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_U64.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.U64.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.U64.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.U64.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_U64.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.U64.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_U64 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_U64 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.U64.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_U64 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_U64 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_U64.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.U64.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.U64.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_U64

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_U64.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_U64
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_U64

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_U64.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_U64.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_U64
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_U64
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_U64

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_U64.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.U64.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_U64.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.U64.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_U64 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_U64 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_U64 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_U64 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_U64.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.U64.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_U64 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_U64 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_U64 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.U64.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_U64 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_U64 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_U64 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_U64 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_U64.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end U64

namespace ArcBigUint

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArcBigUint_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArcBigUint.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.ArcBigUint.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArcBigUint_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArcBigUint

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArcBigUint

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArcBigUint.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.ArcBigUint.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.ArcBigUint.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.ArcBigUint.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArcBigUint.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.ArcBigUint.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_ArcBigUint image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_ArcBigUint image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.ArcBigUint.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_ArcBigUint image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArcBigUint image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArcBigUint.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArcBigUint.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.ArcBigUint.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArcBigUint

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArcBigUint.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArcBigUint
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArcBigUint

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArcBigUint.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArcBigUint.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArcBigUint
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArcBigUint
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcBigUint

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArcBigUint.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.ArcBigUint.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArcBigUint.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcBigUint.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcBigUint p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcBigUint p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcBigUint p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcBigUint p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcBigUint.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcBigUint.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_ArcBigUint p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_ArcBigUint p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_ArcBigUint at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcBigUint.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcBigUint p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcBigUint p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcBigUint p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArcBigUint p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArcBigUint.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end ArcBigUint

namespace ArcStr

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArcStr_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArcStr.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.ArcStr.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArcStr_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArcStr

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArcStr

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArcStr.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.ArcStr.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.ArcStr.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.ArcStr.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArcStr.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.ArcStr.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_ArcStr image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_ArcStr image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.ArcStr.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_ArcStr image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArcStr image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArcStr.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArcStr.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.ArcStr.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArcStr

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArcStr.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArcStr
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArcStr

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArcStr.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArcStr.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArcStr
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArcStr
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcStr

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArcStr.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.ArcStr.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArcStr.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcStr.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcStr p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcStr p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcStr p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcStr p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcStr.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcStr.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_ArcStr p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_ArcStr p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_ArcStr at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcStr.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcStr p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcStr p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcStr p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArcStr p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArcStr.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end ArcStr

namespace ArcString

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArcString_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArcString.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.ArcString.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_ArcString_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArcString

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArcString

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_ArcString.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.ArcString.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.ArcString.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.ArcString.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_ArcString.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.ArcString.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_ArcString image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_ArcString image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.ArcString.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_ArcString image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArcString image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_ArcString.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.ArcString.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.ArcString.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArcString

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_ArcString.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArcString
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArcString

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_ArcString.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_ArcString.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArcString
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArcString
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcString

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_ArcString.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.ArcString.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_ArcString.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcString.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcString p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcString p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_ArcString p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcString p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_ArcString.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcString.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_ArcString p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_ArcString p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_ArcString at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.ArcString.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcString p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcString p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_ArcString p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArcString p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_ArcString.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end ArcString

namespace VecU32

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_VecU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.VecU32.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.VecU32.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_VecU32_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_VecU32

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_VecU32

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_VecU32.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.VecU32.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.VecU32.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.VecU32.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_VecU32.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.VecU32.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_VecU32 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_VecU32 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.VecU32.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_VecU32 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_VecU32 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_VecU32.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.VecU32.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.VecU32.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_VecU32

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_VecU32.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_VecU32
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_VecU32

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_VecU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_VecU32.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_VecU32
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_VecU32
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_VecU32

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_VecU32.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.VecU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_VecU32.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.VecU32.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_VecU32 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_VecU32 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_VecU32 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_VecU32 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_VecU32.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.VecU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_VecU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_VecU32 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_VecU32 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.VecU32.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_VecU32 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_VecU32 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_VecU32 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_VecU32 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_VecU32.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end VecU32

namespace VecU64

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_VecU64_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.VecU64.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.VecU64.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_VecU64_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_VecU64

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_VecU64

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_VecU64.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.VecU64.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.VecU64.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.VecU64.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_VecU64.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.VecU64.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_VecU64 image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_VecU64 image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.VecU64.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_VecU64 image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_VecU64 image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_VecU64.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.VecU64.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.VecU64.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_VecU64

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_VecU64.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_VecU64
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_VecU64

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_VecU64.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_VecU64.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_VecU64
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_VecU64
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_VecU64

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_VecU64.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.VecU64.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_VecU64.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.VecU64.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_VecU64 p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_VecU64 p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_VecU64 p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_VecU64 p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_VecU64.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.VecU64.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_VecU64 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_VecU64 p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_VecU64 at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.VecU64.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_VecU64 p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_VecU64 p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_VecU64 p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_VecU64 p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_VecU64.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end VecU64

namespace OptionArcStr

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_OptionArcStr_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.OptionArcStr.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.OptionArcStr.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_OptionArcStr_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_OptionArcStr

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_OptionArcStr

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_OptionArcStr.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.OptionArcStr.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.OptionArcStr.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.OptionArcStr.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_OptionArcStr.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.OptionArcStr.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_OptionArcStr image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_OptionArcStr image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.OptionArcStr.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_OptionArcStr image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_OptionArcStr image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_OptionArcStr.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.OptionArcStr.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.OptionArcStr.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_OptionArcStr

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_OptionArcStr.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_OptionArcStr
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_OptionArcStr

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_OptionArcStr.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_OptionArcStr.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_OptionArcStr
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_OptionArcStr
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_OptionArcStr

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_OptionArcStr.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.OptionArcStr.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_OptionArcStr.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.OptionArcStr.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_OptionArcStr p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_OptionArcStr p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_OptionArcStr p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_OptionArcStr p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_OptionArcStr.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.OptionArcStr.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_OptionArcStr p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_OptionArcStr p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_OptionArcStr at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.OptionArcStr.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_OptionArcStr p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_OptionArcStr p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_OptionArcStr p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_OptionArcStr p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_OptionArcStr.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end OptionArcStr

namespace NameKey

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_NameKey_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.NameKey.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.NameKey.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_NameKey_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_NameKey

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_NameKey

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_NameKey.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.NameKey.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.NameKey.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.NameKey.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_NameKey.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.NameKey.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_NameKey image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_NameKey image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.NameKey.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_NameKey image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_NameKey image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_NameKey.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.NameKey.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.NameKey.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_NameKey

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_NameKey.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_NameKey
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_NameKey

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_NameKey.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_NameKey.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_NameKey
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_NameKey
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_NameKey

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_NameKey.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.NameKey.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_NameKey.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.NameKey.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_NameKey p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_NameKey p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_NameKey p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_NameKey p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_NameKey.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.NameKey.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_NameKey p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_NameKey p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_NameKey at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.NameKey.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_NameKey p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_NameKey p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_NameKey p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_NameKey p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_NameKey.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end NameKey

namespace Univ

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_Univ_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.Univ.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.Univ.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_Univ_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_Univ

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_Univ

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_Univ.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.Univ.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.Univ.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.Univ.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_Univ.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.Univ.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_Univ image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_Univ image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.Univ.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_Univ image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_Univ image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_Univ.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.Univ.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.Univ.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_Univ

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_Univ.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_Univ
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_Univ

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_Univ.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_Univ.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_Univ
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_Univ
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_Univ

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_Univ.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.Univ.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_Univ.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.Univ.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_Univ p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_Univ p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_Univ p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_Univ p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_Univ.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.Univ.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_Univ p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_Univ p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_Univ at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.Univ.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_Univ p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_Univ p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_Univ p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_Univ p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_Univ.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end Univ

namespace PackedNode

noncomputable abbrev ExtendLoopU32 :=
  Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PackedNode_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize

abbrev SlotsU32 := alloc.vec.Vec (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PackedNode.Elem))))
abbrev LoopArgsU32 := core.iter.adapters.map.Map (core.ops.range.Range Usize)
  (storage.page_cache.Cache.new_empty.closure Generated.PageRecordKind.PackedNode.Elem) × SlotsU32

/-- The fine `Iterator::collect` loop of `Cache::new` pushes one slot per index of its range, whatever the
`OnceLock::new` replies. -/
theorem extendLoop_len {self acc} {q rest : Cursor Generated.signature} {w}
    (h : (ExtendLoopU32 self acc).eval (ExtendLoopU32 self acc).entry q = ok (w, rest)) :
    w.val.length = acc.val.length + (self.iter.end.val - self.iter.start.val) := by
  unfold ExtendLoopU32 at h
  rw [Leap.Host.Generated.Body.StdModel.extendLoop.Map_Range_UScalar_Usize_new_empty_closure_Elem_PackedNode_OnceLock_Slice_iteratorInst_Blanket_IteratorRange_StepUsize.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => LoopArgsU32)
    (Out := fun _ => SlotsU32)
    (spec := fun _ p _ w _ => w.val.length = p.2.val.length + (p.1.iter.end.val - p.1.iter.start.val))
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  obtain ⟨a, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨o, it'⟩, q2, hn, h1⟩ := MBody.evalWith_bind_ok h1
  obtain ⟨hnx, rfl⟩ := MBody.evalWith_lift_ok hn
  have hr := range_next_usize hnx
  by_cases hlt : p.1.iter.start.val < p.1.iter.end.val
  · obtain ⟨ho, hs, he⟩ := hr.1 hlt
    subst ho
    dsimp only at h1
    obtain ⟨yv, q3, hc, h1⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨y, nextF⟩ := yv
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨v', q4, hp, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hpx, rfl⟩ := MBody.evalWith_lift_ok hp
    have hcall := MBody.evalWith_call_ok run2
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, vec_push_len hpx, hs, he]
    omega
  · obtain ⟨ho, hit⟩ := hr.2 (by omega)
    subst ho; subst hit
    dsimp only at h1
    obtain ⟨h1x, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective h1x
    dsimp only at run
    obtain ⟨runx, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective runx
    omega

noncomputable abbrev CacheNewEmptyU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PackedNode

noncomputable abbrev CacheNewU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PackedNode

/-- A returning fine run of `Cache::new_empty` builds a cache with empty `parked`, the given `image`, `len` and
`num_pages`, and `⌈num_pages / 64⌉` super-block slots, when its `Mutex::new` reply holds the payload it was created
with. -/
theorem cacheNewEmpty_layout {image len num_pages} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewEmptyU32 image len num_pages).eval (CacheNewEmptyU32 image len num_pages).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold CacheNewEmptyU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new_empty.Elem_PackedNode.eq_body] at h
  obtain ⟨num_super, hns, h⟩ := gbind_lift_ok h
  obtain ⟨vd, _, h⟩ := gbind_lift_ok h
  obtain ⟨vd1, _, h⟩ := gbind_lift_ok h
  obtain ⟨hm, hhm, h⟩ := gbind_lift_ok h
  obtain ⟨m, q1, hm_read, h⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hm_read
  have hinit := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [MutexNewOK] at hinit
  obtain ⟨it, hit, h⟩ := gbind_lift_ok h
  obtain ⟨s, q2, hs, h⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h
  cases Result.ok_injective hfin
  obtain ⟨it2, q3, hit2, hs2⟩ := gbind_ok hs
  obtain ⟨hit2x, rfl⟩ := glift_ok hit2
  obtain ⟨v, q4, hv, hs3⟩ := gbind_ok hs2
  obtain ⟨hsx, -⟩ := glift_ok hs3
  cases Result.ok_injective hsx
  cases Result.ok_injective hit
  cases Result.ok_injective hit2x
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    rw [hinit]
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hv_len := extendLoop_len hv
  have hnew : (alloc.vec.Vec.new
    (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
      (Slice Generated.PageRecordKind.PackedNode.Elem))))).val.length = 0 := rfl
  have h0 : (0#usize : Usize).val = 0 := by decide
  refine ⟨hm_parked, rfl, rfl, rfl, ?_⟩
  change v.val.length = _
  rw [hv_len, hnew]
  change 0 + (num_super.val - (0#usize : Usize).val) = (num_pages.val + 63) / 64
  rw [h0, hns_val]
  omega

/-- A returning fine run of `Cache::new` builds a cache in `Cache::new`'s layout at `PageRecordKind.PackedNode.pageLen` over
its image and length, when its `Mutex::new` reply holds the payload it was created with. -/
theorem cacheNew_layout {image len} {q rest : Cursor Generated.signature} {c}
    (h : (CacheNewU32 image len).eval (CacheNewU32 image len).entry q = ok (c, rest))
    (hq : AllReplies MutexNewOK q) :
    CacheLayoutOK Generated.PageRecordKind.PackedNode.pageLen c ∧ c.image = image ∧ c.len = len := by
  unfold CacheNewU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.new.Elem_PackedNode.eq_body] at h
  obtain ⟨pageLen, hpage, h⟩ := gbind_lift_ok h
  obtain ⟨num_pages, hnp, h⟩ := gbind_lift_ok h
  have hpage_eq : pageLen.val = Generated.PageRecordKind.PackedNode.pageLen := by
    cases Result.ok_injective hpage; rfl
  obtain ⟨_, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, him, hlen, hnp_eq, hsup⟩ := cacheNewEmpty_layout h hq
  exact ⟨⟨hpark, by rw [hnp_eq, hlen, hnp_val, hpage_eq], by rw [hnp_eq, hsup]⟩, him, hlen⟩

/-- The `pagesNew` rule on the fine side: a returning fine run of `Pages::new` replies a cache over the image and
length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule {image len} {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesNew_PackedNode image len).eval
      (Leap.Host.Generated.Body.TwinLower.pagesNew_PackedNode image len).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK Generated.PageRecordKind.PackedNode.pageLen r.cache := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesNew_PackedNode image len = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PackedNode image len from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.new.Elem_PackedNode.eq_body] at h
  obtain ⟨c, q1, hc, h2⟩ := gbind_ok h
  obtain ⟨hfin, -⟩ := glift_ok h2
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hfin
  cases Result.ok_injective hfin
  obtain ⟨hlay, him, hlen⟩ := cacheNew_layout hc hq
  exact ⟨him, hlen, hlay⟩

abbrev SlotSlice := Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock
  (Slice Generated.PageRecordKind.PackedNode.Elem))))
abbrev ResU32 := storage.page_cache.Residents Generated.PageRecordKind.PackedNode.Elem

noncomputable abbrev TakeSlotU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PackedNode

/-- A returning fine run of `take_slot` writes its slot back in place: the super-block slice keeps its length. -/
theorem takeSlot_len {cache : SlotSlice} {page : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TakeSlotU32 cache page).eval (TakeSlotU32 cache page).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TakeSlotU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.take_slot.Elem_PackedNode.eq_body] at h
  obtain ⟨sup, _, h⟩ := gbind_lift_ok h
  obtain ⟨⟨x, back⟩, hix, h⟩ := gbind_lift_ok h
  obtain ⟨r1, q1, _, h⟩ := gbind_ok h
  obtain ⟨o, bk⟩ := r1
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨r2, q2, _, h2⟩ := gbind_ok h
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    exact index_mut_back_len hix _
  | some val =>
    dsimp only at h
    obtain ⟨sub, _, h⟩ := gbind_lift_ok h
    obtain ⟨⟨y, back2⟩, _, h⟩ := gbind_lift_ok h
    obtain ⟨r4, q4, _, h⟩ := gbind_ok h
    obtain ⟨r5, q5, _, h5⟩ := gbind_ok h
    obtain ⟨h6, -⟩ := glift_ok h5
    cases Result.ok_injective h6
    exact index_mut_back_len hix _

abbrev TrimArgs := ResU32 × SlotSlice × Usize

noncomputable abbrev TrimLoop0U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PackedNode
noncomputable abbrev TrimLoop1U32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PackedNode

theorem trimLoop0_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop0U32 res cache limit).eval (TrimLoop0U32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop0U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop0.Elem_PackedNode.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.bytes > p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, ha, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ha, rfl⟩ := MBody.evalWith_lift_ok ha
    obtain ⟨o, prob⟩ := a
    cases o with
    | none =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
      have hts := takeSlot_len (MBody.evalWith_ofBody_ok h3)
      obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      have hcall := MBody.evalWith_call_ok run5
      have hrec := hcc () _ _ _ _ hcall
      simp only at hrec
      rw [hrec, hts]
    | some val =>
      dsimp only at run1
      obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h2
      by_cases hn : core.option.Option.is_none a2.1 = true
      · rw [gdite_pos hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
      · rw [gdite_neg hn] at run3
        obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
        have hcall := MBody.evalWith_call_ok run4
        have hrec := hcc () _ _ _ _ hcall
        simp only at hrec
        exact hrec
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

theorem trimLoop1_len {res : ResU32} {cache : SlotSlice} {target : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimLoop1U32 res cache target).eval (TrimLoop1U32 res cache target).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimLoop1U32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents_loop1.Elem_PackedNode.eq_body] at h
  refine Body.mutual_spec (σ := Generated.signature) (I := Unit) (In := fun _ => TrimArgs)
    (Out := fun _ => ResU32 × SlotSlice) (spec := fun _ p _ w _ => w.2.val.length = p.2.1.val.length)
    _ ?_ () _ q w rest h
  intro i p cc hcc q w mid run
  by_cases hc : p.1.probation_bytes < p.2.2
  · rw [gdite_pos hc] at run
    obtain ⟨a, q1, h0, run1⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h0
    obtain ⟨a1, q2, h1, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨a2, q3, h2, run3⟩ := MBody.evalWith_bind_ok run2
    have hts := takeSlot_len (MBody.evalWith_ofBody_ok h2)
    obtain ⟨a3, q4, h3, run4⟩ := MBody.evalWith_bind_ok run3
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨a4, q5, h4, run5⟩ := MBody.evalWith_bind_ok run4
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
    obtain ⟨a5, q6, h5, run6⟩ := MBody.evalWith_bind_ok run5
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h5
    obtain ⟨a6, q7, h6, run7⟩ := MBody.evalWith_bind_ok run6
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h6
    have hcall := MBody.evalWith_call_ok run7
    have hrec := hcc () _ _ _ _ hcall
    simp only at hrec
    rw [hrec, hts]
  · rw [gdite_neg hc] at run
    obtain ⟨hw, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hw
    rfl

noncomputable abbrev TrimResU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PackedNode
noncomputable abbrev CacheTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PackedNode
noncomputable abbrev PagesTrimU32 :=
  Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PackedNode

theorem trimRes_len {res : ResU32} {cache : SlotSlice} {limit : Usize} {q rest : Cursor Generated.signature} {w}
    (h : (TrimResU32 res cache limit).eval (TrimResU32 res cache limit).entry q = ok (w, rest)) :
    w.2.val.length = cache.val.length := by
  unfold TrimResU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.trim_residents.Elem_PackedNode.eq_body] at h
  obtain ⟨a, q1, h0, h1⟩ := gbind_ok h
  have h0l := trimLoop0_len h0
  obtain ⟨b, _, h2⟩ := gbind_lift_ok h1
  rw [trimLoop1_len h2, h0l]

/-- A returning fine run of `Cache::trim` keeps the residents handle, image, length and page count, and the
super-block slice's length. -/
theorem cacheTrim_frame {self : storage.page_cache.Cache Generated.PageRecordKind.PackedNode.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {c}
    (h : (CacheTrimU32 self limit).eval (CacheTrimU32 self limit).entry q = ok (c, rest)) :
    c.residents = self.residents ∧ c.image = self.image ∧ c.len = self.len ∧ c.num_pages = self.num_pages ∧
      c.cache.val.length = self.cache.val.length := by
  unfold CacheTrimU32 at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Cache.trim.Elem_PackedNode.eq_body] at h
  obtain ⟨g, q1, _, h1⟩ := gbind_ok h
  obtain ⟨g1, _, h2⟩ := gbind_lift_ok h1
  obtain ⟨g2, _, h3⟩ := gbind_lift_ok h2
  obtain ⟨t, q2, ht, h4⟩ := gbind_ok h3
  have htl := trimRes_len ht
  obtain ⟨u, q3, _, h5⟩ := gbind_ok h4
  obtain ⟨h6, -⟩ := glift_ok h5
  cases Result.ok_injective h6
  exact ⟨rfl, rfl, rfl, rfl, htl⟩

/-- The `pagesTrim` rule on the fine side: a returning fine run of `Pages::trim` keeps the image and length, and
keeps `Cache::new`'s layout, when its `Arc::get_mut` reply obeys the fine row. -/
theorem pagesTrim_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PackedNode.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesTrim_PackedNode p limit).eval
      (Leap.Host.Generated.Body.TwinLower.pagesTrim_PackedNode p limit).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesTrim_PackedNode p limit = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PackedNode p limit from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.trim.Elem_PackedNode.eq_body] at h
  obtain ⟨⟨o, back⟩, q1, hread, h1⟩ := gbind_ok h
  obtain ⟨t, hq1⟩ := gread_ok hread
  have hok := hq _ (by rw [hq1]; exact List.mem_cons_self ..)
  simp only [ExclusiveOK, ArcReplyOK] at hok
  obtain ⟨hsome, hnone⟩ := hok
  cases o with
  | none =>
    dsimp only at h1
    obtain ⟨h2, -⟩ := glift_ok h1
    cases Result.ok_injective h2
    have hb : back none = p.cache := hnone rfl
    simp [hb]
  | some val =>
    dsimp only at h1
    obtain ⟨c', q2, hc, h2⟩ := gbind_ok h1
    obtain ⟨h3, -⟩ := glift_ok h2
    cases Result.ok_injective h3
    obtain ⟨hval, hid⟩ := hsome val rfl
    subst hval
    have hb : back (some c') = c' := hid c'
    simp only [hb]
    obtain ⟨hres, him, hlen, hnp, hcl⟩ := cacheTrim_frame hc
    refine ⟨him, hlen, fun L hlay => ⟨?_, ?_, ?_⟩⟩
    · unfold CacheEmptyParked; rw [hres]; exact hlay.emptyParked
    · rw [hnp, hlen]; exact hlay.numPages
    · rw [hcl, hnp]; exact hlay.numSuper

/-- The `pagesShare` rule on the fine side: sharing is `Arc::clone`, the same cache. -/
theorem pagesShare_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PackedNode.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesShare_PackedNode p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesShare_PackedNode p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  unfold Leap.Host.Generated.Body.TwinLower.pagesShare_PackedNode at h
  obtain ⟨h1, -⟩ := glift_ok h
  unfold storage.page_cache.Pages.share at h1
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h1
  cases Result.ok_injective h1
  exact ⟨rfl, rfl, fun _ => id⟩

/-- The `pagesRenewed` rule on the fine side: renewal builds a fresh cache over the same image, length and page
count, preserving `CacheLayoutOK L` for every `L`. -/
theorem pagesRenewed_rule {p : storage.page_cache.Pages Generated.PageRecordKind.PackedNode.Elem}
    {q rest : Cursor Generated.signature} {r}
    (h : (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PackedNode p).eval
      (Leap.Host.Generated.Body.TwinLower.pagesRenewed_PackedNode p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧
      (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  rw [show Leap.Host.Generated.Body.TwinLower.pagesRenewed_PackedNode p = Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PackedNode p from rfl] at h
  rw [Leap.Host.Generated.Body.Kernel.storage.page_cache.Pages.renewed.Elem_PackedNode.eq_body] at h
  obtain ⟨c0, h0, h⟩ := gbind_lift_ok h
  obtain ⟨img, himg, h⟩ := gbind_lift_ok h
  obtain ⟨c1, h1, h⟩ := gbind_lift_ok h
  obtain ⟨c2, h2, h⟩ := gbind_lift_ok h
  obtain ⟨c, q1, hc, h3⟩ := gbind_ok h
  obtain ⟨h4, -⟩ := glift_ok h3
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h4
  cases Result.ok_injective h4
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at h0 himg h1 h2
  cases Result.ok_injective h0
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective himg
  obtain ⟨hpark, him, hlen, hnp, hsup⟩ := cacheNewEmpty_layout hc hq
  exact ⟨him, hlen, fun L hlay => ⟨hpark, by rw [hnp, hlen]; exact hlay.numPages, by rw [hnp, hsup]⟩⟩


end PackedNode


/-! ### The rules over the kind -/

/-- `pagesNew`: a cache over the image and length it was given, in `Cache::new`'s layout. -/
theorem pagesNew_rule (k : PageRecordKind) {image : alloc.sync.Arc flat.Image} {len : Usize}
    {q rest : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (h : (Twin.fineOp (.pagesNew k) (image, len)).eval (Twin.fineOp (.pagesNew k) (image, len)).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = image ∧ r.cache.len = len ∧ CacheLayoutOK k.pageLen r.cache := by
  cases k with
  | ArrayU322 => exact ArrayU322.pagesNew_rule h hq
  | PairArcStrU32 => exact PairArcStrU32.pagesNew_rule h hq
  | PairNameKeyU32 => exact PairNameKeyU32.pagesNew_rule h hq
  | PairU32ArcDecl => exact PairU32ArcDecl.pagesNew_rule h hq
  | PairU32ArcInstalled => exact PairU32ArcInstalled.pagesNew_rule h hq
  | PairU32ArcStr => exact PairU32ArcStr.pagesNew_rule h hq
  | PairU32U32 => exact PairU32U32.pagesNew_rule h hq
  | PairU32VecU32 => exact PairU32VecU32.pagesNew_rule h hq
  | PairUnivU32 => exact PairUnivU32.pagesNew_rule h hq
  | U32 => exact U32.pagesNew_rule h hq
  | U64 => exact U64.pagesNew_rule h hq
  | ArcBigUint => exact ArcBigUint.pagesNew_rule h hq
  | ArcStr => exact ArcStr.pagesNew_rule h hq
  | ArcString => exact ArcString.pagesNew_rule h hq
  | VecU32 => exact VecU32.pagesNew_rule h hq
  | VecU64 => exact VecU64.pagesNew_rule h hq
  | OptionArcStr => exact OptionArcStr.pagesNew_rule h hq
  | NameKey => exact NameKey.pagesNew_rule h hq
  | Univ => exact Univ.pagesNew_rule h hq
  | PackedNode => exact PackedNode.pagesNew_rule h hq

/-- `pagesTrim`: the same image and length, and `Cache::new`'s layout kept. -/
theorem pagesTrim_rule (k : PageRecordKind) {p : storage.page_cache.Pages k.Elem} {limit : Usize}
    {q rest : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (h : (Twin.fineOp (.pagesTrim k) (p, limit)).eval (Twin.fineOp (.pagesTrim k) (p, limit)).entry q = ok (r, rest))
    (hq : AllReplies ExclusiveOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧ (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  cases k with
  | ArrayU322 => exact ArrayU322.pagesTrim_rule h hq
  | PairArcStrU32 => exact PairArcStrU32.pagesTrim_rule h hq
  | PairNameKeyU32 => exact PairNameKeyU32.pagesTrim_rule h hq
  | PairU32ArcDecl => exact PairU32ArcDecl.pagesTrim_rule h hq
  | PairU32ArcInstalled => exact PairU32ArcInstalled.pagesTrim_rule h hq
  | PairU32ArcStr => exact PairU32ArcStr.pagesTrim_rule h hq
  | PairU32U32 => exact PairU32U32.pagesTrim_rule h hq
  | PairU32VecU32 => exact PairU32VecU32.pagesTrim_rule h hq
  | PairUnivU32 => exact PairUnivU32.pagesTrim_rule h hq
  | U32 => exact U32.pagesTrim_rule h hq
  | U64 => exact U64.pagesTrim_rule h hq
  | ArcBigUint => exact ArcBigUint.pagesTrim_rule h hq
  | ArcStr => exact ArcStr.pagesTrim_rule h hq
  | ArcString => exact ArcString.pagesTrim_rule h hq
  | VecU32 => exact VecU32.pagesTrim_rule h hq
  | VecU64 => exact VecU64.pagesTrim_rule h hq
  | OptionArcStr => exact OptionArcStr.pagesTrim_rule h hq
  | NameKey => exact NameKey.pagesTrim_rule h hq
  | Univ => exact Univ.pagesTrim_rule h hq
  | PackedNode => exact PackedNode.pagesTrim_rule h hq

/-- `pagesShare`: the same cache. -/
theorem pagesShare_rule (k : PageRecordKind) {p : storage.page_cache.Pages k.Elem}
    {q rest : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (h : (Twin.fineOp (.pagesShare k) p).eval (Twin.fineOp (.pagesShare k) p).entry q = ok (r, rest)) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧ (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  cases k with
  | ArrayU322 => exact ArrayU322.pagesShare_rule h
  | PairArcStrU32 => exact PairArcStrU32.pagesShare_rule h
  | PairNameKeyU32 => exact PairNameKeyU32.pagesShare_rule h
  | PairU32ArcDecl => exact PairU32ArcDecl.pagesShare_rule h
  | PairU32ArcInstalled => exact PairU32ArcInstalled.pagesShare_rule h
  | PairU32ArcStr => exact PairU32ArcStr.pagesShare_rule h
  | PairU32U32 => exact PairU32U32.pagesShare_rule h
  | PairU32VecU32 => exact PairU32VecU32.pagesShare_rule h
  | PairUnivU32 => exact PairUnivU32.pagesShare_rule h
  | U32 => exact U32.pagesShare_rule h
  | U64 => exact U64.pagesShare_rule h
  | ArcBigUint => exact ArcBigUint.pagesShare_rule h
  | ArcStr => exact ArcStr.pagesShare_rule h
  | ArcString => exact ArcString.pagesShare_rule h
  | VecU32 => exact VecU32.pagesShare_rule h
  | VecU64 => exact VecU64.pagesShare_rule h
  | OptionArcStr => exact OptionArcStr.pagesShare_rule h
  | NameKey => exact NameKey.pagesShare_rule h
  | Univ => exact Univ.pagesShare_rule h
  | PackedNode => exact PackedNode.pagesShare_rule h

/-- `pagesRenewed`: a fresh cache over the same image and length, in `Cache::new`'s layout. -/
theorem pagesRenewed_rule (k : PageRecordKind) {p : storage.page_cache.Pages k.Elem}
    {q rest : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (h : (Twin.fineOp (.pagesRenewed k) p).eval (Twin.fineOp (.pagesRenewed k) p).entry q = ok (r, rest))
    (hq : AllReplies MutexNewOK q) :
    r.cache.image = p.cache.image ∧ r.cache.len = p.cache.len ∧ (∀ L, CacheLayoutOK L p.cache → CacheLayoutOK L r.cache) := by
  cases k with
  | ArrayU322 => exact ArrayU322.pagesRenewed_rule h hq
  | PairArcStrU32 => exact PairArcStrU32.pagesRenewed_rule h hq
  | PairNameKeyU32 => exact PairNameKeyU32.pagesRenewed_rule h hq
  | PairU32ArcDecl => exact PairU32ArcDecl.pagesRenewed_rule h hq
  | PairU32ArcInstalled => exact PairU32ArcInstalled.pagesRenewed_rule h hq
  | PairU32ArcStr => exact PairU32ArcStr.pagesRenewed_rule h hq
  | PairU32U32 => exact PairU32U32.pagesRenewed_rule h hq
  | PairU32VecU32 => exact PairU32VecU32.pagesRenewed_rule h hq
  | PairUnivU32 => exact PairUnivU32.pagesRenewed_rule h hq
  | U32 => exact U32.pagesRenewed_rule h hq
  | U64 => exact U64.pagesRenewed_rule h hq
  | ArcBigUint => exact ArcBigUint.pagesRenewed_rule h hq
  | ArcStr => exact ArcStr.pagesRenewed_rule h hq
  | ArcString => exact ArcString.pagesRenewed_rule h hq
  | VecU32 => exact VecU32.pagesRenewed_rule h hq
  | VecU64 => exact VecU64.pagesRenewed_rule h hq
  | OptionArcStr => exact OptionArcStr.pagesRenewed_rule h hq
  | NameKey => exact NameKey.pagesRenewed_rule h hq
  | Univ => exact Univ.pagesRenewed_rule h hq
  | PackedNode => exact PackedNode.pagesRenewed_rule h hq

end Leap.Host.FinePages
