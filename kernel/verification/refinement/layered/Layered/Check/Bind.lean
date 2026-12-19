import Layered.Check.Local

/-!
# Binding Checker Locals (`check.rs`: `bind`)

`Checker::bind vars body lambda` closes the locals `vars` over `body`, innermost last, into a
`λ`- or `Π`-telescope whose binder types are the locals' recorded types.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- One binder of `bind`'s telescope. -/
def binderRaw : Bool → RawTerm → RawTerm → RawTerm
  | true, T, b => .lam T b
  | false, T, b => .pi T b

/-- The raw effect of `bind`: each `(x, T)` becomes a binder of type `T`, closing `x` in
everything to its right. -/
def bindRaw (lam : Bool) (xs : List (U32 × RawTerm)) (b : RawTerm) : RawTerm :=
  xs.foldr (fun p acc => binderRaw lam p.2 (acc.close p.1 0)) b

theorem bindRaw_last (lam : Bool) (xs : List (U32 × RawTerm)) (b : RawTerm) (h : 0 < xs.length) :
    bindRaw lam xs b = bindRaw lam (xs.take (xs.length - 1))
      (binderRaw lam (xs[xs.length - 1]'(by omega)).2 (b.close (xs[xs.length - 1]'(by omega)).1 0)) := by
  obtain ⟨ys, p, rfl⟩ : ∃ ys p, xs = ys ++ [p] :=
    ⟨xs.dropLast, xs.getLast (List.ne_nil_of_length_pos h), (List.dropLast_append_getLast _).symm⟩
  simp [bindRaw, List.foldr_append]

/-- A bound variable handle: a `Free` node whose local has a recorded type denoting `p.2`. -/
def VarOK (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (h : U32) (p : U32 × RawTerm) : Prop :=
  ∃ ty val, termCell nodes h.val = some (.Free p.1) ∧ locals.val[p.1.val]? = some (ty, val) ∧
    RawTermDenotes (termCell nodes) ty p.2

theorem VarOK.mono {a b : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {h : U32} {p : U32 × RawTerm} (hv : VarOK a locals h p) (hx : TermArenasExtend a b) :
    VarOK b locals h p := by
  obtain ⟨ty, val, hc, hl, hr⟩ := hv
  exact ⟨ty, val, hx.cells _ _ hc, hl, hr.mono hx.cells⟩

private theorem slice_index_usize_eq' {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

private theorem free_index_lt {L : verified_arena.Arena level_ast.Univ}
    {s : scope_backend.Storage} {e v : U32}
    (h : TermStoreOK L s) (hcell : termCell s e.val = some (.Free v)) :
    v.val < 2 ^ 32 - 1 := by
  obtain ⟨p, hp⟩ := termCell_packed hcell
  have hm := h.cells e p (.free v) hp (.free hcell)
  by_cases hs : inlineFree p < scope_backend.FREE_SAT
  · have h1 := hm.freeInline hs
    have h2 : (inlineFree p).val < 256 := by scalar_tac
    simp only [RawTerm.freeBound] at h1
    omega
  · obtain ⟨f, -, hf, -⟩ := hm.freeSat hs
    simp only [RawTerm.freeBound] at hf
    have := U32.le_max f
    omega

/-- `bind`'s general loop (`check.rs:289-300`): abstracts each variable in turn, last first. -/
theorem bind_loop1_ok (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool)
    (b1 : Bool) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o1 : Option U32) (b4 : Bool) (fl : Option nbe.Failure) (lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4
        v4 threshold region fps keys closures o1 b4 fl body lambda = Result.ok out →
      iter.iter.i = 0 → StoreOK t.u.levels t.scope →
      ∀ xs, List.Forall₂ (VarOK t.scope v1) iter.iter.slice.val xs →
      ∀ rb, RawTermDenotes (termCell t.scope) body rb →
      StoreOK out.1.u.levels out.1.scope ∧ TermArenasExtend t.scope out.1.scope ∧ out.1.u = t.u ∧
        RawTermDenotes (termCell out.1.scope) out.2 (bindRaw lambda xs rb) := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h hi0 hok xs hfor rb hrb
  obtain ⟨⟨o2, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at hnext
  dsimp only [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT] at hnext
  obtain ⟨⟨o3, it1⟩, hnb, hnext⟩ := bind_eq_ok hnext
  cases Result.ok_injective hnext
  unfold core.slice.iter.IteratorSliceIter.next_back at hnb
  have hlen : iter.iter.slice.val.length = xs.length := hfor.length_eq
  by_cases hlt : iter.iter.i < iter.iter.slice.val.length
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    have hpos : 0 < xs.length := by omega
    have hlast : VarOK t.scope v1
        (iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega))
        (xs[xs.length - 1]'(by omega)) := by
      have := hfor.get (i := xs.length - 1) (by omega) (by omega)
      simpa [hlen] using this
    obtain ⟨ty0, val0, hc0, hloc, hty⟩ := hlast
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
    cases Result.ok_injective hs1
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    rw [view_node_free hok.terms.store.packed hnv hc0] at h
    dsimp only at h
    obtain ⟨⟨body1, t3⟩, haf, h⟩ := bind_eq_ok h
    obtain ⟨hok3, hx3, hu3, hr3⟩ := abstract_free_ok hok haf
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at hs2
    cases Result.ok_injective hs2
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, hix, h⟩ := bind_eq_ok h
    have hix' := slice_index_usize_eq' hix
    rw [cast_usize_val] at hix'
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hix'
    rw [hloc] at hix'
    cases hix'
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
    have hro : RawOfNode (termCell t3.scope) n1
        (binderRaw lambda (xs[xs.length - 1]'(by omega)).2
          (rb.close (xs[xs.length - 1]'(by omega)).1 0)) := by
      cases lambda <;> cases Result.ok_injective hn1 <;>
        exact ⟨_, _, rfl, hty.mono hx3.cells, hr3 rb hrb⟩
    obtain ⟨hok4, hx4, hu4, hf4⟩ := terms_node_store_ok hok3 hnode
    have hr4 := found_raw hf4 (hro.mono hx4.cells)
    have hfor' : List.Forall₂ (VarOK t4.scope v1)
        (iter.iter.slice.val.take (iter.iter.slice.val.length - 1)) (xs.take (xs.length - 1)) := by
      rw [hlen]
      exact (List.forall₂_take (xs.length - 1) hfor).imp (fun _ _ hv => hv.mono (hx3.trans hx4))
    obtain ⟨hok5, hx5, hu5, hr5⟩ := ih _ _ _ _ h hi0 hok4 _ (by simpa [Slice.from_val] using hfor') _ hr4
    refine ⟨hok5, (hx3.trans hx4).trans hx5, hu5.trans (hu4.trans hu3), ?_⟩
    rw [bindRaw_last lambda xs rb hpos]
    exact hr5
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    cases Result.ok_injective h
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨hok, TermArenasExtend.refl _, rfl, hrb⟩

theorem binderRaw_absRange (lam : Bool) (T b : RawTerm) (lo hi d : Nat) :
    (binderRaw lam T b).absRange lo hi d = binderRaw lam (T.absRange lo hi d) (b.absRange lo hi (d + 1)) := by
  cases lam <;> rfl

theorem range_rev_next {r : core.ops.range.Range U32} {o : Option U32}
    {it : core.iter.adapters.rev.Rev (core.ops.range.Range U32)}
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32) ⟨r⟩ = Result.ok (o, it)) :
    (r.start.val < r.«end».val → ∃ e' : U32, e'.val = r.«end».val - 1 ∧ o = some e' ∧
      it = ⟨{ r with «end» := e' }⟩) ∧ (¬ r.start.val < r.«end».val → o = none) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  obtain ⟨⟨o1, r1⟩, hnb, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked] at hnb
  obtain ⟨lt, hlt, hnb⟩ := bind_eq_ok hnb
  have hltv : lt = decide (r.start.val < r.«end».val) := by
    simp only [liftFun2, core.cmp.impls.PartialOrdU32.lt] at hlt
    exact (Result.ok_injective hlt).symm
  subst hltv
  by_cases hc : r.start.val < r.«end».val
  · simp only [hc, decide_true, ↓reduceIte] at hnb
    simp only [show (1#usize).val ≤ r.«end».val from by simp; omega, ↓reduceDIte, bind_ok] at hnb
    cases Result.ok_injective hnb
    exact ⟨fun _ => ⟨_, by simp, rfl, rfl⟩, fun h' => absurd hc h'⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hnb
    cases Result.ok_injective hnb
    exact ⟨fun h' => absurd h' hc, fun _ => rfl⟩

/-- The consecutive variables `lo, lo + 1, …` of `bind`'s fast path, with their recorded types. -/
def RangeVarsOK (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (lo : Nat) (xs : List (U32 × RawTerm)) : Prop :=
  ∀ j (hj : j < xs.length), (xs[j]).1.val = lo + j ∧
    ∃ ty val, locals.val[lo + j]? = some (ty, val) ∧ RawTermDenotes (termCell nodes) ty (xs[j]).2

theorem RangeVarsOK.mono {a b : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lo : Nat} {xs : List (U32 × RawTerm)}
    (h : RangeVarsOK a locals lo xs) (hx : TermArenasExtend a b) : RangeVarsOK b locals lo xs := by
  intro j hj
  obtain ⟨h1, ty, val, h2, h3⟩ := h j hj
  exact ⟨h1, ty, val, h2, h3.mono hx.cells⟩

/-- `bind`'s consecutive loop (`check.rs:274-286`): binds the locals `lo, …, end - 1`, last first,
abstracting each binder type over the locals before it. -/
theorem bind_loop0_ok (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool)
    (b1 : Bool) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o1 : Option U32) (b4 : Bool)
    (fl : Option nbe.Failure) (o2 : Option inductive.Gadgets) (lambda : Bool) (first last first1 last1 lo : U32) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4
        v4 threshold region fps keys closures o1 b4 fl o2 body lambda first last first1 last1 lo = Result.ok out →
      iter.iter.start = lo → lo.val ≤ iter.iter.«end».val → StoreOK t.u.levels t.scope →
      ∀ xs, xs.length = iter.iter.«end».val - lo.val → RangeVarsOK t.scope v1 lo.val xs →
      ∀ S, RawTermDenotes (termCell t.scope) body (S.absRange lo.val iter.iter.«end».val 0) →
      StoreOK out.1.u.levels out.1.scope ∧ TermArenasExtend t.scope out.1.scope ∧ out.1.u = t.u ∧
        RawTermDenotes (termCell out.1.scope) out.2 (bindRaw lambda xs S) := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h hst hle hok xs hlen hxs S hrb
  obtain ⟨⟨o3, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hyes, hno⟩ := range_rev_next (r := iter.iter) hnext
  by_cases hc : iter.iter.start.val < iter.iter.«end».val
  · obtain ⟨i5, hi5, rfl, rfl⟩ := hyes hc
    clear hyes hno
    rw [hst] at hc
    have hpos : 0 < xs.length := by omega
    obtain ⟨hx0, ty0, val0, hloc, hty0⟩ := hxs (xs.length - 1) (by omega)
    have hidx : lo.val + (xs.length - 1) = i5.val := by omega
    rw [hidx] at hloc
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at hs1
    cases Result.ok_injective hs1
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, hix, h⟩ := bind_eq_ok h
    have hix' := slice_index_usize_eq' hix
    rw [cast_usize_val] at hix'
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hix'
    rw [hloc] at hix'
    cases hix'
    obtain ⟨⟨t3, ty1⟩, hty1, h⟩ := bind_eq_ok h
    have key : StoreOK t3.u.levels t3.scope ∧ TermArenasExtend t.scope t3.scope ∧ t3.u = t.u ∧
        RawTermDenotes (termCell t3.scope) ty1
          ((xs[xs.length - 1]'(by omega)).2.absRange lo.val i5.val 0) := by
      split at hty1
      · rename_i hgt
        have hgt' : lo.val < i5.val := hgt
        obtain ⟨⟨ty2, t4⟩, har, hty1⟩ := bind_eq_ok hty1
        cases Result.ok_injective hty1
        have hv7 : (i5.wrapping_sub 1#u32).val = i5.val - 1 :=
          uscalar_wrapping_sub_val i5 1#u32 (show 1 ≤ i5.val by omega)
        obtain ⟨a1, a2, a3, -, a4⟩ := abstract_range_ok hok har
        refine ⟨a1, a2, a3, ?_⟩
        have := a4 _ hty0
        rwa [hv7, Nat.sub_add_cancel (by omega)] at this
      · rename_i hngt
        have hngt' : ¬ lo.val < i5.val := hngt
        cases Result.ok_injective hty1
        refine ⟨hok, TermArenasExtend.refl _, rfl, ?_⟩
        rw [show i5.val = lo.val by omega, RawTerm.absRange_empty]
        exact hty0
    obtain ⟨k1, k2, k3, k4⟩ := key
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    have hro : RawOfNode (termCell t3.scope) n1
        ((binderRaw lambda (xs[xs.length - 1]'(by omega)).2
          (S.close (xs[xs.length - 1]'(by omega)).1 0)).absRange lo.val i5.val 0) := by
      rw [binderRaw_absRange, RawTerm.absRange_close (by omega) (by omega),
        show i5.val + 1 = iter.iter.«end».val by omega]
      cases lambda <;> cases Result.ok_injective hn1 <;> exact ⟨_, _, rfl, k4, hrb.mono k2.cells⟩
    obtain ⟨hok4, hx4, hu4, hf4⟩ := terms_node_store_ok k1 hnode
    have hr4 := found_raw hf4 (hro.mono hx4.cells)
    have hxs' : RangeVarsOK t4.scope v1 lo.val (xs.take (xs.length - 1)) := fun j hj => by
      have hj' : j < xs.length := by simp at hj; omega
      obtain ⟨h1, ty, val, h2, h3⟩ := hxs j hj'
      simp only [List.getElem_take]
      exact ⟨h1, ty, val, h2, (h3.mono k2.cells).mono hx4.cells⟩
    obtain ⟨hok5, hx5, hu5, hr5⟩ := ih _ _ _ _ h hst (show lo.val ≤ i5.val by omega) hok4 _
      (show (xs.take (xs.length - 1)).length = i5.val - lo.val by simp; omega) hxs' _ hr4
    refine ⟨hok5, (k2.trans hx4).trans hx5, hu5.trans (hu4.trans k3), ?_⟩
    rw [bindRaw_last lambda xs S hpos]
    exact hr5
  · cases hno hc
    clear hyes hno
    cases Result.ok_injective h
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hst] at hc; omega)
    subst hnil
    rw [show iter.iter.«end».val = lo.val by rw [hst] at hc; omega, RawTerm.absRange_empty] at hrb
    exact ⟨hok, TermArenasExtend.refl _, rfl, hrb⟩

private theorem cast_usize_u32_val' {x : Usize} (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

/-- One pass of `consecutive`'s loop body: the free variables it compares are the ones at positions
`i5` and `i5 - 1` of the bound variables. -/
private theorem consecutive_step {ck : check.Checker} {vars : Slice U32} {xs : List (U32 × RawTerm)}
    {i5 i9 : Usize} {i7 i8 i10 i11 i12 : U32}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hvar : ∀ (n : Usize) (h : U32) (hn : n.val < xs.length), Slice.index_usize vars n = Result.ok h →
      termCell ck.en.t.scope h.val = some (.Free (xs[n.val]).1))
    (hlt : i5.val < xs.length) (h1 : 1 ≤ i5.val)
    (hi7 : Slice.index_usize vars i5 = Result.ok i7) (hi8 : check.Checker.free ck i7 = Result.ok i8)
    (hi9 : lift (Std.Usize.wrapping_sub i5 1#usize) = Result.ok i9)
    (hi10 : Slice.index_usize vars i9 = Result.ok i10) (hi11 : check.Checker.free ck i10 = Result.ok i11)
    (hi12 : lift (Std.U32.wrapping_add i11 1#u32) = Result.ok i12) :
    ∃ hv9 : i9.val = i5.val - 1, i8 = (xs[i5.val]).1 ∧ i11 = (xs[i9.val]'(by omega)).1 ∧
      i12.val = i11.val + 1 := by
  have hv9 : i9.val = i5.val - 1 := by
    simp only [lift] at hi9
    rw [← Result.ok_injective hi9]
    exact usize_wrapping_pred_val i5 (by omega)
  have e11 := checker_free_ok hok (hvar i9 i10 (by omega) hi10) hi11
  refine ⟨hv9, checker_free_ok hok (hvar i5 i7 hlt hi7) hi8, e11, ?_⟩
  have hroom := free_index_lt hok.terms (hvar i9 i10 (by omega) hi10)
  rw [← e11] at hroom
  simp only [lift] at hi12
  rw [← Result.ok_injective hi12]
  exact u32_wrapping_add_val _ _ (by change i11.val + 1 < 2 ^ 32; omega)

/-- `consecutive`'s loop (`check.rs:258-265`): `true` means each variable from position `i5` on is
one above its predecessor. -/
theorem consecutive_loop_ok (self : check.Checker) (vars : Slice U32) (t : term.Terms) (s : nbe.Store)
    (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool)
    (b1 : Bool) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o1 : Option U32) (b4 : Bool)
    (fl : Option nbe.Failure) (o2 : Option inductive.Gadgets) (L : alloc.vec.Vec (U32 × Option U32))
    (xs : List (U32 × RawTerm)) (hok : StoreOK t.u.levels t.scope)
    (hfor : List.Forall₂ (VarOK t.scope L) vars.val xs) :
    ∀ (i5 : Usize),
      check.Checker.consecutive_loop self vars t s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4
        v4 threshold region fps keys closures o1 b4 fl o2 i5 = Result.ok true →
      1 ≤ i5.val → ∀ j (hj : j < xs.length), i5.val ≤ j →
        (xs[j]).1.val = (xs[j - 1]'(by omega)).1.val + 1 := by
  have hlen : vars.val.length = xs.length := hfor.length_eq
  have hvar : ∀ (n : Usize) (h : U32) (hn : n.val < xs.length), Slice.index_usize vars n = Result.ok h →
      termCell t.scope h.val = some (.Free (xs[n.val]).1) := by
    intro n h hn hix
    have hv := slice_index_usize_eq' hix
    obtain ⟨_, _, hc, _, _⟩ := hfor.get (i := n.val) (by omega) hn
    have : vars.val[n.val]'(by omega) = h := by
      rw [List.getElem?_eq_getElem (by omega)] at hv
      exact Option.some.inj hv
    rw [← this]
    exact hc
  partial_induct check.Checker.consecutive_loop
  intro loop ih i5 h h1 j hj hij
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : i5.val < xs.length := by rw [← hlen]; exact hlt
    obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
    obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
    obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
    obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
    obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
    obtain ⟨i12, hi12, h⟩ := bind_eq_ok h
    obtain ⟨hv9, e8, e11, hv12⟩ := consecutive_step hok hvar hlt' h1 hi7 hi8 hi9 hi10 hi11 hi12
    split at h
    · cases Result.ok_injective h
    · rename_i hne
      have heq : i8 = i12 := UScalar.eq_of_val_eq (by simpa using hne)
      by_cases hj5 : j = i5.val
      · subst hj5
        subst e8 e11
        have : (xs[i9.val]'(by omega)) = (xs[i5.val - 1]'(by omega)) := by simp only [hv9]
        rw [← this, ← hv12, heq]
      · obtain ⟨i13, hi13, h⟩ := bind_eq_ok h
        have hv13 : i13.val = i5.val + 1 := by
          simp only [lift] at hi13
          rw [← Result.ok_injective hi13]
          exact usize_wrapping_succ_val i5 hlt vars.property
        exact ih i13 h (by omega) j hj (by omega)
  · rename_i hge
    have : ¬ i5.val < xs.length := by rw [← hlen]; exact hge
    omega

/-- `Checker::bind` (`check.rs:266-302`): both the consecutive fast path and the general path build
`bindRaw`. -/
theorem checker_bind_ok {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    {xs : List (U32 × RawTerm)} {rb : RawTerm} (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hfor : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) vars.val xs)
    (hsmall : vars.val.length < 2 ^ 32)
    (hrb : RawTermDenotes (termCell ck.en.t.scope) body rb)
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) :
    ∃ t' : term.Terms, ck' = { ck with en := { ck.en with t := t' } } ∧ StoreOK t'.u.levels t'.scope ∧
      TermArenasExtend ck.en.t.scope t'.scope ∧ t'.u = ck.en.t.u ∧
      RawTermDenotes (termCell t'.scope) r (bindRaw lambda xs rb) := by
  have hlen : vars.val.length = xs.length := hfor.length_eq
  unfold check.Checker.bind at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.first] at ho
  simp only [core.slice.Slice.last] at ho1
  cases Result.ok_injective ho
  cases Result.ok_injective ho1
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have key : ∀ p : U32 × check.Checker, sm = .inr p →
      ∃ t' : term.Terms, p.2 = { ck with en := { ck.en with t := t' } } ∧ StoreOK t'.u.levels t'.scope ∧
        TermArenasExtend ck.en.t.scope t'.scope ∧ t'.u = ck.en.t.u ∧
        RawTermDenotes (termCell t'.scope) p.1 (bindRaw lambda xs rb) := by
    intro p hp
    subst hp
    split at hsm
    · simp at hsm
    · rename_i first hfirst
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      split at hsm
      · simp at hsm
      · rename_i q
        cases Result.ok_injective hsm
        split at hs1
        · simp at hs1
        · rename_i last hlast
          obtain ⟨bc, hbc, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · rename_i hb
            subst hb
            have hpos : 0 < xs.length := by
              rw [← hlen]
              cases hv : vars.val with
              | nil => rw [hv] at hfirst; simp at hfirst
              | cons _ _ => simp
            have hcons1 := consecutive_loop_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ck.en.locals xs hok hfor 1#usize hbc (by decide)
            have hcons : ∀ j (hj : j < xs.length), (xs[j]).1.val = (xs[0]'hpos).1.val + j := by
              intro j
              induction j with
              | zero => intro _; rfl
              | succ j ihj =>
                intro hj
                have := hcons1 (j + 1) hj (by simp)
                simp only [Nat.add_sub_cancel] at this
                rw [this, ihj (by omega)]
                omega
            have hvar : ∀ j (hj : j < xs.length), VarOK ck.en.t.scope ck.en.locals
                (vars.val[j]'(by omega)) (xs[j]) := fun j hj => hfor.get (by omega) hj
            have hf0 : vars.val[0]'(by omega) = first := by
              rw [List.head?_eq_getElem?] at hfirst
              rw [List.getElem?_eq_getElem (by omega)] at hfirst
              exact Option.some.inj hfirst
            have hl0 : vars.val[xs.length - 1]'(by omega) = last := by
              rw [List.getLast?_eq_getElem?] at hlast
              rw [hlen, List.getElem?_eq_getElem (by omega)] at hlast
              exact Option.some.inj hlast
            obtain ⟨_, _, hc0, _, _⟩ := hvar 0 hpos
            obtain ⟨_, _, hcl, _, _⟩ := hvar (xs.length - 1) (by omega)
            rw [hf0] at hc0
            rw [hl0] at hcl
            simp only [lift, bind_ok] at hs1
            obtain ⟨lo, hlo, hs1⟩ := bind_eq_ok hs1
            obtain ⟨hi, hhi, hs1⟩ := bind_eq_ok hs1
            have elo := checker_free_ok hok hc0 hlo
            have ehi := checker_free_ok hok hcl hhi
            subst elo ehi
            obtain ⟨⟨body1, t⟩, har, hs1⟩ := bind_eq_ok hs1
            obtain ⟨hok1, hx1, hu1, -, hr1⟩ := abstract_range_ok hok har
            have hcast : (UScalar.cast .U32 (Slice.len vars)).val = xs.length := by
              rw [cast_usize_u32_val' (by simp; omega)]
              simp [hlen]
            have hlast' := hcons (xs.length - 1) (by omega)
            have lastRoom := free_index_lt hok.terms hcl
            let i3 := (xs[0]'hpos).1.wrapping_add (UScalar.cast .U32 (Slice.len vars))
            have hv3 : i3.val = (xs[0]'hpos).1.val + xs.length := by
              dsimp only [i3]
              rw [u32_wrapping_add_val, hcast]
              rw [hcast]
              omega
            obtain ⟨iter, hiter, hs1⟩ := bind_eq_ok hs1
            simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
              core.iter.traits.iterator.Iterator.rev.default] at hiter
            cases Result.ok_injective hiter
            obtain ⟨⟨t1, body2⟩, hl0', hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            have hrv : RangeVarsOK t.scope ck.en.locals (xs[0]'hpos).1.val xs := fun j hj => by
              obtain ⟨ty, val, _, hloc, hty⟩ := hvar j hj
              rw [hcons j hj] at hloc
              exact ⟨hcons j hj, ty, val, hloc, hty.mono hx1.cells⟩
            have hrb1 := hr1 rb hrb
            rw [hlast', show (xs[0]'hpos).1.val + (xs.length - 1) + 1 = i3.val by omega] at hrb1
            obtain ⟨hok2, hx2, hu2, hr2⟩ := bind_loop0_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl0' rfl
              (show (xs[0]'hpos).1.val ≤ i3.val by omega) hok1 xs
              (show xs.length = i3.val - (xs[0]'hpos).1.val by omega) hrv rb hrb1
            exact ⟨t1, rfl, hok2, hx1.trans hx2, hu2.trans hu1, hr2⟩
          · simp at hs1
  cases sm with
  | inr p =>
    cases Result.ok_injective h
    exact key _ rfl
  | inl _ =>
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at hit
    cases Result.ok_injective hit
    obtain ⟨rv, hrv, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default] at hrv
    cases Result.ok_injective hrv
    obtain ⟨⟨t, body1⟩, hl1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hok1, hx1, hu1, hr1⟩ := bind_loop1_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl1 rfl hok xs hfor rb hrb
    exact ⟨t, rfl, hok1, hx1, hu1, hr1⟩

/-- An error result is not an ok result. -/
theorem err_ne_ok {α β : Type} {e : β} {x : α} : (core.result.Result.Err e : core.result.Result α β) ≠ .Ok x :=
  fun h => by cases h

end Layered.Check
