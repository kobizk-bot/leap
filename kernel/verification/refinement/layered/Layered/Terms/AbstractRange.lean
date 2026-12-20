import Layered.Terms.Abstract

/-!
# Abstracting a Range of Free Variables (`term.rs`: `abstract_range`)

`abstract_range e lo hi` replaces each free variable `i` with `lo ≤ i ≤ hi` by de Bruijn index
`depth + (hi - i)`, memoising per call on `(e, depth)`. Its raw effect is `RawTerm.absRange` on the
half-open range `[lo, hi + 1)`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Leap.Refinement.Models

namespace Layered.Terms

/-- Abstraction of the free variables in `[lo, hi)` at binder depth `d`: the last one becomes the
innermost index. -/
def _root_.Leap.Refinement.Terms.RawTerm.absRange (lo hi : Nat) (d : Nat) : RawTerm → RawTerm
  | .free i => if lo ≤ i.val ∧ i.val < hi then .bound (d + (hi - 1 - i.val)) else .free i
  | .app f a => .app (f.absRange lo hi d) (a.absRange lo hi d)
  | .lam t b => .lam (t.absRange lo hi d) (b.absRange lo hi (d + 1))
  | .pi t b => .pi (t.absRange lo hi d) (b.absRange lo hi (d + 1))
  | .letE t x b => .letE (t.absRange lo hi d) (x.absRange lo hi d) (b.absRange lo hi (d + 1))
  | .proj n i s => .proj n i (s.absRange lo hi d)
  | t => t

theorem RawTerm.absRange_of_freeBound_le {lo hi : Nat} :
    ∀ {t : RawTerm} (d : Nat), t.freeBound ≤ lo → t.absRange lo hi d = t
  | .free w, _, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, ite_eq_right_iff]
    intro h'
    exfalso
    omega
  | .app f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le d (by omega : a.freeBound ≤ lo)]
  | .lam f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ lo)]
  | .pi f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ lo)]
  | .letE f x a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le d (by omega : x.freeBound ≤ lo),
      absRange_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ lo)]
  | .proj n i s, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d h]
  | .bound _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl

theorem RawTerm.absRange_empty (lo : Nat) : ∀ (t : RawTerm) (d : Nat), t.absRange lo lo d = t
  | .free w, _ => by
    simp only [RawTerm.absRange, ite_eq_right_iff]
    intro h'
    exfalso
    omega
  | .app f a, d => by simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo a d]
  | .lam f a, d => by simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo a (d + 1)]
  | .pi f a, d => by simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo a (d + 1)]
  | .letE f x a, d => by
    simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo x d,
      absRange_empty lo a (d + 1)]
  | .proj n i s, d => by simp only [RawTerm.absRange, absRange_empty lo s d]
  | .bound _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl

/-- Closing the variable `m` just above a range `[lo, m)` and then abstracting the range one binder
deeper is abstracting `[lo, m + 1)`. -/
theorem RawTerm.absRange_close {lo m : Nat} {x : U32} (hx : x.val = m) (hlo : lo ≤ m) :
    ∀ (t : RawTerm) (d : Nat), (t.close x d).absRange lo m (d + 1) = t.absRange lo (m + 1) d
  | .free w, d => by
    by_cases hw : w = x
    · subst hw
      simp only [RawTerm.close, ↓reduceIte, RawTerm.absRange,
        show lo ≤ w.val ∧ w.val < m + 1 from ⟨by omega, by omega⟩]
      simp only [and_self, ↓reduceIte, RawTerm.bound.injEq]
      omega
    · have hwv : w.val ≠ m := fun h => hw (UScalar.eq_of_val_eq (by omega))
      by_cases hc : lo ≤ w.val ∧ w.val < m
      · simp only [RawTerm.close, hw, ↓reduceIte, RawTerm.absRange, hc,
          show lo ≤ w.val ∧ w.val < m + 1 from ⟨hc.1, by omega⟩]
        simp only [and_self, ↓reduceIte, RawTerm.bound.injEq]
        omega
      · simp only [RawTerm.close, hw, ↓reduceIte, RawTerm.absRange, hc,
          show ¬(lo ≤ w.val ∧ w.val < m + 1) from by omega]
  | .app f a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d, absRange_close hx hlo a d]
  | .lam f a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d,
      absRange_close hx hlo a (d + 1)]
  | .pi f a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d,
      absRange_close hx hlo a (d + 1)]
  | .letE f y a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d,
      absRange_close hx hlo y d, absRange_close hx hlo a (d + 1)]
  | .proj n i s, d => by simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo s d]
  | .bound _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl

theorem node_clone (n : expr_ast.Node) : expr_ast.Node.Insts.CoreCloneClone.clone n = ok n := by
  cases n with
  | Const c us =>
    cases us <;> simp [expr_ast.Node.Insts.CoreCloneClone.clone,
      expr_ast.universe_args.UniverseArgs.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
      alloc.sync.Arc.clone, lift]
  | _ => simp [expr_ast.Node.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
      alloc.sync.Arc.clone, lift]

private theorem eq_spec_pair_u32 :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := fun k q => by
  rcases k with ⟨k1, k2⟩; rcases q with ⟨q1, q2⟩
  by_cases h1 : k1 = q1 <;> by_cases h2 : k2 = q2 <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq, liftFun2, core.cmp.impls.PartialEqU32.eq, h1, h2]

/-- The per-call memo map of `abstract_range`. -/
abbrev RangeMap := std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
  alloc.alloc.Global

/-- The per-call memo of `abstract_range`: each entry abstracts its key's term. -/
def RangeCacheOK (lo hi : U32) (sc : scope_backend.Storage)
    (cache : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global) : Prop :=
  ∀ e d r, cache.contents.lookup (e, d) = some r → ∃ raw,
    RawTermDenotes (termCell sc) e raw ∧ RawTermDenotes (termCell sc) r (raw.absRange lo.val (hi.val + 1) d.val)

theorem RangeCacheOK.mono {lo hi : U32} {a b : scope_backend.Storage}
    {cache : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global} (h : RangeCacheOK lo hi a cache) (hx : TermArenasExtend a b) :
    RangeCacheOK lo hi b cache := fun e d r hl => by
  obtain ⟨raw, h1, h2⟩ := h e d r hl
  exact ⟨raw, h1.mono hx.cells, h2.mono hx.cells⟩

private theorem range_get {cache : std.collections.hash.map.HashMap (U32 × U32) U32
      rustc_hash.FxBuildHasher alloc.alloc.Global} {k : U32 × U32} {o : Option U32}
    (h : std.collections.hash.map.HashMap.get (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) cache k = ok o) :
    o = cache.contents.lookup k := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, eq_spec_pair_u32⟩] at h
  simp only [bind_ok] at h
  rw [← Result.ok_injective h]
  rfl

private theorem range_insert {lo hi : U32} {nodes : scope_backend.Storage}
    {cache cache' : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global} {e d r : U32} {old : Option U32} {raw : RawTerm}
    (hc : RangeCacheOK lo hi nodes cache) (he : RawTermDenotes (termCell nodes) e raw)
    (hr : RawTermDenotes (termCell nodes) r (raw.absRange lo.val (hi.val + 1) d.val))
    (h : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache (e, d) r = ok (old, cache')) :
    RangeCacheOK lo hi nodes cache' := by
  intro e' d' r' hl
  unfold std.collections.hash.map.HashMap.insert at h
  rw [KernelModel.search_identity _ eq_spec_pair_u32] at h
  simp only [bind_ok] at h
  obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hcont : cache'.contents = cache.contents.put (e, d) r := by
    unfold KernelModel.withContents at hm2
    split at hm2
    · split at hm2
      · cases Result.ok_injective hm2; rfl
      · simp at hm2
    · rename_i p hp
      have hpk : p.1 = (e, d) := by
        have := List.find?_some hp
        simpa using this
      split at hm2
      · cases Result.ok_injective hm2; simp only [hpk]
      · simp at hm2
  rw [hcont] at hl
  by_cases hk : (e', d') = (e, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    rw [KernelModel.FiniteMap.lookup_put_same] at hl
    cases hl
    exact ⟨raw, he, hr⟩
  · rw [KernelModel.FiniteMap.lookup_put_other _ _ _ _ hk] at hl
    exact hc e' d' r' hl


private theorem RawNamesIn.absRange {N : Nat} (lo hi : Nat) :
    ∀ {t : RawTerm} (d : Nat), RawNamesIn N t → RawNamesIn N (t.absRange lo hi d)
  | .bound _, _, _ => trivial
  | .free w, _, _ => by simp only [RawTerm.absRange]; split <;> trivial
  | .sort _, _, _ => trivial
  | .const _ _, _, h => h
  | .app _ _, d, h => ⟨RawNamesIn.absRange lo hi d h.1, RawNamesIn.absRange lo hi d h.2⟩
  | .lam _ _, d, h => ⟨RawNamesIn.absRange lo hi d h.1, RawNamesIn.absRange lo hi (d + 1) h.2⟩
  | .pi _ _, d, h => ⟨RawNamesIn.absRange lo hi d h.1, RawNamesIn.absRange lo hi (d + 1) h.2⟩
  | .letE _ _ _, d, h =>
    ⟨RawNamesIn.absRange lo hi d h.1, RawNamesIn.absRange lo hi d h.2.1,
      RawNamesIn.absRange lo hi (d + 1) h.2.2⟩
  | .proj _ _ _, d, h => ⟨h.1, RawNamesIn.absRange lo hi d h.2⟩
  | .natLit _, _, _ => trivial
  | .strLit _, _, _ => trivial

private theorem range_finish {lo hi : U32} {t0 t t' : term.Terms} {cache cache' : RangeMap}
    {e d r : U32} {old : Option U32} {node : expr_ast.Node} {raw0 : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hc : RangeCacheOK lo hi t.scope cache)
    (hx : TermArenasExtend t0.scope t.scope)
    (hraw0 : RawTermDenotes (termCell t0.scope) e raw0)
    (hn : RawOfNode (termCell t.scope) node (raw0.absRange lo.val (hi.val + 1) d.val))
    (hnode : term.Terms.node t node = ok (r, t'))
    (hins : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache (e, d) r = ok (old, cache')) :
    StoreOK t'.u.levels t'.scope ∧ TermArenasExtend t0.scope t'.scope ∧ t'.u = t.u ∧
      (∀ N, AllCellNames N t0.scope → AllCellNames N t.scope → AllCellNames N t'.scope) ∧
      RangeCacheOK lo hi t'.scope cache' ∧
      ∀ raw, RawTermDenotes (termCell t0.scope) e raw →
        RawTermDenotes (termCell t'.scope) r (raw.absRange lo.val (hi.val + 1) d.val) := by
  obtain ⟨hok', hx', hu, -⟩ := terms_node_store_ok hok hnode
  obtain ⟨-, hspec⟩ := terms_node_spec hok.terms.store hnode
  obtain ⟨-, -, -, hr⟩ := node_raw hok.terms.store hn hnode
  have hx2 := hx.trans hx'
  refine ⟨hok', hx2, hu, fun N h0 h => AllCellNames.write (r := (some r, t'.scope)) hok hspec h
    (cellNamesIn_of_rawOfNode hn (RawNamesIn.absRange _ _ _ (rawNamesIn_of_cells h0 hraw0))), range_insert (hc.mono hx') (hraw0.mono hx2.cells) hr hins, fun raw hraw => ?_⟩
  rw [hraw.functional hraw0]
  exact hr

/-- `Storage::view_node` on a free-variable cell names its variable; on any other leaf the cell's
term has no free variables. -/
private theorem view_node_leaf {sc : scope_backend.Storage} {e : U32} {nv : scope_backend.NodeView}
    (hpwf : ArenaWF sc.packed)
    (h : scope_backend.Storage.view_node sc e = ok nv) :
    match nv with
    | .Free i => termCell sc e.val = some (.Free i)
    | .App .. | .Lam .. | .Pi .. | .Let .. | .Proj .. => True
    | _ => ∀ raw, RawTermDenotes (termCell sc) e raw → raw.freeBound = 0 := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := hpwf.arenaCell_of_packed_uncached hp
    rwa [cast_usize_val] at this
  cases hk : p.kind <;> simp only [hk] at h
  case App | Lam | Pi => cases Result.ok_injective h; trivial
  case Let | Proj =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; trivial
  case Free =>
    cases Result.ok_injective h
    simp only [termCell_eq, hcell, Option.bind_some, packedTerm, hk]
  all_goals
    cases Result.ok_injective h
    intro raw hraw
    obtain ⟨n, hn⟩ : ∃ n, termCell sc e.val = some n := by
      cases hraw <;> exact ⟨_, by assumption⟩
    have hr := raw_inv hn hraw
    simp only [termCell_eq, hcell, Option.bind_some, packedTerm, hk] at hn
    first
      | (cases hn; simp only [RawOfNode] at hr; subst hr; rfl)
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hn
         obtain ⟨_, _, _, _, rfl⟩ := hn
         simp only [RawOfNode] at hr; subst hr; rfl)

private theorem succ_val {d d' : U32} {msg : Str}
    (h : core.option.Option.expect (U32.checked_add d 1#u32) msg = ok d') :
    d'.val = d.val + 1 := by
  simpa using uscalar_checked_add_expect_val h

/-- `abstract_range::go` (`term.rs:283-321`): keeps the store invariant and the memo, and the
result denotes the range abstraction of its input at the current depth. -/
theorem abstract_range_go_ok (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = ok out →
      StoreOK t.u.levels t.scope → RangeCacheOK p.1 p.2 t.scope cache →
      StoreOK out.2.1.u.levels out.2.1.scope ∧ TermArenasExtend t.scope out.2.1.scope ∧ out.2.1.u = t.u ∧
        (∀ N, AllCellNames N t.scope → AllCellNames N out.2.1.scope) ∧
        RangeCacheOK p.1 p.2 out.2.1.scope out.2.2 ∧
        ∀ raw, RawTermDenotes (termCell t.scope) e raw →
          RawTermDenotes (termCell out.2.1.scope) out.1 (raw.absRange p.1.val (p.2.val + 1) depth.val) := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h hok hc
  obtain ⟨lo, hi⟩ := p
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  simp only [hs, bind_ok] at h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hfbm := free_at_freeBound hok.terms hm
  split at h
  · rename_i hle
    cases Result.ok_injective h
    refine ⟨hok, TermArenasExtend.refl _, rfl, fun _ h => h, hc, fun raw hraw => ?_⟩
    rw [RawTerm.absRange_of_freeBound_le _ (by rw [hfbm raw hraw]; exact hle)]
    exact hraw
  · rename_i hgt
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have ho' := range_get ho
    cases o with
    | some r =>
      cases Result.ok_injective h
      refine ⟨hok, TermArenasExtend.refl _, rfl, fun _ h => h, hc, fun raw hraw => ?_⟩
      obtain ⟨raw0, h1, h2⟩ := hc e depth r ho'.symm
      rw [hraw.functional h1]
      exact h2
    | none =>
      obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
      have hfbGt : ∀ raw, RawTermDenotes (termCell t.scope) e raw → lo.val < raw.freeBound :=
        fun raw hraw => by rw [hfbm raw hraw]; exact Nat.lt_of_not_le hgt
      have hdec : ∀ {x : expr_ast.Node}, termCell t.scope e.val = some x →
          ∃ raw0, RawTermDenotes (termCell t.scope) e raw0 := fun hx =>
        hok.terms.decodes e (termCell_some_lt hok.terms.store.packed hx)
      have hleaf := view_node_leaf hok.terms.store.packed hnv
      have hspec := view_node_spec hok.terms.store.packed hok.terms.store.extra hnv
      cases nv with
      | Free i2 =>
        have hcell : termCell t.scope e.val = some (.Free i2) := hleaf
        have hraw0 : RawTermDenotes (termCell t.scope) e (.free i2) := .free hcell
        have hfb := hfbGt _ hraw0
        have hlo : lo.val ≤ i2.val := by simp only [RawTerm.freeBound] at hfb; omega
        dsimp only at h
        split at h
        · rename_i hle2
          have hle2' : i2.val ≤ hi.val := hle2
          obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
          obtain ⟨⟨r, t1⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨⟨old, cache1⟩, hins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hv3 := uscalar_wrapping_sub_val hi i2 hle2'
          change (hi.wrapping_sub i2).val = hi.val - i2.val at hv3
          have hv4 := uscalar_checked_add_expect_val hi4
          have hnr : RawOfNode (termCell t.scope) (.Bound i4)
              ((RawTerm.free i2).absRange lo.val (hi.val + 1) depth.val) := by
            simp only [RawOfNode, RawTerm.absRange,
              show lo.val ≤ i2.val ∧ i2.val < hi.val + 1 from ⟨hlo, by omega⟩]
            simp only [and_self, ↓reduceIte, RawTerm.bound.injEq]
            omega
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := range_finish hok hc (TermArenasExtend.refl _) hraw0 hnr hnode hins
          exact ⟨a1, a2, a3, fun N h => a4 N h h, a5, a6⟩
        · rename_i hgt2
          have hgt2' : ¬ i2.val ≤ hi.val := hgt2
          cases Result.ok_injective h
          refine ⟨hok, TermArenasExtend.refl _, rfl, fun _ h => h, hc, fun raw hraw => ?_⟩
          rw [hraw.functional hraw0]
          simp only [RawTerm.absRange,
            show ¬(lo.val ≤ i2.val ∧ i2.val < hi.val + 1) from by omega, ↓reduceIte]
          exact hraw0
      | App a b =>
        have hcell := hspec
        obtain ⟨raw0, hraw0⟩ := hdec hcell
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hn1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hn2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache3⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
        obtain ⟨hok3, hx3, hu3, hn3, hc3, hr3⟩ := range_finish (node := .App i2 i3) (d := depth) hok2 hc2 (hx1.trans hx2) hraw0
          ⟨_, _, rfl, (hr1 ra ha).mono hx2.cells, hr2 rb (hb.mono hx1.cells)⟩ hnode hins
        exact ⟨hok3, hx3, hu3.trans (hu2.trans hu1), fun N h => hn3 N h (hn2 N (hn1 N h)), hc3, hr3⟩
      | Lam a b =>
        have hcell := hspec
        obtain ⟨raw0, hraw0⟩ := hdec hcell
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hn1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        obtain ⟨⟨i4, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hn2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache3⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
        have hb' := hr2 rb (hb.mono hx1.cells)
        rw [succ_val hi3] at hb'
        obtain ⟨hok3, hx3, hu3, hn3, hc3, hr3⟩ := range_finish (node := .Lam i2 i4) (d := depth) hok2 hc2 (hx1.trans hx2) hraw0
          ⟨_, _, rfl, (hr1 ra ha).mono hx2.cells, hb'⟩ hnode hins
        exact ⟨hok3, hx3, hu3.trans (hu2.trans hu1), fun N h => hn3 N h (hn2 N (hn1 N h)), hc3, hr3⟩
      | Pi a b =>
        have hcell := hspec
        obtain ⟨raw0, hraw0⟩ := hdec hcell
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hn1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        obtain ⟨⟨i4, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hn2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache3⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
        have hb' := hr2 rb (hb.mono hx1.cells)
        rw [succ_val hi3] at hb'
        obtain ⟨hok3, hx3, hu3, hn3, hc3, hr3⟩ := range_finish (node := .Pi i2 i4) (d := depth) hok2 hc2 (hx1.trans hx2) hraw0
          ⟨_, _, rfl, (hr1 ra ha).mono hx2.cells, hb'⟩ hnode hins
        exact ⟨hok3, hx3, hu3.trans (hu2.trans hu1), fun N h => hn3 N h (hn2 N (hn1 N h)), hc3, hr3⟩
      | Let a v b =>
        have hcell := hspec
        obtain ⟨raw0, hraw0⟩ := hdec hcell
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hn1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hn2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        obtain ⟨⟨i5, t3, cache3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨hok3, hx3, hu3, hn3, hc3, hr3⟩ := ih _ _ _ _ _ h3 hok2 hc2
        obtain ⟨⟨r, t4⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache4⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := raw_inv hcell hraw0
        have hb' := hr3 rb ((hb.mono hx1.cells).mono hx2.cells)
        rw [succ_val hi4] at hb'
        obtain ⟨hok4, hx4, hu4, hn4, hc4, hr4⟩ := range_finish (node := .Let i2 i3 i5) (d := depth) hok3 hc3 ((hx1.trans hx2).trans hx3) hraw0
          ⟨_, _, _, rfl, ((hr1 ra ha).mono hx2.cells).mono hx3.cells, (hr2 rv (hv.mono hx1.cells)).mono hx3.cells, hb'⟩
          hnode hins
        exact ⟨hok4, hx4, hu4.trans (hu3.trans (hu2.trans hu1)), fun N h => hn4 N h (hn3 N (hn2 N (hn1 N h))), hc4, hr4⟩
      | Proj pn pi a =>
        have hcell := hspec
        obtain ⟨raw0, hraw0⟩ := hdec hcell
        obtain ⟨⟨i3, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hn1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨⟨r, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache2⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rfl, ha⟩ := raw_inv hcell hraw0
        obtain ⟨hok2, hx2, hu2, hn2, hc2, hr2⟩ := range_finish (node := .Proj pn pi i3) (d := depth) hok1 hc1 hx1 hraw0
          ⟨_, rfl, hr1 ra ha⟩ hnode hins
        exact ⟨hok2, hx2, hu2.trans hu1, fun N h => hn2 N h (hn1 N h), hc2, hr2⟩
      | _ =>
        cases Result.ok_injective h
        refine ⟨hok, TermArenasExtend.refl _, rfl, fun _ h => h, hc, fun raw hraw => ?_⟩
        rw [RawTerm.absRange_of_freeBound_le _ (by rw [hleaf raw hraw]; exact Nat.zero_le _)]
        exact hraw

/-- `Terms::abstract_range` (`term.rs:282-323`). -/
theorem abstract_range_ok {t t' : term.Terms} {e lo hi r : U32} (hok : StoreOK t.u.levels t.scope)
    (h : term.Terms.abstract_range t e lo hi = ok (r, t')) :
    StoreOK t'.u.levels t'.scope ∧ TermArenasExtend t.scope t'.scope ∧ t'.u = t.u ∧
      (∀ N, AllCellNames N t.scope → AllCellNames N t'.scope) ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw →
        RawTermDenotes (termCell t'.scope) r (raw.absRange lo.val (hi.val + 1) 0) := by
  unfold term.Terms.abstract_range at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, t1, c⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hc : RangeCacheOK lo hi t.scope hm := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    intro e' d' r' hl
    simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl
  obtain ⟨hok', hx, hu, hn, _, hr⟩ := abstract_range_go_ok (lo, hi) t e 0#u32 hm _ hgo hok hc
  exact ⟨hok', hx, hu, hn, hr⟩


end Layered.Terms
