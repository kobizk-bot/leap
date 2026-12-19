import Model.ProofParts
import Layered.Check.HintUnpacked
import Layered.Stateful.Rep
import Layered.Session.Transactions
import Layered.Stateful.Reframe
import Layered.Check.EntryPhysNew
import Layered.Check.Unwind
import Layered.Check.TermsPrivExt

/-!
# Per-call frames of the session builders and transaction steps

What each builder and transaction step changes of an input, as an equation between structures,
together with what it keeps of the representation (ledgers, leases, backings) and the facts on the new
state that `Rep`'s parts read: interning a name component (`str_name`, `num_name`), appending a level
or a node, building a new input, and the steps of `checkpoint_after_flush`, `commit_checkpoint` and
`rollback` on idle views.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Check.HintUnpacked Layered.Session Layered.Sim

namespace Layered.Stateful

open scoped Model.ProofParts

/-! ### What the steps keep of the representation -/

theorem Unleased.of_backing {s s' : parse.Input} (h : Unleased s) (he : EnvBackingKept s.env s'.env)
    (ht : TermsBackingKept s.t s'.t) : Unleased s' := by
  obtain ⟨e1, e2, e3, e4, -, -, -, -, -, -, e11, -⟩ := he
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, -, -, -, -, -, -, -, t15, t16, -, -, t19, -, t21, -, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e3]; exact h3, by rw [e4]; exact h4,
    by rw [t1]; exact h5, by rw [t2]; exact h6, by rw [t3]; exact h7, by rw [t4]; exact h8,
    by rw [t5]; exact h9, by rw [t6]; exact h10, by rw [t7]; exact h11, by rw [t15]; exact h12,
    by rw [t16]; exact h13, by rw [t19]; exact h14, by rw [t21]; exact h15, by rw [e11]; exact h16⟩


/-! ### Interning a name component -/

/-- A `contains_key` hit on the name map is a name `nameGet` finds. -/
private theorem nameGet_of_contains {ev : env.Environment} {q : alloc.sync.Arc Str}
    (h : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) q = Result.ok true) :
    ∃ m, nameGet ev q = Result.ok (some m) := by
  obtain ⟨o, ho, hbo⟩ := name_map_contains_key h
  cases o with
  | none => cases hbo
  | some m => exact ⟨m, ho⟩

/-- `record_new_name` with every display tracked pushes the display as the next name and leaves it
resolvable in the name map. -/
private theorem record_new_name_display {ev ev' : env.Environment} {n n' : U32} {key : env.NameKey}
    {display : alloc.sync.Arc Str}
    (h : env.Environment.record_new_name ev n key display true = Result.ok (n', ev'))
    (hw : ArenaWF ev.names) (hb : arenaLen ev.names < Usize.max) :
    n' = n ∧ arenaCell ev'.names (arenaLen ev.names) = some display ∧
      ∃ m, nameGet ev' display = Result.ok (some m) := by
  unfold env.Environment.record_new_name at h
  obtain ⟨a, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [↓reduceIte, bind_ok] at h
  obtain ⟨a1, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone] at ha1
  cases Result.ok_injective ha1
  obtain ⟨a2, ha2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨-, -, -, hcell, -⟩ := arena_push_wf hw hb ha2
  obtain ⟨b, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨m, hm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    simp only [lift] at hm
    cases Result.ok_injective hm
    obtain ⟨b1, hb1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · rename_i hb1t
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      subst hb1t
      obtain ⟨m', hm'⟩ := nameGet_of_contains hb1
      exact ⟨rfl, hcell, m', hm'⟩
    · obtain ⟨⟨m1, back⟩, hmm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨m2, hm2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold env.Environment.name_map_mut at hmm
      obtain ⟨⟨i, i1⟩, -, hmm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmm
      obtain ⟨⟨mm, mb⟩, hmk, hmm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmm
      simp only [alloc.sync.Arc.make_mut] at hmk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
      refine ⟨rfl, hcell, n, ?_⟩
      unfold nameGet
      simp only [alloc.sync.Arc.deref]
      rw [map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := id) (fun _ => rfl)
        lawfulEq_str hm2 display]
      simp
  · obtain ⟨⟨o, gb⟩, hgm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    rw [alloc.sync.Arc.get_mut.eq_source] at hgm
    simp only [alloc.sync.Arc.get_mut.source] at hgm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgm)
    obtain ⟨⟨b1, map1⟩, hia, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hspec := map_get_insert_if_absent _ _ _ Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      Str.Insts.Leap_kernelStorageStableHash _ (core.clone.CloneArc Str) lawfulEq_arcStr
      (B := core.borrow.BorrowArc Str) (f := id) (fun _ => rfl) lawfulEq_str hia
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · rename_i hb1t
      obtain ⟨⟨i, i1⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨rfl, hcell, n, ?_⟩
      unfold nameGet
      simp only [alloc.sync.Arc.deref, Option.getD]
      rw [(hspec.1 hb1t).2 display]
      simp
    · rename_i hb1f
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hmeq, w, hw⟩ := hspec.2 (by simpa using hb1f)
      have hc : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
          PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) display = Result.ok true := by
        unfold storage.Map.contains_key
        simp only [alloc.sync.Arc.deref] at hw ⊢
        rw [hw, bind_ok]
        rfl
      obtain ⟨m', hm'⟩ := nameGet_of_contains hc
      refine ⟨rfl, hcell, m', ?_⟩
      unfold nameGet at hm' ⊢
      simp only [Option.getD, hmeq]
      exact hm'

private theorem try_from_u32_val {i : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError} {n : U32}
    {msg : Str} (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = Result.ok r)
    (hn : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = Result.ok n) :
    n.val = i.val := by
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i
  rw [hr, WP.spec_ok] at hsp
  cases r with
  | Err _ => simp [core.result.Result.expect] at hn
  | Ok x =>
    simp only [core.result.Result.expect] at hn
    cases Result.ok_injective hn
    by_cases hle : i.val ≤ U32.max
    · obtain ⟨x', hx', hval⟩ := hsp.1 hle
      cases hx'
      exact hval
    · cases hsp.2 (by omega)

/-- `intern_name_in` with every display tracked, returning the next name slot at a non-root key:
the key was fresh, and the slot holds a display the new name map resolves. -/
private theorem intern_name_in_fresh {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (hk : key ≠ .Root) (hnt : NameTablesOK ev) (hfresh : n.val = arenaLen ev.names)
    (h : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    ∃ d, arenaCell ev'.names n.val = some d ∧ ∃ m, nameGet ev' d = Result.ok (some m) := by
  obtain ⟨hwN, hwK, hlen, -, -, -, hint, -, -⟩ := hnt
  unfold env.Environment.intern_name_in at h
  obtain ⟨i, hi, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hi' := arena_len_of_bounded hwN.bounded hi
  obtain ⟨r, hr, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hn0v : n0.val = arenaLen ev.names := by rw [try_from_u32_val hr hn0, hi']
  obtain ⟨⟨e, eb⟩, he, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i found
    obtain ⟨rfl, -, -⟩ := (by simpa using (Result.ok_injective h).symm :
      n = found ∧ ev' = _ ∧ buf' = buf)
    have hg := map_get_entry_occupied_val _ _ _ _ env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      (fun _ => rfl) lawfulEq_nameKey he
    have := hwK.some_lt (hint key n hg)
    omega
  · rename_i entry
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hkey : key1 = key := by
      apply map_entry_with_key (hC := nameKey_clone) (he := he) (hwk := hwk)
    obtain ⟨(s : Sum (String × env.NameKey × alloc.sync.Arc Str) (U32 × env.Environment × String)), hs, h⟩ :=
      Leap.Refinement.Fixpoint.bind_eq_ok h
    cases s with
    | inr t =>
      cases key1 with
      | Root => exact absurd hkey.symm hk
      | Str pre part =>
        obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨buf1, key2, display⟩ := t
      simp only at h
      obtain ⟨i1, hi1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨_, hma, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨entry2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨found, self1⟩, hrec, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl, -⟩ := (by simpa using (Result.ok_injective h).symm :
        n = found ∧ ev' = self1 ∧ buf' = buf1)
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      have hne : (UScalar.cast .Usize n0 != core.num.Usize.MAX) = true := by
        unfold massert at hma
        split at hma
        · assumption
        · simp at hma
      have hb : arenaLen ev.names < Usize.max := by
        rw [← hn0v]
        exact name_index_room hne
      obtain ⟨-, hcell, m, hm⟩ := record_new_name_display hrec hwN hb
      exact ⟨display, by rw [hfresh]; exact hcell, m, hm⟩

/-- `Environment::str_name` tracks every display it creates (`record_new_name` with
`track_all_displays`): a fresh slot's display resolves in the new name map, to the fresh slot or to an
older slot that already had that display. -/
theorem str_name_fresh_display {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) (hfresh : n.val = arenaLen ev.names) :
    ∀ q, arenaCell ev'.names n.val = some q → ∃ m, nameGet ev' q = Result.ok (some m) := by
  intro q hq
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.str_name at h
  obtain ⟨buf, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.str_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  obtain ⟨a, -, hin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hin
  rw [hev] at hin
  obtain ⟨d, hd, m, hm⟩ := intern_name_in_fresh (fun hr => by cases hr) hnt hfresh hin
  rw [hd] at hq
  cases hq
  exact ⟨m, hm⟩

/-- `Environment::num_name` tracks every display it creates: a fresh slot's display resolves in the new
name map. -/
theorem num_name_fresh_display {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) (hfresh : n.val = arenaLen ev.names) :
    ∀ q, arenaCell ev'.names n.val = some q → ∃ m, nameGet ev' q = Result.ok (some m) := by
  intro q hq
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.num_name at h
  obtain ⟨buf, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  rw [hev] at hin
  obtain ⟨d, hd, m, hm⟩ := intern_name_in_fresh (fun hr => by cases hr) hnt hfresh hin
  rw [hd] at hq
  cases hq
  exact ⟨m, hm⟩

/-- `record_new_name` with every display tracked keeps every name the name map resolved. -/
private theorem record_new_name_keep {ev ev' : env.Environment} {n n' : U32} {key : env.NameKey}
    {display : alloc.sync.Arc Str}
    (h : env.Environment.record_new_name ev n key display true = Result.ok (n', ev')) :
    ∀ q m, nameGet ev q = Result.ok (some m) → nameGet ev' q = Result.ok (some m) := by
  intro q m hq
  unfold env.Environment.record_new_name at h
  obtain ⟨a, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [↓reduceIte, bind_ok] at h
  obtain ⟨a1, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone] at ha1
  cases Result.ok_injective ha1
  obtain ⟨a2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨mm, hm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    simp only [lift] at hm
    cases Result.ok_injective hm
    obtain ⟨b1, hb1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hq
    · rename_i hb1f
      obtain ⟨⟨m1, back⟩, hmm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨m2, hm2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold env.Environment.name_map_mut at hmm
      obtain ⟨⟨i, i1⟩, -, hmm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmm
      obtain ⟨⟨mm', mb⟩, hmk, hmm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmm
      simp only [alloc.sync.Arc.make_mut] at hmk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
      obtain ⟨o, ho, hbo⟩ := name_map_contains_key hb1
      have hne : q ≠ display := by
        rintro rfl
        rw [hq] at ho
        cases Result.ok_injective ho
        simp only [Option.isSome_some] at hbo
        subst hbo
        simp at hb1f
      unfold nameGet at hq ⊢
      simp only [alloc.sync.Arc.deref] at hq ⊢
      rw [map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := id) (fun _ => rfl)
        lawfulEq_str hm2 q, ite_eq_right (show ¬ q = id display from hne)]
      exact hq
  · obtain ⟨⟨o, gb⟩, hgm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    rw [alloc.sync.Arc.get_mut.eq_source] at hgm
    simp only [alloc.sync.Arc.get_mut.source] at hgm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgm)
    obtain ⟨⟨b1, map1⟩, hia, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hspec := map_get_insert_if_absent _ _ _ Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      Str.Insts.Leap_kernelStorageStableHash _ (core.clone.CloneArc Str) lawfulEq_arcStr
      (B := core.borrow.BorrowArc Str) (f := id) (fun _ => rfl) lawfulEq_str hia
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · rename_i hb1t
      obtain ⟨⟨i, i1⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨habs, heq⟩ := hspec.1 hb1t
      have hc : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
          PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) display = Result.ok false := by
        unfold storage.Map.contains_key
        simp only [alloc.sync.Arc.deref] at habs ⊢
        rw [habs, bind_ok]
        rfl
      obtain ⟨o, ho, hbo⟩ := name_map_contains_key hc
      have hne : q ≠ display := by
        rintro rfl
        rw [hq] at ho
        cases Result.ok_injective ho
        simp at hbo
      unfold nameGet at hq ⊢
      simp only [alloc.sync.Arc.deref, Option.getD] at hq ⊢
      rw [heq q, ite_eq_right (show ¬ q = id display from hne)]
      exact hq
    · rename_i hb1f
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hmeq, -⟩ := hspec.2 (by simpa using hb1f)
      unfold nameGet at hq ⊢
      simp only [Option.getD, hmeq]
      exact hq

/-- `intern_name_in` with every display tracked keeps every name the name map resolved. -/
private theorem intern_name_in_keep {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (h : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    ∀ q m, nameGet ev q = Result.ok (some m) → nameGet ev' q = Result.ok (some m) := by
  intro q m hq
  unfold env.Environment.intern_name_in at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨nn, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨e, eb⟩, he, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i found
    obtain ⟨-, rfl, -⟩ := (by simpa using (Result.ok_injective h).symm :
      n = found ∧ ev' = _ ∧ buf' = buf)
    exact hq
  · rename_i entry
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨(s : Sum (String × env.NameKey × alloc.sync.Arc Str) (U32 × env.Environment × String)), hs, h⟩ :=
      Leap.Refinement.Fixpoint.bind_eq_ok h
    cases s with
    | inr t =>
      cases key1 with
      | Root =>
        cases Result.ok_injective hs
        obtain ⟨-, rfl, -⟩ := (by simpa using (Result.ok_injective h).symm :
          n = 0#u32 ∧ ev' = _ ∧ buf' = buf)
        exact hq
      | Str pre part =>
        obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨buf1, key2, display⟩ := t
      simp only at h
      obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨entry2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨found, self1⟩, hrec, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨-, rfl, -⟩ := (by simpa using (Result.ok_injective h).symm :
        n = found ∧ ev' = self1 ∧ buf' = buf1)
      exact record_new_name_keep hrec q m hq

/-- `intern_name_in` at a fresh-or-existing structural key under a live parent keeps the name keys
consistent, extends both arenas, and keeps every resolved name. -/
private theorem intern_name_in_keys {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (hk : NameKeysOK ev)
    (hkey : ∀ p s, key = .Str p s → p.val < arenaLen ev.names ∧ ∃ str, strToUTF8? s = some str)
    (hkeyN : ∀ p k, key = .Num p k → p.val < arenaLen ev.names)
    (h : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    NameKeysOK ev' ∧ ArenaExtends ev.names ev'.names ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
    arenaCell ev'.name_keys n.val = some key ∧ n.val < arenaLen ev'.names ∧
    ∀ q m, nameGet ev q = Result.ok (some m) → nameGet ev' q = Result.ok (some m) := by
  have hnt := hk.tables
  obtain ⟨hnt', -, hcell, hxK⟩ := intern_name_tables hnt h
  obtain ⟨hshape, -, -⟩ := intern_name_shape hnt h
  obtain ⟨-, hxN, -⟩ := intern_name_facts hnt h
  have hkeep := intern_name_in_keep h
  have hlenK : arenaLen ev.names = arenaLen ev.name_keys := hnt.2.2.1
  have hlt : n.val < arenaLen ev'.names := by rw [hnt'.2.2.1]; exact hnt'.2.1.some_lt hcell
  have hsP : ∀ i p s, arenaCell ev'.name_keys i = some (.Str p s) → p.val < i := by
    intro i p s hi
    rcases hshape i _ hi with ho | ⟨rfl, -, hk', -⟩
    · exact hk.strParent i p s ho
    · rw [← hlenK]; exact (hkey p s hk'.symm).1
  have hnP : ∀ i p k, arenaCell ev'.name_keys i = some (.Num p k) → p.val < i := by
    intro i p k hi
    rcases hshape i _ hi with ho | ⟨rfl, -, hk', -⟩
    · exact hk.numParent i p k ho
    · rw [← hlenK]; exact hkeyN p k hk'.symm
  refine ⟨⟨hnt', hsP, hnP, fun i p s hi => ?_, fun sp hsp n' q hd hq => ?_⟩, hxN, hxK, hcell, hlt, hkeep⟩
  · rcases hshape i _ hi with ho | ⟨-, -, hk', -⟩
    · exact hk.utf8 i p s ho
    · exact (hkey p s hk'.symm).2
  · by_cases hold : n'.val < arenaLen ev.name_keys
    · have hd0 := denotes_restrict (keys := arenaCell ev.name_keys)
        (fun i hi => by
          obtain ⟨x, hx⟩ := hnt.2.1.cells i hi
          rw [hx]
          exact hxK _ _ hx) hsP hnP hd hold
      have hq0 : arenaCell ev.names n'.val = some q := by
        obtain ⟨x, hx⟩ := hnt.1.cells n'.val (by rw [hlenK]; exact hold)
        have := hxN _ _ hx
        rw [hq] at this
        cases this
        exact hx
      exact hkeep q n' (hk.spelling sp hsp n' q hd0 hq0)
    · have hk' : ∃ k, arenaCell ev'.name_keys n'.val = some k := by
        cases hd with
        | root hc => exact ⟨_, hc⟩
        | str hc _ _ => exact ⟨_, hc⟩
        | num hc _ => exact ⟨_, hc⟩
      obtain ⟨k, hk'⟩ := hk'
      rcases hshape _ _ hk' with ho | ⟨-, -, -, d, hd', hm'⟩
      · exact absurd (hnt.2.1.some_lt ho) hold
      · obtain ⟨m, hm⟩ := hm' rfl
        rw [hd'] at hq
        cases hq
        have hmn := spelling_of_mapped hnt' hsp hd hd' hm
        subst hmn
        exact hm

/-- `Environment::str_name` on consistent name tables returns the slot of the key `.Str pre part`,
an existing one or a fresh one at the end of both arenas: the tables stay consistent, both arenas
are extended, and every name the map resolved resolves as before (a fresh key's display enters the
name map only when no name has it yet). -/
theorem str_name_keys {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hk : NameKeysOK ev) (hc : ev.compact_name_intern = none) (hpre : pre.val < arenaLen ev.names)
    (hutf : ∃ str, strToUTF8? part = some str)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ArenaExtends ev.names ev'.names ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
    arenaCell ev'.name_keys n.val = some (.Str pre part) ∧ n.val < arenaLen ev'.names ∧
    ∀ q m, nameGet ev q = Result.ok (some m) → nameGet ev' q = Result.ok (some m) := by
  obtain ⟨buf, buf', hin⟩ := str_name_intern hc h
  exact intern_name_in_keys hk (fun p s he => by cases he; exact ⟨hpre, hutf⟩) (fun _ _ he => by cases he) hin

/-- `Environment::num_name` on consistent name tables returns the slot of the key `.Num pre num`,
an existing one or a fresh one at the end of both arenas. -/
theorem num_name_keys {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hk : NameKeysOK ev) (hc : ev.compact_name_intern = none) (hpre : pre.val < arenaLen ev.names)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ArenaExtends ev.names ev'.names ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
    arenaCell ev'.name_keys n.val = some (.Num pre num) ∧ n.val < arenaLen ev'.names ∧
    ∀ q m, nameGet ev q = Result.ok (some m) → nameGet ev' q = Result.ok (some m) := by
  obtain ⟨buf, buf', hin⟩ := num_name_intern hc h
  exact intern_name_in_keys hk (fun _ _ he => by cases he) (fun p k he => by cases he; exact hpre) hin

/-! ### Appending a level or a node -/

/-- Interning a level keeps the level arena's leases and base, and the interner's leases and
whether its base is mapped. -/
theorem level_intern_backing {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    a'.leases = a.leases ∧ a'.base = a.base ∧ m'.leases = m.leases ∧
      m'.base.flat.isNone = m.base.flat.isNone := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨s, hs, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a ∧ p.2.2 = m := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨b1, _, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨rfl, rfl⟩
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          cases Result.ok_injective h
          unfold verified_arena.Arena.push at ha1
          obtain ⟨_, _, ha1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ha1
          cases Result.ok_injective ha1
          obtain ⟨hl, hf⟩ := interner_insert_backing hm1
          exact ⟨rfl, rfl, hl, hf⟩
    | inr p =>
      obtain ⟨hp1, hp2⟩ := hsEq p rfl
      cases Result.ok_injective h
      simp only at hp1 hp2
      subst hp1 hp2
      exact ⟨rfl, rfl, rfl, rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem terms_level_backing {t t' : term.Terms} {u : level_ast.Univ} {l : U32}
    (ht : term.Terms.level t u = Result.ok (l, t')) :
    t'.scope = t.scope ∧ TermsBackingKept t t' := by
  unfold term.Terms.level at ht
  obtain ⟨⟨i, u'⟩, hu', ht⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ht
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
  unfold term.Universes.level at hu'
  obtain ⟨⟨o, a', m'⟩, hint, hu'⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu'
  obtain ⟨_, _, hu'⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hu')
  obtain ⟨hl, hb, hml, hmf⟩ := level_intern_backing hint
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hl, by simp only [hb], hml, hmf, id⟩

/-- `Input::level` (`parse.rs:787-792`) changes only the term store's universes, keeping the
representation. -/
theorem input_level_frame {s s' : parse.Input} {u : level_ast.Univ} {l : U32}
    (h : parse.Input.level s u = Result.ok (l, s')) :
    ∃ t', term.Terms.level s.t u = Result.ok (l, t') ∧ s' = { s with t := t' } ∧
      t'.scope = s.t.scope ∧ TermsBackingKept s.t t' := by
  unfold parse.Input.level at h
  split at h
  · obtain ⟨⟨i, t⟩, ht, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨t, ht, rfl, terms_level_backing ht⟩
  · iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i, t⟩, ht, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨t, ht, rfl, terms_level_backing ht⟩
  · obtain ⟨⟨i, t⟩, ht, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨t, ht, rfl, terms_level_backing ht⟩

/-! ### Appending a node keeps the storage's representation -/

/-- The page-reading bases carried by expression storage, including the packed hint index. -/
structure ScopePageBasesKept (s t : scope_backend.Storage) : Prop where
  packed : t.packed.base = s.packed.base
  extra : t.extra.base = s.extra.base
  levelArgs : t.level_args.base = s.level_args.base
  wideMasks : t.wide_masks.base = s.wide_masks.base
  nats : t.nats.base = s.nats.base
  strs : t.strs.base = s.strs.base
  freeBounds : t.free_bounds.base = s.free_bounds.base
  packedHints : t.hints.packed = s.hints.packed

private theorem scope_page_bases_of_key {s t : scope_backend.Storage}
    (key : scopeKey t = scopeKey s) : ScopePageBasesKept s t := by
  simp only [scopeKey, Prod.mk.injEq] at key
  obtain ⟨⟨_, packed⟩, ⟨_, extra⟩, ⟨_, args⟩, ⟨_, masks⟩, ⟨_, nats⟩, ⟨_, strs⟩,
    ⟨_, bounds⟩, _, _, hints, _⟩ := key
  exact ⟨packed, extra, args, masks, nats, strs, bounds, hints⟩

private theorem construct_key {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {levels : verified_arena.Arena level_ast.Univ} {o : Option U32}
    (h : scope_backend.Storage.construct s nd levels = Result.ok (o, s')) : scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.construct at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    exact storage_node_key h
  · cases Result.ok_injective h; rfl

private theorem scopeKey_backing {t : term.Terms} {sc : scope_backend.Storage}
    (hk : scopeKey sc = scopeKey t.scope) : TermsBackingKept t { t with scope := sc } := by
  simp only [scopeKey, Prod.mk.injEq] at hk
  obtain ⟨⟨l0, b0⟩, ⟨l1, b1⟩, ⟨l2, b2⟩, ⟨l3, b3⟩, ⟨l4, b4⟩, ⟨l5, b5⟩, ⟨l6, b6⟩, ⟨hh, hf⟩, ⟨hp, hpf⟩, hpk, hbl⟩ := hk
  exact ⟨l0, l1, l2, l3, l4, l5, l6, by rw [b0], by rw [b1], by rw [b2], by rw [b3], by rw [b4],
    by rw [b5], by rw [b6], hh, hp, hpk, hbl, rfl, rfl, rfl, rfl, HintBasesUnpacked.of_isNone hf hpf⟩

/-- Artifact node construction preserves the backing arenas and their leases. -/
theorem construct_artifact_backing {t : term.Terms} {sc : scope_backend.Storage}
    {nd : expr_ast.Node} {poly : Bool} {o : Option U32}
    (h : scope_backend.Storage.construct_artifact t.scope nd poly = Result.ok (o, sc)) :
    TermsBackingKept t { t with scope := sc } ∧
    sc.packed.base = t.scope.packed.base ∧ sc.extra.base = t.scope.extra.base ∧
    sc.level_args.base = t.scope.level_args.base ∧ sc.wide_masks.base = t.scope.wide_masks.base ∧
    sc.nats.base = t.scope.nats.base ∧ sc.strs.base = t.scope.strs.base ∧
    sc.free_bounds.base = t.scope.free_bounds.base := by
  have kept := storage_node_key h
  have frame := scopeKey_backing (t := t) kept
  simp only [scopeKey, Prod.mk.injEq] at kept
  obtain ⟨⟨_, packed⟩, ⟨_, extra⟩, ⟨_, levelArgs⟩, ⟨_, wideMasks⟩, ⟨_, nats⟩, ⟨_, strs⟩,
    ⟨_, freeBounds⟩, _⟩ := kept
  exact ⟨frame, packed, extra, levelArgs, wideMasks, nats, strs, freeBounds⟩

theorem terms_node_backing {t t' : term.Terms} {nd : expr_ast.Node} {e : U32}
    (h : term.Terms.node t nd = Result.ok (e, t')) : t'.u = t.u ∧ TermsBackingKept t t' := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, sc⟩, hc, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hk := construct_key hc
  exact ⟨rfl, scopeKey_backing hk⟩


/-- `Input::node` (`parse.rs:794-799`) changes only the term store's expression storage, keeping
the representation. -/
theorem input_node_frame {s s' : parse.Input} {nd : expr_ast.Node} {e : U32}
    (h : parse.Input.node s nd = Result.ok (e, s')) :
    ∃ t', term.Terms.node s.t nd = Result.ok (e, t') ∧ s' = { s with t := t' } ∧
      t'.u = s.t.u ∧ TermsBackingKept s.t t' := by
  unfold parse.Input.node at h
  obtain ⟨sm, hsm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at hsm
  · cases Result.ok_injective hsm
    simp only at h
    iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i2, t⟩, ht, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨t, ht, rfl, terms_node_backing ht⟩
  · cases Result.ok_injective hsm
    simp only at h
    iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i2, t⟩, ht, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨t, ht, rfl, terms_node_backing ht⟩
  · obtain ⟨⟨i, t⟩, ht, hsm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsm
    cases Result.ok_injective hsm
    simp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨t, ht, rfl, terms_node_backing ht⟩

private theorem arena_default_rep {α : Type} {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    a.leases = 0#usize ∧ a.base.flat = none := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at h
  simp only [lift, bind_ok, alloc.sync.Arc.new] at h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

private theorem interner_default_rep {K V : Type} {i : verified_interner.Interner K V}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default K V = Result.ok i) :
    i.leases = 0#usize ∧ i.base.flat = none := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  obtain ⟨m, hm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new] at ha
  cases Result.ok_injective ha
  cases Result.ok_injective h
  unfold storage.Map.Insts.CoreDefaultDefault.default at hm
  obtain ⟨_, _, hm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hm
  obtain ⟨_, _, hm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hm
  cases Result.ok_injective hm
  exact ⟨rfl, rfl⟩

/-! ### A new input -/

private theorem decls_default_get {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (h : storage.Map.Insts.CoreDefaultDefault.default U32 (alloc.sync.Arc env.Decl) = Result.ok m) (n : U32) :
    lookupDeclInMap m n = Result.ok none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhm
  cases Result.ok_injective hhm
  unfold lookupDeclInMap storage.Map.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp [KernelModel.FiniteMap.empty, core.option.Option.is_none]

/-- `Environment::new` (`env.rs`): consistent name tables holding only the root, no partial
declaration, no compact interning table, no written set, unheld ledgers, unleased name arenas, no
saved-declarations undo, and nothing packed. -/
theorem env_new_rep {e : env.Environment} (he : env.Environment.new = Result.ok e) :
    NameKeysOK e ∧ PartialShape e ∧ e.compact_name_intern = none ∧ e.written = none ∧
    e.decls_ledger.holders.val = [] ∧ e.names_ledger.holders.val = [] ∧
    e.names.leases = 0#usize ∧ e.name_keys.leases = 0#usize ∧ e.saved_decls_undo = 0#usize ∧
    e.names.base.flat = none ∧ e.name_keys.base.flat = none := by
  obtain ⟨hnt, -⟩ := env_new_tables he
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
  obtain ⟨a1, ha1, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨m, hm, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hmut, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨m2, hm2, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  have hev := Result.ok_injective he
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨dec, hdec, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨nms, hnms, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨nmap, hnmap, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨nks, hnks, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨nint, hnint, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨o, ho, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨o1, ho1, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨ml, hml, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨ml1, hml1, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  obtain ⟨o2, ho2, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  have he0' := Result.ok_injective he0
  unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmut
  obtain ⟨⟨i, i1⟩, -, hmut⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmut
  simp only [bind_ok] at hmut
  obtain ⟨-, hback⟩ := Prod.mk.inj (Result.ok_injective hmut)
  subst hback
  subst hev
  subst he0'
  simp only [core.option.Option.Insts.CoreDefaultDefault.default] at ho ho2
  cases Result.ok_injective ho
  cases Result.ok_injective ho2
  unfold env.MapLedger.Insts.CoreDefaultDefault.default at hml hml1
  obtain ⟨v, hv, hml⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hml
  obtain ⟨v1, hv1, hml1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hml1
  cases Result.ok_injective hml
  cases Result.ok_injective hml1
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default] at hv hv1
  cases Result.ok_injective hv
  cases Result.ok_injective hv1
  unfold alloc.sync.Arc.default at hdec
  obtain ⟨hl1, hb1⟩ := arena_push_backing ha1
  obtain ⟨hl2, hb2⟩ := arena_push_backing ha2
  obtain ⟨hnl, hnf⟩ := arena_default_rep hnms
  obtain ⟨hkl, hkf⟩ := arena_default_rep hnks
  have hcK : ∀ i k, arenaCell a2 i = some k → i = 0 ∧ k = .Root := by
    obtain ⟨wK, lK, cK⟩ := arena_default_empty hnks
    obtain ⟨-, -, lK', cK0, oK⟩ := arena_push_wf wK (by rw [lK]; scalar_tac) ha2
    rw [lK] at cK0
    intro i k hk
    by_cases hi : i = 0
    · subst hi; rw [cK0] at hk; cases hk; exact ⟨rfl, rfl⟩
    · rw [oK i (by rw [lK]; exact hi), cK] at hk; cases hk
  refine ⟨⟨hnt, fun i p s hi => ?_, fun i p k hi => ?_, fun i p s hi => ?_, fun sp hsp n q hd _ => ?_⟩,
    fun n d hd => ?_, rfl, rfl, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
    by rw [hl1, hnl], by rw [hl2, hkl], rfl, by rw [hb1, hnf], by rw [hb2, hkf]⟩
  · cases (hcK _ _ hi).2
  · cases (hcK _ _ hi).2
  · cases (hcK _ _ hi).2
  · exfalso
    cases hd with
    | root hc => exact anonymous_not_fixed hsp
    | str hc _ _ => cases (hcK _ _ hc).2
    | num hc _ => cases (hcK _ _ hc).2
  · exfalso
    rw [decls_default_get hdec n] at hd
    cases Result.ok_injective hd

theorem interner_default_flat {K V : Type} {I : verified_interner.Interner K V}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default K V = Result.ok I) :
    (alloc.sync.Arc.deref I.base).flat = none :=
  (interner_default_rep h).2

theorem termHints_default_unpacked {th : scope_backend.TermHints}
    (h : scope_backend.TermHints.Insts.CoreDefaultDefault.default = Result.ok th) :
    HintBasesUnpacked th := by
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, hh, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, hp, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨interner_default_flat hh, interner_default_flat hp⟩

/-- `Terms::new` (`term.rs`): unleased, unpacked arenas, no packed hint index and no base. -/
theorem terms_new_rep {t : term.Terms} (ht : term.Terms.new = Result.ok t) :
    t.scope.packed.leases = 0#usize ∧ t.scope.extra.leases = 0#usize ∧
    t.scope.level_args.leases = 0#usize ∧ t.scope.wide_masks.leases = 0#usize ∧
    t.scope.nats.leases = 0#usize ∧ t.scope.strs.leases = 0#usize ∧
    t.scope.free_bounds.leases = 0#usize ∧ t.scope.hints.heads.leases = 0#usize ∧
    t.scope.hints.previous.leases = 0#usize ∧ t.u.levels.leases = 0#usize ∧ t.u.map.leases = 0#usize ∧
    t.scope.packed.base.flat = none ∧ t.scope.extra.base.flat = none ∧
    t.scope.level_args.base.flat = none ∧ t.scope.wide_masks.base.flat = none ∧
    t.scope.nats.base.flat = none ∧ t.scope.strs.base.flat = none ∧
    t.scope.free_bounds.base.flat = none ∧ t.u.levels.base.flat = none ∧ t.u.map.base.flat = none ∧
    t.scope.hints.packed = none ∧ t.scope.base_len = 0#usize ∧ HintBasesUnpacked t.scope.hints := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨sc, hs, ht⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ht
  iterate 3 obtain ⟨_, _, ht⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ht
  cases Result.ok_injective ht
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hs
  obtain ⟨a0, h0, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  obtain ⟨a1, h1, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  obtain ⟨a2, h2, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  obtain ⟨a3, h3, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  obtain ⟨a4, h4, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  obtain ⟨a5, h5, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  obtain ⟨a6, h6, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  obtain ⟨th, hth, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  iterate 4 obtain ⟨_, _, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
  cases Result.ok_injective hs
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at hth
  obtain ⟨i0, hi0, hth⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hth
  obtain ⟨i1, hi1, hth⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hth
  cases Result.ok_injective hth
  unfold term.Universes.Insts.CoreDefaultDefault.default at hu
  obtain ⟨la, hla, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨li, hli, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨⟨_, u'⟩, hlv, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  cases Result.ok_injective hu
  unfold term.Universes.level at hlv
  obtain ⟨⟨o, a', m'⟩, hint, hlv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hlv
  obtain ⟨_, _, hlv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hlv
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hlv)
  obtain ⟨hl, hb, hml, hmf⟩ := level_intern_backing hint
  obtain ⟨l0, f0⟩ := arena_default_rep h0
  obtain ⟨l1, f1⟩ := arena_default_rep h1
  obtain ⟨l2, f2⟩ := arena_default_rep h2
  obtain ⟨l3, f3⟩ := arena_default_rep h3
  obtain ⟨l4, f4⟩ := arena_default_rep h4
  obtain ⟨l5, f5⟩ := arena_default_rep h5
  obtain ⟨l6, f6⟩ := arena_default_rep h6
  obtain ⟨lla, fla⟩ := arena_default_rep hla
  obtain ⟨hl0, headsFlat⟩ := interner_default_rep hi0
  obtain ⟨hl1', previousFlat⟩ := interner_default_rep hi1
  obtain ⟨lli, fli⟩ := interner_default_rep hli
  refine ⟨l0, l1, l2, l3, l4, l5, l6, hl0, hl1', by rw [hl, lla], by rw [hml, lli], f0, f1, f2, f3, f4, f5, f6,
    by rw [hb, fla], ?_, rfl, rfl, ⟨headsFlat, previousFlat⟩⟩
  have : m'.base.flat.isNone = true := by rw [hmf, fli]; rfl
  simpa using this

private theorem indexMap_default_fields {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreDefaultDefault.default = Result.ok m) :
    m.identity = 0#usize ∧ m.dense.val = [] ∧ m.sparse.contents.entries = [] ∧ m.undo = none := by
  unfold parse.IndexMap.Insts.CoreDefaultDefault.default at h
  obtain ⟨v, hv, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨o, ho, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv
  cases Result.ok_injective hv
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhm
  cases Result.ok_injective hhm
  simp only [core.option.Option.Insts.CoreDefaultDefault.default] at ho
  cases Result.ok_injective ho
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem indexMap_insert_first {m m' : parse.IndexMap} (hid : m.identity = 0#usize)
    (hd : m.dense.val = []) (hs : m.sparse.contents.entries = []) (hu : m.undo = none)
    (h : parse.IndexMap.insert m (ingest.Index.Small 0#u64) 0#u32 = Result.ok m') :
    m'.identity.val = 1 ∧ m'.dense.val = [] ∧ m'.sparse.contents.entries = [] ∧ m'.undo = none := by
  have hlen : m.dense.len = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, hd])
  have hw : Usize.wrapping_add 0#usize 0#usize = 0#usize := rfl
  have hc : UScalar.cast UScalarTy.Usize 0#u64 = 0#usize := UScalar.eq_of_val_eq (by simp)
  have hc32 : UScalar.cast UScalarTy.Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by simp)
  have hle : ((0#u64 : U64) : Nat) ≤ UScalar.max UScalarTy.Usize := by simp
  unfold parse.IndexMap.insert at h
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
    parse.IndexMap.len, hid, bind_ok, hle, ↓reduceIte, hc, hlen, hw, lt_self_iff_false,
    std.collections.hash.map.HashMap.remove, hs, KernelModel.FiniteMap.search, hu] at h
  unfold parse.IndexMap.push_fresh at h
  simp only [alloc.vec.Vec.is_empty, hd, List.isEmpty_nil, lift, hc32, bind_ok, ↓reduceIte] at h
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at h
  cases Result.ok_injective h
  refine ⟨?_, hd, hs, rfl⟩
  have := Leap.Refinement.Models.usize_wrapping_add_val 0#usize 1#usize (by scalar_tac)
  rw [this]
  rfl

private theorem indexMap_single_idle {im : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (ingest.Index × U32) 1#usize)
      (Array.make 1#usize ([(ingest.Index.Small 0#u64, 0#u32)])) = Result.ok im) :
    IndexIdle im ([0#u32]) 0 := by
  unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at h
  obtain ⟨m0, hm0, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨it, hit, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop at h
  obtain ⟨⟨o, it1⟩, hn, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter] at hit
  cases Result.ok_injective hit
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
    StdModel.arrayNext] at hn
  cases Result.ok_injective hn
  obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop at h
  obtain ⟨⟨o2, it2⟩, hn2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
    StdModel.arrayNext] at hn2
  cases Result.ok_injective hn2
  cases Result.ok_injective h
  obtain ⟨a, b, c, d⟩ := indexMap_default_fields hm0
  obtain ⟨hid, hd, hs, hu⟩ := indexMap_insert_first a b c d hm1
  refine ⟨by simp [hid], fun i hi => ?_, by simp [hd, hid], fun i => by simp [KernelModel.FiniteMap.lookup, hs], ?_⟩
  · obtain rfl : i = 0 := by omega
    rfl
  · rw [hu]

private theorem indexMap_default_idle {im : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreDefaultDefault.default = Result.ok im) : IndexIdle im ([]) 0 := by
  obtain ⟨hid, hd, hs, hu⟩ := indexMap_default_fields h
  refine ⟨by simp [hid], fun i hi => by simp [hid] at hi, by simp [hd, hid],
    fun i => by simp [KernelModel.FiniteMap.lookup, hs], ?_⟩
  rw [hu]

private theorem env_new_decls_none {e : env.Environment} (he : env.Environment.new = Result.ok e) (n : U32) :
    lookupDeclInMap e.decls n = Result.ok none := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
  obtain ⟨a1, -, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨a2, -, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨m, -, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hmut, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  obtain ⟨m2, -, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he
  have hev := Result.ok_injective he
  unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmut
  obtain ⟨⟨i, i1⟩, -, hmut⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmut
  simp only [bind_ok] at hmut
  obtain ⟨-, hback⟩ := Prod.mk.inj (Result.ok_injective hmut)
  subst hback
  subst hev
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨dec, hdec, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  iterate 9 obtain ⟨_, -, he0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok he0
  have he0' := Result.ok_injective he0
  subst he0'
  unfold alloc.sync.Arc.default at hdec
  exact decls_default_get hdec n

/-- `Input::new` (`parse.rs`) starts with a dependency memo whose cells past its length read `false`. -/
theorem input_new_depsTail {threads : Leap.Statement.NonZeroUsize} {s : parse.Input}
    (hnew : parse.Input.new threads = Result.ok s) : MemoTailClear s.dependencies := by
  obtain ⟨⟨-, hrec, hdc⟩, -⟩ := input_new_entryPhys hnew
  unfold DepClosed at hdc
  rw [hrec] at hdc
  exact hdc.tail

/-- `Input::new` (`parse.rs`): built from `Terms::new` and `Environment::new`, with idle views and
index maps, no transaction, a clean spelling context, empty package and base verdicts, no pooled
store, no job, admitted literals and valid fingerprints. -/
theorem input_new_rep {threads : Leap.Statement.NonZeroUsize} {s : parse.Input}
    (hnew : parse.Input.new threads = Result.ok s) :
    term.Terms.new = Result.ok s.t ∧ env.Environment.new = Result.ok s.env ∧
    s.transaction_failed = false ∧ s.transaction = none ∧ s.dependency_undo.val = [] ∧
    ViewsIdle s 0 ∧ IndexIdle s.names ([0#u32]) 0 ∧ IndexIdle s.levels ([0#u32]) 0 ∧
    IndexIdle s.exprs ([]) 0 ∧ CachedContextOK s ∧
    HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2 ∧
    HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 ∧
    s.stores.val = [] ∧ s.jobs.val = [] ∧ LiteralAdmission s ∧ FingerprintsValidFor s s.fingerprints ∧
    s.recording_deps = false := by
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨im, him, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨im1, him1, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨im2, him2, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨sm, -, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨hm, hhm, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨hm1, hhm1, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨c, hc, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨a1, ha1, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨nm, hnm, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨hm2, -, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨nm1, -, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨y, -, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨hm3, -, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨nm2, -, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  obtain ⟨f, hf, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  cases Result.ok_injective hnew
  simp only [lift, alloc.sync.Arc.new] at ha1
  cases Result.ok_injective ha1
  have hcf : c.live = false ∧ c.generation = 1#u64 ∧ c.names = Array.repeat 25#usize none := by
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hc
    cases Result.ok_injective hc
    exact ⟨rfl, rfl, rfl⟩
  have hempty : ∀ {V : Type} {m : std.collections.hash.map.HashMap U32 V rustc_hash.FxBuildHasher alloc.alloc.Global},
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 V
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok m → m.contents.entries = [] := by
    intro V m hd
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hd
    obtain ⟨_, -, hd⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hd
    cases Result.ok_injective hd
    rfl
  obtain ⟨hcur, hloc, hmin, hcop, hcopu, hcof, hcofu, hob, hoe, hol, hou⟩ := views_default_idle hmv
  refine ⟨ht, he, rfl, rfl, rfl, ⟨rfl, hcur, ⟨hloc.len, hloc.get⟩, ⟨hmin.len, hmin.get⟩,
    ⟨hcop.len, hcop.get, (journaled_none hcopu).mpr rfl⟩, ⟨hcof.len, hcof.get, (journaled_none hcofu).mpr rfl⟩,
    hob, hoe, hol, owner_idle_len hob hoe, owner_idle_get hob hoe, views_default_partial hmv, by rw [hou],
    views_default_closures hmv⟩,
    indexMap_single_idle him, indexMap_single_idle him1, indexMap_default_idle him2,
    ⟨knownResolutions_of_context_new hc, hcf.1, by simp [hcf.2.1], fun text htext o hsp => ?_⟩,
    fun _ _ m hmem => ?_, fun _ _ m hmem => ?_, rfl, rfl, ⟨fun hs => (by cases hs), fun root nm' hdep _ => ?_⟩,
    FingerprintsValidFor.empty hf, rfl⟩
  · have ho : o = none := by
      unfold parse.views.Input.spelling at hsp
      obtain ⟨mm, -, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
      obtain ⟨og, -, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
      cases og with
      | none => exact (Result.ok_injective hsp).symm
      | some val =>
        dsimp only at hsp
        obtain ⟨i, -, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
        split at hsp
        · obtain ⟨m1, hm1, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
          obtain ⟨b, hb, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
          simp only [env.Environment.impl.decls, alloc.sync.Arc.deref] at hm1
          cases Result.ok_injective hm1
          unfold storage.Map.contains_key at hb
          obtain ⟨row, hrow, hb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
          have hr := (env_new_decls_none he val).symm.trans hrow
          cases Result.ok_injective hr
          cases Result.ok_injective hb
          simp [core.option.Option.is_some, core.bool.Bool.then_some] at hsp
          exact hsp.symm
        · simp [core.bool.Bool.then_some] at hsp
          exact hsp.symm
    subst ho
    obtain ⟨i, hpos, hat⟩ := spelling_position htext
    have hi : i.val < 25 := by
      have := (List.getElem?_eq_some_iff.mp hat).1
      simpa [synthetic.SPELLINGS.property] using this
    have hread : (Array.repeat 25#usize (none : Option U32))[i]? = some none := by
      change (Array.repeat 25#usize (none : Option U32)).val[i.val]? = some none
      rw [Array.repeat_val, List.getElem?_replicate_of_lt (by simpa using hi)]
    unfold synthetic.resolve
    rw [hpos, bind_ok, hcf.1]
    simp only [Bool.false_eq_true, ↓reduceIte, core.option.Option.and_then,
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once]
    rw [hcf.2.2]
    unfold Array.index_usize
    rw [hread]
  · rw [hempty hhm] at hmem
    cases hmem
  · rw [hempty hhm1] at hmem
    cases hmem
  · simp only [node_memo.NodeMemo.Insts.CoreDefaultDefault.default] at hnm
    cases Result.ok_injective hnm
    simp [DepMarked, MarkedB, memoFlag, alloc.vec.Vec.new] at hdep

/-! ### Helpers for the transaction steps -/

private theorem map_commit_undo {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.commit H E SH m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.commit at h
  obtain ⟨⟨o, back⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨un, eb⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨o1, v⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h <;> (cases Result.ok_injective h; rfl)

/-! ### Transaction steps on idle views -/

/-- `Environment::begin_transaction` (`env.rs`) on an accepted begin keeps the representation, the
name tables and the rows, and drops the checking cache. -/
theorem env_begin_frame {ev ev' : env.Environment} {n : Usize} {rows : U32 → Option env.Decl}
    (h : env.Environment.begin_transaction ev = Result.ok (.Ok n, ev')) :
    EnvBackingKept ev ev' ∧ ev'.checking_cache = none ∧
    (NameKeysOK ev → NameKeysOK ev') ∧ (EnvRows ev rows → EnvRows ev' rows) ∧
    (PartialShape ev → PartialShape ev') ∧
    ∀ (t : term.Terms) (ctx : synthetic.Context), EnvOK t ev ctx rows → EnvOK t ev' ctx rows := by
  unfold env.Environment.begin_transaction at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨⟨b3, a⟩, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hb3t : b3 = true := massert_ok hb3
  rw [hb3t] at ha
  obtain ⟨⟨b4, a1⟩, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, hb4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hb4t : b4 = true := massert_ok hb4
  rw [hb4t] at ha1
  obtain ⟨⟨m, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, hb⟩ := arc_exclusive_mut_eq hex
  obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, hb1⟩ := arc_exclusive_mut_eq hex1
  obtain ⟨m3, hm3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [hb m1, hb1 m3, map_begin_frame hm1, map_begin_frame hm3, map_begin_frame hm4]
  obtain ⟨hlN, hfN⟩ := arena_freeze_backing ha
  obtain ⟨hlK, hfK⟩ := arena_freeze_backing ha1
  let ev'' : env.Environment :=
    { ev with
      decls := { ev.decls with undo := m1.undo }
      name_map := { ev.name_map with undo := m3.undo }
      name_intern := { ev.name_intern with undo := m4.undo }
      checking_cache := none }
  have hE'' : EnvAgrees ev'' ev := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨rfl, rfl, hlN, hlK, hfN, hfK, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun hk => ?_, fun hr => ?_,
    fun hps n d hd => hps n d ((lookupDeclInMap_agree hE'' n).symm.trans hd), fun t ctx he => ?_⟩
  · obtain ⟨wfN', valsN⟩ := arena_freeze_vals hk.tables.1 ha
    obtain ⟨wfK', valsK⟩ := arena_freeze_vals hk.tables.2.1 ha1
    exact Layered.Session.NameKeysOK.agree hk ⟨rfl, rfl, rfl, rfl, rfl, rfl, valsN, valsK⟩ wfN' wfK'
  · have hr'' : EnvRows ev'' rows := EnvRows.agree hr hE'' (.inl rfl)
    exact ⟨hr''.1, hr''.2, hr''.3, hr''.4, hr''.5, hr''.6, hr''.7⟩
  · have he'' : EnvOK t ev'' ctx rows := EnvOK.agree he rfl rfl hE'' (.inl rfl) he.namesWF
    obtain ⟨wfN', lenN, cellN⟩ := arena_freeze_wf he.namesWF ha
    refine ⟨⟨he''.table.1, he''.table.2, he''.table.3, he''.table.4, he''.table.5, he''.table.6, he''.table.7⟩,
      he''.tyClosed, he''.valueClosed, he''.rhsClosed, he''.resLevel, he''.ctorFields,
      fun n d text hd hc ht => he''.reservedSafe n d text hd ?_ ht, fun text n ht hres => ?_,
      fun n d hd => ?_, wfN', he''.declsFlat, he''.nameMapFlat, he''.quotKind⟩
    · have hc' : arenaCell a n.val = some text := hc
      rw [cellN] at hc'
      exact hc'
    · have h1 := he''.reservedNamed text n ht hres
      change arenaCell a n.val = some text
      rw [cellN]
      exact h1
    · change n.val < arenaLen a
      rw [lenN]
      exact he''.rowsNamed n d hd

/-- `Environment::commit_transaction` (`env.rs`) keeps the representation, the name tables, the rows
and the checking cache. -/
theorem env_commit_frame {ev ev' : env.Environment} {rows : U32 → Option env.Decl}
    (h : env.Environment.commit_transaction ev = Result.ok ev') :
    EnvBackingKept ev ev' ∧ ev'.checking_cache = ev.checking_cache ∧
    (NameKeysOK ev → NameKeysOK ev') ∧ (EnvRows ev rows → EnvRows ev' rows) ∧
    (PartialShape ev → PartialShape ev') ∧
    ∀ (t : term.Terms) (ctx : synthetic.Context), EnvOK t ev ctx rows → EnvOK t ev' ctx rows := by
  unfold env.Environment.commit_transaction at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, hb⟩ := arc_exclusive_mut_eq hex
  obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, hb1⟩ := arc_exclusive_mut_eq hex1
  obtain ⟨m3, hm3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  rw [hb m1, hb1 m3, map_commit_undo hm1, map_commit_undo hm3, map_commit_undo hm4]
  have hE : EnvAgrees
      { ev with
        decls := { ev.decls with undo := m1.undo }
        name_map := { ev.name_map with undo := m3.undo }
        name_intern := { ev.name_intern with undo := m4.undo } } ev :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun hk => ?_,
    fun hr => EnvRows.agree hr hE (.inr rfl), fun hps n d hd => hps n d (by rw [← lookupDeclInMap_agree hE]; exact hd),
    fun t ctx he => EnvOK.agree he rfl rfl hE (.inr rfl) he.namesWF⟩
  exact ⟨NameTablesOK.agree hk.tables hE hk.tables.1 hk.tables.2.1, hk.strParent, hk.numParent, hk.utf8,
    fun sp hsp n q hd hq => by rw [nameGet_agree hE]; exact hk.spelling sp hsp n q hd hq⟩

/-- `Environment::rollback_transaction` (`env.rs`) keeps the representation: the ledgers' holders, the
name arenas' leases and flat parts (frozen, then truncated), and the maps' flat parts. -/
theorem env_rollback_backing {ev ev' : env.Environment} {n : Usize}
    (h : env.Environment.rollback_transaction ev n = Result.ok ev') : EnvBackingKept ev ev' := by
  unfold env.Environment.rollback_transaction at h
  iterate 2 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨i, i1⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨m, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨rfl, hb⟩ := arc_exclusive_mut_eq hex
  obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  iterate 2 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨i2, i3⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨rfl, hb1⟩ := arc_exclusive_mut_eq hex1
  obtain ⟨m3, hm3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨b2, a⟩, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨b3, a1⟩, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨b4, a2⟩, ha2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨b5, a3⟩, ha3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨l1, f1⟩ := arena_freeze_backing ha
  obtain ⟨l2, f2⟩ := arena_freeze_backing ha1
  obtain ⟨l3, f3⟩ := arena_truncate_backing ha2
  obtain ⟨l4, f4⟩ := arena_truncate_backing ha3
  refine ⟨rfl, rfl, l3.trans l1, l4.trans l2, f3.trans f1, f4.trans f2, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [hb1, Leap.Image.map_rollback_flat hm3]
  · rw [Leap.Image.map_rollback_flat hm4]
  · rw [hb, Leap.Image.map_rollback_flat hm1]

/-! ### Backing frames of the rollback steps -/

theorem interner_default_leases {K V : Type} {I : verified_interner.Interner K V}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default K V = Result.ok I) : I.leases = 0#usize := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  unwind h
  cases Result.ok_injective h
  rfl

theorem interner_remove_backing {K V : Type} {hh : core.hash.Hash K} {he : core.cmp.Eq K}
    {hs : storage.StableHash K} {hc : core.clone.Clone K} {pr : storage.PageRecord (K × V)}
    {I I' : verified_interner.Interner K V} {k : K} {b : Bool}
    (h : verified_interner.Interner.remove hh he hs hc pr I k = Result.ok (b, I')) :
    I'.leases = I.leases ∧ I'.base.flat.isNone = I.base.flat.isNone := by
  unfold verified_interner.Interner.remove at h
  unwind h using [arc_exclusive_mut_eq, map_remove_flat]
  all_goals (cases Result.ok_injective h ; simp_all)

theorem termHints_clear_backing {th th' : scope_backend.TermHints} {n : Usize} {b : Bool}
    (h : scope_backend.TermHints.clear_all_if_above th n = Result.ok (b, th')) :
    th'.packed = th.packed ∧ th'.heads.leases = th.heads.leases ∧
      th'.previous.leases = th.previous.leases ∧
      (HintBasesUnpacked th → HintBasesUnpacked th') := by
  unfold scope_backend.TermHints.clear_all_if_above at h
  simp only [verified_interner.Interner.leased, bind_ok] at h
  unwind h using [interner_default_leases, interner_default_flat]
  all_goals
    cases Result.ok_injective h
    simp_all [HintBasesUnpacked]
  constructor <;> apply UScalar.eq_of_val_eq <;> change 0 = _ <;> symm <;> assumption

theorem interner_clear_local_frame {K V : Type} {hh : core.hash.Hash K} {he : core.cmp.Eq K}
    {hs : storage.StableHash K} {hc : core.clone.Clone K} {I I' : verified_interner.Interner K V}
    (h : verified_interner.Interner.clear_local hh he hs hc I = Result.ok I') :
    I'.leases = I.leases ∧ I'.base = I.base := by
  unfold verified_interner.Interner.clear_local at h
  unwind h
  all_goals (cases Result.ok_injective h ; exact ⟨rfl, rfl⟩)

theorem base_split_off_isNone {α : Type} {b b' : storage.Base α} {n : Usize} {v : alloc.vec.Vec α}
    (h : storage.Base.split_off b n = Result.ok (v, b')) : b'.flat.isNone = b.flat.isNone := by
  unfold storage.Base.split_off at h
  unwind h
  all_goals (cases Result.ok_injective h ; simp_all)

theorem arena_drain_from_backing {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    {o : Option (alloc.vec.Vec α)} (h : verified_arena.Arena.drain_from a n = Result.ok (o, a')) :
    a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone := by
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at h
  split at h
  · peel h as ⟨parts, _ignored⟩
    obtain ⟨_, _⟩ := parts
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  · split at h
    · cases Result.ok_injective h
      exact ⟨rfl, rfl⟩
    · peel h as ⟨empty, _ignored⟩
      split at h
      · split at h
        · cases Result.ok_injective h
          exact ⟨rfl, rfl⟩
        · peel h as ⟨opened, hex⟩
          obtain ⟨base, back⟩ := opened
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_eq hex
          peel h as ⟨canRewind, _ignored⟩
          split at h
          · peel h as ⟨parts, hsplit⟩
            obtain ⟨discarded, next⟩ := parts
            cases Result.ok_injective h
            exact ⟨rfl, by rw [hback]; exact base_split_off_isNone hsplit⟩
          · cases Result.ok_injective h
            exact ⟨rfl, by rw [hback]⟩
      · cases Result.ok_injective h
        exact ⟨rfl, rfl⟩

theorem level_rewind_loop_backing :
    ∀ (hints : verified_interner.Interner level_ast.Univ U32) (removed : alloc.vec.Vec level_ast.Univ)
      (out : verified_interner.Interner level_ast.Univ U32),
      verified_level_store.rewind_loop hints removed = Result.ok out →
        out.leases = hints.leases ∧ out.base.flat.isNone = hints.base.flat.isNone := by
  partial_induct verified_level_store.rewind_loop
  intro rec ih hints removed out h
  peel h as ⟨empty, _ignored⟩
  split at h
  · cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  · peel h as ⟨popped, _ignored⟩
    obtain ⟨o, remaining⟩ := popped
    peel h as ⟨node, _ignored⟩
    peel h as ⟨removed, remove⟩
    obtain ⟨old, next⟩ := removed
    obtain ⟨leases, flat⟩ := interner_remove_backing remove
    obtain ⟨leases', flat'⟩ := ih next remaining out h
    exact ⟨leases'.trans leases, flat'.trans flat⟩

theorem level_rewind_loop_backing' {hints out : verified_interner.Interner level_ast.Univ U32}
    {removed : alloc.vec.Vec level_ast.Univ} (h : verified_level_store.rewind_loop hints removed = Result.ok out) :
    out.leases = hints.leases ∧ out.base.flat.isNone = hints.base.flat.isNone :=
  level_rewind_loop_backing hints removed out h

theorem level_store_rewind_backing {src src' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32} {n : Usize} {b : Bool}
    (h : verified_level_store.rewind src hints n = Result.ok (b, src', hints')) :
    src'.leases = src.leases ∧ src'.base.flat.isNone = src.base.flat.isNone ∧
      hints'.leases = hints.leases ∧ hints'.base.flat.isNone = hints.base.flat.isNone := by
  unfold verified_level_store.rewind at h
  peel h as ⟨drained, drain⟩
  obtain ⟨removed, next⟩ := drained
  obtain ⟨leases, flat⟩ := arena_drain_from_backing drain
  cases removed with
  | none =>
    change Result.ok (false, next, hints) = _ at h
    cases Result.ok_injective h
    exact ⟨leases, flat, rfl, rfl⟩
  | some remaining =>
    peel h as ⟨nextHints, rewind⟩
    obtain ⟨hintLeases, hintFlat⟩ := level_rewind_loop_backing' rewind
    cases Result.ok_injective h
    exact ⟨leases, flat, hintLeases, hintFlat⟩

theorem storage_rewind_loop_backing (sc : scope_backend.StorageCheckpoint) (k : Usize) :
    ∀ (s : scope_backend.Storage) (id : Usize) (r : _root_.Sum scope_backend.Storage scope_backend.Storage),
      scope_backend.Storage.rewind_loop s sc k id = Result.ok r → ∀ s', r = Sum.inr s' →
        s'.hints.packed = s.hints.packed ∧ s'.hints.heads.leases = s.hints.heads.leases ∧
          s'.hints.previous.leases = s.hints.previous.leases ∧
          (HintBasesUnpacked s.hints → HintBasesUnpacked s'.hints) := by
  partial_induct scope_backend.Storage.rewind_loop
  intro rec ih s id r h s' hr
  subst hr
  dsimp only at h
  split at h
  · peel h as ⟨hash, _ignored⟩
    peel h as ⟨popped, hpop⟩
    obtain ⟨found, hints⟩ := popped
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨packed, heads, prev, keep⟩ := termHints_pop_backing hpop
      obtain ⟨packed', heads', prev', keep'⟩ := ih _ _ _ h s' rfl
      exact ⟨packed'.trans packed, heads'.trans heads, prev'.trans prev, keep' ∘ keep⟩
    · cases Result.ok_injective h
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, fun kept => kept⟩

start_proof storage_rewind_backing_proof {s s' : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint}
    (h : scope_backend.Storage.rewind s cp = Result.ok (true, s')) :
    s'.base_len = s.base_len ∧ s'.hints.packed = s.hints.packed ∧
      s'.hints.heads.leases = s.hints.heads.leases ∧
      s'.hints.previous.leases = s.hints.previous.leases ∧
      s'.packed.leases = s.packed.leases ∧ s'.packed.base.flat.isNone = s.packed.base.flat.isNone ∧
      s'.extra.leases = s.extra.leases ∧ s'.extra.base.flat.isNone = s.extra.base.flat.isNone ∧
      s'.level_args.leases = s.level_args.leases ∧ s'.level_args.base.flat.isNone = s.level_args.base.flat.isNone ∧
      s'.wide_masks.leases = s.wide_masks.leases ∧ s'.wide_masks.base.flat.isNone = s.wide_masks.base.flat.isNone ∧
      s'.nats.leases = s.nats.leases ∧ s'.nats.base.flat.isNone = s.nats.base.flat.isNone ∧
      s'.strs.leases = s.strs.leases ∧ s'.strs.base.flat.isNone = s.strs.base.flat.isNone ∧
      s'.free_bounds.leases = s.free_bounds.leases ∧
        s'.free_bounds.base.flat.isNone = s.free_bounds.base.flat.isNone ∧
      (HintBasesUnpacked s.hints → HintBasesUnpacked s'.hints) := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨c1, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨c2, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨v, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨keep, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨ct0, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases ct0
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct1, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases ct1
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct2, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases ct2
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct3, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases ct3
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct4, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases ct4
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct5, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases ct5
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨ct6, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases ct6
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [↓reduceIte] at h
  obtain ⟨sres, hsres, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  clear * - h hsres sres

resume_proof storage_rewind_backing_proof := by
  rcases sres with _ | p
  · dsimp only at h
    obtain ⟨⟨b7, th⟩, hclr, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨s1r, hs1r, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    rcases s1r with th1 | p
    · dsimp only at h
      have hth1 : th1.packed = s.hints.packed ∧ th1.heads.leases = s.hints.heads.leases ∧
          th1.previous.leases = s.hints.previous.leases ∧
          (HintBasesUnpacked s.hints → HintBasesUnpacked th1) := by
        obtain ⟨c1', c2', c3', c4'⟩ := termHints_clear_backing hclr
        split at hs1r
        · cases Result.ok_injective hs1r; exact ⟨c1', c2', c3', c4'⟩
        · obtain ⟨_, -, hs1r⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1r
          obtain ⟨s2, hs2, hs1r⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1r
          rcases s2 with s3 | s3
          · cases Result.ok_injective hs1r
          · cases Result.ok_injective hs1r
            obtain ⟨d1, d2, d3, d4⟩ := storage_rewind_loop_backing _ _ _ _ _ hs2 s3 rfl
            exact ⟨d1.trans c1', d2.trans c2', d3.trans c3', fun keep => d4 (c4' keep)⟩
      obtain ⟨⟨v1, ib⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨b8, a⟩, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, ok1⟩, hif, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨c3, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases b8
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi0, y0⟩, hy0, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi0
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi1, y1⟩, hy1, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi1
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi2, y2⟩, hy2, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi2
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi3, y3⟩, hy3, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi3
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨bi4, y4⟩, hy4, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases bi4
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨okb, y5⟩, hy5, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
      obtain ⟨e1, hq⟩ := Prod.mk.inj (Result.ok_injective hif)
      obtain ⟨e2, hq⟩ := Prod.mk.inj hq
      obtain ⟨e3, hq⟩ := Prod.mk.inj hq
      obtain ⟨e4, hq⟩ := Prod.mk.inj hq
      obtain ⟨e5, hq⟩ := Prod.mk.inj hq
      obtain ⟨e6, e7⟩ := Prod.mk.inj hq
      subst e1 e2 e3 e4 e5 e6 e7
      obtain ⟨p1, p2⟩ := arena_truncate_backing ha
      obtain ⟨q1, q2⟩ := arena_truncate_backing hy0
      obtain ⟨r1, r2⟩ := arena_truncate_backing hy1
      obtain ⟨u1, u2⟩ := arena_truncate_backing hy2
      obtain ⟨w1, w2⟩ := arena_truncate_backing hy3
      obtain ⟨x1, x2⟩ := arena_truncate_backing hy4
      obtain ⟨z1, z2⟩ := arena_truncate_backing hy5
      obtain ⟨hp, hh, hv, keep⟩ := hth1
      exact ⟨rfl, hp, hh, hv, p1, p2, q1, q2, r1, r2, u1, u2, w1, w2, x1, x2, z1, z2, keep⟩
    · split at hs1r
      · cases Result.ok_injective hs1r
      · obtain ⟨_, _, hs1r⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1r
        obtain ⟨s2, _, hs1r⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1r
        rcases s2 with s3 | s3
        · have e := Result.ok_injective hs1r
          injection e with e
          subst e
          cases (Prod.mk.inj (Result.ok_injective h)).1
        · cases Result.ok_injective hs1r

resume_proof storage_rewind_backing_proof := by
  have hp := Result.ok_injective h
  subst hp
  by_cases basePresent : s.base_len > 0#usize
  case neg =>
    rw [ite_eq_right basePresent] at hsres
    cases Result.ok_injective hsres
  case' pos =>
    rw [ite_eq_left basePresent] at hsres
    obtain ⟨s1x, hs1x, hsres⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsres
    cases s1x
    case inl => cases Result.ok_injective hsres
    case' inr q =>
      have hq := Result.ok_injective hsres
      injection hq with hq
      subst hq
      by_cases checkpointAtBase : cp.packed = s.base_len
      case neg =>
        rw [ite_eq_right checkpointAtBase] at hs1x
        cases Result.ok_injective hs1x
      case' pos =>
        rw [ite_eq_left checkpointAtBase] at hs1x
        obtain ⟨base, _, hs1x⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1x
        by_cases packedAtBase : base = s.base_len
        case neg =>
          rw [ite_eq_right packedAtBase] at hs1x
          cases Result.ok_injective hs1x
        case' pos =>
          rw [ite_eq_left packedAtBase] at hs1x
          obtain ⟨v1, _, hs1x⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1x
          obtain ⟨⟨b7, a⟩, ha, hs1x⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1x
          obtain ⟨⟨a1, a2, a3, a4, a5, a6, ok1⟩, hif, hs1x⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1x
          obtain ⟨i1, hi1, hs1x⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1x
          obtain ⟨i2, hi2, hs1x⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1x
          obtain ⟨c3, _, hs1x⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1x
          have hfin := Sum.inr.inj (Result.ok_injective hs1x)
          clear * - ha hif hi1 hi2 hfin

finish_proof storage_rewind_backing_proof := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfin
  cases b7
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨bi0, y0⟩, hy0, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases bi0
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨bi1, y1⟩, hy1, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases bi1
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨bi2, y2⟩, hy2, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases bi2
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨bi3, y3⟩, hy3, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases bi3
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨bi4, y4⟩, hy4, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases bi4
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨okb, y5⟩, hy5, hif⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hif
  obtain ⟨e1, hq⟩ := Prod.mk.inj (Result.ok_injective hif)
  obtain ⟨e2, hq⟩ := Prod.mk.inj hq
  obtain ⟨e3, hq⟩ := Prod.mk.inj hq
  obtain ⟨e4, hq⟩ := Prod.mk.inj hq
  obtain ⟨e5, hq⟩ := Prod.mk.inj hq
  obtain ⟨e6, e7⟩ := Prod.mk.inj hq
  subst e1 e2 e3 e4 e5 e6 e7
  obtain ⟨p1, p2⟩ := arena_truncate_backing ha
  obtain ⟨q1, q2⟩ := arena_truncate_backing hy0
  obtain ⟨r1, r2⟩ := arena_truncate_backing hy1
  obtain ⟨u1, u2⟩ := arena_truncate_backing hy2
  obtain ⟨w1, w2⟩ := arena_truncate_backing hy3
  obtain ⟨x1, x2⟩ := arena_truncate_backing hy4
  obtain ⟨z1, z2⟩ := arena_truncate_backing hy5
  obtain ⟨headLeases, headBase⟩ := interner_clear_local_frame hi1
  obtain ⟨previousLeases, previousBase⟩ := interner_clear_local_frame hi2
  exact ⟨rfl, rfl, headLeases, previousLeases,
    p1, p2, q1, q2, r1, r2, u1, u2, w1, w2, x1, x2, z1, z2,
    HintBasesUnpacked.of_isNone (by rw [headBase]) (by rw [previousBase])⟩

theorem storage_rewind_backing {s s' : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint}
    (h : scope_backend.Storage.rewind s cp = Result.ok (true, s')) :
    s'.base_len = s.base_len ∧ s'.hints.packed = s.hints.packed ∧
      s'.hints.heads.leases = s.hints.heads.leases ∧
      s'.hints.previous.leases = s.hints.previous.leases ∧
      s'.packed.leases = s.packed.leases ∧ s'.packed.base.flat.isNone = s.packed.base.flat.isNone ∧
      s'.extra.leases = s.extra.leases ∧ s'.extra.base.flat.isNone = s.extra.base.flat.isNone ∧
      s'.level_args.leases = s.level_args.leases ∧ s'.level_args.base.flat.isNone = s.level_args.base.flat.isNone ∧
      s'.wide_masks.leases = s.wide_masks.leases ∧ s'.wide_masks.base.flat.isNone = s.wide_masks.base.flat.isNone ∧
      s'.nats.leases = s.nats.leases ∧ s'.nats.base.flat.isNone = s.nats.base.flat.isNone ∧
      s'.strs.leases = s.strs.leases ∧ s'.strs.base.flat.isNone = s.strs.base.flat.isNone ∧
      s'.free_bounds.leases = s.free_bounds.leases ∧
        s'.free_bounds.base.flat.isNone = s.free_bounds.base.flat.isNone ∧
      (HintBasesUnpacked s.hints → HintBasesUnpacked s'.hints) :=
  storage_rewind_backing_proof h

/-- `Terms::rewind` keeps the term store's backing: every arena's leases and flat part, the packed hints and
the base length and the hint-interner leases. -/
theorem terms_rewind_backing {t t' : term.Terms} {cp : term.TermsCheckpoint}
    (h : term.Terms.rewind t cp = Result.ok t') :
    t'.scope.base_len = t.scope.base_len ∧ t'.scope.hints.packed = t.scope.hints.packed ∧
      t'.scope.hints.heads.leases = t.scope.hints.heads.leases ∧
      t'.scope.hints.previous.leases = t.scope.hints.previous.leases ∧
      t'.scope.packed.leases = t.scope.packed.leases ∧ t'.scope.packed.base.flat.isNone = t.scope.packed.base.flat.isNone ∧
      t'.scope.extra.leases = t.scope.extra.leases ∧ t'.scope.extra.base.flat.isNone = t.scope.extra.base.flat.isNone ∧
      t'.scope.level_args.leases = t.scope.level_args.leases ∧
        t'.scope.level_args.base.flat.isNone = t.scope.level_args.base.flat.isNone ∧
      t'.scope.wide_masks.leases = t.scope.wide_masks.leases ∧
        t'.scope.wide_masks.base.flat.isNone = t.scope.wide_masks.base.flat.isNone ∧
      t'.scope.nats.leases = t.scope.nats.leases ∧ t'.scope.nats.base.flat.isNone = t.scope.nats.base.flat.isNone ∧
      t'.scope.strs.leases = t.scope.strs.leases ∧ t'.scope.strs.base.flat.isNone = t.scope.strs.base.flat.isNone ∧
      t'.scope.free_bounds.leases = t.scope.free_bounds.leases ∧
        t'.scope.free_bounds.base.flat.isNone = t.scope.free_bounds.base.flat.isNone ∧
      t'.u.levels.leases = t.u.levels.leases ∧ t'.u.levels.base.flat.isNone = t.u.levels.base.flat.isNone ∧
      t'.u.map.leases = t.u.map.leases ∧ t'.u.map.base.flat.isNone = t.u.map.base.flat.isNone ∧
      (HintBasesUnpacked t.scope.hints → HintBasesUnpacked t'.scope.hints) := by
  unfold term.Terms.rewind at h
  obtain ⟨t1, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨u, hu, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Terms.rewind_nodes at h1
  iterate 3 obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  obtain ⟨⟨b, s⟩, hs, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  obtain ⟨_, hb, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  have hbt : b = true := massert_ok hb
  subst hbt
  obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  cases Result.ok_injective h1
  unfold term.Universes.rewind at hu
  obtain ⟨⟨b2, a, i⟩, hl, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  simp only [Aeneas.Std.uncurry_apply_pair] at hu
  obtain ⟨_, -, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  cases Result.ok_injective hu
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, keep⟩ := storage_rewind_backing hs
  obtain ⟨l1, l2, l3, l4⟩ := level_store_rewind_backing hl
  exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, l1, l2, l3, l4, keep⟩

theorem terms_rewind_unpacked {t t' : term.Terms} {cp : term.TermsCheckpoint}
    (h : term.Terms.rewind t cp = Result.ok t') :
    HintBasesUnpacked t.scope.hints → HintBasesUnpacked t'.scope.hints := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, keep⟩ :=
    terms_rewind_backing h
  exact keep

/-- `Terms::rewind` keeps the term store's backing. -/
theorem terms_rewind_backing_kept {t t' : term.Terms} {cp : term.TermsCheckpoint}
    (h : term.Terms.rewind t cp = Result.ok t') : TermsBackingKept t t' := by
  obtain ⟨bl, pk, hd, pv, pL, pF, eL, eF, aL, aF, wL, wF, nL, nF, sL, sF, fL, fF, vL, vF, mL, mF, keep⟩ :=
    terms_rewind_backing h
  exact ⟨pL, eL, aL, wL, nL, sL, fL, pF, eF, aF, wF, nF, sF, fF, hd, pv, pk, bl, vL, vF, mL, mF, keep⟩

/-- `TermsBackingKept` composes along two steps. -/
theorem TermsBackingKept.trans {t₁ t₂ t₃ : term.Terms} (h₁ : TermsBackingKept t₁ t₂) (h₂ : TermsBackingKept t₂ t₃) :
    TermsBackingKept t₁ t₃ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, keep₁⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20,
    b21, b22, keep₂⟩ := h₂
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13,
    b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19,
    b20.trans a20, b21.trans a21, b22.trans a22, keep₂ ∘ keep₁⟩

/-- `ModuleViews::begin` (`parse/views.rs`) on idle views opens one more frame and records that no
view is current. -/
theorem viewsIdle_begin {s : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (hv : ViewsIdle s k)
    (h : parse.views.ModuleViews.begin s.views = Result.ok (mark, mv)) :
    ViewsIdle { s with views := mv } (k + 1) ∧ mark.current = none := by
  refine ⟨ViewsIdle.begin hv h, ?_⟩
  unfold parse.views.ModuleViews.begin at h
  simp only [lift, bind_ok] at h
  iterate 8 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  exact hv.current

/-- `ModuleViews::commit` (`parse/views.rs`) on idle views, to a mark saved with no view current,
closes one frame. -/
theorem viewsIdle_commit {s : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (hv : ViewsIdle s (k + 1)) (hm : mark.current = none)
    (h : parse.views.ModuleViews.commit s.views mark = Result.ok mv) :
    ViewsIdle { s with views := mv } k := by
  exact ViewsIdle.commit hv hm h

/-- `checkpoint_after_flush` (`parse/transaction.rs`) with a drawn owner: the term store is frozen,
the environment opens a transaction, the three index maps and the views open a frame, and the
checkpoint records the frozen store's checkpoint, the environment's name count, the dependency
counts, the parent transaction and the views' mark. -/
theorem checkpoint_after_flush_steps {s s' : parse.Input} {owner : Option U64}
    {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.checkpoint_after_flush s owner = Result.ok (.Ok cp, s')) :
    ∃ (o : U64) (t : term.Terms) (e : env.Environment) (n : Usize) (im im1 im2 : parse.IndexMap)
      (mark : parse.views.ViewsMark) (mv : parse.views.ModuleViews) (tc : term.TermsCheckpoint)
      (deps : Usize),
      owner = some o ∧ term.Terms.freeze s.t = Result.ok t ∧
      env.Environment.begin_transaction s.env = Result.ok (.Ok n, e) ∧
      parse.IndexMap.begin s.names = Result.ok im ∧ parse.IndexMap.begin s.levels = Result.ok im1 ∧
      parse.IndexMap.begin s.exprs = Result.ok im2 ∧
      parse.views.ModuleViews.begin s.views = Result.ok (mark, mv) ∧
      term.Terms.checkpoint t = Result.ok tc ∧
      node_memo.NodeMemo.impl.len core.marker.CopyBool Bool.Insts.CoreDefaultDefault s.dependencies =
        Result.ok deps ∧
      s' = { s with
        t := t
        env := e
        names := im
        levels := im1
        exprs := im2
        transaction := some o
        views := mv } ∧
      cp = { owner := o
             parent := s.transaction
             terms := tc
             names := n
             dependencies := deps
             dependency_undo := alloc.vec.Vec.len s.dependency_undo
             count := s.count
             string_package := s.string_package
             views := mark } := by
  unfold parse.transaction.Input.checkpoint_after_flush at h
  obtain ⟨r, hr, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases r with
  | Err e =>
    obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok o =>
    have ho : owner = some o := by
      cases owner with
      | none => simp [core.option.Option.ok_or] at hr
      | some o' => simp [core.option.Option.ok_or] at hr; rw [hr]
    simp only at h
    obtain ⟨t, ht, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨r1, e⟩, he, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases r1 with
    | Err e1 => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok n =>
      obtain ⟨im, him, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨im1, him1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨im2, him2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨mark, mv⟩, hmv, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨parent, o'⟩, hrep, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      simp only [core.option.Option.replace] at hrep
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrep)
      obtain ⟨tc, htc, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨deps, hdeps, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨hcp, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hcp
      exact ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, ho, ht, he, him, him1, him2, hmv, htc, hdeps,
        rfl, rfl⟩

/-- The visibility journal is independent of every condition in an idle view. -/
theorem finishViewCommit_idle {s : parse.Input} {k : Nat} (h : ViewsIdle s k) (parent : Option U64) :
    ViewsIdle { s with views := finishViewCommit s.views parent } k :=
  ⟨h.root, h.current, h.localMap, h.minted, h.copies, h.copyOf, h.ownerBase, h.ownerEntries,
    h.ownerStoredLen, h.ownerLen, h.ownerGet, h.partialDefs, h.ownerUndo, h.closuresUnpacked⟩

/-- `commit_checkpoint` (`parse/transaction.rs`) on an owned checkpoint with no view current: after
the flush, the environment, the three index maps and the views close their frame, and the input's
transaction becomes the checkpoint's parent (the dependency undo log is cleared at the outermost
one). -/
theorem commit_checkpoint_idle_steps {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    (hcur : s.views.current = none)
    (h : parse.transaction.Input.commit_checkpoint s cp = Result.ok (.Ok (), s')) :
    ∃ (s1 : parse.Input) (e : env.Environment) (im im1 im2 : parse.IndexMap)
      (mv : parse.views.ModuleViews) (undo : alloc.vec.Vec Usize),
      parse.transaction.Input.owns_checkpoint s cp = Result.ok (.Ok ()) ∧
      parse.Input.flush s = Result.ok (.Ok (), s1) ∧
      env.Environment.commit_transaction s1.env = Result.ok e ∧
      parse.IndexMap.commit s1.names = Result.ok im ∧ parse.IndexMap.commit s1.levels = Result.ok im1 ∧
      parse.IndexMap.commit s1.exprs = Result.ok im2 ∧
      parse.views.ModuleViews.commit s1.views cp.views = Result.ok mv ∧
      (if cp.parent = none then undo.val = [] else undo = s1.dependency_undo) ∧
      s' = { s1 with
        env := e
        names := im
        levels := im1
        exprs := im2
        views := finishViewCommit mv cp.parent
        transaction := cp.parent
        dependency_undo := undo
        transaction_failed := false } := by
  unfold parse.transaction.Input.commit_checkpoint at h
  obtain ⟨r, hr, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    simp only at h
    have hcm : ∀ b : Bool, (if b = true then parse.views.Input.in_module s else Result.ok false) =
        Result.ok false := by
      intro b
      split
      · simp [parse.views.Input.in_module, hcur]
      · rfl
    obtain ⟨cm, hcm', h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    rw [hcm] at hcm'
    cases Result.ok_injective hcm'
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    obtain ⟨⟨r1, s1⟩, hfl, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases r1 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u1 =>
      obtain ⟨e, he, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨im, him, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨im1, him1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨im2, him2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨mv, hmv, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      split at h
      · rename_i hp
        obtain ⟨v, hv, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        simp only [parse.views.ModuleViews.clear_unexposed_undo, alloc.vec.Vec.clear, bind_ok] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold alloc.vec.Vec.clear at hv
        cases Result.ok_injective hv
        have hp' : cp.parent = none := by simpa using hp
        refine ⟨s1, e, im, im1, im2, mv, alloc.vec.Vec.new Usize, hr, hfl, he, him, him1, him2, hmv, ?_, ?_⟩
        · simp [hp', alloc.vec.Vec.new]
        · simp [finishViewCommit, hp']
      · rename_i hp
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hp' : cp.parent ≠ none := by simpa using hp
        refine ⟨s1, e, im, im1, im2, mv, s1.dependency_undo, hr, hfl, he, him, him1, him2, hmv, ?_, ?_⟩
        · simp [hp']
        · simp [finishViewCommit, hp']

/-! ### Substitution and abstraction keep the term backing -/

local macro "scope_key_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all only [scopeKey, foundStore, stepStore, Prod.mk.injEq, and_self]))

private theorem store_intern_key {s : scope_backend.Storage} {sh : scope_store.Shape}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok r) :
    scopeKey r.2 = scopeKey s :=
  storage_intern_key (o := r.1) h

private theorem save_block_key {s s' : scope_backend.Storage} {e d r : U32}
    (run : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = .ok s') :
    scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at run
  wind_using run []
  scope_key_return run

private theorem save_subst_key {s s' : scope_backend.Storage} {e v d r : U32}
    (run : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = .ok s') :
    scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at run
  wind_using run []
  all_goals scope_key_return run

-- The scope traversal unfolds every node shape and its recursive returns.
private theorem scope_shift_preserves {α : Type} (read : scope_backend.Storage → α)
    (intern : ∀ {s sh r}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = .ok r →
      read r.2 = read s) (amount : U32) :
    ∀ (s : scope_backend.Storage) (e cutoff : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount = .ok out →
        read out.2 = read s := by
  partial_induct verified_scope_engine.shift
  intro go ih s e cutoff out h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨i, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨i1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · cases Result.ok_injective h; rfl
    · obtain ⟨node, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨st, hst, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      have hread : match st with | .inl p => read p.1 = read s | .inr p => read p.2 = read s := by
        cases node with
        | Bound i2 =>
          obtain ⟨shifted, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases shifted <;> (cases Result.ok_injective hst; rfl)
        | Rigid _ =>
          cases Result.ok_injective hst; rfl
        | App a b =>
          obtain ⟨⟨o, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a cutoff (o, s1) h1
          cases o with
          | none => cases Result.ok_injective hst; exact hs1
          | some _ =>
            obtain ⟨⟨o1, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs2 := (ih s1 b cutoff (o1, s2) h2).trans hs1
            cases o1 <;> (cases Result.ok_injective hst; exact hs2)
        | Bind k a b =>
          obtain ⟨o, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a cutoff (o1, s1) h1
            cases o1 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o2, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 b val (o2, s2) h2).trans hs1
              cases o2 <;> (cases Result.ok_injective hst; exact hs2)
        | Let a v b =>
          obtain ⟨o, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a cutoff (o1, s1) h1
            cases o1 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o2, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 v cutoff (o2, s2) h2).trans hs1
              cases o2 with
              | none => cases Result.ok_injective hst; exact hs2
              | some _ =>
                obtain ⟨⟨o3, s3⟩, h3, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
                have hs3 := (ih s2 b val (o3, s3) h3).trans hs2
                cases o3 <;> (cases Result.ok_injective hst; exact hs3)
        | Proj n i2 a =>
          obtain ⟨⟨o, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a cutoff (o, s1) h1
          cases o <;> (cases Result.ok_injective hst; exact hs1)
      cases st with
      | inl p =>
        obtain ⟨⟨o, s2⟩, hint, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        have hs2 := (intern hint).trans hread
        cases o <;> (cases Result.ok_injective h; exact hs2)
      | inr p =>
        cases Result.ok_injective h
        exact hread

-- Block substitution unfolds each node shape and its memo updates.
theorem scope_block_preserves {α : Type} (read : scope_backend.Storage → α)
    (intern : ∀ {s sh r}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = .ok r →
      read r.2 = read s)
    (save : ∀ {s s' e d r}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block
      s e d r = .ok s' → read s' = read s) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d = .ok out →
        read out.2 = read s := by
  partial_induct verified_scope_engine.block
  intro go ih s e d out h
  obtain ⟨i, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨o, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; rfl
    | none =>
      obtain ⟨node, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨st, hst, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      have hread : match st with | .inl p => read p.1 = read s | .inr p => read p.2 = read s := by
        cases node with
        | Bound i2 =>
          obtain ⟨count, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          obtain ⟨i3, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          split at hst
          · cases Result.ok_injective hst; rfl
          · obtain ⟨i4, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            obtain ⟨⟨replace, index⟩, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            cases replace with
            | true =>
              obtain ⟨i5, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              obtain ⟨value, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              obtain ⟨⟨res, s1⟩, hsh, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              cases Result.ok_injective hst
              exact scope_shift_preserves read intern _ _ _ _ _ hsh
            | false =>
              cases Result.ok_injective hst; rfl
        | Rigid _ =>
          cases Result.ok_injective hst; rfl
        | App a b =>
          obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a d (o1, s1) h1
          cases o1 with
          | none => cases Result.ok_injective hst; exact hs1
          | some _ =>
            obtain ⟨⟨o2, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs2 := (ih s1 b d (o2, s2) h2).trans hs1
            cases o2 <;> (cases Result.ok_injective hst; exact hs2)
        | Bind k a b =>
          obtain ⟨o1, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o1 with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o2, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a d (o2, s1) h1
            cases o2 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 b val (o3, s2) h2).trans hs1
              cases o3 <;> (cases Result.ok_injective hst; exact hs2)
        | Let a v b =>
          obtain ⟨o1, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o1 with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o2, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a d (o2, s1) h1
            cases o2 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 v d (o3, s2) h2).trans hs1
              cases o3 with
              | none => cases Result.ok_injective hst; exact hs2
              | some _ =>
                obtain ⟨⟨o4, s3⟩, h3, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
                have hs3 := (ih s2 b val (o4, s3) h3).trans hs2
                cases o4 <;> (cases Result.ok_injective hst; exact hs3)
        | Proj n i2 a =>
          obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a d (o1, s1) h1
          cases o1 <;> (cases Result.ok_injective hst; exact hs1)
      cases st with
      | inl p =>
        obtain ⟨⟨o1, s2⟩, hint, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        have hs2 := (intern hint).trans hread
        cases o1 with
        | none => cases Result.ok_injective h; exact hs2
        | some val =>
          obtain ⟨s3, hsave, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          cases Result.ok_injective h
          exact (save hsave).trans hs2
      | inr p =>
        cases Result.ok_injective h
        exact hread

private theorem scope_block_key :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d = .ok out →
        scopeKey out.2 = scopeKey s :=
  scope_block_preserves scopeKey store_intern_key save_block_key


-- Single substitution unfolds each node shape and its memo updates.
theorem scope_subst_preserves {α : Type} (read : scope_backend.Storage → α)
    (intern : ∀ {s sh r}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = .ok r →
      read r.2 = read s)
    (save : ∀ {s s' e v d r}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst
      s e v d r = .ok s' → read s' = read s)
    (v : U32) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e v d = .ok out →
        read out.2 = read s := by
  partial_induct verified_scope_engine.subst
  intro go ih s e d out h
  obtain ⟨i, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨o, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; rfl
    | none =>
      obtain ⟨node, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨st, hst, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      have hread : match st with | .inl p => read p.1 = read s | .inr p => read p.2 = read s := by
        cases node with
        | Bound i2 =>
          obtain ⟨⟨replace, index⟩, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases replace with
          | true =>
            obtain ⟨⟨res, s1⟩, hsh, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            cases Result.ok_injective hst
            exact scope_shift_preserves read intern _ _ _ _ _ hsh
          | false =>
            cases Result.ok_injective hst; rfl
        | Rigid _ =>
          cases Result.ok_injective hst; rfl
        | App a b =>
          obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a d (o1, s1) h1
          cases o1 with
          | none => cases Result.ok_injective hst; exact hs1
          | some _ =>
            obtain ⟨⟨o2, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs2 := (ih s1 b d (o2, s2) h2).trans hs1
            cases o2 <;> (cases Result.ok_injective hst; exact hs2)
        | Bind k a b =>
          obtain ⟨o1, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o1 with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o2, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a d (o2, s1) h1
            cases o2 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 b val (o3, s2) h2).trans hs1
              cases o3 <;> (cases Result.ok_injective hst; exact hs2)
        | Let a v0 b =>
          obtain ⟨o1, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o1 with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o2, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a d (o2, s1) h1
            cases o2 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 v0 d (o3, s2) h2).trans hs1
              cases o3 with
              | none => cases Result.ok_injective hst; exact hs2
              | some _ =>
                obtain ⟨⟨o4, s3⟩, h3, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
                have hs3 := (ih s2 b val (o4, s3) h3).trans hs2
                cases o4 <;> (cases Result.ok_injective hst; exact hs3)
        | Proj n i2 a =>
          obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a d (o1, s1) h1
          cases o1 <;> (cases Result.ok_injective hst; exact hs1)
      cases st with
      | inl p =>
        obtain ⟨⟨o1, s2⟩, hint, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        have hs2 := (intern hint).trans hread
        cases o1 with
        | none => cases Result.ok_injective h; exact hs2
        | some val =>
          obtain ⟨s3, hsave, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          cases Result.ok_injective h
          exact (save hsave).trans hs2
      | inr p =>
        cases Result.ok_injective h
        exact hread

private theorem scope_subst_key (v : U32) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e v d = .ok out →
        scopeKey out.2 = scopeKey s :=
  scope_subst_preserves scopeKey store_intern_key save_subst_key v


private theorem scope_single_key {s s' : scope_backend.Storage} {e v d : U32}
    {o : Option U32} (run : scope_backend.Storage.single s e v d = .ok (o, s')) :
    scopeKey s' = scopeKey s :=
  scope_subst_key v s e d (o, s') run

private theorem scope_set_arguments_key {s s' : scope_backend.Storage} {vs : alloc.vec.Vec U32}
    (run : scope_backend.Storage.set_arguments s vs = .ok s') : scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.set_arguments at run
  wind_using run []
  all_goals scope_key_return run

private theorem scope_block_key' {s : scope_backend.Storage} {e d : U32}
    {out : Option U32 × scope_backend.Storage}
    (run : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d = .ok out) :
    scopeKey out.2 = scopeKey s :=
  scope_block_key s e d out run

private theorem scope_many_key {s s' : scope_backend.Storage} {e : U32} {vs : alloc.vec.Vec U32}
    {o : Option U32} (run : scope_backend.Storage.many s e vs = .ok (o, s')) :
    scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.many at run
  wind_using run [scope_set_arguments_key]
  all_goals first
    | exact scope_single_key run
    | simpa only [*] using scope_block_key' run
    | scope_key_return run

private theorem terms_backing_of_scope_key {t t' : term.Terms}
    (sc : scopeKey t'.scope = scopeKey t.scope) (u : t'.u = t.u) : TermsBackingKept t t' := by
  simp only [scopeKey, Prod.mk.injEq] at sc
  obtain ⟨⟨l0, b0⟩, ⟨l1, b1⟩, ⟨l2, b2⟩, ⟨l3, b3⟩, ⟨l4, b4⟩, ⟨l5, b5⟩, ⟨l6, b6⟩, ⟨hh, hf⟩, ⟨hp, hpf⟩, hpk, hbl⟩ := sc
  exact ⟨l0, l1, l2, l3, l4, l5, l6, by rw [b0], by rw [b1], by rw [b2], by rw [b3],
    by rw [b4], by rw [b5], by rw [b6], hh, hp, hpk, hbl, by rw [u], by rw [u], by rw [u], by rw [u],
    HintBasesUnpacked.of_isNone hf hpf⟩

private theorem terms_subst_many_key {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (run : term.Terms.subst_many t e vs = .ok (r, t')) : scopeKey t'.scope = scopeKey t.scope ∧ t'.u = t.u := by
  unfold term.Terms.subst_many term.scope_adapter.many at run
  dsimp only at run
  split at run
  · peel run as ⟨v, _ignored⟩
    unfold term.scope_adapter.single at run
    peel run as ⟨out, step⟩
    obtain ⟨o, sc⟩ := out
    peel run as ⟨i, _ignored⟩
    cases Result.ok_injective run
    exact ⟨scope_single_key step, rfl⟩
  · peel run as ⟨v, _ignored⟩
    peel run as ⟨out, step⟩
    obtain ⟨o, sc⟩ := out
    peel run as ⟨i, _ignored⟩
    cases Result.ok_injective run
    exact ⟨scope_many_key step, rfl⟩

theorem terms_subst_many_backing {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (run : term.Terms.subst_many t e vs = .ok (r, t')) : TermsBackingKept t t' :=
  let keys := terms_subst_many_key run
  terms_backing_of_scope_key keys.1 keys.2

/-- Substitution preserves the complete base records of the expression arenas. -/
theorem terms_subst_many_bases {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (run : term.Terms.subst_many t e vs = .ok (r, t')) :
    t'.scope.packed.base = t.scope.packed.base ∧ t'.scope.extra.base = t.scope.extra.base ∧
    t'.scope.level_args.base = t.scope.level_args.base ∧ t'.scope.wide_masks.base = t.scope.wide_masks.base ∧
    t'.scope.nats.base = t.scope.nats.base ∧ t'.scope.strs.base = t.scope.strs.base ∧
    t'.scope.free_bounds.base = t.scope.free_bounds.base ∧ t'.u = t.u := by
  obtain ⟨key, levels⟩ := terms_subst_many_key run
  simp only [scopeKey, Prod.mk.injEq] at key
  obtain ⟨⟨_, packed⟩, ⟨_, extra⟩, ⟨_, args⟩, ⟨_, masks⟩, ⟨_, nats⟩, ⟨_, strs⟩, ⟨_, bounds⟩, _⟩ := key
  exact ⟨packed, extra, args, masks, nats, strs, bounds, levels⟩

private theorem save_abstract_key {s s' : scope_backend.Storage} {e target depth v : U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth v = .ok s') :
    scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  wind_using h []
  scope_key_return h

-- Abstraction unfolds each node shape and its memo updates.
theorem scope_close_preserves {α : Type} (read : scope_backend.Storage → α)
    (intern : ∀ {s sh r}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = .ok r →
      read r.2 = read s)
    (save : ∀ {s s' e target depth v}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract
      s e target depth v = .ok s' → read s' = read s) (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = .ok out →
        read out.2 = read s := by
  partial_induct verified_scope_engine.close_atom
  intro go ih s e depth out h
  obtain ⟨b, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨o, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; rfl
    | none =>
      obtain ⟨node, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨st, hst, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      have hread : match st with | .inl p => read p.1 = read s | .inr p => read p.2 = read s := by
        cases node with
        | Bound _ => cases Result.ok_injective hst; rfl
        | Rigid token =>
          dsimp only at hst
          by_cases htok : (token != target) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true htok)] at hst; cases Result.ok_injective hst; rfl
          · rw [ite_eq_right_of_eq_false _ _ (eq_false htok)] at hst; cases Result.ok_injective hst; rfl
        | App a b1 =>
          obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a depth (o1, s1) h1
          cases o1 with
          | none => cases Result.ok_injective hst; exact hs1
          | some _ =>
            obtain ⟨⟨o2, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs2 := (ih s1 b1 depth (o2, s2) h2).trans hs1
            cases o2 <;> (cases Result.ok_injective hst; exact hs2)
        | Bind k a b1 =>
          obtain ⟨o1, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o1 with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o2, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a depth (o2, s1) h1
            cases o2 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 b1 val (o3, s2) h2).trans hs1
              cases o3 <;> (cases Result.ok_injective hst; exact hs2)
        | Let a v b1 =>
          obtain ⟨o1, -, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          cases o1 with
          | none => cases Result.ok_injective hst; rfl
          | some val =>
            obtain ⟨⟨o2, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
            have hs1 := ih s a depth (o2, s1) h1
            cases o2 with
            | none => cases Result.ok_injective hst; exact hs1
            | some _ =>
              obtain ⟨⟨o3, s2⟩, h2, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
              have hs2 := (ih s1 v depth (o3, s2) h2).trans hs1
              cases o3 with
              | none => cases Result.ok_injective hst; exact hs2
              | some _ =>
                obtain ⟨⟨o4, s3⟩, h3, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
                have hs3 := (ih s2 b1 val (o4, s3) h3).trans hs2
                cases o4 <;> (cases Result.ok_injective hst; exact hs3)
        | Proj n i a =>
          obtain ⟨⟨o1, s1⟩, h1, hst⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hst
          have hs1 := ih s a depth (o1, s1) h1
          cases o1 <;> (cases Result.ok_injective hst; exact hs1)
      cases st with
      | inl p =>
        obtain ⟨⟨o1, s2⟩, hint, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        have hs2 := (intern hint).trans hread
        cases o1 with
        | none => cases Result.ok_injective h; exact hs2
        | some val =>
          obtain ⟨s3, hsave, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          cases Result.ok_injective h
          exact (save hsave).trans hs2
      | inr p =>
        cases Result.ok_injective h
        exact hread
  · cases Result.ok_injective h; rfl

private theorem scope_close_key (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = .ok out →
        scopeKey out.2 = scopeKey s :=
  scope_close_preserves scopeKey store_intern_key save_abstract_key target


/-- Every return from the closing loop keeps the scope bases it can read. -/
theorem scope_close_page_bases {s : scope_backend.Storage} {e target depth : U32}
    {out : Option U32 × scope_backend.Storage}
    (run : verified_scope_engine.close_atom
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = .ok out) :
    ScopePageBasesKept s out.2 :=
  scope_page_bases_of_key (scope_close_key target s e depth out run)

theorem terms_abstract_free_backing {t t' : term.Terms} {e var depth r : U32}
    (run : term.Terms.abstract_free t e var depth = .ok (r, t')) : TermsBackingKept t t' := by
  unfold term.Terms.abstract_free at run
  peel run as ⟨s, _ignored⟩
  peel run as ⟨i, _ignored⟩
  split at run
  · cases Result.ok_injective run
    simp [TermsBackingKept]
  · unfold term.scope_adapter.close scope_backend.Storage.close at run
    peel run as ⟨target, node⟩
    obtain ⟨idx, t1⟩ := target
    peel run as ⟨closed, close⟩
    obtain ⟨v, sc⟩ := closed
    peel run as ⟨bound, _ignored⟩
    cases Result.ok_injective run
    exact (terms_node_backing node).2.trans (terms_backing_of_scope_key (scope_close_key idx t1.scope e depth _ close) rfl)

private theorem terms_node_scope_key {t : term.Terms} {nd : expr_ast.Node} {out : U32 × term.Terms}
    (run : term.Terms.node t nd = .ok out) : scopeKey out.2.scope = scopeKey t.scope := by
  unfold term.Terms.node at run
  peel run as ⟨step, construct⟩
  obtain ⟨o, sc⟩ := step
  peel run as ⟨e, _ignored⟩
  cases Result.ok_injective run
  exact construct_key construct

/-- Constructing a term node keeps the scope's page-reading bases. -/
theorem terms_node_page_bases {t : term.Terms} {nd : expr_ast.Node} {out : U32 × term.Terms}
    (run : term.Terms.node t nd = .ok out) : ScopePageBasesKept t.scope out.2.scope :=
  scope_page_bases_of_key (terms_node_scope_key run)

private theorem apps_loop_page_key :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = .ok out → scopeKey out.2.scope = scopeKey t.scope ∧ out.2.u = t.u := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out run
  obtain ⟨⟨arg, iter'⟩, _, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  cases arg with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, rfl⟩
  | some a =>
    obtain ⟨⟨f', t'⟩, app, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    unfold term.Terms.app at app
    obtain ⟨key, u⟩ := ih iter' t' f' out run
    exact ⟨key.trans (terms_node_scope_key app), u.trans (terms_node_backing app).1⟩

/-- Building an application spine preserves its scope bases and its universe store. -/
theorem terms_apps_loop_page_bases {iter : core.slice.iter.Iter U32} {t : term.Terms}
    {f : U32} {out : U32 × term.Terms} (run : term.Terms.apps_loop iter t f = .ok out) :
    ScopePageBasesKept t.scope out.2.scope ∧ out.2.u = t.u := by
  obtain ⟨key, u⟩ := apps_loop_page_key iter t f out run
  exact ⟨scope_page_bases_of_key key, u⟩

-- Range abstraction unfolds each node shape and its recursive returns.
private theorem abstract_range_scope_key (bounds : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e bounds depth cache = .ok out → scopeKey out.2.1.scope = scopeKey t.scope := by
  rcases bounds with ⟨lo, hi⟩
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  obtain ⟨s, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨o, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; rfl
    | none =>
      obtain ⟨s1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨nv, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      cases nv with
      | Free i1 =>
        by_cases hle : i1 ≤ hi
        · simp only [hle, ↓reduceIte] at h
          iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨⟨r, t1⟩, hnd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨⟨_, cache1⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          cases Result.ok_injective h
          exact terms_node_scope_key hnd
        · simp only [hle, ↓reduceIte] at h
          cases Result.ok_injective h; rfl
      | App a b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨i2, t2, cache2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨_, cache3⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        cases Result.ok_injective h
        exact (terms_node_scope_key hnd).trans ((ih t1 b depth cache1 _ h2).trans (ih t a depth cache _ h1))
      | Lam a b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        iterate 2 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨_, cache3⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        cases Result.ok_injective h
        exact (terms_node_scope_key hnd).trans ((ih t1 b _ cache1 _ h2).trans (ih t a depth cache _ h1))
      | Pi a b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        iterate 2 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨_, cache3⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        cases Result.ok_injective h
        exact (terms_node_scope_key hnd).trans ((ih t1 b _ cache1 _ h2).trans (ih t a depth cache _ h1))
      | Let a v b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨i2, t2, cache2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        iterate 2 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨i4, t3, cache3⟩, h3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨r, t4⟩, hnd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨_, cache4⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        cases Result.ok_injective h
        exact (terms_node_scope_key hnd).trans
          ((ih t2 b _ cache2 _ h3).trans ((ih t1 v depth cache1 _ h2).trans (ih t a depth cache _ h1)))
      | Proj n i1 a =>
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨r, t2⟩, hnd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨_, cache2⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        cases Result.ok_injective h
        exact (terms_node_scope_key hnd).trans (ih t a depth cache _ h1)
      | _ =>
        cases Result.ok_injective h; rfl

theorem terms_abstract_range_backing {t t' : term.Terms} {e lo hi r : U32}
    (run : term.Terms.abstract_range t e lo hi = .ok (r, t')) :
    TermsBackingKept t t' := by
  have u := abstract_range_scope run
  unfold term.Terms.abstract_range at run
  peel run as ⟨cache, _ignored⟩
  peel run as ⟨out, step⟩
  obtain ⟨_, _, _⟩ := out
  cases Result.ok_injective run
  exact terms_backing_of_scope_key (abstract_range_scope_key _ _ _ _ _ _ step) u.u

/-- Equal checkpoints on a term prefix give exact cell and level arena values. -/
theorem terms_same_checkpoint_arenas {t t' : term.Terms} {cp : term.TermsCheckpoint}
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t') (pre : TermsPrefix t t')
    (ha : term.Terms.checkpoint t = .ok cp) (hb : term.Terms.checkpoint t' = .ok cp) :
    TermArenasEq t'.scope t.scope ∧ arenaVals t'.u.levels = arenaVals t.u.levels := by
  have restore {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (wa : ArenaWF a) (wb : ArenaWF b) (p : arenaVals a <+: arenaVals b)
      (len : arenaLen a = arenaLen b) : arenaVals b = arenaVals a := by
    obtain ⟨extra, parts⟩ := p
    have hl := congrArg List.length parts
    rw [List.length_append, arenaVals_length wa, arenaVals_length wb, len] at hl
    have nil : extra = [] := List.length_eq_zero_iff.mp (by omega)
    simpa only [nil, List.append_nil] using parts.symm
  obtain ⟨ap, ae, aa, aw, an, astr, al⟩ := terms_checkpoint_spec ht.store.terms.store ht.levels.mem ha
  obtain ⟨bp, be, ba, bw, bn, bs, bl⟩ := terms_checkpoint_spec ht'.store.terms.store ht'.levels.mem hb
  let w := ht.store.terms.store
  let w' := ht'.store.terms.store
  exact ⟨⟨restore w.packed w'.packed pre.packed (ap.symm.trans bp),
    restore w.extra w'.extra pre.extra (ae.symm.trans be),
    restore w.level_args w'.level_args pre.level_args (aa.symm.trans ba),
    restore w.wide_masks w'.wide_masks pre.wide_masks (aw.symm.trans bw),
    restore w.nats w'.nats pre.nats (an.symm.trans bn), restore w.strs w'.strs pre.strs (astr.symm.trans bs)⟩,
    restore ht.levels.mem ht'.levels.mem pre.levels (al.symm.trans bl)⟩

end Layered.Stateful
