import Layered.Session.Names
import Layered.Check.Transaction
import LeapRefinement.Image.Install

/-!
# The physical core across a checkpoint after its flush

Opening a checkpoint freezes the term arenas without changing a cell, journals the environment maps keeping every reading, and journals the module views, whose idle maps save their empty state once more.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Environments that agree -/

theorem NameKeysOK.agree {before after : env.Environment} (keys : NameKeysOK before)
    (environment : EnvAgrees after before) (namesWF : ArenaWF after.names)
    (keysWF : ArenaWF after.name_keys) : NameKeysOK after := by
  have sameKeys := arenaCell_agree keys.tables.2.1 keysWF environment.2.2.2.2.2.2.2
  have sameNames := arenaCell_agree keys.tables.1 namesWF environment.2.2.2.2.2.2.1
  refine ⟨keys.tables.agree environment namesWF keysWF, ?_, ?_, ?_, ?_⟩
  · intro i p s found
    exact keys.strParent i p s (by simpa only [sameKeys] using found)
  · intro i p n found
    exact keys.numParent i p n (by simpa only [sameKeys] using found)
  · intro i p s found
    exact keys.utf8 i p s (by simpa only [sameKeys] using found)
  · intro sp fixed n q denoted named
    rw [nameGet_agree environment]
    exact keys.spelling sp fixed n q (by simpa only [sameKeys] using denoted)
      (by simpa only [sameNames] using named)

/-! ### Freezing the term arenas -/

theorem interner_freeze_loop_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)} :
    ∀ (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global) (b : Bool) (i : Usize)
      (base : storage.Map K V) (remaining : Usize) (entries : std.collections.hash.map.Iter K V) (out : storage.Map K V),
      verified_interner.Interner.freeze_loop H E S CK CV P hm b i base remaining entries = Result.ok out →
        out.flat = base.flat := by
  partial_induct verified_interner.Interner.freeze_loop
  intro loop ih hm b i base remaining entries out h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨⟨o, e1⟩, -, hs⟩ := bind_eq_ok hs
    cases o with
    | none =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
    | some p =>
      obtain ⟨key, value⟩ := p
      obtain ⟨t, -, hs⟩ := bind_eq_ok hs
      obtain ⟨base1, hb1, hs⟩ := bind_eq_ok hs
      obtain ⟨r1, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact (ih _ _ _ _ _ _ _ h).trans (map_insert_flat hb1)
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

theorem interner_freeze_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)}
    {m m' : verified_interner.Interner K V} {b : Bool}
    (h : verified_interner.Interner.freeze H E S CK CV P m = Result.ok (b, m')) : m'.base.flat = m.base.flat := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok (fun x o gb hg => arcGetMutLaw x o gb hg) hex
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨base1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  change (back base1).flat = _
  rw [hback]
  exact interner_freeze_loop_flat _ _ _ _ _ _ _ hb1

theorem terms_freeze_map_flat {t t' : term.Terms} (h : term.Terms.freeze t = Result.ok t') :
    t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.freeze at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.freeze at hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨b1, i⟩, hi, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  exact interner_freeze_flat hi

end Layered.Session

namespace Layered.Stateful

open Layered.Session

/-- What appending a level or a node keeps of a term store's representation: the arenas' leases,
whether they are mapped, the hint index's leases and packed index, and the base length. -/
def TermsBackingKept (t t' : term.Terms) : Prop :=
  t'.scope.packed.leases = t.scope.packed.leases ∧ t'.scope.extra.leases = t.scope.extra.leases ∧
  t'.scope.level_args.leases = t.scope.level_args.leases ∧
  t'.scope.wide_masks.leases = t.scope.wide_masks.leases ∧
  t'.scope.nats.leases = t.scope.nats.leases ∧ t'.scope.strs.leases = t.scope.strs.leases ∧
  t'.scope.free_bounds.leases = t.scope.free_bounds.leases ∧
  t'.scope.packed.base.flat.isNone = t.scope.packed.base.flat.isNone ∧
  t'.scope.extra.base.flat.isNone = t.scope.extra.base.flat.isNone ∧
  t'.scope.level_args.base.flat.isNone = t.scope.level_args.base.flat.isNone ∧
  t'.scope.wide_masks.base.flat.isNone = t.scope.wide_masks.base.flat.isNone ∧
  t'.scope.nats.base.flat.isNone = t.scope.nats.base.flat.isNone ∧
  t'.scope.strs.base.flat.isNone = t.scope.strs.base.flat.isNone ∧
  t'.scope.free_bounds.base.flat.isNone = t.scope.free_bounds.base.flat.isNone ∧
  t'.scope.hints.heads.leases = t.scope.hints.heads.leases ∧
  t'.scope.hints.previous.leases = t.scope.hints.previous.leases ∧
  t'.scope.hints.packed = t.scope.hints.packed ∧ t'.scope.base_len = t.scope.base_len ∧
  t'.u.levels.leases = t.u.levels.leases ∧ t'.u.levels.base.flat.isNone = t.u.levels.base.flat.isNone ∧
  t'.u.map.leases = t.u.map.leases ∧ t'.u.map.base.flat.isNone = t.u.map.base.flat.isNone ∧
  (HintBasesUnpacked t.scope.hints → HintBasesUnpacked t'.scope.hints)

theorem TermsBackingKept.hintBasesUnpacked {t t' : term.Terms} (h : TermsBackingKept t t') :
    HintBasesUnpacked t.scope.hints → HintBasesUnpacked t'.scope.hints := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, keep⟩ := h
  exact keep

theorem InputUnpacked.of_backing {s s' : parse.Input} (h : InputUnpacked s)
    (he : EnvBackingKept s.env s'.env) (ht : TermsBackingKept s.t s'.t) : InputUnpacked s' := by
  have keep : ∀ {β : Type} {o o' : Option β}, o'.isNone = o.isNone → o = none → o' = none := by
    intro β o o' he ho
    subst ho
    simpa using he
  obtain ⟨-, -, -, -, e5, e6, e7, e8, e9, -, -, -⟩ := he
  obtain ⟨-, -, -, -, -, -, -, t8, t9, t10, t11, t12, t13, t14, -, -, -, -, -, t20, -, t22, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨keep t8 h1, keep t9 h2, keep t10 h3, keep t11 h4, keep t12 h5, keep t13 h6, keep t14 h7,
    keep t20 h8, keep t22 h9, keep e5 h10, keep e6 h11, keep e7 h12, keep e8 h13, keep e9 h14⟩

theorem base_append_isNone {α : Type} {b b' : storage.Base α} {tail tail' : alloc.vec.Vec α}
    (h : storage.Base.append b tail = Result.ok (b', tail')) : b'.flat.isNone = b.flat.isNone := by
  unfold storage.Base.append at h
  cases hf : b.flat with
  | none =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      split at h
      · simp only [core.mem.swap] at h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | some fl =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      split at h
      · simp only [core.mem.swap] at h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); rfl

/-- Freezing an arena keeps its leases and whether its base is mapped. -/
theorem base_truncate_isNone {α : Type} {b b' : storage.Base α} {n : Usize}
    (h : storage.Base.truncate b n = Result.ok b') : b'.flat.isNone = b.flat.isNone := by
  unfold storage.Base.truncate at h
  cases hf : b.flat with
  | none =>
    simp only [hf] at h
    iterate 2 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h; rfl
  | some f =>
    simp only [hf] at h
    iterate 4 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem arena_truncate_backing {α : Type} {a a' : verified_arena.Arena α} {n : Usize} {b : Bool}
    (h : verified_arena.Arena.truncate a n = Result.ok (b, a')) :
    a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone := by
  unfold verified_arena.Arena.truncate at h
  iterate 2 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · iterate 4 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
    obtain ⟨⟨base0, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨rfl, hback⟩ := arc_exclusive_mut_eq hex
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨base1, hb1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      dsimp only at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, by simp only [hback]; exact base_truncate_isNone hb1⟩
    · dsimp only at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, by simp only [hback]⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩

theorem arena_freeze_backing {α : Type} {a a' : verified_arena.Arena α} {b : Bool}
    (h : verified_arena.Arena.freeze a = Result.ok (b, a')) :
    a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone := by
  unfold verified_arena.Arena.freeze at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  obtain ⟨⟨base0, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_eq hex
  obtain ⟨⟨b1, v1⟩, happ, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, by simp only [hback]; exact base_append_isNone happ⟩

theorem flush_loop_backing (start stop : Usize) :
    ∀ (s : scope_backend.Storage) (j : Usize) (s' : scope_backend.Storage),
      scope_backend.Storage.flush_free_tail_loop s start stop j = Result.ok s' →
      s'.free_bounds.leases = s.free_bounds.leases ∧ s'.free_bounds.base = s.free_bounds.base ∧
      ∃ fb, s' = { s with free_bounds := fb } := by
  partial_induct scope_backend.Storage.flush_free_tail_loop
  intro loop ih s j s' h
  dsimp only at h
  split at h
  · obtain ⟨pn, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨fi, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨a, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨i1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hab : a.leases = s.free_bounds.leases ∧ a.base = s.free_bounds.base := by
      split at ha
      · obtain ⟨_, -, ha⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ha
        obtain ⟨_, -, ha⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ha
        obtain ⟨_, -, ha⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ha
        exact arena_push_backing ha
      · cases Result.ok_injective ha
        exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2, fb, rfl⟩ := ih _ _ _ h
    exact ⟨h1.trans hab.1, h2.trans hab.2, fb, rfl⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, _, rfl⟩

theorem flush_free_tail_backing {s s1 : scope_backend.Storage}
    (h : scope_backend.Storage.flush_free_tail s = Result.ok s1) :
    s1.free_bounds.leases = s.free_bounds.leases ∧ s1.free_bounds.base = s.free_bounds.base ∧
    ∃ fb ft ftb, s1 = { s with free_bounds := fb, free_tail := ft, free_tail_base := ftb } := by
  unfold scope_backend.Storage.flush_free_tail at h
  obtain ⟨b, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, _, _, _, rfl⟩
  · obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨h1, h2, fb, rfl⟩ := flush_loop_backing _ _ _ _ _ hs2
    exact ⟨h1, h2, fb, _, _, rfl⟩

theorem interner_freeze_leases {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)}
    {m m' : verified_interner.Interner K V} {b : Bool}
    (h : verified_interner.Interner.freeze H E S CK CV P m = Result.ok (b, m')) : m'.leases = m.leases := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  iterate 5 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h; rfl

private theorem universes_freeze_backing {u u' : term.Universes}
    (hu : term.Universes.freeze u = Result.ok u') :
    u'.levels.leases = u.levels.leases ∧
    u'.levels.base.flat.isNone = u.levels.base.flat.isNone ∧
    u'.map.leases = u.map.leases ∧
    u'.map.base.flat.isNone = u.map.base.flat.isNone := by
  unfold term.Universes.freeze at hu
  obtain ⟨⟨b1, a⟩, ha, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨⟨b2, i⟩, hi, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  cases Result.ok_injective hu
  obtain ⟨hlL, hlF⟩ := arena_freeze_backing ha
  exact ⟨hlL, hlF, interner_freeze_leases hi, congrArg Option.isNone (interner_freeze_flat hi)⟩

private theorem freeze_step_ok {α β γ δ ε ζ η : Type} {c : Bool}
    {k : Result (α × β × γ × δ × ε × ζ × η × Bool)}
    {x1 : α} {x2 : β} {x3 : γ} {x4 : δ} {x5 : ε} {x6 : ζ} {x7 : η}
    {a1 : α} {a2 : β} {a3 : γ} {a4 : δ} {a5 : ε} {a6 : ζ} {th : η}
    (h : (if c then k else Result.ok (x1, x2, x3, x4, x5, x6, x7, false)) =
      Result.ok (a1, a2, a3, a4, a5, a6, th, true)) :
    k = Result.ok (a1, a2, a3, a4, a5, a6, th, true) := by
  cases c with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    exact absurd (congrArg (fun p => p.2.2.2.2.2.2.2) (Result.ok_injective h)) Bool.false_ne_true
  | true =>
    rw [ite_eq_left rfl] at h
    exact h

private theorem storage_freeze_backing {sc sc' : scope_backend.Storage}
    (hsc : scope_backend.Storage.freeze sc = Result.ok (true, sc')) :
    sc'.packed.leases = sc.packed.leases ∧
    sc'.extra.leases = sc.extra.leases ∧
    sc'.level_args.leases = sc.level_args.leases ∧
    sc'.wide_masks.leases = sc.wide_masks.leases ∧
    sc'.nats.leases = sc.nats.leases ∧
    sc'.strs.leases = sc.strs.leases ∧
    sc'.free_bounds.leases = sc.free_bounds.leases ∧
    sc'.packed.base.flat.isNone = sc.packed.base.flat.isNone ∧
    sc'.extra.base.flat.isNone = sc.extra.base.flat.isNone ∧
    sc'.level_args.base.flat.isNone = sc.level_args.base.flat.isNone ∧
    sc'.wide_masks.base.flat.isNone = sc.wide_masks.base.flat.isNone ∧
    sc'.nats.base.flat.isNone = sc.nats.base.flat.isNone ∧
    sc'.strs.base.flat.isNone = sc.strs.base.flat.isNone ∧
    sc'.free_bounds.base.flat.isNone = sc.free_bounds.base.flat.isNone ∧
    sc'.hints.heads.leases = sc.hints.heads.leases ∧
    sc'.hints.previous.leases = sc.hints.previous.leases ∧
    sc'.hints.packed = sc.hints.packed ∧
    sc'.base_len = sc.base_len ∧
    (HintBasesUnpacked sc.hints → HintBasesUnpacked sc'.hints) := by
  unfold scope_backend.Storage.freeze at hsc
  obtain ⟨l0, -, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  cases l0
  case true => rw [ite_eq_left rfl] at hsc; cases (Prod.mk.inj (Result.ok_injective hsc)).1
  rw [ite_eq_right Bool.false_ne_true] at hsc
  obtain ⟨l1, -, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  cases l1
  case true => rw [ite_eq_left rfl] at hsc; cases (Prod.mk.inj (Result.ok_injective hsc)).1
  rw [ite_eq_right Bool.false_ne_true] at hsc
  obtain ⟨l2, -, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  cases l2
  case true => rw [ite_eq_left rfl] at hsc; cases (Prod.mk.inj (Result.ok_injective hsc)).1
  rw [ite_eq_right Bool.false_ne_true] at hsc
  obtain ⟨s1, hs1, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  obtain ⟨⟨b3, pk⟩, hpk, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, th, ok1⟩, hrest, hsc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsc)
  obtain ⟨f1, f2, fb, ft, ftb, rfl⟩ := flush_free_tail_backing hs1
  have hpkB := arena_freeze_backing hpk
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c1, x1⟩, h1, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c2, x2⟩, h2, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c3, x3⟩, h3, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c4, x4⟩, h4, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c5, x5⟩, h5, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c6, x6⟩, h6, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c7, x7⟩, h7, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have hrest := freeze_step_ok hrest
  obtain ⟨⟨c8, x8⟩, h8, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrest
  have htu := Result.ok_injective hrest
  obtain ⟨hx1, htu⟩ := Prod.mk.inj htu
  obtain ⟨hx2, htu⟩ := Prod.mk.inj htu
  obtain ⟨hx3, htu⟩ := Prod.mk.inj htu
  obtain ⟨hx4, htu⟩ := Prod.mk.inj htu
  obtain ⟨hx5, htu⟩ := Prod.mk.inj htu
  obtain ⟨hx6, htu⟩ := Prod.mk.inj htu
  obtain ⟨hth, -⟩ := Prod.mk.inj htu
  subst hx1 hx2 hx3 hx4 hx5 hx6 hth
  obtain ⟨e1, e1'⟩ := arena_freeze_backing h1
  obtain ⟨e2, e2'⟩ := arena_freeze_backing h2
  obtain ⟨e3, e3'⟩ := arena_freeze_backing h3
  obtain ⟨e4, e4'⟩ := arena_freeze_backing h4
  obtain ⟨e5, e5'⟩ := arena_freeze_backing h5
  obtain ⟨e6, e6'⟩ := arena_freeze_backing h6
  have e7 := interner_freeze_leases h7
  have e8 := interner_freeze_leases h8
  have f2' : fb.base.flat.isNone = sc.free_bounds.base.flat.isNone := by rw [f2]
  have hh := interner_freeze_flat h7
  have hp := interner_freeze_flat h8
  exact ⟨hpkB.1, e1, e2, e3, e4, e5, e6.trans f1, hpkB.2, e1', e2', e3', e4', e5', e6'.trans f2',
    e7, e8, rfl, rfl, HintBasesUnpacked.of_isNone (congrArg Option.isNone hh) (congrArg Option.isNone hp)⟩

/-- `Terms::freeze` keeps the representation a term store's leases and mappings describe. -/
theorem terms_freeze_backing {t t' : term.Terms} (h : term.Terms.freeze t = Result.ok t') :
    TermsBackingKept t t' := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨b, sc⟩, hsc, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, hb, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨u, hu, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  have hbt : b = true := massert_ok hb
  subst hbt
  obtain ⟨hlL, hlF, hmL, hmF⟩ := universes_freeze_backing hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    storage_freeze_backing hsc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    hlL, hlF, hmL, hmF, h19⟩

end Layered.Stateful

namespace Layered.Session

open Layered.Stateful

/-! ### Journaling the module views -/

theorem map_begin_frame {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.begin H E S m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.begin at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

end Layered.Session

namespace Layered.Stateful

open Layered.Session

/-- `Environment::begin_transaction` on an accepted begin agrees with the environment it began from,
with well-formed name arenas and the name count as its result. -/
theorem env_begin_agrees {ev ev' : env.Environment} {n : Usize}
    (h : env.Environment.begin_transaction ev = Result.ok (.Ok n, ev'))
    (hwN : ArenaWF ev.names) (hwK : ArenaWF ev.name_keys) :
    EnvAgrees ev' ev ∧ ArenaWF ev'.names ∧ ArenaWF ev'.name_keys ∧ n.val = arenaLen ev.names ∧
      ev'.names.base.flat.isNone = ev.names.base.flat.isNone ∧
      ev'.name_keys.base.flat.isNone = ev.name_keys.base.flat.isNone := by
  unfold env.Environment.begin_transaction at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨⟨b3, a⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  have hb3t : b3 = true := massert_ok hb3
  rw [hb3t] at ha
  obtain ⟨⟨b4, a1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb4, h⟩ := bind_eq_ok h
  have hb4t : b4 = true := massert_ok hb4
  rw [hb4t] at ha1
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hb⟩ := arc_exclusive_mut_eq hex
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hb1⟩ := arc_exclusive_mut_eq hex1
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨hn, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [hb m1, hb1 m3, map_begin_frame hm1, map_begin_frame hm3, map_begin_frame hm4]
  obtain ⟨wfN', valsN⟩ := arena_freeze_vals hwN ha
  obtain ⟨wfK', valsK⟩ := arena_freeze_vals hwK ha1
  obtain ⟨-, lenN, -⟩ := arena_freeze_wf hwN ha
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, valsN, valsK⟩, wfN', wfK', ?_, (arena_freeze_backing ha).2,
    (arena_freeze_backing ha1).2⟩
  cases hn
  rw [← lenN]
  exact arena_len_of_bounded wfN'.bounded hi

end Layered.Stateful

namespace Layered.Session

open Layered.Stateful

theorem MapIdle.begin {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m k)
    (hb : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' (k + 1) := by
  obtain ⟨hlen, hlook, hj⟩ := h
  obtain ⟨hj', hsnap, hflat⟩ := journaled_begin _ _ _ hj hb
  have hfr := map_begin_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · rw [hfr]; exact hlen
  · have hget : lookupU32Key m' n = lookupU32Key m n :=
      map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
        (congrArg Prod.fst hsnap) hflat n
    rw [hget]; exact hlook n
  · rw [List.replicate_succ', hsnap]
    exact hj'

theorem owner_begin_frame {o o' : storage.packed.OwnerMap} (h : storage.packed.OwnerMap.begin o = Result.ok o') :
    o' = { o with undo := o'.undo } ∧
      ∃ u v, o'.undo = some { u with checkpoints := v } ∧ v.val = u.checkpoints.val ++ [(alloc.vec.Vec.len u.entries, o.len)] ∧
        (o.undo = none → u.entries.val = [] ∧ u.checkpoints.val = []) ∧ (∀ u0, o.undo = some u0 → u = u0) := by
  unfold storage.packed.OwnerMap.begin at h
  obtain ⟨⟨u, back⟩, hg, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.option.Option.get_or_insert_with core.option.Option.unwrap_or_else at hg
  cases hu : o.undo with
  | none =>
    rw [hu] at hg
    simp only [storage.packed.OwnerMap.begin.closure.Insts.CoreOpsFunctionFnOnceTupleOwnerUndo.call_once,
      bind_ok] at hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
    exact ⟨rfl, _, v, rfl, vec_push_val hv, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  | some u0 =>
    rw [hu] at hg
    simp only [bind_ok] at hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
    exact ⟨rfl, u0, v, rfl, vec_push_val hv, fun h => by simp at h, fun _ h => Option.some.inj h⟩

/-- Journaling idle module views records one more empty checkpoint. -/
theorem ViewsIdle.begin {inp : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (h : ViewsIdle inp k)
    (hb : parse.views.ModuleViews.begin inp.views = Result.ok (mark, mv)) :
    ViewsIdle { inp with views := mv } (k + 1) := by
  unfold parse.views.ModuleViews.begin at hb
  simp only [lift, bind_ok] at hb
  obtain ⟨m, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m1, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m2, -, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨_, -, hb⟩ := bind_eq_ok hb
  obtain ⟨_, -, hb⟩ := bind_eq_ok hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
  obtain ⟨hfr, u, v, hu, hv, hnone, hsome⟩ := owner_begin_frame hom
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, closuresUp⟩ := h
  refine ⟨v1, v2, v3, v4, v5.begin hm3, v6.begin hm4, by rw [hfr]; exact v7, by rw [hfr]; exact v8,
    by rw [hfr]; exact v9, by rw [hfr]; exact v10, fun n => by rw [hfr]; exact v11 n, v12, ?_,
    closuresUp⟩
  change match om.undo with
    | none => k + 1 = 0
    | some u => 0 < k + 1 ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize)
  rw [hu]
  have hlen0 : inp.views.owners.len = 0#usize := v9
  cases ho : inp.views.owners.undo with
  | none =>
    rw [ho] at v13
    obtain ⟨he, hc⟩ := hnone ho
    subst v13
    refine ⟨Nat.zero_lt_one, he, ?_⟩
    rw [hv, hc, hlen0]
    simp [alloc.vec.Vec.len, he]
    rfl
  | some u0 =>
    rw [ho] at v13
    obtain rfl := hsome u0 ho
    obtain ⟨hk, he, hc⟩ := v13
    refine ⟨Nat.succ_pos _, he, ?_⟩
    rw [hv, hc, hlen0, List.replicate_succ']
    simp [alloc.vec.Vec.len, he]
    rfl

/-! ### Committing the innermost checkpoint -/

theorem map_commit_frame {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.commit H E S m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.commit at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, _⟩, _, h⟩ := bind_eq_ok h
  cases o1 <;>
    simp only [Aeneas.Std.uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none,
      Option.isNone_some, ↓reduceIte, Bool.false_eq_true] at h <;>
    cases Result.ok_injective h <;> rfl

theorem MapIdle.commit {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' k := by
  obtain ⟨hlen, hlook, hj⟩ := h
  rw [List.replicate_succ'] at hj
  obtain ⟨hj', hsnap, hflat⟩ := journaled_commit _ _ _ hj hb
  have hfr := map_commit_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · rw [hfr]; exact hlen
  · have hget : lookupU32Key m' n = lookupU32Key m n :=
      map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
        (congrArg Prod.fst hsnap) hflat n
    rw [hget]; exact hlook n
  · rw [hsnap]
    exact hj'

theorem owner_commit_frame {o o' : storage.packed.OwnerMap} (h : storage.packed.OwnerMap.commit o = Result.ok o') :
    o' = { o with undo := o'.undo } ∧ ∃ u, o.undo = some u ∧
      ((u.checkpoints.val.dropLast = [] ∧ o'.undo = none) ∨
        ∃ v, u.checkpoints.val.dropLast ≠ [] ∧ v.val = u.checkpoints.val.dropLast ∧
          o'.undo = some { u with checkpoints := v }) := by
  unfold storage.packed.OwnerMap.commit at h
  split at h
  · simp at h
  · rename_i u hu
    obtain ⟨⟨o1, v⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hv := (vec_pop_last hp).1
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, u, hu, .inl ⟨?_, rfl⟩⟩
      rw [← hv]
      simpa using hemp
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, u, hu, .inr ⟨v, ?_, hv, rfl⟩⟩
      rw [← hv]
      simpa using hemp

/-- Committing idle module views drops one empty checkpoint. -/
theorem ViewsIdle.commit {inp : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (h : ViewsIdle inp (k + 1)) (hm : mark.current = none)
    (hb : parse.views.ModuleViews.commit inp.views mark = Result.ok mv) :
    ViewsIdle { inp with views := mv } k := by
  unfold parse.views.ModuleViews.commit at hb
  obtain ⟨m, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m1, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m2, -, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, closuresUp⟩ := h
  dsimp only at hb
  simp only [hm, v2, core.option.Option.is_none, core.option.Option.is_some, Option.isNone_none,
    Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hb
  cases Result.ok_injective hb
  obtain ⟨hfr, u, hu, hcases⟩ := owner_commit_frame hom
  refine ⟨v1, by simp, v3, v4, v5.commit hm3, v6.commit hm4, by rw [hfr]; exact v7, by rw [hfr]; exact v8,
    by rw [hfr]; exact v9, by rw [hfr]; exact v10, fun n => by rw [hfr]; exact v11 n, v12, ?_,
    closuresUp⟩
  change match om.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)
  rw [hu] at v13
  obtain ⟨-, he, hc⟩ := v13
  rw [hc, List.replicate_succ', List.dropLast_concat] at hcases
  rcases hcases with ⟨hnil, hnone⟩ | ⟨v, hne, hv, hsome⟩
  · rw [hnone]
    simpa using hnil
  · rw [hsome]
    exact ⟨Nat.pos_of_ne_zero fun h0 => hne (by rw [h0]; rfl), he, hv⟩

end Layered.Session
