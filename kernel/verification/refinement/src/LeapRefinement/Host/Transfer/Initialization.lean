import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Transfer.Exclusive

/-!
# Pure initialization transfers

The default environment's name maps and the default universe interner start unpacked.
The level-zero insertion uses a legal exclusive reply to the interner's fresh base.
-/

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Statement Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body)
open Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

private noncomputable abbrev runInputBody {α : Type} (b : Body pureSignature α) := b.eval b.entry

private theorem envDefaultLocal {e : env.Environment}
    (h : env.Environment.Insts.CoreDefaultDefault.default = Result.ok e) :
    e.name_intern.flat = none ∧ e.name_intern.undo = none ∧
      e.name_map.flat = none ∧ e.name_map.undo = none := by
  unfold env.Environment.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨nm, hnm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨ni, hni, h⟩ := bind_eq_ok h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change storage.Map.Insts.CoreDefaultDefault.default (alloc.sync.Arc Str) U32 = Result.ok nm at hnm
  unfold storage.Map.Insts.CoreDefaultDefault.default at hni hnm
  obtain ⟨_, _, hni⟩ := bind_eq_ok hni
  obtain ⟨_, _, hni⟩ := bind_eq_ok hni
  obtain ⟨_, _, hnm⟩ := bind_eq_ok hnm
  obtain ⟨_, _, hnm⟩ := bind_eq_ok hnm
  cases Result.ok_injective hni
  cases Result.ok_injective hnm
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem localNameInsert {m : storage.Map env.NameKey U32} {key : env.NameKey} {v : U32}
    {q rest : Cursor pureSignature} {out : storage.Map env.NameKey U32}
    (hf : m.flat = none) (hu : m.undo = none)
    (h : runInputBody (Twin.Body.Kernel.storage.Map.insert.i1874914720.LeapRefinement.Host.Twin.Bodies.L000_1 m key v) q
      = Result.ok (out, rest)) :
    storage.Map.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key v = Result.ok out ∧ rest = q := by
  unfold Twin.Body.Kernel.storage.Map.insert.i1874914720.LeapRefinement.Host.Twin.Bodies.L000_1 at h
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  unfold storage.Map.insert
  simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte] at ha
  obtain ⟨⟨old, mh⟩, hm, ha⟩ := bind_eq_ok ha
  cases Result.ok_injective ha
  obtain ⟨ho, hq⟩ := Leap.Host.PureRun.body_lift_ok h
  cases Result.ok_injective ho
  refine ⟨?_, hq⟩
  simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte, hm]
  simp [bind_ok]

private theorem localTextInsert {m : storage.Map (alloc.sync.Arc Str) U32} {key : alloc.sync.Arc Str} {v : U32}
    {q rest : Cursor pureSignature} {out : storage.Map (alloc.sync.Arc Str) U32}
    (hf : m.flat = none) (hu : m.undo = none)
    (h : runInputBody (Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 m key v) q
      = Result.ok (out, rest)) :
    storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key v = Result.ok out ∧ rest = q := by
  unfold Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 at h
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  unfold storage.Map.insert
  simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte] at ha
  obtain ⟨⟨old, mh⟩, hm, ha⟩ := bind_eq_ok ha
  cases Result.ok_injective ha
  obtain ⟨ho, hq⟩ := Leap.Host.PureRun.body_lift_ok h
  cases Result.ok_injective ho
  refine ⟨?_, hq⟩
  simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte, hm]
  simp [bind_ok]

private theorem environmentNewSource {q rest : Cursor pureSignature} {out : env.Environment}
    (h : runInputBody Twin.Body.Kernel.env.Environment.new q = Result.ok (out, rest)) :
    env.Environment.new = Result.ok out ∧ rest = q := by
  unfold Twin.Body.Kernel.env.Environment.new at h
  obtain ⟨e, he, h⟩ := body_bind_lift_ok h
  obtain ⟨display, hname, h⟩ := body_bind_lift_ok h
  obtain ⟨names, hnames, h⟩ := body_bind_lift_ok h
  obtain ⟨keys, hkeys, h⟩ := body_bind_lift_ok h
  obtain ⟨intern, q1, hi, h⟩ := body_bind_ok h
  obtain ⟨hf, hu, hmf, hmu⟩ := envDefaultLocal he
  obtain ⟨hi, hq1⟩ := localNameInsert hf hu hi
  rw [hq1] at h
  obtain ⟨⟨nm, back⟩, hmap, h⟩ := body_bind_lift_ok h
  obtain ⟨text, htext, h⟩ := body_bind_lift_ok h
  have ht := Result.ok_injective (hname.symm.trans htext)
  subst text
  obtain ⟨map', q2, hmap', h⟩ := body_bind_ok h
  have heq : nm = e.name_map := by
    unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmap
    obtain ⟨⟨x, y⟩, _, hb⟩ := bind_eq_ok hmap
    simp only [bind_ok] at hb
    exact (Prod.mk.inj (Result.ok_injective hb)).1.symm
  obtain ⟨hmap', hq2⟩ := localTextInsert (heq ▸ hmf) (heq ▸ hmu) hmap'
  rw [hq2] at h
  obtain ⟨hout, hrest⟩ := Leap.Host.PureRun.body_lift_ok h
  refine ⟨?_, hrest⟩
  unfold env.Environment.new
  simp only [he, hname, hnames, hkeys, hi, hmap, bind_ok]
  change ((storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord nm display 0#u32) >>= fun value => Result.ok (back value)) = Result.ok out
  rwa [hmap', bind_tc_ok]

private theorem levelExclusiveSource {q rest : Cursor pureSignature}
    {a : alloc.sync.Arc (storage.Map level_ast.Univ U32)}
    {out : storage.Map level_ast.Univ U32 × (storage.Map level_ast.Univ U32 →
      alloc.sync.Arc (storage.Map level_ast.Univ U32))}
    {cl : PureClosures} {owner : Option InputId}
    (hleg : AllReplies (LegalReply cl owner) q)
    (h : runInputBody (Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i780701875.LeapRefinement.Host.Twin.Bodies.L000_10 a) q
      = Result.ok (out, rest)) :
    verified_exclusive.arc_exclusive_mut a = Result.ok out := by
  unfold Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i780701875.LeapRefinement.Host.Twin.Bodies.L000_10 at h
  obtain ⟨⟨o, back⟩, mid, hread, h⟩ := body_bind_ok h
  obtain ⟨ticket, hr⟩ := Leap.Host.PureRun.body_read_ok hread
  have legal := hleg _ (hr.symm ▸ List.mem_cons_self ..)
  obtain ⟨_, _, legal⟩ := legal
  have hreply : Leap.Host.Transfer.ArcReplyOK a (o, back) := by
    cases legal with
    | arcGetMut hsome hnone => exact ⟨hsome, hnone⟩
  obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok h
  cases o with
  | none => simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hout
  | some x =>
    obtain ⟨hx, hb⟩ := hreply.1 x rfl
    subst x
    have hid : (fun y => back (some y)) = (fun y => y) := funext hb
    cases out with
    | mk x f =>
      have ho : Result.ok (a, fun y => back (some y)) = Result.ok (x, f) := by
        simpa [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0, bind_ok] using hout
      rw [← Result.ok_injective ho, hid]
      unfold verified_exclusive.arc_exclusive_mut
      rw [arcGetMutIsModel]
      simp [arcGetMutModel, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0, bind_ok]

private theorem localLevelInsert {m : storage.Map level_ast.Univ U32} {key : level_ast.Univ} {v : U32}
    {q rest : Cursor pureSignature} {out : storage.Map level_ast.Univ U32}
    (hf : m.flat = none) (hu : m.undo = none)
    (h : runInputBody (Twin.Body.Kernel.storage.Map.insert.i3060476890.LeapRefinement.Host.Twin.Bodies.L000_10 m key v) q
      = Result.ok (out, rest)) :
    storage.Map.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord m key v = Result.ok out ∧ rest = q := by
  unfold Twin.Body.Kernel.storage.Map.insert.i3060476890.LeapRefinement.Host.Twin.Bodies.L000_10 at h
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  unfold storage.Map.insert
  simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte] at ha
  obtain ⟨⟨old, mh⟩, hm, ha⟩ := bind_eq_ok ha
  cases Result.ok_injective ha
  obtain ⟨ho, hq⟩ := Leap.Host.PureRun.body_lift_ok h
  cases Result.ok_injective ho
  refine ⟨?_, hq⟩
  simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte, hm]
  simp [bind_ok]

private theorem defaultLevelInternerFields {i : verified_interner.Interner level_ast.Univ U32}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default level_ast.Univ U32 = Result.ok i) :
    i.private = false ∧ i.leases = 0#usize ∧ i.tail.contents.entries = [] ∧
      i.base.flat = none ∧ i.base.undo = none ∧ i.base.local.contents.entries = [] := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨tail, ht, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change Result.ok m = Result.ok a at ha
  cases Result.ok_injective ha
  unfold storage.Map.Insts.CoreDefaultDefault.default at hm
  obtain ⟨table, htable, hm⟩ := bind_eq_ok hm
  obtain ⟨removed, _, hm⟩ := bind_eq_ok hm
  cases Result.ok_injective hm
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at ht htable
  obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  obtain ⟨_, _, htable⟩ := bind_eq_ok htable
  cases Result.ok_injective ht
  cases Result.ok_injective htable
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem defaultLevelInternerGet {i : verified_interner.Interner level_ast.Univ U32}
    {key : level_ast.Univ} {q rest : Cursor pureSignature} {out : Option U32}
    (hi : verified_interner.Interner.Insts.CoreDefaultDefault.default level_ast.Univ U32 = Result.ok i)
    (h : runInputBody (Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_10 i key) q
      = Result.ok (out, rest)) :
    out = none ∧ rest = q ∧
      verified_interner.Interner.get level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
        level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
        PairUnivU32.Insts.Leap_kernelStoragePageRecord i key = Result.ok none := by
  obtain ⟨_, _, ht, hf, _, hl⟩ := defaultLevelInternerFields hi
  unfold Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_10 at h
  obtain ⟨value, hv, afterTail⟩ := body_bind_lift_ok h
  simp [std.collections.hash.map.HashMap.get, ht, KernelModel.FiniteMap.search, bind_ok] at hv
  subst value
  dsimp only at afterTail
  obtain ⟨m, hm, afterDeref⟩ := body_bind_lift_ok afterTail
  change Result.ok i.base = Result.ok m at hm
  cases Result.ok_injective hm
  unfold Twin.Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Twin.Bodies.L000_10 at afterDeref
  obtain ⟨value, hv, afterLocal⟩ := body_bind_lift_ok afterDeref
  simp [std.collections.hash.map.HashMap.get, hl, KernelModel.FiniteMap.search, bind_ok] at hv
  subst value
  dsimp only at afterLocal
  have noneFlat : core.option.Option.is_none i.base.flat = true := by simp [hf, core.option.Option.is_none]
  replace afterLocal := (body_dite_pos noneFlat).symm.trans afterLocal
  obtain ⟨hvalue, hq⟩ := Leap.Host.PureRun.body_lift_ok afterLocal
  refine ⟨(Result.ok_injective hvalue).symm, hq, ?_⟩
  simp [verified_interner.Interner.get, storage.Map.get, std.collections.hash.map.HashMap.get,
    ht, hl, hf, KernelModel.FiniteMap.search, core.option.Option.is_none, lift, alloc.sync.Arc.deref, bind_ok]
private theorem defaultLevelInternerInsert {i out : verified_interner.Interner level_ast.Univ U32}
    {key : level_ast.Univ} {v : U32} {q rest : Cursor pureSignature}
    {closures : PureClosures} {owner : Option InputId}
    (hi : verified_interner.Interner.Insts.CoreDefaultDefault.default level_ast.Univ U32 = Result.ok i)
    (hq : AllReplies (LegalReply closures owner) q)
    (h : runInputBody (Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10 i key v) q
      = Result.ok (out, rest)) :
    verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord i key v = Result.ok out := by
  obtain ⟨hp, hl, ht, hflat, hundo, _⟩ := defaultLevelInternerFields hi
  unfold Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10 at h
  have notPrivate : ¬ i.private = true := by simp [hp]
  replace h := (body_dite_neg notPrivate).symm.trans h
  obtain ⟨empty, he, next⟩ := body_bind_lift_ok h
  have tailEmpty : i.tail.is_empty = Result.ok true := by
    simp [std.collections.hash.map.HashMap.is_empty, ht]
  rw [tailEmpty] at he
  cases Result.ok_injective he
  replace next := (body_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans next
  have notLeased : ¬ i.leases > 0#usize := by simp [hl]
  replace next := (body_dite_neg notLeased).symm.trans next
  obtain ⟨⟨map, back⟩, mid, borrowRun, afterBorrow⟩ := body_bind_ok next
  have borrowSource := levelExclusiveSource hq borrowRun
  have hmap : map = i.base := by
    unfold verified_exclusive.arc_exclusive_mut at borrowSource
    rw [arcGetMutIsModel] at borrowSource
    simp [arcGetMutModel, core.option.Option.expect0Mut1T0,
      core.option.Option.unwrapMut0T0, bind_ok] at borrowSource
    exact borrowSource.1.symm
  obtain ⟨map', _, insertRun, tailRun⟩ := body_bind_ok afterBorrow
  obtain ⟨insertSource, _⟩ := localLevelInsert (hmap ▸ hflat) (hmap ▸ hundo) insertRun
  obtain ⟨outEq, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
  unfold verified_interner.Interner.insert
  simp only [hp, Bool.false_eq_true, ↓reduceIte, tailEmpty, notLeased, borrowSource, bind_ok]
  change ((storage.Map.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
    PairUnivU32.Insts.Leap_kernelStoragePageRecord map key v) >>= fun result =>
      Result.ok { i with base := back result, «private» := false }) = Result.ok out
  rw [insertSource, bind_tc_ok]
  simpa only [hp] using outEq
private theorem defaultLevelArenaLen {a : verified_arena.Arena level_ast.Univ}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default level_ast.Univ = Result.ok a) :
    a.len = Result.ok 0#usize := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at h
  simp only [bind_ok, lift, alloc.sync.Arc.new] at h
  cases Result.ok_injective h
  simp [verified_arena.Arena.len, storage.Base.impl.len, alloc.sync.Arc.deref, lift,
    alloc.vec.Vec.len, alloc.vec.Vec.new, bind_ok]
  rfl

private theorem defaultLevelIntern {a : verified_arena.Arena level_ast.Univ}
    {i : verified_interner.Interner level_ast.Univ U32}
    {closures : PureClosures} {owner : Option InputId} {q rest : Cursor pureSignature}
    {out : Option U32 × verified_arena.Arena level_ast.Univ × verified_interner.Interner level_ast.Univ U32}
    (ha : verified_arena.Arena.Insts.CoreDefaultDefault.default level_ast.Univ = Result.ok a)
    (hi : verified_interner.Interner.Insts.CoreDefaultDefault.default level_ast.Univ U32 = Result.ok i)
    (hq : AllReplies (LegalReply closures owner) q)
    (h : runInputBody (Twin.Body.Kernel.verified_level_store.intern a i .Zero) q = Result.ok (out, rest)) :
    verified_level_store.intern a i .Zero = Result.ok out := by
  unfold Twin.Body.Kernel.verified_level_store.intern at h
  obtain ⟨len, hlen, afterLen⟩ := body_bind_lift_ok h
  have lenZero := defaultLevelArenaLen ha
  have hzero : len = 0#usize := Result.ok_injective (hlen.symm.trans lenZero)
  subst len
  obtain ⟨fits, hf, afterFits⟩ := body_bind_lift_ok afterLen
  have fitsZero : verified_level_store.fits .Zero 0#usize = Result.ok true := by
    simp [verified_level_store.fits, bind_ok]
  rw [fitsZero] at hf
  cases Result.ok_injective hf
  replace afterFits := (body_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans afterFits
  obtain ⟨found, mid, lookup, afterLookup⟩ := body_bind_ok afterFits
  obtain ⟨hfound, hmid, lookupSource⟩ := defaultLevelInternerGet hi lookup
  subst found
  subst mid
  dsimp only at afterLookup
  obtain ⟨branch, hb, afterBranch⟩ := body_bind_lift_ok afterLookup
  cases Result.ok_injective hb
  dsimp only at afterBranch
  have notMax : (0#usize) ≠ core.num.Usize.MAX := by scalar_tac
  replace afterBranch := (body_dite_neg notMax).symm.trans afterBranch
  obtain ⟨upper, hu, afterUpper⟩ := body_bind_lift_ok afterBranch
  have withinLimit : ¬ (0#usize) > upper := Nat.not_lt_zero _
  replace afterUpper := (body_dite_neg withinLimit).symm.trans afterUpper
  obtain ⟨index, hindex, afterIndex⟩ := body_bind_lift_ok afterUpper
  obtain ⟨a', hpush, afterPush⟩ := body_bind_lift_ok afterIndex
  obtain ⟨i', _, insertRun, tailRun⟩ := body_bind_ok afterPush
  have insertSource := defaultLevelInternerInsert hi hq insertRun
  obtain ⟨endEq, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
  unfold verified_level_store.intern
  simp [lenZero, fitsZero, lookupSource, notMax, hu, hindex, hpush, insertSource, bind_ok]
  exact Result.ok_injective endEq
/-- A legal run of the universe initializer returns the extracted default universe store. -/
theorem universes_default_src {out : term.Universes} {q rest : Cursor pureSignature}
    {closures : PureClosures} {owner : Option InputId}
    (hq : AllReplies (LegalReply closures owner) q)
    (h : (Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default).eval
      Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default.entry q = Result.ok (out, rest)) :
    term.Universes.Insts.CoreDefaultDefault.default = Result.ok out := by
  unfold Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, afterArena⟩ := body_bind_lift_ok h
  obtain ⟨i, hi, afterInterner⟩ := body_bind_lift_ok afterArena
  obtain ⟨⟨idx, u⟩, mid, levelRun, last⟩ := body_bind_ok afterInterner
  unfold Twin.Body.Kernel.term.Universes.level at levelRun
  obtain ⟨v, _, internRun, afterIntern⟩ := body_bind_ok levelRun
  have internSource := defaultLevelIntern ha hi hq internRun
  obtain ⟨levelResult, _⟩ := Leap.Host.PureRun.body_lift_ok afterIntern
  obtain ⟨outResult, _⟩ := Leap.Host.PureRun.body_lift_ok last
  have levelSource : term.Universes.level ⟨a, i⟩ .Zero = Result.ok (idx, u) := by
    unfold term.Universes.level
    rwa [internSource, bind_ok]
  unfold term.Universes.Insts.CoreDefaultDefault.default
  simpa only [ha, hi, levelSource, bind_ok] using outResult

/-- A legal run of the term initializer returns the extracted initial store. -/
theorem terms_new_src {out : term.Terms} {q rest : Cursor pureSignature}
    {closures : PureClosures} {owner : Option InputId}
    (hq : AllReplies (LegalReply closures owner) q)
    (h : let b := Twin.Body.Kernel.term.Terms.new
      b.eval b.entry q = Result.ok (out, rest)) :
    term.Terms.new = Result.ok out := by
  dsimp only at h
  unfold Twin.Body.Kernel.term.Terms.new Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default at h
  obtain ⟨scope, hscope, afterScope⟩ := body_bind_lift_ok h
  obtain ⟨u, mid, universeRun, tailRun⟩ := body_bind_ok afterScope
  have universeSource := universes_default_src hq universeRun
  obtain ⟨tailSource, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default
  simpa only [hscope, universeSource, bind_ok] using tailSource

/-- A legal run of the input initializer returns the extracted initial input. -/
theorem input_new_src {out : parse.Input} {q rest : Cursor pureSignature}
    {threads : NonZeroUsize} {closures : PureClosures} {owner : Option InputId}
    (hq : AllReplies (LegalReply closures owner) q)
    (h : (Twin.Body.Kernel.parse.Input.new threads).eval (Twin.Body.Kernel.parse.Input.new threads).entry q = Result.ok (out, rest)) :
    parse.Input.new threads = Result.ok out := by
  unfold Twin.Body.Kernel.parse.Input.new at h
  obtain ⟨terms, q1, termsRun, afterTerms⟩ := body_bind_ok h
  obtain ⟨environment, q2, environmentRun, tailRun⟩ := body_bind_ok afterTerms
  have termsSource := terms_new_src hq termsRun
  obtain ⟨environmentSource, _⟩ := environmentNewSource environmentRun
  obtain ⟨tailSource, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
  unfold parse.Input.new
  simpa only [termsSource, environmentSource, bind_ok] using tailSource

end Leap.Host.Transfer
