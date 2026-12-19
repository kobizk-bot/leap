module

public import LeapRefinement.Transfer.Twin.EnvIntern
public import LeapRefinement.Transfer.Twin.ParseViews
public import LeapRefinement.Transfer.Twin.ParseViewsLoops
public import LeapRefinement.Transfer.Twin.Synthetic
import Layered.Check.EnvBacking
import Layered.Check.Unwind

/-! Source equations for name resolution in parse views. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun Leap.Refinement.Terms

namespace Leap.Host.Transfer

/-- Name interning preserves the backing read by the name and declaration transfers. -/
abbrev nameBacking (ev : env.Environment) :=
  (ev.names.base, ev.name_keys.base, ev.name_map.flat, ev.name_intern.flat, ev.decls)

/-- The flat bases a name lookup or interning reads. -/
def NameBasesOK (ev : env.Environment) : Prop :=
  FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base ∧
  (∀ fm, ev.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  (∀ fm, ev.name_map.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

private theorem record_new_name_backing {before after : env.Environment} {n found : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str}
    (h : env.Environment.record_new_name before n key display true = ok (found, after)) :
    nameBacking after = nameBacking before := by
  obtain ⟨_, _, _, _, _, rfl, _, hn, _, hk, hm, _⟩ := Layered.Check.record_new_name_frame h
  simp only [nameBacking, hn, hk, hm]

private theorem intern_name_in_backing {before after : env.Environment} {key : env.NameKey}
    {n : U32} {buf buf' : String} (nonroot : key ≠ .Root)
    (h : env.Environment.intern_name_in before key buf true = ok (n, after, buf')) :
    nameBacking after = nameBacking before := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, hn, _, hk, hm, hi, _⟩ := Layered.Check.intern_name_in_frame nonroot h
  simp only [nameBacking, hn, hk, hm, hi]

private theorem str_probe_backing (part : Str) (put : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ (decls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))
      (names : verified_arena.Arena (alloc.sync.Arc Str))
      (nm : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32))
      (keys : verified_arena.Arena env.NameKey) (ni : storage.Map env.NameKey U32)
      (cache : Option (alloc.sync.Arc env.CheckingCache)) (dl nl : env.MapLedger)
      (label : U64) (undo : Usize) (written : Option (alloc.vec.Vec U32))
      (pre : U32) (buffer : String) (track : Bool) (compact : env.CompactNameIntern)
      (code : U32) (filter slot : Usize) (tail : Slice env.NameKey) (out : U32 × env.Environment × String),
      env.Environment.str_name_in_loop part put decls names nm keys ni cache dl nl label undo written
        pre buffer track compact code filter slot tail = ok out →
        track = true → nameBacking out.2.1 = (names.base, keys.base, nm.flat, ni.flat, decls) := by
  partial_induct env.Environment.str_name_in_loop
  intro recur ih decls names nm keys ni cache dl nl label undo written pre buffer track compact code filter slot tail out h trackEq
  subst track
  unwind h
  all_goals first
  | (cases Result.ok_injective h; rfl)
  | (cases Result.ok_injective h; exact record_new_name_backing (by assumption))
  | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl

private theorem num_probe_backing (put : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ (decls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))
      (names : verified_arena.Arena (alloc.sync.Arc Str))
      (nm : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32))
      (keys : verified_arena.Arena env.NameKey) (ni : storage.Map env.NameKey U32)
      (cache : Option (alloc.sync.Arc env.CheckingCache)) (dl nl : env.MapLedger)
      (label : U64) (undo : Usize) (written : Option (alloc.vec.Vec U32))
      (pre : U32) (num : num_bigint.biguint.BigUint) (buffer : String) (track : Bool) (compact : env.CompactNameIntern)
      (code : U32) (filter slot : Usize) (tail : Slice env.NameKey) (out : U32 × env.Environment × String),
      env.Environment.num_name_in_loop put decls names nm keys ni cache dl nl label undo written
        pre num buffer track compact code filter slot tail = ok out →
        track = true → nameBacking out.2.1 = (names.base, keys.base, nm.flat, ni.flat, decls) := by
  partial_induct env.Environment.num_name_in_loop
  intro recur ih decls names nm keys ni cache dl nl label undo written pre num buffer track compact code filter slot tail out h trackEq
  subst track
  unwind h
  all_goals first
  | (cases Result.ok_injective h; rfl)
  | (cases Result.ok_injective h; exact record_new_name_backing (by assumption))
  | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl

theorem str_name_backing {before after : env.Environment} {pre r : U32} {part : Str}
    (h : env.Environment.str_name before pre part = ok (r, after)) :
    nameBacking after = nameBacking before := by
  unfold env.Environment.str_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in at run
  obtain ⟨⟨table, put⟩, _, run⟩ := bind_eq_ok run
  cases table with
  | none =>
    obtain ⟨text, _, run⟩ := bind_eq_ok run
    exact intern_name_in_backing (before := { before with compact_name_intern := put none })
      (key := .Str pre text) (by intro h; cases h) run
  | some compact =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    exact str_probe_backing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run rfl

theorem num_name_backing {before after : env.Environment} {pre r : U32}
    {num : num_bigint.biguint.BigUint} (h : env.Environment.num_name before pre num = ok (r, after)) :
    nameBacking after = nameBacking before := by
  unfold env.Environment.num_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in at run
  obtain ⟨⟨table, put⟩, _, run⟩ := bind_eq_ok run
  cases table with
  | none =>
    exact intern_name_in_backing (before := { before with compact_name_intern := put none })
      (key := .Num pre num) (by intro h; cases h) run
  | some compact =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    exact num_probe_backing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run rfl

/-- Transport the name arenas' and maps' flat-base invariants across a backing frame. -/
theorem nameBacking_reads {before after : env.Environment}
    (frame : nameBacking after = nameBacking before)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord before.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord before.name_keys.base)
    (hintern : ∀ fm, before.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, before.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord after.names.base ∧
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord after.name_keys.base ∧
    (∀ fm, after.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, after.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  have namesEq : after.names.base = before.names.base := congrArg Prod.fst frame
  have keysEq : after.name_keys.base = before.name_keys.base := congrArg (·.2.1) frame
  have mapEq : after.name_map.flat = before.name_map.flat := congrArg (·.2.2.1) frame
  have internEq : after.name_intern.flat = before.name_intern.flat := congrArg (·.2.2.2.1) frame
  exact ⟨namesEq.symm ▸ hnames, keysEq.symm ▸ hkeys, internEq.symm ▸ hintern, mapEq.symm ▸ hmap⟩

/-- Transfer `Environment::name_loop` on legal replies, preserving the backing read by name and declaration transfers. -/
theorem env.Environment.name_loop_src {own : Option InputId} {ev : env.Environment} {text : Str}
    {bytes : Slice U8} {pre : U32} {start index : Usize} {q rest : Cursor pureSignature}
    {out : U32 × env.Environment}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (hintern : ∀ fm, ev.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, ev.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Leap.Host.Twin.Body.Kernel.env.Environment.name_loop text ev bytes pre start index).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.name_loop text ev bytes pre start index).entry q =
      ok (out, rest)) :
    env.Environment.name_loop text ev bytes pre start index = ok out ∧
      nameBacking out.2 = nameBacking ev := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.name_loop.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun _ (a : Str × env.Environment × Slice U8 × U32 × Usize × Usize) q result rest =>
      (∃ front, q = front ++ rest) ∧ (NameBasesOK a.2.1 → AllReplies (LegalReply pureClosures own) q →
        env.Environment.name_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 = ok result ∧
        nameBacking result.2 = nameBacking a.2.1))
    _ ?_ () (text, ev, bytes, pre, start, index) q out rest run).2 ⟨hnames, hkeys, hintern, hmap⟩ legal
  intro _ ⟨text, ev, bytes, pre, start, index⟩ calls ih q out rest run
  have prefixOf := fun c a q r rest run => (ih c a q r rest run).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro backing legal
  rw [env.Environment.name_loop.eq_def]
  dsimp only at run ⊢
  by_cases more : index ≤ bytes.len
  · rw [ite_eq_left more]
    rw [dite_eq_left more] at run
    obtain ⟨part, partAt, run⟩ := bind_lift_ok run
    obtain ⟨⟨next, key, start'⟩, _, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ step
    have later := allReplies_suffix (split ▸ legal)
    have hstep : NameBasesOK next ∧ nameBacking next = nameBacking ev := by
      cases part with
      | inr saved =>
        have result := (MBody.evalWith_lift_ok step).1
        split at partAt
        · cases Result.ok_injective partAt
        · obtain ⟨_, _, partAt⟩ := bind_eq_ok partAt
          split at partAt
          · cases Result.ok_injective partAt
          · cases Result.ok_injective partAt
            cases Result.ok_injective result
            exact ⟨backing, rfl⟩
      | inl complete =>
        cases complete
        obtain ⟨⟨midEv, midKey⟩, _, place, step⟩ := MBody.evalWith_bind_ok step
        have hmid : NameBasesOK midEv ∧ nameBacking midEv = nameBacking ev := by
          by_cases nonempty : index > start
          · rw [dite_eq_left nonempty] at place
            obtain ⟨s, _, place⟩ := bind_lift_ok place
            obtain ⟨⟨key', interned⟩, _, intern, place⟩ := bind_body_ok place
            have source := env.Environment.str_name_src backing.1 backing.2.1 backing.2.2.1 backing.2.2.2 legal intern
            have result := (MBody.evalWith_lift_ok place).1
            cases Result.ok_injective result
            have frame := str_name_backing source
            exact ⟨nameBacking_reads frame backing.1 backing.2.1 backing.2.2.1 backing.2.2.2, frame⟩
          · rw [dite_eq_right nonempty] at place
            have result := (MBody.evalWith_lift_ok place).1
            cases Result.ok_injective result
            exact ⟨backing, rfl⟩
        have result := (MBody.evalWith_lift_ok step).1
        obtain ⟨_, _, result⟩ := bind_eq_ok result
        cases Result.ok_injective result
        exact hmid
    obtain ⟨_, advance, run⟩ := bind_lift_ok run
    obtain ⟨hrec, hback⟩ := (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 hstep.1 later
    refine ⟨?_, hback.trans hstep.2⟩
    refine (bind_ok_of partAt).trans ((bind_ok_of (a := (next, key, start')) ?_).trans ((bind_ok_of advance).trans hrec))
    cases part with
    | inr saved => exact (MBody.evalWith_lift_ok step).1
    | inl complete =>
      cases complete
      obtain ⟨⟨midEv, midKey⟩, _, place, step⟩ := MBody.evalWith_bind_ok step
      refine (bind_ok_of (a := (midEv, midKey)) ?_).trans (MBody.evalWith_lift_ok step).1
      by_cases nonempty : index > start
      · rw [ite_eq_left nonempty]
        rw [dite_eq_left nonempty] at place
        obtain ⟨s, sliceAt, place⟩ := bind_lift_ok place
        obtain ⟨⟨key', interned⟩, _, intern, place⟩ := bind_body_ok place
        have source := env.Environment.str_name_src backing.1 backing.2.1 backing.2.2.1 backing.2.2.2 legal intern
        have result := (MBody.evalWith_lift_ok place).1
        cases Result.ok_injective result
        exact (bind_ok_of sliceAt).trans ((bind_ok_of source).trans rfl)
      · rw [ite_eq_right nonempty]
        rw [dite_eq_right nonempty] at place
        have result := (MBody.evalWith_lift_ok place).1
        cases Result.ok_injective result
        rfl
  · rw [ite_eq_right more]
    rw [dite_eq_right more] at run
    have hret := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective hret
    exact ⟨rfl, rfl⟩

/-- Transfer `Environment::name` on legal replies, preserving the backing read by name and declaration transfers. -/
theorem env.Environment.name_src {own : Option InputId} {ev : env.Environment} {text : Str}
    {q rest : Cursor pureSignature} {out : U32 × env.Environment}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (hintern : ∀ fm, ev.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, ev.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Leap.Host.Twin.Body.Kernel.env.Environment.name ev text).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.name ev text).entry q = ok (out, rest)) :
    env.Environment.name ev text = ok out ∧ nameBacking out.2 = nameBacking ev := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.name.eq_body] at run
  unfold env.Environment.name
  obtain ⟨m, mapAt, run⟩ := body_bind_lift_ok run
  have mapEq : m = ev.name_map.deref := (Result.ok_injective mapAt).symm
  subst m
  obtain ⟨found, _, read, run⟩ := body_bind_ok run
  have source := mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 hmap legal read
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  have legal1 := allReplies_suffix (pre ▸ legal)
  cases found with
  | none =>
    obtain ⟨bytes, hbytes, run⟩ := body_bind_lift_ok run
    obtain ⟨hloop, hback⟩ := env.Environment.name_loop_src hnames hkeys hintern hmap legal1 run
    exact ⟨(bind_ok_of mapAt).trans ((bind_ok_of source).trans ((bind_ok_of hbytes).trans hloop)), hback⟩
  | some found =>
    have hret := (body_lift_ok run).1
    cases Result.ok_injective hret
    exact ⟨(bind_ok_of mapAt).trans ((bind_ok_of source).trans rfl), rfl⟩

/-- A returning display run preserves the backing for name reads and the view maps. -/
theorem parse.views.Input.display_replay {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.display self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.display self n).entry q = ok (r, rest)) :
    parse.views.Input.display self n = ok r ∧
      nameBacking r.2.env = nameBacking self.env ∧ r.2.views = self.views := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.display.eq_body] at h
  let spec (src : parse.Input) (idx : U32) (start : Cursor pureSignature) (out : U32 × parse.Input) :=
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord src.env.names.base →
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord src.env.name_keys.base →
    (∀ fm, src.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    (∀ fm, src.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    AllReplies (LegalReply pureClosures own) start →
    parse.views.Input.display src idx = ok out ∧ nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
  have replay : (∃ used, q = used ++ rest) ∧ spec self n q r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : parse.Input × U32) start out finish =>
        (∃ used, start = used ++ finish) ∧ spec p.1 p.2 start out)
      _ ?_ () (self, n) q r rest h
    intro _ ⟨src, idx⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro namesOK keysOK internOK mapOK legal
    change Kernel.parse.views.Input.display src idx = ok out ∧ nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
    rw [Kernel.parse.views.Input.display.eq_def]
    dsimp only at run
    obtain ⟨firstName, afterCopy, copyRun, run⟩ := bind_body_ok run
    have copyEq := mapGet_U32_EqU32_Blanket_PairU32U32 legal copyRun
    obtain ⟨_, copyPrefix⟩ := body_prefix _ _ copyRun
    have legalCopy := allReplies_suffix (copyPrefix ▸ legal)
    rw [copyEq, bind_ok]
    obtain ⟨fallback, afterFallback, fallbackRun, run⟩ := MBody.evalWith_bind_ok run
    have fallbackEq : core.option.Option.or_else
      parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32
      firstName (src.views.minted, idx) = ok fallback := by
      cases firstName with
      | none =>
        exact parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once_src
          (c := (src.views.minted, idx)) legalCopy (MBody.evalWith_ofBody_ok fallbackRun)
      | some found => exact (MBody.evalWith_lift_ok fallbackRun).1
    obtain ⟨_, fallbackPrefix⟩ := member_prefix consumed _ _ fallbackRun
    have legalFallback := allReplies_suffix (fallbackPrefix ▸ legalCopy)
    rw [fallbackEq, bind_ok]
    cases fallback with
    | some found =>
      have resultEq : ok (found, src) = ok out := (MBody.evalWith_lift_ok run).1
      refine ⟨resultEq, ?_⟩
      cases Result.ok_injective resultEq
      exact ⟨rfl, rfl⟩
    | none =>
      obtain ⟨key, afterKey, keyRun, run⟩ := bind_body_ok run
      have keyEq := env.Environment.name_key_src keysOK legalFallback keyRun
      obtain ⟨_, keyPrefix⟩ := body_prefix _ _ keyRun
      have legalKey := allReplies_suffix (keyPrefix ▸ legalFallback)
      obtain ⟨cloned, cloneEq, run⟩ := bind_lift_ok run
      rw [keyEq, bind_ok, cloneEq, bind_ok]
      cases cloned with
      | Root =>
        have resultEq : ok (idx, src) = ok out := (MBody.evalWith_lift_ok run).1
        refine ⟨resultEq, ?_⟩
        cases Result.ok_injective resultEq
        exact ⟨rfl, rfl⟩
      | Str parent part | Num parent part =>
        obtain ⟨⟨prefix', updated⟩, afterParent, parentRun, run⟩ := bind_call_ok run
        obtain ⟨⟨_, parentPrefix⟩, parentSpec⟩ := ih () (src, parent) afterKey _ afterParent parentRun
        have legalParent := allReplies_suffix (parentPrefix ▸ legalKey)
        obtain ⟨parentEq, frame, views⟩ := parentSpec namesOK keysOK internOK mapOK legalKey
        have parentEq' : parse.views.Input.display src parent = ok (prefix', updated) := parentEq
        change (Std.bind (Kernel.parse.views.Input.display src parent) _ = Result.ok out) ∧
          nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
        rw [parentEq', bind_ok]
        change (if prefix' = parent then _ else _) = Result.ok out ∧ nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
        by_cases unchanged : prefix' = parent
        · rw [dite_eq_left unchanged] at run
          rw [ite_eq_left unchanged]
          have resultEq : ok (idx, updated) = ok out := (MBody.evalWith_lift_ok run).1
          refine ⟨resultEq, ?_⟩
          cases Result.ok_injective resultEq
          exact ⟨frame, views⟩
        · rw [dite_eq_right unchanged] at run
          rw [ite_eq_right unchanged]
          obtain ⟨updatedNames, updatedKeys, updatedIntern, updatedMap⟩ :=
            nameBacking_reads (after := updated.env) (before := src.env) frame namesOK keysOK internOK mapOK
          first
          | obtain ⟨text, derefEq, run⟩ := bind_lift_ok run
            rw [derefEq, bind_ok]
            obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.str_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            rw [nameEq, bind_ok]
            have resultEq : ok (id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact ⟨(str_name_backing nameEq).trans frame, views⟩
          | obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.num_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            rw [nameEq, bind_ok]
            have resultEq : ok (id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact ⟨(num_name_backing nameEq).trans frame, views⟩
  exact replay.2 hnames hkeys hintern hmap hq

/-- A legal display run returns the source's relocated name and updated input. -/
theorem parse.views.Input.display_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.display self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.display self n).entry q = ok (r, rest)) :
    parse.views.Input.display self n = ok r := by
  exact (parse.views.Input.display_replay hnames hkeys hintern hmap hq h).1

/-- Transfer a public display-name call, including the empty-map fast path. -/
theorem parse.views.Input.display_name_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name self n).entry q = ok (r, rest)) :
    parse.views.Input.display_name self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name.eq_body] at h
  unfold Kernel.parse.views.Input.display_name
  obtain ⟨copyLen, copyLenEq, h⟩ := body_bind_lift_ok h
  rw [copyLenEq, bind_ok]
  by_cases copyEmpty : copyLen = 0#usize
  · rw [dite_eq_left copyEmpty] at h
    rw [ite_eq_left copyEmpty]
    obtain ⟨mintLen, mintLenEq, h⟩ := body_bind_lift_ok h
    rw [mintLenEq, bind_ok]
    by_cases mintEmpty : mintLen = 0#usize
    · rw [dite_eq_left mintEmpty] at h
      rw [ite_eq_left mintEmpty]
      exact (body_lift_ok h).1
    · rw [dite_eq_right mintEmpty] at h
      rw [ite_eq_right mintEmpty]
      exact parse.views.Input.display_src hnames hkeys hintern hmap hq h
  · rw [dite_eq_right copyEmpty] at h
    rw [ite_eq_right copyEmpty]
    exact parse.views.Input.display_src hnames hkeys hintern hmap hq h

/-- A returning minted-prefix relocation preserves the backing for name reads and the view maps. -/
theorem parse.views.Input.relocate_minted_prefix_replay {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.relocate_minted_prefix self n = ok r ∧
      nameBacking r.2.env = nameBacking self.env ∧ r.2.views = self.views := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix.eq_body] at h
  let spec (src : parse.Input) (idx : U32) (start : Cursor pureSignature) (out : Option U32 × parse.Input) :=
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord src.env.names.base →
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord src.env.name_keys.base →
    (∀ fm, src.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    (∀ fm, src.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    AllReplies (LegalReply pureClosures own) start →
    parse.views.Input.relocate_minted_prefix src idx = ok out ∧
      nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
  have replay : (∃ used, q = used ++ rest) ∧ spec self n q r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : parse.Input × U32) start out finish =>
        (∃ used, start = used ++ finish) ∧ spec p.1 p.2 start out)
      _ ?_ () (self, n) q r rest h
    intro _ ⟨src, idx⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro namesOK keysOK internOK mapOK legal
    change Kernel.parse.views.Input.relocate_minted_prefix src idx = ok out ∧
      nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
    rw [Kernel.parse.views.Input.relocate_minted_prefix.eq_def]
    dsimp only at run
    obtain ⟨key, afterKey, keyRun, run⟩ := bind_body_ok run
    have keyEq := env.Environment.name_key_src keysOK legal keyRun
    obtain ⟨_, keyPrefix⟩ := body_prefix _ _ keyRun
    have legalKey := allReplies_suffix (keyPrefix ▸ legal)
    obtain ⟨cloned, cloneEq, run⟩ := bind_lift_ok run
    rw [keyEq, bind_ok, cloneEq, bind_ok]
    cases cloned with
    | Root =>
      have resultEq : ok (none, src) = ok out := (MBody.evalWith_lift_ok run).1
      refine ⟨resultEq, ?_⟩
      cases Result.ok_injective resultEq
      exact ⟨rfl, rfl⟩
    | Str parent part | Num parent part =>
      obtain ⟨localName, afterLocal, localRun, run⟩ := bind_body_ok run
      have localEq := mapGet_U32_EqU32_Blanket_PairU32U32 legalKey localRun
      obtain ⟨_, localPrefix⟩ := body_prefix _ _ localRun
      have legalLocal := allReplies_suffix (localPrefix ▸ legalKey)
      change (Std.bind (storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
        PairU32U32.Insts.Leap_kernelStoragePageRecord src.views.local parent) _ = ok out) ∧
        nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
      rw [localEq, bind_ok]
      obtain ⟨candidate, afterCandidate, candidateRun, run⟩ := MBody.evalWith_bind_ok run
      first
      | let choose (localName : Option U32) : Result (Unit ⊕ (Option U32 × parse.Input)) :=
          match localName with
          | none => ok (.inl ())
          | some copy => do
            let current ← parse.views.Input.is_current_view_copy src copy
            if current then do
              let text ← lift (alloc.sync.Arc.deref part)
              let (id, updated) ← env.Environment.str_name src.env copy text
              ok (.inr (some id, { src with env := updated }))
            else ok (.inl ())
      | let choose (localName : Option U32) : Result (Unit ⊕ (Option U32 × parse.Input)) :=
          match localName with
          | none => ok (.inl ())
          | some copy => do
            let current ← parse.views.Input.is_current_view_copy src copy
            if current then do
              let (id, updated) ← env.Environment.num_name src.env copy part
              ok (.inr (some id, { src with env := updated }))
            else ok (.inl ())
      have candidateSpec : choose localName = ok candidate ∧
          ∀ found, candidate = .inr found → nameBacking found.2.env = nameBacking src.env ∧ found.2.views = src.views := by
        cases localName with
        | none =>
          have noneEq : ok (Sum.inl ()) = ok candidate := (MBody.evalWith_lift_ok candidateRun).1
          refine ⟨noneEq, ?_⟩
          cases Result.ok_injective noneEq
          intro found impossible
          cases impossible
        | some copy =>
          obtain ⟨current, afterCurrent, currentRun, candidateRun⟩ := bind_body_ok candidateRun
          have currentEq := parse.views.Input.is_current_view_copy_src legalLocal currentRun
          obtain ⟨_, currentPrefix⟩ := body_prefix _ _ currentRun
          have legalCurrent := allReplies_suffix (currentPrefix ▸ legalLocal)
          change (Std.bind (Kernel.parse.views.Input.is_current_view_copy src copy) _ = ok candidate) ∧ _
          rw [currentEq, bind_ok]
          by_cases here : current = true
          · rw [dite_eq_left here] at candidateRun
            rw [ite_eq_left here]
            first
            | obtain ⟨text, derefEq, candidateRun⟩ := bind_lift_ok candidateRun
              rw [derefEq, bind_ok]
              obtain ⟨⟨id, env'⟩, _, nameRun, candidateRun⟩ := bind_body_ok candidateRun
              have nameEq := env.Environment.str_name_src namesOK keysOK internOK mapOK legalCurrent nameRun
              rw [nameEq, bind_ok]
              refine ⟨(MBody.evalWith_lift_ok candidateRun).1, ?_⟩
              have resultEq : Sum.inr (some id, { src with env := env' }) = candidate :=
                Result.ok_injective (MBody.evalWith_lift_ok candidateRun).1
              intro found foundEq
              cases Sum.inr.inj (resultEq.trans foundEq)
              exact ⟨str_name_backing nameEq, rfl⟩
            | obtain ⟨⟨id, env'⟩, _, nameRun, candidateRun⟩ := bind_body_ok candidateRun
              have nameEq := env.Environment.num_name_src namesOK keysOK internOK mapOK legalCurrent nameRun
              rw [nameEq, bind_ok]
              refine ⟨(MBody.evalWith_lift_ok candidateRun).1, ?_⟩
              have resultEq : Sum.inr (some id, { src with env := env' }) = candidate :=
                Result.ok_injective (MBody.evalWith_lift_ok candidateRun).1
              intro found foundEq
              cases Sum.inr.inj (resultEq.trans foundEq)
              exact ⟨num_name_backing nameEq, rfl⟩
          · rw [dite_eq_right here] at candidateRun
            rw [ite_eq_right here]
            have noEq : ok (Sum.inl ()) = ok candidate := (MBody.evalWith_lift_ok candidateRun).1
            refine ⟨noEq, ?_⟩
            cases Result.ok_injective noEq
            intro found impossible
            cases impossible
      obtain ⟨_, candidatePrefix⟩ := member_prefix consumed _ _ candidateRun
      have legalCandidate := allReplies_suffix (candidatePrefix ▸ legalLocal)
      change (Std.bind (choose localName) _ = ok out) ∧
        nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
      rw [candidateSpec.1, bind_ok]
      cases candidate with
      | inr found =>
        have resultEq : ok found = ok out := (MBody.evalWith_lift_ok run).1
        refine ⟨resultEq, ?_⟩
        cases Result.ok_injective resultEq
        exact candidateSpec.2 _ rfl
      | inl ignored =>
        obtain ⟨⟨resolved, updated⟩, afterParent, parentRun, run⟩ := bind_call_ok run
        obtain ⟨⟨_, parentPrefix⟩, parentSpec⟩ := ih () (src, parent) afterCandidate _ afterParent parentRun
        have legalParent := allReplies_suffix (parentPrefix ▸ legalCandidate)
        obtain ⟨parentEq, frame, viewsEq⟩ := parentSpec namesOK keysOK internOK mapOK legalCandidate
        have parentEq' : parse.views.Input.relocate_minted_prefix src parent = ok (resolved, updated) := parentEq
        change (Std.bind (Kernel.parse.views.Input.relocate_minted_prefix src parent) _ = ok out) ∧
          nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
        rw [parentEq', bind_ok]
        cases resolved with
        | none =>
          have resultEq : ok (none, updated) = ok out := (MBody.evalWith_lift_ok run).1
          refine ⟨resultEq, ?_⟩
          cases Result.ok_injective resultEq
          exact ⟨frame, viewsEq⟩
        | some copy =>
          obtain ⟨updatedNames, updatedKeys, updatedIntern, updatedMap⟩ :=
            nameBacking_reads (after := updated.env) (before := src.env) frame namesOK keysOK internOK mapOK
          first
          | obtain ⟨text, derefEq, run⟩ := bind_lift_ok run
            change (Std.bind (lift (alloc.sync.Arc.deref part)) _ = ok out) ∧ _
            rw [derefEq, bind_ok]
            obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.str_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            rw [nameEq, bind_ok]
            have resultEq : ok (some id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact ⟨(str_name_backing nameEq).trans frame, viewsEq⟩
          | obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.num_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            change (Std.bind (Kernel.env.Environment.num_name updated.env copy part) _ = ok out) ∧ _
            rw [nameEq, bind_ok]
            have resultEq : ok (some id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact ⟨(num_name_backing nameEq).trans frame, viewsEq⟩
  exact replay.2 hnames hkeys hintern hmap hq

/-- Replay the source name relocation through the local minted-name map. -/
theorem parse.views.Input.relocate_minted_prefix_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.relocate_minted_prefix self n = ok r := by
  exact (parse.views.Input.relocate_minted_prefix_replay hnames hkeys hintern hmap hq h).1

private theorem minted_prefix_replay {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.minted_prefix self n = ok r ∧
      nameBacking r.2.env = nameBacking self.env ∧ r.2.views = self.views := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix.eq_body] at h
  unfold Kernel.parse.views.Input.minted_prefix
  obtain ⟨size, sizeEq, h⟩ := body_bind_lift_ok h
  rw [sizeEq, bind_ok]
  by_cases empty : size = 0#usize
  · rw [dite_eq_left empty] at h
    rw [ite_eq_left empty]
    have resultEq : ok (none, self) = ok r := (body_lift_ok h).1
    refine ⟨resultEq, ?_⟩
    cases Result.ok_injective resultEq
    exact ⟨rfl, rfl⟩
  · rw [dite_eq_right empty] at h
    rw [ite_eq_right empty]
    exact parse.views.Input.relocate_minted_prefix_replay hnames hkeys hintern hmap hq h

/-- Transfer a minted-prefix lookup with its environment writeback. -/
theorem parse.views.Input.minted_prefix_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.minted_prefix self n = ok r := by
  exact (minted_prefix_replay hnames hkeys hintern hmap hq h).1

/-- Each iteration of the fresh-name search preserves the name backing and the view maps. -/
theorem parse.views.Input.view_declaration_name_loop_replay {self : parse.Input} {marker k : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : parse.Input × U32}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).entry q = ok (r, rest)) :
    parse.views.Input.view_declaration_name_loop self marker k = ok r ∧
      nameBacking r.1.env = nameBacking self.env ∧ r.1.views = self.views := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop.eq_body] at h
  let spec (src : parse.Input) (marker k : U32) (start : Cursor pureSignature) (out : parse.Input × U32) :=
    (∀ fm, src.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord src.env.names.base →
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord src.env.name_keys.base →
    (∀ fm, src.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    (∀ fm, src.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    AllReplies (LegalReply pureClosures own) start →
    parse.views.Input.view_declaration_name_loop src marker k = ok out ∧
      nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
  have replay : (∃ used, q = used ++ rest) ∧ spec self marker k q r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : parse.Input × U32 × U32) start out finish =>
        (∃ used, start = used ++ finish) ∧ spec p.1 p.2.1 p.2.2 start out)
      _ ?_ () (self, marker, k) q r rest h
    intro _ ⟨src, mark, idx⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro declsOK namesOK keysOK internOK mapOK legal
    change Kernel.parse.views.Input.view_declaration_name_loop src mark idx = ok out ∧
      nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
    rw [Kernel.parse.views.Input.view_declaration_name_loop.eq_def]
    dsimp only at run
    obtain ⟨number, numberEq, run⟩ := bind_lift_ok run
    obtain ⟨⟨copy, env'⟩, afterName, nameRun, run⟩ := bind_body_ok run
    have nameEq := env.Environment.num_name_src namesOK keysOK internOK mapOK legal nameRun
    have envFrame := num_name_backing nameEq
    obtain ⟨names', keys', intern', map'⟩ := nameBacking_reads envFrame namesOK keysOK internOK mapOK
    have declsEq : env'.decls = src.env.decls := congrArg (·.2.2.2.2) envFrame
    have decls' : ∀ fm, env'.decls.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      declsEq.symm ▸ declsOK
    obtain ⟨_, namePrefix⟩ := body_prefix _ _ nameRun
    have legalName := allReplies_suffix (namePrefix ▸ legal)
    obtain ⟨taken, afterTaken, takenRun, run⟩ := bind_body_ok run
    have takenEq := env.Environment.taken_src decls' keys' legalName takenRun
    obtain ⟨_, takenPrefix⟩ := body_prefix _ _ takenRun
    have legalTaken := allReplies_suffix (takenPrefix ▸ legalName)
    rw [numberEq, bind_ok, nameEq, bind_ok]
    change (Std.bind (Kernel.env.Environment.taken env' copy) _ = ok out) ∧
      nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
    rw [takenEq, bind_ok]
    obtain ⟨step, mid, stepRun, run⟩ := MBody.evalWith_bind_ok run
    let choose : Result (parse.views.ModuleViews ⊕ (parse.Input × U32)) :=
      if taken then ok (Sum.inl src.views)
      else do
        let reserved ← storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          PairU32U32.Insts.Leap_kernelStoragePageRecord src.views.minted copy
        if reserved then ok (Sum.inl src.views)
        else ok (Sum.inr ({ src with env := env' }, copy))
    have stepSpec : choose = ok step ∧
        (step = .inl src.views ∨ step = .inr ({ src with env := env' }, copy)) := by
      unfold choose
      by_cases existsAlready : taken = true
      · rw [dite_eq_left existsAlready] at stepRun
        rw [ite_eq_left existsAlready]
        have eq : ok (Sum.inl src.views) = ok step := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨eq, .inl (Result.ok_injective eq).symm⟩
      · rw [dite_eq_right existsAlready] at stepRun
        rw [ite_eq_right existsAlready]
        obtain ⟨reserved, _, reservedRun, stepRun⟩ := bind_body_ok stepRun
        have reservedEq := mapContainsKey_U32_EqU32_Blanket_PairU32U32 legalTaken reservedRun
        rw [reservedEq, bind_ok]
        cases reserved with
        | false =>
          have eq : ok (Sum.inr ({ src with env := env' }, copy)) = ok step := (MBody.evalWith_lift_ok stepRun).1
          exact ⟨eq, .inr (Result.ok_injective eq).symm⟩
        | true =>
          have eq : ok (Sum.inl src.views) = ok step := (MBody.evalWith_lift_ok stepRun).1
          exact ⟨eq, .inl (Result.ok_injective eq).symm⟩
    obtain ⟨_, stepPrefix⟩ := member_prefix consumed _ _ stepRun
    have legalStep := allReplies_suffix (stepPrefix ▸ legalTaken)
    change (Std.bind choose _ = ok out) ∧ nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
    rw [stepSpec.1, bind_ok]
    rcases stepSpec.2 with stepEq | stepEq <;> rw [stepEq] at run ⊢
    · obtain ⟨next, nextEq, run⟩ := bind_lift_ok run
      change (Std.bind (lift (idx.wrapping_add 1#u32)) _ = ok out) ∧ _
      rw [nextEq, bind_ok]
      obtain ⟨eq, frame, views⟩ := (ih () ({ src with env := env' }, mark, next) mid out finish
        (MBody.evalWith_call_ok run)).2 decls' names' keys' intern' map' legalStep
      exact ⟨eq, frame.trans envFrame, views⟩
    · have eq : ok ({ src with env := env' }, copy) = ok out := (MBody.evalWith_lift_ok run).1
      refine ⟨eq, ?_⟩
      cases Result.ok_injective eq
      exact ⟨envFrame, rfl⟩
  exact replay.2 hdecls hnames hkeys hintern hmap hq

/-- Replay the fresh-copy search, including the interned candidates it leaves in the environment. -/
theorem parse.views.Input.view_declaration_name_loop_src {self : parse.Input} {marker k : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : parse.Input × U32}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).entry q = ok (r, rest)) :
    parse.views.Input.view_declaration_name_loop self marker k = ok r := by
  exact (parse.views.Input.view_declaration_name_loop_replay hdecls hnames hkeys hintern hmap hq h).1

private noncomputable abbrev insertViewName :=
  storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord

private noncomputable def writeViewNameSource {α : Type} (src : parse.Input) (original copy : U32)
    (pack : parse.Input → α) : Result α := do
  let minted ← insertViewName src.views.minted copy original
  let localMap ← insertViewName src.views.local original copy
  let next ← lift (src.views.generation.checked_add 1#u64)
  let generation ← core.option.Option.expect next (toStr "view generation overflow")
  let refreshed ← Kernel.parse.views.Input.refresh_context
    { src with views := { src.views with «local» := localMap, minted := minted, generation := generation } } false
  ok (pack refreshed)

private noncomputable def writeViewNameBody {α : Type} (src : parse.Input) (original copy : U32)
    (pack : parse.Input → α) : Body pureSignature α :=
  (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32
    src.views.minted copy original).bind fun minted =>
  (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32
    src.views.local original copy).bind fun localMap =>
  (Body.lift (lift (src.views.generation.checked_add 1#u64))).bind fun next =>
  (Body.lift (core.option.Option.expect next (toStr "view generation overflow"))).bind fun generation =>
  (Leap.Host.Twin.Body.Kernel.parse.views.Input.refresh_context
    { src with views := { src.views with «local» := localMap, minted := minted, generation := generation } } false).bind
    fun refreshed => Body.lift (ok (pack refreshed))

private theorem refresh_context_env_views {self out : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context self force = ok out) :
    out.env = self.env ∧ out.views = self.views := by
  unfold parse.views.Input.refresh_context at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  · iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
    · iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem writeViewName_replay {α : Type} {src : parse.Input} {original copy : U32}
    {pack : parse.Input → α} {own : Option InputId} {q rest : Cursor pureSignature} {r : α}
    (hdecls : ∀ fm, src.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, src.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : FlatBaseOK GetKind.VecU64.kind.record src.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (writeViewNameBody src original copy pack).eval (writeViewNameBody src original copy pack).entry q =
      ok (r, rest)) :
    writeViewNameSource src original copy pack = ok r ∧
      ∃ input, pack input = r ∧ input.env = src.env ∧
        input.views.closures = src.views.closures ∧ input.views.current = src.views.current := by
  unfold writeViewNameBody at h
  unfold writeViewNameSource insertViewName
  obtain ⟨minted, afterMint, mintRun, h⟩ := body_bind_ok h
  have mintEq := mapInsert_U32_EqU32_CloneU32_PairU32U32 hq mintRun
  obtain ⟨_, mintPrefix⟩ := body_prefix _ _ mintRun
  have legalMint := allReplies_suffix (mintPrefix ▸ hq)
  obtain ⟨localMap, afterLocal, localRun, h⟩ := body_bind_ok h
  have localEq := mapInsert_U32_EqU32_CloneU32_PairU32U32 legalMint localRun
  obtain ⟨_, localPrefix⟩ := body_prefix _ _ localRun
  have legalLocal := allReplies_suffix (localPrefix ▸ legalMint)
  obtain ⟨next, nextEq, h⟩ := body_bind_lift_ok h
  obtain ⟨generation, generationEq, h⟩ := body_bind_lift_ok h
  obtain ⟨refreshed, _, refreshRun, h⟩ := body_bind_ok h
  let changed := { src with views := { src.views with «local» := localMap, minted := minted, generation := generation } }
  have refreshEq : parse.views.Input.refresh_context changed false = ok refreshed := by
    refine parse.views.Input.refresh_context_src ?_ ?_ (fun _ _ => hclosure) legalLocal refreshRun
    · intro map hm fm hf
      unfold env.Environment.impl.name_map at hm
      cases Result.ok_injective hm
      exact hmap fm hf
    · intro map hm fm hf
      unfold env.Environment.impl.decls at hm
      cases Result.ok_injective hm
      exact hdecls fm hf
  rw [mintEq, bind_ok, localEq, bind_ok, nextEq, bind_ok, generationEq, bind_ok, refreshEq, bind_ok]
  have resultEq : ok (pack refreshed) = ok r := (body_lift_ok h).1
  obtain ⟨hEnvRef, hViewsRef⟩ := refresh_context_env_views refreshEq
  exact ⟨resultEq, refreshed, Result.ok_injective resultEq, hEnvRef,
    congrArg (·.closures) hViewsRef, congrArg (·.current) hViewsRef⟩

private abbrev DeclarationCandidate := (parse.Input × Option U32) ⊕ (U32 × parse.Input)

private noncomputable def declarationCandidateSource (input : parse.Input) (n : U32)
    (relocated : Option U32) : Result DeclarationCandidate :=
  match relocated with
  | none => ok (.inl (input, none))
  | some copy => do
    let used ← env.Environment.taken input.env copy
    let route : parse.views.ModuleViews ⊕ (U32 × parse.Input) ←
      if used then ok (.inl input.views)
      else do
        let reserved ← storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          PairU32U32.Insts.Leap_kernelStoragePageRecord input.views.minted copy
        if reserved then ok (.inl input.views)
        else writeViewNameSource input n copy (fun refreshed => .inr (copy, refreshed))
    match route with
    | .inl views => ok (.inl ({ input with views := views }, relocated))
    | .inr found => ok (.inr found)

private noncomputable def declarationCandidateBody (input : parse.Input) (n : U32)
    (relocated : Option U32) : Body pureSignature DeclarationCandidate :=
  match relocated with
  | none => Body.lift (ok (.inl (input, none)))
  | some copy =>
    (Leap.Host.Twin.Body.Kernel.env.Environment.taken input.env copy).bind fun used =>
      (if _ : used = true then Body.lift (ok (Sum.inl input.views))
      else
        (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_EqU32_Blanket_PairU32U32
          input.views.minted copy).bind fun reserved =>
          if _ : reserved = true then Body.lift (ok (Sum.inl input.views))
          else writeViewNameBody input n copy (fun refreshed => Sum.inr (copy, refreshed))).bind fun route =>
        Body.lift (match route with
          | .inl views => ok (Sum.inl ({ input with views := views }, some copy))
          | .inr found => ok (Sum.inr found))

private theorem declarationCandidate_replay {input : parse.Input} {n : U32} {relocated : Option U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {candidate : DeclarationCandidate}
    (inputDecls : ∀ fm, input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (inputKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (inputMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (inputClosure : FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (legalExact : AllReplies (LegalReply pureClosures own) q)
    (candidateRun : (declarationCandidateBody input n relocated).eval
      (declarationCandidateBody input n relocated).entry q = ok (candidate, rest)) :
    declarationCandidateSource input n relocated = ok candidate ∧
      (∀ pending, candidate = .inl pending → pending.1 = input) ∧
      (∀ found, candidate = .inr found →
        found.2.env = input.env ∧ found.2.views.closures = input.views.closures ∧
          found.2.views.current = input.views.current) := by
  unfold declarationCandidateSource declarationCandidateBody at *
  cases relocated with
  | none =>
    have eq : ok (Sum.inl (input, none)) = ok candidate := (body_lift_ok candidateRun).1
    refine ⟨eq, ?_, ?_⟩
    · intro pending pendingEq
      cases Sum.inl.inj ((Result.ok_injective eq).trans pendingEq)
      rfl
    · intro _ impossible
      exact nomatch (Result.ok_injective eq).trans impossible
  | some copy =>
    obtain ⟨used, afterUsed, usedRun, candidateRun⟩ := body_bind_ok candidateRun
    have usedEq := env.Environment.taken_src (n := copy) inputDecls inputKeys legalExact usedRun
    obtain ⟨_, usedPrefix⟩ := body_prefix _ _ usedRun
    have legalUsed := allReplies_suffix (usedPrefix ▸ legalExact)
    change (Std.bind (Kernel.env.Environment.taken input.env copy) _ = ok candidate) ∧ _
    rw [usedEq, bind_ok]
    obtain ⟨route, afterRoute, routeRun, candidateRun⟩ := body_bind_ok candidateRun
    have routeSpec : (if used then ok (Sum.inl input.views) else do
        let reserved ← storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          PairU32U32.Insts.Leap_kernelStoragePageRecord input.views.minted copy
        if reserved then ok (Sum.inl input.views)
        else writeViewNameSource input n copy (fun refreshed => Sum.inr (copy, refreshed))) = ok route ∧
        (∀ views, route = .inl views → views = input.views) ∧
        (∀ found, route = .inr found →
          found.2.env = input.env ∧ found.2.views.closures = input.views.closures ∧
            found.2.views.current = input.views.current) := by
      by_cases occupied : used = true
      · rw [dite_eq_left occupied] at routeRun
        rw [ite_eq_left occupied]
        have eq : ok (Sum.inl input.views) = ok route := (body_lift_ok routeRun).1
        exact ⟨eq, fun _ h => (Sum.inl.inj ((Result.ok_injective eq).trans h)).symm,
          fun _ h => nomatch (Result.ok_injective eq).trans h⟩
      · rw [dite_eq_right occupied] at routeRun
        rw [ite_eq_right occupied]
        obtain ⟨reserved, afterReserved, reservedRun, routeRun⟩ := body_bind_ok routeRun
        have reservedEq := mapContainsKey_U32_EqU32_Blanket_PairU32U32 legalUsed reservedRun
        obtain ⟨_, reservedPrefix⟩ := body_prefix _ _ reservedRun
        have legalReserved := allReplies_suffix (reservedPrefix ▸ legalUsed)
        rw [reservedEq, bind_ok]
        by_cases present : reserved = true
        · rw [dite_eq_left present] at routeRun
          rw [ite_eq_left present]
          have eq : ok (Sum.inl input.views) = ok route := (body_lift_ok routeRun).1
          exact ⟨eq, fun _ h => (Sum.inl.inj ((Result.ok_injective eq).trans h)).symm,
            fun _ h => nomatch (Result.ok_injective eq).trans h⟩
        · rw [dite_eq_right present] at routeRun
          rw [ite_eq_right present]
          let pack (out : parse.Input) : parse.views.ModuleViews ⊕ (U32 × parse.Input) := .inr (copy, out)
          obtain ⟨writeEq, refreshed, resultEq, hEnv, hClos, hCur⟩ := writeViewName_replay
            (src := input) (original := n) (copy := copy) (pack := pack)
            (q := afterReserved) (rest := afterRoute) (r := route)
            inputDecls inputMap inputClosure legalReserved routeRun
          refine ⟨writeEq, ?_, ?_⟩
          · intro views impossible
            have bad : Sum.inr (copy, refreshed) = Sum.inl views := resultEq.trans impossible
            cases bad
          · intro found hfound
            have hEq := Sum.inr.inj (resultEq.trans hfound)
            cases hEq
            exact ⟨hEnv, hClos, hCur⟩
    rw [routeSpec.1, bind_ok]
    cases route with
    | inl views =>
      have eq : ok (Sum.inl ({ input with views := views }, some copy)) = ok candidate :=
        (body_lift_ok candidateRun).1
      refine ⟨eq, ?_, ?_⟩
      · intro pending pendingEq
        cases Sum.inl.inj ((Result.ok_injective eq).trans pendingEq)
        rw [routeSpec.2.1 _ rfl]
      · intro _ impossible
        exact nomatch (Result.ok_injective eq).trans impossible
    | inr out =>
      have eq : ok (Sum.inr out) = ok candidate := (body_lift_ok candidateRun).1
      refine ⟨eq, (fun _ impossible => nomatch (Result.ok_injective eq).trans impossible), ?_⟩
      intro found hfound
      have hEq : out = found := Sum.inr.inj ((Result.ok_injective eq).trans hfound)
      subst hEq
      exact routeSpec.2.2 _ rfl

/-- Transfer a view declaration name, preserving the name backing and view closure/current fields. -/
theorem parse.views.Input.view_declaration_name_replay {self : parse.Input} {n : U32}
    {protect : Bool} {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, self.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name self n protect).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name self n protect).entry q = ok (r, rest)) :
    parse.views.Input.view_declaration_name self n protect = ok r ∧
      nameBacking r.2.env = nameBacking self.env ∧
      r.2.views.closures = self.views.closures ∧
      r.2.views.current = self.views.current := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name.eq_body] at h
  unfold Kernel.parse.views.Input.view_declaration_name
  dsimp only
  by_cases noView : core.option.Option.is_none self.views.current = true
  · rw [dite_eq_left noView] at h
    rw [ite_eq_left noView]
    have ret := (body_lift_ok h).1
    cases Result.ok_injective ret
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [dite_eq_right noView] at h
    rw [ite_eq_right noView]
    have hclosure : FlatBaseOK GetKind.VecU64.kind.record self.views.closures := by
      cases hcur : self.views.current with
      | none => simp [core.option.Option.is_none, hcur] at noView
      | some current => exact hclosure current hcur
    obtain ⟨localName, afterLocal, localRun, h⟩ := body_bind_ok h
    have localEq := mapGet_U32_EqU32_Blanket_PairU32U32 hq localRun
    obtain ⟨_, localPrefix⟩ := body_prefix _ _ localRun
    have legalLocal := allReplies_suffix (localPrefix ▸ hq)
    rw [localEq, bind_ok]
    cases localName with
    | some copy =>
      have ret := (body_lift_ok h).1
      cases Result.ok_injective ret
      exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨taken, afterTaken, takenRun, h⟩ := body_bind_ok h
      have takenEq := env.Environment.taken_src hdecls hkeys legalLocal takenRun
      obtain ⟨_, takenPrefix⟩ := body_prefix _ _ takenRun
      have legalTaken := allReplies_suffix (takenPrefix ▸ legalLocal)
      obtain ⟨visible, afterVisible, visibleRun, h⟩ := body_bind_ok h
      have visibleEq : (if taken then do
          let b ← parse.views.ModuleViews.visible self.views n
          if b then ok (Sum.inr (n, self)) else ok (Sum.inl ())
        else ok (Sum.inl ())) = ok visible := by
        by_cases present : taken = true
        · rw [dite_eq_left present] at visibleRun
          rw [ite_eq_left present]
          obtain ⟨b, _, seenRun, visibleRun⟩ := body_bind_ok visibleRun
          have seenEq := parse.views.ModuleViews.visible_src (fun _ _ => hclosure) legalTaken seenRun
          rw [seenEq, bind_ok]
          exact (body_lift_ok visibleRun).1
        · rw [dite_eq_right present] at visibleRun
          rw [ite_eq_right present]
          exact (body_lift_ok visibleRun).1
      obtain ⟨_, visiblePrefix⟩ := body_prefix _ _ visibleRun
      have legalVisible := allReplies_suffix (visiblePrefix ▸ legalTaken)
      rw [takenEq, bind_ok, visibleEq, bind_ok]
      cases visible with
      | inr out =>
        have ret := (body_lift_ok h).1
        have hEq : out = r := Result.ok_injective ret
        subst hEq
        have hOut : out.2 = self := by
          by_cases present : taken = true
          · rw [ite_eq_left present] at visibleEq
            obtain ⟨b, _, visibleEq⟩ := bind_eq_ok visibleEq
            by_cases hb : b = true
            · rw [ite_eq_left hb] at visibleEq
              cases Sum.inr.inj (Result.ok_injective visibleEq); rfl
            · rw [ite_eq_right hb] at visibleEq
              cases Result.ok_injective visibleEq
          · rw [ite_eq_right present] at visibleEq
            cases Result.ok_injective visibleEq
        exact ⟨ret, by rw [hOut], by rw [hOut], by rw [hOut]⟩
      | inl ignored =>
        obtain ⟨hasCopy, afterCopy, copyRun, h⟩ := body_bind_ok h
        have copyEq := parse.views.has_copy_component_src hkeys legalVisible copyRun
        obtain ⟨_, copyPrefix⟩ := body_prefix _ _ copyRun
        have legalCopy := allReplies_suffix (copyPrefix ▸ legalVisible)
        obtain ⟨⟨input, relocated⟩, afterReloc, relocRun, h⟩ := body_bind_ok h
        let relocate : Result (parse.Input × Option U32) :=
          if hasCopy then ok (self, none)
          else do
            let (o, updated) ← parse.views.Input.minted_prefix self n
            ok (updated, o)
        have relocSpec : relocate = ok (input, relocated) ∧ nameBacking input.env = nameBacking self.env ∧
            input.views = self.views := by
          unfold relocate
          by_cases copy : hasCopy = true
          · rw [dite_eq_left copy] at relocRun
            rw [ite_eq_left copy]
            have ret : ok (self, none) = ok (input, relocated) := (body_lift_ok relocRun).1
            refine ⟨ret, ?_⟩
            cases Result.ok_injective ret
            exact ⟨rfl, rfl⟩
          · rw [dite_eq_right copy] at relocRun
            rw [ite_eq_right copy]
            obtain ⟨⟨o, updated⟩, _, prefixRun, relocRun⟩ := body_bind_ok relocRun
            obtain ⟨prefixEq, frame, views⟩ :=
              minted_prefix_replay hnames hkeys hintern hmap legalCopy prefixRun
            rw [prefixEq, bind_ok]
            have ret : ok (updated, o) = ok (input, relocated) := (body_lift_ok relocRun).1
            refine ⟨ret, ?_⟩
            cases Result.ok_injective ret
            exact ⟨frame, views⟩
        obtain ⟨_, relocPrefix⟩ := body_prefix _ _ relocRun
        have legalReloc := allReplies_suffix (relocPrefix ▸ legalCopy)
        obtain ⟨inputNames, inputKeys, inputIntern, inputMap⟩ :=
          nameBacking_reads relocSpec.2.1 hnames hkeys hintern hmap
        have inputDeclEq : input.env.decls = self.env.decls := congrArg (·.2.2.2.2) relocSpec.2.1
        have inputDecls : ∀ fm, input.env.decls.flat = some fm →
            FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
          inputDeclEq.symm ▸ hdecls
        have inputClosure : FlatBaseOK GetKind.VecU64.kind.record input.views.closures := by
          rw [relocSpec.2.2]
          exact hclosure
        rw [copyEq, bind_ok]
        change Std.bind relocate _ = ok r ∧ _
        rw [relocSpec.1, bind_ok]
        obtain ⟨⟨input', exactName⟩, afterExact, exactRun, h⟩ := body_bind_ok h
        let chooseExact : Result (parse.Input × Bool) :=
          if core.option.Option.is_none relocated then do
            let b ← env.Environment.taken input.env n
            if b then ok (input, false)
            else
              let protectedName ← if protect then synthetic.is_protected input.env n else ok false
              ok (input, !protectedName)
          else ok (input, false)
        have exactSpec : chooseExact = ok (input', exactName) ∧ input' = input := by
          unfold chooseExact
          by_cases absent : core.option.Option.is_none relocated = true
          · rw [dite_eq_left absent] at exactRun
            rw [ite_eq_left absent]
            obtain ⟨b, afterB, bRun, exactRun⟩ := body_bind_ok exactRun
            have bEq := env.Environment.taken_src inputDecls inputKeys legalReloc bRun
            obtain ⟨_, bPrefix⟩ := body_prefix _ _ bRun
            have legalB := allReplies_suffix (bPrefix ▸ legalReloc)
            rw [bEq, bind_ok]
            by_cases present : b = true
            · rw [dite_eq_left present] at exactRun
              rw [ite_eq_left present]
              have eq : ok (input, false) = ok (input', exactName) := (body_lift_ok exactRun).1
              exact ⟨eq, (Prod.mk.inj (Result.ok_injective eq)).1.symm⟩
            · rw [dite_eq_right present] at exactRun
              rw [ite_eq_right present]
              obtain ⟨isProtected, _, protectRun, exactRun⟩ := body_bind_ok exactRun
              have protectEq : (if protect then synthetic.is_protected input.env n else ok false) =
                  ok isProtected := by
                by_cases requested : protect = true
                · rw [dite_eq_left requested] at protectRun
                  rw [ite_eq_left requested]
                  exact synthetic.is_protected_src inputNames legalB protectRun
                · rw [dite_eq_right requested] at protectRun
                  rw [ite_eq_right requested]
                  exact (body_lift_ok protectRun).1
              rw [protectEq, bind_ok]
              have eq : ok (input, !isProtected) = ok (input', exactName) := (body_lift_ok exactRun).1
              exact ⟨eq, (Prod.mk.inj (Result.ok_injective eq)).1.symm⟩
          · rw [dite_eq_right absent] at exactRun
            rw [ite_eq_right absent]
            have eq : ok (input, false) = ok (input', exactName) := (body_lift_ok exactRun).1
            exact ⟨eq, (Prod.mk.inj (Result.ok_injective eq)).1.symm⟩
        obtain ⟨_, exactPrefix⟩ := body_prefix _ _ exactRun
        have legalExact := allReplies_suffix (exactPrefix ▸ legalReloc)
        change Std.bind chooseExact _ = ok r ∧ _
        rw [exactSpec.1, bind_ok]
        have sameInput := exactSpec.2
        subst input'
        change (if exactName then ok (n, input) else _) = ok r ∧ _
        by_cases directName : exactName = true
        · rw [dite_eq_left directName] at h
          rw [ite_eq_left directName]
          have ret := (body_lift_ok h).1
          cases Result.ok_injective ret
          exact ⟨rfl, relocSpec.2.1, congrArg (·.closures) relocSpec.2.2, congrArg (·.current) relocSpec.2.2⟩
        · rw [dite_eq_right directName] at h
          rw [ite_eq_right directName]
          obtain ⟨candidate, afterCandidate, candidateRun, h⟩ := body_bind_ok h
          have candidateSpec : declarationCandidateSource input n relocated = ok candidate ∧
              (∀ pending, candidate = .inl pending → pending.1 = input) ∧
              (∀ found, candidate = .inr found →
                found.2.env = input.env ∧ found.2.views.closures = input.views.closures ∧
                  found.2.views.current = input.views.current) := by
            cases relocated <;>
              exact declarationCandidate_replay (input := input) (n := n) (q := afterExact)
                (rest := afterCandidate) (candidate := candidate)
                inputDecls inputKeys inputMap inputClosure legalExact candidateRun
          obtain ⟨_, candidatePrefix⟩ := body_prefix _ _ candidateRun
          have legalCandidate := allReplies_suffix (candidatePrefix ▸ legalExact)
          change Std.bind (declarationCandidateSource input n relocated) _ = ok r ∧ _
          rw [candidateSpec.1, bind_ok]
          cases candidate with
          | inr out =>
            have ret := (body_lift_ok h).1
            cases Result.ok_injective ret
            obtain ⟨hEnv, hClos, hCur⟩ := candidateSpec.2.2 _ rfl
            exact ⟨rfl, (congrArg nameBacking hEnv).trans relocSpec.2.1,
              hClos.trans (congrArg (·.closures) relocSpec.2.2),
              hCur.trans (congrArg (·.current) relocSpec.2.2)⟩
          | inl pending =>
            have pendingInput := candidateSpec.2.1 _ rfl
            obtain ⟨pending, orig⟩ := pending
            dsimp only at pendingInput
            subst pending
            obtain ⟨base, baseEq, h⟩ := body_bind_lift_ok h
            obtain ⟨⟨marker, env'⟩, afterMarker, markerRun, h⟩ := body_bind_ok h
            have markerEq := env.Environment.str_name_src inputNames inputKeys inputIntern inputMap legalCandidate markerRun
            have markerFrame := str_name_backing markerEq
            obtain ⟨markerNames, markerKeys, markerIntern, markerMap⟩ :=
              nameBacking_reads markerFrame inputNames inputKeys inputIntern inputMap
            have markerDeclEq : env'.decls = input.env.decls := congrArg (·.2.2.2.2) markerFrame
            have markerDecls : ∀ fm, env'.decls.flat = some fm →
                FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
              markerDeclEq.symm ▸ inputDecls
            obtain ⟨_, markerPrefix⟩ := body_prefix _ _ markerRun
            have legalMarker := allReplies_suffix (markerPrefix ▸ legalCandidate)
            obtain ⟨⟨updated, copy⟩, afterLoop, loopRun, h⟩ := body_bind_ok h
            obtain ⟨loopEq, loopFrame, loopViews⟩ := parse.views.Input.view_declaration_name_loop_replay
              (self := { input with env := env' }) markerDecls markerNames markerKeys markerIntern
              markerMap legalMarker loopRun
            have updatedDeclEq : updated.env.decls = env'.decls := congrArg (·.2.2.2.2) loopFrame
            have updatedDecls : ∀ fm, updated.env.decls.flat = some fm →
                FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
              updatedDeclEq.symm ▸ markerDecls
            have updatedMapEq : updated.env.name_map.flat = env'.name_map.flat := congrArg (·.2.2.1) loopFrame
            have updatedMap : ∀ fm, updated.env.name_map.flat = some fm →
                FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
              updatedMapEq.symm ▸ markerMap
            have updatedViews : updated.views = input.views := loopViews
            have updatedClosure : FlatBaseOK GetKind.VecU64.kind.record updated.views.closures := by
              rw [updatedViews]
              exact inputClosure
            obtain ⟨_, loopPrefix⟩ := body_prefix _ _ loopRun
            have legalLoop := allReplies_suffix (loopPrefix ▸ legalMarker)
            change Std.bind (lift (core.option.Option.unwrap_or orig n)) _ = ok r ∧ _
            rw [baseEq, bind_ok, markerEq, bind_ok]
            change Std.bind (Kernel.parse.views.Input.view_declaration_name_loop { input with env := env' } marker 1#u32)
              _ = ok r ∧ _
            rw [loopEq, bind_ok]
            change writeViewNameSource updated n copy (fun out => (copy, out)) = ok r ∧ _
            obtain ⟨writeEq, outIn, hPair, hEnvOut, hClosOut, hCurOut⟩ :=
              writeViewName_replay updatedDecls updatedMap updatedClosure legalLoop h
            cases hPair
            exact ⟨writeEq,
              (congrArg nameBacking hEnvOut).trans (loopFrame.trans (markerFrame.trans relocSpec.2.1)),
              hClosOut.trans (congrArg (·.closures) (updatedViews.trans relocSpec.2.2)),
              hCurOut.trans (congrArg (·.current) (updatedViews.trans relocSpec.2.2))⟩

/-- Transfer a view declaration name, preserving the environment and view writes in the returned input. -/
theorem parse.views.Input.view_declaration_name_src {self : parse.Input} {n : U32}
    {protect : Bool} {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, self.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name self n protect).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name self n protect).entry q = ok (r, rest)) :
    parse.views.Input.view_declaration_name self n protect = ok r :=
  (parse.views.Input.view_declaration_name_replay hdecls hclosure hnames hkeys hintern hmap hq h).1

/-- Transfer the public declaration-name call using the input's protection setting. -/
theorem parse.views.Input.declaration_name_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, self.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name self n).entry q = ok (r, rest)) :
    parse.views.Input.declaration_name self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name.eq_body] at h
  exact parse.views.Input.view_declaration_name_src hdecls hclosure hnames hkeys hintern hmap hq h

end Leap.Host.Transfer
