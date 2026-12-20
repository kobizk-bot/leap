module

public import LeapRefinement.Transfer.Twin.Env

/-! Source replay for insertion into the session's unpacked declaration map. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev DeclMap := storage.Map U32 (alloc.sync.Arc env.Decl)

private noncomputable abbrev declMapInsert :=
  storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev declMapInsertIfAbsent :=
  storage.Map.insert_if_absent U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev declMapContains :=
  storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev twinInsertIfAbsent :=
  Twin.Body.Kernel.storage.Map.insert_if_absent.i3395234245.LeapRefinement.Host.Twin.Bodies.L001_0

private theorem decl_map_insert_if_absent_src {m out : DeclMap} {inserted : Bool}
    {key : U32} {d : alloc.sync.Arc env.Decl} {o : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (twinInsertIfAbsent m key d).eval (twinInsertIfAbsent m key d).entry q =
      ok ((inserted, out), rest)) :
    declMapInsertIfAbsent m key d = ok (inserted, out) := by
  dsimp only [twinInsertIfAbsent] at run
  rw [Twin.Body.Kernel.storage.Map.insert_if_absent.i3395234245.LeapRefinement.Host.Twin.Bodies.L001_0.eq_body] at run
  dsimp only [declMapInsertIfAbsent]
  rw [storage.Map.insert_if_absent.eq_def]
  obtain ⟨step, choose, run⟩ := body_bind_lift_ok run
  dsimp only
  rw [choose, bind_ok]
  cases step with
  | inr p => exact (body_lift_ok run).1
  | inl token =>
    cases token
    obtain ⟨present, mid, lookup, run⟩ := body_bind_ok run
    rw [mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
      declMap legal lookup, bind_ok]
    by_cases has : present = true
    · rw [ite_eq_left has]
      exact (body_lift_ok ((body_dite_pos has).symm.trans run)).1
    rw [ite_eq_right has]
    replace run := (body_dite_neg has).symm.trans run
    obtain ⟨_, _, insert, run⟩ := body_bind_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ lookup
    have inserted := mapInsert_U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl
      declMap (allReplies_suffix (pre ▸ legal)) insert
    dsimp only [declMapInsert]
    rw [inserted, bind_ok]
    exact (body_lift_ok run).1

private noncomputable def mapLocalEntryInsertIfAbsent {K V : Type _}
    (hHash : core.hash.Hash K) (hEq : core.cmp.Eq K)
    (m : storage.Map K V) (key : K) (value : V) :
    Result (Bool × storage.Map K V) := do
  let (e, back) ←
    std.collections.hash.map.HashMap.entry hEq hHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.local key
  match e with
  | .Occupied o =>
    Result.ok (false, { m with «local» := back (.Occupied o) })
  | .Vacant v =>
    let (v', insBack) ← std.collections.hash.map.VacantEntry.insert v value
    Result.ok (true, { m with «local» := back (.Vacant (insBack v')) })

open Classical in
/-- Writing back the value a lookup found leaves a finite map unchanged (its keys are unique). -/
private theorem updateValue_found {K V : Type _} (m : KernelModel.FiniteMap K V) (k : K)
    {p : K × V} (h : m.entries.find? (fun q => decide (q.1 = k)) = some p) :
    KernelModel.updateValue m p.1 p.2 = m := by
  obtain ⟨es, hu⟩ := m
  have hp : p ∈ es := List.mem_of_find?_eq_some h
  simp only [KernelModel.updateValue, KernelModel.FiniteMap.mk.injEq]
  conv_rhs => rw [← List.map_id es]
  refine List.map_congr_left fun q hq => ?_
  by_cases hk : q.1 = p.1
  · have := List.inj_on_of_nodup_map hu hq hp hk
    subst this
    simp
  · simp [hk]

/-- Core branch-confluence lemma: on any `storage.Map K V` with
`flat = none` and `undo = none` (and lawful `Eq` and identity `Borrow` on `K`), `entry`-based
`insert_if_absent` agrees identically with `contains_key` followed by `insert`. -/
private theorem map_entry_insert_if_absent_eq_contains_insert
    {K V : Type _}
    (hHash : core.hash.Hash K) (hEq : core.cmp.Eq K)
    (hSH : storage.StableHash K) (hClone : core.clone.Clone K)
    (page : storage.PageRecord (K × V))
    (hBorrow : core.borrow.Borrow K K)
    (hE : KernelModel.EqSpec hEq)
    (hBorrowId : ∀ k, hBorrow.borrow k = Result.ok k)
    (m : storage.Map K V) (hflat : m.flat = none) (hundo : m.undo = none)
    (key : K) (value : V) :
    mapLocalEntryInsertIfAbsent hHash hEq m key value = (do
      let present ← storage.Map.contains_key hHash hEq hSH hHash hEq hSH hBorrow page m key
      if present then Result.ok (false, m)
      else
        let m' ← storage.Map.insert hHash hEq hSH hClone page m key value
        Result.ok (true, m')) := by
  classical
  have hS : ∀ es : List (K × V), KernelModel.FiniteMap.search hBorrow hEq key es =
      Result.ok (es.find? (fun p => p.1 = key)) :=
    fun es => KernelModel.search_spec hBorrow hEq id ⟨hBorrowId, hE⟩ key es
  have hI : ∀ es : List (K × V), KernelModel.FiniteMap.search ⟨fun k => Result.ok k⟩ hEq key es =
      Result.ok (es.find? (fun p => p.1 = key)) :=
    fun es => KernelModel.search_spec _ hEq id ⟨fun _ => rfl, hE⟩ key es
  obtain ⟨flat, ⟨⟨es, hu⟩, hb⟩, removed, len, undo⟩ := m
  simp only at hflat hundo
  subst hflat hundo
  cases hf : es.find? (fun p => decide (p.1 = key)) with
  | some p =>
    simp [mapLocalEntryInsertIfAbsent, std.collections.hash.map.HashMap.entry, hI, hf,
      storage.Map.contains_key, storage.Map.get, std.collections.hash.map.HashMap.get, hS,
      updateValue_found ⟨es, hu⟩ key hf]
  | none =>
    have hput : (({ entries := es, unique := hu } : KernelModel.FiniteMap K V).put key
        value).entries.length = es.length + 1 := by
      simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.length_cons]
      rw [List.filter_eq_self.mpr]
      intro q hq
      have := List.find?_eq_none.mp hf q hq
      simpa using this
    by_cases hlen : es.length < Usize.max
    · have h2 : (({ entries := es, unique := hu } : KernelModel.FiniteMap K V).put key
          value).entries.length ≤ Usize.max := by omega
      simp [mapLocalEntryInsertIfAbsent, std.collections.hash.map.HashMap.entry, hI, hf, hlen, h2,
        storage.Map.contains_key, storage.Map.get, std.collections.hash.map.HashMap.get, hS,
        storage.Map.insert, std.collections.hash.map.HashMap.insert, KernelModel.withContents,
        std.collections.hash.map.VacantEntry.insert]
    have h2 : ¬ (({ entries := es, unique := hu } : KernelModel.FiniteMap K V).put key
        value).entries.length ≤ Usize.max := by omega
    simp [mapLocalEntryInsertIfAbsent, std.collections.hash.map.HashMap.entry, hI, hf, hlen, h2,
      storage.Map.contains_key, storage.Map.get, std.collections.hash.map.HashMap.get, hS,
      storage.Map.insert, std.collections.hash.map.HashMap.insert, KernelModel.withContents,
      std.collections.hash.map.VacantEntry.insert]



private theorem unpacked_insert_if_absent {m : DeclMap} {key : U32}
    {d : alloc.sync.Arc env.Decl} (unpacked : m.flat = none) :
    declMapInsertIfAbsent m key d = (do
      let present ← declMapContains m key
      if present then ok (false, m) else
        let changed ← declMapInsert m key d
        ok (true, changed)) := by
  dsimp only [declMapInsertIfAbsent]
  rw [storage.Map.insert_if_absent.eq_def]
  cases undo : m.undo with
  | none =>
    simp only [unpacked, core.option.Option.is_none, Option.isNone, ↓reduceIte]
    have entryEquality := map_entry_insert_if_absent_eq_contains_insert
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
      (core.borrow.Borrow.Blanket U32) Leap.Refinement.Models.eqSpec_u32 (by intro; rfl)
      m unpacked undo key d
    rw [← entryEquality]
    unfold mapLocalEntryInsertIfAbsent
    rw [Aeneas.Std.bind_assoc]
    congr 1
    funext pair
    obtain ⟨entry, back⟩ := pair
    cases entry with
    | Occupied p => simp only [unpacked, undo, bind_ok, Aeneas.Std.uncurry_apply_pair]
    | Vacant p =>
      simp only [unpacked, undo, Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc]
      congr 1
      funext pair
      rcases pair with ⟨_, _⟩
      simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
  | some log =>
    simp only [unpacked, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem insert_if_absent_by_lookup {m : DeclMap} {key : U32}
    {d : alloc.sync.Arc env.Decl} :
    declMapInsertIfAbsent m key d = (do
      let present ← declMapContains m key
      if present then ok (false, m) else
        let changed ← declMapInsert m key d
        ok (true, changed)) := by
  cases flat : m.flat with
  | none => exact unpacked_insert_if_absent flat
  | some _ =>
    simp only [declMapInsertIfAbsent, storage.Map.insert_if_absent.eq_def, flat,
      core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, bind_ok,
      declMapContains, declMapInsert]

private theorem decls_mut_map {s : env.Environment} {m : DeclMap}
    {back : DeclMap → env.Environment}
    (call : s.decls_mut = ok (m, back)) :
    m = s.decls := by
  rw [env.Environment.decls_mut.eq_def] at call
  obtain ⟨⟨label, counter⟩, _, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair, alloc.sync.Arc.make_mut, bind_ok] at call
  exact (Prod.mk.inj (Result.ok_injective call)).1.symm

/-- `Environment::put` (`env.rs:829-834`): a legal twin run gives the source's result. -/
theorem env.Environment.put_src {s out : env.Environment} {d : alloc.sync.Arc env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, s.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.env.Environment.put s d).eval
      (Twin.Body.Kernel.env.Environment.put s d).entry q = ok (out, rest)) :
    s.put d = ok out := by
  rw [Twin.Body.Kernel.env.Environment.put.eq_body] at run
  rw [env.Environment.put.eq_def]
  cases journal : s.written with
  | none =>
    rw [journal] at run
    dsimp only
    obtain ⟨⟨m, back⟩, borrow, run⟩ := body_bind_lift_ok run
    obtain ⟨_, rowRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, insert, run⟩ := body_bind_ok run
    rw [borrow, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have inserted := mapInsert_U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl
      (decls_mut_map borrow ▸ declMap) legal insert
    rw [rowRun, bind_ok, inserted, bind_ok]
    exact (body_lift_ok run).1
  | some log =>
    rw [journal] at run
    dsimp only
    obtain ⟨row, rowRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, write, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨m, back⟩, borrow, run⟩ := body_bind_lift_ok run
    obtain ⟨rowAgain, rowAgainRun, run⟩ := body_bind_lift_ok run
    have same : rowAgain = row := Result.ok_injective (rowAgainRun.symm.trans rowRun)
    subst rowAgain
    obtain ⟨_, _, insert, run⟩ := body_bind_ok run
    rw [rowRun, bind_ok, write, bind_ok, borrow, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have inserted := mapInsert_U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl
      (decls_mut_map borrow ▸ declMap) legal insert
    rw [bind_ok, inserted, bind_ok]
    exact (body_lift_ok run).1


private noncomputable def duplicateDeclError (s : env.Environment) (nm : U32) :
    Result (error_ast.Error error.Diagnostic) := do
  let i ← lift (UScalar.cast UScalarTy.Usize nm)
  let display ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.names i
  let fmt ← core.fmt.rt.Argument.new_display
    (alloc.sync.Arc.Insts.CoreFmtDisplay alloc.alloc.Global Str.Insts.CoreFmtDisplay) display
  let args ← core.fmt.Arguments.new (Array.make 25#usize
    [22#u8, 100#u8, 117#u8, 112#u8, 108#u8, 105#u8, 99#u8, 97#u8,
      116#u8, 101#u8, 32#u8, 100#u8, 101#u8, 99#u8, 108#u8, 97#u8, 114#u8,
      97#u8, 116#u8, 105#u8, 111#u8, 110#u8, 32#u8, 192#u8, 0#u8]
    (by decide))
    (Array.make 1#usize [fmt] (by rfl))
  let text ← alloc.fmt.format args
  let text ← core.hint.must_use text
  error.ErrorDiagnostic.structured (core.convert.IntoFrom (core.convert.FromSame String))
    (.AlreadyDeclared nm) text

private abbrev InsertResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

private noncomputable def insertWithLookup (s : env.Environment) (d : alloc.sync.Arc env.Decl) :
    Result (InsertResult × env.Environment) := do
  let r ← lift d.deref
  let present ← declMapContains s.decls r.name
  if present then
    let e ← duplicateDeclError s r.name
    ok (.Err e, s)
  else
    let changed ← ({ s with checking_cache := none } : env.Environment).put d
    ok (.Ok (), changed)


private theorem insert_arc_source {s : env.Environment} {d : alloc.sync.Arc env.Decl} {held : Bool}
    {out : InsertResult × env.Environment}
    (named : d.deref.name ≠ 0#u32)
    (holders : s.decls_held = ok held)
    (fallback : insertWithLookup s d = ok out) :
    s.insert_arc d = ok out := by
  rw [env.Environment.insert_arc.eq_def, lift, bind_ok, ite_eq_right named, holders, bind_ok]
  by_cases occupied : held = true
  · rw [ite_eq_left occupied, bind_ok]
    simpa only [insertWithLookup, declMapContains, lift, bind_ok, Aeneas.Std.bind_assoc,
      duplicateDeclError, alloc.sync.Arc.deref] using fallback
  · rw [ite_eq_right occupied]
    cases journal : s.written with
    | some log =>
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, bind_ok]
      simpa only [insertWithLookup, declMapContains, lift, bind_ok, Aeneas.Std.bind_assoc,
        duplicateDeclError, alloc.sync.Arc.deref, ← journal] using fallback
    | none =>
      simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte, bind_ok,
        alloc.sync.Arc.get_mut.eq_source, alloc.sync.Arc.get_mut.source, lift, Aeneas.Std.uncurry_apply_pair]
      have absent := insert_if_absent_by_lookup (key := d.deref.name) (d := d) (m := s.decls)
      dsimp only [declMapInsertIfAbsent, declMapContains] at absent
      rw [absent]
      unfold insertWithLookup at fallback
      simp only [lift, bind_ok] at fallback
      obtain ⟨present, lookup, fallback⟩ := bind_eq_ok fallback
      dsimp only [declMapContains] at lookup
      simp only [Aeneas.Std.bind_assoc, lookup, bind_ok]
      cases present with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc, bind_ok,
          Aeneas.Std.uncurry_apply_pair] at fallback ⊢
        obtain ⟨envOut, put, result⟩ := bind_eq_ok fallback
        rw [env.Environment.put.eq_def] at put
        simp only [journal, env.Environment.decls_mut.eq_def, alloc.sync.Arc.make_mut, lift,
          bind_ok, Aeneas.Std.bind_assoc] at put
        obtain ⟨⟨label, counter⟩, fresh, put⟩ := bind_eq_ok put
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at put
        obtain ⟨updated, insert, put⟩ := bind_eq_ok put
        dsimp only [declMapInsert]
        rw [insert, bind_ok, fresh, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
        exact Result.ok_injective put ▸ result
      | true =>
        simp only [↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at fallback ⊢
        unfold duplicateDeclError at fallback
        simpa only [Aeneas.Std.bind_assoc, bind_ok, Option.getD, alloc.sync.Arc.deref,
          Bool.false_eq_true, ↓reduceIte, ← journal, lift] using fallback


-- Replay the source result through the exclusive edit and the lookup fallback.
/-- Both legal borrow replies in insertion give the source result. -/
theorem env.Environment.insert_arc_src {s out : env.Environment} {d : alloc.sync.Arc env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, s.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (names : ArenaWF s.names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.env.Environment.insert_arc s d).eval
      (Twin.Body.Kernel.env.Environment.insert_arc s d).entry q = ok ((r, out), rest)) :
    s.insert_arc d = ok (r, out) := by
  rw [Twin.Body.Kernel.env.Environment.insert_arc.eq_body] at run
  obtain ⟨row, rowRun, run⟩ := body_bind_lift_ok run
  have rowEq : row = d.deref := (Result.ok_injective rowRun).symm
  subst row
  by_cases anon : d.deref.name = 0#u32
  · rw [env.Environment.insert_arc.eq_def, lift, bind_ok, ite_eq_left anon]
    exact (body_lift_ok ((body_dite_pos anon).symm.trans run)).1
  replace run := (body_dite_neg anon).symm.trans run
  obtain ⟨held, holders, run⟩ := body_bind_lift_ok run
  obtain ⟨phase, mid, step, run⟩ := body_bind_ok run
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    exact allReplies_suffix (pre ▸ legal)
  have handoff : phase = .inl s ∨ ∃ pair, phase = .inr pair ∧ s.insert_arc d = ok pair := by
    by_cases occupied : held = true
    · exact .inl (Result.ok_injective
        (body_lift_ok ((body_dite_pos occupied).symm.trans step)).1).symm
    replace step := (body_dite_neg occupied).symm.trans step
    obtain ⟨edit, midEdit, editRun, step⟩ := body_bind_ok step
    by_cases noJournal : core.option.Option.is_none s.written = true
    · replace editRun := (body_dite_pos noJournal).symm.trans editRun
      obtain ⟨row', rowRun', editRun⟩ := body_bind_lift_ok editRun
      have rowEq : row' = d.deref := (Result.ok_injective rowRun').symm
      subst row'
      obtain ⟨⟨borrowed, restore⟩, midBorrow, borrow, editRun⟩ := body_bind_ok editRun
      have legalBorrow : AllReplies (LegalReply pureSessionProgram.closures o) midBorrow := by
        obtain ⟨_, pre⟩ := body_prefix _ _ borrow
        exact allReplies_suffix (pre ▸ legal)
      rcases arc_get_mut_reply .declMap legal borrow with ⟨payload, writes, sourceBorrow⟩ | ⟨payload, writes⟩
      · simp only at payload writes
        subst borrowed
        obtain ⟨⟨inserted, m⟩, midInsert, insert, editRun⟩ := body_bind_ok editRun
        have legalInsert : AllReplies (LegalReply pureSessionProgram.closures o) midInsert := by
          obtain ⟨_, pre⟩ := body_prefix _ _ insert
          exact allReplies_suffix (pre ▸ legalBorrow)
        have ins := decl_map_insert_if_absent_src (m := s.decls) declMap legalBorrow insert
        dsimp only [declMapInsertIfAbsent] at ins
        have writtenEmpty : s.written = none := by
          cases caseWritten : s.written with
          | none => rfl
          | some log =>
            simp [caseWritten, core.option.Option.is_none, Option.isNone] at noJournal
        have sourceEq := env.Environment.insert_arc.eq_def s d
        rw [lift, bind_ok, ite_eq_right anon, holders, bind_ok, ite_eq_right occupied] at sourceEq
        have sourcePhase : ∃ pair, edit = .inr pair ∧ s.insert_arc d = ok pair := by
          simp only [writtenEmpty, core.option.Option.is_none, Option.isNone, ↓reduceIte, lift,
            bind_ok, sourceBorrow, Aeneas.Std.uncurry_apply_pair, ins] at sourceEq
          by_cases didInsert : inserted = true
          · replace editRun := (body_dite_pos didInsert).symm.trans editRun
            have returned := (body_lift_ok editRun).1
            cases edit with
            | inl a =>
              obtain ⟨⟨_, _⟩, _, returned⟩ := bind_eq_ok returned
              cases Result.ok_injective returned
            | inr pair =>
              refine ⟨pair, rfl, ?_⟩
              rw [sourceEq]
              simp only [didInsert, ↓reduceIte, Aeneas.Std.bind_assoc, Option.getD]
              dsimp only at returned
              rw [writes m] at returned
              obtain ⟨⟨_, _⟩, fresh, returned⟩ := bind_eq_ok returned
              rw [fresh, bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, ← writtenEmpty]
              rw [Sum.inr.inj (Result.ok_injective returned)]
          · replace editRun := (body_dite_neg didInsert).symm.trans editRun
            obtain ⟨i, castRun, editRun⟩ := body_bind_lift_ok editRun
            have indexEq : i = UScalar.cast UScalarTy.Usize d.deref.name :=
              (Result.ok_injective castRun).symm
            subst i
            obtain ⟨display, _, index, editRun⟩ := body_bind_ok editRun
            have nameRead : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.names
                  (UScalar.cast UScalarTy.Usize d.deref.name) = ok display :=
              arena_index_transfer .ArcStr names.base legalInsert index
            have returned := (body_lift_ok editRun).1
            cases edit with
            | inl a =>
              iterate 5
                obtain ⟨_, _, returned⟩ := bind_eq_ok returned
              dsimp only at returned
              cases Result.ok_injective returned
            | inr pair =>
              refine ⟨pair, rfl, ?_⟩
              rw [sourceEq]
              simp only [didInsert, Bool.false_eq_true, ↓reduceIte, Option.getD]
              erw [nameRead, bind_ok]
              dsimp only at returned
              rw [writes m] at returned
              -- Relate the returned diagnostic and state to the source refusal.
              simpa only [Aeneas.Std.bind_assoc, bind_ok, ← writtenEmpty] using congrArg
                  (fun x : Result (Sum DeclMap (InsertResult × env.Environment)) =>
                    Std.bind x fun y => match y with | .inr p => ok p | .inl _ => Result.fail Error.panic)
                  returned
        obtain ⟨pair, rfl, source⟩ := sourcePhase
        exact .inr ⟨pair, (Result.ok_injective (body_lift_ok step).1).symm, source⟩
      · simp only at payload writes
        subst borrowed
        have unchanged : edit = .inl s.decls := by
          have returned := (body_lift_ok editRun).1
          dsimp only at returned
          rw [writes] at returned
          exact (Result.ok_injective returned).symm
        subst edit
        exact .inl (Result.ok_injective (body_lift_ok step).1).symm
    · replace editRun := (body_dite_neg noJournal).symm.trans editRun
      have unchanged : edit = .inl s.decls := (Result.ok_injective (body_lift_ok editRun).1).symm
      subst edit
      exact .inl (Result.ok_injective (body_lift_ok step).1).symm
  rcases handoff with h | ⟨pair, h, source⟩
  · subst phase
    apply insert_arc_source anon holders
    unfold insertWithLookup
    rw [lift, bind_ok]
    obtain ⟨m, mapRun, run⟩ := body_bind_lift_ok run
    have mapEq : m = s.decls := (Result.ok_injective mapRun).symm
    subst m
    obtain ⟨row, rowRun, run⟩ := body_bind_lift_ok run
    have rowEq : row = d.deref := (Result.ok_injective rowRun).symm
    subst row
    obtain ⟨present, midPresent, contains, run⟩ := body_bind_ok run
    have lookup : declMapContains s.decls d.deref.name = ok present :=
      mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
        declMap legalMid contains
    rw [lookup, bind_ok]
    have legalPresent : AllReplies (LegalReply pureSessionProgram.closures o) midPresent := by
      obtain ⟨_, pre⟩ := body_prefix _ _ contains
      exact allReplies_suffix (pre ▸ legalMid)
    by_cases existsAlready : present = true
    · rw [ite_eq_left existsAlready, duplicateDeclError, Aeneas.Std.bind_assoc]
      replace run := (body_dite_pos existsAlready).symm.trans run
      obtain ⟨r1, r1Run, run⟩ := body_bind_lift_ok run
      obtain ⟨r2, r2Run, run⟩ := body_bind_lift_ok run
      have r1Eq : r1 = d.deref := (Result.ok_injective r1Run).symm
      have r2Eq : r2 = d.deref := (Result.ok_injective r2Run).symm
      subst r1 r2
      obtain ⟨i, castRun, run⟩ := body_bind_lift_ok run
      obtain ⟨display, _, index, run⟩ := body_bind_ok run
      have nameRead : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.names i = ok display :=
        arena_index_transfer .ArcStr names.base legalPresent index
      rw [castRun, bind_ok, nameRead, bind_ok]
      simpa only [Aeneas.Std.bind_assoc] using (body_lift_ok run).1
    · rw [ite_eq_right existsAlready]
      replace run := (body_dite_neg existsAlready).symm.trans run
      obtain ⟨_, _, put, run⟩ := body_bind_ok run
      rw [env.Environment.put_src (s := { s with checking_cache := none })
        declMap legalPresent put, bind_ok]
      exact (body_lift_ok run).1
  · subst phase
    rw [source]
    exact (body_lift_ok run).1


theorem synthetic.is_spelling_src {ev : env.Environment} {nm : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (names : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.synthetic.is_spelling ev nm).eval
      (Twin.Body.Kernel.synthetic.is_spelling ev nm).entry q = ok (out, rest)) :
    synthetic.is_spelling ev nm = ok out := by
  rw [Twin.Body.Kernel.synthetic.is_spelling.eq_body] at run
  rw [synthetic.is_spelling.eq_def]
  obtain ⟨i, castRun, run⟩ := body_bind_lift_ok run
  rw [castRun, bind_ok]
  obtain ⟨a, ha, run⟩ := body_bind_lift_ok run
  rw [ha, bind_ok]
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  rw [hi1, bind_ok]
  by_cases hge : i ≥ i1
  · replace run := (body_dite_pos hge).symm.trans run
    simp only [hge, ↓reduceIte]
    exact (body_lift_ok run).1
  · replace run := (body_dite_neg hge).symm.trans run
    simp only [hge, ↓reduceIte, bind_ok]
    obtain ⟨arena, arenaRun, run⟩ := body_bind_lift_ok run
    have haEq : a = ev.names := (Result.ok_injective ha).symm
    have arenaEq : arena = ev.names := (Result.ok_injective arenaRun).symm
    subst haEq; subst arenaEq
    obtain ⟨er, _, read, run⟩ := body_bind_ok run
    have sourceRead : storage.producer.Arena.get_uncached alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        ev.names i = ok er := arena_get_uncached_transfer .ArcStr names.base legal read
    rw [sourceRead, bind_ok]
    exact (body_lift_ok run).1

end Leap.Host.Transfer
