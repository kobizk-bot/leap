import Layered.Stateful.Rep
import Layered.Stateful.CallFrames
import Layered.Stateful.Reframe
import Layered.Session.CoreCalls
import Layered.Check.PoolRelease
import Layered.Check.EntryPhysNew
import Layered.Check.HolderTransport
import Layered.Check.RecordedStore
import Layered.Session.Transactions
import Layered.Session.ReachLocal
import Layered.Session.Rollback
import Layered.Session.BlockDeps
import Layered.Session.ReadyRows
import Layered.Check.ValidateAllDeps
import Layered.Check.QueryRetry
import Layered.Check.EnvNewLive

/-!
# Milestone 2 transaction, builder, and cache physical frames

Decomposes the physical M2 proof obligations into routine per-component lemmas:
- `IndexIdle` preservation across `IndexMap.{begin, commit, rollback}`;
- `DepUndoAt` preservation across `check_dependencies`, `clear_dependencies`, and `rollback`;
- `owns_checkpoint` + `RepTokens` owner identification (owned innermost vs wrong-owner/stale `Err`);
- `Input::new` initialization and builder frames (`str_name`, `num_name`, `level`, `node`) on both
  `Rep` and `RepFailed`;
- cache maintenance frames (`forget_fingerprints`, `clear_checking_stores`,
  `release_checking_memory`, `take_large_checking_release`) and non-poisoning refused-query frame;
- `checkpoint`, `commit_checkpoint`, and `rollback` (both `Ok` and wrong-owner `Err`, from `Rep`
  and `RepFailed`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Sim Layered.Session

namespace Layered.Stateful

/-- `reframe` with the `Denotes*`, `ExprFp`, and `List.Forall₂` transfer lemmas. -/
macro "reframe_rep " h:term " with " "[" fs:term,* "]" : tactic =>
  `(tactic| reframe $h using [@DenotesRow.mono, @DenotesSig.mono, @DenotesRule.mono, @DenotesKind.mono,
    @DenotesTerm.mono, @DenotesLevel.mono, @DenotesName.mono, @ExprFp.mono, @List.Forall₂.imp] with [$fs,*])

/-! ### `IndexIdle` across `IndexMap.{begin, commit, rollback}` -/

/-- `IndexMap.begin` pushes one empty checkpoint frame, stepping `IndexIdle m init k` to `k + 1`. -/
theorem indexIdle_begin {m m' : parse.IndexMap} {init : List U32} {k : Nat}
    (hinit : init.length ≤ 1) (hi : IndexIdle m init k) (hcall : parse.IndexMap.begin m = .ok m') :
    IndexIdle m' init (k + 1) := by
  obtain ⟨h1, h2, h3, h4, hu⟩ := hi
  have hlen : (Usize.wrapping_add m.identity (alloc.vec.Vec.len m.dense)).val = init.length := by
    have hd : (alloc.vec.Vec.len m.dense).val = init.length - m.identity.val := by
      simp [alloc.vec.Vec.len, h3]
    have hmax : (1 : Nat) ≤ Usize.max := by scalar_tac
    rw [Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rw [hd]; omega), hd]
    omega
  unfold parse.IndexMap.begin parse.IndexMap.len at hcall
  simp only [bind_ok] at hcall
  cases hmu : m.undo with
  | none =>
    rw [hmu] at hu hcall
    simp only at hcall
    obtain ⟨iu, hiu, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
    unfold parse.IndexUndo.Insts.CoreDefaultDefault.default at hiu
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at hiu
    cases Result.ok_injective hiu
    exact ⟨h1, h2, h3, h4, Nat.succ_pos _, hlen, rfl, rfl, by simp [hu]⟩
  | some u =>
    rw [hmu] at hu hcall
    simp only at hcall
    obtain ⟨hk, hd, hr, hs, hc⟩ := hu
    obtain ⟨v, hv, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
    have hr0 : alloc.vec.Vec.len u.replacements = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, hr])
    have hs0 : alloc.vec.Vec.len u.sparse = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, hs])
    have hdl : u.dense = Usize.wrapping_add m.identity (alloc.vec.Vec.len m.dense) :=
      UScalar.eq_of_val_eq (by rw [hd, hlen])
    refine ⟨h1, h2, h3, h4, Nat.succ_pos _, hlen, hr, hs, ?_⟩
    rw [Leap.Refinement.Models.vec_push_val hv, hc, hr0, hs0, ← hdl]
    simp only [Nat.add_sub_cancel]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [List.replicate_succ']

/-- `IndexMap.commit` pops one empty checkpoint frame, stepping `IndexIdle m init (k + 1)` to `k`. -/
theorem indexIdle_commit {m m' : parse.IndexMap} {init : List U32} {k : Nat}
    (hi : IndexIdle m init (k + 1)) (hcall : parse.IndexMap.commit m = .ok m') :
    IndexIdle m' init k := by
  obtain ⟨h1, h2, h3, h4, hu⟩ := hi
  unfold parse.IndexMap.commit at hcall
  cases hmu : m.undo with
  | none => rw [hmu] at hu; simp at hu
  | some u =>
    rw [hmu] at hu
    obtain ⟨-, hd, hr, hs, hc⟩ := hu
    simp only [hmu, core.option.Option.as_mut, core.option.Option.expect0Mut1T0,
      core.option.Option.unwrapMut0T0, alloc.vec.Vec.pop] at hcall
    unwind hcall
    · cases Result.ok_injective hcall
      have hk := ‹(↑u.checkpoints : List (Usize × Usize × Usize)).getLast? = none›
      rw [hc] at hk
      exact ⟨h1, h2, h3, h4, by simpa using hk⟩
    · cases Result.ok_injective hcall
      have hk := ‹(↑u.checkpoints : List (Usize × Usize × Usize)).getLast? = some _›
      rw [hc, List.getLast?_replicate] at hk
      split at hk
      · cases hk
      · rename_i hne
        obtain ⟨rfl⟩ := Option.some.inj hk
        cases ‹((u.dense, 0#usize, 0#usize) : Usize × Usize × Usize) = (_, _, _)›
        refine ⟨h1, h2, h3, h4, by omega, hd, hr, hs, ?_⟩
        simp [hc, List.take_replicate]

private theorem rollback_loop0_empty {i : Usize} {v : alloc.vec.Vec U32} {iu : parse.IndexUndo} {r : Usize}
    {out : alloc.vec.Vec U32 × parse.IndexUndo} (h : parse.IndexMap.rollback_loop0 i v iu r = .ok out)
    (hr : iu.replacements.val = []) : out = (v, iu) := by
  unfold parse.IndexMap.rollback_loop0 at h
  have hn : ¬ alloc.vec.Vec.len iu.replacements > r := by
    simp only [alloc.vec.Vec.len, hr, List.length_nil, gt_iff_lt, not_lt]
    exact Nat.zero_le _
  simp only [hn, ↓reduceIte] at h
  exact (Result.ok_injective h).symm

private theorem rollback_loop1_empty {hm : std.collections.hash.map.HashMap ingest.Index U32
      rustc_hash.FxBuildHasher alloc.alloc.Global} {iu : parse.IndexUndo} {r : Usize}
    {out : std.collections.hash.map.HashMap ingest.Index U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      parse.IndexUndo}
    (h : parse.IndexMap.rollback_loop1 hm iu r = .ok out) (hs : iu.sparse.val = []) : out = (hm, iu) := by
  unfold parse.IndexMap.rollback_loop1 at h
  have hn : ¬ alloc.vec.Vec.len iu.sparse > r := by
    simp only [alloc.vec.Vec.len, hs, List.length_nil, gt_iff_lt, not_lt]
    exact Nat.zero_le _
  simp only [hn, ↓reduceIte] at h
  exact (Result.ok_injective h).symm

/-- `IndexMap.rollback` pops one empty checkpoint frame and keeps `dense`/`sparse` unchanged,
stepping `IndexIdle m init (k + 1)` to `k`. -/
theorem indexIdle_rollback {m m' : parse.IndexMap} {init : List U32} {k : Nat}
    (hi : IndexIdle m init (k + 1)) (hcall : parse.IndexMap.rollback m = .ok m') :
    IndexIdle m' init k := by
  obtain ⟨h1, h2, h3, h4, hu⟩ := hi
  cases hmu : m.undo with
  | none => rw [hmu] at hu; simp at hu
  | some u =>
    rw [hmu] at hu
    obtain ⟨-, hd, hr, hs, hc⟩ := hu
    unfold parse.IndexMap.rollback at hcall
    simp only [hmu, core.option.Option.as_mut, core.option.Option.expect0Mut1T0,
      core.option.Option.unwrapMut0T0, alloc.vec.Vec.pop] at hcall
    rcases k with _ | j
    · have hget : (↑u.checkpoints : List (Usize × Usize × Usize)).getLast? = none := by
        rw [hc]; rfl
      unwind hcall
      all_goals
        cases rollback_loop0_empty ‹parse.IndexMap.rollback_loop0 _ _ _ _ = .ok _› (by exact hr)
        cases rollback_loop1_empty ‹parse.IndexMap.rollback_loop1 _ _ _ = .ok _› (by exact hs)
        cases Result.ok_injective hcall
        simp only [hget, core.option.Option.is_some, core.option.Option.unwrap_or, lift, Option.isSome_none,
          Bool.false_eq_true, Result.ok.injEq, Prod.mk.injEq] at *
      · have hv := ‹alloc.vec.Vec.clear alloc.alloc.Global m.dense = Result.ok _›
        unfold alloc.vec.Vec.clear at hv
        cases Result.ok_injective hv
        obtain ⟨_, _, _⟩ := ‹(_ : Usize) = _ ∧ (_ : Usize) = _ ∧ (_ : Usize) = _›
        subst_vars
        have hle : u.dense.val ≤ m.identity.val := ‹u.dense ≤ m.identity›
        dsimp only [IndexIdle, Option.getD_some]
        refine ⟨le_of_eq hd, fun i hi => h2 i (by omega), ?_, h4, rfl⟩
        rw [hd, List.drop_length]; rfl
      · have hv := ‹alloc.vec.Vec.truncate alloc.alloc.Global m.dense _ = Result.ok _›
        unfold alloc.vec.Vec.truncate at hv
        cases Result.ok_injective hv
        have hlt : m.identity.val < u.dense.val := by
          have := ‹¬ u.dense ≤ m.identity›
          simp only [not_le] at this
          exact this
        obtain ⟨_, _, _⟩ := ‹(_ : Usize) = _ ∧ (_ : Usize) = _ ∧ (_ : Usize) = _›
        subst_vars
        dsimp only [IndexIdle, Option.getD_some]
        refine ⟨h1, h2, ?_, h4, rfl⟩
        have hw : (u.dense.wrapping_sub m.identity).val = u.dense.val - m.identity.val :=
          Leap.Refinement.Models.uscalar_wrapping_sub_val u.dense m.identity (by omega)
        rw [alloc.vec.Vec.from_val, hw, h3, hd]
        exact List.take_of_length_le (by simp)
    · have hget : (↑u.checkpoints : List (Usize × Usize × Usize)).getLast? = some (u.dense, 0#usize, 0#usize) := by
        rw [hc, List.getLast?_replicate]; simp
      unwind hcall
      all_goals
        cases rollback_loop0_empty ‹parse.IndexMap.rollback_loop0 _ _ _ _ = .ok _› (by exact hr)
        cases rollback_loop1_empty ‹parse.IndexMap.rollback_loop1 _ _ _ = .ok _› (by exact hs)
        cases Result.ok_injective hcall
        simp only [hget, core.option.Option.is_some, core.option.Option.unwrap_or, lift, Option.isSome_some,
          Result.ok.injEq, Prod.mk.injEq, not_true_eq_false] at *
      · have hv := ‹alloc.vec.Vec.clear alloc.alloc.Global m.dense = Result.ok _›
        unfold alloc.vec.Vec.clear at hv
        cases Result.ok_injective hv
        obtain ⟨_, _, _⟩ := ‹(_ : Usize) = _ ∧ (_ : Usize) = _ ∧ (_ : Usize) = _›
        subst_vars
        have hle : u.dense.val ≤ m.identity.val := ‹u.dense ≤ m.identity›
        dsimp only [IndexIdle, Option.getD_some]
        refine ⟨le_of_eq hd, fun i hi => h2 i (by omega), ?_, h4, by omega, hd, hr, hs, by simp [hc, List.take_replicate]⟩
        rw [hd, List.drop_length]; rfl
      · have hv := ‹alloc.vec.Vec.truncate alloc.alloc.Global m.dense _ = Result.ok _›
        unfold alloc.vec.Vec.truncate at hv
        cases Result.ok_injective hv
        have hlt : m.identity.val < u.dense.val := by
          have := ‹¬ u.dense ≤ m.identity›
          simp only [not_le] at this
          exact this
        obtain ⟨_, _, _⟩ := ‹(_ : Usize) = _ ∧ (_ : Usize) = _ ∧ (_ : Usize) = _›
        subst_vars
        dsimp only [IndexIdle, Option.getD_some]
        refine ⟨h1, h2, ?_, h4, by omega, hd, hr, hs, by simp [hc, List.take_replicate]⟩
        have hw : (u.dense.wrapping_sub m.identity).val = u.dense.val - m.identity.val :=
          Leap.Refinement.Models.uscalar_wrapping_sub_val u.dense m.identity (by omega)
        rw [alloc.vec.Vec.from_val, hw, h3, hd]
        exact List.take_of_length_le (by simp)

/-! ### `DepUndoAt` across dependency memo updates -/

/-- `DepUndoAt s m` holds reflexively at the moment `m` is created (`m.inpC = s`). -/
theorem depUndoAt_self {s : parse.Input} {m : SavedMark}
    (hinp : m.inpC = s) (hundo : m.cp.dependency_undo.val = s.dependency_undo.val.length) :
    DepUndoAt s m := by
  subst hinp
  refine ⟨le_of_eq hundo, fun j => ?_⟩
  rw [hundo, List.drop_length]
  simp

/-- `check_dependencies` only sets newly true flags in `dependencies` and logs each flipped index
into `dependency_undo` (when `transaction.isSome`), preserving `DepUndoAt s m` for every open mark. -/
theorem depUndoAt_check_dependencies {s s' : parse.Input} {m : SavedMark} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : s.recording_deps = false) (htx : s.transaction.isSome = true)
    (hdep : DepUndoAt s m)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    DepUndoAt s' m :=
  (Layered.Session.check_dependencies_undo hrec hcall).undo htx ⟨⟨0, .fresh 0, (0, 0), 0, captureArenas m.inpC, []⟩, m.inpC, m.cp, m.e0, m.rowsC⟩ hdep

/-- `clear_dependencies` leaves `dependencies` empty and `DepUndoAt` holds whenever `m.inpC` also
had empty `dependencies` (used when closing a module view at `commit_checkpoint`). -/
theorem depUndoAt_clear_dependencies {s s' : parse.Input}
    (hcall : parse.Input.clear_dependencies s = .ok s') :
    s'.recording_deps = false ∧ s'.string_package = false ∧
    ∀ j, memoFlag s'.dependencies j = false := by
  unfold parse.Input.clear_dependencies at hcall
  obtain ⟨nm, hnm, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨v, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold node_memo.NodeMemo.clear at hnm
  cases Result.ok_injective hnm
  refine ⟨rfl, rfl, fun j => ?_⟩
  simp [memoFlag, alloc.vec.Vec.new]

/-! ### Owner identification (`owns_checkpoint` and `RepTokens`) -/

/-- Under `RepMarks`, `owns_checkpoint s cp` returns `.Ok ()` iff `g.marks = m :: rest` with
`m.cp.owner = cp.owner`; otherwise it returns `.Err _`. -/
theorem owns_checkpoint_iff {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hm : RepMarks s k g ctr)
    (hcall : parse.transaction.Input.owns_checkpoint s cp = .ok r) :
    (r = .Ok () ↔ ∃ m rest, g.marks = m :: rest ∧ m.cp.owner = cp.owner) ∧
    (∀ err, r = .Err err → ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner) := by
  unfold parse.transaction.Input.owns_checkpoint at hcall
  obtain ⟨b, hb, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  have hbv : b = true ↔ s.transaction = some cp.owner := by
    cases ht : s.transaction with
    | none =>
      rw [ht] at hb
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
      cases Result.ok_injective hb
      simp
    | some o =>
      rw [ht] at hb
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
        core.cmp.impls.PartialEqU64.eq] at hb
      cases Result.ok_injective hb
      simp
  have hmark : s.transaction = some cp.owner ↔ ∃ m rest, g.marks = m :: rest ∧ m.cp.owner = cp.owner := by
    rw [hm.transaction]
    cases g.marks <;> simp
  split at hcall
  · rename_i hbt
    cases Result.ok_injective hcall
    refine ⟨iff_of_true rfl (hmark.mp (hbv.mp hbt)), fun err herr => ?_⟩
    cases herr
  · rename_i hbf
    obtain ⟨e, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
    refine ⟨iff_of_false (by simp) (fun hex => hbf (hbv.mpr (hmark.mpr hex))), fun err _ m rest hmr ho => ?_⟩
    exact hbf (hbv.mpr (hmark.mpr ⟨m, rest, hmr, ho⟩))

/-- A token whose `tokenId` is registered in `σ.tokens` under `RepTokens` and passes
`owns_checkpoint` is necessarily the innermost `SavedMark.cp` (`g.marks.head? = some m`). -/
theorem owned_checkpoint_eq_head {σ : Leap.Statement.HostState} {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {tid : Leap.Statement.TokenId} {cp : parse.transaction.Checkpoint}
    (hm : RepMarks s k g ctr) (htok : RepTokens σ g)
    (_hget : σ.tokens tid = some cp)
    (hown : parse.transaction.Input.owns_checkpoint s cp = .ok (.Ok ()))
    (huniq : ∀ tid' cp', σ.tokens tid' = some cp' → cp'.owner = cp.owner → cp' = cp) :
    ∃ m rest, g.marks = m :: rest ∧ m.cp = cp := by
  obtain ⟨hiff, -⟩ := owns_checkpoint_iff hm hown
  obtain ⟨m, rest, hmr, ho⟩ := hiff.mp rfl
  exact ⟨m, rest, hmr, huniq m.tokenId m.cp (htok m (by simp [hmr])) ho⟩

/-! ### `Input::new` initialization and builder frames -/

/-- `Interner.insert` only replaces its `tail` (and possibly the base map), keeping `leases`. -/
private theorem interner_insert_leases {K V : Type} {hoh : core.hash.Hash K} {hec : core.cmp.Eq K}
    {hs : storage.StableHash K} {hc : core.clone.Clone K} {hp : storage.PageRecord (K × V)}
    {self : verified_interner.Interner K V} {k : K} {v : V} {I' : verified_interner.Interner K V}
    (h : verified_interner.Interner.insert hoh hec hs hc hp self k v = .ok I') :
    I'.leases = self.leases := by
  unfold verified_interner.Interner.insert at h
  unwind h
  all_goals (cases Result.ok_injective h ; rfl)

/-- `Arena.push` only replaces the `tail` vector, keeping `leases`. -/
private theorem arena_push_leases {T : Type} {self : verified_arena.Arena T} {value : T}
    {a : verified_arena.Arena T} (h : verified_arena.Arena.push self value = .ok a) :
    a.leases = self.leases := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- `verified_level_store.intern` keeps the leases of the arena and the interner it is given: every
branch returns them unchanged or after an `Arena.push` / `Interner.insert`, which only replace `tail`
(and the base map). -/
private theorem intern_leases {src : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ Std.U32} {node : level_ast.Univ}
    {o : Option Std.U32} {a : verified_arena.Arena level_ast.Univ}
    {i : verified_interner.Interner level_ast.Univ Std.U32}
    (h : verified_level_store.intern src hints node = .ok (o, a, i)) :
    a.leases = src.leases ∧ i.leases = hints.leases := by
  unfold verified_level_store.intern at h
  unwind h
  all_goals (cases Result.ok_injective h)
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact ⟨arena_push_leases (by assumption), interner_insert_leases (by assumption)⟩

/-- A default arena has nothing leased. -/
private theorem arena_default_leases {T : Type} {a : verified_arena.Arena T}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default T = .ok a) : a.leases = 0#usize := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- The default term hints keep two unleased interners. -/
private theorem termhints_default_leases {th : scope_backend.TermHints}
    (h : scope_backend.TermHints.Insts.CoreDefaultDefault.default = .ok th) :
    th.heads.leases = 0#usize ∧ th.previous.leases = 0#usize := by
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at h
  obtain ⟨i, hi, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨interner_default_leases hi, interner_default_leases hi1⟩

/-- The default term storage has no leased arena. -/
private theorem storage_default_leases {s : scope_backend.Storage}
    (h : scope_backend.Storage.Insts.CoreDefaultDefault.default = .ok s) :
    s.packed.leases = 0#usize ∧ s.extra.leases = 0#usize ∧ s.level_args.leases = 0#usize ∧
    s.wide_masks.leases = 0#usize ∧ s.nats.leases = 0#usize ∧ s.strs.leases = 0#usize ∧
    s.free_bounds.leases = 0#usize ∧ s.hints.heads.leases = 0#usize ∧
    s.hints.previous.leases = 0#usize := by
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a3, ha3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a4, ha4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a5, ha5, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a6, ha6, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨th, hth, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  iterate 4 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hh, hp⟩ := termhints_default_leases hth
  exact ⟨arena_default_leases ha, arena_default_leases ha1, arena_default_leases ha2,
    arena_default_leases ha3, arena_default_leases ha4, arena_default_leases ha5,
    arena_default_leases ha6, hh, hp⟩

/-- The default universes lease nothing: their level arena and interner are defaults, and interning
`Zero` keeps both. -/
private theorem universes_default_leases {u : term.Universes}
    (h : term.Universes.Insts.CoreDefaultDefault.default = .ok u) :
    u.levels.leases = 0#usize ∧ u.map.leases = 0#usize := by
  unfold term.Universes.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i, hi, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨_, u0⟩, hu, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.level at hu
  obtain ⟨⟨o, a1, i1⟩, hi1, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hu
  cases Result.ok_injective hu
  obtain ⟨h1, h2⟩ := intern_leases hi1
  exact ⟨by rw [h1, arena_default_leases ha], by rw [h2, interner_default_leases hi]⟩

/-- `Input::new` establishes full `Rep` at `K.init` with empty ghost rows and marks. -/
theorem rep_init {threads : Leap.Statement.NonZeroUsize} {s : parse.Input} {ctr : Nat}
    (hcall : parse.Input.new threads = .ok s) :
    Rep s Model.K.init ⟨fun _ => none, []⟩ ctr := by
  obtain ⟨terms, env, notFailed, noTx, noUndo, views, nameMap, levelMap, exprMap, cached, packageHolder,
    baseHolder, noStores, noJobs, literals, fingerprints, notRecording⟩ := input_new_rep hcall
  obtain ⟨keys, shape, compact, notWriting, noDeclsLedger, noNamesLedger, nameLease, keyLease,
    savedUndo, nameFlat, keyFlat⟩ := env_new_rep env
  obtain ⟨store, levelWF, inst, noTerms, onlyZero⟩ := terms_new_invariants terms
  obtain ⟨packedLease, extraLease, argsLease, maskLease, natsLease, strsLease, freeLease,
    headsLease, prevLease, levelsLease, mapLease, packedFlat, extraFlat, argsFlat, maskFlat,
    natsFlat, strsFlat, freeFlat, levelsFlat, mapFlat, hints, base, hintBases⟩ := terms_new_rep terms
  obtain ⟨decls, nameMapFlat, internFlat, declsFlat, -⟩ := initEnvMaps env
  have live := initLiveEnv (t := s.t) env keys.tables
  have names : TermNamesIn s.t s.env.names := by
    constructor
    · intro i u read
      rw [onlyZero i] at read
      by_cases zero : i = 0
      · simp only [inputNewSrcLevels, zero, ↓reduceIte] at read
        cases read
        trivial
      · simp [inputNewSrcLevels, zero] at read
    · intro i term read
      rw [noTerms i] at read
      cases read
  have phys : RepPhys s (fun _ => none) := by
    refine ⟨⟨live.table, keys, ⟨store, levelWF, inst⟩, names, ?_, ?_, ?_,
      ⟨packedFlat, extraFlat, argsFlat, maskFlat, natsFlat, strsFlat, freeFlat, levelsFlat,
        mapFlat, nameFlat, keyFlat, nameMapFlat, internFlat, declsFlat⟩,
      ⟨hints, base⟩, compact,
      ⟨noDeclsLedger, noNamesLedger, nameLease, keyLease, packedLease, extraLease, argsLease,
        maskLease, natsLease, strsLease, freeLease, headsLease, prevLease, levelsLease, mapLease, savedUndo⟩,
      input_new_depsTail hcall, hintBases⟩, shape, live⟩
    all_goals simp [EnvNamesIn, EnvHandlesIn, QuotKindValid]
  have rows : RepRows s Model.K.init ⟨fun _ => none, []⟩ := by
    refine ⟨live.table, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Model.K.init, Model.allRows, Model.logical, DeclIdentityOK, SafeBlockRefs]
  have marks : RepMarks s Model.K.init ⟨fun _ => none, []⟩ ctr := by
    refine ⟨?_, views, ⟨nameMap, levelMap, exprMap⟩, noTx, ?_, ?_, env_new_journaled env,
      ?_, ?_, ?_, fun _ => noUndo, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | (simp [Model.K.init]; done)
      | (constructor <;> simp [Model.K.init])
  have caches : RepCaches s ⟨fun _ => none, []⟩ := by
    have dc : DeclsClosed s.t s.env := by
      refine ⟨shape, ?_, ?_, ?_, ?_⟩ <;> intro m d hd <;>
        exact absurd (Result.ok_injective ((decls m).symm.trans hd)) (by simp)
    refine ⟨cached, packageHolder, baseHolder, ?_, ?_, input_new_entryPhys hcall, literals,
      ⟨fun h => by
        obtain ⟨k, d, -, -, hd⟩ := literals.cached h `Nat (by decide)
        exact absurd (Result.ok_injective ((decls k).symm.trans hd)) (by simp),
       fun e x hm hc => by
        have hsp := literals.memo e `Nat hm ⟨e, .root, .inr ⟨⟨x, hc⟩, by decide⟩⟩
        obtain ⟨k, d, -, -, hd⟩ := hsp
        exact absurd (Result.ok_injective ((decls k).symm.trans hd)) (by simp)⟩,
      NatLiteralVisibleOK.of_idle_literals views.current literals,
      dc, fingerprints, ⟨notRecording, notWriting⟩⟩
    all_goals simp [noStores]
  have jobs : RepJobs s Model.K.init ⟨fun _ => none, []⟩ := by
    apply RepJobs.of_empty noJobs
    constructor <;> simp [noJobs, Model.K.init, deferredIndices]
  exact ⟨notFailed, rfl, phys, rows, marks, caches, jobs⟩

private theorem nameKeyDenotes_mono {k k' : Nat → Option env.NameKey}
    (hx : ∀ i x, k i = some x → k' i = some x) {n : U32} {sp : Lean.Name} (h : NameKeyDenotes k n sp) :
    NameKeyDenotes k' n sp := by
  induction h with
  | root hk => exact .root (hx _ _ hk)
  | str hk hu _ ih => exact .str (hx _ _ hk) hu ih
  | num hk _ ih => exact .num (hx _ _ hk) ih

/-- `str_name` preserves `RepPhysFailed`, `RepPhys`, `RepMarks`, `RepCaches`, `RepCachesFailed`,
`RepJobs`, `ArenasExtend`, and establishes `DenotesName` for the returned handle. -/
theorem rep_phys_strName {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {pfx res : U32} {part : Str} {nmPfx : Model.Name} {partStr : String}
    (hp : RepPhysFailed s rows) (hstr : strToUTF8? part = some partStr)
    (hpfx : DenotesName s pfx nmPfx)
    (hcall : parse.Input.str_name s pfx part = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧
    res.val < arenaLen s'.env.names ∧
    DenotesName s' res (.str nmPfx partStr) ∧
    (RepPhys s rows → RepPhys s' rows) := by
  have hcall' := hcall
  unfold parse.Input.str_name at hcall
  obtain ⟨⟨i, e'⟩, hs, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  have hpre : pfx.val < arenaLen s.env.names := by
    obtain ⟨k, hk⟩ : ∃ k, arenaCell s.env.name_keys pfx.val = some k := by
      cases hpfx <;> exact ⟨_, ‹_›⟩
    rw [hp.keys.tables.2.2.1]
    exact hp.keys.tables.2.1.some_lt hk
  obtain ⟨hk', hxN, hxK, hcell, hlt, -⟩ := str_name_keys hp.keys hp.compactNone hpre ⟨_, hstr⟩ hs
  obtain ⟨nms, nks, nmap, nint, ncache, nled, nlab, he', hcache, hbk⟩ := str_name_frame hp.compactNone hs
  have hdecl : e'.decls = s.env.decls := by rw [he']
  have hcache' : e'.checking_cache = s.env.checking_cache ∨ e'.checking_cache = none := by rw [he']; exact hcache
  have hcomp : e'.compact_name_intern = none := by rw [he']; exact hp.compactNone
  have hpreN : NamesPrefix s.env e' :=
    ⟨arenaVals_prefix_of_extends hp.keys.tables.1 hk'.tables.1 hxN,
      arenaVals_prefix_of_extends hp.keys.tables.2.1 hk'.tables.2.1 hxK⟩
  have hun : InputUnpacked { s with env := e' } :=
    InputUnpacked.of_backing hp.unpacked hbk (by simp [TermsBackingKept])
  have hul : Unleased { s with env := e' } :=
    Unleased.of_backing hp.unleased hbk (by simp [TermsBackingKept])
  have hpf : RepPhysFailed { s with env := e' } rows :=
    { envRows := hp.envRows.kept ⟨hdecl, hcache'⟩
      keys := hk'
      terms := hp.terms
      termNames := termNamesIn_mono_names hp.keys.tables.1 hk'.tables.1 hp.termNames hpreN
      envNames := envNamesIn_mono_names hp.keys.tables.1 hk'.tables.1 hp.envNames hpreN
      envHandles := hp.envHandles
      quotValid := hp.quotValid
      unpacked := hun
      freshBase := hp.freshBase
      compactNone := hcomp
      unleased := hul
      depsTail := hp.depsTail
      hintBasesUnpacked := hp.hintBasesUnpacked }
  refine ⟨hpf, ⟨Layered.Check.TermsPrefix.refl _, hpreN, TermArenasExtend.refl _, ArenaExtends.refl _, hxN, hxK⟩, hlt,
    .str hcell hstr (nameKeyDenotes_mono hxK hpfx), fun hr => ⟨hpf, ?_, ?_⟩⟩
  · intro n d hd hpart
    rw [hdecl] at hd
    exact hr.partialShape n d hd hpart
  · exact (input_str_name_sound hp.keys.tables hp.compactNone hr.live hcall').2.2.2.2.2.2.2.1

/-- `num_name` preserves `RepPhysFailed`/`RepPhys` and establishes `DenotesName` for `.num`. -/
theorem rep_phys_numName {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {pfx res : U32} {num : num_bigint.biguint.BigUint} {nmPfx : Model.Name}
    (hp : RepPhysFailed s rows) (hpfx : DenotesName s pfx nmPfx)
    (hcall : parse.Input.num_name s pfx num = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧
    res.val < arenaLen s'.env.names ∧
    DenotesName s' res (.num nmPfx num.val) ∧
    (RepPhys s rows → RepPhys s' rows) := by
  have hcall' := hcall
  unfold parse.Input.num_name at hcall
  obtain ⟨⟨i, e'⟩, hs, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  have hpre : pfx.val < arenaLen s.env.names := by
    obtain ⟨k, hk⟩ : ∃ k, arenaCell s.env.name_keys pfx.val = some k := by
      cases hpfx <;> exact ⟨_, ‹_›⟩
    rw [hp.keys.tables.2.2.1]
    exact hp.keys.tables.2.1.some_lt hk
  obtain ⟨hk', hxN, hxK, hcell, hlt, -⟩ := num_name_keys hp.keys hp.compactNone hpre hs
  obtain ⟨nms, nks, nmap, nint, ncache, nled, nlab, he', hcache, hbk⟩ := num_name_frame hp.compactNone hs
  have hdecl : e'.decls = s.env.decls := by rw [he']
  have hcache' : e'.checking_cache = s.env.checking_cache ∨ e'.checking_cache = none := by rw [he']; exact hcache
  have hcomp : e'.compact_name_intern = none := by rw [he']; exact hp.compactNone
  have hpreN : NamesPrefix s.env e' :=
    ⟨arenaVals_prefix_of_extends hp.keys.tables.1 hk'.tables.1 hxN,
      arenaVals_prefix_of_extends hp.keys.tables.2.1 hk'.tables.2.1 hxK⟩
  have hun : InputUnpacked { s with env := e' } :=
    InputUnpacked.of_backing hp.unpacked hbk (by simp [TermsBackingKept])
  have hul : Unleased { s with env := e' } :=
    Unleased.of_backing hp.unleased hbk (by simp [TermsBackingKept])
  have hpf : RepPhysFailed { s with env := e' } rows :=
    { envRows := hp.envRows.kept ⟨hdecl, hcache'⟩
      keys := hk'
      terms := hp.terms
      termNames := termNamesIn_mono_names hp.keys.tables.1 hk'.tables.1 hp.termNames hpreN
      envNames := envNamesIn_mono_names hp.keys.tables.1 hk'.tables.1 hp.envNames hpreN
      envHandles := hp.envHandles
      quotValid := hp.quotValid
      unpacked := hun
      freshBase := hp.freshBase
      compactNone := hcomp
      unleased := hul
      depsTail := hp.depsTail
      hintBasesUnpacked := hp.hintBasesUnpacked }
  refine ⟨hpf, ⟨Layered.Check.TermsPrefix.refl _, hpreN, TermArenasExtend.refl _, ArenaExtends.refl _, hxN, hxK⟩, hlt,
    .num hcell (nameKeyDenotes_mono hxK hpfx), fun hr => ⟨hpf, ?_, ?_⟩⟩
  · intro n d hd hpart
    rw [hdecl] at hd
    exact hr.partialShape n d hd hpart
  · exact (input_num_name_sound hp.keys.tables hp.compactNone hr.live hcall').2.2.2.2.2.2.2.1

/-- `level` preserves `RepPhysFailed`/`RepPhys` and grows `s.t` monotonically. -/
theorem rep_phys_level {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {u : level_ast.Univ} {res : U32}
    (hp : RepPhysFailed s rows) (hu : UnivNamesIn (arenaLen s.env.names) u)
    (hcall : parse.Input.level s u = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    res.val < arenaLen s'.t.u.levels ∧
    (RepPhys s rows → RepPhys s' rows) := by
  obtain ⟨t', ht, rfl, hsc, hbk⟩ := input_level_frame hcall
  obtain ⟨hpo, hnm, hpre, hlt⟩ := terms_level_phys_frame hp.terms hp.termNames hu ht
  obtain ⟨u', rfl⟩ : ∃ u', t' = { s.t with u := u' } := by
    unfold term.Terms.level at ht
    obtain ⟨⟨i, u'⟩, -, ht⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ht
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
    exact ⟨u', rfl⟩
  have hlen : arenaLen s.t.u.levels ≤ arenaLen u'.levels := by
    rw [← arenaVals_length hp.terms.levels.mem, ← arenaVals_length hpo.levels.mem]
    exact hpre.levels.length_le
  have hun : InputUnpacked { s with t := { s.t with u := u' } } :=
    InputUnpacked.of_backing hp.unpacked ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hbk
  have hul : Unleased { s with t := { s.t with u := u' } } :=
    Unleased.of_backing hp.unleased ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hbk
  have hpf : RepPhysFailed { s with t := { s.t with u := u' } } rows := by
    reframe hp using [@Nat.lt_of_lt_of_le] with [hpo, hnm, hun, hul, hlen]
  have hext := arenasExtend_of_prefix_wf hp hpf hpre ⟨List.prefix_refl _, List.prefix_refl _⟩
  refine ⟨hpf, hext, rfl, hlt, fun hr => ?_⟩
  reframe hr using [@Nat.lt_of_lt_of_le] with [hpf, hlen]

/-- `node` preserves `RepPhysFailed`/`RepPhys` and grows `s.t` monotonically. -/
theorem rep_phys_node {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {nd : expr_ast.Node} {res : U32}
    (hp : RepPhysFailed s rows) (hnd : NodeNamesIn (arenaLen s.env.names) nd)
    (hcall : parse.Input.node s nd = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    res.val < termLen s'.t.scope ∧
    (RepPhys s rows → RepPhys s' rows) := by
  obtain ⟨t', ht, rfl, hu', hbk⟩ := input_node_frame hcall
  obtain ⟨hpo, hnm, hpre, hlt⟩ := terms_node_phys_frame hp.terms hp.termNames hnd ht
  obtain ⟨-, hx, -, -⟩ := terms_node_store_ok hp.terms.store ht
  obtain ⟨sc, rfl⟩ : ∃ sc, t' = { s.t with scope := sc } := by
    unfold term.Terms.node at ht
    obtain ⟨⟨o, sc⟩, -, ht⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ht
    obtain ⟨_, _, ht⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ht
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
    exact ⟨sc, rfl⟩
  have hlen : termLen s.t.scope ≤ termLen sc :=
    termLen_le_of_prefix hp.terms.store.terms.store hpo.store.terms.store hpre
  have hcells : ∀ i x, termCell s.t.scope i = some x → termCell sc i = some x := hx.cells
  have hun : InputUnpacked { s with t := { s.t with scope := sc } } :=
    InputUnpacked.of_backing hp.unpacked ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hbk
  have hul : Unleased { s with t := { s.t with scope := sc } } :=
    Unleased.of_backing hp.unleased ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hbk
  have hfb : sc.hints.packed = none ∧ sc.base_len = 0#usize := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpk, hbl, -⟩ := hbk
    exact ⟨hpk.trans hp.freshBase.1, hbl.trans hp.freshBase.2⟩
  have hpf : RepPhysFailed { s with t := { s.t with scope := sc } } rows := by
    obtain ⟨heads, previous⟩ := hbk.hintBasesUnpacked hp.hintBasesUnpacked
    reframe hp using [@Nat.lt_of_lt_of_le, @RawTermDenotes.mono] with
      [hpo, hnm, hun, hul, hlen, hcells, hfb, heads, previous]
  have hext := arenasExtend_of_prefix_wf hp hpf hpre ⟨List.prefix_refl _, List.prefix_refl _⟩
  refine ⟨hpf, hext, rfl, hlt, fun hr => ?_⟩
  reframe hr using [@Nat.lt_of_lt_of_le, @RawTermDenotes.mono] with [hpf, hlen, hcells]

/-! ### Cache maintenance and non-poisoning refused-query frames -/

private theorem poolEntry_of_same {s s' : parse.Input} {rows : U32 → Option env.Decl} {st : nbe.Store}
    (ht : s'.t = s.t) (he : s'.env = s.env) (hc : s'.context = s.context) (hj : s'.jobs = s.jobs)
    (hg : s'.generations = s.generations) (h : StorePoolEntryOK s rows st) : StorePoolEntryOK s' rows st := by
  have hpe : ∀ reader ctx, PoolEligible s' reader ctx → PoolEligible s reader ctx := by
    intro reader ctx hp
    cases hp with
    | captured => rw [he, hc]; exact .captured
    | queued hjm => rw [he]; exact .queued (hj ▸ hjm)
  unfold StorePoolEntryOK at h ⊢
  rw [ht, he, hg]
  rcases h with ⟨a, b, c⟩ | ⟨tag, a, b, c, d, e, f⟩
  · exact .inl ⟨a, b, c⟩
  · exact .inr ⟨tag, a, b, c, d, e, fun reader ctx hp hgen => f reader ctx (hpe _ _ hp) hgen⟩

/-- `forget_fingerprints` clears `s.fingerprints`, trivially preserving `FingerprintsValidFor`. -/
theorem rep_caches_forget_fingerprints {s s' : parse.Input} {g : RepGhost}
    (hc : RepCaches s g)
    (hcall : declaration.identical.Input.forget_fingerprints s = .ok s') :
    RepCaches s' g ∧ s'.t = s.t ∧ s'.env = s.env := by
  unfold declaration.identical.Input.forget_fingerprints at hcall
  obtain ⟨f, hf, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases Result.ok_injective hcall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp, hnlv, hdc, h8, h9⟩ := hc
  exact ⟨⟨h1, h2, h3, fun st hst => poolEntry_of_same (s := s) rfl rfl rfl rfl rfl (h4 st hst), h5, h6,
    ⟨h7.cached, h7.memo⟩, hsp, hnlv, hdc, FingerprintsValidFor.empty hf, h9⟩, rfl, rfl⟩

/-- `clear_checking_stores` empties `s.stores` and resets `s.package_verdicts`, preserving
`RepCaches` (and `RepCachesFailed`). -/
theorem rep_caches_clear_checking_stores {s s' : parse.Input} {g : RepGhost}
    (hc : RepCaches s g)
    (hcall : parse.transaction.Input.clear_checking_stores s = .ok s') :
    RepCaches s' g ∧ s'.stores.val = [] ∧ s'.t = s.t ∧ s'.env = s.env := by
  unfold parse.transaction.Input.clear_checking_stores at hcall
  obtain ⟨v, hv, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨hm, hhm, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold alloc.vec.Vec.clear at hv
  cases Result.ok_injective hv
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhm
  cases Result.ok_injective hhm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp, hnlv, hdc, h8, h9⟩ := hc
  refine ⟨⟨h1, fun _ _ m hmem => by simp [KernelModel.FiniteMap.empty] at hmem, h3,
    fun st hst => by simp [alloc.vec.Vec.new] at hst, fun st hst => by simp [alloc.vec.Vec.new] at hst, h6,
    ⟨h7.cached, h7.memo⟩, hsp, hnlv, hdc, h8.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, h9⟩,
    rfl, rfl, rfl⟩

/-- `release_checking_memory` preserves `RepPhys`, `RepCaches`, and leaves `t`/`env` unchanged
(under `InputUnpacked`, `trim_decoded_pages` is a no-op). -/
theorem rep_phys_releaseMem {s s' : parse.Input} {g : RepGhost}
    (hp : RepPhys s g.rows) (hc : RepCaches s g)
    (hcall : parse.Input.release_checking_memory s = .ok (.Ok (), s')) :
    RepPhys s' g.rows ∧ RepCaches s' g ∧ ArenasExtend s s' := by
  unfold parse.Input.release_checking_memory at hcall
  obtain ⟨r, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | Ok u =>
    simp only at hcall
    obtain ⟨b, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    split at hcall
    · obtain ⟨i, hi, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨s1, hs1, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hfr := Layered.Session.release_loop_frame s 0#usize i hi
      have hu : InputUnpacked i := by
        have h0 : InputUnpacked { i with stores := s.stores } := by rw [hfr]; exact hp.core.unpacked
        exact h0
      obtain rfl : i = s1 := (trim_decoded_pages_unpacked hu hs1).symm
      have hp0 : RepPhys { i with stores := s.stores } g.rows := by rw [hfr]; exact hp
      have hc0 : RepCaches { i with stores := s.stores } g := by rw [hfr]; exact hc
      have hFpa : FingerprintsAgree { i with stores := s.stores } i :=
        ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
         fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact hd⟩
      have hrel := release_loop_pool hi
      obtain ⟨cached, pkg, base, pool, -, entry, lit, spSafe, natVis, dc, fps, cst⟩ := hc0
      refine ⟨?_, ⟨?_, ?_, ?_, fun st hst => ?_, fun st hst => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · reframe_rep hp0 with [ArenasExtend.refl i, hFpa]
      · reframe_rep cached with [ArenasExtend.refl i, hFpa]
      · reframe_rep pkg with [ArenasExtend.refl i, hFpa]
      · reframe_rep base with [ArenasExtend.refl i, hFpa]
      · have h0 := PoolReleased.entries hrel pool st hst
        reframe_rep h0 with [ArenasExtend.refl i, hFpa]
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hst
        obtain ⟨old, -, run⟩ := hrel.2 k _ (List.getElem?_eq_getElem hk)
        exact storePhysOK_release_values run
      · reframe_rep entry with [ArenasExtend.refl i, hFpa]
      · reframe_rep lit with [ArenasExtend.refl i, hFpa]
      · exact spSafe
      · exact natVis
      · exact dc
      · reframe_rep fps with [ArenasExtend.refl i, hFpa]
      · reframe_rep cst with [ArenasExtend.refl i, hFpa]
      · have h0 : ArenasExtend { i with stores := s.stores } i := ArenasExtend.refl i
        rw [hfr] at h0
        exact h0
    · obtain ⟨_, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases (Prod.mk.inj (Result.ok_injective hcall)).1

/-- `take_large_checking_release` only resets `large_checking_release`, preserving `Rep` and `RepFailed`. -/
theorem rep_take_large_checking_release {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {b : Bool}
    (hcall : parse.Input.take_large_checking_release s = .ok (b, s')) :
    (Rep s k g ctr → Rep s' k g ctr) ∧ (RepFailed s k g ctr → RepFailed s' k g ctr) := by
  unfold parse.Input.take_large_checking_release core.mem.take Bool.Insts.CoreDefaultDefault at hcall
  simp only [core.default.DefaultBool.default, bind_ok] at hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  have hFpa : FingerprintsAgree s { s with large_checking_release := false } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact hd⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
    · reframe_rep h3 with [ArenasExtend.refl s, hFpa]
    · reframe_rep h4 with [ArenasExtend.refl s, hFpa]
    · reframe_rep h5 with [ArenasExtend.refl s, hFpa]
    · reframe_rep h6 with [ArenasExtend.refl s, hFpa]
    · reframe_rep h7 with [ArenasExtend.refl s, hFpa]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · reframe_rep h3 with [ArenasExtend.refl s, hFpa]
    · reframe_rep h4 with [ArenasExtend.refl s, hFpa]
    · reframe_rep h5 with [ArenasExtend.refl s, hFpa]
    · reframe_rep h6 with [ArenasExtend.refl s, hFpa]

/-- Extending the term arenas keeps the caller's caches and pending jobs valid. -/
theorem term_growth_caches_jobs {s : parse.Input} {t' : term.Terms}
    {k : Model.K} {g : RepGhost}
    (live : EnvOK s.t s.env synthetic.Context.LIVE g.rows)
    (old : TermsPhysOK s.t) (new : TermsPhysOK t')
    (hc : RepCaches s g) (hj : RepJobs s k g)
    (hext : ArenasExtend s { s with t := t' }) :
    RepCaches { s with t := t' } g ∧ RepJobs { s with t := t' } k g := by
  let s' : parse.Input := { s with t := t' }
  have hwS := old.store.terms
  have hwT := new.store.terms
  have hlen : termLen s.t.scope ≤ termLen t'.scope := termLen_le_of_prefix hwS.store hwT.store hext.1
  have hcells : ∀ i x, termCell s.t.scope i = some x → termCell t'.scope i = some x := hext.2.2.1.cells
  have hFpa : FingerprintsAgree s s' :=
    FingerprintsAgree.of_arenaExtends hext.2.2.1 hext.2.2.2.1 hext.2.2.2.2.2
      (fun n d hd => by rw [declaration_identity_congr (a := s') (b := s) n rfl rfl rfl rfl]; exact hd)
  have hcells' : ∀ i x, termCell s.t.scope i = some x → termCell s'.t.scope i = some x := hcells
  have hlenL : arenaLen s.t.u.levels ≤ arenaLen t'.u.levels := by
    rw [← arenaVals_length hwS.levelsWF, ← arenaVals_length hwT.levelsWF]; exact hext.1.levels.length_le
  have hLv : ∀ {r : Nat}, r < arenaLen s.t.u.levels → r < arenaLen s'.t.u.levels :=
    fun h => Nat.lt_of_lt_of_le h hlenL
  have hLt : ∀ {r : Nat}, r < termLen s.t.scope → r < termLen s'.t.scope :=
    fun h => Nat.lt_of_lt_of_le h hlen
  have hLc : ∀ i x, arenaCell s.t.u.levels i = some x → arenaCell s'.t.u.levels i = some x := hext.2.2.2.1
  have hNM : ∀ {ctx : synthetic.Context} {m : U32}, NativeMatch s.t s.env ctx m → NativeMatch s'.t s'.env ctx m :=
    fun h => NativeMatch.mono_ctx hext.2.2.1 hext.2.2.2.1 (IndexExtends.refl _) (IndexExtends.refl _)
      (fun _ _ h => h) (fun _ _ h => h) h
  constructor
  · have hpe : ∀ reader ctx, PoolEligible s' reader ctx → PoolEligible s reader ctx := by
      intro reader ctx hpl
      cases hpl with
      | captured => exact .captured
      | queued hjm => exact .queued hjm
    have hgrow : ∀ {key : nbe.Known} {vs : NativeVerdicts}, HolderOK s.t s.env key vs → HolderOK s'.t s'.env key vs :=
      fun h => HolderOK.grow h hext.2.2.1 hext.2.2.2.1 (IndexExtends.refl _) (IndexExtends.refl _)
        (fun _ d h => ⟨d, h, RowKept.refl d⟩)
    obtain ⟨cached, pkg, base, pool, pphys, entry, lit, spSafe, natVis, dc, fps, cst⟩ := hc
    have hrec : s.recording_deps = false := entry.1.2.1
    have hrec' : s'.recording_deps = false := hrec
    have hcl : ClosedB (Declared s) (termCell s.t.scope) s.dependencies ([] : List U32) := by
      have h := entry.1.2.2
      unfold DepClosed at h
      rw [hrec] at h
      exact h
    refine ⟨?_, hgrow pkg, hgrow base, fun st hst => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · reframe cached using [@RawTermDenotes.mono, @hNM, @hLv] with [hext, hFpa, hcells']
    · rcases pool st hst with ⟨hgen, hhold, hvals⟩ | ⟨tag, hsgen, hdead, hle, hhold, hnamed, hreaders⟩
      · exact .inl ⟨hgen, hgrow hhold, hvals⟩
      · refine .inr ⟨tag, hsgen, hdead, hle, hgrow hhold, hnamed, fun reader ctx helig hg => ?_⟩
        obtain ⟨heq, jobRows, G, hrows, hckn, hcE, hcinv, hcloc⟩ := hreaders reader ctx (hpe _ _ helig) hg
        subst heq
        have hcE' : EnvOK t' reader tag jobRows := hcE.grow hext.2.2.1 hwS.levelsWF hwT.levelsWF hext.2.2.2.1
        have hX : Layered.Nbe.WorldExtends (staticWorld s.t reader tag tag.known)
            (staticWorld t' reader tag tag.known) :=
          staticWorld_extends_grow hdead hcE hcE' hext.2.2.1 hext.2.2.2.1 (fun _ _ h => h) (fun _ _ h => h)
            (fun _ _ h => h)
        exact ⟨rfl, jobRows, G, hrows, hckn, hcE', hcinv.mono_world hX (fun _ _ _ h => h), hcloc⟩
    · intro st hst
      reframe (pphys st hst) using [@RawTermDenotes.mono, @hLt, @hLc] with [hext, hcells']
    · refine ⟨⟨?_, hrec', ?_⟩, entry.2⟩
      · reframe entry.1.1 using [@RawTermDenotes.mono, @hNM, @hLv, @hLt, @hLc] with [hext, hFpa, hcells']
      · unfold DepClosed
        rw [hrec']
        refine ⟨fun u x hmk hx => ?_, fun u hmk => ?_, hcl.tail⟩
        · obtain ⟨y, hy⟩ := (hcl.present _ hmk).resolve_left (by simp)
          rw [hcells' _ _ hy] at hx
          cases hx
          exact hcl.closed _ _ hmk hy
        · obtain ⟨y, hy⟩ := (hcl.present _ hmk).resolve_left (by simp)
          exact .inr ⟨y, hcells' _ _ hy⟩
    · refine ⟨lit.cached, fun root nm hdep hlit => lit.memo root nm hdep ?_⟩
      have hm0 : MarkedB s.dependencies root := by
        have h := hdep
        unfold DepMarked at h
        rw [hrec'] at h
        exact h
      have key : ∀ e, NodeBelow (termCell s'.t.scope) root e →
          MarkedB s.dependencies e ∧ NodeBelow (termCell s.t.scope) root e := by
        intro e h
        induction h with
        | root => exact ⟨hm0, .root⟩
        | child _ hx hc ih =>
          obtain ⟨hmk, hbo⟩ := ih
          obtain ⟨y, hy⟩ := (hcl.present _ hmk).resolve_left (by simp)
          rw [hcells' _ _ hy] at hx
          cases hx
          rcases hcl.closed _ _ hmk hy with habs | ⟨-, hch⟩
          · simp at habs
          · exact ⟨hch _ hc, .child hbo hy hc⟩
      obtain ⟨e, hbe, hlitE⟩ := hlit
      obtain ⟨hmk, hbo⟩ := key e hbe
      obtain ⟨y, hy⟩ := (hcl.present _ hmk).resolve_left (by simp)
      refine ⟨e, hbo, ?_⟩
      rw [hcells' _ _ hy] at hlitE
      rw [hy]
      exact hlitE
    · refine ⟨fun hflag nm hnm => ?_, fun e x hdep hcell => ?_⟩
      · obtain ⟨text, h, d, hsp', hcell, hspell, hdecl, hu, hp', hden⟩ := spSafe.1 hflag nm hnm
        exact ⟨text, h, d, hsp', hcell, hspell, hdecl, hu, hp', hden⟩
      · have hm0 : MarkedB s.dependencies e := by
          unfold DepMarked at hdep; rw [hrec'] at hdep; exact hdep
        obtain ⟨y, hy⟩ := (hcl.present _ hm0).resolve_left (by simp)
        rw [hcells' _ _ hy] at hcell; cases hcell
        exact spSafe.2 e x (by unfold DepMarked; rw [hrec]; exact hm0) hy
    · refine natVis.of_transport (ArenaExtends.refl _) (fun _ h => h) (fun e n hdep hcell => ?_)
        (fun _ d hd => ⟨d, hd⟩) (fun _ _ _ hv => hv)
      have hm0 : MarkedB s.dependencies e := by
        unfold DepMarked at hdep; rw [hrec'] at hdep; exact hdep
      obtain ⟨y, hy⟩ := (hcl.present _ hm0).resolve_left (by simp)
      rw [hcells' _ _ hy] at hcell; cases hcell
      exact hy
    · exact dc.grow live hext.2.2.1
    · exact fps.mono hFpa
    · reframe cst using [@RawTermDenotes.mono, @hNM, @hLv] with [hext, hFpa, hcells']
  · reframe hj using [@DenotesRow.mono, @DenotesSig.mono, @DenotesRule.mono, @DenotesKind.mono,
      @DenotesTerm.mono, @DenotesLevel.mono, @DenotesName.mono, @ExprFp.mono, @List.Forall₂.imp,
      @RawTermDenotes.mono, @hNM, @hLv] with [hext, hFpa, hcells']

/-- Non-poisoning refused query physical frame:
updating `s.t` to `t'` satisfying `TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧ TermsPrefix s.t t'`
(and unpacked/unleased/freshBase) preserves `RepPhys`, `RepMarks`, `RepCaches`, and `RepJobs`
without rewinding. -/
theorem rep_phys_after_refused_query {s : parse.Input} {t' : term.Terms}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hp : RepPhys s g.rows) (hm : RepMarks s k g ctr) (hc : RepCaches s g) (hj : RepJobs s k g)
    (ht' : TermsPhysOK t') (hn' : TermNamesIn t' s.env.names) (hpre : TermsPrefix s.t t')
    (hunp : InputUnpacked { s with t := t' })
    (hfb : t'.scope.hints.packed = none ∧ t'.scope.base_len = 0#usize)
    (hunl : Unleased { s with t := t' })
    (hintBases : HintBasesUnpacked t'.scope.hints) :
    let s' := { s with t := t' }
    RepPhys s' g.rows ∧ RepMarks s' k g ctr ∧ RepCaches s' g ∧ RepJobs s' k g := by
  intro s'
  have hwS := hp.core.terms.store.terms
  have hwT := ht'.store.terms
  have hpf : RepPhysFailed s' g.rows :=
    ⟨hp.core.envRows, hp.core.keys, ht', hn', hp.core.envNames,
      envHandlesIn_mono_terms hwS.store hwT.store hwS.levelsWF hwT.levelsWF hp.core.envHandles hpre,
      hp.core.quotValid, hunp, hfb, hp.core.compactNone, hunl, hp.core.depsTail, hintBases⟩
  have hext : ArenasExtend s s' := arenasExtend_of_prefix_wf hp.core hpf hpre ⟨List.prefix_refl _, List.prefix_refl _⟩
  have hlen : termLen s.t.scope ≤ termLen t'.scope := termLen_le_of_prefix hwS.store hwT.store hpre
  have hcells : ∀ i x, termCell s.t.scope i = some x → termCell t'.scope i = some x := hext.2.2.1.cells
  have hchain : ((g.marks.reverse.map (·.inpC.t)) ++ [t']).Pairwise TermsPrefix := by
    have h := hm.chain
    rw [List.pairwise_append] at h ⊢
    exact ⟨h.1, List.pairwise_singleton _ _, fun x hx y hy => by
      rw [List.mem_singleton] at hy
      subst hy
      exact (h.2.2 x hx s.t (List.mem_singleton_self _)).trans hpre⟩
  have hcells' : ∀ i x, termCell s.t.scope i = some x → termCell s'.t.scope i = some x := hcells
  have hlenL : arenaLen s.t.u.levels ≤ arenaLen t'.u.levels := by
    rw [← arenaVals_length hwS.levelsWF, ← arenaVals_length hwT.levelsWF]; exact hpre.levels.length_le
  have hLv : ∀ {r : Nat}, r < arenaLen s.t.u.levels → r < arenaLen s'.t.u.levels :=
    fun h => Nat.lt_of_lt_of_le h hlenL
  obtain ⟨caches, jobs⟩ :=
    term_growth_caches_jobs hp.live hp.core.terms ht' hc hj hext
  refine ⟨?_, ?_, caches, jobs⟩
  · reframe hp using [@Nat.lt_of_lt_of_le, @RawTermDenotes.mono, @hLv] with [hpf, hlen, hcells, hcells']
  · reframe hm using [] with [hchain]

theorem rep_after_term_builder {s : parse.Input} {t' : term.Terms}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hpf' : RepPhysFailed { s with t := t' } g.rows)
    (hext : ArenasExtend s { s with t := t' }) :
    (RepFailed s k g ctr → RepFailed { s with t := t' } k g ctr) ∧
    (Rep s k g ctr → Rep { s with t := t' } k g ctr) := by
  let s' : parse.Input := { s with t := t' }
  have hholder : ∀ {key : nbe.Known} {vs : NativeVerdicts},
      HolderOK s.t s.env key vs → HolderOK s'.t s'.env key vs := fun h =>
    h.grow hext.2.2.1 hext.2.2.2.1 (IndexExtends.refl _) (IndexExtends.refl _)
      (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)
  constructor
  · rintro ⟨htf, hkf, -, hrf, hm, hcf⟩
    have hchain : ((g.marks.reverse.map (·.inpC.t)) ++ [t']).Pairwise TermsPrefix := by
      have h := hm.chain
      rw [List.pairwise_append] at h ⊢
      exact ⟨h.1, List.pairwise_singleton _ _, fun x hx y hy => by
        rw [List.mem_singleton] at hy; subst hy
        exact (h.2.2 x hx s.t (List.mem_singleton_self _)).trans hext.1⟩
    refine ⟨htf, hkf, hpf',
      fun r hr => let ⟨h, raw, h1, h2⟩ := hrf r hr; ⟨h, raw, h1, DenotesRow.mono hext h2⟩,
      { hm with views := hm.views.congr rfl rfl, chain := hchain },
      ⟨hholder hcf.baseHolder, hcf.constant⟩⟩
  · rintro ⟨htf, hkf, hp, hrows, hm, hc, hj⟩
    obtain ⟨hp', hm', hc', hj'⟩ := rep_phys_after_refused_query hp hm hc hj
      hpf'.terms hpf'.termNames hext.1 hpf'.unpacked hpf'.freshBase hpf'.unleased hpf'.hintBasesUnpacked
    have hrows' : RepRows s' k g := hrows.of_arenasExtend hext hrows.envRows
    exact ⟨htf, hkf, hp', hrows', hm', hc', hj'⟩

/-! ### What each component of `Rep` becomes across a checkpoint, a commit and a rollback -/

private theorem mentionsName_mono {t t' : term.Terms}
    (hc : ∀ i x, termCell t.scope i = some x → termCell t'.scope i = some x) {e m : U32}
    (h : MentionsName t e m) : MentionsName t' e m := by
  induction h with
  | const h => exact .const (hc _ _ h)
  | appL h _ ih => exact .appL (hc _ _ h) ih
  | appR h _ ih => exact .appR (hc _ _ h) ih
  | lamT h _ ih => exact .lamT (hc _ _ h) ih
  | lamB h _ ih => exact .lamB (hc _ _ h) ih
  | piT h _ ih => exact .piT (hc _ _ h) ih
  | piB h _ ih => exact .piB (hc _ _ h) ih
  | letT h _ ih => exact .letT (hc _ _ h) ih
  | letV h _ ih => exact .letV (hc _ _ h) ih
  | letB h _ ih => exact .letB (hc _ _ h) ih
  | projOwner h => exact .projOwner (hc _ _ h)
  | projArg h _ ih => exact .projArg (hc _ _ h) ih

/-- `checkpoint_after_flush` keeps the physical representation, over arenas holding the same values. -/
theorem rep_phys_checkpoint {s s' : parse.Input} {rows : U32 → Option env.Decl} {owner : Option U64}
    {cp : parse.transaction.Checkpoint} (hp : RepPhys s rows)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    RepPhys s' rows ∧ ArenasExtend s s' ∧ ArenasExtend s' s := by
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, -, -, -, -, -, -, rfl, rfl⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, htN, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.core.terms hp.core.termNames hfz
  obtain ⟨hbk, -, hkF, hrF, hpsF, heF⟩ := env_begin_frame (rows := rows) hbeg
  obtain ⟨hag, hwN, hwK, -, -, -⟩ := env_begin_agrees hbeg hp.core.keys.tables.1 hp.core.keys.tables.2.1
  have hTB := terms_freeze_backing hfz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhp, hbl, -, -, -, -⟩ := hTB
  have hwS := hp.core.terms.store.terms
  have hwT := htP.store.terms
  have hlenN : arenaLen e.names = arenaLen s.env.names := by
    rw [← arenaVals_length hwN, ← arenaVals_length hp.core.keys.tables.1, hag.2.2.2.2.2.2.1]
  have hpreT : TermsPrefix s.t t :=
    ⟨by simp only [hTE.packed, List.prefix_refl], by simp only [hTE.extra, List.prefix_refl],
      by simp only [hTE.level_args, List.prefix_refl], by simp only [hTE.wide_masks, List.prefix_refl],
      by simp only [hTE.nats, List.prefix_refl], by simp only [hTE.strs, List.prefix_refl],
      by simp only [hLV, List.prefix_refl]⟩
  have hpreT' : TermsPrefix t s.t :=
    ⟨by simp only [hTE.packed, List.prefix_refl], by simp only [hTE.extra, List.prefix_refl],
      by simp only [hTE.level_args, List.prefix_refl], by simp only [hTE.wide_masks, List.prefix_refl],
      by simp only [hTE.nats, List.prefix_refl], by simp only [hTE.strs, List.prefix_refl],
      by simp only [hLV, List.prefix_refl]⟩
  have hpreN : NamesPrefix s.env e :=
    ⟨by simp only [hag.2.2.2.2.2.2.1, List.prefix_refl], by simp only [hag.2.2.2.2.2.2.2, List.prefix_refl]⟩
  have hpreN' : NamesPrefix e s.env :=
    ⟨by simp only [hag.2.2.2.2.2.2.1, List.prefix_refl], by simp only [hag.2.2.2.2.2.2.2, List.prefix_refl]⟩
  have hpf : RepPhysFailed { s with t := t, env := e, names := im, levels := im1, exprs := im2, transaction := some o, views := mv } rows :=
    ⟨hrF hp.core.envRows, hkF hp.core.keys, htP,
      ⟨fun i u hu => by rw [hlenN]; exact htN.levels i u hu, fun i nd hc => by rw [hlenN]; exact htN.nodes i nd hc⟩,
      by change EnvNamesIn rows (arenaLen e.names); rw [hlenN]; exact hp.core.envNames,
      envHandlesIn_mono_terms hwS.store hwT.store hwS.levelsWF hwT.levelsWF hp.core.envHandles hpreT,
      hp.core.quotValid, InputUnpacked.of_backing hp.core.unpacked hbk (terms_freeze_backing hfz),
      ⟨hhp.trans hp.core.freshBase.1, hbl.trans hp.core.freshBase.2⟩, hbk.2.2.2.2.2.2.2.2.2.1.trans hp.core.compactNone,
      Unleased.of_backing hp.core.unleased hbk (terms_freeze_backing hfz), hp.core.depsTail,
      (terms_freeze_backing hfz).hintBasesUnpacked hp.core.hintBasesUnpacked⟩
  have hlive : EnvOK t e synthetic.Context.LIVE rows :=
    heF t _ (hp.live.grow (hTE.symm.extends hwS.store hwT.store) hwS.levelsWF hwT.levelsWF
      (fun i x hx => (by rw [arenaCell_eq_vals hwT.levelsWF, hLV, ← arenaCell_eq_vals hwS.levelsWF]; exact hx)))
  exact ⟨⟨hpf, hpsF hp.partialShape, hlive⟩, arenasExtend_of_prefix_wf hp.core hpf hpreT hpreN,
    arenasExtend_of_prefix_wf hpf hp.core hpreT' hpreN'⟩

/-- With no view current, a name is declared exactly when the environment has its row. -/
private theorem declared_iff_get {inp : parse.Input} (hc : inp.views.current = none) (n : U32) :
    Declared inp n ↔ ∃ d, env.Environment.get inp.env n = Result.ok (.Ok d) := by
  unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
    parse.views.ModuleViews.visible
  simp only [hc, bind_ok, ↓reduceIte]

/-- `ModuleViews::begin` keeps the local views, the current view, the closures and every owner. -/
private theorem views_begin_fields {v mv : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = Result.ok (mark, mv)) :
    mv.local = v.local ∧ mv.current = v.current ∧ mv.closures = v.closures ∧
      (∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner v.owners n) ∧
      mark.current = v.current := by
  unfold parse.views.ModuleViews.begin at h
  simp only [lift, bind_ok] at h
  obtain ⟨m, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨m1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨m2, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨om, hom, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨m3, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨m4, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hfr, -⟩ := owner_begin_frame hom
  refine ⟨rfl, rfl, rfl, fun n => ?_, rfl⟩
  change storage.packed.OwnerMap.owner om n = _
  rw [hfr]
  rfl

/-- Spelling reads the environment's name map and declarations through lookups, and the views'
local map, current view, closures and owners. -/
private theorem spelling_agree {a b : parse.Input} (hE : EnvAgrees b.env a.env)
    (hloc : b.views.local = a.views.local) (hcur : b.views.current = a.views.current)
    (hcl : b.views.closures = a.views.closures)
    (how : ∀ n, storage.packed.OwnerMap.owner b.views.owners n = storage.packed.OwnerMap.owner a.views.owners n)
    (text : Str) : parse.views.Input.spelling b text = parse.views.Input.spelling a text := by
  have h1 := nameGet_agree hE text
  have h2 : ∀ n, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref b.env.decls) n =
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref a.env.decls) n :=
    fun n => lookupDeclInMap_agree hE n
  unfold nameGet at h1
  unfold parse.views.Input.spelling parse.views.Input.visible_constant env.Environment.impl.name_map
    env.Environment.impl.decls parse.views.ModuleViews.visible parse.views.ModuleViews.includes
    storage.Map.contains_key
  simp only [bind_ok, h1, h2, hloc, hcur, hcl, how]

/-- `IndexMap::begin` only opens a journal frame. -/
private theorem indexMap_begin_ok {P : U32 → Prop} {m m' : parse.IndexMap}
    (h : parse.IndexMap.begin m = Result.ok m') (hm : IndexMapOK P m) : IndexMapOK P m' := by
  unfold parse.IndexMap.begin at h
  obtain ⟨len, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨iu, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h; exact hm
  · dsimp only at h
    obtain ⟨v, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h; exact hm

private theorem pairwise_drop_last_mid {α : Type} {R : α → α → Prop} {L : List α} {x y z : α}
    (h : (L ++ [x] ++ [y]).Pairwise R) (htrans : ∀ a, R a y → R a z) : (L ++ [z]).Pairwise R := by
  rw [List.append_assoc, List.pairwise_append] at h
  obtain ⟨hL, -, hLy⟩ := h
  rw [List.pairwise_append]
  refine ⟨hL, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact htrans a (hLy a ha y (by simp))

/-- The caches `checkpoint_after_flush` keeps without reading the pool's readers or the fingerprints: the cached
context, the verdict holders, the pooled stores' handles, literal admission and the constant flags. -/
private theorem caches_checkpoint_fields {s s' : parse.Input} {g : RepGhost} {owner : Option U64}
    {cp : parse.transaction.Checkpoint} (hp : RepPhys s g.rows) (hc : RepCaches s g)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    Layered.Check.CachedContextOK s' ∧ HolderOK s'.t s'.env s'.package_verdicts.1 s'.package_verdicts.2 ∧
      HolderOK s'.t s'.env s'.base_verdicts.1 s'.base_verdicts.2 ∧
      (∀ st ∈ s'.stores.val, StorePhysOK st s'.t.scope s'.env.names) ∧ LiteralAdmission s' ∧
      (s'.recording_deps = false ∧ s'.env.written = none) := by
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, -, -, -, hvb, -, -, rfl, -⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.core.terms hp.core.termNames hfz
  obtain ⟨hbk, -⟩ := env_begin_frame (rows := g.rows) hbeg
  obtain ⟨hag, hwN, hwK, -, -, -⟩ := env_begin_agrees hbeg hp.core.keys.tables.1 hp.core.keys.tables.2.1
  obtain ⟨hloc, hcur, hcl, how, -⟩ := views_begin_fields hvb
  have hwS := hp.core.terms.store.terms
  have hwT := htP.store.terms
  have hxN : TermArenasExtend s.t.scope t.scope := hTE.symm.extends hwS.store hwT.store
  have hxL : ArenaExtends s.t.u.levels t.u.levels := fun i x hx => by
    rw [arenaCell_eq_vals hwT.levelsWF, hLV, ← arenaCell_eq_vals hwS.levelsWF]; exact hx
  have hcells : termCell t.scope = termCell s.t.scope := hTE.cells_eq hwT.store hwS.store
  have hkeys : arenaCell e.name_keys = arenaCell s.env.name_keys := by
    funext i
    rw [arenaCell_eq_vals hwK, hag.2.2.2.2.2.2.2, ← arenaCell_eq_vals hp.core.keys.tables.2.1]
  have hlenN : arenaLen e.names = arenaLen s.env.names := by
    rw [← arenaVals_length hwN, ← arenaVals_length hp.core.keys.tables.1, hag.2.2.2.2.2.2.1]
  have hpreT : TermsPrefix s.t t :=
    ⟨by simp only [hTE.packed, List.prefix_refl], by simp only [hTE.extra, List.prefix_refl],
      by simp only [hTE.level_args, List.prefix_refl], by simp only [hTE.wide_masks, List.prefix_refl],
      by simp only [hTE.nats, List.prefix_refl], by simp only [hTE.strs, List.prefix_refl],
      by simp only [hLV, List.prefix_refl]⟩
  have hlen : termLen s.t.scope ≤ termLen t.scope := termLen_le_of_prefix hwS.store hwT.store hpreT
  have hspelled : ∀ nm, Spelled s.env nm → Spelled e nm := fun nm ⟨k, d, h1, h2, h3⟩ =>
    ⟨k, d, by rw [nameGet_agree hag]; exact h1, by rw [hkeys]; exact h2,
      by rw [lookupDeclInMap_agree hag]; exact h3⟩
  obtain ⟨hk, hlive, hgen, hsp⟩ := hc.cached
  refine ⟨⟨fun i text o h1 h2 => by rw [resolve_agree hag]; exact hk i text o h1 h2, hlive, hgen,
      fun text ht o hs => by
        rw [spelling_agree (a := s) hag hloc hcur hcl how] at hs
        rw [resolve_agree hag]; exact hsp text ht o hs⟩,
    Layered.Session.HolderOK.agree hc.packageHolder hxN hxL hag hp.core.keys.tables.1 hwN hp.core.keys.tables.2.1 hwK,
    Layered.Session.HolderOK.agree hc.baseHolder hxN hxL hag hp.core.keys.tables.1 hwN hp.core.keys.tables.2.1 hwK,
    fun st hst => ?_, ⟨fun hpk nm hm => hspelled nm (hc.literals.cached hpk nm hm),
      fun root nm hd hl => hspelled nm (hc.literals.memo root nm hd (by rw [← hcells]; exact hl))⟩,
    hc.constant.1, hbk.2.2.2.2.2.2.2.2.2.2.2.trans hc.constant.2⟩
  obtain ⟨hin, hnm⟩ := hc.poolPhys st hst
  exact ⟨hin.mono hlen, ⟨fun i u h => by rw [hlenN]; exact hnm.lvlNames i u h,
    fun i slot h => by rw [hlenN]; exact hnm.valNames i slot h⟩⟩

/-- A store invariant over the static world of one terms and environment carries to the static world of
terms with the same cells and an agreeing environment whose cache is empty or the same.

Route: `staticWorld_agree` (same premises) rewrites the world; `StoreInv.transport` with the same store (`s' = st`,
every store premise from `h` itself, `hcl'` from `h.clearable`) moves the reader environment from `ev` to `ev'` across
`hE`. -/
theorem storeInv_staticWorld_agree {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl} {G : Layered.Nbe.Physical.Ghost}
    {st : nbe.Store}
    (hok : StoreOK t.u.levels t.scope) (hok' : StoreOK t'.u.levels t'.scope)
    (hterms : TermArenasEq t'.scope t.scope)
    (hcL : arenaCell t'.u.levels = arenaCell t.u.levels) (hE : EnvAgrees ev' ev)
    (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache) (hrows : EnvRows ev rows)
    (hwN : ArenaWF ev.names) (hwN' : ArenaWF ev'.names)
    (hwK : ArenaWF ev.name_keys) (hwK' : ArenaWF ev'.name_keys)
    (h : Layered.Nbe.Physical.StoreInv (staticWorld t ev ctx kn) G st ev) :
    Layered.Nbe.Physical.StoreInv (staticWorld t' ev' ctx kn) G st ev' := by
  -- `ev'` has the same rows as `ev`: the checking cache makes the other fields vacuous or equal
  have hrows' : EnvRows ev' rows := by
    refine ⟨fun n => ?_, hrows.names, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lookupDeclInMap_agree hE]; exact hrows.map n
    · intro c ds hc' hds
      rcases hc with hcn | hce
      · rw [hcn] at hc'; cases hc'
      · rw [hce] at hc'; exact hrows.dense c ds hc' hds
    · intro c ms hc' hms
      rcases hc with hcn | hce
      · rw [hcn] at hc'; cases hc'
      · rw [hce] at hc'; exact hrows.metaAbsent c ms hc' hms
    · intro c ms hc' hms n m hm
      rcases hc with hcn | hce
      · rw [hcn] at hc'; cases hc'
      · rw [hce] at hc'; exact hrows.metaClass c ms hc' hms n m hm
    · intro c ms hc' hms n m hm
      rcases hc with hcn | hce
      · rw [hcn] at hc'; cases hc'
      · rw [hce] at hc'; exact hrows.metaNonrec c ms hc' hms n m hm
    · intro c ms hc' hms n m hm
      rcases hc with hcn | hce
      · rw [hcn] at hc'; cases hc'
      · rw [hce] at hc'; exact hrows.metaPresent c ms hc' hms n m hm
  -- `View::class` and `Environment::contains_decl` read the same declarations in both environments
  have hvc : ∀ (vw : nbe.View) (n : U32), vw.env = ev' → vw.decl_meta.val = [] →
      nbe.View.class vw n = nbe.View.class { vw with env := ev } n := by
    intro vw n hvw hdm
    have hmap := lookupDeclInMap_agree hE n
    simp only [lookupDeclInMap] at hmap
    have hempty : core.slice.Slice.is_empty vw.decl_meta = Result.ok true := by
      simp [core.slice.Slice.is_empty, hdm]
    simp only [nbe.View.class]
    rw [hempty]
    simp only [bind_ok, ↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref]
    rw [hvw, hmap]
  have hcd : ∀ n, env.Environment.contains_decl ev' n = env.Environment.contains_decl ev n := by
    intro n
    obtain ⟨b', hb'⟩ := contains_decl_total hrows' n
    obtain ⟨b, hb⟩ := contains_decl_total hrows n
    rw [hb', hb]
    have h1 := contains_decl_rows hrows' hb'
    have h2 := contains_decl_rows hrows hb
    cases b <;> cases b' <;> simp_all
  rw [staticWorld_agree hok hok' hterms hcL hE hc hrows hwN hwN' hwK hwK']
  refine Layered.Nbe.Physical.StoreInv.transport (W := staticWorld t ev ctx kn) (G := G) (G' := G)
    (s := st) (s' := st) (env := ev) (env' := ev') h h.clearable (fun _ _ hh => hh) rfl rfl
    (fun _ _ hh => hh) h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid
    (hnat := h.native) (hheadsEnv := by
      intro hh k v n ls hk hv
      obtain ⟨c, hsl, hcls, hcdcl⟩ := hh k v n ls hk hv
      refine ⟨c, hsl, fun vw hvw hdm => ?_, by rw [hcd n]; exact hcdcl⟩
      rw [hvc vw n hvw hdm]
      exact hcls { vw with env := ev } rfl hdm)

/-- `checkpoint_after_flush` on a quiescent input keeps the caches: the terms are a frozen copy with
the same cells, the environment opens a journal frame on an agreeing copy, and the index maps and
module views begin a frame. -/
theorem rep_caches_checkpoint {s s' : parse.Input} {g : RepGhost} {n : Nat} {owner : Option U64}
    {cp : parse.transaction.Checkpoint}
    (hp : RepPhys s g.rows) (hc : RepCaches s g) (hv : ViewsIdle s n) (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    RepCaches s' g := by
  obtain ⟨hcc, hph, hbh, hpp, hlit, hcon⟩ := caches_checkpoint_fields hp hc hcall
  obtain ⟨o, t, e, k, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, hbn, hbl, hbx, hvb, -, -, rfl, -⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.core.terms hp.core.termNames hfz
  obtain ⟨-, hcache, -, hrF, -, -⟩ := env_begin_frame (rows := g.rows) hbeg
  obtain ⟨hag, hwN, hwK, -, -, -⟩ := env_begin_agrees hbeg hp.core.keys.tables.1 hp.core.keys.tables.2.1
  obtain ⟨hloc, hcur, hcl, -, -⟩ := views_begin_fields hvb
  have hwS := hp.core.terms.store.terms
  have hwT := htP.store.terms
  have hxN : TermArenasExtend s.t.scope t.scope := hTE.symm.extends hwS.store hwT.store
  have hcL : arenaCell t.u.levels = arenaCell s.t.u.levels := by
    funext i; rw [arenaCell_eq_vals hwT.levelsWF, hLV, ← arenaCell_eq_vals hwS.levelsWF]
  have hxL : ArenaExtends s.t.u.levels t.u.levels := fun i x hx => by rw [hcL]; exact hx
  have hcells : termCell t.scope = termCell s.t.scope := hTE.cells_eq hwT.store hwS.store
  have hkeys : arenaCell e.name_keys = arenaCell s.env.name_keys := by
    funext i
    rw [arenaCell_eq_vals hwK, hag.2.2.2.2.2.2.2, ← arenaCell_eq_vals hp.core.keys.tables.2.1]
  have hxK : ArenaExtends s.env.name_keys e.name_keys := fun i x h => by rw [hkeys]; exact h
  have hlenN : arenaLen e.names = arenaLen s.env.names := by
    rw [← arenaVals_length hwN, ← arenaVals_length hp.core.keys.tables.1, hag.2.2.2.2.2.2.1]
  have hrowsE : EnvRows e g.rows := hrF hp.core.envRows
  have hEnvT : ∀ ctx rows, EnvOK s.t s.env ctx rows → EnvOK t e ctx rows := fun ctx rows h =>
    (env_begin_frame (rows := rows) hbeg).2.2.2.2.2 t ctx (h.grow hxN hwS.levelsWF hwT.levelsWF hxL)
  have hT := hc.entry.1.1
  have hspSafe : StringPackageOK ({ s with t := t, env := e, names := im, levels := im1, exprs := im2, views := mv, transaction := some o } : parse.Input) := by
    refine ⟨fun enabled nm hnm => ?_, fun u x hm hc' => ?_⟩
    · obtain ⟨text, h, d, hsp, hcell, hspell, hdecl, hu, hp', hden⟩ := hc.stringPackageSafe.1 enabled nm hnm
      have hnameCells := arenaCell_agree hp.core.keys.tables.1 hwN hag.2.2.2.2.2.2.1
      have hspellEq : parse.views.Input.spelling
          ({ s with t := t, env := e, names := im, levels := im1, exprs := im2, views := mv, transaction := some o } : parse.Input) text =
          parse.views.Input.spelling s text := by
        unfold parse.views.Input.spelling parse.views.Input.visible_constant parse.views.ModuleViews.visible
          env.Environment.impl.name_map env.Environment.impl.decls
        have hng := nameGet_agree hag text
        unfold nameGet at hng
        simp only [hng, bind_ok]
        congr 1; funext res
        cases res with
        | none => rfl
        | some n =>
          have hd := lookupDeclInMap_agree hag n
          unfold lookupDeclInMap at hd
          simp only [hloc, hcur, hv.current, storage.Map.contains_key, alloc.sync.Arc.deref, hd]
      exact ⟨text, h, d, hsp, by rw [hnameCells]; exact hcell, hspellEq.trans hspell,
        (lookupDeclInMap_agree hag h).trans hdecl, hu, hp', nameKeyDenotes_mono (fun i x hx => by rw [hkeys]; exact hx) hden⟩
    · exact hc.stringPackageSafe.2 u x hm (hcells ▸ hc')
  refine ⟨hcc, hph, hbh, fun st hst => ?_, hpp, ⟨⟨⟨(indexMap_begin_ok hbn hT.1).mono fun _ h => NameOK.mono hxK h,
      (indexMap_begin_ok hbl hT.2.1).mono fun _ ⟨u, hcu⟩ => ⟨u, hxL _ _ hcu⟩,
      (indexMap_begin_ok hbx hT.2.2).mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN.cells, h0⟩⟩,
    hc.entry.1.2.1, DepClosed.grow hc.entry.1.2.2 hxN (fun m hm =>
      (declared_iff_get (hcur.trans hv.current) m).mpr
        (let ⟨d, hd⟩ := (declared_iff_get hv.current m).mp hm
        ⟨d, (env_get_rows hrowsE m d).mpr ((env_get_rows hp.core.envRows m d).mp hd)⟩)) rfl rfl rfl⟩,
    hc.entry.2⟩, hlit, hspSafe, NatLiteralVisibleOK.of_idle_literals (hcur.trans hv.current) hlit, ?_, ?_, hcon⟩
  · rcases hc.pool st hst with ⟨hgen, hh, hall⟩ | ⟨tag, hgen, hlive, hle, hh, hnames, hread⟩
    · exact .inl ⟨hgen, Layered.Session.HolderOK.agree hh hxN hxL hag hp.core.keys.tables.1 hwN
        hp.core.keys.tables.2.1 hwK, hall⟩
    · refine .inr ⟨tag, hgen, hlive, hle, Layered.Session.HolderOK.agree hh hxN hxL hag hp.core.keys.tables.1 hwN
        hp.core.keys.tables.2.1 hwK, fun m hm => by rw [hlenN]; exact hnames m hm, fun reader ctx hel htag => ?_⟩
      cases hel with
      | queued hj =>
        have hj' := hj
        simp only [hquiesc] at hj'
        cases hj'
      | captured =>
        obtain ⟨htag', jobRows, G, hjr, hkn, henv, hsi, hlocs⟩ := hread s.env s.context .captured htag
        obtain rfl := hjr rfl
        refine ⟨htag', g.rows, G, fun _ => rfl, fun slot text hmem => ?_, hEnvT _ _ henv,
          storeInv_staticWorld_agree hp.core.terms.store htP.store hTE hcL hag
            (.inl hcache) hp.core.envRows hp.core.keys.tables.1 hwN hp.core.keys.tables.2.1 hwK hsi, hlocs⟩
        rw [resolve_agree hag]; exact hkn slot text hmem
  · have hspelled : ∀ nm, Spelled s.env nm → Spelled e nm := fun nm ⟨k, d, h1, h2, h3⟩ =>
      ⟨k, d, by rw [nameGet_agree hag]; exact h1, by rw [hkeys]; exact h2,
        by rw [lookupDeclInMap_agree hag]; exact h3⟩
    have hshape : PartialShape e := (env_begin_frame (rows := g.rows) hbeg).2.2.2.2.1 hp.partialShape
    exact declsClosed_of_agree hc.declsClosed hcells (lookupDeclInMap_agree hag) hspelled hshape
  · have hcore : InputCore s g.rows n := ⟨hp.core.envRows, hp.partialShape, hp.core.keys, hp.core.compactNone,
      hp.core.terms.store, hp.core.terms.levels, hp.core.terms.inst, hp.core.unpacked, hv, hc.fingerprints⟩
    exact hcore.fingerprintsTo ⟨fun i x h => by rw [hcells]; exact h, fun i x h => by rw [hcL]; exact h,
      fun i x h => by rw [hkeys]; exact h, fun m d h => ⟨d, by rw [lookupDeclInMap_agree hag]; exact h⟩⟩ rfl
      ((hv.begin hvb).congr rfl rfl)

/-- The input `checkpoint_after_flush` returns, with the checkpoint it records and the environment
before the call, is a well-formed mark `n` frames deep. -/
theorem markOK_checkpoint {s s' : parse.Input} {g : RepGhost} {n : Nat} {owner : Option U64}
    {cp : parse.transaction.Checkpoint} {tid : Leap.Statement.TokenId}
    (hp : RepPhys s g.rows) (hc : RepCaches s g) (hv : ViewsIdle s n) (hquiesc : s.jobs.val = [])
    (htf : s.transaction_failed = false)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    MarkOK n ⟨s', cp, tid, s.env, g.rows⟩ := by
  have hcaches := rep_caches_checkpoint hp hc hv hquiesc hcall
  obtain ⟨hp', -, -⟩ := rep_phys_checkpoint hp hcall
  obtain ⟨o, t, e, k, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, -, -, -, hvb, htc, hdeps, rfl, rfl⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.core.terms hp.core.termNames hfz
  obtain ⟨-, hcache, -, -, -, heF⟩ := env_begin_frame (rows := g.rows) hbeg
  obtain ⟨hag, hwN, -, hkn, -, -⟩ := env_begin_agrees hbeg hp.core.keys.tables.1 hp.core.keys.tables.2.1
  obtain ⟨-, -, -, -, hmark⟩ := views_begin_fields hvb
  have hwS := hp.core.terms.store.terms
  have hwT := htP.store.terms
  have hlenN : arenaLen e.names = arenaLen s.env.names := by
    rw [← arenaVals_length hwN, ← arenaVals_length hp.core.keys.tables.1, hag.2.2.2.2.2.2.1]
  have hxL : ArenaExtends s.t.u.levels t.u.levels := fun i x hx => by
    rw [arenaCell_eq_vals hwT.levelsWF, hLV, ← arenaCell_eq_vals hwS.levelsWF]; exact hx
  simp only [node_memo.NodeMemo.impl.len] at hdeps
  cases Result.ok_injective hdeps
  exact ⟨hp', (hv.begin hvb).congr rfl rfl,
    heF t _ (hp.live.grow (hTE.symm.extends hwS.store hwT.store) hwS.levelsWF hwT.levelsWF hxL),
    ⟨hquiesc, htf, hcache⟩, hcaches.entry, hcaches.literals, hcaches.stringPackageSafe, hcaches.natLitVisible, hcaches.declsClosed, hcaches.baseHolder, rfl, htc,
    hkn.trans hlenN.symm, rfl, rfl, rfl, hmark.trans hv.current, hag⟩

/-- `checkpoint_after_flush` keeps the rows and what they denote. -/
theorem repRows_checkpoint {s s' : parse.Input} {k : Model.K} {g : RepGhost} {owner : Option U64}
    {cp : parse.transaction.Checkpoint}
    (hp : RepPhys s g.rows) (hr : RepRows s k g)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    RepRows s' k g := by
  obtain ⟨hp', hx, hx'⟩ := rep_phys_checkpoint hp hcall
  have hmn : ∀ {e m : U32}, MentionsName s'.t e m → MentionsName s.t e m :=
    fun h => mentionsName_mono (fun i x hc => hx'.2.2.1.node hc) h
  reframe hr using [@DenotesRow.mono, @DenotesSig.mono, @DenotesRule.mono, @DenotesKind.mono,
    @DenotesTerm.mono, @DenotesLevel.mono, @DenotesName.mono, @ExprFp.mono, @List.Forall₂.imp, @hmn]
    with [hx, hp'.core.envRows]

/-- `flush` with no queued jobs that returns `Ok` returns its input: the queued check returns before
`guarded`, and `transaction_result` writes only on `Err`. -/
theorem flush_quiescent_eq {s s' : parse.Input} (hq : s.jobs.val = [])
    (hcall : parse.Input.flush s = .ok (.Ok (), s')) : s' = s := by
  unfold parse.Input.flush parse.Input.flush_with_order at hcall
  obtain ⟨r, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨r1, s1⟩, hq1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold parse.Input.check_queued_with_order alloc.vec.Vec.is_empty at hq1
    simp only [hq, List.isEmpty_nil, bind_ok, ↓reduceIte] at hq1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq1)
    obtain ⟨result, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    unfold parse.transaction.Input.transaction_result core.result.Result.is_err at h
    cases result with
    | Ok _ =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | Err _ =>
      simp only [bind_ok, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- `commit_checkpoint` of the innermost mark on a quiescent input closes one frame of the
environment journal, the index maps and the module views, and pops that mark. -/
theorem repMarks_commit {s s' : parse.Input} {k : Model.K} {m : SavedMark} {rest : List SavedMark}
    {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhys s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (.Ok (), s')) :
    RepMarks s' { k with marks := krest } ⟨rows, rest⟩ ctr := by
  obtain ⟨s1, e, im, im1, im2, mv, undo, -, hfl, hcom, hbn, hbl, hbx, hvc, hundo, rfl⟩ :=
    commit_checkpoint_idle_steps hm.views.current hcall
  obtain rfl := flush_quiescent_eq hquiesc hfl
  have hj : EnvJournaled s1.env (rest.reverse.map (·.e0) ++ [m.e0]) := by
    have := hm.journaled
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using this
  obtain ⟨hjour, -, hnames, hkeys, -⟩ := env_commit_journaled hj hcom
  have hmark : m.cp.views.current = none := hm.savedIdle m (List.mem_cons_self ..)
  have hpar : m.cp.parent = rest.head?.map (·.cp.owner) := by
    have := hm.parents 0 m rfl
    rw [this]; cases rest <;> rfl
  have hundo' : rest ≠ [] → undo = s1.dependency_undo := fun hne => by
    rw [hpar] at hundo
    cases rest with
    | nil => exact absurd rfl hne
    | cons a rest' => simpa using hundo
  have hchain := hm.chain
  have hnchain := hm.nameChain
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hchain hnchain
  refine ⟨fun i m' hi => ?_, (finishViewCommit_idle (hm.views.commit hmark hvc) m.cp.parent).congr rfl rfl,
    ⟨indexIdle_commit hm.readers.1 hbn, indexIdle_commit hm.readers.2.1 hbl, indexIdle_commit hm.readers.2.2 hbx⟩,
    hpar, fun i m' hi => hm.parents (i + 1) m' hi,
    ⟨(List.nodup_cons.mp hm.owners.1).2, fun m' hm' => hm.owners.2 m' (List.mem_cons_of_mem _ hm')⟩,
    hjour, pairwise_drop_last_mid hchain (fun _ h => h),
    pairwise_drop_last_mid hnchain (fun a ha => ⟨by change arenaVals a.names <+: arenaVals e.names; rw [hnames]; exact ha.1,
      by change arenaVals a.name_keys <+: arenaVals e.name_keys; rw [hkeys]; exact ha.2⟩),
    fun m' hm' => ?_, fun hnil => ?_, (List.pairwise_cons.mp hm.depUndoDesc).2,
    fun m' hlast => ?_, fun m' hm' => hm.constant m' (List.mem_cons_of_mem _ hm'),
    RepMarksModel.tail rfl rfl hm.model⟩
  · have := hm.mark (i + 1) m' hi
    rw [show (m :: rest).length - 1 - (i + 1) = rest.length - 1 - i by simp only [List.length_cons]; omega] at this
    exact this
  · have hne : rest ≠ [] := List.ne_nil_of_mem hm'
    change DepUndoAt { s1 with env := e, names := im, levels := im1, exprs := im2, views := finishViewCommit mv m.cp.parent, transaction := m.cp.parent, dependency_undo := undo, transaction_failed := false } m'
    rw [hundo' hne]
    exact hm.depUndo m' (List.mem_cons_of_mem _ hm')
  · subst hnil
    rw [hpar] at hundo
    exact hundo
  · cases rest with
    | nil => cases hlast
    | cons a rest' =>
      exact hm.outermostUndo m' (by rw [List.getLast?_cons_cons]; exact hlast)

private theorem pairwise_snoc_dup {α : Type} {R : α → α → Prop} {L : List α} {x y : α}
    (h : (L ++ [x]).Pairwise R) (hrefl : R y y) (htrans : ∀ a, R a x → R a y) :
    (L ++ [y] ++ [y]).Pairwise R := by
  rw [List.pairwise_append] at h
  obtain ⟨hL, -, hLx⟩ := h
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hL, by simp [hrefl], fun a ha b hb => ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
  subst hb
  exact htrans a (hLx a ha x (by simp))

private theorem checked_of_deferred_nil {es : List Model.Entry} (h : deferredIndices es = []) :
    ∀ e ∈ es, e.checked = true := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  by_contra hc
  have hmem : i ∈ deferredIndices es := by
    unfold deferredIndices
    rw [List.mem_filterMap]
    exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp [hc]⟩
  rw [h] at hmem
  cases hmem

/-- `checkpoint_after_flush` with an identity above the counter pushes the returned input as the
innermost mark: one more frame on the views, index maps and environment journal, the chains
extended by the frozen copy, the dependency marks kept, and the model's cut at `k.entries.length`. -/
theorem repMarks_checkpoint {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {owner : Option U64} {cp : parse.transaction.Checkpoint} {tid : Leap.Statement.TokenId}
    (hrep : Rep s k g ctr) (hquiesc : s.jobs.val = []) (hown : ctr < cp.owner.val)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    RepMarks s' { k with marks := k.entries.length :: k.marks }
      { g with marks := ⟨s', cp, tid, s.env, g.rows⟩ :: g.marks } cp.owner.val := by
  obtain ⟨htf, -, hp, hr, hm, hc, hj⟩ := hrep
  have hmark := markOK_checkpoint (tid := tid) hp hc hm.views hquiesc htf hcall
  have hrows := repRows_checkpoint hp hr hcall
  have hdefer : deferredIndices k.entries = [] := by
    have hl := hj.model.lenEq
    rw [hquiesc] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, hbn, hbl, hbx, hvb, -, -, rfl, rfl⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.core.terms hp.core.termNames hfz
  obtain ⟨hjour, hag, -, -, -, -⟩ :=
    env_begin_journaled hm.journaled hp.core.keys.tables.1 hp.core.keys.tables.2.1 hbeg
  have hpreT : TermsPrefix s.t t :=
    ⟨by simp only [hTE.packed, List.prefix_refl], by simp only [hTE.extra, List.prefix_refl],
      by simp only [hTE.level_args, List.prefix_refl], by simp only [hTE.wide_masks, List.prefix_refl],
      by simp only [hTE.nats, List.prefix_refl], by simp only [hTE.strs, List.prefix_refl],
      by simp only [hLV, List.prefix_refl]⟩
  have hpreN : NamesPrefix s.env e :=
    ⟨by simp only [hag.2.2.2.2.2.2.1, List.prefix_refl], by simp only [hag.2.2.2.2.2.2.2, List.prefix_refl]⟩
  have hlenU : (alloc.vec.Vec.len s.dependency_undo).val = s.dependency_undo.val.length := by
    simp [alloc.vec.Vec.len]
  refine ⟨fun i m' hi => ?_, (hm.views.begin hvb).congr rfl rfl,
    ⟨indexIdle_begin (by simp) hm.readers.1 hbn, indexIdle_begin (by simp) hm.readers.2.1 hbl,
      indexIdle_begin (by simp) hm.readers.2.2 hbx⟩, rfl, fun i m' hi => ?_, ⟨?_, ?_⟩, ?_, ?_, ?_,
    fun m' hm' => ?_, fun h => (by cases h), ?_, ?_, fun m' hm' => ?_,
    RepMarksModel.cons hm.model (let ⟨a, b, c, d, e, f⟩ := hrows; ⟨a, b, c, d, e, f⟩) (checked_of_deferred_nil hdefer)⟩
  · cases i with
    | zero =>
      cases hi
      simpa using hmark
    | succ i =>
      have := hm.mark i m' (by simpa using hi)
      rw [show (g.marks.length - 1 - i) = (g.marks.length + 1 - 1 - (i + 1)) by omega] at this
      simpa using this
  · cases i with
    | zero =>
      cases hi
      change s.transaction = _
      rw [hm.transaction]
      cases g.marks <;> rfl
    | succ i => exact hm.parents i m' (by simpa using hi)
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hm.owners.1⟩
    obtain ⟨m'', hm'', heq⟩ := List.mem_map.mp hmem
    have := hm.owners.2 m'' hm''
    exact absurd (heq ▸ this) (Nat.not_le.mpr hown)
  · intro m' hm'
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact Nat.le_refl _
    · exact (hm.owners.2 m' hm').trans (Nat.le_of_lt hown)
  · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact hjour
  · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact pairwise_snoc_dup hm.chain (Layered.Check.TermsPrefix.refl _) (fun a ha => ha.trans hpreT)
  · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact pairwise_snoc_dup hm.nameChain (NamesPrefix.refl _)
      (fun a ha => ⟨ha.1.trans hpreN.1, ha.2.trans hpreN.2⟩)
  · rcases List.mem_cons.mp hm' with rfl | hm'
    · refine ⟨by rw [hlenU], fun j => ?_⟩
      change memoFlag s.dependencies j = (memoFlag s.dependencies j && !(s.dependency_undo.val.drop
        (alloc.vec.Vec.len s.dependency_undo).val).any (fun e => e.val == j))
      rw [hlenU, List.drop_length]
      simp
    · exact hm.depUndo m' hm'
  · rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, hm.depUndoDesc⟩
    obtain ⟨m'', hm'', rfl⟩ := List.mem_map.mp hx
    change (alloc.vec.Vec.len s.dependency_undo).val ≥ _
    rw [hlenU]
    exact (hm.depUndo m'' hm'').1
  · intro m' hlast
    cases hg : g.marks with
    | nil =>
      rw [hg] at hlast
      cases hlast
      change (alloc.vec.Vec.len s.dependency_undo).val = 0
      rw [hlenU, hm.outermost hg]
      rfl
    | cons a rest' =>
      rw [hg, List.getLast?_cons_cons] at hlast
      exact hm.outermostUndo m' (by rw [hg]; exact hlast)
  · rcases List.mem_cons.mp hm' with rfl | hm'
    · exact ⟨rfl, rfl, rfl⟩
    · exact hm.constant m' hm'

/-- `commit_checkpoint` of the innermost mark on a quiescent input keeps the physical half, and the
returned input extends the input's cells. -/
theorem rep_phys_commit {s s' : parse.Input} {k : Model.K} {m : SavedMark} {rest : List SavedMark}
    {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhys s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (.Ok (), s')) :
    RepPhys s' rows ∧ ArenasExtend s s' := by
  obtain ⟨s1, e, im, im1, im2, mv, undo, -, hfl, hcom, -, -, -, -, -, rfl⟩ :=
    commit_checkpoint_idle_steps hm.views.current hcall
  obtain rfl := flush_quiescent_eq hquiesc hfl
  have hj : EnvJournaled s1.env (rest.reverse.map (·.e0) ++ [m.e0]) := by
    have := hm.journaled
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using this
  obtain ⟨-, -, hnames, hkeys, -⟩ := env_commit_journaled hj hcom
  obtain ⟨hbk, -, hkF, hrF, hpsF, heF⟩ := env_commit_frame (rows := rows) hcom
  have hTB : TermsBackingKept s1.t s1.t := by simp [TermsBackingKept]
  have hphys : RepPhys { s1 with env := e, names := im, levels := im1, exprs := im2, views := finishViewCommit mv m.cp.parent, transaction := m.cp.parent, dependency_undo := undo, transaction_failed := false } rows :=
    ⟨⟨hrF hp.core.envRows, hkF hp.core.keys, hp.core.terms,
      by change TermNamesIn s1.t e.names; rw [hnames]; exact hp.core.termNames,
      by change EnvNamesIn rows (arenaLen e.names); rw [hnames]; exact hp.core.envNames,
      hp.core.envHandles, hp.core.quotValid, InputUnpacked.of_backing hp.core.unpacked hbk hTB,
      hp.core.freshBase, hbk.2.2.2.2.2.2.2.2.2.1.trans hp.core.compactNone,
      Unleased.of_backing hp.core.unleased hbk hTB, hp.core.depsTail, hp.core.hintBasesUnpacked⟩,
      hpsF hp.partialShape, heF _ _ hp.live⟩
  exact ⟨hphys, arenasExtend_of_prefix_wf hp.core hphys.core (Layered.Check.TermsPrefix.refl _)
    ⟨by change arenaVals s1.env.names <+: arenaVals e.names; rw [hnames],
      by change arenaVals s1.env.name_keys <+: arenaVals e.name_keys; rw [hkeys]⟩⟩

/-- `ModuleViews::commit` to a mark saved with no view current, while no view is current, keeps the
local views, the current view and the closures. -/
private theorem views_commit_fields {v mv : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (hcur : v.current = none) (hm : mark.current = none)
    (h : parse.views.ModuleViews.commit v mark = Result.ok mv) :
    mv.local = v.local ∧ mv.current = v.current ∧ mv.closures = v.closures := by
  unfold parse.views.ModuleViews.commit at h
  iterate 6 obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [hm, hcur, core.option.Option.is_none, core.option.Option.is_some] at h
  cases Result.ok_injective h
  exact ⟨rfl, hcur.symm, rfl⟩

/-- An idle reader map holds only its initial handles, so it satisfies any predicate they do: `IndexIdle` gives
`dense = init.drop identity`, an empty sparse map, and the identity prefix of `init`. -/
theorem indexMapOK_of_idle {P : U32 → Prop} {m : parse.IndexMap} {init : List U32} {k : Nat}
    (hi : IndexIdle m init k) (hP : ∀ v ∈ init, P v) : IndexMapOK P m := by
  refine ⟨fun v hv => hP v ?_, fun k v hk => ?_, fun j hj => ?_⟩
  · rw [hi.2.2.1] at hv
    exact List.mem_of_mem_drop hv
  · have h0 := hi.2.2.2.1 k
    simp only [fmLook, KernelModel.FiniteMap.lookup] at hk h0
    rw [h0] at hk
    cases hk
  · obtain ⟨x, hx, hxv⟩ := Option.map_eq_some_iff.mp (hi.2.1 j.val hj)
    have : UScalar.cast .U32 j = x := UScalar.eq_of_val_eq (by
      simp only [UScalar.cast_val_eq]
      have := x.hBounds
      simp [UScalarTy.numBits] at *
      omega)
    rw [this]
    exact hP x (List.mem_of_getElem? hx)

/-- `IndexMap::commit` only closes a journal frame. -/
private theorem indexMap_commit_ok {P : U32 → Prop} {m m' : parse.IndexMap}
    (h : parse.IndexMap.commit m = Result.ok m') (hm : IndexMapOK P m) : IndexMapOK P m' := by
  unfold parse.IndexMap.commit at h
  iterate 3 obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  all_goals
    cases Result.ok_injective h
    exact hm

/-- With no view current on either side, owners are absent and spelling reads only the environment's tables. -/
private theorem owner_idle {a : parse.Input} {k : Nat} (hv : ViewsIdle a k) (n : U32) :
    storage.packed.OwnerMap.owner a.views.owners n = Result.ok none := by
  unfold storage.packed.OwnerMap.owner
  rw [hv.ownerGet n]
  simp only [bind_ok]
  rfl

/-- `commit_checkpoint` of the innermost mark keeps the rows and what they denote. -/
theorem repRows_commit {s s' : parse.Input} {k : Model.K} {m : SavedMark} {rest : List SavedMark}
    {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhys s rows) (hr : RepRows s { k with marks := cut :: krest } ⟨rows, m :: rest⟩)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (.Ok (), s')) :
    RepRows s' { k with marks := krest } ⟨rows, rest⟩ := by
  obtain ⟨hp', hx⟩ := rep_phys_commit hp hm hquiesc hcall
  obtain ⟨s1, e, im, im1, im2, mv, undo, -, hfl, -, -, -, -, -, -, rfl⟩ :=
    commit_checkpoint_idle_steps hm.views.current hcall
  obtain rfl := flush_quiescent_eq hquiesc hfl
  have hmn : ∀ {e m : U32}, MentionsName s1.t e m → MentionsName s1.t e m := fun h => h
  reframe hr using [@DenotesRow.mono, @DenotesSig.mono, @DenotesRule.mono, @DenotesKind.mono,
    @DenotesTerm.mono, @DenotesLevel.mono, @DenotesName.mono, @ExprFp.mono, @List.Forall₂.imp, @hmn]
    with [hx, hp'.core.envRows]

/-- `commit_checkpoint` of the innermost mark on a quiescent input keeps the caches. -/
theorem rep_caches_commit {s s' : parse.Input} {k : Model.K} {m : SavedMark} {rest : List SavedMark}
    {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhys s rows) (hc : RepCaches s ⟨rows, m :: rest⟩)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (.Ok (), s')) :
    RepCaches s' ⟨rows, rest⟩ := by
  obtain ⟨s1, e, im, im1, im2, mv, undo, -, hfl, hcom, hbn, hbl, hbx, hvc, -, rfl⟩ :=
    commit_checkpoint_idle_steps hm.views.current hcall
  obtain rfl := flush_quiescent_eq hquiesc hfl
  have hj : EnvJournaled s1.env (rest.reverse.map (·.e0) ++ [m.e0]) := by
    have := hm.journaled
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using this
  obtain ⟨-, hag, hnames, hkeys, hcc⟩ := env_commit_journaled hj hcom
  obtain ⟨hbk, -, -, hrF, -, -⟩ := env_commit_frame (rows := rows) hcom
  have hmark : m.cp.views.current = none := hm.savedIdle m (List.mem_cons_self ..)
  obtain ⟨hloc, hcur, hcl⟩ := views_commit_fields hm.views.current hmark hvc
  have hv' : ViewsIdle { s1 with env := e, names := im, levels := im1, exprs := im2, views := finishViewCommit mv m.cp.parent, transaction := m.cp.parent, dependency_undo := undo, transaction_failed := false } rest.length :=
    (finishViewCommit_idle (hm.views.commit hmark hvc) m.cp.parent).congr rfl rfl
  have hwS := hp.core.terms.store.terms
  have hxN : TermArenasExtend s1.t.scope s1.t.scope := TermArenasExtend.refl _
  have hxL : ArenaExtends s1.t.u.levels s1.t.u.levels := fun _ _ h => h
  have hwN : ArenaWF e.names := by rw [hnames]; exact hp.core.keys.tables.1
  have hwK : ArenaWF e.name_keys := by rw [hkeys]; exact hp.core.keys.tables.2.1
  have hxK : ArenaExtends s1.env.name_keys e.name_keys := fun i x h => by rw [hkeys]; exact h
  have hrowsE : EnvRows e rows := hrF hp.core.envRows
  have hspell : ∀ text, parse.views.Input.spelling { s1 with env := e, names := im, levels := im1, exprs := im2, views := finishViewCommit mv m.cp.parent, transaction := m.cp.parent, dependency_undo := undo, transaction_failed := false } text =
      parse.views.Input.spelling s1 text :=
    spelling_agree hag hloc hcur hcl (fun n => (owner_idle hv' n).trans (owner_idle hm.views n).symm)
  have hspelled : ∀ nm, Spelled s1.env nm → Spelled e nm := fun nm ⟨k, d, h1, h2, h3⟩ =>
    ⟨k, d, by rw [nameGet_agree hag]; exact h1, by rw [hkeys]; exact h2,
      by rw [lookupDeclInMap_agree hag]; exact h3⟩
  obtain ⟨hk, hlive, hgen, hsp⟩ := hc.cached
  have hT := hc.entry.1.1
  refine ⟨⟨fun i text o h1 h2 => by rw [resolve_agree hag]; exact hk i text o h1 h2, hlive, hgen,
      fun text ht o hs => by rw [hspell] at hs; rw [resolve_agree hag]; exact hsp text ht o hs⟩,
    Layered.Session.HolderOK.agree hc.packageHolder hxN hxL hag hp.core.keys.tables.1 hwN
      hp.core.keys.tables.2.1 hwK,
    Layered.Session.HolderOK.agree hc.baseHolder hxN hxL hag hp.core.keys.tables.1 hwN
      hp.core.keys.tables.2.1 hwK,
    fun st hst => ?_, fun st hst => by
      obtain ⟨hin, hnm⟩ := hc.poolPhys st hst
      exact ⟨hin, by change StoreNamesOK st e.names; rw [hnames]; exact hnm⟩,
    ⟨⟨⟨(indexMap_commit_ok hbn hT.1).mono fun _ h => NameOK.mono hxK h, indexMap_commit_ok hbl hT.2.1,
      indexMap_commit_ok hbx hT.2.2⟩,
    hc.entry.1.2.1, DepClosed.grow hc.entry.1.2.2 hxN (fun n hn =>
      (declared_iff_get (hcur.trans hm.views.current) n).mpr
        (let ⟨d, hd⟩ := (declared_iff_get hm.views.current n).mp hn
        ⟨d, (env_get_rows hrowsE n d).mpr ((env_get_rows hp.core.envRows n d).mp hd)⟩)) rfl rfl rfl⟩,
    hc.entry.2⟩,
    ⟨fun hpk nm hm' => hspelled nm (hc.literals.cached hpk nm hm'),
      fun root nm hd hl => hspelled nm (hc.literals.memo root nm hd hl)⟩,
    ⟨fun enabled nm hnm => by
      obtain ⟨text, h, d, hsp', hcell, hspell0, hdecl, hu, hp', hden⟩ := hc.stringPackageSafe.1 enabled nm hnm
      exact ⟨text, h, d, hsp', by change arenaCell e.names h.val = some text; rw [hnames]; exact hcell,
        (hspell text).trans hspell0, (lookupDeclInMap_agree hag h).trans hdecl, hu, hp',
        nameKeyDenotes_mono (fun i x hx => by change arenaCell e.name_keys i = some x; rw [hkeys]; exact hx) hden⟩,
     fun u x hm hc' => hc.stringPackageSafe.2 u x hm hc'⟩,
    NatLiteralVisibleOK.of_idle_literals (hcur.trans hm.views.current)
      ⟨fun hpk nm hm' => hspelled nm (hc.literals.cached hpk nm hm'),
       fun root nm hd hl => hspelled nm (hc.literals.memo root nm hd hl)⟩,
    declsClosed_of_agree hc.declsClosed rfl (lookupDeclInMap_agree hag) hspelled
      ((env_commit_frame (rows := rows) hcom).2.2.2.2.1 hp.partialShape), ?_,
    hc.constant.1, (hbk.2.2.2.2.2.2.2.2.2.2.2).trans hc.constant.2⟩
  · rcases hc.pool st hst with ⟨hgen, hh, hall⟩ | ⟨tag, hgen, hlive, hle, hh, hnamesB, hread⟩
    · exact .inl ⟨hgen, Layered.Session.HolderOK.agree hh hxN hxL hag hp.core.keys.tables.1 hwN
        hp.core.keys.tables.2.1 hwK, hall⟩
    · refine .inr ⟨tag, hgen, hlive, hle, Layered.Session.HolderOK.agree hh hxN hxL hag hp.core.keys.tables.1 hwN
        hp.core.keys.tables.2.1 hwK, fun n hn => by change n.val < arenaLen e.names; rw [hnames]; exact hnamesB n hn,
        fun reader ctx hel htag => ?_⟩
      cases hel with
      | queued hj' =>
        have hj'' := hj'
        simp only [hquiesc] at hj''
        cases hj''
      | captured =>
        obtain ⟨htag', jobRows, G, hjr, hkn, henv, hsi, hlocs⟩ := hread s1.env s1.context .captured htag
        obtain rfl := hjr rfl
        refine ⟨htag', jobRows, G, fun _ => rfl, fun slot text hmem => ?_,
          (env_commit_frame (rows := jobRows) hcom).2.2.2.2.2 _ _ henv,
          storeInv_staticWorld_agree hp.core.terms.store hp.core.terms.store
            (TermArenasEq.refl _) rfl hag (.inr hcc) hp.core.envRows hp.core.keys.tables.1 hwN hp.core.keys.tables.2.1 hwK hsi, hlocs⟩
        rw [resolve_agree hag]; exact hkn slot text hmem
  · have hcore : InputCore s1 rows (rest.length + 1) := ⟨hp.core.envRows, hp.partialShape, hp.core.keys,
      hp.core.compactNone, hp.core.terms.store, hp.core.terms.levels, hp.core.terms.inst, hp.core.unpacked, hm.views, hc.fingerprints⟩
    exact hcore.fingerprintsTo ⟨fun _ _ h => h, fun _ _ h => h, fun i x h => by rw [hkeys]; exact h,
      fun n d h => ⟨d, by rw [lookupDeclInMap_agree hag]; exact h⟩⟩ rfl hv'

/-! ### `checkpoint`, `commit_checkpoint`, and `rollback` frames -/

/-- `checkpoint_after_flush` on a flushed unpoisoned input (`s.jobs.val = []`) with a checkpoint
identity above `ctr` pushes a `SavedMark` and restores `Rep` with `cp.owner` as the new counter
(`k.entries` unchanged, `k.marks` extended by `k.entries.length`). `parse.transaction.Input.checkpoint`
is `flush` followed by this step (`checkpoint_simP`).

Route: `Rep`'s parts are `rep_phys_checkpoint`, `repRows_checkpoint`, `repMarks_checkpoint` and
`rep_caches_checkpoint` (with `hrep`'s views idle); `RepJobs`: `RepJobsModel.all_checked_of_empty` on the incoming model
with `hquiesc`, then `RepJobsModel.of_all_checked` on the output's empty jobs and unchanged entries; the
`transaction_failed` and `failed` flags are unchanged; the two `ArenasExtend` come from `rep_phys_checkpoint`. -/
theorem rep_checkpoint_ok {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {owner : Option U64} {cp : parse.transaction.Checkpoint} {tid : Leap.Statement.TokenId}
    (hrep : Rep s k g ctr) (hquiesc : s.jobs.val = [])
    (hown : ctr < cp.owner.val)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    ∃ (e0 : env.Environment),
      let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
      let k' : Model.K := { k with marks := k.entries.length :: k.marks }
      let g' : RepGhost := { g with marks := m :: g.marks }
      Rep s' k' g' cp.owner.val ∧ ArenasExtend s s' ∧ ArenasExtend s' s := by
  obtain ⟨htf, hkf, hp, hr, hm, hc, hj⟩ := hrep
  refine ⟨s.env, ?_⟩
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, hon, hfz, hbeg, hbn, hbl, hbx, hvb, htc,
    hdeps, hs', hcp⟩ := checkpoint_after_flush_steps hcall
  have hjobs' : s'.jobs.val = [] := by rw [hs']; exact hquiesc
  subst hs'
  obtain ⟨hphys, hext, hext'⟩ := rep_phys_checkpoint (s := s) hp hcall
  have hchk : ∀ e ∈ k.entries, e.checked = true :=
    RepJobsModel.all_checked_of_empty hj.model hquiesc
  have hr' := repRows_checkpoint (k := k) (g := g) hp hr hcall
  have hc' := rep_caches_checkpoint (g := g) hp hc hm.views hquiesc hcall
  exact ⟨⟨htf, hkf, hphys,
      ⟨hr'.envRows, hr'.complete, hr'.sound, hr'.identityOK, hr'.safeBlockRefs, hr'.strLitSafe⟩,
      repMarks_checkpoint ⟨htf, hkf, hp, hr, hm, hc, hj⟩ hquiesc hown hcall,
      ⟨hc'.cached, hc'.packageHolder, hc'.baseHolder, hc'.pool, hc'.poolPhys, hc'.entry,
        hc'.literals, hc'.stringPackageSafe, hc'.natLitVisible, hc'.declsClosed, hc'.fingerprints, hc'.constant⟩,
      RepJobs.of_empty hjobs' (RepJobsModel.of_all_checked hjobs' hchk)⟩,
    hext, hext'⟩

/-- `commit_checkpoint` on an owned innermost checkpoint `m` (after flush succeeds) pops `m` from
`g.marks`, closes one journal frame on `env`, `names`, `levels`, `exprs`, and `views`, preserves
`DepUndoAt` for all remaining outer marks, and restores `Rep`.

Route: `Rep`'s parts are `rep_phys_commit`, `repRows_commit`, `repMarks_commit` and `rep_caches_commit`; `RepJobs`:
`RepJobsModel.all_checked_of_empty` on the incoming model with `hquiesc`, then `RepJobsModel.of_all_checked` on the
output's empty jobs and unchanged entries; the flags are unchanged; `ArenasExtend` from `rep_phys_commit`. -/
theorem rep_commit_checkpoint_ok {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr : Nat}
    {cut : Nat} {krest : List Nat}
    (hrep : Rep s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (.Ok (), s')) :
    Rep s' { k with marks := krest } ⟨rows, rest⟩ ctr ∧
    ArenasExtend s s' := by
  obtain ⟨htf, hkf, hp, hr, hm, hc, hj⟩ := hrep
  obtain ⟨s1, e, im, im1, im2, mv, undo, hown, hfl, hcom, hbn, hbl, hbx, hvc, hundo, hs'⟩ :=
    commit_checkpoint_idle_steps (cp := m.cp) hm.views.current hcall
  have hchk : ∀ e ∈ k.entries, e.checked = true :=
    RepJobsModel.all_checked_of_empty (k := { k with marks := cut :: krest }) hj.model hquiesc
  obtain rfl := flush_quiescent_eq hquiesc hfl
  have hjobs' : s'.jobs.val = [] := by rw [hs']; exact hquiesc
  subst hs'
  obtain ⟨hphys, hext⟩ := rep_phys_commit hp hm hquiesc hcall
  exact ⟨⟨rfl, hkf, hphys, repRows_commit hp hr hm hquiesc hcall,
      repMarks_commit hp hm hquiesc hcall, rep_caches_commit hp hc hm hquiesc hcall,
      RepJobs.of_empty hjobs' (RepJobsModel.of_all_checked hjobs' hchk)⟩,
    hext⟩

/-- `commit_checkpoint` on a non-owned (stale or wrong-input) checkpoint returns `.Err` and leaves
`s` completely untouched (`s' = s`). -/
theorem rep_commit_checkpoint_wrong_owner {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint} {err : error_ast.Error error.Diagnostic}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner)
    (hcall : parse.transaction.Input.commit_checkpoint s cp = .ok (.Err err, s')) :
    s' = s := by
  unfold parse.transaction.Input.commit_checkpoint at hcall
  obtain ⟨r, hr, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨hiff, -⟩ := owns_checkpoint_iff hm hr
  cases r with
  | Ok u =>
    obtain ⟨m, rest, hmr, ho⟩ := hiff.mp (by cases u; rfl)
    exact absurd ho (hnot m rest hmr)
  | Err e =>
    simp only at hcall
    exact (Prod.mk.inj (Result.ok_injective hcall)).2.symm

/-- Rollback helper 1 (`env.Environment.rollback_transaction`): rolls back `decls`, `names`,
`name_keys`, `name_map`, and `name_intern` to the exact rows and name arenas of `m.inpC.env`,
preserving `EnvRows`, `NameKeysOK`, `EnvNamesIn`, and `EnvJournaled` for all outer marks. -/
theorem rollback_env_restores_rows {s : parse.Input} {e' : env.Environment}
    {m : SavedMark} {rest : List SavedMark} {rows : U32 → Option env.Decl}
    {k : Model.K} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : env.Environment.rollback_transaction s.env m.cp.names = .ok e') :
    EnvRows e' m.rowsC ∧ NameKeysOK e' ∧ EnvNamesIn m.rowsC (arenaLen e'.names) ∧
    arenaVals e'.names = arenaVals m.inpC.env.names ∧
    arenaVals e'.name_keys = arenaVals m.inpC.env.name_keys := by
  have hmk := hm.mark 0 m rfl
  have hj : EnvJournaled s.env ((rest.reverse.map (·.e0)) ++ [m.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm.journaled
  have hT := hmk.phys.core.keys.tables
  have hTs := hp.keys.tables
  have hag := hmk.agrees
  have hlenN : m.cp.names.val = (arenaVals m.e0.names).length := by
    rw [hmk.names, ← hag.2.2.2.2.2.2.1, arenaVals_length hT.1]
  have hlenK : m.cp.names.val = (arenaVals m.e0.name_keys).length := by
    rw [hmk.names, hT.2.2.1, ← hag.2.2.2.2.2.2.2, arenaVals_length hT.2.1]
  obtain ⟨-, hag', hwN, hwK, hcc⟩ := env_rollback_journaled hj hTs.1 hTs.2.1 hlenN hlenK hcall
  have hA : EnvAgrees e' m.inpC.env := hag'.trans hag.symm
  have hlen : arenaLen e'.names = arenaLen m.inpC.env.names := by
    rw [← arenaVals_length hwN, ← arenaVals_length hT.1, hA.2.2.2.2.2.2.1]
  exact ⟨hmk.phys.core.envRows.agree hA (Or.inl hcc), Layered.Session.NameKeysOK.agree hmk.phys.core.keys hA hwN hwK,
    hlen ▸ hmk.phys.core.envNames, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2⟩

/-- After `rollback_transaction` to the innermost mark `m`, the environment agrees with `m.inpC`'s, has no checking
cache, and keeps well-formed name and name-key arenas. Route: the steps of `rollback_env_restores_rows` before its last
line (`env_rollback_journaled` with `hm.journaled`, then `hag'.trans hag.symm`). -/
theorem rollback_env_agrees {s : parse.Input} {e' : env.Environment}
    {m : SavedMark} {rest : List SavedMark} {rows : U32 → Option env.Decl}
    {k : Model.K} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : env.Environment.rollback_transaction s.env m.cp.names = .ok e') :
    EnvAgrees e' m.inpC.env ∧ e'.checking_cache = none ∧ ArenaWF e'.names ∧ ArenaWF e'.name_keys := by
  have hmk := hm.mark 0 m rfl
  have hj : EnvJournaled s.env ((rest.reverse.map (·.e0)) ++ [m.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm.journaled
  have hT := hmk.phys.core.keys.tables
  have hTs := hp.keys.tables
  have hag := hmk.agrees
  have hlenN : m.cp.names.val = (arenaVals m.e0.names).length := by
    rw [hmk.names, ← hag.2.2.2.2.2.2.1, arenaVals_length hT.1]
  have hlenK : m.cp.names.val = (arenaVals m.e0.name_keys).length := by
    rw [hmk.names, hT.2.2.1, ← hag.2.2.2.2.2.2.2, arenaVals_length hT.2.1]
  obtain ⟨-, hag', hwN, hwK, hcc⟩ :=
    env_rollback_journaled hj hTs.1 hTs.2.1 hlenN hlenK hcall
  have hA : EnvAgrees e' m.inpC.env := hag'.trans hag.symm
  exact ⟨hA, hcc, hwN, hwK⟩

theorem vec_drain_from_spec {v v' : alloc.vec.Vec Usize} {n : Usize}
    {iter : alloc.vec.drain.Drain Usize alloc.alloc.Global}
    (h : alloc.vec.Vec.drain alloc.alloc.Global (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Usize)
      v { start := n } = .ok (iter, v')) :
    iter.remaining = v.val.drop n.val ∧ v'.val = v.val.take n.val := by
  unfold alloc.vec.Vec.drain core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound at h
  simp only [bind_ok] at h
  split at h
  · rename_i hle
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [alloc.vec.Vec.len], ?_⟩
    simp [alloc.vec.Vec.from_val, alloc.vec.Vec.len]
  · exact absurd h (by simp)

private theorem rollback_loop_nil (nm : node_memo.NodeMemo Bool) (c : parse.transaction.Checkpoint) :
    parse.transaction.Input.rollback_loop ⟨[]⟩ nm c = .ok nm := by
  rw [parse.transaction.Input.rollback_loop.eq_def]
  simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next, StdModel.drainIterator,
    StdModel.drainNext, bind_ok]
  rfl

private theorem rollback_loop_cons (x : Usize) (xs : List Usize) (nm : node_memo.NodeMemo Bool)
    (c : parse.transaction.Checkpoint) :
    parse.transaction.Input.rollback_loop ⟨x :: xs⟩ nm c =
      (if x < c.dependencies then do
        let i1 ← node_memo.NodeMemo.impl.len core.marker.CopyBool Bool.Insts.CoreDefaultDefault nm
        if x < i1 then do
            let b ← node_memo.NodeMemo.get core.marker.CopyBool Bool.Insts.CoreDefaultDefault nm x
            if b = true then do
                let (_, nm1) ← node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault nm x false
                parse.transaction.Input.rollback_loop ⟨xs⟩ nm1 c
              else parse.transaction.Input.rollback_loop ⟨xs⟩ nm c
          else parse.transaction.Input.rollback_loop ⟨xs⟩ nm c
      else parse.transaction.Input.rollback_loop ⟨xs⟩ nm c) := by
  rw [parse.transaction.Input.rollback_loop.eq_def]
  simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next, StdModel.drainIterator,
    StdModel.drainNext, bind_ok]
  rfl

theorem rollback_loop_flags (c : parse.transaction.Checkpoint) :
    ∀ (rem : List Usize) (nm nm' : node_memo.NodeMemo Bool),
      parse.transaction.Input.rollback_loop ⟨rem⟩ nm c = .ok nm' →
      nm'.len = nm.len ∧ ∀ j, (memoFlag nm' j = true ↔
        memoFlag nm j = true ∧ ¬ (j < c.dependencies.val ∧ j < nm.len.val ∧ ∃ e ∈ rem, e.val = j)) := by
  intro rem
  induction rem with
  | nil =>
    intro nm nm' h
    rw [rollback_loop_nil] at h
    cases Result.ok_injective h
    exact ⟨rfl, fun j => by simp⟩
  | cons x xs ih =>
    intro nm nm' h
    rw [rollback_loop_cons] at h
    have hmem : ∀ j, (∃ e ∈ x :: xs, e.val = j) ↔ x.val = j ∨ ∃ e ∈ xs, e.val = j := by
      intro j; simp
    split at h
    · rename_i hxc
      have hxcv : x.val < c.dependencies.val := by scalar_tac
      obtain ⟨l, hl, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      simp only [node_memo.NodeMemo.impl.len] at hl
      cases Result.ok_injective hl
      split at h
      · rename_i hxl
        have hxlv : x.val < nm.len.val := by scalar_tac
        obtain ⟨b, hb, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        have hbv := memo_get_flag hb
        split at h
        · rename_i hbt
          obtain ⟨⟨old, nm1⟩, hrep, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨-, hlen1, hflag1⟩ := memo_replace_flag hrep
          obtain ⟨hlenF, hF⟩ := ih _ _ h
          refine ⟨hlenF.trans hlen1, fun j => ?_⟩
          rw [hF j, hflag1 j, hmem, hlen1]
          by_cases hj : j = x.val
          · subst hj
            simp [hxcv, hxlv]
          · have hxj : x.val ≠ j := fun h => hj h.symm
            simp [hj, hxj]
        · rename_i hbf
          obtain ⟨hlenF, hF⟩ := ih _ _ h
          refine ⟨hlenF, fun j => ?_⟩
          rw [hF j, hmem]
          by_cases hj : j = x.val
          · subst hj
            have hf : memoFlag nm x.val = false := by rw [← hbv]; simpa using hbf
            simp [hf]
          · have hxj : x.val ≠ j := fun h => hj h.symm
            simp [hxj]
      · rename_i hxl
        have hxlv : nm.len.val ≤ x.val := by scalar_tac
        obtain ⟨hlenF, hF⟩ := ih _ _ h
        refine ⟨hlenF, fun j => ?_⟩
        rw [hF j, hmem]
        by_cases hj : j = x.val
        · subst hj
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun ⟨_, h4, _⟩ => absurd h4 (by omega)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun ⟨h3, h4, h5⟩ => h2 ⟨h3, h4, .inr h5⟩⟩
        · have hxj : x.val ≠ j := fun h => hj h.symm
          simp [hxj]
    · rename_i hxc
      have hxcv : c.dependencies.val ≤ x.val := by scalar_tac
      obtain ⟨hlenF, hF⟩ := ih _ _ h
      refine ⟨hlenF, fun j => ?_⟩
      rw [hF j, hmem]
      by_cases hj : j = x.val
      · subst hj
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun ⟨h3, _, _⟩ => absurd h3 (by omega)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun ⟨h3, h4, h5⟩ => h2 ⟨h3, h4, .inr h5⟩⟩
      · have hxj : x.val ≠ j := fun h => hj h.symm
        simp [hxj]

/-- Rollback helper 2 (`rollback_loop` + `dependencies.truncate`): undoes every dependency mark
recorded after `m.cp.dependency_undo`, restoring `DepUndoAt` for `m.inpC` and all outer marks.
The live memo's cells past its length read `false` (`RepPhysFailed.depsTail`). -/
theorem rollback_deps_restores_undo {s : parse.Input} {deps' : node_memo.NodeMemo Bool}
    {m : SavedMark} {rest : List SavedMark} {rows : U32 → Option env.Decl}
    {k : Model.K} {ctr cut : Nat} {krest : List Nat}
    {iter : alloc.vec.drain.Drain Usize alloc.alloc.Global}
    {undo' : alloc.vec.Vec Usize} {nm : node_memo.NodeMemo Bool}
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (htail : MemoTailClear s.dependencies)
    (hdrain : alloc.vec.Vec.drain alloc.alloc.Global
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Usize)
      s.dependency_undo { start := m.cp.dependency_undo } = .ok (iter, undo'))
    (hloop : parse.transaction.Input.rollback_loop iter s.dependencies m.cp = .ok nm)
    (htrunc : node_memo.NodeMemo.truncate core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      nm m.cp.dependencies = .ok deps') :
    DepUndoAt { s with dependencies := deps', dependency_undo := undo' } m := by
  have hmk := hm.mark 0 m rfl
  obtain ⟨hle, hflag⟩ := hm.depUndo m (List.mem_cons_self ..)
  obtain ⟨hrem, hundo⟩ := vec_drain_from_spec hdrain
  obtain ⟨hlenN, hN⟩ := rollback_loop_flags m.cp iter.remaining s.dependencies nm hloop
  obtain ⟨hT1, hT2⟩ := memo_truncate_flag htrunc
  have hmTail : MemoTailClear m.inpC.dependencies := hmk.phys.core.depsTail
  have hmLen := hmk.memoLen
  have hlv : nm.len.val = s.dependencies.len.val := by rw [hlenN]
  refine ⟨by simp only [hundo, List.length_take]; omega, fun j => ?_⟩
  simp only [hundo, List.drop_take_self, List.any_nil, Bool.not_false, Bool.and_true]
  have hdeps' : j < m.cp.dependencies.val → memoFlag deps' j = memoFlag nm j := by
    intro hj
    by_cases hlt : m.cp.dependencies.val < nm.len.val
    · rw [hT2 hlt j, ite_eq_left hj]
    · rw [hT1 (by omega)]
  rw [hflag j]
  by_cases hj : j < m.cp.dependencies.val
  · rw [hdeps' hj]
    apply Bool.eq_iff_iff.mpr
    rw [hN j, hrem]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun ⟨_, _, e, he, hev⟩ => h2 e he hev⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun e he hev => ?_⟩
      by_cases hjl : j < s.dependencies.len.val
      · exact h2 ⟨hj, hjl, e, he, hev⟩
      · rw [htail j (by omega)] at h1
        cases h1
  · have hm0 : memoFlag m.inpC.dependencies j = false := hmTail j (by omega)
    rw [hflag j] at hm0
    have hd0 : memoFlag deps' j = false := by
      by_cases hlt : m.cp.dependencies.val < nm.len.val
      · rw [hT2 hlt j, ite_eq_right hj]
      · rw [hT1 (by omega)]
        apply Bool.eq_false_iff.mpr
        intro hnm
        rw [hN j] at hnm
        rw [htail j (by omega)] at hnm
        exact Bool.false_ne_true hnm.1
    rw [hd0, hm0]

/-- `p && !(q || r) = (p && !r) && !q`. -/
private theorem bool_and_not_or (p q r : Bool) : (p && !(q || r)) = ((p && !r) && !q) := by
  cases p <;> cases q <;> cases r <;> rfl

/-- `DepUndoAt` for a mark saved before `m` survives rollback to `m`: the undo entries drained from
`m.cp.dependency_undo` on only clear flags that `m` had not set, and the entries below it are kept. -/
theorem depUndoAt_rollback_outer {s : parse.Input} {m m' : SavedMark}
    {deps' : node_memo.NodeMemo Bool} {nm : node_memo.NodeMemo Bool} {undo' : alloc.vec.Vec Usize}
    {iter : alloc.vec.drain.Drain Usize alloc.alloc.Global}
    (hd : DepUndoAt s m') (hdM : DepUndoAt s m)
    (hdesc : m'.cp.dependency_undo.val ≤ m.cp.dependency_undo.val)
    (hmLen : m.cp.dependencies.val = m.inpC.dependencies.len.val)
    (hmTail : MemoTailClear m.inpC.dependencies)
    (htail : MemoTailClear s.dependencies)
    (hdrain : alloc.vec.Vec.drain alloc.alloc.Global
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Usize)
      s.dependency_undo { start := m.cp.dependency_undo } = .ok (iter, undo'))
    (hloop : parse.transaction.Input.rollback_loop iter s.dependencies m.cp = .ok nm)
    (htrunc : node_memo.NodeMemo.truncate core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      nm m.cp.dependencies = .ok deps') :
    (m'.cp.dependency_undo.val ≤ undo'.val.length ∧
      ∀ j : Nat, memoFlag m'.inpC.dependencies j =
        (memoFlag deps' j && !(undo'.val.drop m'.cp.dependency_undo.val).any
          (fun e => e.val == j))) := by
  obtain ⟨hle, hflag⟩ := hd
  obtain ⟨hleM, hflagM⟩ := hdM
  obtain ⟨hrem, hundo⟩ := vec_drain_from_spec hdrain
  obtain ⟨hlenN, hN⟩ := rollback_loop_flags m.cp iter.remaining s.dependencies nm hloop
  obtain ⟨hT1, hT2⟩ := memo_truncate_flag htrunc
  have hlv : nm.len.val = s.dependencies.len.val := by rw [hlenN]
  -- the kept undo entries are those between `m'`'s and `m`'s undo points
  have hsplit : ∀ j, (s.dependency_undo.val.drop m'.cp.dependency_undo.val).any
        (fun e => e.val == j) =
      (((s.dependency_undo.val.drop m'.cp.dependency_undo.val).take
        (m.cp.dependency_undo.val - m'.cp.dependency_undo.val)).any (fun e => e.val == j) ||
      (s.dependency_undo.val.drop m.cp.dependency_undo.val).any (fun e => e.val == j)) := by
    intro j
    have h1 : (s.dependency_undo.val.drop m'.cp.dependency_undo.val) =
        (s.dependency_undo.val.drop m'.cp.dependency_undo.val).take
            (m.cp.dependency_undo.val - m'.cp.dependency_undo.val) ++
          (s.dependency_undo.val.drop m.cp.dependency_undo.val) := by
      conv_lhs =>
        rw [← List.take_append_drop (m.cp.dependency_undo.val - m'.cp.dependency_undo.val)
          (s.dependency_undo.val.drop m'.cp.dependency_undo.val)]
      rw [List.drop_drop, Nat.add_sub_cancel' hdesc]
    conv_lhs => rw [h1]
    rw [List.any_append]
  refine ⟨by simp only [hundo, List.length_take]; omega, fun j => ?_⟩
  simp only [hundo, List.drop_take]
  have hdeps' : j < m.cp.dependencies.val → memoFlag deps' j = memoFlag nm j := by
    intro hj
    by_cases hlt : m.cp.dependencies.val < nm.len.val
    · rw [hT2 hlt j, ite_eq_left hj]
    · rw [hT1 (by omega)]
  rw [hflag j]
  by_cases hj : j < m.cp.dependencies.val
  · rw [hdeps' hj]
    by_cases hjn : j < nm.len.val
    · -- both flags live below `nm`'s length, so the row equations compose
      have hboth : memoFlag nm j = (memoFlag s.dependencies j &&
          !(s.dependency_undo.val.drop m.cp.dependency_undo.val).any (fun e => e.val == j)) := by
        have hlt : j < s.dependencies.len.val := by omega
        have hiff := hN j
        rw [hrem] at hiff
        apply Bool.eq_iff_iff.mpr
        rw [hiff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
          hj, hlt, true_and]
        exact and_congr_right fun _ => ⟨
          fun absent e he hev => absent ⟨e, he, hev⟩,
          fun absent ⟨e, he, hev⟩ => absent e he hev⟩
      rw [hboth, hsplit j, bool_and_not_or]
    · -- beyond `nm`'s length both flags are clear
      have hlen : s.dependencies.len.val ≤ j := by omega
      have hA0 : memoFlag s.dependencies j = false := htail j hlen
      have hnm0 : memoFlag nm j = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [hN j, hrem] at h
        rw [hA0] at h
        exact Bool.false_ne_true h.1
      rw [hnm0, hA0]
      simp
  · -- above `m`'s saved length both sides are clear: `m.inpC` cleared the flag, and `m'` was saved
    -- before that flag was set
    have hd0 : memoFlag deps' j = false := by
      by_cases hlt : m.cp.dependencies.val < nm.len.val
      · rw [hT2 hlt j, ite_eq_right hj]
      · rw [hT1 (by omega)]
        apply Bool.eq_false_iff.mpr
        intro hnm
        rw [hN j] at hnm
        rw [htail j (by omega)] at hnm
        exact Bool.false_ne_true hnm.1
    have hm0 : memoFlag m.inpC.dependencies j = false := hmTail j (by omega)
    rw [hflagM j] at hm0
    rw [hd0, Bool.false_and, hsplit j, bool_and_not_or, hm0, Bool.false_and]

/-- `NamesPrefix` is transitive. -/
theorem NamesPrefix.trans {a b c : env.Environment} (h1 : NamesPrefix a b) (h2 : NamesPrefix b c) :
    NamesPrefix a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Dropping the middle element of a `Pairwise` chain whose last element is replaced by any `z` that
everything before it relates to through the middle element. -/
private theorem pairwise_snoc_of_mid {α : Type} {R : α → α → Prop} {L : List α} {x y z : α}
    (h : (L ++ [x] ++ [y]).Pairwise R) (hsub : ∀ a ∈ L, R a x → R a z) : (L ++ [z]).Pairwise R := by
  rw [List.append_assoc, List.pairwise_append] at h
  obtain ⟨hL, -, hLy⟩ := h
  rw [List.pairwise_append]
  refine ⟨hL, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact hsub a ha (hLy a ha x (by simp))

/-- Rollback helper 3 (`parse.views.ModuleViews.rollback`): under `ViewsIdle` at depth
`rest.length + 1`, rolling back to a mark saved with no view current restores `ViewsIdle` at depth
`rest.length`. -/
theorem rollback_views_idle {s : parse.Input} {t' : term.Terms} {e' : env.Environment}
    {mv' : parse.views.ModuleViews} {m : SavedMark} {n : Nat}
    (hv : ViewsIdle s (n + 1)) (hcur : m.cp.views.current = none)
    (hcall : parse.views.ModuleViews.rollback s.views t' e' m.cp.views = .ok mv') :
    ViewsIdle { s with views := mv' } n :=
  Layered.Session.ViewsIdle.rollback hv hcur hcall

/-- What a returning `rollback` on an owned checkpoint leaves: the terms rewound from the frozen terms, the
environment rolled back, the dependency memo restored by draining the undo log, the queue and pooled stores
cleared, the reader maps and views rolled back, the counters and flags of the checkpoint, and the context rebuilt by a
forced refresh before the final transaction fields.

Route: unfold `parse.transaction.Input.rollback` and peel the binds with `bind_eq_ok`. `clear_checking_stores` and
`forget_fingerprints` keep `t`, `env`, `dependencies` and `dependency_undo` (unfold them as in
`rep_caches_clear_checking_stores` and `rep_caches_forget_fingerprints`), and `refresh_context_progress` says the
final input is the record before it with a new context and generation counter. -/
theorem rollback_fields {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Ok (), s')) :
    (∃ t, term.Terms.freeze s.t = .ok t ∧ term.Terms.rewind t cp.terms = .ok s'.t) ∧
    env.Environment.rollback_transaction s.env cp.names = .ok s'.env ∧
    (∃ iter nm, alloc.vec.Vec.drain alloc.alloc.Global
        (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Usize) s.dependency_undo
        { start := cp.dependency_undo } = .ok (iter, s'.dependency_undo) ∧
      parse.transaction.Input.rollback_loop iter s.dependencies cp = .ok nm ∧
      node_memo.NodeMemo.truncate core.marker.CopyBool Bool.Insts.CoreDefaultDefault nm cp.dependencies =
        .ok s'.dependencies) ∧
    s'.jobs.val = [] ∧ s'.stores.val = [] ∧ s'.transaction = cp.parent ∧ s'.transaction_failed = false ∧
    s'.clique = none ∧ s'.recording_deps = false ∧ s'.string_package = cp.string_package ∧ s'.count = cp.count ∧
    s'.base_verdicts = s.base_verdicts ∧ s'.root = s.root ∧ s'.threads = s.threads ∧
    parse.IndexMap.rollback s.names = .ok s'.names ∧ parse.IndexMap.rollback s.levels = .ok s'.levels ∧
    parse.IndexMap.rollback s.exprs = .ok s'.exprs ∧
    parse.views.ModuleViews.rollback s.views s'.t s'.env cp.views = .ok s'.views ∧
    (∃ hm, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 Bool
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = .ok hm ∧ s'.package_verdicts = (nbe.Known.NONE, hm)) ∧
    (∃ f, declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok f ∧ s'.fingerprints = f) ∧
    (∃ pre post, parse.views.Input.refresh_context pre true = .ok post ∧
      (s' = { post with transaction := cp.parent, transaction_failed := false, clique := none })) := by
  unfold parse.transaction.Input.rollback at hcall
  obtain ⟨r, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases r with
  | Err e =>
    obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases h1
  | Ok u =>
    obtain ⟨v, hv, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    unfold alloc.vec.Vec.clear at hv
    cases Result.ok_injective hv
    obtain ⟨self1, hs1, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨t, hfz, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨t1, hrw, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨self2, hfg, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨ev, henv, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨im, him, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨im1, him1, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨im2, him2, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨⟨iter, v1⟩, hdr, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨nm, hlp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨nm1, htr, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨nm2, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨v2, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨v3, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨nm3, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨mv, hmv, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨self3, hrc, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    unfold parse.transaction.Input.clear_checking_stores at hs1
    obtain ⟨sv, hsv, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
    unfold alloc.vec.Vec.clear at hsv
    cases Result.ok_injective hsv
    obtain ⟨pv, hpv, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
    cases Result.ok_injective hs1
    unfold declaration.identical.Input.forget_fingerprints at hfg
    obtain ⟨fp, hfp, hfg⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hfg
    cases Result.ok_injective hfg
    rw [(refresh_context_progress hrc).1]
    refine ⟨⟨t, hfz, hrw⟩, henv, ⟨iter, nm, hdr, hlp, htr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, him, him1, him2, hmv, ⟨pv, hpv, rfl⟩, ⟨fp, hfp, rfl⟩, ?_⟩
    refine ⟨_, self3, hrc, ?_⟩
    rw [(refresh_context_progress hrc).1]


/-- A prefix of `b`'s arenas is a prefix of any store with `b`'s arena values. Each field rewrites with `he`'s or
`hl`'s equation. -/
theorem TermsPrefix.of_arenasEq {a b c : term.Terms} (h : TermsPrefix a b) (he : TermArenasEq c.scope b.scope)
    (hl : arenaVals c.u.levels = arenaVals b.u.levels) : TermsPrefix a c :=
  ⟨by rw [he.packed]; exact h.packed, by rw [he.extra]; exact h.extra,
    by rw [he.level_args]; exact h.level_args, by rw [he.wide_masks]; exact h.wide_masks,
    by rw [he.nats]; exact h.nats, by rw [he.strs]; exact h.strs, by rw [hl]; exact h.levels⟩


/-- After `rollback` to the innermost mark `m`, the terms are `m.inpC`'s: well formed, naming only `m.inpC`'s
names, with `m.inpC`'s arena values.

Route: `rollback_fields` gives `freeze s.t = ok t` and `rewind t m.cp.terms = ok s'.t`.
`terms_freeze_phys_frame hp.terms hp.termNames` gives `t`'s frame. Then `terms_rewind_phys_frame` with `t₀ := m.inpC.t`:
`MarkOK` from `hm.mark 0 m rfl` gives `.phys.core.terms`, `.phys.core.termNames` and `.terms`; `hpre` is
`TermsPrefix.of_arenasEq` on the last pair of `hm.chain`; `hbl` is `0 ≤ _`, from `hp.freshBase.2` and the base length
`terms_freeze_backing` keeps. -/
theorem rollback_terms_frame {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    TermsPhysOK s'.t ∧ TermNamesIn s'.t m.inpC.env.names ∧ TermArenasEq s'.t.scope m.inpC.t.scope ∧
      arenaVals s'.t.u.levels = arenaVals m.inpC.t.u.levels := by
  obtain ⟨⟨t, hfz, hrw⟩, -, -⟩ := rollback_fields hcall
  have hmk := hm.mark 0 m rfl
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.terms hp.termNames hfz
  have hpre0 : TermsPrefix m.inpC.t s.t := by
    have hch := hm.chain
    -- No `List.append_assoc` here: it would put `m.inpC.t` into `l₂` of `pairwise_append` and turn the
    -- membership below into a false-looking `∃ a ∈ rest, a.inpC.t = m.inpC.t`.
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hch
    rw [List.pairwise_append] at hch
    exact hch.2.2 m.inpC.t (by simp) s.t (by simp)
  have hblc := terms_freeze_backing hfz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h18, -, -, -, -, -⟩ := hblc
  have hbl0 : t.scope.base_len.val ≤ termLen m.inpC.t.scope := by
    rw [h18, hp.freshBase.2]
    simp
  exact terms_rewind_phys_frame hmk.phys.core.terms hmk.phys.core.termNames htP
    (TermsPrefix.of_arenasEq hpre0 hTE hLV) hbl0 hmk.terms hrw

/-- `rollback` keeps an unpacked, unleased input with a fresh term base and no compact name intern.

Route: from `rollback_fields hcall` take only its first two conjuncts,
`obtain ⟨⟨t, hfz, hrw⟩, henv, -⟩ := rollback_fields hcall`.
- `hT1 : TermsBackingKept s.t t := terms_freeze_backing hfz`.
- `hT2 : TermsBackingKept t s'.t := terms_rewind_backing_kept hrw`.
- `hT := hT1.trans hT2 : TermsBackingKept s.t s'.t`, and `hE := env_rollback_backing henv : EnvBackingKept s.env s'.env`.
- Then: `InputUnpacked.of_backing hu hE hT`; `Unleased.of_backing hl hE hT`; the hints `packed` and `base_len` from
  `hT`'s 17th and 18th fields (`s'.… = s.…`) rewritten into `hf`; `compact_name_intern` from `hE`'s 10th field
  (`ev'.compact_name_intern = ev.compact_name_intern`) rewritten into `hc`. -/
theorem rollback_backing {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    (hu : InputUnpacked s) (hl : Unleased s)
    (hf : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize)
    (hc : s.env.compact_name_intern = none)
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Ok (), s')) :
    InputUnpacked s' ∧ Unleased s' ∧ (s'.t.scope.hints.packed = none ∧ s'.t.scope.base_len = 0#usize) ∧
      s'.env.compact_name_intern = none ∧ (HintBasesUnpacked s.t.scope.hints → HintBasesUnpacked s'.t.scope.hints) := by
  obtain ⟨⟨t, hfz, hrw⟩, henv, -⟩ := rollback_fields hcall
  have hT1 : TermsBackingKept s.t t := terms_freeze_backing hfz
  have hT2 : TermsBackingKept t s'.t := terms_rewind_backing_kept hrw
  have hT := hT1.trans hT2
  have hTc := hT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, h18, -, -, -, -, -⟩ := hTc
  have hE := env_rollback_backing henv
  have hEc := hE
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -, -⟩ := hEc
  exact ⟨InputUnpacked.of_backing hu hE hT, Unleased.of_backing hl hE hT,
    ⟨h17.trans hf.1, h18.trans hf.2⟩, h10.trans hc, hT.hintBasesUnpacked⟩

/-- `rollback` keeps the dependency memo's cells at and beyond its length clear.

Route: `rollback_fields`; `rollback_loop_flags` keeps the length and only clears flags; `memo_truncate_flag` and
`memo_truncate_len` for the truncation: at or above the length it is the identity, below it the cells from the new
length on are clear. -/
theorem rollback_depsTail {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    (htail : MemoTailClear s.dependencies)
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Ok (), s')) :
    MemoTailClear s'.dependencies := by
  obtain ⟨iter, nm, -, hlp, htr⟩ := (rollback_fields hcall).2.2.1
  obtain ⟨hlenN, hN⟩ := rollback_loop_flags cp iter.remaining s.dependencies nm hlp
  obtain ⟨ht1, ht2⟩ := memo_truncate_flag htr
  have hlen := memo_truncate_len htr
  intro j hj
  rw [hlen] at hj
  by_cases hlt : cp.dependencies.val < nm.len.val
  · rw [Nat.min_eq_right (le_of_lt hlt)] at hj
    rw [ht2 hlt j, ite_eq_right (by omega)]
  · have hle : nm.len.val ≤ cp.dependencies.val := by omega
    rw [ht1 hle]
    have hslen : s.dependencies.len.val ≤ j := by
      have : nm.len.val ≤ j := by rw [Nat.min_eq_left hle] at hj; exact hj
      rw [← hlenN]; exact this
    have hfalse := htail j hslen
    apply Bool.eq_false_iff.mpr
    intro htrue
    have hq := (hN j).mp htrue
    rw [hfalse] at hq
    exact Bool.false_ne_true hq.1

/-- After `rollback` to the innermost mark `m`, the environment keeps `m.inpC`'s partial shape and is live-checkable
over `m`'s rows.

Route: `MarkOK` (`hm.mark 0 m rfl`) gives `phys.partialShape` and `live` for `m.inpC`. `rollback_fields` gives
`rollback_transaction s.env m.cp.names = ok s'.env`, and `rollback_env_agrees` the `EnvAgrees`, empty checking cache and
`ArenaWF` premises of `EnvOK.agree`; `rollback_terms_frame` gives the equal term cells and level lengths. `PartialShape`
moves by rewriting with `lookupDeclInMap_agree`. -/
theorem rollback_env_live {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE m.rowsC := by
  have henv := (rollback_fields hcall).2.1
  have hmk := hm.mark 0 m rfl
  obtain ⟨hA, hcc, hwN, -⟩ := rollback_env_agrees hp hm henv
  obtain ⟨htP, -, hEq, hLV⟩ := rollback_terms_frame hp hm hcall
  have hcells : termCell s'.t.scope = termCell m.inpC.t.scope :=
    hEq.cells_eq htP.store.terms.store hmk.phys.core.terms.store.terms.store
  have hlenL : arenaLen s'.t.u.levels = arenaLen m.inpC.t.u.levels := by
    rw [← arenaVals_length htP.levels.mem,
      ← arenaVals_length hmk.phys.core.terms.levels.mem, hLV]
  refine ⟨fun n d hd hp' => ?_, EnvOK.agree hmk.live hcells hlenL hA (Or.inl hcc) hwN⟩
  rw [lookupDeclInMap_agree hA] at hd
  exact hmk.phys.partialShape n d hd hp'

/-- After `rollback`, the cached context is the one the forced refresh built. Route: `rollback_fields` gives the
refresh and the final record; `refresh_context_forced_cached` gives `CachedContextOK post`, and the final record changes
only fields `CachedContextOK` does not read. -/
theorem rollback_cached {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Ok (), s')) :
    Layered.Check.CachedContextOK s' := by
  have hfc := rollback_fields hcall
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨pre, post, hrc, hs'⟩⟩ := hfc
  obtain ⟨hk, hl, hg, hs⟩ := refresh_context_forced_cached hrc
  rw [hs']
  exact ⟨hk, hl, hg, hs⟩

/-- After `rollback`, the package verdicts are the empty map, which every holder condition accepts. Route:
`rollback_fields` gives `s'.package_verdicts = (Known.NONE, hm)` with `hm` the default map; unfold the default as in
`rep_caches_clear_checking_stores`: it has no entries, so `VerdictsOK` holds vacuously. -/
theorem rollback_packageHolder {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Ok (), s')) :
    HolderOK s'.t s'.env s'.package_verdicts.1 s'.package_verdicts.2 := by
  have hfc := rollback_fields hcall
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hm, hhm, hpq⟩, -, -⟩ := hfc
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhm
  cases Result.ok_injective hhm
  refine fun ctx _ m hmem => ?_
  rw [hpq] at hmem
  simp [KernelModel.FiniteMap.empty] at hmem

/-- After `rollback` to the innermost mark `m`, the base verdicts hold over the restored terms and environment. Route:
`MarkOK` (`hm.mark 0 m rfl`) gives `baseHolder` for `m.inpC`; `hm.constant` and `rollback_fields` give
`s'.base_verdicts = m.inpC.base_verdicts`; `Layered.Session.HolderOK.agree` moves it, with `TermArenasEq.extends` on
`rollback_terms_frame`'s `TermArenasEq` (and the equal level values), `rollback_env_agrees`, and the `ArenaWF` of
`MarkOK`'s `keys.tables`. -/
theorem rollback_baseHolder {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    HolderOK s'.t s'.env s'.base_verdicts.1 s'.base_verdicts.2 := by
  have hf := rollback_fields hcall
  obtain ⟨htP, -, hEq, hLV⟩ := rollback_terms_frame hp hm hcall
  obtain ⟨hA, -, hwN', hwK'⟩ := rollback_env_agrees hp hm hf.2.1
  have hmk := hm.mark 0 m rfl
  have hwS := hmk.phys.core.terms.store.terms.store
  have hwT := htP.store.terms.store
  have hfc := hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbv, -, -, -, -, -, -, -, -, -⟩ := hfc
  have hbase : s'.base_verdicts = m.inpC.base_verdicts :=
    hbv.trans (hm.constant m (List.mem_cons_self ..)).1.symm
  rw [hbase]
  exact HolderOK.agree hmk.baseHolder (hEq.symm.extends hwS hwT)
    (arenaExtends_of_vals hmk.phys.core.terms.levels.mem htP.levels.mem hLV.symm) hA
    hmk.phys.core.keys.tables.1 hwN' hmk.phys.core.keys.tables.2.1 hwK'

/-- After `rollback` to the innermost mark `m`, the ingest tables, dependency closure and clique are those of an entry
point. Route: `clique = none` and `recording_deps = false` from `rollback_fields`. `IngestTablesOK`: `indexIdle_rollback`
on each of `hm.readers` (with `rollback_fields`' `IndexMap.rollback` equations) gives idle maps over `[0]`, `[0]` and
`[]`, and `indexMapOK_of_idle` needs the name root `0` (`NameOK s'.env 0`, from the `NameKeysOK` of
`rollback_env_restores_rows`) and level `0` (`(rollback_terms_frame hp hm hcall).1.levels.zeroAt0`); `exprs` is
vacuous. `DepClosed` from `MarkOK`'s `entry` with `rollback_deps_restores_undo` (the dependency marks are `m.inpC`'s),
the equal term cells, idle views (`rollback_views_idle`) and `rollback_env_agrees`. -/
theorem rollback_entry {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    EntryPhys s' := by
  obtain ⟨-, henv, ⟨iter, nm, hdr, hlp, htr⟩, -, -, -, -, hclique, hrec, -, -, -, hroot, -, himN, himL,
    himE, hmv, -, -, -⟩ := rollback_fields hcall
  obtain ⟨htP, -, hTE, hLV⟩ := rollback_terms_frame hp hm hcall
  obtain ⟨-, hkeys, -, hvalsN, hvalsK⟩ := rollback_env_restores_rows hp hm henv
  have hmk := hm.mark 0 m rfl
  have hcurS : s'.views.current = none :=
    (rollback_views_idle (s := s) (n := rest.length) (mv' := s'.views) (m := m) hm.views
      (hm.savedIdle m (List.mem_cons_self ..)) hmv).current
  -- the ingest maps hold only their initial handles
  have hname : NameOK s'.env 0#u32 := ⟨.Root, hkeys.tables.2.2.2.1⟩
  have hlevel : ∃ u, arenaCell s'.t.u.levels 0 = some u := ⟨.Zero, htP.levels.zeroAt0⟩
  have hT : IngestTablesOK s' :=
    ⟨indexMapOK_of_idle (init := [0#u32]) (indexIdle_rollback hm.readers.1 himN)
        (by intro v hv; rw [List.mem_singleton] at hv; subst hv; exact hname),
      indexMapOK_of_idle (init := [0#u32]) (indexIdle_rollback hm.readers.2.1 himL)
        (by intro v hv; rw [List.mem_singleton] at hv; subst hv; exact hlevel),
      indexMapOK_of_idle (init := []) (indexIdle_rollback hm.readers.2.2 himE)
        (by intro v hv; simp at hv)⟩
  -- the term cells and the dependency flags are `m.inpC`'s
  have hcells : termCell s'.t.scope = termCell m.inpC.t.scope :=
    hTE.cells_eq htP.store.terms.store hmk.phys.core.terms.store.terms.store
  have hlive := rollback_env_live hp hm hcall
  have hdecl : ∀ n, Declared s' n ↔ Declared m.inpC n := by
    intro n
    rw [declared_iff_get hcurS, declared_iff_get hmk.views.current]
    refine ⟨fun ⟨d, hd⟩ => ⟨d, ?_⟩, fun ⟨d, hd⟩ => ⟨d, ?_⟩⟩
    · rw [env_get_rows hmk.live.table n d]
      exact (env_get_rows hlive.2.table n d).mp hd
    · rw [env_get_rows hlive.2.table n d]
      exact (env_get_rows hmk.live.table n d).mp hd
  -- the dependency table is `m.inpC`'s, whose closure is `DepClosed` reduced past recording
  have hcb : ClosedB (Declared m.inpC) (termCell m.inpC.t.scope) m.inpC.dependencies ([] : List U32) := by
    have h := hmk.entry.1.2.2
    simp only [DepClosed, hmk.entry.1.2.1, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have undo := rollback_deps_restores_undo hm hp.depsTail hdr hlp htr
  have hdrop : s'.dependency_undo.val.drop m.cp.dependency_undo.val = [] := by
    rw [(vec_drain_from_spec hdr).2, List.drop_take_self]
  -- past the popped mark's cut the undo log is empty, so the flags are `m.inpC`'s exactly
  have hmemo (j : Nat) : memoFlag m.inpC.dependencies j = memoFlag s'.dependencies j := by
    simpa only [hdrop, List.any_nil, Bool.not_false, Bool.and_true] using undo.2 j
  have hlenN : nm.len.val = s.dependencies.len.val := by
    rw [(rollback_loop_flags m.cp iter.remaining s.dependencies nm hlp).1]
  have hlen' := memo_truncate_len htr
  have htail' : MemoTailClear s'.dependencies := by
    intro j hj
    obtain ⟨hT1, hT2⟩ := memo_truncate_flag htr
    by_cases hlt : m.cp.dependencies.val < nm.len.val
    · have hcut : s'.dependencies.len.val = m.cp.dependencies.val := by
        rw [hlen']
        exact min_eq_right (by omega)
      rw [hT2 hlt j, ite_eq_right (by omega)]
    · have hcut : s'.dependencies.len.val = nm.len.val := by
        rw [hlen']
        exact min_eq_left (by omega)
      rw [hT1 (by omega)]
      apply Bool.eq_false_iff.mpr
      intro h
      rw [(rollback_loop_flags m.cp iter.remaining s.dependencies nm hlp).2 j] at h
      rw [hp.depsTail j (by rw [← hlenN]; omega)] at h
      exact Bool.false_ne_true h.1
  have hdc : DepClosed s' := by
    simp only [DepClosed, hrec, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, htail'⟩
    · intro u x hmarked hcell
      rw [hcells] at hcell
      have hm' : MarkedB m.inpC.dependencies u := by
        unfold MarkedB at hmarked ⊢
        rw [hmemo u.val]; exact hmarked
      rcases hcb.closed u x hm' hcell with hmem | ⟨hdecls, hchildren⟩
      · cases hmem
      · refine Or.inr ⟨fun n hn => (hdecl n).mpr (hdecls n hn), fun c hc => ?_⟩
        have hmem := hchildren c hc
        unfold MarkedB at hmem ⊢
        rw [← hmemo c.val]
        exact hmem
    · intro u hmarked
      have hm' : MarkedB m.inpC.dependencies u := by
        unfold MarkedB at hmarked ⊢
        rw [hmemo u.val]; exact hmarked
      rcases hcb.present u hm' with hmem | ⟨x, hx⟩
      · cases hmem
      · exact Or.inr ⟨x, by rw [hcells]; exact hx⟩
  exact ⟨⟨hT, hrec, hdc⟩, hclique⟩

/-- After `rollback` to the innermost mark `m`, string literals are admitted as at `m`. Route: `MarkOK`'s `literals`
for `m.inpC`; `rollback_fields` gives `s'.string_package = m.cp.string_package` (`MarkOK.stringFlag`); `Spelled`
moves with `rollback_env_agrees` (`nameGet_agree`, `lookupDeclInMap_agree`, the equal name keys); `DepMarked` and
`LiteralAt` read `m.inpC`'s dependency marks and term cells (`rollback_deps_restores_undo`, `rollback_terms_frame`). -/
theorem rollback_literals {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    Layered.Session.LiteralAdmission s' := by
  have mark := hm.mark 0 m rfl
  obtain ⟨-, henv, ⟨iter, memo, drain, replay, truncate⟩, -, -, -, -, -, recording, stringFlag, -⟩ :=
    rollback_fields hcall
  obtain ⟨envAgrees, -, -, keysWF⟩ := rollback_env_agrees hp hm henv
  have keys : arenaCell s'.env.name_keys = arenaCell m.inpC.env.name_keys := by
    funext j
    rw [arenaCell_eq_vals keysWF, arenaCell_eq_vals mark.phys.core.keys.tables.2.1, envAgrees.2.2.2.2.2.2.2]
  have transport (nm : Lean.Name) : Spelled m.inpC.env nm → Spelled s'.env nm := by
    rintro ⟨h, d, lookup, key, row⟩
    exact ⟨h, d, (nameGet_agree envAgrees _).trans lookup, keys.symm ▸ key,
      (lookupDeclInMap_agree envAgrees _).trans row⟩
  refine ⟨?_, ?_⟩
  · intro flag nm mem
    have savedFlag : m.inpC.string_package = true := (stringFlag.trans mark.stringFlag).symm.trans flag
    exact transport nm (mark.literals.cached savedFlag nm mem)
  · obtain ⟨terms, -, arenas, -⟩ := rollback_terms_frame hp hm hcall
    have cells := arenas.cells_eq terms.store.terms.store mark.phys.core.terms.store.terms.store
    have undo := rollback_deps_restores_undo hm hp.depsTail drain replay truncate
    have drop : s'.dependency_undo.val.drop m.cp.dependency_undo.val = [] := by
      rw [(vec_drain_from_spec drain).2, List.drop_take_self]
    have memoEq (j : Nat) : memoFlag m.inpC.dependencies j = memoFlag s'.dependencies j := by
      simpa only [drop, List.any_nil, Bool.not_false, Bool.and_true] using undo.2 j
    intro root nm marked literal
    have markedAtSave : DepMarked m.inpC root := by
      have savedRecording := mark.entry.1.2.1
      simp only [DepMarked, savedRecording, recording, Bool.false_eq_true, ↓reduceIte, MarkedB] at marked ⊢
      exact (memoEq root.val).trans marked
    exact transport nm (mark.literals.memo root nm markedAtSave (cells ▸ literal))

/-- After `rollback`, no dependency recording is on and the environment records no write. Route:
`rollback_fields` gives `recording_deps = false`; `rollback_transaction` does not set `written` (unfold it), so
`s'.env.written = s.env.written = none` by `hc.constant.2`. -/
theorem rollback_constant {s s' : parse.Input} {cp : parse.transaction.Checkpoint} (hc : RepCachesFailed s)
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Ok (), s')) :
    s'.recording_deps = false ∧ s'.env.written = none := by
  have hf := rollback_fields hcall
  have henv := hf.2.1
  have hfc := hf
  obtain ⟨-, -, -, -, -, -, -, -, hrec, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfc
  have hEc := env_rollback_backing henv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hW⟩ := hEc
  exact ⟨hrec, hW.trans hc.constant.2⟩

/-- `rollback` to the innermost mark `m` gives `m.inpC`'s physical half over `m`'s rows, and the
restored input reads `m.inpC`'s cells both ways.

Route: the `RepPhysFailed` fields come from `rollback_env_restores_rows` (rows, keys, environment names),
`rollback_terms_frame` (terms, with `termNamesIn_mono_names` for `s'.env`'s names), `envHandlesIn_mono_terms` from
`MarkOK`'s `envHandles`, `MarkOK`'s `quotValid`, `rollback_backing` and `rollback_depsTail`; `partialShape` and `live`
are `rollback_env_live`. The two `ArenasExtend` follow from the equal arena values (`arenasExtend_of_prefix_wf`). -/
theorem rep_phys_rollback {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    RepPhys s' m.rowsC ∧ ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  have henv := (rollback_fields hcall).2.1
  obtain ⟨hrows, hkeys, henvNames, hvalsN, hvalsK⟩ := rollback_env_restores_rows hp hm henv
  obtain ⟨htP, htN, hEq, hLV⟩ := rollback_terms_frame hp hm hcall
  obtain ⟨hunp, hunl, hfb, hci, keepHints⟩ :=
    rollback_backing hp.unpacked hp.unleased hp.freshBase hp.compactNone hcall
  have hdeps := rollback_depsTail hp.depsTail hcall
  obtain ⟨hps, hlive⟩ := rollback_env_live hp hm hcall
  have hmk := hm.mark 0 m rfl
  have hwS := hp.terms.store.terms.store
  have hwT := htP.store.terms.store
  have hwN := hmk.phys.core.keys.tables.1
  have hwN' := hkeys.tables.1
  have hpreN : NamesPrefix m.inpC.env s'.env :=
    ⟨hvalsN.symm ▸ List.prefix_refl _, hvalsK.symm ▸ List.prefix_refl _⟩
  have hpreN' : NamesPrefix s'.env m.inpC.env :=
    ⟨hvalsN ▸ List.prefix_refl _, hvalsK ▸ List.prefix_refl _⟩
  have hpreT : TermsPrefix m.inpC.t s'.t :=
    TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) hEq hLV
  have hpreT' : TermsPrefix s'.t m.inpC.t :=
    TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) hEq.symm hLV.symm
  have hnames' : TermNamesIn s'.t s'.env.names :=
    termNamesIn_mono_names hwN hwN' htN hpreN
  have hhandles : EnvHandlesIn s'.t m.rowsC :=
    envHandlesIn_mono_terms hmk.phys.core.terms.store.terms.store hwT
      hmk.phys.core.terms.levels.mem htP.levels.mem hmk.phys.core.envHandles hpreT
  have hpF : RepPhysFailed s' m.rowsC :=
    ⟨hrows, hkeys, htP, hnames', henvNames, hhandles, hmk.phys.core.quotValid,
      hunp, hfb, hci, hunl, hdeps, keepHints hp.hintBasesUnpacked⟩
  exact ⟨⟨hpF, hps, hlive⟩, arenasExtend_of_prefix_wf hmk.phys.core hpF hpreT hpreN,
    arenasExtend_of_prefix_wf hpF hmk.phys.core hpreT' hpreN'⟩

/-- `rollback` to the innermost mark `m` restores the caches from `m`'s: the rewound terms read
`m.inpC`'s cells, the environment agrees with `m.inpC`'s, the dependency marks are `m.inpC`'s, the
queue and pooled stores are cleared, and `refresh_context` rebuilds the context.

Route: `RepCaches`' fields are `rollback_cached`, `rollback_packageHolder`, `rollback_baseHolder`; `pool` and
`poolPhys` hold vacuously (`s'.stores.val = []` from `rollback_fields`); `rollback_entry`, `rollback_literals`;
`fingerprints` is `FingerprintsValidFor.empty` on `rollback_fields`' default fingerprints; `rollback_constant`. -/
theorem rep_caches_rollback {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hc : RepCachesFailed s)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    RepCaches s' ⟨m.rowsC, rest⟩ := by
  obtain ⟨-, -, -, hjobs, hstores, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨fp, hfp, rfl⟩, -⟩ :=
    rollback_fields hcall
  have hdc : DeclsClosed s'.t s'.env := by
    have mark := hm.mark 0 m rfl
    obtain ⟨-, henv, -⟩ := rollback_fields hcall
    obtain ⟨envAgrees, -, -, keysWF⟩ := rollback_env_agrees hp hm henv
    obtain ⟨terms, -, arenas, -⟩ := rollback_terms_frame hp hm hcall
    have cells := arenas.cells_eq terms.store.terms.store mark.phys.core.terms.store.terms.store
    have keys : arenaCell s'.env.name_keys = arenaCell m.inpC.env.name_keys := by
      funext j
      rw [arenaCell_eq_vals keysWF, arenaCell_eq_vals mark.phys.core.keys.tables.2.1, envAgrees.2.2.2.2.2.2.2]
    have transport (nm : Lean.Name) : Spelled m.inpC.env nm → Spelled s'.env nm := by
      rintro ⟨h, d, lookup, key, row⟩
      exact ⟨h, d, (nameGet_agree envAgrees _).trans lookup, keys.symm ▸ key,
        (lookupDeclInMap_agree envAgrees _).trans row⟩
    exact declsClosed_of_agree mark.declsClosed cells (lookupDeclInMap_agree envAgrees) transport
      (rep_phys_rollback hp hm hcall).1.partialShape
  have hspSafe : StringPackageOK s' := by
    have mark := hm.mark 0 m rfl
    obtain ⟨-, henv, ⟨iter, memo, drain, replay, truncate⟩, -, -, -, -, -, recording, stringFlag, -, -, hroot, -, -, -, -, viewCall, -, -, -⟩ :=
      rollback_fields hcall
    obtain ⟨envAgrees, -, namesWF, keysWF⟩ := rollback_env_agrees hp hm henv
    refine ⟨fun flag nm hnm => ?_, fun u x marked cell => ?_⟩
    · have savedFlag : m.inpC.string_package = true := (stringFlag.trans mark.stringFlag).symm.trans flag
      obtain ⟨text, h, d, hsp', hcell, hspell0, hdecl, hu, hp', hden⟩ := mark.stringPackageSafe.1 savedFlag nm hnm
      have hnameCells := arenaCell_agree mark.phys.core.keys.tables.1 namesWF envAgrees.2.2.2.2.2.2.1
      have hkeys : arenaCell s'.env.name_keys = arenaCell m.inpC.env.name_keys := by
        funext j
        rw [arenaCell_eq_vals keysWF, arenaCell_eq_vals mark.phys.core.keys.tables.2.1, envAgrees.2.2.2.2.2.2.2]
      have hv' : ViewsIdle s' rest.length :=
        (Layered.Session.ViewsIdle.rollback hm.views mark.viewsMark viewCall).congr rfl hroot
      have hspellEq : parse.views.Input.spelling s' text = parse.views.Input.spelling m.inpC text := by
        unfold parse.views.Input.spelling parse.views.Input.visible_constant parse.views.ModuleViews.visible
          env.Environment.impl.name_map env.Environment.impl.decls
        have hng := nameGet_agree envAgrees text
        unfold nameGet at hng
        simp only [hng, bind_ok]
        congr 1; funext res
        cases res with
        | none => rfl
        | some n =>
          have hl1 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash s'.views.«local» = .ok 0#usize := hv'.localMap.1
          have hl2 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash m.inpC.views.«local» = .ok 0#usize := mark.views.localMap.1
          have hd := lookupDeclInMap_agree envAgrees n
          unfold lookupDeclInMap at hd
          simp only [hl1, hl2, ↓reduceIte, bind_ok, storage.Map.contains_key, alloc.sync.Arc.deref, hd, hv'.current, mark.views.current]
      exact ⟨text, h, d, hsp', by rw [hnameCells]; exact hcell, hspellEq.trans hspell0,
        (lookupDeclInMap_agree envAgrees h).trans hdecl, hu, hp',
        nameKeyDenotes_mono (fun i x hx => by rw [hkeys]; exact hx) hden⟩
    · obtain ⟨terms, -, arenas, -⟩ := rollback_terms_frame hp hm hcall
      have cells := arenas.cells_eq terms.store.terms.store mark.phys.core.terms.store.terms.store
      have undo := rollback_deps_restores_undo hm hp.depsTail drain replay truncate
      have drop : s'.dependency_undo.val.drop m.cp.dependency_undo.val = [] := by
        rw [(vec_drain_from_spec drain).2, List.drop_take_self]
      have memoEq (j : Nat) : memoFlag m.inpC.dependencies j = memoFlag s'.dependencies j := by
        simpa only [drop, List.any_nil, Bool.not_false, Bool.and_true] using undo.2 j
      have markedAtSave : DepMarked m.inpC u := by
        have savedRecording := mark.entry.1.2.1
        simp only [DepMarked, savedRecording, recording, Bool.false_eq_true, ↓reduceIte, MarkedB] at marked ⊢
        exact (memoEq u.val).trans marked
      rw [stringFlag, mark.stringFlag]
      exact mark.stringPackageSafe.2 u x markedAtSave (cells ▸ cell)
  exact ⟨rollback_cached hcall, rollback_packageHolder hcall, rollback_baseHolder hp hm hcall,
    fun st hst => by rw [hstores] at hst; simp at hst,
    fun st hst => by rw [hstores] at hst; simp at hst, rollback_entry hp hm hcall,
    rollback_literals hp hm hcall, hspSafe,
    NatLiteralVisibleOK.of_idle_literals
      (Layered.Session.ViewsIdle.rollback hm.views (hm.mark 0 m rfl).viewsMark (rollback_fields hcall).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).current
      (rollback_literals hp hm hcall),
    hdc, FingerprintsValidFor.empty hfp, rollback_constant hc hcall⟩

/-- `rollback` to the innermost mark `m` gives `m.inpC`'s rows over the entries before its cut.

Route: `RepMarksModel.rollback_rows rfl rfl hm.model`, with `ArenasExtend m.inpC s'` from `rep_phys_rollback` and
`EnvRows s'.env m.rowsC` from `rollback_env_restores_rows` on `rollback_fields`' environment equation. -/
theorem repRows_rollback {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    RepRows s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, rest⟩ := by
  have hext : ArenasExtend m.inpC s' := (rep_phys_rollback hp hm hcall).2.1
  have hEnv : EnvRows s'.env m.rowsC :=
    (rollback_env_restores_rows hp hm (rollback_fields hcall).2.1).1
  exact RepMarksModel.rollback_rows (s' := s') (k := { k with marks := cut :: krest })
    (m := m) (ms := rest) (cut := cut) (cuts := krest) (g := ⟨rows, m :: rest⟩)
    rfl rfl hm.model hext hEnv

/-- `rollback` to the innermost mark `m` pops it: the outer marks stay well-formed over the
restored input, and its journal, index maps and views have one frame fewer.

Route: field by field, as `repMarks_commit` with the rollback steps of `rollback_fields`:
- `mark`, `parents`, `owners`, `constant`: the tail of `hm`'s (`hm.mark (i + 1)`, `hm.parents (i + 1)`,
  `List.nodup_cons`); `constant` also uses `rollback_fields`' `base_verdicts`, `root` and `threads`;
- `views`: `rollback_views_idle` with `hm.views` and `hm.savedIdle`;
- `readers`: `indexIdle_rollback` on each of `hm.readers`;
- `transaction`: `rollback_fields` gives `s'.transaction = m.cp.parent`, which is `hm.parents 0 m rfl`;
- `journaled`, `nameChain`: `env_rollback_journaled` drops `m.e0`; `chain`: drop `m.inpC.t`, then the last element is
  `s'.t`, whose arena values are `m.inpC.t`'s (`rollback_terms_frame`);
- `depUndo`, `outermost`, `depUndoDesc`, `outermostUndo`: `rollback_deps_restores_undo` and the tail of `hm`'s;
- `model`: `RepMarksModel.rollback_marks rfl rfl hm.model`. -/
theorem repMarks_rollback {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    RepMarks s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, rest⟩ ctr := by
  obtain ⟨-, henv, ⟨iter, nm, hdr, hlp, htr⟩, -, -, htx, -, -, -, -, -, hbv, hroot, hthreads,
    himN, himL, himE, hmv, -, -, ⟨pre, post, hrc, hs'⟩⟩ := rollback_fields hcall
  obtain ⟨-, -, hTE, hLV⟩ := rollback_terms_frame hp hm hcall
  obtain ⟨-, -, -, hvalsN, hvalsK⟩ := rollback_env_restores_rows hp hm henv
  have hmk := hm.mark 0 m rfl
  have hcur : m.cp.views.current = none := hm.savedIdle m (List.mem_cons_self ..)
  have hdesc : ∀ m' ∈ rest, m'.cp.dependency_undo.val ≤ m.cp.dependency_undo.val := by
    intro m' hm'
    have := (List.pairwise_cons.mp hm.depUndoDesc).1 _ (List.mem_map_of_mem hm')
    simpa using this
  have hpar : m.cp.parent = rest.head?.map (·.cp.owner) := by
    have := hm.parents 0 m rfl
    rw [this]; cases rest <;> rfl
  have hj : EnvJournaled s.env (rest.reverse.map (·.e0) ++ [m.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm.journaled
  have hTs := hp.keys.tables
  have hlenN : m.cp.names.val = (arenaVals m.e0.names).length := by
    rw [hmk.names, ← hmk.agrees.2.2.2.2.2.2.1, arenaVals_length hmk.phys.core.keys.tables.1]
  have hlenK : m.cp.names.val = (arenaVals m.e0.name_keys).length := by
    rw [hmk.names, hmk.phys.core.keys.tables.2.2.1, ← hmk.agrees.2.2.2.2.2.2.2,
      arenaVals_length hmk.phys.core.keys.tables.2.1]
  have hjour := (env_rollback_journaled hj hTs.1 hTs.2.1 hlenN hlenK henv).1
  have hchain : (rest.reverse.map (·.inpC.t) ++ [m.inpC.t] ++ [s.t]).Pairwise TermsPrefix := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] using hm.chain
  have hnchain : (rest.reverse.map (·.inpC.env) ++ [m.inpC.env] ++ [s.env]).Pairwise NamesPrefix := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] using hm.nameChain
  have hpreT : TermsPrefix m.inpC.t s'.t :=
    TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl m.inpC.t) hTE hLV
  have hpreN : NamesPrefix m.inpC.env s'.env :=
    ⟨hvalsN.symm ▸ List.prefix_refl _, hvalsK.symm ▸ List.prefix_refl _⟩
  refine ⟨fun i m' hi => ?_,
    (rollback_views_idle (s := s) (n := rest.length) (mv' := s'.views) (m := m) hm.views hcur
      hmv).congr rfl hroot,
    ⟨indexIdle_rollback hm.readers.1 himN, indexIdle_rollback hm.readers.2.1 himL,
      indexIdle_rollback hm.readers.2.2 himE⟩,
    htx.trans hpar, fun i m' hi => hm.parents (i + 1) m' hi,
    ⟨(List.nodup_cons.mp hm.owners.1).2, fun m' hm' => hm.owners.2 m' (List.mem_cons_of_mem _ hm')⟩,
    hjour, pairwise_snoc_of_mid hchain (fun a _ h => TermsPrefix.trans h hpreT),
    pairwise_snoc_of_mid hnchain (fun a _ h => NamesPrefix.trans h hpreN),
    fun m' hm' => ?_, fun hnil => ?_, (List.pairwise_cons.mp hm.depUndoDesc).2,
    fun m' hlast => hm.outermostUndo m' (by cases rest with
      | nil => simp at hlast
      | cons a rest' => simpa using hlast),
    fun m' hm' => ?_, RepMarksModel.rollback_marks (g := ⟨rows, m :: rest⟩)
      (k := { k with marks := cut :: krest }) rfl rfl hm.model⟩
  · -- `mark`: the tail of `hm`'s, at the same depth
    have hm' := hm.mark (i + 1) m' hi
    rw [show (m :: rest).length - 1 - (i + 1) = rest.length - 1 - i by
      simp only [List.length_cons]; omega] at hm'
    exact hm'
  · -- `depUndo`: an outer mark's undo point is below `m`'s, so its undo log survives
    obtain ⟨j, hj'⟩ := List.mem_iff_getElem?.mp hm'
    have hmk' := hm.mark (j + 1) m' hj'
    exact depUndoAt_rollback_outer (deps' := s'.dependencies) (undo' := s'.dependency_undo)
      (hm.depUndo m' (List.mem_cons_of_mem _ hm')) (hm.depUndo m (List.mem_cons_self ..))
      (hdesc m' hm') hmk.memoLen hmk.phys.core.depsTail hp.depsTail
      hdr hlp htr
  · -- `outermost`: with no outer marks left, `m` is the last mark and its undo point is `0`
    subst hnil
    have h0 : m.cp.dependency_undo.val = 0 := hm.outermostUndo m (by simp)
    obtain ⟨-, hundo⟩ := vec_drain_from_spec hdr
    rw [hundo, h0]
    simp
  · -- `constant`: `rollback` restores the counters and flags of the mark's input
    obtain ⟨h1, h2, h3⟩ := hm.constant m' (List.mem_cons_of_mem _ hm')
    exact ⟨h1.trans hbv.symm, h2.trans hroot.symm, h3.trans hthreads.symm⟩

/-- `rollback` on an owned innermost checkpoint `m` (from either `Rep` or `RepFailed`) composes
`owns_checkpoint_iff`, `rep_caches_clear_checking_stores`, `terms_freeze_phys_frame`,
`terms_rewind_phys_frame`, `rep_caches_forget_fingerprints`, `rollback_env_restores_rows`,
`indexIdle_rollback`, `rollback_deps_restores_undo`, and `rollback_views_idle` to restore full
unpoisoned `Rep` at `k.entries.take cut` with exact `arenaVals` of `m.inpC`.

Route: `Rep`'s parts are `rep_phys_rollback`, `repRows_rollback`, `repMarks_rollback` and `rep_caches_rollback`;
`RepJobs` from `RepMarksModel.rollback_jobs rfl rfl hm.model` with `rollback_fields`' empty jobs;
`transaction_failed = false` from `rollback_fields`, and the model's `failed` is `false` by construction; the two
`ArenasExtend` from `rep_phys_rollback`. -/
theorem rep_rollback_owned {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr : Nat}
    {cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hc : RepCachesFailed s)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    Rep s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, rest⟩ ctr ∧
    ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  obtain ⟨-, -, -, hjobs, -, -, hfail, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    rollback_fields hcall
  obtain ⟨hphys, hext, hext'⟩ := rep_phys_rollback hp hm hcall
  exact ⟨⟨hfail, rfl, hphys, repRows_rollback hp hm hcall, repMarks_rollback hp hm hcall,
      rep_caches_rollback hp hm hc hcall,
      RepJobs.of_empty hjobs
        (RepMarksModel.rollback_jobs (g := ⟨rows, m :: rest⟩) (k := { k with marks := cut :: krest })
          rfl rfl hm.model hjobs)⟩,
    hext, hext'⟩

/-- `rollback` on a non-owned (stale or wrong-input) checkpoint returns `.Err` and leaves `s`
completely untouched (`s' = s`). -/
theorem rep_rollback_wrong_owner {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint} {err : error_ast.Error error.Diagnostic}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner)
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Err err, s')) :
    s' = s := by
  unfold parse.transaction.Input.rollback at hcall
  obtain ⟨r, hr, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨hiff, -⟩ := owns_checkpoint_iff hm hr
  cases r with
  | Ok u =>
    obtain ⟨m, rest, hmr, ho⟩ := hiff.mp (by cases u; rfl)
    exact absurd ho (hnot m rest hmr)
  | Err e =>
    simp only at hcall
    exact (Prod.mk.inj (Result.ok_injective hcall)).2.symm


/-- Idle view naming calls (`declaration_name` and `display_name`) under `ViewsIdle` leave the
entire `parse.Input` untouched (`s' = s`). -/
theorem rep_view_op_idle {s s' : parse.Input} {n : Nat} {op : Leap.Statement.ViewCallOp} {ret : U32}
    (hv : ViewsIdle s n) (hcall : op.run s = .ok (ret, s')) :
    s' = s :=
  Leap.Statement.ViewCallOp.run_idle hv hcall

private theorem transaction_ready_failed {s : parse.Input} (hfail : s.transaction_failed = true)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.transaction_ready s = .ok r) : ∃ e, r = .Err e := by
  unfold parse.transaction.Input.transaction_ready at h
  rw [hfail] at h
  simp only [↓reduceIte] at h
  obtain ⟨e, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

private theorem flush_failed {s s' : parse.Input} (hfail : s.transaction_failed = true)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush s = .ok (r, s')) : (∃ e, r = .Err e) ∧ s' = s := by
  unfold parse.Input.flush parse.Input.flush_with_order at h
  obtain ⟨r0, hr0, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨e, rfl⟩ := transaction_ready_failed hfail hr0
  have hk' : (Result.ok (core.result.Result.Err _, _) : Result _) = Result.ok (_, _) := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk')
  exact ⟨⟨_, rfl⟩, rfl⟩

/-- `query_loop0` on a failed input refuses without writing: a parameter or expression check refuses
before `flush`, and `flush` refuses on a failed input. -/
private theorem query_loop0_failed {s : parse.Input} {ps : alloc.vec.Vec U32} {q : parse.query.Query}
    {n : Usize} (hfail : s.transaction_failed = true) :
    ∀ (iter : core.slice.iter.Iter U32) (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic))
      (s' : parse.Input),
      parse.query.Input.query_loop0 iter s ps q n = .ok (r, s') → (∃ e, r = .Err e) ∧ s' = s := by
  partial_induct parse.query.Input.query_loop0
  intro rec ih iter r s' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | some param =>
    dsimp only at h
    obtain ⟨rv, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases rv with
    | Ok _ => exact ih _ _ _ h
    | Err e =>
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨⟨_, rfl⟩, rfl⟩
  | none =>
    dsimp only at h
    obtain ⟨s0, hs0, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hA : (∃ p, s0 = Sum.inl p) ∨ (∃ q', s0 = Sum.inr (Sum.inl q')) ∨
        ∃ e, s0 = Sum.inr (Sum.inr (.Err e, s)) := by
      cases q with
      | Whnf e => dsimp only at hs0; exact .inl ⟨_, (Result.ok_injective hs0).symm⟩
      | Infer e => dsimp only at hs0; exact .inl ⟨_, (Result.ok_injective hs0).symm⟩
      | DefEq a b =>
        dsimp only at hs0
        obtain ⟨ra, -, hs0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs0
        cases ra with
        | Err e => dsimp only at hs0; exact .inr (.inr ⟨e, (Result.ok_injective hs0).symm⟩)
        | Ok _ =>
          dsimp only at hs0
          obtain ⟨rb, -, hs0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs0
          cases rb with
          | Err e => dsimp only at hs0; exact .inr (.inr ⟨e, (Result.ok_injective hs0).symm⟩)
          | Ok _ => dsimp only at hs0; exact .inr (.inl ⟨_, (Result.ok_injective hs0).symm⟩)
    have hB : (∃ q', s1 = Sum.inl q') ∨ ∃ e, s1 = Sum.inr (.Err e, s) := by
      rcases hA with ⟨⟨q1, e⟩, rfl⟩ | ⟨q', rfl⟩ | ⟨e, rfl⟩
      · dsimp only at hs1
        obtain ⟨rv, -, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
        cases rv with
        | Ok _ => dsimp only at hs1; exact .inl ⟨_, (Result.ok_injective hs1).symm⟩
        | Err e1 => dsimp only at hs1; exact .inr ⟨e1, (Result.ok_injective hs1).symm⟩
      · dsimp only at hs1; exact .inl ⟨_, (Result.ok_injective hs1).symm⟩
      · dsimp only at hs1; exact .inr ⟨e, (Result.ok_injective hs1).symm⟩
    rcases hB with ⟨q1, rfl⟩ | ⟨e, rfl⟩
    · dsimp only at h
      obtain ⟨⟨rf, sf⟩, hfl, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨e, rfl⟩, rfl⟩ := flush_failed hfail hfl
      simp only [Aeneas.Std.uncurry_apply_pair] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨⟨_, rfl⟩, rfl⟩
    · dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨⟨_, rfl⟩, rfl⟩

private theorem query_failed {s s' : parse.Input} (hfail : s.transaction_failed = true)
    {ps : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (h : parse.query.Input.query' s ps q n = .ok (r, s')) : (∃ e, r = .Err e) ∧ s' = s := by
  unfold parse.query.Input.query' at h
  obtain ⟨iter, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact query_loop0_failed hfail iter r s' h

theorem rep_failed_refuses_mutators {s s' : parse.Input} (hfail : s.transaction_failed = true) :
    (∀ d r, declaration.Input.declare s d = .ok (r, s') → (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ r, parse.Input.flush s = .ok (r, s') → (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ r, parse.transaction.Input.checkpoint s = .ok (r, s') → (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ cp r, parse.transaction.Input.commit_checkpoint s cp = .ok (r, s') →
      (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ ps e n r, parse.query.Input.whnf_under s ps e n = .ok (r, s') →
      (∃ err, r = .Err err) ∧ s' = s) ∧
    (∀ ps e n r, parse.query.Input.infer_under s ps e n = .ok (r, s') →
      (∃ err, r = .Err err) ∧ s' = s) ∧
    (∀ ps a b n r, parse.query.Input.is_def_eq_under s ps a b n = .ok (r, s') →
      (∃ err, r = .Err err) ∧ s' = s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d r h
    unfold declaration.Input.declare at h
    obtain ⟨r0, hr0, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨e, rfl⟩ := transaction_ready_failed hfail hr0
    have hk' : (Result.ok (core.result.Result.Err _, _) : Result _) = Result.ok (_, _) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk')
    exact ⟨⟨_, rfl⟩, rfl⟩
  · intro r h
    exact flush_failed hfail h
  · intro r h
    unfold parse.transaction.Input.checkpoint at h
    obtain ⟨⟨r1, s1⟩, hfl, hk⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨e, rfl⟩, rfl⟩ := flush_failed hfail hfl
    have hk' : (Result.ok (core.result.Result.Err _, _) : Result _) = Result.ok (_, _) := hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk')
    exact ⟨⟨_, rfl⟩, rfl⟩
  · intro cp r h
    unfold parse.transaction.Input.commit_checkpoint at h
    obtain ⟨o, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases o with
    | Err e =>
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨⟨e, rfl⟩, rfl⟩
    | Ok _ =>
      simp only at h
      obtain ⟨cm, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨_, _⟩, vis, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      cases commitVisibility vis
      obtain ⟨sm, hsm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      cases sm with
      | inr p =>
        simp only at h
        cases Result.ok_injective h
        split at hsm
        · obtain ⟨b1, -, hsm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsm
          split at hsm
          · obtain ⟨e, -, hsm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsm
            cases Result.ok_injective hsm
            exact ⟨⟨e, rfl⟩, rfl⟩
          · cases Result.ok_injective hsm
        · cases Result.ok_injective hsm
      | inl _ =>
        simp only at h
        obtain ⟨⟨r1, s1⟩, hfl, hk⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨⟨e, rfl⟩, rfl⟩ := flush_failed hfail hfl
        have hk' : (Result.ok (core.result.Result.Err _, _) : Result _) = Result.ok (_, _) := hk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk')
        exact ⟨⟨_, rfl⟩, rfl⟩
  · intro ps e n r h
    unfold parse.query.Input.whnf_under at h
    obtain ⟨⟨r1, s1⟩, hq, hk⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨e1, rfl⟩, rfl⟩ := query_failed hfail hq
    have hk' : (Result.ok (core.result.Result.Err _, _) : Result _) = Result.ok (_, _) := hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk')
    exact ⟨⟨_, rfl⟩, rfl⟩
  · intro ps e n r h
    unfold parse.query.Input.infer_under at h
    obtain ⟨⟨r1, s1⟩, hq, hk⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨e1, rfl⟩, rfl⟩ := query_failed hfail hq
    have hk' : (Result.ok (core.result.Result.Err _, _) : Result _) = Result.ok (_, _) := hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk')
    exact ⟨⟨_, rfl⟩, rfl⟩
  · intro ps a b n r h
    unfold parse.query.Input.is_def_eq_under at h
    obtain ⟨⟨r1, s1⟩, hq, hk⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨e1, rfl⟩, rfl⟩ := query_failed hfail hq
    have hk' : (Result.ok (core.result.Result.Err _, _) : Result _) = Result.ok (_, _) := hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk')
    exact ⟨⟨_, rfl⟩, rfl⟩

end Layered.Stateful
