module

public import LeapRefinement.Statement.NonVacuous
public import LeapRefinement.Host.Generated.Bodies.L000_6
public import LeapRefinement.Host.Generated.Bodies.L051_0
import all LeapRefinement.Statement.NonVacuous
import all Aeneas.Std.Core.Core
import all Aeneas.Std.Core.Cmp
import all Aeneas.Std.Core.Iter
import all Aeneas.Std.Array.Core
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.EqOrd
import all Aeneas.Std.Scalar.CoreConvertNum
import all Aeneas.Std.Scalar.CheckedOps.Add
import all Aeneas.Std.Scalar.CheckedOps.Mul
import all Aeneas.Std.Alloc.Vec.IntoIter
import all Aeneas.Data.BitVec

/-!
# Concrete M6 body evaluations for the two-process witness (`Layered.Stateful.DagWitnessEval`)

A `module` companion to `Layered.Stateful.DagNonVacuous` with `import all` access to the concrete
initial input `witnessInp0` and `quietEval_newInput` from `LeapRefinement.Statement.NonVacuous`
and Aeneas standard-library internals. Evaluates the four concrete M6 operations on empty module `"M"`
(`index = 0`, zero imports, zero partial axioms, source provenance) over `QuietOrDrawCursorOK`.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.Statement Leap.Host Leap.Host.Generated Leap.Host.Occurrence

noncomputable section

/-- A replayable cursor of immediate quiet sites (`QuietCursorOK`) interleaved with checkpoint
counter draws (`DrawSite = .atomicUpdate`) starting from counter `c0` and ending at `c1`. -/
public inductive QuietOrDrawCursorOK {p : Nat} (tls : ThreadLocal p) :
    UInt64 → Cursor Generated.signature → UInt64 → Prop where
  | nil (c : UInt64) : QuietOrDrawCursorOK tls c List.nil c
  | quiet {c0 c1 : UInt64} {r : ReplyAt Generated.signature} {rs : Cursor Generated.signature}
      (hr : QuietCursorOK tls (List.cons r List.nil))
      (hrest : QuietOrDrawCursorOK tls c0 rs c1) :
      QuietOrDrawCursorOK tls c0 (r :: rs) c1
  | draw {c0 cNext c1 : UInt64} {a : Generated.Arg DrawSite} {ans : Option UInt64} {t : Nat}
      {rs : Cursor Generated.signature}
      (hC : parse.transaction.CHECKPOINTS = .ok a.1)
      (hupd : drawCheckpoint c0 = (ans, cNext))
      (hrest : QuietOrDrawCursorOK tls cNext rs c1) :
      QuietOrDrawCursorOK tls c0 (⟨DrawSite, a, drawReply ans, t⟩ :: rs) c1

/-- Forward body evaluation under `QuietOrDrawCursorOK`, threading the checkpoint counter `c0 → c1`. -/
@[expose] public def QDEval {p : Nat} (tls : ThreadLocal p) (c0 : UInt64) {α : Type}
    (b : Body Generated.signature α) (v : α) (c1 : UInt64) : Prop :=
  ∀ rest, ∃ used, QuietOrDrawCursorOK tls c0 used c1 ∧
    b.eval b.entry (used ++ rest) = .ok (v, rest)

private theorem quietCursorOK_to_qd {p : Nat} {tls : ThreadLocal p} {c0 : UInt64}
    {q : Cursor Generated.signature} (h : QuietCursorOK tls q) :
    QuietOrDrawCursorOK tls c0 q c0 := by
  induction q with
  | nil => exact .nil c0
  | cons r rs ih =>
    refine .quiet ?_ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact h _ List.mem_cons_self

private theorem quietOrDrawCursorOK_append {p : Nat} {tls : ThreadLocal p} {c0 c1 c2 : UInt64}
    {q₁ q₂ : Cursor Generated.signature}
    (h₁ : QuietOrDrawCursorOK tls c0 q₁ c1) (h₂ : QuietOrDrawCursorOK tls c1 q₂ c2) :
    QuietOrDrawCursorOK tls c0 (q₁ ++ q₂) c2 := by
  induction h₁ with
  | nil _ => exact h₂
  | quiet hr _ ih => exact .quiet hr (ih h₂)
  | draw hC hupd _ ih => exact .draw hC hupd (ih h₂)

private theorem QDEval.lift {p : Nat} {tls : ThreadLocal p} {c0 : UInt64} {α : Type}
    {r : Result α} {v : α} (h : r = .ok v) :
    QDEval tls c0 (Body.lift (σ := Generated.signature) r) v c0 := by
  intro rest
  refine ⟨List.nil, .nil c0, ?_⟩
  simp only [List.nil_append, Body.lift_eval, liftCore, h, bind_ok]

private theorem QDEval.of_quiet {p : Nat} {tls : ThreadLocal p} {c0 : UInt64} {α : Type}
    {b : Body Generated.signature α} {v : α} (hq : QuietEval tls b v) :
    QDEval tls c0 b v c0 := by
  intro rest
  obtain ⟨used, hcur, heval⟩ := hq rest
  exact ⟨used, quietCursorOK_to_qd hcur, heval⟩

private theorem QDEval.bind {p : Nat} {tls : ThreadLocal p} {c0 c1 c2 : UInt64} {α β : Type}
    {b : Body Generated.signature α} {g : α → Body Generated.signature β} {a : α} {v : β}
    (hb : QDEval tls c0 b a c1) (hg : QDEval tls c1 (g a) v c2) :
    QDEval tls c0 (b.bind g) v c2 := by
  intro rest
  obtain ⟨u₂, hq₂, he₂⟩ := hg rest
  obtain ⟨u₁, hq₁, he₁⟩ := hb (u₂ ++ rest)
  refine ⟨u₁ ++ u₂, quietOrDrawCursorOK_append hq₁ hq₂, ?_⟩
  rw [List.append_assoc, Body.bind_eval_ok_iff, bindCore, he₁, bind_ok]
  exact he₂

private theorem QDEval.read_draw {p : Nat} {tls : ThreadLocal p} {c0 cNext : UInt64}
    {a : Generated.Arg DrawSite} {ans : Option UInt64}
    (hC : parse.transaction.CHECKPOINTS = .ok a.1)
    (hupd : drawCheckpoint c0 = (ans, cNext)) :
    QDEval tls c0 (Body.read (σ := Generated.signature) DrawSite a) (drawReply ans) cNext := by
  intro rest
  refine ⟨[⟨DrawSite, a, drawReply ans, 0⟩], .draw hC hupd (.nil cNext), ?_⟩
  have := congrFun (Body.read_eval (σ := Generated.signature) DrawSite a)
    ([⟨DrawSite, a, drawReply ans, 0⟩] ++ rest)
  rw [this]; simp [takeReply]

@[expose] public def witnessOneThread : Leap.Statement.NonZeroUsize :=
  core.num.nonzero.NonZero.mkUsize ⟨1#usize, by decide⟩

public theorem strM_fits : ("M" : String).toUTF8.size ≤ Usize.max := by
  have : ("M" : String).toUTF8.size = 1 := by decide
  rw [this]; scalar_tac

@[expose] public def strM : Str :=
  Leap.Statement.stringToStr "M" strM_fits

@[expose] public def witnessToolchainArr : Array U8 32#usize :=
  Array.make 32#usize (List.replicate 32 0#u8) (by decide)

@[expose] public def witnessRawModule : parse.artifact.Module where
  index := 0#u32
  «name» := strM
  toolchain := witnessToolchainArr
  imports := Slice.from List.nil (by simp)
  partial_axioms := Slice.from List.nil (by simp)
  expose_all := true
  expose_private_of := Slice.from List.nil (by simp)

@[expose] public def witnessBytesU8 : List U8 :=
  parse.artifact.wire.MAGIC.val ++
  [2#u8, 0#u8, 0#u8, 0#u8] ++
  List.replicate 32 0#u8 ++
  [0#u8] ++
  [1#u8, 0#u8, 0#u8, 0#u8, 77#u8] ++
  List.replicate 24 0#u8

public theorem witnessBytesU8_fits : witnessBytesU8.length ≤ Usize.max := by
  have : witnessBytesU8.length = 85 := by
    unfold witnessBytesU8 parse.artifact.wire.MAGIC; decide
  rw [this]; scalar_tac

@[expose] public noncomputable def witnessHashArr : Array U8 32#usize :=
  parse.artifact.io.blake3Digest (Slice.from witnessBytesU8 witnessBytesU8_fits)

/-! ### Step 0 (`newInput`) and Step 1 (`nameNativeModule`) -/

private def witnessViews1 : parse.views.ModuleViews :=
  { emptyModuleViews with
    native_modules := singletonMap 0#u32 strM
    native_indices := singletonMap strM 0#u32 }

private def witnessInp1M6 : parse.Input :=
  { witnessInp0 with views := witnessViews1 }

private theorem qdeval_newInput {p : Nat} {tls : ThreadLocal p} :
    QDEval tls 0 (Body.Kernel.parse.Input.new witnessOneThread) witnessInp0 0 :=
  QDEval.of_quiet quietEval_newInput

private theorem qdeval_nameNativeModule {p : Nat} {tls : ThreadLocal p} :
    QDEval tls 0 (Body.Kernel.parse.views.Input.name_native_module witnessInp0 0#u32 strM)
      (.Ok (), witnessInp1M6) 0 := by
  unfold Body.Kernel.parse.views.Input.name_native_module
  apply QDEval.bind (QDEval.lift (v := .Ok ()) (by
    simp [parse.transaction.Input.transaction_ready, witnessInp0]))
  simp only [witnessInp0, core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceDIte]
  apply QDEval.bind (QDEval.lift (v := false) (by
    simp [core.str.Str.is_empty, strM, Leap.Statement.stringToStr]; decide))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- contains_key modules 0#u32 = false
  apply QDEval.bind (a := false)
  · unfold Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Generated.Bodies.L000_6
    apply QDEval.bind (a := none)
    · unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_6
      apply QDEval.bind (QDEval.lift (v := none) (by
        simp [emptyModuleViews, emptyMap, emptyHashMap,
          std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty,
          KernelModel.FiniteMap.search]))
      simp only [emptyModuleViews, emptyMap, core.option.Option.is_none, Option.isNone, ↓reduceDIte]
      exact QDEval.lift rfl
    · exact QDEval.lift rfl
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- contains_key native_modules 0#u32 = false
  apply QDEval.bind (a := false)
  · unfold Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Generated.Bodies.L000_6
    apply QDEval.bind (a := none)
    · unfold Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Generated.Bodies.L000_6
      apply QDEval.bind (QDEval.lift (v := none) (by
        simp [emptyModuleViews, emptyMap, emptyHashMap,
          std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty,
          KernelModel.FiniteMap.search]))
      simp only [emptyModuleViews, emptyMap, core.option.Option.is_none, Option.isNone, ↓reduceDIte]
      exact QDEval.lift rfl
    · exact QDEval.lift rfl
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- contains_key native_indices "M" = false
  apply QDEval.bind (a := false)
  · unfold Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Generated.Bodies.L000_6
    apply QDEval.bind (a := none)
    · unfold Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Generated.Bodies.L000_6
      apply QDEval.bind (QDEval.lift (v := none) (by
        simp [emptyModuleViews, emptyMap, emptyHashMap,
          std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty,
          KernelModel.FiniteMap.search]))
      simp only [emptyModuleViews, emptyMap, core.option.Option.is_none, Option.isNone, ↓reduceDIte]
      exact QDEval.lift rfl
    · exact QDEval.lift rfl
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- ArcStr.from + clone
  apply QDEval.bind (QDEval.lift (v := strM) rfl)
  apply QDEval.bind (QDEval.lift (v := strM) rfl)
  -- insert native_modules 0#u32 "M"
  apply QDEval.bind (a := singletonMap 0#u32 strM)
  · unfold Body.Kernel.storage.Map.insert.i98388396.LeapRefinement.Host.Generated.Bodies.L000_6
    apply QDEval.bind (QDEval.lift (v := Sum.inr (singletonMap 0#u32 strM)) (by
      simp only [emptyModuleViews, emptyMap, core.option.Option.is_none, Option.isNone, ↓reduceIte,
        std.collections.hash.map.HashMap.insert, emptyHashMap, KernelModel.FiniteMap.empty,
        KernelModel.FiniteMap.search, bind_ok]
      rw [withContents_eq _ _ (by
        simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac)]
      simp only [bind_ok]; rfl))
    exact QDEval.lift rfl
  -- insert native_indices "M" 0#u32
  apply QDEval.bind (a := singletonMap strM 0#u32)
  · unfold Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Generated.Bodies.L000_6
    apply QDEval.bind (QDEval.lift (v := Sum.inr (singletonMap strM 0#u32)) (by
      simp only [emptyModuleViews, emptyMap, core.option.Option.is_none, Option.isNone, ↓reduceIte,
        std.collections.hash.map.HashMap.insert, emptyHashMap, KernelModel.FiniteMap.empty,
        KernelModel.FiniteMap.search, bind_ok]
      rw [withContents_eq _ _ (by
        simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac)]
      simp only [bind_ok]; rfl))
    exact QDEval.lift rfl
  exact QDEval.lift rfl

/-! ### Step 2a: Shared helpers (`resolve_imports`, `flush`, `next_checkpoint`, `freeze`, `begin_transaction`) -/

private def emptyResolvedImports : parse.artifact.ResolvedImports where
  modules := alloc.vec.Vec.with_capacity (alloc.sync.Arc parse.artifact.Installed) 0#usize
  direct := alloc.vec.Vec.with_capacity U32 0#usize

private theorem quietEval_resolveImports_empty {p : Nat} {tls : ThreadLocal p} (inp : parse.Input) :
    QuietEval tls (Body.Kernel.parse.artifact.Module.resolve_imports witnessRawModule inp)
      (.Ok emptyResolvedImports) := by
  unfold Body.Kernel.parse.artifact.Module.resolve_imports
    Body.Kernel.parse.artifact.ResolvedImports.new
    Body.Kernel.parse.artifact.ResolvedImports.new_loop
  apply QuietEval.ofMutual
  dsimp only [witnessRawModule]
  have hlen : (Slice.from ([] : List parse.artifact.manifest.Import) (by simp)).len = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len]
  have hnotlt : ¬ ((0#usize : Usize) < (Slice.from ([] : List parse.artifact.manifest.Import) (by simp)).len) := by
    rw [hlen]; decide
  rw [dite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
  exact MQuietEval.lift (by simp [emptyResolvedImports, hlen])

private theorem quietEval_flush_empty {p : Nat} {tls : ThreadLocal p} (inp : parse.Input)
    (htf : inp.transaction_failed = false)
    (hjobs : inp.jobs = alloc.vec.Vec.new parse.Job)
    (hclique : inp.clique = none) :
    QuietEval tls (Body.Kernel.parse.Input.flush inp) (.Ok (), inp) := by
  unfold Body.Kernel.parse.Input.flush Body.Kernel.parse.Input.flush_with_order
  apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
    simp [parse.transaction.Input.transaction_ready, htf]))
  apply QuietEval.bind (QuietEval.lift parse_store_base_bytes_ok)
  apply QuietEval.bind (QuietEval.lift parse_store_bytes_ok)
  apply QuietEval.bind (a := (.Ok (), inp))
  · unfold Body.Kernel.parse.Input.check_queued_with_order
    apply QuietEval.bind (QuietEval.lift (v := true) (by
      rw [hjobs]; exact vec_is_empty_of_nil _ (vec_new_val _)))
    simp only [↓reduceDIte]
    exact QuietEval.lift rfl
  · apply QuietEval.bind (a := .Ok ())
    · unfold Body.Kernel.core.result.Result.and_then.i3263203804.LeapRefinement.Host.Generated.Bodies.L047_0
      apply QuietEval.bind (a := (.Ok (), false))
      · dsimp only
        unfold Body.Kernel.parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
        apply QuietEval.bind (a := (core.result.Result.Ok () : core.result.Result Unit (error_ast.Error error.Diagnostic)))
        · unfold Body.Kernel.parse.Input.clique_complete
          rw [hclique]
          exact QuietEval.lift rfl
        · exact QuietEval.lift rfl
      · exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [parse.transaction.Input.transaction_result, core.result.Result.is_err])

private theorem qdeval_nextCheckpoint {p : Nat} {tls : ThreadLocal p}
    (counter : core.sync.atomic.Atomic U64 (core.sync.atomic.private.Align8 U64))
    (hC : parse.transaction.CHECKPOINTS = .ok counter)
    (c0 : UInt64) (hc0 : c0.toNat + 1 < 2 ^ 64) :
    QDEval tls c0 (Body.Kernel.parse.transaction.next_checkpoint counter)
      (some (UScalar.ofNatCore (c0.toNat + 1) (by scalar_tac)))
      (c0 + 1) := by
  unfold Body.Kernel.parse.transaction.next_checkpoint
  have hupd : drawCheckpoint c0 = (some (c0 + 1), c0 + 1) := by
    unfold drawCheckpoint
    have hne : c0.toNat ≠ 18446744073709551615 := by omega
    simp [hne]
  apply QDEval.bind (QDEval.read_draw (a := (counter, .Relaxed, .Relaxed, ())) hC hupd)
  apply QDEval.lift
  simp only [drawReply, core.result.Result.ok, core.option.Option.map,
    parse.transaction.next_checkpoint.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once,
    bind_ok, bind_tc_ok]
  congr 1; congr 1
  apply uscalar_eq_of_val
  have hsub : c0 + 1 - 1 = c0 := by bv_decide
  rw [hsub]
  have h1 : (U64.wrapping_add (UScalar.mk (UInt64.toBitVec c0)) 1#u64).val =
      (c0.toNat + 1) % 2 ^ 64 := by
    change (c0.toBitVec + BitVec.ofNat 64 1).toNat = _
    rw [BitVec.toNat_add]; rfl
  rw [h1, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hc0]

private theorem quietEval_emptyStorage_freeze {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.scope_backend.Storage.freeze emptyStorage) (true, emptyStorage) := by
  unfold Body.Kernel.scope_backend.Storage.freeze
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold scope_backend.Storage.leased verified_arena.Arena.leased emptyStorage emptyArena
    simp [bind_ok]))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold verified_interner.Interner.leased emptyStorage emptyTermHints emptyInterner; rfl))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold verified_interner.Interner.leased emptyStorage emptyTermHints emptyInterner; rfl))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (a := emptyStorage)
  · unfold Body.Kernel.scope_backend.Storage.flush_free_tail
    apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.free_tail (vec_new_val _)))
    simp only [↓reduceDIte]; exact QuietEval.lift rfl
  · apply QuietEval.bind (a := (true, emptyStorage.packed))
    · unfold Body.Kernel.verified_arena.Arena.freeze.i3142323339.LeapRefinement.Host.Generated.Bodies.L002_6
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.packed.tail (vec_new_val _)))
      simp only [↓reduceDIte]; exact QuietEval.lift rfl
    · apply QuietEval.bind (a := (emptyStorage.extra, emptyStorage.level_args, emptyStorage.wide_masks,
        emptyStorage.nats, emptyStorage.strs, emptyStorage.free_bounds, emptyStorage.hints, true))
      · simp only [↓reduceDIte]
        apply QuietEval.bind (a := (true, emptyStorage.extra))
        · unfold Body.Kernel.verified_arena.Arena.freeze.i1212831201.LeapRefinement.Host.Generated.Bodies.L000_8
          apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.extra.tail (vec_new_val _)))
          simp only [↓reduceDIte]; exact QuietEval.lift rfl
        · simp only [↓reduceDIte]
          apply QuietEval.bind (a := (true, emptyStorage.level_args))
          · unfold Body.Kernel.verified_arena.Arena.freeze.i82244405.LeapRefinement.Host.Generated.Bodies.L002_6
            apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.level_args.tail (vec_new_val _)))
            simp only [↓reduceDIte]; exact QuietEval.lift rfl
          · simp only [↓reduceDIte]
            apply QuietEval.bind (a := (true, emptyStorage.wide_masks))
            · unfold Body.Kernel.verified_arena.Arena.freeze.i3878722405.LeapRefinement.Host.Generated.Bodies.L002_6
              apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.wide_masks.tail (vec_new_val _)))
              simp only [↓reduceDIte]; exact QuietEval.lift rfl
            · simp only [↓reduceDIte]
              apply QuietEval.bind (a := (true, emptyStorage.nats))
              · unfold Body.Kernel.verified_arena.Arena.freeze.i3901739823.LeapRefinement.Host.Generated.Bodies.L002_6
                apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.nats.tail (vec_new_val _)))
                simp only [↓reduceDIte]; exact QuietEval.lift rfl
              · simp only [↓reduceDIte]
                apply QuietEval.bind (a := (true, emptyStorage.strs))
                · unfold Body.Kernel.verified_arena.Arena.freeze.i303975177.LeapRefinement.Host.Generated.Bodies.L002_6
                  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.strs.tail (vec_new_val _)))
                  simp only [↓reduceDIte]; exact QuietEval.lift rfl
                · simp only [↓reduceDIte]
                  apply QuietEval.bind (a := (true, emptyStorage.free_bounds))
                  · unfold Body.Kernel.verified_arena.Arena.freeze.i1212831201.LeapRefinement.Host.Generated.Bodies.L000_8
                    apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil emptyStorage.free_bounds.tail (vec_new_val _)))
                    simp only [↓reduceDIte]; exact QuietEval.lift rfl
                  · simp only [↓reduceDIte]
                    apply QuietEval.bind (a := (true, emptyStorage.hints.heads))
                    · unfold Body.Kernel.verified_interner.Interner.freeze.i1696678116.LeapRefinement.Host.Generated.Bodies.L002_6
                      apply QuietEval.bind (QuietEval.lift (v := true) (by
                        unfold emptyStorage emptyTermHints emptyInterner emptyHashMap std.collections.hash.map.HashMap.is_empty
                        rfl))
                      simp only [↓reduceDIte]; exact QuietEval.lift rfl
                    · simp only [↓reduceDIte]
                      apply QuietEval.bind (a := (true, emptyStorage.hints.previous))
                      · unfold Body.Kernel.verified_interner.Interner.freeze.i1696678116.LeapRefinement.Host.Generated.Bodies.L002_6
                        apply QuietEval.bind (QuietEval.lift (v := true) (by
                          unfold emptyStorage emptyTermHints emptyInterner emptyHashMap std.collections.hash.map.HashMap.is_empty
                          rfl))
                        simp only [↓reduceDIte]; exact QuietEval.lift rfl
                      · exact QuietEval.lift rfl
      · exact QuietEval.lift rfl

private def frozenUniversesInit : term.Universes :=
  { levels :=
      { base := { values := initUnivArena.tail, len := 1#usize, flat := none },
        tail := alloc.vec.Vec.new level_ast.Univ, «private» := false, leases := 0#usize },
    map := initUnivInterner }

private def frozenTermsInit : term.Terms :=
  { initTerms with u := frozenUniversesInit }

private theorem quietEval_terms_freeze_init {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Terms.freeze initTerms) frozenTermsInit := by
  unfold Body.Kernel.term.Terms.freeze
  apply QuietEval.bind quietEval_emptyStorage_freeze
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := frozenUniversesInit)
  · unfold Body.Kernel.term.Universes.freeze
    apply QuietEval.bind (quietEval_arena_freeze_level _ (x := .Zero) (xs := []) rfl 1#usize (by decide))
    apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
    apply QuietEval.bind (a := (true, initUnivInterner))
    · unfold Body.Kernel.verified_interner.Interner.freeze.i1455831908.LeapRefinement.Host.Generated.Bodies.L000_12
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold initTerms initUniverses initUnivInterner emptyHashMap std.collections.hash.map.HashMap.is_empty
        rfl))
      simp only [↓reduceDIte]; exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [massert, bind_ok]; rfl)
  · exact QuietEval.lift rfl

private theorem quietEval_terms_freeze_frozen {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Terms.freeze frozenTermsInit) frozenTermsInit := by
  unfold Body.Kernel.term.Terms.freeze
  apply QuietEval.bind quietEval_emptyStorage_freeze
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := frozenUniversesInit)
  · unfold Body.Kernel.term.Universes.freeze
    apply QuietEval.bind (a := (true, frozenUniversesInit.levels))
    · unfold Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Generated.Bodies.L000_12
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil frozenUniversesInit.levels.tail (vec_new_val _)))
      simp only [↓reduceDIte]; exact QuietEval.lift rfl
    · apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
      apply QuietEval.bind (a := (true, initUnivInterner))
      · unfold Body.Kernel.verified_interner.Interner.freeze.i1455831908.LeapRefinement.Host.Generated.Bodies.L000_12
        apply QuietEval.bind (QuietEval.lift (v := true) (by
          unfold frozenTermsInit frozenUniversesInit initUnivInterner emptyHashMap std.collections.hash.map.HashMap.is_empty
          rfl))
        simp only [↓reduceDIte]; exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [massert, bind_ok]; rfl)
  · exact QuietEval.lift rfl

/-! ### Step 2b: Environment transactions and double-checkpoint (`checkpoint_1`, `checkpoint_2`) -/

private theorem quietEval_arena_freeze_name_L0 {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec (alloc.sync.Arc Str)) {x : alloc.sync.Arc Str} {xs : List (alloc.sync.Arc Str)}
    (hne : tail.val = x :: xs) (n : Usize) (hlen : tail.val.length = n.val) :
    let a : verified_arena.Arena (alloc.sync.Arc Str) :=
      { base := emptyBase (alloc.sync.Arc Str), tail := tail, «private» := false, leases := 0#usize }
    let a' : verified_arena.Arena (alloc.sync.Arc Str) :=
      { base := { values := tail, len := n, flat := none },
        tail := alloc.vec.Vec.new (alloc.sync.Arc Str), «private» := false, leases := 0#usize }
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Generated.Bodies.L000_0 a)
      (true, a') := by
  intro a a'
  have hadd : Usize.wrapping_add 0#usize (alloc.vec.Vec.len tail) = n := by
    rw [vec_len_eq tail n hlen]
    exact usize_wrapping_add_eq (a := 0#usize) (b := n) (c := n) (by scalar_tac)
  unfold Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_cons tail hne))
  dsimp only [a]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by scalar_tac)]
  apply QuietEval.bind (a := (emptyBase (alloc.sync.Arc Str), fun b => b))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i2684689018.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .nameBase (emptyBase (alloc.sync.Arc Str)))
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  · apply QuietEval.bind (a := ({ values := tail, len := n, flat := none }, alloc.vec.Vec.new (alloc.sync.Arc Str)))
    · unfold Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Generated.Bodies.L000_0
      apply QuietEval.bind (QuietEval.lift (v := n) (by simp [emptyBase, lift, hadd]))
      apply QuietEval.bind (QuietEval.lift (v := (alloc.vec.Vec.new (alloc.sync.Arc Str), fun v => (v, none))) (by
        unfold emptyBase; rfl))
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil _ (vec_new_val _)))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.read (.vecCapacity .name) tail n
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_of_eq hlen))
      apply QuietEval.bind (QuietEval.read (.vecCapacity .name) (alloc.vec.Vec.new (alloc.sync.Arc Str)) 0#usize
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp))
      apply QuietEval.lift
      have hge : n ≥ 0#usize := by scalar_tac
      simp [hge, core.mem.swap]
    · exact QuietEval.lift rfl

private theorem quietEval_arena_freeze_nameKey_L0 {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec env.NameKey) {x : env.NameKey} {xs : List env.NameKey}
    (hne : tail.val = x :: xs) (n : Usize) (hlen : tail.val.length = n.val) :
    let a : verified_arena.Arena env.NameKey :=
      { base := emptyBase env.NameKey, tail := tail, «private» := false, leases := 0#usize }
    let a' : verified_arena.Arena env.NameKey :=
      { base := { values := tail, len := n, flat := none },
        tail := alloc.vec.Vec.new env.NameKey, «private» := false, leases := 0#usize }
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Generated.Bodies.L000_0 a)
      (true, a') := by
  intro a a'
  have hadd : Usize.wrapping_add 0#usize (alloc.vec.Vec.len tail) = n := by
    rw [vec_len_eq tail n hlen]
    exact usize_wrapping_add_eq (a := 0#usize) (b := n) (c := n) (by scalar_tac)
  unfold Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_cons tail hne))
  dsimp only [a]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by scalar_tac)]
  apply QuietEval.bind (a := (emptyBase env.NameKey, fun b => b))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i1753519259.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .nameKeyBase (emptyBase env.NameKey))
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  · apply QuietEval.bind (a := ({ values := tail, len := n, flat := none }, alloc.vec.Vec.new env.NameKey))
    · unfold Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Generated.Bodies.L000_0
      apply QuietEval.bind (QuietEval.lift (v := n) (by simp [emptyBase, lift, hadd]))
      apply QuietEval.bind (QuietEval.lift (v := (alloc.vec.Vec.new env.NameKey, fun v => (v, none))) (by
        unfold emptyBase; rfl))
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil _ (vec_new_val _)))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.read (.vecCapacity .nameKey) tail n
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_of_eq hlen))
      apply QuietEval.bind (QuietEval.read (.vecCapacity .nameKey) (alloc.vec.Vec.new env.NameKey) 0#usize
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp))
      apply QuietEval.lift
      have hge : n ≥ 0#usize := by scalar_tac
      simp [hge, core.mem.swap]
    · exact QuietEval.lift rfl

private def mapBegin1 {K V : Type} (m : storage.Map K V) : storage.Map K V :=
  { m with undo := some { len := m.len, entries := alloc.vec.Vec.new (K × Option V × Bool),
                          checkpoints := alloc.vec.Vec.new (Usize × Usize) } }

private def mapBegin2 {K V : Type} (m : storage.Map K V) : storage.Map K V :=
  { m with undo := some { len := m.len, entries := alloc.vec.Vec.new (K × Option V × Bool),
                          checkpoints := alloc.vec.Vec.from [(m.len, 0#usize)] (by simp; scalar_tac) } }

private theorem storageMap_begin_1 {K V : Type} (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : storage.StableHash K) (m : storage.Map K V) (hu : m.undo = none) :
    storage.Map.begin hH hE hS m = .ok (mapBegin1 m) := by
  unfold storage.Map.begin; rw [hu]; rfl

private theorem storageMap_begin_2 {K V : Type} (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : storage.StableHash K) (m : storage.Map K V) :
    storage.Map.begin hH hE hS (mapBegin1 m) = .ok (mapBegin2 m) := by
  unfold storage.Map.begin mapBegin1 mapBegin2
  dsimp only
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.push, vec_new_val, List.length_nil]
  rw [dite_eq_left_of_eq_true (eq_true (by simp; right; scalar_tac))]
  simp only [bind_ok, List.concat_nil]
  rfl

private theorem mapLedger_held_empty (lbl : U64) :
    env.MapLedger.held { label := lbl, holders := alloc.vec.Vec.new (U64 × Usize) } = .ok false := by
  unfold env.MapLedger.held env.MapLedger.entry
  rw [env.MapLedger.entry_loop.eq_def]
  simp [alloc.vec.Vec.len, bind_ok]

private def frozenNamesInit : verified_arena.Arena (alloc.sync.Arc Str) :=
  { base := { values := initEnv.names.tail, len := 1#usize, flat := none },
    tail := alloc.vec.Vec.new (alloc.sync.Arc Str), «private» := false, leases := 0#usize }

private theorem arena_len_frozenNamesInit :
    verified_arena.Arena.len frozenNamesInit = .ok 1#usize := by
  unfold verified_arena.Arena.len frozenNamesInit storage.Base.impl.len
  simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, vec_new_val, List.length_nil, bind_ok]
  exact congrArg Result.ok (usize_wrapping_add_eq (a := 1#usize) (b := 0#usize) (c := 1#usize) (by scalar_tac))

private def frozenNameKeysInit : verified_arena.Arena env.NameKey :=
  { base := { values := initEnv.name_keys.tail, len := 1#usize, flat := none },
    tail := alloc.vec.Vec.new env.NameKey, «private» := false, leases := 0#usize }

private def envTx1 : env.Environment :=
  { initEnv with
    decls := mapBegin1 initEnv.decls,
    names := frozenNamesInit,
    name_map := mapBegin1 initEnv.name_map,
    name_keys := frozenNameKeysInit,
    name_intern := mapBegin1 initEnv.name_intern }

private def envTx2 : env.Environment :=
  { envTx1 with
    decls := mapBegin2 initEnv.decls,
    name_map := mapBegin2 initEnv.name_map,
    name_intern := mapBegin2 initEnv.name_intern }

private theorem quietEval_env_begin_tx_1 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.env.Environment.begin_transaction initEnv) (.Ok 1#usize, envTx1) := by
  unfold Body.Kernel.env.Environment.begin_transaction
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [initEnv, massert]))
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold env.Environment.decls_held
    simp only [initEnv, emptyMapLedger, mapLedger_held_empty, bind_ok]; rfl))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    exact mapLedger_held_empty 1#u64))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (quietEval_arena_freeze_name_L0 _ (x := emptyStr) (xs := []) rfl 1#usize (by decide))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (quietEval_arena_freeze_nameKey_L0 _ (x := .Root) (xs := []) rfl 1#usize (by decide))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := (initEnv.decls, fun m => m))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i3527484391.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .declMap initEnv.decls)
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  · apply QuietEval.bind (QuietEval.lift (storageMap_begin_1 _ _ _ initEnv.decls rfl))
    apply QuietEval.bind (a := (initEnv.name_map, fun m => m))
    · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i4162048881.LeapRefinement.Host.Generated.Bodies.L000_0
      apply QuietEval.bind (QuietEval.read_exclusive .nameMap initEnv.name_map)
      exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
    · exact QuietEval.lift (by
        change (do
          let m3 ← storage.Map.begin _ _ _ initEnv.name_map
          let m4 ← storage.Map.begin _ _ _ initEnv.name_intern
          let i ← verified_arena.Arena.len frozenNamesInit
          Result.ok (core.result.Result.Ok i,
            { initEnv with decls := mapBegin1 initEnv.decls, names := frozenNamesInit, name_map := m3, name_keys := frozenNameKeysInit, name_intern := m4 })) = _
        rw [storageMap_begin_1 _ _ _ initEnv.name_map rfl, bind_tc_ok,
          storageMap_begin_1 _ _ _ initEnv.name_intern rfl, bind_tc_ok,
          arena_len_frozenNamesInit, bind_tc_ok]; rfl)

private theorem quietEval_env_begin_tx_2 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.env.Environment.begin_transaction envTx1) (.Ok 1#usize, envTx2) := by
  unfold Body.Kernel.env.Environment.begin_transaction
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [envTx1, initEnv, massert]))
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold env.Environment.decls_held
    simp only [envTx1, initEnv, emptyMapLedger, mapLedger_held_empty, bind_ok]; rfl))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    exact mapLedger_held_empty 1#u64))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (a := (true, frozenNamesInit))
  · unfold Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil frozenNamesInit.tail (vec_new_val _)))
    simp only [↓reduceDIte]; exact QuietEval.lift rfl
  · apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
    apply QuietEval.bind (a := (true, frozenNameKeysInit))
    · unfold Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Generated.Bodies.L000_0
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil frozenNameKeysInit.tail (vec_new_val _)))
      simp only [↓reduceDIte]; exact QuietEval.lift rfl
    · apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
      apply QuietEval.bind (a := (envTx1.decls, fun m => m))
      · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i3527484391.LeapRefinement.Host.Generated.Bodies.L000_0
        apply QuietEval.bind (QuietEval.read_exclusive .declMap envTx1.decls)
        exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
      · apply QuietEval.bind (QuietEval.lift (storageMap_begin_2 _ _ _ initEnv.decls))
        apply QuietEval.bind (a := (envTx1.name_map, fun m => m))
        · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i4162048881.LeapRefinement.Host.Generated.Bodies.L000_0
          apply QuietEval.bind (QuietEval.read_exclusive .nameMap envTx1.name_map)
          exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
        · exact QuietEval.lift (by
            change (do
              let m3 ← storage.Map.begin _ _ _ (mapBegin1 initEnv.name_map)
              let m4 ← storage.Map.begin _ _ _ (mapBegin1 initEnv.name_intern)
              let i ← verified_arena.Arena.len frozenNamesInit
              Result.ok (core.result.Result.Ok i,
                { envTx1 with decls := mapBegin2 initEnv.decls, name_map := m3, name_intern := m4 })) = _
            rw [storageMap_begin_2 _ _ _ initEnv.name_map, bind_tc_ok,
              storageMap_begin_2 _ _ _ initEnv.name_intern, bind_tc_ok,
              arena_len_frozenNamesInit, bind_tc_ok]; rfl)

private def indexMapBegin1 (m : parse.IndexMap) : parse.IndexMap :=
  { m with undo := some { dense := m.identity,
                          replacements := alloc.vec.Vec.new (Usize × U32),
                          sparse := alloc.vec.Vec.new (ingest.Index × Option U32),
                          checkpoints := alloc.vec.Vec.new (Usize × Usize × Usize) } }

private def indexMapBegin2 (m : parse.IndexMap) : parse.IndexMap :=
  { m with undo := some { dense := m.identity,
                          replacements := alloc.vec.Vec.new (Usize × U32),
                          sparse := alloc.vec.Vec.new (ingest.Index × Option U32),
                          checkpoints := alloc.vec.Vec.from [(m.identity, 0#usize, 0#usize)] (by simp; scalar_tac) } }

private theorem indexMap_len_empty_dense (m : parse.IndexMap) (hd : m.dense = alloc.vec.Vec.new U32) :
    parse.IndexMap.len m = .ok m.identity := by
  unfold parse.IndexMap.len
  rw [hd]
  simp only [alloc.vec.Vec.len, vec_new_val, List.length_nil]
  exact congrArg Result.ok (usize_wrapping_add_eq (a := m.identity) (b := 0#usize) (c := m.identity) (by scalar_tac))

private theorem indexMap_begin_1 (m : parse.IndexMap) (hd : m.dense = alloc.vec.Vec.new U32) (hu : m.undo = none) :
    parse.IndexMap.begin m = .ok (indexMapBegin1 m) := by
  unfold parse.IndexMap.begin indexMapBegin1
  rw [indexMap_len_empty_dense m hd, bind_ok, hu]
  unfold parse.IndexUndo.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]

private theorem indexMap_begin_2 (m : parse.IndexMap) (hd : m.dense = alloc.vec.Vec.new U32) :
    parse.IndexMap.begin (indexMapBegin1 m) = .ok (indexMapBegin2 m) := by
  unfold parse.IndexMap.begin indexMapBegin1 indexMapBegin2
  have hlen : parse.IndexMap.len (indexMapBegin1 m) = .ok m.identity :=
    indexMap_len_empty_dense (indexMapBegin1 m) hd
  unfold indexMapBegin1 at hlen
  rw [hlen, bind_ok]
  dsimp only
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.push, vec_new_val, List.length_nil]
  rw [dite_eq_left_of_eq_true (eq_true (by simp; right; scalar_tac))]
  simp only [bind_ok, List.concat_nil]; rfl

private def ownerMapBegin1 (om : storage.packed.OwnerMap) : storage.packed.OwnerMap :=
  { om with undo := some { entries := alloc.vec.Vec.new (U32 × Option (U32 × U32)),
                           checkpoints := alloc.vec.Vec.from [(0#usize, om.len)] (by simp; scalar_tac) } }

private def ownerMapBegin2 (om : storage.packed.OwnerMap) : storage.packed.OwnerMap :=
  { om with undo := some { entries := alloc.vec.Vec.new (U32 × Option (U32 × U32)),
                           checkpoints := alloc.vec.Vec.from [(0#usize, om.len), (0#usize, om.len)] (by simp; scalar_tac) } }

private theorem ownerMap_begin_1 (om : storage.packed.OwnerMap) (hu : om.undo = none) :
    storage.packed.OwnerMap.begin om = .ok (ownerMapBegin1 om) := by
  unfold storage.packed.OwnerMap.begin ownerMapBegin1
  rw [hu]
  unfold core.option.Option.get_or_insert_with core.option.Option.unwrap_or_else
  dsimp only
  unfold storage.packed.OwnerMap.begin.closure.Insts.CoreOpsFunctionFnOnceTupleOwnerUndo.call_once
  simp only [bind_ok]
  change (do
    let v ← (alloc.vec.Vec.new (Usize × Usize)).push ((alloc.vec.Vec.new (U32 × Option (U32 × U32))).len, om.len)
    Result.ok { om with undo := some { entries := alloc.vec.Vec.new (U32 × Option (U32 × U32)), checkpoints := v } }) = _
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.push, vec_new_val, List.length_nil]
  rw [dite_eq_left_of_eq_true (eq_true (by simp; right; scalar_tac))]
  simp only [bind_tc_ok, List.concat_nil]; rfl

private theorem ownerMap_begin_2 (om : storage.packed.OwnerMap) :
    storage.packed.OwnerMap.begin (ownerMapBegin1 om) = .ok (ownerMapBegin2 om) := by
  unfold storage.packed.OwnerMap.begin ownerMapBegin1 ownerMapBegin2
  unfold core.option.Option.get_or_insert_with core.option.Option.unwrap_or_else
  simp only [bind_ok]
  change (do
    let v ← (alloc.vec.Vec.from [(0#usize, om.len)] (by simp; scalar_tac)).push
      ((alloc.vec.Vec.new (U32 × Option (U32 × U32))).len, om.len)
    Result.ok { om with undo := some { entries := alloc.vec.Vec.new (U32 × Option (U32 × U32)), checkpoints := v } }) = _
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.push, vec_new_val, List.length_nil]
  rw [dite_eq_left_of_eq_true (eq_true (by simp; right; scalar_tac))]
  simp only [bind_tc_ok]
  rfl

private def viewsMark0 : parse.views.ViewsMark :=
  { closures := 0#usize, base := 0#usize, repeated := 0#usize, current := none, next_row := 0#u32, blocks := 0#usize,
    unexposed_undo := 0#usize, unexposed_len := 0#usize, unexposed_native := 0#usize }

private def viewsTx1 : parse.views.ModuleViews :=
  { witnessViews1 with
    modules := mapBegin1 witnessViews1.modules,
    ordinals_by_name := mapBegin1 witnessViews1.ordinals_by_name,
    owners := ownerMapBegin1 witnessViews1.owners,
    artifacts := mapBegin1 witnessViews1.artifacts,
    copies := mapBegin1 witnessViews1.copies,
    copy_of := mapBegin1 witnessViews1.copy_of }

private def viewsTx2 : parse.views.ModuleViews :=
  { viewsTx1 with
    modules := mapBegin2 witnessViews1.modules,
    ordinals_by_name := mapBegin2 witnessViews1.ordinals_by_name,
    owners := ownerMapBegin2 witnessViews1.owners,
    artifacts := mapBegin2 witnessViews1.artifacts,
    copies := mapBegin2 witnessViews1.copies,
    copy_of := mapBegin2 witnessViews1.copy_of }

private theorem moduleViews_begin_1 :
    parse.views.ModuleViews.begin witnessViews1 = .ok (viewsMark0, viewsTx1) := by
  unfold parse.views.ModuleViews.begin
  rw [storageMap_begin_1 _ _ _ witnessViews1.modules rfl, bind_ok,
      storageMap_begin_1 _ _ _ witnessViews1.ordinals_by_name rfl, bind_ok,
      storageMap_begin_1 _ _ _ witnessViews1.artifacts rfl, bind_ok,
      ownerMap_begin_1 witnessViews1.owners rfl, bind_ok,
      storageMap_begin_1 _ _ _ witnessViews1.copies rfl, bind_ok,
      storageMap_begin_1 _ _ _ witnessViews1.copy_of rfl, bind_ok]
  simp only [witnessViews1, emptyModuleViews, emptyBase, storage.Base.impl.len,
    alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, vec_new_val, List.length_nil, bind_ok]
  rfl

private theorem moduleViews_begin_2 :
    parse.views.ModuleViews.begin viewsTx1 = .ok (viewsMark0, viewsTx2) := by
  unfold parse.views.ModuleViews.begin viewsTx1 viewsTx2
  dsimp only
  rw [storageMap_begin_2 _ _ _ witnessViews1.modules, bind_ok,
      storageMap_begin_2 _ _ _ witnessViews1.ordinals_by_name, bind_ok,
      storageMap_begin_2 _ _ _ witnessViews1.artifacts, bind_ok,
      ownerMap_begin_2 witnessViews1.owners, bind_ok,
      storageMap_begin_2 _ _ _ witnessViews1.copies, bind_ok,
      storageMap_begin_2 _ _ _ witnessViews1.copy_of, bind_ok]
  simp only [witnessViews1, emptyModuleViews, emptyBase, storage.Base.impl.len,
    alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, vec_new_val, List.length_nil, bind_ok]
  rfl

private def termsCheckpoint0 : term.TermsCheckpoint :=
  { storage := { packed := 0#usize, extra := 0#usize, level_args := 0#usize,
                 wide_masks := 0#usize, nats := 0#usize, strs := 0#usize },
    levels := 1#usize }

private theorem arena_len_empty (α : Type) : verified_arena.Arena.len (emptyArena α) = .ok 0#usize := by
  unfold verified_arena.Arena.len emptyArena emptyBase storage.Base.impl.len
  simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, vec_new_val, List.length_nil, bind_ok]
  exact congrArg Result.ok (usize_wrapping_add_eq (a := 0#usize) (b := 0#usize) (c := 0#usize) (by scalar_tac))

private theorem arena_len_frozenUniv : verified_arena.Arena.len frozenUniversesInit.levels = .ok 1#usize := by
  unfold verified_arena.Arena.len frozenUniversesInit storage.Base.impl.len
  simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, vec_new_val, List.length_nil, bind_ok]
  exact congrArg Result.ok (usize_wrapping_add_eq (a := 1#usize) (b := 0#usize) (c := 1#usize) (by scalar_tac))

private theorem terms_checkpoint_frozen :
    term.Terms.checkpoint frozenTermsInit = .ok termsCheckpoint0 := by
  unfold term.Terms.checkpoint scope_backend.Storage.checkpoint frozenTermsInit initTerms
  dsimp only
  unfold emptyStorage
  simp only [arena_len_empty, arena_len_frozenUniv, bind_ok]; rfl

private def witnessCp1 : parse.transaction.Checkpoint :=
  { owner := 1#u64, parent := none, terms := termsCheckpoint0, names := 1#usize,
    dependencies := 0#usize, dependency_undo := 0#usize, count := 0#usize,
    string_package := false, views := viewsMark0 }

private def witnessCp2 : parse.transaction.Checkpoint :=
  { witnessCp1 with owner := 2#u64, parent := some 1#u64 }

private def witnessInpCp1 : parse.Input :=
  { witnessInp1M6 with
    t := frozenTermsInit, env := envTx1,
    names := indexMapBegin1 initIndexMap,
    levels := indexMapBegin1 initIndexMap,
    exprs := indexMapBegin1 emptyIndexMap,
    transaction := some 1#u64, views := viewsTx1 }

private def witnessInpCp2 : parse.Input :=
  { witnessInpCp1 with
    env := envTx2,
    names := indexMapBegin2 initIndexMap,
    levels := indexMapBegin2 initIndexMap,
    exprs := indexMapBegin2 emptyIndexMap,
    transaction := some 2#u64, views := viewsTx2 }

private theorem checkpoints_static_eq :
    parse.transaction.CHECKPOINTS = .ok ⟨0, 0#u64⟩ := by
  unfold parse.transaction.CHECKPOINTS core.sync.atomic.AtomicU64Align8U64.new; rfl

private theorem qdeval_checkpoint_1 {p : Nat} {tls : ThreadLocal p} :
    QDEval tls 0 (Body.Kernel.parse.transaction.Input.checkpoint witnessInp1M6)
      (.Ok witnessCp1, witnessInpCp1) 1 := by
  unfold Body.Kernel.parse.transaction.Input.checkpoint
  apply QDEval.bind (QDEval.of_quiet (quietEval_flush_empty witnessInp1M6 rfl rfl rfl))
  apply QDEval.bind (QDEval.lift checkpoints_static_eq)
  apply QDEval.bind (qdeval_nextCheckpoint ⟨0, 0#u64⟩ checkpoints_static_eq 0 (by decide))
  unfold Body.Kernel.parse.transaction.Input.checkpoint_after_flush
  apply QDEval.bind (QDEval.lift (v := .Ok 1#u64) (by simp [core.option.Option.ok_or]))
  apply QDEval.bind (QDEval.of_quiet quietEval_terms_freeze_init)
  apply QDEval.bind (QDEval.of_quiet quietEval_env_begin_tx_1)
  exact QDEval.lift (by
    change (do
      let im ← parse.IndexMap.begin initIndexMap
      let im1 ← parse.IndexMap.begin initIndexMap
      let im2 ← parse.IndexMap.begin emptyIndexMap
      let (views, mv) ← parse.views.ModuleViews.begin witnessViews1
      let (parent, o) ← core.option.Option.replace none 1#u64
      let tc ← term.Terms.checkpoint frozenTermsInit
      let i ← node_memo.NodeMemo.impl.len _ _ witnessInp1M6.dependencies
      let i1 := alloc.vec.Vec.len witnessInp1M6.dependency_undo
      Result.ok (core.result.Result.Ok
        ({ owner := 1#u64, parent := parent, terms := tc, names := 1#usize, dependencies := i, dependency_undo := i1, count := 0#usize, string_package := false, views := views } : parse.transaction.Checkpoint),
        ({ witnessInp1M6 with t := frozenTermsInit, env := envTx1, names := im, levels := im1, exprs := im2, transaction := o, views := mv } : parse.Input))) = _
    rw [indexMap_begin_1 initIndexMap rfl rfl, bind_tc_ok, bind_tc_ok,
        indexMap_begin_1 emptyIndexMap rfl rfl, bind_tc_ok,
        moduleViews_begin_1, bind_tc_ok]
    simp only [core.option.Option.replace, bind_tc_ok, terms_checkpoint_frozen,
      node_memo.NodeMemo.impl.len, witnessInp1M6, witnessInp0, alloc.vec.Vec.len,
      vec_new_val, List.length_nil]
    rfl)

private theorem qdeval_checkpoint_2 {p : Nat} {tls : ThreadLocal p} :
    QDEval tls 1 (Body.Kernel.parse.transaction.Input.checkpoint witnessInpCp1)
      (.Ok witnessCp2, witnessInpCp2) 2 := by
  unfold Body.Kernel.parse.transaction.Input.checkpoint
  apply QDEval.bind (QDEval.of_quiet (quietEval_flush_empty witnessInpCp1 rfl rfl rfl))
  apply QDEval.bind (QDEval.lift checkpoints_static_eq)
  apply QDEval.bind (qdeval_nextCheckpoint ⟨0, 0#u64⟩ checkpoints_static_eq 1 (by decide))
  unfold Body.Kernel.parse.transaction.Input.checkpoint_after_flush
  apply QDEval.bind (QDEval.lift (v := .Ok 2#u64) (by simp [core.option.Option.ok_or]))
  apply QDEval.bind (QDEval.of_quiet quietEval_terms_freeze_frozen)
  apply QDEval.bind (QDEval.of_quiet quietEval_env_begin_tx_2)
  exact QDEval.lift (by
    change (do
      let im ← parse.IndexMap.begin (indexMapBegin1 initIndexMap)
      let im1 ← parse.IndexMap.begin (indexMapBegin1 initIndexMap)
      let im2 ← parse.IndexMap.begin (indexMapBegin1 emptyIndexMap)
      let (views, mv) ← parse.views.ModuleViews.begin viewsTx1
      let (parent, o) ← core.option.Option.replace (some 1#u64) 2#u64
      let tc ← term.Terms.checkpoint frozenTermsInit
      let i ← node_memo.NodeMemo.impl.len _ _ witnessInpCp1.dependencies
      let i1 := alloc.vec.Vec.len witnessInpCp1.dependency_undo
      Result.ok (core.result.Result.Ok
        ({ owner := 2#u64, parent := parent, terms := tc, names := 1#usize, dependencies := i, dependency_undo := i1, count := 0#usize, string_package := false, views := views } : parse.transaction.Checkpoint),
        ({ witnessInpCp1 with t := frozenTermsInit, env := envTx2, names := im, levels := im1, exprs := im2, transaction := o, views := mv } : parse.Input))) = _
    rw [indexMap_begin_2 initIndexMap rfl, bind_tc_ok, bind_tc_ok,
        indexMap_begin_2 emptyIndexMap rfl, bind_tc_ok,
        moduleViews_begin_2, bind_tc_ok]
    simp only [core.option.Option.replace, bind_tc_ok, terms_checkpoint_frozen,
      node_memo.NodeMemo.impl.len, witnessInpCp1, witnessInp1M6, witnessInp0,
      alloc.vec.Vec.len, vec_new_val, List.length_nil]
    rfl)

/-! ### Step 2c: `enter_module_view`, `open_module_artifact`, `begin_module_artifact` -/

private def singletonBase {T : Type} (x : T) : storage.Base T :=
  { values := alloc.vec.Vec.from [x] (by simp; scalar_tac), len := 1#usize, flat := none }

private theorem usize_checked_add_eq {a b c : Usize} (h : a.val + b.val = c.val) :
    Usize.checked_add a b = some c := by
  have hsp := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b with
  | none =>
    rw [hc] at hsp
    have hc_lt : c.val ≤ Usize.max := by scalar_tac
    omega
  | some v =>
    rw [hc] at hsp
    exact congrArg some (uscalar_eq_of_val (by omega))

private theorem storageBase_push_empty {T : Type} (x : T) :
    storage.Base.push (emptyBase T) x = .ok (singletonBase x) := by
  unfold storage.Base.push emptyBase singletonBase
  rw [usize_checked_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)]
  simp only [lift, core.option.Option.expect, Result.ofOption, alloc.vec.Vec.push,
    vec_new_val, List.length_nil, bind_ok]
  rw [dite_eq_left_of_eq_true (eq_true (by simp; right; scalar_tac))]
  simp only [bind_ok, List.concat_nil]

private theorem hashSet_remove_empty {K : Type}
    (hE : core.cmp.Eq K) (hH : core.hash.Hash K) (k : K) :
    std.collections.hash.set.HashSet.remove hE hH
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket K) hH hE (emptyHashSet K) k =
      .ok (false, emptyHashSet K) := by
  unfold std.collections.hash.set.HashSet.remove std.collections.hash.map.HashMap.remove
    emptyHashSet emptyHashMap KernelModel.FiniteMap.empty KernelModel.FiniteMap.search
  simp [bind_ok]

private theorem hashMap_insert_empty {K V : Type}
    (hE : core.cmp.Eq K) (hH : core.hash.Hash K) (k : K) (v : V) :
    std.collections.hash.map.HashMap.insert hE hH
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (emptyHashMap K V) k v =
      .ok (none, singletonHashMap k v) := by
  unfold singletonHashMap putHashMap std.collections.hash.map.HashMap.insert
    KernelModel.FiniteMap.search
  simp only [emptyHashMap, KernelModel.FiniteMap.empty,
    bind_ok]
  rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac),
    bind_ok]
  rfl

private def mapInsertEmptyTx2 {K V : Type} (k : K) (v : V) : storage.Map K V :=
  { flat := none,
    «local» := singletonHashMap k v,
    removed := emptyHashSet K,
    len := 0#usize,
    undo := some { len := 0#usize,
                   entries := alloc.vec.Vec.from [(k, none, false)] (by simp; scalar_tac),
                   checkpoints := alloc.vec.Vec.from [(0#usize, 0#usize)] (by simp; scalar_tac) } }

private theorem option_as_mut_some {α : Type} (x : α) :
    core.option.Option.as_mut (some x) = .ok (some x, fun replacement => some (replacement.getD x)) := by
  unfold core.option.Option.as_mut; rfl

private theorem option_expect0Mut1T0_some {α : Type} (x : α) (s : Str) :
    core.option.Option.expect0Mut1T0 (some x) s = .ok (x, some) := by
  unfold core.option.Option.expect0Mut1T0; rfl

private theorem option_unwrapMut0T0_some {α : Type} (x : α) :
    core.option.Option.unwrapMut0T0 (some x) = .ok (x, some) := by
  unfold core.option.Option.unwrapMut0T0; rfl

private theorem hashMap_get_singleton {K V : Type}
    (hE : core.cmp.Eq K) (hH : core.hash.Hash K) (k : K) (v : V)
    (heq : hE.partialEqInst.eq k k = .ok true) :
    std.collections.hash.map.HashMap.get hE hH
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket K) hH hE
      (singletonHashMap k v) k = .ok (some v) := by
  unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
    KernelModel.FiniteMap.search
  simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
    List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
    heq, ↓reduceIte, bind_ok]
  rfl

private theorem u32_eq_self (k : U32) : core.cmp.EqU32.partialEqInst.eq k k = .ok true := by
  simp [liftFun2]

private theorem spec_to_exists {α : Type _} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ z, m = Result.ok z ∧ p z := by
  cases m with
  | ret z => exact ⟨z, rfl, (WP.spec_ok z).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact ((WP.spec_div).mp h).elim

private theorem list_clone_id {α : Type} {f : α → Result α} {l : List α}
    (hf : ∀ x ∈ l, f x = .ok x) : List.clone f l = .ok ⟨l, rfl⟩ := by
  rcases spec_to_exists (List.clone_spec hf) with ⟨⟨l', hl'⟩, hEq, hval, _⟩
  simp only at hval; subst hval; exact hEq

private theorem bind_tc_ok_pair {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (u, v) ← Result.ok (a, b); f u v) = f a b := by
  rw [bind_ok]; rfl

private theorem slice_from_eq {T : Type} {l1 l2 : List T} {h1 h2} (h : l1 = l2) :
    Slice.from l1 h1 = Slice.from l2 h2 := by subst h; rfl

private theorem slice_ext {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b :=
  Slice.ext a b h

private theorem usize_val_0 : (0#usize).val = 0 := rfl
private theorem usize_val_1 : (1#usize).val = 1 := rfl
private theorem usize_val_2 : (2#usize).val = 2 := rfl
private theorem usize_val_3 : (3#usize).val = 3 := rfl

private theorem vec_push_empty {T : Type} (x : T) :
    alloc.vec.Vec.push (alloc.vec.Vec.new T) x = .ok (alloc.vec.Vec.from [x] (by simp; scalar_tac)) := by
  unfold alloc.vec.Vec.push
  simp only [vec_new_val, List.length_nil]
  rw [dite_eq_left_of_eq_true (eq_true (by simp; right; scalar_tac))]
  simp only [List.concat_nil]

private theorem usize_max_ge_1000 : 1000 ≤ Usize.max := by scalar_tac

private def closure0Vec : alloc.vec.Vec U64 :=
  alloc.vec.Vec.from [1#u64] (by simp; scalar_tac)

private def viewsEntered : parse.views.ModuleViews :=
  { viewsTx2 with
    modules := mapInsertEmptyTx2 0#u32 0#u32,
    ordinals_by_name := mapInsertEmptyTx2 strM 0#u32,
    names := singletonBase strM,
    parents := singletonBase (alloc.vec.Vec.new U32),
    closures := singletonBase closure0Vec,
    identities := singletonBase (some strM),
    current := some 0#u32 }

private def witnessInpOpened : parse.Input :=
  { witnessInpCp2 with views := viewsEntered }

private def witnessModCp : parse.artifact.ModuleCheckpoint :=
  { module := witnessCp2, publication := witnessCp1, toolchain := witnessRawModule.toolchain }

private theorem usize_div_eq {a b c : Usize} (hb : b.val ≠ 0) (h : a.val / b.val = c.val) :
    a / b = Result.ok c := by
  have hsp := spec_to_exists (Usize.div_bv_spec a (y := b) (by omega))
  rcases hsp with ⟨z, hz, hzval, _⟩
  rw [hz]; exact congrArg Result.ok (uscalar_eq_of_val (by omega))

private theorem try_from_u32_usize_zero :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from 0#usize = .ok (.Ok 0#u32) := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  rw [ite_eq_left_iff.mpr (fun hn => absurd (by scalar_tac) hn)]
  exact congrArg (Result.ok ∘ core.result.Result.Ok) (uscalar_eq_of_val (by scalar_tac))

private theorem try_from_u32_usize_one :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from 1#usize = .ok (.Ok 1#u32) := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  rw [ite_eq_left_iff.mpr (fun hn => absurd (by scalar_tac) hn)]
  exact congrArg (Result.ok ∘ core.result.Result.Ok) (uscalar_eq_of_val (by scalar_tac))

private theorem quietEval_views_add_module_0 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls
      (Body.Kernel.parse.views.ModuleViews.add_module viewsTx2 0#u32 strM (Slice.from [] (by simp)))
      (.Ok 0#u32, { viewsEntered with current := none }) := by
  unfold Body.Kernel.parse.views.ModuleViews.add_module
  -- contains_key modules 0#u32 = false
  apply QuietEval.bind (a := false)
  · unfold Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Generated.Bodies.L000_7
    apply QuietEval.bind (a := none)
    · unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_7
      apply QuietEval.bind (QuietEval.lift (v := none) (by
        simp [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap, emptyHashMap,
          std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.search]))
      simp only [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap,
        core.option.Option.is_none, Option.isNone, ↓reduceDIte]
      exact QuietEval.lift rfl
    · exact QuietEval.lift rfl
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- contains_key ordinals_by_name strM = false
  apply QuietEval.bind (a := false)
  · unfold Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Generated.Bodies.L000_6
    apply QuietEval.bind (a := none)
    · unfold Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Generated.Bodies.L000_6
      apply QuietEval.bind (QuietEval.lift (v := none) (by
        simp [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap, emptyHashMap,
          std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.search]))
      simp only [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap,
        core.option.Option.is_none, Option.isNone, ↓reduceDIte]
      exact QuietEval.lift rfl
    · exact QuietEval.lift rfl
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- closures.len = 0, val = 0#u32, closure1 = [1#u64], add_module_loop 0 iters
  apply QuietEval.bind (QuietEval.lift (v := (0#usize : Usize)) (by
    unfold viewsTx2 viewsTx1 witnessViews1 emptyModuleViews emptyBase storage.Base.impl.len; rfl))
  apply QuietEval.bind (QuietEval.lift try_from_u32_usize_zero)
  apply QuietEval.bind (QuietEval.lift (v := core.result.Result.Ok 0#u32) rfl)
  apply QuietEval.bind (QuietEval.lift (v := (0#usize : Usize)) (by
    exact congrArg Result.ok (cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl)))
  apply QuietEval.bind (QuietEval.lift (usize_div_eq (a := 0#usize) (b := 64#usize) (c := 0#usize) (by scalar_tac) (by scalar_tac)))
  apply QuietEval.bind (QuietEval.lift (v := (1#usize : Usize)) (by
    exact congrArg Result.ok (usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac))))
  apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.from [0#u64] (by simp; scalar_tac)) (by
    unfold alloc.vec.from_elem
    simp only [list_clone_id (fun _ _ => rfl), bind_tc_ok]; rfl))
  apply QuietEval.bind (QuietEval.lift (v := (0#u32 : U32)) (by
    have hsp := spec_to_exists (U32.rem_bv_spec 0#u32 (y := 64#u32) (by scalar_tac))
    rcases hsp with ⟨z, hz, hzval, _⟩
    rw [hz]; exact congrArg Result.ok (uscalar_eq_of_val (by scalar_tac))))
  apply QuietEval.bind (QuietEval.lift (v := (1#u64 : U64)) (by
    unfold lift U64.wrapping_shl UScalar.wrapping_shl
    exact congrArg Result.ok (by decide)))
  apply QuietEval.bind (QuietEval.lift (v := (0#usize : Usize)) (by
    exact congrArg Result.ok (cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl)))
  apply QuietEval.bind (QuietEval.lift (usize_div_eq (a := 0#usize) (b := 64#usize) (c := 0#usize) (by scalar_tac) (by scalar_tac)))
  apply QuietEval.bind (a := (0#u64, fun x => alloc.vec.Vec.from [x] (by simp; scalar_tac)))
  · exact QuietEval.lift (by
      unfold alloc.vec.Vec.index_mut
      simp only [alloc.vec.Vec.from, Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq,
        Slice.from_val, usize_val_0, List.getElem?_cons_zero, bind_tc_ok]
      apply congrArg Result.ok; apply Prod.ext; · rfl
      · funext x; congr 1)
  apply QuietEval.bind (QuietEval.lift (v := (1#u64 : U64)) (by
    unfold lift; exact congrArg Result.ok (by decide)))
  -- add_module_loop on empty imports (0 iterations)
  apply QuietEval.bind (a := Sum.inr (viewsTx2, closure0Vec, alloc.vec.Vec.new U32))
  · unfold Body.Kernel.parse.views.ModuleViews.add_module_loop
    apply QuietEval.ofMutual
    have hlen : (Slice.from ([] : List U32) (by simp)).len = 0#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len]
    have hnotlt : ¬ ((0#usize : Usize) < (Slice.from ([] : List U32) (by simp)).len) := by
      rw [hlen]; decide
    rw [dite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
    exact MQuietEval.lift rfl
  -- closures.push closure0Vec
  apply QuietEval.bind (QuietEval.lift (storageBase_push_empty closure0Vec))
  -- native_modules.get 0#u32 = some strM
  apply QuietEval.bind (a := some strM)
  · unfold Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Generated.Bodies.L000_7
    apply QuietEval.bind (QuietEval.lift (v := some strM) (by
      simpa [viewsTx2, viewsTx1, witnessViews1, singletonMap] using hashMap_get_singleton _ _ 0#u32 strM (u32_eq_self 0#u32)))
    exact QuietEval.lift rfl
  -- cloned = some strM, identities.push (some strM)
  apply QuietEval.bind (QuietEval.lift (v := some strM) (by
    simp [core.option.OptionShared0T.cloned, alloc.sync.Arc.clone, bind_ok]))
  apply QuietEval.bind (QuietEval.lift (storageBase_push_empty (some strM)))
  -- modules.insert 0#u32 0#u32
  apply QuietEval.bind (a := mapInsertEmptyTx2 0#u32 0#u32)
  · unfold Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Generated.Bodies.L000_7
    apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) (by
      simp [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap,
        core.option.Option.is_none]))
    dsimp only
    simp only [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap,
      core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceDIte]
    apply QuietEval.bind (QuietEval.lift (v := 0#usize) rfl)
    exact QuietEval.lift (by
      simp only [
        core.option.Option.as_ref, core.option.Option.map,
        storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once,
        bind_ok, bind_tc_ok]
      rw [hashSet_remove_empty _ _ _, bind_tc_ok_pair,
          hashMap_insert_empty _ _ _ _, bind_tc_ok_pair,
          option_as_mut_some, bind_tc_ok_pair,
          option_unwrapMut0T0_some, bind_tc_ok_pair,
          vec_push_empty, bind_ok]; rfl)
  -- ArcStr.from strM, Arc.clone strM, ordinals_by_name.insert strM 0#u32, names.push, parents.push
  apply QuietEval.bind (QuietEval.lift (v := strM) rfl)
  apply QuietEval.bind (QuietEval.lift (v := strM) rfl)
  apply QuietEval.bind (a := mapInsertEmptyTx2 strM 0#u32)
  · unfold Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Generated.Bodies.L000_6
    apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) (by
      simp [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap,
        core.option.Option.is_none]))
    dsimp only
    simp only [viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin2, emptyMap,
      core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceDIte]
    apply QuietEval.bind (QuietEval.lift (v := 0#usize) rfl)
    let u0 : storage.MapUndo (alloc.sync.Arc Str) U32 :=
      { len := 0#usize,
        entries := alloc.vec.Vec.new (alloc.sync.Arc Str × Option U32 × Bool),
        checkpoints := alloc.vec.Vec.from [(0#usize, 0#usize)] (by simp; scalar_tac) }
    apply QuietEval.bind (QuietEval.lift (v := some u0) (by simp [u0, core.option.Option.as_ref]))
    apply QuietEval.bind (QuietEval.lift (v := some strM) (by
      simp [core.option.Option.map,
        alloc.sync.Arc.clone]))
    exact QuietEval.lift (by
      rw [hashSet_remove_empty _ _ _, bind_tc_ok_pair,
          hashMap_insert_empty _ _ _ _, bind_tc_ok_pair]
      dsimp only
      rw [option_as_mut_some, bind_tc_ok_pair,
          option_unwrapMut0T0_some, bind_tc_ok_pair,
          vec_push_empty, bind_ok]; rfl)
  exact QuietEval.lift (by
    change (do
      let b4 ← storage.Base.push (emptyBase (alloc.sync.Arc Str)) strM
      let b5 ← storage.Base.push (emptyBase (alloc.vec.Vec U32)) (alloc.vec.Vec.new U32)
      Result.ok (core.result.Result.Ok 0#u32, { viewsEntered with current := none, names := b4, parents := b5 })) = _
    rw [storageBase_push_empty strM, bind_tc_ok, storageBase_push_empty (alloc.vec.Vec.new U32), bind_tc_ok]; rfl)

private theorem quietEval_spelling_empty {p : Nat} {tls : ThreadLocal p} (inp : parse.Input)
    (hdecls : inp.env.decls = mapBegin2 (emptyMap U32 (alloc.sync.Arc env.Decl)))
    (hnm : inp.env.name_map = mapBegin2 (singletonMap emptyStr 0#u32))
    (hlocal : inp.views.local = emptyMap U32 U32)
    (text : Str) :
    QuietEval tls (Body.Kernel.parse.views.Input.spelling inp text) none := by
  unfold Body.Kernel.parse.views.Input.spelling
  apply QuietEval.bind (QuietEval.lift (v := inp.env.name_map) rfl)
  have hget : ∃ o : Option U32,
      QuietEval tls (Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Generated.Bodies.L000_11
        inp.env.name_map text) o := by
    rw [hnm]
    unfold Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Generated.Bodies.L000_11
    have hlookup : ∃ o : Option U32,
        std.collections.hash.map.HashMap.get
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
          (mapBegin2 (singletonMap emptyStr 0#u32)).local text = Result.ok o := by
      unfold mapBegin2 singletonMap singletonHashMap putHashMap std.collections.hash.map.HashMap.get
      simp only [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase,
        emptyHashMap, KernelModel.FiniteMap.empty, core.borrow.BorrowArc,
        Str.Insts.CoreCmpEq, Str.Insts.CoreCmpPartialEqStr.eq,
        List.filter_nil, bind_ok]
      split <;> exact ⟨_, by rw [bind_ok]⟩
    rcases hlookup with ⟨o, ho⟩
    cases o with
    | none =>
      refine ⟨none, QuietEval.bind (QuietEval.lift ho) ?_⟩
      simp only [mapBegin2, singletonMap, core.option.Option.is_none, Option.isNone, ↓reduceDIte]
      exact QuietEval.lift rfl
    | some val =>
      refine ⟨some val, QuietEval.bind (QuietEval.lift ho) ?_⟩
      exact QuietEval.lift rfl
  rcases hget with ⟨o, ho⟩
  apply QuietEval.bind ho
  cases o with
  | none => exact QuietEval.lift rfl
  | some val =>
    apply QuietEval.bind (a := val)
    · unfold Body.Kernel.parse.views.Input.visible_constant
      apply QuietEval.bind (QuietEval.lift (v := (0#usize : Usize)) (by
        rw [hlocal]; simp [storage.Map.impl.len, emptyMap, emptyHashMap,
          std.collections.hash.map.HashMap.len, KernelModel.FiniteMap.empty]; rfl))
      simp only [↓reduceDIte]; exact QuietEval.lift rfl
    simp only [↓reduceDIte]
    apply QuietEval.bind (QuietEval.lift (v := inp.env.decls) rfl)
    apply QuietEval.bind (a := false)
    · rw [hdecls]
      unfold Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Generated.Bodies.L000_7
      apply QuietEval.bind (a := none)
      · unfold Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Generated.Bodies.L000_7
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          simp [mapBegin2, emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
            KernelModel.FiniteMap.empty, KernelModel.FiniteMap.search]))
        simp only [mapBegin2, emptyMap, core.option.Option.is_none, Option.isNone, ↓reduceDIte]
        exact QuietEval.lift rfl
      · exact QuietEval.lift rfl
    simp only [Bool.false_eq_true, ↓reduceDIte]
    exact QuietEval.lift rfl

private theorem list_set_replicate_self {α : Type} (x : α) :
    ∀ (n k : Nat), (List.replicate n x).set k x = List.replicate n x
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => congrArg (x :: ·) (list_set_replicate_self x n k)

private theorem quietEval_refresh_context_loop_empty {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input)
    (hsp : ∀ text, QuietEval tls (Body.Kernel.parse.views.Input.spelling inp text) none)
    (s : Slice Str) (hslen : s.val.length = 25) :
    ∀ (rem k : Nat) (hk : k + rem = 25),
      QuietEval tls
        (Body.Kernel.parse.views.Input.refresh_context_loop
          { iter := { slice := s, i := k }, count := UScalar.ofNatCore k (by have : 25 < 2 ^ UScalarTy.Usize.numBits := (by scalar_tac); omega) }
          inp (Array.repeat 25#usize none))
        (Array.repeat 25#usize none) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    unfold Body.Kernel.parse.views.Input.refresh_context_loop
    apply QuietEval.ofMutual
    have hnotlt : ¬ (k < s.val.length) := by omega
    apply MQuietEval.bind (MQuietEval.lift
      (v := (none, { iter := { slice := s, i := k }, count := UScalar.ofNatCore k (by have : 25 < 2 ^ UScalarTy.Usize.numBits := (by scalar_tac); omega) })) (by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
      simp [hnotlt, bind_ok]))
    exact MQuietEval.lift rfl
  | succ rem ih =>
    intro k hk
    unfold Body.Kernel.parse.views.Input.refresh_context_loop
    apply QuietEval.ofMutual
    have hlt : k < s.val.length := by omega
    have hk_lt : k < 2 ^ UScalarTy.Usize.numBits := by have : 25 < 2 ^ UScalarTy.Usize.numBits := (by scalar_tac); omega
    have hk1_lt : k + 1 < 2 ^ UScalarTy.Usize.numBits := by have : 25 < 2 ^ UScalarTy.Usize.numBits := (by scalar_tac); omega
    have hadd : (UScalar.ofNatCore k hk_lt : Usize) + 1#usize = Result.ok (UScalar.ofNatCore (k + 1) hk1_lt) := by
      have hbound : (UScalar.ofNatCore k hk_lt : Usize).val + (1#usize : Usize).val ≤ Usize.max := by
        simp [UScalar.ofNatCore_val_eq]; have : 25 ≤ Usize.max := (by scalar_tac); omega
      rcases spec_to_exists (Usize.add_bv_spec (x := UScalar.ofNatCore k hk_lt) (y := 1#usize) hbound) with ⟨z, hz, hzval, _⟩
      rw [hz]; exact congrArg Result.ok (uscalar_eq_of_val (by simp [UScalar.ofNatCore_val_eq] at hzval ⊢; omega))
    apply MQuietEval.bind (MQuietEval.lift
      (v := (some (UScalar.ofNatCore k hk_lt, s.val[k]'(by omega)),
             { iter := { slice := s, i := k + 1 }, count := UScalar.ofNatCore (k + 1) hk1_lt })) (by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
      have hlt_len : k < s.len.val := by simp [Slice.len, hslen]; omega
      simp only [hlt_len, ↓reduceDIte, hadd, bind_ok]; rfl))
    apply MQuietEval.bind (MQuietEval.ofBody (hsp (s.val[k]'(by omega))))
    have hupd : Array.update (Array.repeat 25#usize (none : Option U32)) (UScalar.ofNatCore k hk_lt) none =
        Result.ok (Array.repeat 25#usize (none : Option U32)) := by
      unfold Array.update
      have hk25 : k < 25 := by omega
      simp only [Array.repeat, Array.getElem?_Usize_eq, Array.from_val, UScalar.ofNatCore_val_eq,
        List.getElem?_replicate, hk25, ↓reduceIte]
      apply congrArg Result.ok
      apply Aeneas.Std.Array.ext
      simp only [Array.from_val]
      exact list_set_replicate_self (none : Option U32) 25 k
    apply MQuietEval.bind (MQuietEval.lift hupd)
    exact MQuietEval.call (ih (k + 1) (by omega))

private theorem quietEval_refresh_context_empty {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input)
    (hsp : ∀ text, QuietEval tls (Body.Kernel.parse.views.Input.spelling inp text) none)
    (hctx : inp.context = initContext) :
    QuietEval tls (Body.Kernel.parse.views.Input.refresh_context inp false) inp := by
  unfold Body.Kernel.parse.views.Input.refresh_context
  apply QuietEval.bind (QuietEval.lift (v := synthetic.SPELLINGS.to_slice) rfl)
  apply QuietEval.bind (QuietEval.lift (v := { slice := synthetic.SPELLINGS.to_slice, i := 0 }) (by simp [core.slice.Slice.iter]))
  apply QuietEval.bind (QuietEval.lift (v := { iter := { slice := synthetic.SPELLINGS.to_slice, i := 0 }, count := 0#usize }) (by
    simp [core.iter.traits.iterator.Iterator.enumerate.trait_default, core.iter.traits.iterator.Iterator.enumerate.default]))
  have hlen25 : synthetic.SPELLINGS.to_slice.val.length = 25 := by
    simp [Array.to_slice]
  apply QuietEval.bind (quietEval_refresh_context_loop_empty inp hsp synthetic.SPELLINGS.to_slice hlen25 25 0 (by omega))
  simp only [Bool.false_eq_true]
  exact QuietEval.lift (by
    rw [hctx]
    simp only [↓reduceIte, lift, alloc.sync.Arc.deref, bind_ok]
    have hres : synthetic.Context.resolves_as initContext (Array.repeat 25#usize none) = .ok true := by
      unfold synthetic.Context.resolves_as initContext
      simp only [core.array.equality.PartialEqArray.eq, ↓reduceIte, Array.repeat]
      have hne_none : core.cmp.PartialEq.ne.default
          (core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32) none none = .ok false := by
        simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_tc_ok]
      have hall : ∀ n : Nat,
          List.allM (fun x : Option U32 × Option U32 => do
              let b ← core.cmp.PartialEq.ne.default
                (core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32) x.1 x.2
              Result.ok (!b))
            (List.zip (List.replicate n (none : Option U32)) (List.replicate n (none : Option U32))) = .ok true := by
        intro n
        induction n with
        | zero => simp [List.allM_nil]; rfl
        | succ n ih =>
          simp only [List.replicate_succ, List.zip_cons_cons, List.allM_cons]
          rw [hne_none, bind_tc_ok]; simp only [Bool.not_false, bind_tc_ok]
          exact ih
      exact hall (25#usize).val
    rw [hres, bind_ok]; simp)

private theorem quietEval_enter_module_view {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls
      (Body.Kernel.parse.views.Input.enter_module_view witnessInpCp2 0#u32 strM
        (Slice.from [] (by simp)) (Slice.from [] (by simp)) true (Slice.from [] (by simp)))
      (.Ok (), witnessInpOpened) := by
  unfold Body.Kernel.parse.views.Input.enter_module_view
  simp only [witnessInpCp2, witnessInpCp1, witnessInp1M6, witnessInp0,
    viewsTx2, viewsTx1, witnessViews1, emptyModuleViews,
    core.option.Option.is_none, core.option.Option.is_some, Option.isNone, Option.isSome,
    Bool.false_eq_true, ↓reduceDIte]
  apply QuietEval.bind (QuietEval.lift (v := true) (by
    simp [core.slice.Slice.is_empty]))
  simp only []
  apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) rfl)
  apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) rfl)
  -- native_module_name witnessInpCp2 0#u32 = some strM
  apply QuietEval.bind (a := some strM)
  · unfold Body.Kernel.parse.views.Input.native_module_name
    apply QuietEval.bind (a := some strM)
    · unfold Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Generated.Bodies.L000_6
      apply QuietEval.bind (QuietEval.lift (v := some strM) (by
        simpa [witnessInpCp2, witnessInpCp1, witnessInp1M6, viewsTx2, viewsTx1, witnessViews1,
          singletonMap] using hashMap_get_singleton _ _ 0#u32 strM (u32_eq_self 0#u32)))
      exact QuietEval.lift rfl
    · exact QuietEval.lift (by
        simp [core.option.Option.map,
          alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once])
  -- is_some_and (· != strM) (some strM) = false
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold core.option.Option.is_some_and
    simp [parse.views.Input.enter_module_view.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrBool.call_once,
      core.cmp.PartialEq.ne.default,
      Str.Insts.CoreCmpPartialEqStr.eq,
      bind_tc_ok]))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- ModuleViews.add_module
  apply QuietEval.bind quietEval_views_add_module_0
  -- ModuleViews.select_partial_axioms (empty partial_axioms -> 0 iters)
  apply QuietEval.bind (a := (.Ok (), viewsEntered, envTx2))
  · unfold Body.Kernel.parse.views.ModuleViews.select_partial_axioms
    apply QuietEval.bind (QuietEval.lift (v := 0#u32) rfl)
    apply QuietEval.bind (QuietEval.lift (v := ({ slice := Slice.from ([] : List (U32 × U32)) (by simp), i := 0 } : core.slice.iter.Iter (U32 × U32))) (by
      simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]))
    unfold Body.Kernel.parse.views.ModuleViews.select_partial_axioms_loop
    apply QuietEval.ofMutual
    apply MQuietEval.bind (MQuietEval.lift (v := (none, ({ slice := Slice.from ([] : List (U32 × U32)) (by simp), i := 0 } : core.slice.iter.Iter (U32 × U32)))) (by
      simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Slice.from_val]))
    exact MQuietEval.lift rfl
  -- Exposing all bodies with an empty list selects the unmasked view.
  apply QuietEval.bind (a := (core.result.Result.Ok (), (viewsEntered, true, Slice.from [] (by simp))))
  · unfold Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1
    dsimp only
    unfold Body.Kernel.parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
    apply QuietEval.bind
    · apply QuietEval.bind
      · apply QuietEval.bind (a := (core.result.Result.Ok (), viewsEntered))
        · unfold Body.Kernel.parse.views.ModuleViews.select_opaque_mask
          apply QuietEval.bind (a := core.result.Result.Ok none)
          · unfold Body.Kernel.parse.views.ModuleViews.opaque_mask
            apply QuietEval.bind (QuietEval.lift (v := 0#u32) rfl)
            simp only [↓reduceDIte]
            exact QuietEval.lift (by simp [core.slice.Slice.is_empty, bind_ok])
          exact QuietEval.lift rfl
        · exact QuietEval.lift rfl
      · exact QuietEval.lift rfl
    · exact QuietEval.lift rfl
  -- and_then select_all (empty repeated -> 0 iters)
  apply QuietEval.bind (a := (core.result.Result.Ok (), (frozenTermsInit, envTx2, viewsEntered)))
  · unfold Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2
    dsimp only
    unfold Body.Kernel.parse.views.Input.enter_module_view.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
    apply QuietEval.bind
    · apply QuietEval.bind
      · apply QuietEval.bind (a := (core.result.Result.Ok (), viewsEntered))
        · unfold Body.Kernel.parse.views.ModuleViews.select_all
          apply QuietEval.bind (QuietEval.lift (v := emptyMap U32 U32) (by
            simp [storage.Map.Insts.CoreDefaultDefault.default,
              std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
              std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
              rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok]; rfl))
          apply QuietEval.bind (a := Sum.inr (viewsEntered, emptyMap U32 U32))
          · unfold Body.Kernel.parse.views.ModuleViews.select_all_loop
            apply QuietEval.ofMutual
            apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
              simp [viewsEntered, viewsTx2, viewsTx1, witnessViews1, emptyModuleViews, emptyBase,
                storage.Base.impl.len]))
            have hnotlt : ¬ ((0#usize : Usize) < 0#usize) := by decide
            rw [dite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
            exact MQuietEval.lift rfl
          exact QuietEval.lift (by
            simp [storage.Map.impl.len, emptyMap, emptyHashMap, std.collections.hash.map.HashMap.len,
              KernelModel.FiniteMap.empty, bind_ok]; rfl)
        · exact QuietEval.lift rfl
      · exact QuietEval.lift rfl
    · exact QuietEval.lift rfl
  -- identities[0] = some strM -> extend_from_slice [] = []
  apply QuietEval.bind (QuietEval.lift (v := (0#usize : Usize)) (by
    exact congrArg Result.ok (cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl)))
  apply QuietEval.bind (a := some strM)
  · unfold Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i2730804279.LeapRefinement.Host.Generated.Bodies.L000_7
    apply QuietEval.bind (a := some (some strM))
    · unfold Body.Kernel.storage.Base.get.i3955381653.LeapRefinement.Host.Generated.Bodies.L000_7
      apply QuietEval.bind (QuietEval.lift (v := some (some strM)) (by
        simp [viewsEntered, singletonBase, core.slice.Slice.get, alloc.vec.Vec.deref,
          Slice.from_val]))
      exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect, Result.ofOption])
  simp only []
  apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new U32) (by
    unfold alloc.vec.Vec.extend_from_slice
    rw [dite_eq_left_of_eq_true (eq_true (by simp [Slice.from_val]))]
    simp only []
    rw [list_clone_id (fun _ h => by cases h)]
    simp only [bind_tc_ok]; rfl))
  -- has_partial_axioms = false
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold parse.views.Input.has_partial_axioms
    simp [viewsEntered, viewsTx2, viewsTx1, witnessViews1, emptyModuleViews,
      alloc.vec.Vec.is_empty]))
  simp only [Bool.false_eq_true, ↓reduceDIte, viewsEntered,
    viewsTx2, viewsTx1, witnessViews1, emptyModuleViews]
  -- refresh_context false = id
  apply QuietEval.bind (quietEval_refresh_context_empty witnessInpOpened
    (quietEval_spelling_empty witnessInpOpened rfl rfl rfl) rfl)
  -- clear_dependencies = id
  exact QuietEval.lift (by
    have hcd : parse.Input.clear_dependencies witnessInpOpened = .ok witnessInpOpened := by
      unfold parse.Input.clear_dependencies node_memo.NodeMemo.clear
      simp [witnessInpOpened, witnessInpCp2, witnessInpCp1, witnessInp1M6, witnessInp0,
        emptyStreamMemo, alloc.vec.Vec.clear, bind_ok]
    rw [hcd, bind_ok])

private theorem qdeval_open_module_artifact {p : Nat} {tls : ThreadLocal p} :
    QDEval tls 0
      (Body.Kernel.parse.artifact.Input.open_module_artifact witnessInp1M6 witnessRawModule emptyResolvedImports)
      (.Ok witnessModCp, witnessInpOpened) 2 := by
  unfold Body.Kernel.parse.artifact.Input.open_module_artifact
  apply QDEval.bind (QDEval.lift (v := .Ok ()) (by
    simp [parse.transaction.Input.transaction_ready, witnessInp1M6, witnessInp0]))
  apply QDEval.bind (QDEval.lift (v := false) (by
    simp [parse.views.Input.in_module, witnessInp1M6, witnessViews1, emptyModuleViews,
      core.option.Option.is_some, Option.isSome]))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- native_module_name = some strM == some witnessRawModule.name
  apply QDEval.bind (a := some strM) (c1 := 0)
  · apply QDEval.of_quiet
    unfold Body.Kernel.parse.views.Input.native_module_name
    apply QuietEval.bind (a := some strM)
    · unfold Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Generated.Bodies.L000_6
      apply QuietEval.bind (QuietEval.lift (v := some strM) (by
        simpa [witnessRawModule, witnessInp1M6, witnessViews1, singletonMap] using hashMap_get_singleton _ _ 0#u32 strM (u32_eq_self 0#u32)))
      exact QuietEval.lift rfl
    · exact QuietEval.lift (by
        simp [core.option.Option.map,
          alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once])
  apply QDEval.bind (QDEval.lift (v := false) (by
    simp [witnessRawModule, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      Str.Insts.CoreCmpPartialEqStr.eq]))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- has_unowned_declarations = false (0 == 0)
  apply QDEval.bind (QDEval.lift (v := false) (by
    unfold parse.views.Input.has_unowned_declarations env.Environment.impl.decls
      storage.Map.impl.len storage.packed.OwnerMap.impl.len
    simp [witnessInp1M6, witnessInp0, initEnv, witnessViews1, emptyModuleViews, emptyOwnerMap,
      emptyMap, emptyHashMap, alloc.sync.Arc.deref, std.collections.hash.map.HashMap.len,
      KernelModel.FiniteMap.empty, bind_ok]))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- checkpoint 1 (0 -> 1)
  apply QDEval.bind qdeval_checkpoint_1
  -- checkpoint 2 (1 -> 2)
  apply QDEval.bind qdeval_checkpoint_2
  -- enter_module_view (quiet, 2 -> 2)
  apply QDEval.bind (QDEval.of_quiet quietEval_enter_module_view)
  exact QDEval.lift rfl

private theorem qdeval_begin_module_artifact {p : Nat} {tls : ThreadLocal p} :
    QDEval tls 0
      (Body.Kernel.parse.artifact.Input.begin_module_artifact witnessInp1M6 witnessRawModule)
      (.Ok witnessModCp, witnessInpOpened) 2 := by
  unfold Body.Kernel.parse.artifact.Input.begin_module_artifact
  apply QDEval.bind (QDEval.lift (v := .Ok ()) (by
    simp [parse.Input.ensure_publishes, witnessInp1M6, witnessInp0]))
  apply QDEval.bind (QDEval.of_quiet (quietEval_resolveImports_empty witnessInp1M6))
  exact qdeval_open_module_artifact

/-! ### Shared commit suffix (`commit_checkpoint` 2 → `InstalledRows.from_owned` → `artifacts.insert` → `commit_checkpoint` 1) -/

private def mapCommit1 {K V : Type} (m : storage.Map K V) : storage.Map K V :=
  { m with undo := none }

private def mapInsertEmptyTx1 {K V : Type} (k : K) (v : V) : storage.Map K V :=
  { flat := none,
    «local» := singletonHashMap k v,
    removed := emptyHashSet K,
    len := 0#usize,
    undo := some { len := 0#usize,
                   entries := alloc.vec.Vec.from [(k, none, false)] (by simp; scalar_tac),
                   checkpoints := alloc.vec.Vec.new (Usize × Usize) } }

private theorem storageMap_commit_tx2 {K V : Type} (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : storage.StableHash K) (m : storage.Map K V) :
    storage.Map.commit hH hE hS (mapBegin2 m) = .ok (mapBegin1 m) := by
  unfold storage.Map.commit mapBegin2 mapBegin1
  dsimp only
  rw [option_as_mut_some, bind_tc_ok_pair, option_expect0Mut1T0_some, bind_tc_ok_pair,
      vec_pop_singleton, bind_tc_ok_pair]
  rfl

private theorem storageMap_commit_tx1 {K V : Type} (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : storage.StableHash K) (m : storage.Map K V) :
    storage.Map.commit hH hE hS (mapBegin1 m) = .ok (mapCommit1 m) := by
  unfold storage.Map.commit mapBegin1 mapCommit1
  dsimp only
  rw [option_as_mut_some, bind_tc_ok_pair, option_expect0Mut1T0_some, bind_tc_ok_pair,
      vec_pop_empty, bind_tc_ok_pair]
  rfl

private theorem storageMap_commit_inserted_tx2 {K V : Type} (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : storage.StableHash K) (k : K) (v : V) :
    storage.Map.commit hH hE hS (mapInsertEmptyTx2 k v) = .ok (mapInsertEmptyTx1 k v) := by
  unfold storage.Map.commit mapInsertEmptyTx2 mapInsertEmptyTx1
  dsimp only
  rw [option_as_mut_some, bind_tc_ok_pair, option_expect0Mut1T0_some, bind_tc_ok_pair,
      vec_pop_singleton, bind_tc_ok_pair]
  rfl

private theorem storageMap_commit_inserted_tx1 {K V : Type} (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : storage.StableHash K) (k : K) (v : V) :
    storage.Map.commit hH hE hS (mapInsertEmptyTx1 k v) = .ok (singletonMap k v) := by
  unfold storage.Map.commit mapInsertEmptyTx1 singletonMap
  dsimp only
  rw [option_as_mut_some, bind_tc_ok_pair, option_expect0Mut1T0_some, bind_tc_ok_pair,
      vec_pop_empty, bind_tc_ok_pair]
  rfl

private theorem indexMap_commit_tx2 (m : parse.IndexMap) :
    parse.IndexMap.commit (indexMapBegin2 m) = .ok (indexMapBegin1 m) := by
  unfold parse.IndexMap.commit indexMapBegin2 indexMapBegin1
  dsimp only
  rw [option_as_mut_some, bind_tc_ok_pair, option_expect0Mut1T0_some, bind_tc_ok_pair,
      vec_pop_singleton, bind_tc_ok_pair]
  rfl

private theorem indexMap_commit_tx1 (m : parse.IndexMap) (hu : m.undo = none) :
    parse.IndexMap.commit (indexMapBegin1 m) = .ok m := by
  unfold parse.IndexMap.commit indexMapBegin1
  dsimp only
  rw [option_as_mut_some, bind_tc_ok_pair, option_expect0Mut1T0_some, bind_tc_ok_pair,
      vec_pop_empty, bind_tc_ok_pair]
  cases m; simp at hu; subst hu; rfl

private theorem ownerMap_commit_tx2 (om : storage.packed.OwnerMap) :
    storage.packed.OwnerMap.commit (ownerMapBegin2 om) = .ok (ownerMapBegin1 om) := by
  unfold storage.packed.OwnerMap.commit ownerMapBegin2 ownerMapBegin1
  dsimp only
  rw [vec_pop_pair _ _ (by simp; scalar_tac), bind_tc_ok_pair]
  simp only [core.option.Option.expect, Result.ofOption, alloc.vec.Vec.is_empty,
    vec_from_val, List.isEmpty, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem ownerMap_commit_tx1 (om : storage.packed.OwnerMap) (hu : om.undo = none) :
    storage.packed.OwnerMap.commit (ownerMapBegin1 om) = .ok om := by
  unfold storage.packed.OwnerMap.commit ownerMapBegin1
  dsimp only
  rw [vec_pop_singleton, bind_tc_ok_pair]
  simp only [core.option.Option.expect, Result.ofOption, alloc.vec.Vec.is_empty,
    vec_new_val, List.isEmpty, ↓reduceIte, bind_ok]
  cases om; simp at hu; subst hu; rfl

private def envCommitted : env.Environment :=
  { envTx1 with
    decls := mapCommit1 initEnv.decls,
    name_map := mapCommit1 initEnv.name_map,
    name_intern := mapCommit1 initEnv.name_intern }

private theorem quietEval_env_commit_tx2 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.env.Environment.commit_transaction envTx2) envTx1 := by
  unfold Body.Kernel.env.Environment.commit_transaction
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold env.Environment.decls_held; simp [envTx2, envTx1, initEnv, emptyMapLedger, mapLedger_held_empty, bind_ok]))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := (envTx2.decls, fun m => m))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i3527484391.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .declMap envTx2.decls)
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  apply QuietEval.bind (QuietEval.lift (storageMap_commit_tx2 _ _ _ initEnv.decls))
  apply QuietEval.bind (QuietEval.lift (v := false) (mapLedger_held_empty 1#u64))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := (envTx2.name_map, fun m => m))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i4162048881.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .nameMap envTx2.name_map)
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  exact QuietEval.lift (by
    change (do
      let m3 ← storage.Map.commit _ _ _ (mapBegin2 initEnv.name_map)
      let m4 ← storage.Map.commit _ _ _ (mapBegin2 initEnv.name_intern)
      Result.ok { envTx2 with decls := mapBegin1 initEnv.decls, name_map := m3, name_intern := m4 }) = _
    rw [storageMap_commit_tx2 _ _ _ initEnv.name_map, bind_tc_ok,
        storageMap_commit_tx2 _ _ _ initEnv.name_intern, bind_tc_ok]; rfl)

private theorem quietEval_env_commit_tx1 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.env.Environment.commit_transaction envTx1) envCommitted := by
  unfold Body.Kernel.env.Environment.commit_transaction
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold env.Environment.decls_held; simp [envTx1, initEnv, emptyMapLedger, mapLedger_held_empty, bind_ok]))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := (envTx1.decls, fun m => m))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i3527484391.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .declMap envTx1.decls)
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  apply QuietEval.bind (QuietEval.lift (storageMap_commit_tx1 _ _ _ initEnv.decls))
  apply QuietEval.bind (QuietEval.lift (v := false) (mapLedger_held_empty 1#u64))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := (envTx1.name_map, fun m => m))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i4162048881.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .nameMap envTx1.name_map)
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  exact QuietEval.lift (by
    change (do
      let m3 ← storage.Map.commit _ _ _ (mapBegin1 initEnv.name_map)
      let m4 ← storage.Map.commit _ _ _ (mapBegin1 initEnv.name_intern)
      Result.ok { envTx1 with decls := mapCommit1 initEnv.decls, name_map := m3, name_intern := m4 }) = _
    rw [storageMap_commit_tx1 _ _ _ initEnv.name_map, bind_tc_ok,
        storageMap_commit_tx1 _ _ _ initEnv.name_intern, bind_tc_ok]; rfl)

private def viewsAfterCp2 : parse.views.ModuleViews :=
  { viewsTx1 with
    modules := mapInsertEmptyTx1 0#u32 0#u32,
    ordinals_by_name := mapInsertEmptyTx1 strM 0#u32,
    names := singletonBase strM,
    parents := singletonBase (alloc.vec.Vec.new U32),
    closures := singletonBase closure0Vec,
    identities := singletonBase (some strM),
    current := none }

private def witnessInpAfterCp2 : parse.Input :=
  { witnessInpCp1 with views := viewsAfterCp2 }

private theorem quietEval_commit_checkpoint_2 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.transaction.Input.commit_checkpoint witnessInpOpened witnessCp2)
      (.Ok (), witnessInpAfterCp2) := by
  unfold Body.Kernel.parse.transaction.Input.commit_checkpoint
  apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
    unfold parse.transaction.Input.owns_checkpoint
    simp [witnessInpOpened, witnessInpCp2, witnessCp2,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]))
  simp only [witnessCp2, witnessCp1, viewsMark0, core.option.Option.is_none, Option.isNone]
  apply QuietEval.bind (QuietEval.lift (v := true) (by
    simp [parse.views.Input.in_module, witnessInpOpened, viewsEntered, core.option.Option.is_some, Option.isSome]))
  apply QuietEval.bind (QuietEval.lift (v := (witnessInpOpened, false)) rfl)
  simp only [↓reduceDIte]
  apply QuietEval.bind (a := Sum.inl ())
  · apply QuietEval.bind (a := false)
    · unfold Body.Kernel.parse.Input.in_root_view
      exact QuietEval.lift rfl
    · simp only [Bool.false_eq_true]; exact QuietEval.lift rfl
  apply QuietEval.bind (quietEval_flush_empty witnessInpOpened rfl rfl rfl)
  dsimp only
  apply QuietEval.bind (a := witnessInpOpened)
  · unfold Body.Kernel.parse.views.Input.restore_partial_definitions
    apply QuietEval.bind (QuietEval.lift (v := false) (by
      unfold parse.views.Input.has_partial_axioms
      simp [witnessInpOpened, viewsEntered, viewsTx2, viewsTx1, witnessViews1, emptyModuleViews,
        alloc.vec.Vec.is_empty]))
    simp only [Bool.false_eq_true, ↓reduceDIte]
    exact QuietEval.lift rfl
  apply QuietEval.bind quietEval_env_commit_tx2
  apply QuietEval.bind (QuietEval.lift (indexMap_commit_tx2 initIndexMap))
  apply QuietEval.bind (QuietEval.lift (indexMap_commit_tx2 initIndexMap))
  apply QuietEval.bind (QuietEval.lift (indexMap_commit_tx2 emptyIndexMap))
  apply QuietEval.bind (QuietEval.lift (v := viewsAfterCp2) (by
    unfold parse.views.ModuleViews.commit witnessInpOpened viewsEntered viewsTx2 viewsTx1
    dsimp only
    rw [storageMap_commit_inserted_tx2 _ _ _ 0#u32 0#u32, bind_ok,
        storageMap_commit_inserted_tx2 _ _ _ strM 0#u32, bind_ok,
        storageMap_commit_tx2 _ _ _ witnessViews1.artifacts, bind_ok,
        ownerMap_commit_tx2 witnessViews1.owners, bind_ok,
        storageMap_commit_tx2 _ _ _ witnessViews1.copies, bind_ok,
        storageMap_commit_tx2 _ _ _ witnessViews1.copy_of, bind_ok]
    simp only [core.option.Option.is_none, Option.isNone,
      core.option.Option.is_some, Option.isSome,
      alloc.vec.Vec.clear, bind_ok]
    unfold parse.views.ModuleViews.clear_view storage.Map.Insts.CoreDefaultDefault.default
    simp [witnessViews1, emptyModuleViews, emptyMap, emptyHashMap,
      storage.Map.impl.len, std.collections.hash.map.HashMap.len, KernelModel.FiniteMap.empty,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
      bind_ok]
    rfl))
  -- let self3 ← (clear_dependencies >>= refresh_context false)
  have hcd : parse.Input.clear_dependencies
      { witnessInpOpened with
        env := envTx1, names := indexMapBegin1 initIndexMap,
        levels := indexMapBegin1 initIndexMap, exprs := indexMapBegin1 emptyIndexMap,
        views := viewsAfterCp2 } =
      .ok { witnessInpAfterCp2 with transaction := some 2#u64 } := by
    unfold parse.Input.clear_dependencies node_memo.NodeMemo.clear
    simp [witnessInpAfterCp2, witnessInpOpened, witnessInpCp2, witnessInpCp1, witnessInp1M6, witnessInp0,
      emptyStreamMemo, alloc.vec.Vec.clear, bind_ok]
  apply QuietEval.bind (a := { witnessInpAfterCp2 with transaction := some 2#u64 })
  · apply QuietEval.bind (QuietEval.lift hcd)
    -- refresh_context false = id (envTx1 has empty decls and singleton name_map too)
    have hsp1 : ∀ text, QuietEval tls
        (Body.Kernel.parse.views.Input.spelling { witnessInpAfterCp2 with transaction := some 2#u64 } text) none := by
      intro text
      unfold Body.Kernel.parse.views.Input.spelling
      apply QuietEval.bind (QuietEval.lift (v := envTx1.name_map) rfl)
      have hget : ∃ o : Option U32,
          QuietEval tls (Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Generated.Bodies.L000_11
            envTx1.name_map text) o := by
        unfold Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Generated.Bodies.L000_11
        have hlookup : ∃ o : Option U32,
            std.collections.hash.map.HashMap.get
              (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
              (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
              rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
              (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
              envTx1.name_map.local text = Result.ok o := by
          unfold envTx1 initEnv mapBegin1 singletonMap singletonHashMap putHashMap std.collections.hash.map.HashMap.get
          simp only [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase,
            emptyHashMap, KernelModel.FiniteMap.empty, core.borrow.BorrowArc,
            Str.Insts.CoreCmpEq, Str.Insts.CoreCmpPartialEqStr.eq,
            List.filter_nil, bind_ok]
          split <;> exact ⟨_, by rw [bind_ok]⟩
        rcases hlookup with ⟨o, ho⟩
        cases o with
        | none =>
          refine ⟨none, QuietEval.bind (QuietEval.lift ho) ?_⟩
          simp only [envTx1, initEnv, mapBegin1, singletonMap, core.option.Option.is_none, Option.isNone, ↓reduceDIte]
          exact QuietEval.lift rfl
        | some val => exact ⟨some val, QuietEval.bind (QuietEval.lift ho) (QuietEval.lift rfl)⟩
      rcases hget with ⟨o, ho⟩
      apply QuietEval.bind ho
      cases o with
      | none => exact QuietEval.lift rfl
      | some val =>
        apply QuietEval.bind (a := val)
        · unfold Body.Kernel.parse.views.Input.visible_constant
          apply QuietEval.bind (QuietEval.lift (v := (0#usize : Usize)) (by
            simp [witnessInpAfterCp2, viewsAfterCp2, viewsTx1, witnessViews1, emptyModuleViews,
              storage.Map.impl.len, emptyMap, emptyHashMap, std.collections.hash.map.HashMap.len,
              KernelModel.FiniteMap.empty]; rfl))
          simp only [↓reduceDIte]; exact QuietEval.lift rfl
        simp only [↓reduceDIte]
        apply QuietEval.bind (QuietEval.lift (v := envTx1.decls) rfl)
        apply QuietEval.bind (a := false)
        · unfold Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Generated.Bodies.L000_7
          apply QuietEval.bind (a := none)
          · unfold Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Generated.Bodies.L000_7
            apply QuietEval.bind (QuietEval.lift (v := none) (by
              simp [envTx1, initEnv, mapBegin1, emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
                KernelModel.FiniteMap.empty, KernelModel.FiniteMap.search]))
            simp only [envTx1, initEnv, mapBegin1, emptyMap, core.option.Option.is_none, Option.isNone, ↓reduceDIte]
            exact QuietEval.lift rfl
          · exact QuietEval.lift rfl
        simp only [Bool.false_eq_true, ↓reduceDIte]
        exact QuietEval.lift rfl
    exact quietEval_refresh_context_empty { witnessInpAfterCp2 with transaction := some 2#u64 } hsp1 rfl
  exact QuietEval.lift (by
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl)

private theorem quietEval_commit_cp2 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint witnessInpOpened witnessCp2)
      (.Ok (), witnessInpAfterCp2) := by
  unfold Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
  apply QuietEval.bind quietEval_commit_checkpoint_2
  dsimp only
  exact QuietEval.lift rfl

private theorem quietEval_commit_cp1_with_installed {p : Nat} {tls : ThreadLocal p}
    (inst : parse.artifact.Installed) :
    ∃ inpFinal : parse.Input,
      QuietEval tls
        (Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
          { witnessInpAfterCp2 with
            views := { viewsAfterCp2 with artifacts := mapInsertEmptyTx1 0#u32 inst } }
          witnessCp1)
        (.Ok (), inpFinal) := by
  let inpIn : parse.Input :=
    { witnessInpAfterCp2 with
      views := { viewsAfterCp2 with artifacts := mapInsertEmptyTx1 0#u32 inst } }
  let viewsFinal : parse.views.ModuleViews :=
    { viewsAfterCp2 with
      modules := singletonMap 0#u32 0#u32,
      ordinals_by_name := singletonMap strM 0#u32,
      owners := emptyOwnerMap,
      artifacts := singletonMap 0#u32 inst,
      copies := emptyMap U32 (alloc.vec.Vec U32),
      copy_of := emptyMap U32 U32 }
  let inpFinal : parse.Input :=
    { inpIn with env := envCommitted, names := initIndexMap, levels := initIndexMap, exprs := emptyIndexMap, views := viewsFinal, transaction := none, dependency_undo := alloc.vec.Vec.new Usize, transaction_failed := false }
  refine ⟨inpFinal, ?_⟩
  have hcp : QuietEval tls (Body.Kernel.parse.transaction.Input.commit_checkpoint inpIn witnessCp1)
      (.Ok (), inpFinal) := by
    unfold Body.Kernel.parse.transaction.Input.commit_checkpoint
    apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
      unfold parse.transaction.Input.owns_checkpoint
      simp [inpIn, witnessInpAfterCp2, witnessInpCp1, witnessCp1,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq]))
    simp only [witnessCp1, viewsMark0, core.option.Option.is_none, Option.isNone]
    apply QuietEval.bind (QuietEval.lift (v := false) (by
      simp [parse.views.Input.in_module, inpIn, viewsAfterCp2, core.option.Option.is_some, Option.isSome]))
    apply QuietEval.bind (QuietEval.lift (v := (inpIn, false)) rfl)
    simp only [Bool.false_eq_true, ↓reduceDIte]
    apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) rfl)
    apply QuietEval.bind (quietEval_flush_empty inpIn rfl rfl rfl)
    apply QuietEval.bind (QuietEval.lift (v := inpIn) rfl)
    apply QuietEval.bind quietEval_env_commit_tx1
    apply QuietEval.bind (QuietEval.lift (indexMap_commit_tx1 initIndexMap rfl))
    apply QuietEval.bind (QuietEval.lift (indexMap_commit_tx1 initIndexMap rfl))
    apply QuietEval.bind (QuietEval.lift (indexMap_commit_tx1 emptyIndexMap rfl))
    apply QuietEval.bind (QuietEval.lift (v := viewsFinal) (by
      unfold parse.views.ModuleViews.commit inpIn viewsAfterCp2 viewsTx1 viewsFinal
      dsimp only
      rw [storageMap_commit_inserted_tx1 _ _ _ 0#u32 0#u32, bind_ok,
          storageMap_commit_inserted_tx1 _ _ _ strM 0#u32, bind_ok,
          storageMap_commit_inserted_tx1 _ _ _ 0#u32 inst, bind_ok,
          ownerMap_commit_tx1 witnessViews1.owners rfl, bind_ok,
          storageMap_commit_tx1 _ _ _ witnessViews1.copies, bind_ok,
          storageMap_commit_tx1 _ _ _ witnessViews1.copy_of, bind_ok]
      simp only [core.option.Option.is_none, Option.isNone,
        core.option.Option.is_some, Option.isSome, Bool.false_eq_true]
      rfl))
    let inpMid : parse.Input :=
      { inpIn with env := envCommitted, names := initIndexMap, levels := initIndexMap, exprs := emptyIndexMap, views := viewsFinal }
    apply QuietEval.bind (QuietEval.lift (v := inpMid) rfl)
    exact QuietEval.lift (by
      simp only [↓reduceIte, parse.views.ModuleViews.clear_unexposed_undo,
        alloc.vec.Vec.clear, bind_ok]; rfl)
  unfold Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
  apply QuietEval.bind hcp
  dsimp only
  exact QuietEval.lift rfl

private def emptyArtifactRows : parse.artifact.arena.Rows :=
  { names := alloc.vec.Vec.new U32,
    levels := alloc.vec.Vec.new U32,
    level_parameters := alloc.vec.Vec.new Bool,
    terms := alloc.vec.Vec.new U32,
    declarations := alloc.vec.Vec.new U32 }

private theorem u32_to_le_bytes_eq (x : U32) :
    (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) :=
  (WP.spec_ok (core.num.U32.to_le_bytes x)).mp (core.num.U32.to_le_bytes.step_spec x)

private theorem usize_checked_mul_zero (k : Usize) : Usize.checked_mul 0#usize k = some 0#usize := by
  have hsp := Usize.checked_mul_bv_spec 0#usize k
  cases hc : Usize.checked_mul 0#usize k with
  | none =>
    rw [hc] at hsp
    simp at hsp
  | some v =>
    rw [hc] at hsp
    exact congrArg some (uscalar_eq_of_val (by simp at hsp; exact hsp.1))

private theorem list_clone_u8 (ys : List U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) ys = .ok ⟨ys, rfl⟩ :=
  list_clone_id (fun _ _ => rfl)

private theorem mappedArtifactRows_from_owned_loop3_empty (b : alloc.vec.Vec U8) :
    storage.packed.MappedArtifactRows.from_owned_loop3
      { fst := { fst := { slice := Slice.from ([] : List U32) (by simp), i := 0 },
                 snd := { slice := Slice.from ([] : List U32) (by simp), i := 0 } },
        snd := { slice := Slice.from ([] : List (Array U8 32#usize × U32)) (by simp), i := 0 } } b = .ok b := by
  rw [storage.packed.MappedArtifactRows.from_owned_loop3.eq_def]
  have hz1 : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter U32)
      (core.iter.traits.iterator.IteratorSliceIter U32)
      { fst := { slice := Slice.from ([] : List U32) (by simp), i := 0 },
        snd := { slice := Slice.from ([] : List U32) (by simp), i := 0 } } =
      .ok (none, { fst := { slice := Slice.from ([] : List U32) (by simp), i := 0 },
                   snd := { slice := Slice.from ([] : List U32) (by simp), i := 0 } }) := by
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    simp [core.slice.iter.IteratorSliceIter.next,
      Slice.len, Slice.from_val, bind_ok]
  have hz2 : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.iter.traits.iterator.IteratorSliceIter U32)
        (core.iter.traits.iterator.IteratorSliceIter U32))
      (core.iter.traits.iterator.IteratorSliceIter (Array U8 32#usize × U32))
      { fst := { fst := { slice := Slice.from ([] : List U32) (by simp), i := 0 },
                 snd := { slice := Slice.from ([] : List U32) (by simp), i := 0 } },
        snd := { slice := Slice.from ([] : List (Array U8 32#usize × U32)) (by simp), i := 0 } } =
      .ok (none, { fst := { fst := { slice := Slice.from ([] : List U32) (by simp), i := 0 },
                            snd := { slice := Slice.from ([] : List U32) (by simp), i := 0 } },
                   snd := { slice := Slice.from ([] : List (Array U8 32#usize × U32)) (by simp), i := 0 } }) := by
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    simp only []
    rw [hz1, bind_tc_ok_pair]
  rw [hz2, bind_tc_ok_pair]

private theorem mappedArtifactRows_from_owned_empty :
    ∃ mar : parse.artifact.InstalledRows,
      storage.packed.MappedArtifactRows.from_owned
        (Slice.from ([] : List U32) (by simp))
        (Slice.from ([] : List U32) (by simp))
        (Slice.from ([] : List Bool) (by simp))
        (Slice.from ([] : List U32) (by simp))
        (Slice.from ([] : List U32) (by simp))
        (Slice.from ([] : List U32) (by simp))
        (Slice.from ([] : List (Array U8 32#usize × U32)) (by simp))
        1#usize 1#usize 0#usize = .ok mar := by
  unfold storage.packed.MappedArtifactRows.from_owned
  have h1000 := usize_max_ge_1000
  have h0mul : ∀ (h0 : 0 < 2 ^ UScalarTy.Usize.numBits) (k : Usize),
      Usize.checked_mul (Usize.ofNatCore 0 h0) k = some 0#usize := fun _ k => usize_checked_mul_zero k
  have hadd0 : Usize.checked_add 16#usize 0#usize = some 16#usize :=
    usize_checked_add_eq (a := 16#usize) (b := 0#usize) (c := 16#usize) (by scalar_tac)
  have htf0 : ∀ (h0 : 0 < 2 ^ UScalarTy.Usize.numBits),
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Usize.ofNatCore 0 h0) = .ok (.Ok 0#u32) :=
    fun _ => try_from_u32_usize_zero
  have hloop0 : ∀ b, storage.packed.MappedArtifactRows.from_owned_loop0
      { slice := Slice.from ([] : List U32) (by simp), i := 0 } b = .ok b := by
    intro b; rw [storage.packed.MappedArtifactRows.from_owned_loop0.eq_def]
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Slice.from_val, bind_ok]
  have hloop1 : ∀ b, storage.packed.MappedArtifactRows.from_owned_loop1
      { fst := { slice := Slice.from ([] : List U32) (by simp), i := 0 },
        snd := { slice := Slice.from ([] : List Bool) (by simp), i := 0 } } b = .ok b := by
    intro b; rw [storage.packed.MappedArtifactRows.from_owned_loop1.eq_def]
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Slice.from_val, bind_ok]
  have hloop2 : ∀ b, storage.packed.MappedArtifactRows.from_owned_loop2
      { slice := Slice.from ([] : List U32) (by simp), i := 0 } b = .ok b := by
    intro b; rw [storage.packed.MappedArtifactRows.from_owned_loop2.eq_def]
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Slice.from_val, bind_ok]
  have hstep : ∀ (v : alloc.vec.Vec U8) (u : U32), v.val.length ≤ 20 →
      ∃ v' : alloc.vec.Vec U8,
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U32.to_le_bytes u)) = .ok v' ∧
        v'.val.length = v.val.length + 4 := by
    intro v u hv
    have h4 : (core.num.U32.to_le_bytes u).val.length = 4 := (core.num.U32.to_le_bytes u).property
    have hfit : v.val.length + 4 ≤ Usize.max := by omega
    refine ⟨alloc.vec.Vec.from (v.val ++ (core.num.U32.to_le_bytes u).val) (by simp only [List.length_append, h4]; exact hfit), ?_, ?_⟩
    · unfold alloc.vec.Vec.extend_from_slice
      have h4s : (Array.to_slice (core.num.U32.to_le_bytes u)).val.length = 4 := by
        simp [Array.to_slice]
      have hle : v.length + (Array.to_slice (core.num.U32.to_le_bytes u)).length ≤ Usize.max := by
        simp only [alloc.vec.Vec.length, Slice.length, h4s]; exact hfit
      rw [dite_eq_left_of_eq_true (eq_true hle)]
      simp only [list_clone_u8, Array.to_slice, Slice.from_val, bind_tc_ok]
    · simp only [vec_from_val, List.length_append, h4]
  obtain ⟨b1, hb1, hl1⟩ := hstep (alloc.vec.Vec.new U8) 0#u32 (by simp [])
  obtain ⟨b2, hb2, hl2⟩ := hstep b1 0#u32 (by simp [] at hl1; omega)
  obtain ⟨b3, hb3, hl3⟩ := hstep b2 0#u32 (by simp [] at hl1; omega)
  obtain ⟨b4, hb4, hl4⟩ := hstep b3 0#u32 (by simp [] at hl1; omega)
  simp only [Slice.len, Slice.from_val, List.length_nil, massert, ↓reduceIte,
    h0mul, hadd0, htf0, Result.ofOption, core.option.Option.expect, core.option.Option.and_then,
    storage.packed.MappedArtifactRows.from_owned.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    storage.packed.MappedArtifactRows.from_owned.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    storage.packed.MappedArtifactRows.from_owned.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.result.Result.expect, core.slice.Slice.iter,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    alloc.vec.Vec.with_capacity, alloc.vec.Vec.len,
    lift, hb1, hb2, hb3, hb4, bind_ok,
    hloop0, hloop1, hloop2, mappedArtifactRows_from_owned_loop3_empty]
  exact ⟨_, rfl⟩

private theorem quietEval_installedRows_from_owned_empty {p : Nat} {tls : ThreadLocal p} :
    ∃ mar : parse.artifact.InstalledRows,
      QuietEval tls
        (Body.Kernel.parse.artifact.InstalledRows.from_owned witnessInpAfterCp2 emptyArtifactRows
          (Slice.from [] (by simp))) mar := by
  obtain ⟨mar, hmar_core⟩ := mappedArtifactRows_from_owned_empty
  have hpure :
      (have s := emptyArtifactRows.names.deref;
      have s1 := emptyArtifactRows.levels.deref;
      have s2 := emptyArtifactRows.level_parameters.deref;
      have s3 := emptyArtifactRows.terms.deref;
      have s4 := emptyArtifactRows.declarations.deref;
      have s5 := (alloc.vec.Vec.new U32).deref;
      do
      let a ← env.Environment.impl.names witnessInpAfterCp2.env
      let i1 ← a.len
      let i2 ← witnessInpAfterCp2.t.u.levels.len
      let s6 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref witnessInpAfterCp2.t
      let i3 ← s6.node_len
      let mar ← storage.packed.MappedArtifactRows.from_owned s s1 s2 s3 s4 s5 (Slice.from [] (by simp)) i1 i2 i3
      Result.ok mar) = .ok mar := by
    have hna : verified_arena.Arena.len frozenNamesInit = .ok 1#usize := arena_len_frozenNamesInit
    have hlv : verified_arena.Arena.len frozenUniversesInit.levels = .ok 1#usize := arena_len_frozenUniv
    have hnd : scope_backend.Storage.node_len emptyStorage = .ok 0#usize := by
      unfold scope_backend.Storage.node_len emptyStorage; exact arena_len_empty _
    dsimp only
    simp only [witnessInpAfterCp2, witnessInpCp1, envTx1, frozenTermsInit, initTerms,
      env.Environment.impl.names, term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
      emptyArtifactRows, alloc.vec.Vec.deref, vec_new_val,
      hna, hlv, hnd, hmar_core, bind_tc_ok]
  refine ⟨mar, ?_⟩
  unfold Body.Kernel.parse.artifact.InstalledRows.from_owned
  apply QuietEval.bind (a := alloc.vec.Vec.new U32)
  · unfold Body.Kernel.parse.artifact.InstalledRows.from_owned_loop
    apply QuietEval.ofMutual
    have hnotlt : ¬ ((0#usize : Usize) < emptyArtifactRows.declarations.len) := by
      simp [emptyArtifactRows, alloc.vec.Vec.len]
    rw [dite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
    exact MQuietEval.lift (by simp [alloc.vec.Vec.with_capacity])
  · exact QuietEval.lift hpure

/-! ### Step 3 (`commit_module_artifact`) and Step 4 (`import_module_artifact`) -/

@[expose] public def witnessBytesVec : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from witnessBytesU8 witnessBytesU8_fits

private theorem writer_count_eq (w : parse.artifact.wire.Writer) (n : Usize) (u : U32)
    (htf : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = .ok (.Ok u))
    (hfit : w.bytes.val.length + 4 ≤ Usize.max) :
    parse.artifact.wire.Writer.count w n =
      .ok (.Ok (), { bytes := alloc.vec.Vec.from (w.bytes.val ++ (core.num.U32.to_le_bytes u).val) (by
        have h4 : (core.num.U32.to_le_bytes u).val.length = 4 := (core.num.U32.to_le_bytes u).property
        simp [h4]; exact hfit) }) := by
  unfold parse.artifact.wire.Writer.count parse.artifact.wire.index32 parse.artifact.wire.Writer.u32
  rw [htf]
  simp only [core.result.Result.map_err, lift, alloc.vec.Vec.extend_from_slice,
    Array.to_slice, bind_ok]
  have h4 : (core.num.U32.to_le_bytes u).val.length = 4 := (core.num.U32.to_le_bytes u).property
  rw [dite_eq_left_of_eq_true (eq_true (by simp [h4]; exact hfit))]
  simp only [list_clone_u8, Slice.from_val, bind_ok, bind_tc_ok]

private theorem writer_extend_eq {xs ys : List U8} {hx : xs.length ≤ Usize.max} {hy : ys.length ≤ Usize.max}
    (hxy : xs.length + ys.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8
      (alloc.vec.Vec.from xs hx) (Slice.from ys hy) =
      .ok (alloc.vec.Vec.from (xs ++ ys) (by simp; exact hxy)) := by
  unfold alloc.vec.Vec.extend_from_slice
  have hle : (alloc.vec.Vec.from xs hx).val.length + (Slice.from ys hy).val.length ≤ Usize.max := by
    simp only [vec_from_val, Slice.from_val]; exact hxy
  rw [dite_eq_left_of_eq_true (eq_true hle)]
  simp only [list_clone_u8, vec_from_val, Slice.from_val, bind_tc_ok]

private theorem magic_len : parse.artifact.wire.MAGIC.val.length = 19 := by
  unfold parse.artifact.wire.MAGIC; rfl

private theorem ver_le_bytes :
    (core.num.U32.to_le_bytes parse.artifact.wire.VERSION).val = [2#u8, 0#u8, 0#u8, 0#u8] := by
  rw [u32_to_le_bytes_eq]; unfold parse.artifact.wire.VERSION; simp [BitVec.toLEBytes]; decide

private theorem u32_1_le_bytes :
    (core.num.U32.to_le_bytes 1#u32).val = [1#u8, 0#u8, 0#u8, 0#u8] := by
  rw [u32_to_le_bytes_eq]; simp [BitVec.toLEBytes]; decide

private theorem u32_0_le_bytes :
    (core.num.U32.to_le_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
  rw [u32_to_le_bytes_eq]; simp [BitVec.toLEBytes]; decide

private def witnessManifestBytes : List U8 :=
  parse.artifact.wire.MAGIC.val ++ [2#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 32 0#u8 ++
    [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 77#u8] ++ List.replicate 8 0#u8

private theorem witnessManifestBytes_len : witnessManifestBytes.length = 69 := by
  simp only [witnessManifestBytes, List.length_append, magic_len, List.length_replicate,
    List.length_cons, List.length_nil]

private theorem witnessManifestBytes_fits : witnessManifestBytes.length ≤ Usize.max := by
  have := witnessManifestBytes_len; have := usize_max_ge_1000; omega

private def witnessTablesBytes : List U8 :=
  parse.artifact.wire.MAGIC.val ++ [2#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 32 0#u8 ++
    [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 77#u8] ++ List.replicate 16 0#u8

private theorem witnessTablesBytes_len : witnessTablesBytes.length = 77 := by
  simp only [witnessTablesBytes, List.length_append, magic_len, List.length_replicate,
    List.length_cons, List.length_nil]

private theorem witnessTablesBytes_fits : witnessTablesBytes.length ≤ Usize.max := by
  have := witnessTablesBytes_len; have := usize_max_ge_1000; omega

private theorem vec_from_eq {T : Type} {xs ys : List T} {hx : xs.length ≤ Usize.max} {hy : ys.length ≤ Usize.max}
    (h : xs = ys) : alloc.vec.Vec.from xs hx = alloc.vec.Vec.from ys hy := by
  subst h; rfl

private theorem vec_push_u8_eq (v : alloc.vec.Vec U8) (b : U8) (hv : v.val.length < Usize.max) :
    alloc.vec.Vec.push v b = .ok (alloc.vec.Vec.from (v.val.concat b) (by simp only [List.length_concat]; omega)) := by
  unfold alloc.vec.Vec.push
  have hcond : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true :=
    (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (Nat.succ_le_of_lt hv)))
  rw [dite_eq_left_of_eq_true (eq_true hcond)]

private def witnessManifestPrefixBytes : List U8 :=
  parse.artifact.wire.MAGIC.val ++ [2#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 32 0#u8 ++ [0#u8]

private theorem witnessManifestPrefixBytes_len : witnessManifestPrefixBytes.length = 56 := by
  simp only [witnessManifestPrefixBytes, List.length_append, magic_len, List.length_replicate,
    List.length_cons, List.length_nil]

private theorem witnessManifestPrefixBytes_fits : witnessManifestPrefixBytes.length ≤ Usize.max := by
  have := witnessManifestPrefixBytes_len; have := usize_max_ge_1000; omega

private theorem manifest_write_prefix
    (k : parse.artifact.wire.Writer → Result (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.wire.Writer)) :
    (Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new U8) parse.artifact.wire.MAGIC) fun v =>
     Std.bind (parse.artifact.wire.Writer.u32 { bytes := v } parse.artifact.wire.VERSION) fun w1 =>
     Std.bind (lift (Array.to_slice witnessToolchainArr)) fun s =>
     Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w1.bytes s) fun v2 =>
     Std.bind (parse.artifact.wire.Writer.byte { bytes := v2 } 0#u8) fun w2 =>
     k w2) =
      k { bytes := alloc.vec.Vec.from witnessManifestPrefixBytes witnessManifestPrefixBytes_fits } := by
  have h1000 := usize_max_ge_1000
  have hmagic_len := magic_len
  have hver_le := ver_le_bytes
  have h32 : (32#usize).val = 32 := rfl
  unfold parse.artifact.wire.Writer.u32 parse.artifact.wire.Writer.byte
  simp only [Array.to_slice, lift, bind_ok]
  have hmagic_sf : parse.artifact.wire.MAGIC = Slice.from parse.artifact.wire.MAGIC.val (by omega) :=
    slice_ext (by simp only [Slice.from_val])
  rw [show alloc.vec.Vec.new U8 = alloc.vec.Vec.from [] (by simp) from rfl]
  conv_lhs => rw [hmagic_sf]
  rw [writer_extend_eq, bind_ok]
  swap; · simp only [List.length_nil, hmagic_len]; omega
  simp only [List.nil_append]
  rw [writer_extend_eq, bind_ok, bind_ok]
  swap; · simp only [hmagic_len, hver_le, List.length_cons, List.length_nil]; omega
  rw [writer_extend_eq, bind_ok]
  swap; · simp only [List.length_append, hmagic_len, hver_le, List.length_cons, List.length_nil, Array.property, h32]; omega
  rw [vec_push_u8_eq _ _ (by simp only [vec_from_val, List.length_append, hmagic_len, hver_le, List.length_cons, List.length_nil, Array.property, h32]; omega), bind_ok, bind_ok]
  have hveq : ∀ h1 h2, alloc.vec.Vec.from ((alloc.vec.Vec.from ((parse.artifact.wire.MAGIC.val ++ (core.num.U32.to_le_bytes parse.artifact.wire.VERSION).val) ++ witnessToolchainArr.val) h1).val.concat 0#u8) h2 =
      alloc.vec.Vec.from witnessManifestPrefixBytes witnessManifestPrefixBytes_fits := fun h1 h2 => by
    apply vec_from_eq
    have htc_val : witnessToolchainArr.val = List.replicate 32 0#u8 := by
      simp only [witnessToolchainArr, Array.make, Array.from_val]
    simp only [witnessManifestPrefixBytes, vec_from_val, hver_le, htc_val, List.concat_eq_append]
  rw [hveq]

private theorem manifest_write_witness :
    parse.artifact.manifest.write { bytes := alloc.vec.Vec.new U8 }
      strM witnessToolchainArr .Source
      (alloc.vec.Vec.deref emptyResolvedImports.modules)
      (alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.sync.Arc parse.artifact.Installed))) =
      .ok (.Ok (), { bytes := alloc.vec.Vec.from witnessManifestBytes witnessManifestBytes_fits }) := by
  have h1000 := usize_max_ge_1000
  have htf0 := try_from_u32_usize_zero
  have htf1 := try_from_u32_usize_one
  have h1_le := u32_1_le_bytes
  have h0_le := u32_0_le_bytes
  have h56 := witnessManifestPrefixBytes_len
  unfold parse.artifact.manifest.write
  have hstrM_bytes : core.str.Str.as_bytes strM = .ok (Slice.from [77#u8] (by simp only [List.length_cons, List.length_nil]; omega)) := by
    unfold strM Leap.Statement.stringToStr core.str.Str.as_bytes
    exact congrArg Result.ok (slice_from_eq (show List.map (fun b => UScalar.ofNatCore b.toNat (UInt8.toNat_lt b)) "M".toUTF8.data.toList = [77#u8] by decide))
  have hwi_loop : ∀ w, parse.artifact.manifest.write_imports_loop
      (Slice.from ([] : List (alloc.sync.Arc parse.artifact.Installed)) (by simp)) w 0#usize = .ok (.inr w) := by
    intro w; rw [parse.artifact.manifest.write_imports_loop.eq_def]
    simp [Slice.len, Slice.from_val]
  dsimp only
  simp only [bind_ok]
  rw [manifest_write_prefix]
  unfold parse.artifact.wire.Writer.blob parse.artifact.manifest.write_imports
  simp only [alloc.vec.Vec.deref, emptyResolvedImports, vec_new_val, hstrM_bytes, bind_ok]
  have hlen77 : (Slice.from [77#u8] (by simp only [List.length_cons, List.length_nil]; omega)).len = 1#usize := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len, Slice.from_val, List.length_cons, List.length_nil]; rfl
  have hempty_deref : (Slice.from ([] : List (alloc.sync.Arc parse.artifact.Installed)) (by simp)).len = 0#usize := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len, Slice.from_val, List.length_nil]; rfl
  rw [hlen77, writer_count_eq _ 1#usize 1#u32 htf1 (by simp only [vec_from_val, h56]; omega), bind_tc_ok_pair]
  dsimp only
  rw [writer_extend_eq, bind_ok]
  swap; · simp only [vec_from_val, List.length_append, h56, h1_le, List.length_cons, List.length_nil]; omega
  rw [bind_tc_ok_pair]
  dsimp only
  have hwc0 : (alloc.vec.Vec.with_capacity (alloc.sync.Arc parse.artifact.Installed) 0#usize).val = [] := rfl
  simp only [hwc0]
  rw [hempty_deref, writer_count_eq _ 0#usize 0#u32 htf0 (by simp only [vec_from_val, List.length_append, h56, h1_le, List.length_cons, List.length_nil]; omega), bind_tc_ok_pair]
  dsimp only
  rw [hwi_loop, bind_ok]
  dsimp only
  rw [bind_tc_ok_pair]
  dsimp only
  rw [writer_count_eq _ 0#usize 0#u32 htf0 (by simp only [vec_from_val, List.length_append, h56, h1_le, h0_le, List.length_cons, List.length_nil]; omega), bind_tc_ok_pair]
  dsimp only
  rw [hwi_loop, bind_ok]
  dsimp only
  congr 1; congr 1; congr 1; apply vec_from_eq
  simp only [witnessManifestPrefixBytes, witnessManifestBytes, vec_from_val, h1_le, h0_le,
    List.append_assoc]
  congr 1

private def witnessEnc0 : parse.artifact.arena.Encoder :=
  { input := witnessInpAfterCp2, rows := emptyArtifactRows,
    declarations := emptyHashMap U32 parse.artifact.wire.Row,
    module := 0#u32,
    imported := alloc.vec.Vec.new (alloc.sync.Arc parse.artifact.Installed),
    import_slots := emptyHashMap U32 U32,
    addresses := none,
    referenced_addresses := alloc.vec.Vec.new (Array U8 32#usize × U32),
    name_ids := emptyHashMap U32 U32,
    level_ids := emptyHashMap U32 U32,
    term_ids := emptyHashMap U32 U32,
    term_keys := emptyHashMap expr_ast.Node U32,
    names := { bytes := alloc.vec.Vec.new U8 },
    levels := { bytes := alloc.vec.Vec.new U8 },
    terms := { bytes := alloc.vec.Vec.new U8 } }

private theorem write_tables_witness :
    parse.artifact.arena.Encoder.write_tables witnessEnc0
      { bytes := alloc.vec.Vec.from witnessManifestBytes witnessManifestBytes_fits } =
      .ok (.Ok (), { bytes := alloc.vec.Vec.from witnessTablesBytes witnessTablesBytes_fits }) := by
  have h1000 := usize_max_ge_1000
  have htf0 := try_from_u32_usize_zero
  have h0_le := u32_0_le_bytes
  have h69 := witnessManifestBytes_len
  unfold parse.artifact.arena.Encoder.write_tables
  simp only [witnessEnc0, emptyArtifactRows, alloc.vec.Vec.len, alloc.vec.Vec.deref, vec_new_val, List.length_nil]
  have h0u : ∀ h0, Usize.ofNatCore 0 h0 = 0#usize := fun _ => rfl
  simp only [h0u]
  rw [writer_count_eq _ 0#usize 0#u32 htf0 (by simp only [vec_from_val, h69]; omega), bind_tc_ok_pair]
  rw [writer_extend_eq, bind_ok]
  swap; · simp only [vec_from_val, List.length_append, h69, h0_le, List.length_cons, List.length_nil]; omega
  rw [writer_count_eq _ 0#usize 0#u32 htf0 (by simp only [vec_from_val, List.length_append, h69, h0_le, List.length_cons, List.length_nil]; omega), bind_tc_ok_pair]
  rw [writer_extend_eq, bind_ok]
  swap; · simp only [vec_from_val, List.length_append, h69, h0_le, List.length_cons, List.length_nil]; omega
  dsimp only
  congr 1; congr 1; congr 1; apply vec_from_eq
  simp only [witnessManifestBytes, witnessTablesBytes, vec_from_val, h0_le,
    List.append_nil, List.append_assoc]
  congr 1

private theorem quietEval_encode_empty_witness {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls
      (Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Generated.Bodies.L051_0
        witnessInpAfterCp2 witnessRawModule .Source emptyResolvedImports
        (Slice.from [] (by simp)) ())
      (.Ok ({ bytes := witnessBytesVec, hash := witnessHashArr },
        emptyArtifactRows, alloc.vec.Vec.new (Array U8 32#usize × U32))) := by
  have h1000 := usize_max_ge_1000
  have hnotlt0 : ¬ ((0#usize : Usize) < 0#usize) := by decide
  have htf0 : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from 0#usize = .ok (.Ok 0#u32) :=
    try_from_u32_usize_zero
  let enc0 : parse.artifact.arena.Encoder := witnessEnc0
  let dir0 : parse.artifact.wire.Writer :=
    { bytes := alloc.vec.Vec.from ([] ++ (core.num.U32.to_le_bytes 0#u32).val) (by
        have h4 : (core.num.U32.to_le_bytes 0#u32).val.length = 4 := (core.num.U32.to_le_bytes 0#u32).property
        simp only [List.length_append, List.length_nil, h4]; omega) }
  have hmanifest := manifest_write_witness
  have hwt := write_tables_witness
  -- Unfold Body.Kernel.parse.artifact.encode
  unfold Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Generated.Bodies.L051_0
  apply QuietEval.bind (QuietEval.lift (v := emptyHashMap U32 parse.artifact.wire.Row) (by
    simp [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok]; rfl))
  apply QuietEval.bind (QuietEval.lift (v := emptyHashMap U32 (Array U8 32#usize × U32)) (by
    simp [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok]; rfl))
  unfold Body.Kernel.parse.artifact.encode_loop0.i2540487936.LeapRefinement.Host.Generated.Bodies.L051_0
  apply QuietEval.ofMutual
  simp only [Slice.len, Slice.from_val, List.length_nil]
  apply MQuietEval.bind (MQuietEval.lift (v := enc0) (by
    unfold parse.artifact.arena.Encoder.new parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default
      parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default
    simp [enc0, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]; rfl))
  apply MQuietEval.bind (MQuietEval.lift (v := ({ bytes := alloc.vec.Vec.new U8 } : parse.artifact.wire.Writer)) (by
    simp only [parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]))
  apply MQuietEval.bind (MQuietEval.lift (v := ({ bytes := alloc.vec.Vec.new U8 } : parse.artifact.wire.Writer)) (by
    simp only [parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]))
  apply MQuietEval.bind (MQuietEval.lift (v := (.Ok (), dir0)) (by
    have h0u : ∀ h0, Usize.ofNatCore 0 h0 = 0#usize := fun _ => rfl
    simp only [h0u]
    exact writer_count_eq { bytes := alloc.vec.Vec.new U8 } 0#usize 0#u32 htf0 (by simp only [vec_new_val, List.length_nil]; omega)))
  dsimp only
  apply MQuietEval.bind (MQuietEval.ofBody (v := Sum.inr ({ bytes := witnessBytesVec, hash := witnessHashArr }, emptyArtifactRows, alloc.vec.Vec.new (Array U8 32#usize × U32))) (by
    unfold Body.Kernel.parse.artifact.encode_loop0_loop0.i2869485258.LeapRefinement.Host.Generated.Bodies.L051_0
    apply QuietEval.ofMutual
    simp only [Slice.len, Slice.from_val, List.length_nil]
    exact MQuietEval.lift (by
      have h0_le := u32_0_le_bytes
      have h77 := witnessTablesBytes_len
      have h0u : ∀ h0, Usize.ofNatCore 0 h0 = 0#usize := fun _ => rfl
      have hmn : witnessRawModule.name = strM := rfl
      have hmt : witnessRawModule.toolchain = witnessToolchainArr := rfl
      have hei : enc0.imported = alloc.vec.Vec.new (alloc.sync.Arc parse.artifact.Installed) := rfl
      simp only [parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]
      rw [hmn, hmt, hei, hmanifest, bind_tc_ok_pair]
      have hwt_enc : enc0.write_tables = witnessEnc0.write_tables := rfl
      rw [hwt_enc, hwt, bind_tc_ok_pair]
      dsimp only
      simp only [dir0, alloc.vec.Vec.deref, vec_from_val]
      rw [writer_extend_eq, bind_ok]
      swap; · simp only [List.length_append, List.length_nil, h77, h0_le, List.length_cons]; omega
      unfold parse.artifact.arena.Encoder.write_terms
      simp only [enc0, witnessEnc0, emptyArtifactRows, alloc.vec.Vec.len, alloc.vec.Vec.deref, vec_new_val, List.length_nil, h0u]
      rw [writer_count_eq _ 0#usize 0#u32 htf0 (by simp only [vec_from_val, List.length_append, List.length_nil, h77, h0_le, List.length_cons]; omega), bind_tc_ok_pair]
      rw [writer_extend_eq, bind_ok]
      swap; · simp only [vec_from_val, List.length_append, List.length_nil, h77, h0_le, List.length_cons]; omega
      dsimp only
      rw [bind_tc_ok_pair]
      dsimp only
      rw [writer_extend_eq, bind_ok]
      swap; · simp only [vec_from_val, List.length_append, List.length_nil, h77, h0_le, List.length_cons]; omega
      have hbytes_list :
          (((witnessTablesBytes ++ ([] ++ (core.num.U32.to_le_bytes 0#u32).val)) ++
            (core.num.U32.to_le_bytes 0#u32).val) ++ []) ++ [] = witnessBytesU8 := by
        have hmagic_bytes : parse.artifact.wire.MAGIC.val =
            [108#u8, 101#u8, 97#u8, 112#u8, 45#u8, 107#u8, 101#u8, 114#u8, 110#u8, 101#u8, 108#u8,
             45#u8, 115#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8, 110#u8] := by
          unfold parse.artifact.wire.MAGIC; rfl
        simp only [witnessTablesBytes, witnessBytesU8, h0_le, hmagic_bytes,
          List.nil_append, List.append_nil, List.append_assoc]
        congr 1
      simp only [vec_from_val, hbytes_list]
      unfold parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher.hash
        parse.artifact.io.section_hash witnessHashArr witnessBytesVec
      simp only [bind_ok])))
  exact MQuietEval.lift rfl

private theorem partialEqArray_u8_ne_self (a : Array U8 32#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq
  simp only [↓reduceIte, bind_tc_ok]
  have hall : ∀ (xs : List U8),
      List.allM (fun x : U8 × U8 => Result.ok (decide (¬core.cmp.impls.PartialEqU8.ne x.1 x.2 = true)))
        (List.zip xs xs) = .ok true := by
    intro xs
    induction xs with
    | nil => simp [List.allM_nil]; rfl
    | cons x xs ih =>
      simp only [List.zip_cons_cons, List.allM_cons, core.cmp.impls.PartialEqU8.ne,
        bind_tc_ok]
      exact ih
  rw [hall a.val, bind_tc_ok]; rfl

private theorem partialEqSlice_u8_ne_self (s : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s = .ok false := by
  unfold core.cmp.impls.PartialEqShared.ne Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEq.ne.default
    core.slice.cmp.PartialEqSlice.eq
  simp only [↓reduceIte, bind_tc_ok]
  have hall : ∀ (xs : List U8),
      List.allM (fun x : U8 × U8 => Result.ok (decide (¬core.cmp.impls.PartialEqU8.ne x.1 x.2 = true)))
        (List.zip xs xs) = .ok true := by
    intro xs
    induction xs with
    | nil => simp [List.allM_nil]; rfl
    | cons x xs ih =>
      simp only [List.zip_cons_cons, List.allM_cons, core.cmp.impls.PartialEqU8.ne,
        bind_tc_ok]
      exact ih
  rw [hall s.val, bind_tc_ok]; rfl

private theorem qdeval_commit_module_artifact {p : Nat} {tls : ThreadLocal p} :
    ∃ inpFinal : parse.Input,
      QDEval tls 2
        (Body.Kernel.parse.artifact.io.Input.commit_module_artifact
          witnessInpOpened witnessModCp witnessRawModule .Source)
        (.Ok { bytes := witnessBytesVec, hash := witnessHashArr }, inpFinal) 2 := by
  obtain ⟨mar, hmar⟩ := quietEval_installedRows_from_owned_empty (tls := tls)
  let inst : parse.artifact.Installed :=
    { «name» := strM, hash := witnessHashArr, toolchain := witnessToolchainArr,
      provenance := .Source, direct := emptyResolvedImports.direct, rows := mar }
  obtain ⟨inpFinal, hcp1⟩ := quietEval_commit_cp1_with_installed (tls := tls) inst
  refine ⟨inpFinal, QDEval.of_quiet ?_⟩
  unfold Body.Kernel.parse.artifact.io.Input.commit_module_artifact
    Body.Kernel.parse.artifact.Input.commit_hashed_artifact.i39615072.LeapRefinement.Host.Generated.Bodies.L051_0
  apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
    simp [parse.Input.ensure_publishes, witnessInpOpened, witnessInpCp2, witnessInpCp1,
      witnessInp1M6, witnessInp0]))
  apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
    unfold parse.transaction.Input.owns_checkpoint
    simp [witnessInpOpened, witnessInpCp2, witnessModCp, witnessCp2,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]))
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    exact partialEqArray_u8_ne_self witnessToolchainArr))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- artifact_commit_imports
  apply QuietEval.bind (a := .Ok emptyResolvedImports)
  · unfold Body.Kernel.parse.artifact.Input.artifact_commit_imports
    apply QuietEval.bind (a := true)
    · unfold Body.Kernel.parse.views.Input.current_module_is
      unfold Body.Kernel.parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      apply QuietEval.bind (a := some 0#u32)
      · unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_6
        apply QuietEval.bind (QuietEval.lift (v := some 0#u32) (by
          simpa [witnessRawModule, witnessInpOpened, viewsEntered, mapInsertEmptyTx2] using
            hashMap_get_singleton _ _ 0#u32 0#u32 (u32_eq_self 0#u32)))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq])
    simp only [↓reduceDIte]
    apply QuietEval.bind (a := some strM)
    · unfold Body.Kernel.parse.views.Input.native_module_name
      apply QuietEval.bind (a := some strM)
      · unfold Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Generated.Bodies.L000_6
        apply QuietEval.bind (QuietEval.lift (v := some strM) (by
          simpa [witnessRawModule, witnessInpOpened, viewsEntered, viewsTx2, viewsTx1, witnessViews1, singletonMap] using
            hashMap_get_singleton _ _ 0#u32 strM (u32_eq_self 0#u32)))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by
          simp [core.option.Option.map,
            alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once])
    apply QuietEval.bind (QuietEval.lift (v := false) (by
      simp [witnessRawModule, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        Str.Insts.CoreCmpPartialEqStr.eq]))
    simp only [Bool.false_eq_true, ↓reduceDIte]
    apply QuietEval.bind (quietEval_resolveImports_empty witnessInpOpened)
    exact QuietEval.lift (by
      simp [emptyResolvedImports, witnessInpOpened, viewsEntered, viewsTx2, viewsTx1, witnessViews1,
        emptyModuleViews, alloc.vec.partial_eq.PartialEqVec.ne,
        alloc.vec.Vec.with_capacity, pure, bind_ok])
  -- mem.take installed_blocks = ([], [])
  apply QuietEval.bind (QuietEval.lift (v := (alloc.vec.Vec.new (alloc.vec.Vec U32), alloc.vec.Vec.new (alloc.vec.Vec U32))) (by
    simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, witnessInpOpened,
      viewsEntered, viewsTx2, viewsTx1, witnessViews1, emptyModuleViews]))
  -- commit_artifact_checkpoint witnessCp2
  apply QuietEval.bind quietEval_commit_cp2
  dsimp only
  -- encode
  apply QuietEval.bind quietEval_encode_empty_witness
  dsimp only
  -- InstalledRows.from_owned
  apply QuietEval.bind hmar
  -- ArcStr.from strM, Arc.new inst
  apply QuietEval.bind (QuietEval.lift (v := strM) rfl)
  apply QuietEval.bind (QuietEval.lift (v := inst) rfl)
  -- artifacts.insert 0#u32 inst
  apply QuietEval.bind (a := mapInsertEmptyTx1 0#u32 inst)
  · unfold Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Generated.Bodies.L006_3
    apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) (by
      simp [witnessInpAfterCp2, viewsAfterCp2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin1, emptyMap,
        core.option.Option.is_none]))
    dsimp only
    simp only [witnessInpAfterCp2, viewsAfterCp2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin1, emptyMap,
      core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceDIte]
    apply QuietEval.bind (QuietEval.lift (v := 0#usize) rfl)
    exact QuietEval.lift (by
      simp only [
        core.option.Option.as_ref, core.option.Option.map,
        storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once,
        bind_ok, bind_tc_ok]
      rw [hashSet_remove_empty _ _ _, bind_tc_ok_pair,
          hashMap_insert_empty _ _ _ _, bind_tc_ok_pair,
          option_as_mut_some, bind_tc_ok_pair,
          option_unwrapMut0T0_some, bind_tc_ok_pair,
          vec_push_empty, bind_ok]; rfl)
  -- commit_artifact_checkpoint witnessCp1
  apply QuietEval.bind hcp1
  exact QuietEval.lift rfl

private theorem reader_bytes_eq (n : Usize) (pre suf : List U8) (hn : n.val = pre.length)
    (hpre : pre.length ≤ Usize.max) (hsuf : suf.length ≤ Usize.max)
    (hall : (pre ++ suf).length ≤ Usize.max) :
    parse.artifact.wire.Reader.bytes
      { remaining := Slice.from (pre ++ suf) hall } n =
      .ok (.Ok (Slice.from pre hpre), { remaining := Slice.from suf hsuf }) := by
  unfold parse.artifact.wire.Reader.bytes
  dsimp only
  have hlen_le : ¬ (n > (Slice.from (pre ++ suf) hall).len) := by
    simp [Slice.len, hn]
  simp only [hlen_le, ↓reduceIte]
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.from_val, hn]
  have h1 : pre.length ≤ (Slice.from (pre ++ suf) hall).length := by simp [Slice.from_val]
  simp only [h1, ↓reduceIte]
  simp only [bind_ok]
  apply congrArg Result.ok
  apply Prod.ext
  · apply congrArg core.result.Result.Ok
    exact slice_ext (by simp [Slice.from_val, List.slice, List.drop_zero])
  · apply congrArg parse.artifact.wire.Reader.mk
    exact slice_ext (by simp [Slice.drop, Slice.from_val, hn])

private theorem reader_u32_eq (b0 b1 b2 b3 : U8) (suf : List U8) (u : U32)
    (hsuf : suf.length ≤ Usize.max) (hall : ([b0, b1, b2, b3] ++ suf).length ≤ Usize.max)
    (hu : core.num.U32.from_le_bytes (Array.make 4#usize ([b0, b1, b2, b3])) = u) :
    parse.artifact.wire.Reader.u32 { remaining := Slice.from ([b0, b1, b2, b3] ++ suf) hall } =
      .ok (.Ok u, { remaining := Slice.from suf hsuf }) := by
  unfold parse.artifact.wire.Reader.u32
  have h4 := reader_bytes_eq 4#usize ([b0, b1, b2, b3]) suf rfl (by simp; scalar_tac) hsuf hall
  rw [h4, bind_tc_ok_pair]
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.from_val,
    usize_val_0, usize_val_1, usize_val_2, usize_val_3,
    List.getElem?_cons_zero, List.getElem?_cons_succ, lift, hu, bind_ok]

private theorem reader_byte_eq (b0 : U8) (suf : List U8)
    (hsuf : suf.length ≤ Usize.max) (hall : ([b0] ++ suf).length ≤ Usize.max) :
    parse.artifact.wire.Reader.byte { remaining := Slice.from ([b0] ++ suf) hall } =
      .ok (.Ok b0, { remaining := Slice.from suf hsuf }) := by
  unfold parse.artifact.wire.Reader.byte
  have h1 := reader_bytes_eq 1#usize ([b0]) suf rfl (by simp; scalar_tac) hsuf hall
  rw [h1, bind_tc_ok_pair]
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.from_val,
    usize_val_0, List.getElem?_cons_zero, bind_ok]

private theorem reader_count_zero (suf : List U8) (hsuf : suf.length ≤ Usize.max)
    (hall : ([0#u8, 0#u8, 0#u8, 0#u8] ++ suf).length ≤ Usize.max)
    (mw : Usize) (hmw : 0 < mw.val) :
    parse.artifact.wire.Reader.count { remaining := Slice.from ([0#u8, 0#u8, 0#u8, 0#u8] ++ suf) hall } mw =
      .ok (.Ok 0#usize, { remaining := Slice.from suf hsuf }) := by
  unfold parse.artifact.wire.Reader.count
  rw [reader_u32_eq 0#u8 0#u8 0#u8 0#u8 suf 0#u32 hsuf hall (by decide), bind_tc_ok_pair]
  have hdiv_bound : suf.length / mw.val < 2 ^ UScalarTy.Usize.numBits := by
    have := Nat.div_le_self suf.length mw.val
    scalar_tac
  have hdiv : (Slice.from suf hsuf).len / mw = Result.ok (UScalar.ofNatCore (suf.length / mw.val) hdiv_bound) :=
    usize_div_eq (by omega) (by simp [Slice.len, UScalar.ofNatCore_val_eq])
  have hnotgt : ¬ ((0#usize : Usize) > UScalar.ofNatCore (suf.length / mw.val) hdiv_bound) := by
    intro h
    have h' : (UScalar.ofNatCore (suf.length / mw.val) hdiv_bound).val < (0#usize).val := h
    simp only [usize_val_0] at h'
    exact Nat.not_lt_zero _ h'
  dsimp only
  simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
  rw [hdiv, bind_ok]
  simp only [hnotgt, ↓reduceIte]

private def witnessTail20 : List U8 := List.replicate 20 0#u8

private theorem witnessTail20_fits : witnessTail20.length ≤ Usize.max := by
  have : witnessTail20.length = 20 := by decide
  rw [this]; scalar_tac

private theorem manifest_read_witness :
    parse.artifact.manifest.read
      { remaining := Slice.from witnessBytesU8 witnessBytesU8_fits }
      witnessRawModule (Slice.from [] (by simp)) =
      .ok (.Ok .Source, { remaining := Slice.from witnessTail20 witnessTail20_fits }) := by
  have h1000 := usize_max_ge_1000
  unfold parse.artifact.manifest.read
  -- Split witnessBytesU8 right-associated at every cut point:
  let s_dir : List U8 := [0#u8, 0#u8, 0#u8, 0#u8] ++ witnessTail20
  let s_m : List U8 := [77#u8] ++ s_dir
  let s_mlen : List U8 := [1#u8, 0#u8, 0#u8, 0#u8] ++ s_m
  let s_prov : List U8 := [0#u8] ++ s_mlen
  let s_tc : List U8 := List.replicate 32 0#u8 ++ s_prov
  let s_ver : List U8 := [2#u8, 0#u8, 0#u8, 0#u8] ++ s_tc
  have hsplit1 : witnessBytesU8 = parse.artifact.wire.MAGIC.val ++ s_ver := by
    unfold witnessBytesU8 s_ver s_tc s_prov s_mlen s_m s_dir witnessTail20 parse.artifact.wire.MAGIC; rfl
  have h19 : Slice.len parse.artifact.wire.MAGIC = 19#usize := by
    unfold parse.artifact.wire.MAGIC; decide
  rw [h19]
  -- Read MAGIC (19 bytes)
  have hfits1 : (parse.artifact.wire.MAGIC.val ++ s_ver).length ≤ Usize.max := by
    rw [← hsplit1]; exact witnessBytesU8_fits
  have hlen_dir : s_dir.length = 24 := rfl
  have hlen_m : s_m.length = 25 := rfl
  have hlen_mlen : s_mlen.length = 29 := rfl
  have hlen_prov : s_prov.length = 30 := rfl
  have hlen_tc : s_tc.length = 62 := rfl
  have hlen_ver : s_ver.length = 66 := rfl
  have hrb1 := reader_bytes_eq 19#usize parse.artifact.wire.MAGIC.val s_ver
    (by unfold parse.artifact.wire.MAGIC; rfl)
    (by have : parse.artifact.wire.MAGIC.val.length = 19 := by unfold parse.artifact.wire.MAGIC; rfl
        omega)
    (by omega)
    hfits1
  have hsf1 : Slice.from witnessBytesU8 witnessBytesU8_fits =
      Slice.from (parse.artifact.wire.MAGIC.val ++ s_ver) hfits1 :=
    slice_from_eq hsplit1
  rw [hsf1]
  dsimp only
  rw [hrb1, bind_tc_ok_pair]
  have hmagic_ne : ∀ h, core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      (Slice.from parse.artifact.wire.MAGIC.val h) parse.artifact.wire.MAGIC = .ok false := fun h => by
    have hsfm : Slice.from parse.artifact.wire.MAGIC.val h = parse.artifact.wire.MAGIC :=
      slice_ext (by simp [])
    rw [hsfm]; exact partialEqSlice_u8_ne_self parse.artifact.wire.MAGIC
  simp only [hmagic_ne, bind_ok, Bool.false_eq_true, ↓reduceIte]
  -- Read VERSION = 2#u32
  rw [reader_u32_eq 2#u8 0#u8 0#u8 0#u8 s_tc parse.artifact.wire.VERSION
    (by omega) (by change s_ver.length ≤ Usize.max; omega)
    (by unfold parse.artifact.wire.VERSION; decide), bind_tc_ok_pair]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Read toolchain (32 bytes)
  have hrb3 := reader_bytes_eq 32#usize (List.replicate 32 0#u8) s_prov
    rfl (by simp only [List.length_replicate]; omega) (by omega)
    (by change s_tc.length ≤ Usize.max; omega)
  rw [hrb3, bind_tc_ok_pair]
  have htc_ne : ∀ h, core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      (Slice.from (List.replicate 32 0#u8) h) (Array.to_slice witnessRawModule.toolchain) = .ok false := fun h => by
    have hsft : Slice.from (List.replicate 32 0#u8) h = Array.to_slice witnessRawModule.toolchain :=
      slice_ext (by simp [witnessRawModule, witnessToolchainArr, Array.to_slice, Slice.from_val])
    rw [hsft]; exact partialEqSlice_u8_ne_self _
  simp only [lift, htc_ne, bind_ok, Bool.false_eq_true, ↓reduceIte]
  -- Read provenance byte 0#u8 -> Source
  rw [reader_byte_eq 0#u8 s_mlen
    (by omega) (by change s_prov.length ≤ Usize.max; omega), bind_tc_ok_pair]
  rw [show (0#u8 : U8) = (0#8#uscalar : U8) from rfl]
  simp only [bind_ok]
  -- Read text "M" (count 1 + [77#u8])
  unfold parse.artifact.wire.Reader.text parse.artifact.wire.Reader.blob
  have hu1 := reader_u32_eq 1#u8 0#u8 0#u8 0#u8 s_m 1#u32
    (by omega) (by change s_mlen.length ≤ Usize.max; omega) (by decide)
  have hdiv1 : ∀ h, (Slice.from s_m h).len / 1#usize = Result.ok 25#usize := fun h =>
    usize_div_eq (by decide) (by simp only [Slice.len, Slice.from_val, hlen_m, Usize.ofNatCore_val_eq]; rfl)
  have hnotgt1 : ¬ ((1#usize : Usize) > 25#usize) := by decide
  have hrb6 := reader_bytes_eq 1#usize ([77#u8]) s_dir
    rfl (by simp only [List.length_cons, List.length_nil]; omega) (by omega)
    (by change s_m.length ≤ Usize.max; omega)
  have hutf8 : ∀ h, core.str.converts.from_utf8 (Slice.from [77#u8] h) = Result.ok (core.result.Result.Ok strM) := fun h => by
    unfold core.str.converts.from_utf8 strM Leap.Statement.stringToStr
    simp only [Slice.from_val]
    have hok : StdModel.utf8Error [77#u8] 0 = none := by decide
    rw [hok]
    exact congrArg (Result.ok ∘ core.result.Result.Ok) (slice_ext (by simp only [Slice.from_val]; decide))
  have hnm_ne : core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr strM witnessRawModule.name = Result.ok false := by
    simp [witnessRawModule, core.cmp.impls.PartialEqShared.ne,
      Str.Insts.CoreCmpPartialEqStr.eq, core.cmp.PartialEq.ne.default, bind_tc_ok]
  have hrc0 := reader_count_zero witnessTail20 witnessTail20_fits (by change s_dir.length ≤ Usize.max; omega) 36#usize (by decide)
  have hnotlt0 : ¬ ((0#usize : Usize) < 0#usize) := by decide
  have hmloop : ∀ r i a all prov s s1 i2 s2 s3 s4 s5 s6,
      parse.artifact.manifest.read_loop (Slice.from [] (by simp)) r i a all prov 0#usize s s1 i2 s2 s3 s4 s5 s6 =
        .ok (.inr (prov, r)) := by
    intro r i a all prov s s1 i2 s2 s3 s4 s5 s6
    rw [parse.artifact.manifest.read_loop.eq_def]
    simp only [Slice.len, Slice.from_val, List.length_nil]
    rw [show Usize.ofNatCore 0 _ = 0#usize from rfl]
    simp only [hnotlt0, ↓reduceIte]
  simp only [Aeneas.Std.uncurry]
  dsimp only [s_mlen]
  rw [parse.artifact.wire.Reader.count, hu1, bind_tc_ok_pair]
  simp only [lift, bind_ok]
  rw [hdiv1, bind_ok]
  simp only [cast_u32_to_usize_eq (a := 1#u32) (b := 1#usize) rfl, hnotgt1, ↓reduceIte, bind_tc_ok_pair]
  dsimp only [s_m]
  rw [hrb6, bind_tc_ok_pair]
  simp only [hutf8, core.result.Result.map_err, Aeneas.Std.uncurry, bind_ok,
    hnm_ne, Bool.false_eq_true, ↓reduceIte]
  dsimp only [s_dir]
  rw [hrc0, bind_tc_ok_pair]
  have hlen0 : (Slice.from ([] : List (alloc.sync.Arc parse.artifact.Installed)) (by simp)).len = 0#usize := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len, Slice.from_val, List.length_nil]; rfl
  simp only [hlen0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmloop, bind_ok]

private theorem quietEval_replay_witness {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls
      (Body.Kernel.parse.artifact.replay witnessInpOpened
        { remaining := Slice.from witnessTail20 witnessTail20_fits } witnessRawModule .Source)
      (.Ok (emptyArtifactRows, alloc.vec.Vec.new (Array U8 32#usize × U32)), witnessInpOpened) := by
  unfold Body.Kernel.parse.artifact.replay
  have htail16 : (List.replicate 16 0#u8).length ≤ Usize.max := by simp; scalar_tac
  have htail12 : (List.replicate 12 0#u8).length ≤ Usize.max := by simp; scalar_tac
  have htail8 : (List.replicate 8 0#u8).length ≤ Usize.max := by simp; scalar_tac
  have htail4 : (List.replicate 4 0#u8).length ≤ Usize.max := by simp; scalar_tac
  have htail0 : ([] : List U8).length ≤ Usize.max := by simp
  have hnotlt0 : ¬ ((0#usize : Usize) < 0#usize) := by decide
  -- 1. manifest.read_references: consumes 4 zero bytes (20 -> 16), returns []
  apply QuietEval.bind (a := (.Ok (alloc.vec.Vec.new (alloc.sync.Arc parse.artifact.Installed)),
      { remaining := Slice.from (List.replicate 16 0#u8) htail16 }))
  · unfold Body.Kernel.parse.artifact.manifest.read_references
    apply QuietEval.bind (QuietEval.lift (reader_count_zero (List.replicate 16 0#u8) htail16
      (by simp; scalar_tac) 36#usize (by decide)))
    dsimp only
    apply QuietEval.bind (QuietEval.lift (v := emptyHashSet U32) (by
      unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
        std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      simp [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok]; rfl))
    apply QuietEval.bind (a := Sum.inr (alloc.vec.Vec.new _, { remaining := Slice.from (List.replicate 16 0#u8) htail16 }))
    · unfold Body.Kernel.parse.artifact.manifest.read_references_loop
      apply QuietEval.ofMutual; simp only [hnotlt0, ↓reduceDIte]; exact MQuietEval.lift rfl
    exact QuietEval.lift rfl
  dsimp only
  -- 2. replay_loop on [] (0 iters)
  apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new parse.artifact.InstalledRows) (by
    rw [parse.artifact.replay_loop.eq_def]
    simp [alloc.vec.Vec.len, alloc.vec.Vec.with_capacity]))
  -- 3. Rows.default
  apply QuietEval.bind (QuietEval.lift (v := emptyArtifactRows) (by
    unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default
    simp [alloc.vec.Vec.Insts.CoreDefaultDefault.default, emptyArtifactRows]))
  -- 4. read_tables: consumes 2 * 4 = 8 zero bytes (16 -> 8), returns emptyArtifactRows
  apply QuietEval.bind (a := (.Ok (), witnessInpOpened,
      { remaining := Slice.from (List.replicate 8 0#u8) htail8 }, emptyArtifactRows))
  · unfold Body.Kernel.parse.artifact.arena.read_tables
    apply QuietEval.bind (QuietEval.lift (reader_count_zero (List.replicate 12 0#u8) htail12
      (by simp; scalar_tac) 1#usize (by decide)))
    dsimp only
    apply QuietEval.bind (a := Sum.inr (witnessInpOpened,
        { remaining := Slice.from (List.replicate 8 0#u8) htail8 }, emptyArtifactRows))
    · unfold Body.Kernel.parse.artifact.arena.read_tables_loop0
      apply QuietEval.ofMutual; dsimp only; simp only [hnotlt0, ↓reduceDIte]
      apply MQuietEval.bind (MQuietEval.lift (reader_count_zero (List.replicate 8 0#u8) htail8
        (by simp; scalar_tac) 1#usize (by decide)))
      dsimp only
      apply MQuietEval.bind (a := Sum.inr (witnessInpOpened,
          { remaining := Slice.from (List.replicate 8 0#u8) htail8 }, emptyArtifactRows))
      · apply MQuietEval.bind (MQuietEval.ofBody (by
          unfold Body.Kernel.parse.artifact.arena.read_tables_loop0_loop0
          apply QuietEval.ofMutual; dsimp only; simp only [hnotlt0, ↓reduceDIte]; exact MQuietEval.lift rfl))
        exact MQuietEval.lift rfl
      · exact MQuietEval.lift rfl
    exact QuietEval.lift rfl
  dsimp only
  -- 5. read_directory: consumes 4 zero bytes (8 -> 4), returns empty Directory
  let emptyDir : parse.artifact.decls.Directory :=
    { groups := alloc.vec.Vec.new parse.artifact.decls.Group,
      sizes := alloc.vec.Vec.new Usize,
      blocks := alloc.vec.Vec.new U32,
      arities := alloc.vec.Vec.new Usize,
      addresses := alloc.vec.Vec.new (Array U8 32#usize × U32),
      display := alloc.vec.Vec.new U32,
      generated := alloc.vec.Vec.new Bool }
  apply QuietEval.bind (a := (.Ok emptyDir, witnessInpOpened,
      { remaining := Slice.from (List.replicate 4 0#u8) htail4 }, emptyArtifactRows))
  · unfold Body.Kernel.parse.artifact.decls.read_directory
    apply QuietEval.bind (QuietEval.lift (reader_count_zero (List.replicate 4 0#u8) htail4
      (by simp; scalar_tac) 37#usize (by decide)))
    dsimp only
    apply QuietEval.bind (QuietEval.lift (v := emptyHashSet U32) (by
      unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
        std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      simp [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok]; rfl))
    apply QuietEval.bind (a := Sum.inr (emptyDir, witnessInpOpened,
        { remaining := Slice.from (List.replicate 4 0#u8) htail4 }, emptyArtifactRows))
    · unfold Body.Kernel.parse.artifact.decls.read_directory_loop
      apply QuietEval.ofMutual; simp only [hnotlt0, ↓reduceDIte]; exact MQuietEval.lift rfl
    exact QuietEval.lift rfl
  dsimp only
  -- 6. read_terms: consumes 4 zero bytes (4 -> 0), returns ([], { block := 0#u32, string := false, nat := false })
  let noNeeds : parse.artifact.arena.Needs := { block := 0#u32, string := false, nat := false }
  apply QuietEval.bind (a := (.Ok (alloc.vec.Vec.new parse.artifact.arena.Needs, noNeeds),
      witnessInpOpened, { remaining := Slice.from [] htail0 }, emptyArtifactRows))
  · unfold Body.Kernel.parse.artifact.arena.read_terms
    apply QuietEval.bind (QuietEval.lift (v := noNeeds) (by
      unfold parse.artifact.arena.Needs.Insts.CoreDefaultDefault.default
      simp [core.default.DefaultBool.default, core.default.DefaultU32.default, bind_ok]; rfl))
    apply QuietEval.bind (QuietEval.lift (reader_count_zero [] htail0
      (by simp; scalar_tac) 1#usize (by decide)))
    dsimp only
    apply QuietEval.bind (a := Sum.inr (alloc.vec.Vec.new _, noNeeds, witnessInpOpened,
        { remaining := Slice.from [] htail0 }, emptyArtifactRows))
    · unfold Body.Kernel.parse.artifact.arena.read_terms_loop
      apply QuietEval.ofMutual; simp only [hnotlt0, ↓reduceDIte]; exact MQuietEval.lift rfl
    exact QuietEval.lift rfl
  dsimp only
  -- 7. read_blocks: 0 groups -> 0 iters
  apply QuietEval.bind (a := (.Ok (), witnessInpOpened, { remaining := Slice.from [] htail0 }))
  · unfold Body.Kernel.parse.artifact.decls.read_blocks Body.Kernel.parse.artifact.decls.read_blocks_loop
    apply QuietEval.ofMutual
    simp only [emptyDir, alloc.vec.Vec.len, vec_new_val, List.length_nil]
    exact MQuietEval.lift rfl
  dsimp only
  -- 8. Reader.end = Ok (), literals.string = false, literals.nat = false
  apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
    unfold parse.artifact.wire.Reader.end; simp [core.slice.Slice.is_empty]))
  dsimp only
  simp only [noNeeds, Bool.false_eq_true, ↓reduceDIte]
  exact QuietEval.lift rfl

private theorem qdeval_import_module_artifact {p : Nat} {tls : ThreadLocal p} :
    ∃ inpFinal : parse.Input,
      QDEval tls 0
        (Body.Kernel.parse.artifact.io.Input.import_module_artifact
          witnessInp1M6 witnessRawModule
          (Slice.from witnessBytesU8 witnessBytesU8_fits) witnessHashArr)
        (.Ok .Source, inpFinal) 2 := by
  obtain ⟨mar, hmar⟩ := quietEval_installedRows_from_owned_empty (tls := tls)
  let inst : parse.artifact.Installed :=
    { «name» := strM, hash := witnessHashArr, toolchain := witnessToolchainArr,
      provenance := .Source, direct := emptyResolvedImports.direct, rows := mar }
  obtain ⟨inpFinal, hcp1⟩ := quietEval_commit_cp1_with_installed (tls := tls) inst
  refine ⟨inpFinal, ?_⟩
  unfold Body.Kernel.parse.artifact.io.Input.import_module_artifact
    Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Generated.Bodies.L051_0
  -- Blake3.hash = witnessHashArr, ne = false
  apply QDEval.bind (QDEval.lift (v := witnessHashArr) rfl)
  apply QDEval.bind (QDEval.lift (partialEqArray_u8_ne_self witnessHashArr))
  simp only [Bool.false_eq_true, ↓reduceDIte]
  -- resolve_imports
  apply QDEval.bind (QDEval.of_quiet (quietEval_resolveImports_empty witnessInp1M6))
  dsimp only
  -- Reader.new & manifest.read
  apply QDEval.bind (QDEval.lift (v := ({ remaining := Slice.from witnessBytesU8 witnessBytesU8_fits } : parse.artifact.wire.Reader)) rfl)
  apply QDEval.bind (QDEval.lift manifest_read_witness)
  dsimp only
  -- open_module_artifact (0 -> 2)
  apply QDEval.bind qdeval_open_module_artifact
  dsimp only
  -- replay (quiet, 2 -> 2)
  apply QDEval.bind (QDEval.of_quiet quietEval_replay_witness)
  dsimp only
  -- commit_artifact_checkpoint witnessCp2
  apply QDEval.bind (QDEval.of_quiet quietEval_commit_cp2)
  dsimp only
  -- InstalledRows.from_owned + ArcStr.from + Arc.new + artifacts.insert + commit_cp1
  apply QDEval.bind (QDEval.of_quiet hmar)
  apply QDEval.bind (QDEval.lift (v := strM) rfl)
  apply QDEval.bind (QDEval.lift (v := inst) rfl)
  apply QDEval.bind (a := mapInsertEmptyTx1 0#u32 inst) (c1 := 2)
  · apply QDEval.of_quiet
    unfold Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Generated.Bodies.L006_3
    apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) (by
      simp [witnessInpAfterCp2, viewsAfterCp2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin1, emptyMap,
        core.option.Option.is_none]))
    dsimp only
    simp only [witnessInpAfterCp2, viewsAfterCp2, viewsTx1, witnessViews1, emptyModuleViews, mapBegin1, emptyMap,
      core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceDIte]
    apply QuietEval.bind (QuietEval.lift (v := 0#usize) rfl)
    exact QuietEval.lift (by
      simp only [
        core.option.Option.as_ref, core.option.Option.map,
        storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once,
        bind_ok, bind_tc_ok]
      rw [hashSet_remove_empty _ _ _, bind_tc_ok_pair,
          hashMap_insert_empty _ _ _ _, bind_tc_ok_pair,
          option_as_mut_some, bind_tc_ok_pair,
          option_unwrapMut0T0_some, bind_tc_ok_pair,
          vec_push_empty, bind_ok]; rfl)
  apply QDEval.bind (QDEval.of_quiet hcp1)
  exact QDEval.lift rfl

/-! ### Public entry theorem for `Layered.Stateful.DagNonVacuous` -/

public theorem witness_qdeval_steps :
    ∃ (inp0 inp1 inpOpened : parse.Input) (modCp : parse.artifact.ModuleCheckpoint),
      ∀ {p : Nat} {tls : ThreadLocal p},
        QDEval tls 0 (Body.Kernel.parse.Input.new witnessOneThread) inp0 0 ∧
        QDEval tls 0 (Body.Kernel.parse.views.Input.name_native_module inp0 0#u32 strM) (.Ok (), inp1) 0 ∧
        QDEval tls 0 (Body.Kernel.parse.artifact.Input.begin_module_artifact inp1 witnessRawModule)
          (.Ok modCp, inpOpened) 2 ∧
        (∃ inpFinal0, QDEval tls 2 (Body.Kernel.parse.artifact.io.Input.commit_module_artifact
            inpOpened modCp witnessRawModule .Source)
          (.Ok { bytes := witnessBytesVec, hash := witnessHashArr }, inpFinal0) 2) ∧
        (∃ inpFinal1, QDEval tls 0 (Body.Kernel.parse.artifact.io.Input.import_module_artifact
            inp1 witnessRawModule (Slice.from witnessBytesU8 witnessBytesU8_fits) witnessHashArr)
          (.Ok .Source, inpFinal1) 2) :=
  ⟨witnessInp0, witnessInp1M6, witnessInpOpened, witnessModCp,
    fun {_ _} => ⟨qdeval_newInput, qdeval_nameNativeModule, qdeval_begin_module_artifact,
      qdeval_commit_module_artifact, qdeval_import_module_artifact⟩⟩

end

end Layered.Stateful
