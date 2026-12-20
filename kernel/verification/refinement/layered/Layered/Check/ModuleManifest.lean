import Layered.Check.ModuleCodec
import Layered.Check.ModuleScope

/-! # Lookup of the section manifest's sparse dependencies -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val slice_index_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

abbrev SparseRef := (String × Digest) × U32 × alloc.sync.Arc parse.artifact.Installed

def SparseRefAt (input : parse.Input) (importer : U32) (toolchain : Array U8 32#usize)
    (ref : SparseRef) : Prop :=
  ∃ spelling,
    Leap.EndStatement.strToUTF8? spelling = some ref.1.1 ∧
    parse.views.Input.native_module_index input spelling = Result.ok (some ref.2.1) ∧
    parse.views.Input.artifact_imports input importer ref.2.1 = Result.ok true ∧
    moduleMapGet input.views.artifacts ref.2.1 = Result.ok (some ref.2.2) ∧
    (alloc.sync.Arc.deref ref.2.2).toolchain = toolchain ∧
    ref.1.2.toArray = ((alloc.sync.Arc.deref ref.2.2).hash.val.map (fun b => UInt8.ofNat b.val)).toArray

private abbrev SparseReadResult :=
  core.result.Result (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
    (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader

private def sparseReadReturn :
    SparseReadResult ⊕ (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed) ×
      parse.artifact.wire.Reader) → Result SparseReadResult
  | .inl stopped => Result.ok stopped
  | .inr pair =>
    let (refs, tail) := pair
    Result.ok (.Ok refs, tail)

private abbrev SparseReadContinue :=
  parse.artifact.wire.Reader × parse.Input × U32 × Array U8 32#usize × Bool × Usize ×
    alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed) ×
    std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × Usize

private def sparseIdentityRun (r : parse.artifact.wire.Reader) (input : parse.Input)
    (importer : U32) (toolchain : Array U8 32#usize) (all : Bool) (count : Usize)
    (prior : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (i : Usize) (wireHash : Slice U8) (installed : alloc.sync.Arc parse.artifact.Installed) :
    Result (SparseReadResult ⊕ SparseReadContinue) := do
  let identity ← lift (alloc.sync.Arc.deref installed)
  let toolchainDiffers ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 identity.toolchain toolchain
  let checked ← if toolchainDiffers then Result.ok (Sum.inl r) else do
    let hashIdentity ← lift (alloc.sync.Arc.deref installed)
    let hash ← lift (Array.to_slice hashIdentity.hash)
    let hashDiffers ← core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) wireHash hash
    if hashDiffers then Result.ok (Sum.inl r) else do
      let reference ← lift (alloc.sync.Arc.clone installed)
      let prior₁ ← alloc.vec.Vec.push prior reference
      let next ← lift (i.wrapping_add 1#usize)
      Result.ok (Sum.inr (r, input, importer, toolchain, all, count, prior₁, seen, next))
  match checked with
  | .inl r₁ =>
    let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
      (toStr "kernel artifact reference import identity mismatch")
    Result.ok (.inl (.Err err, r₁))
  | .inr next => Result.ok (.inr next)

private theorem sparseIdentityRun_spec {r input importer toolchain all count prior seen i wireHash installed step}
    (h : sparseIdentityRun r input importer toolchain all count prior seen i wireHash installed = Result.ok step) :
    match step with
    | .inl (result, _) => ∃ err, result = .Err err
    | .inr next => ∃ prior₁,
      next = (r, input, importer, toolchain, all, count, prior₁, seen, i.wrapping_add 1#usize) ∧
      (alloc.sync.Arc.deref installed).toolchain = toolchain ∧
      wireHash = Array.to_slice (alloc.sync.Arc.deref installed).hash ∧
      alloc.vec.Vec.push prior installed = Result.ok prior₁ := by
  unfold sparseIdentityRun at h
  simp only [lift, bind_ok] at h
  rw [u8_array_ne, bind_ok] at h
  by_cases hToolchain : (alloc.sync.Arc.deref installed).toolchain = toolchain
  · rw [decide_eq_false (fun h => h hToolchain)] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨checked, hChecks, h⟩ := bind_eq_ok h
    obtain ⟨different, hDifferent, hChecks⟩ := bind_eq_ok hChecks
    cases different with
    | true =>
      cases Result.ok_injective hChecks
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨err, rfl⟩
    | false =>
      obtain ⟨prior₁, hPush, hChecks⟩ := bind_eq_ok hChecks
      cases Result.ok_injective hChecks
      cases Result.ok_injective h
      exact ⟨prior₁, rfl, hToolchain, slice_u8_ne_false hDifferent, hPush⟩
  · simp only [decide_eq_true hToolchain, ↓reduceIte, bind_ok] at h
    obtain ⟨err, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨err, rfl⟩

private theorem sparse_read_prepend {input : parse.Input} {importer index : U32}
    {toolchain : Array U8 32#usize} {installed : alloc.sync.Arc parse.artifact.Installed}
    {seen seen₁ : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r r₂ tail : parse.artifact.wire.Reader} {n : Nat}
    {moduleName : String} {hash : Digest} {refs : List SparseRef}
    (hRead : readDependency (remainingBytes r) = some ((moduleName, hash), remainingBytes r₂))
    (hRest : reads (readMany n readDependency) (remainingBytes r₂) (refs.map Prod.fst) (remainingBytes tail))
    (hDistinct : (refs.map (·.2.1)).Nodup)
    (hClosed : ∀ ref ∈ refs, SparseRefAt input importer toolchain ref ∧ ¬ SetMem seen₁ ref.2.1)
    (hFresh : ¬ SetMem seen index)
    (hMembers : ∀ x, SetMem seen₁ x ↔ x = index ∨ SetMem seen x)
    (hSpec : SparseRefAt input importer toolchain ((moduleName, hash), index, installed)) :
    let next : List SparseRef := ((moduleName, hash), index, installed) :: refs
    reads (readMany (n + 1) readDependency) (remainingBytes r) (next.map Prod.fst) (remainingBytes tail) ∧
      (next.map (·.2.1)).Nodup ∧
      ∀ ref ∈ next, SparseRefAt input importer toolchain ref ∧ ¬ SetMem seen ref.2.1 := by
  refine ⟨?_, ?_, ?_⟩
  · change readMany n readDependency (remainingBytes r₂) =
      some (refs.map Prod.fst, remainingBytes tail) at hRest
    simp only [reads, readMany, Bind.bind, StateT.bind, hRead, Option.bind_some, hRest]
    rfl
  · refine List.nodup_cons.mpr ⟨?_, hDistinct⟩
    intro hMem
    obtain ⟨ref, inRefs, hIndex⟩ := List.mem_map.mp hMem
    exact (hClosed ref inRefs).2 ((hMembers _).mpr (.inl hIndex))
  · intro ref inRefs
    rcases List.mem_cons.mp inRefs with rfl | inRefs
    · exact ⟨hSpec, hFresh⟩
    · obtain ⟨witness, unseen⟩ := hClosed ref inRefs
      exact ⟨witness, fun wasSeen => unseen ((hMembers _).mpr (.inr wasSeen))⟩

/-- A successful sparse lookup reads its records in wire order and appends exactly their
registered dependencies. Each appended module index is fresh among those already seen. -/
private theorem sparse_read_loop_fields :
    ∀ (r : parse.artifact.wire.Reader) (input : parse.Input) (importer : U32)
      (toolchain : Array U8 32#usize) (all : Bool) (count : Usize)
      (prior : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (i : Usize) (out : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
      (tail : parse.artifact.wire.Reader) result,
      parse.artifact.manifest.read_references_loop r input importer toolchain all count prior seen i =
        Result.ok result → sparseReadReturn result = Result.ok (.Ok out, tail) →
      ∃ refs : List SparseRef,
        reads (readMany (count.val - i.val) readDependency) (remainingBytes r)
          (refs.map Prod.fst) (remainingBytes tail) ∧
        out.val = prior.val ++ refs.map (·.2.2) ∧
        (refs.map (·.2.1)).Nodup ∧
        ∀ ref ∈ refs, SparseRefAt input importer toolchain ref ∧ ¬ SetMem seen ref.2.1 := by
  partial_induct parse.artifact.manifest.read_references_loop
  intro loop ih r input importer toolchain all count prior seen i out tail result h verdict
  dsimp only at h
  by_cases more : i < count
  · simp only [more, ↓reduceIte] at h
    obtain ⟨⟨text, r₁⟩, hText, h⟩ := bind_eq_ok h
    cases text with
    | Err err =>
      obtain ⟨step, hStep, h⟩ := bind_eq_ok h
      change Result.ok (Sum.inl (core.result.Result.Err err, r₁)) = Result.ok step at hStep
      cases Result.ok_injective hStep
      cases Result.ok_injective h
      cases Result.ok_injective verdict
    | Ok spelling =>
      obtain ⟨step, hStep, h⟩ := bind_eq_ok h
      obtain ⟨⟨digest, r₂⟩, hDigest, hStep⟩ := bind_eq_ok hStep
      cases digest with
      | Err err =>
        obtain ⟨next, nextRun, hStep⟩ := bind_eq_ok hStep
        change Result.ok (Sum.inl (core.result.Result.Err err, r₂)) = Result.ok next at nextRun
        cases Result.ok_injective nextRun
        cases Result.ok_injective hStep
        cases Result.ok_injective h
        cases Result.ok_injective verdict
      | Ok wireHash =>
        obtain ⟨next, nextRun, hStep⟩ := bind_eq_ok hStep
        have same : next = step := by
          cases next <;> exact Result.ok_injective hStep
        subst step
        obtain ⟨registered, hRegistered, nextRun⟩ := bind_eq_ok nextRun
        obtain ⟨resolved, hResolved, nextRun⟩ := bind_eq_ok nextRun
        cases resolved with
        | Err _ =>
          obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
          cases Result.ok_injective nextRun
          cases Result.ok_injective h
          cases Result.ok_injective verdict
        | Ok index =>
          have registeredIndex : registered = some index := by
            cases registered <;> simp [core.option.Option.ok_or] at hResolved
            exact congrArg some hResolved
          rw [registeredIndex] at hRegistered
          obtain ⟨included, hIncluded, nextRun⟩ := bind_eq_ok nextRun
          cases included with
          | false =>
            obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
            cases Result.ok_injective nextRun
            cases Result.ok_injective h
            cases Result.ok_injective verdict
          | true =>
            obtain ⟨⟨fresh, seen₁⟩, hInsert, nextRun⟩ := bind_eq_ok nextRun
            cases fresh with
            | false =>
              obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
              cases Result.ok_injective nextRun
              cases Result.ok_injective h
              cases Result.ok_injective verdict
            | true =>
              obtain ⟨entry, hEntry, nextRun⟩ := bind_eq_ok nextRun
              obtain ⟨effective, hEffective, nextRun⟩ := bind_eq_ok nextRun
              cases effective with
              | Err _ =>
                obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
                cases Result.ok_injective nextRun
                cases Result.ok_injective h
                cases Result.ok_injective verdict
              | Ok installed =>
                have registry : entry = some installed := by
                  cases entry <;> simp [core.option.Option.ok_or] at hEffective
                  exact congrArg some hEffective
                rw [registry] at hEntry
                have hIdentity := sparseIdentityRun_spec
                  (show sparseIdentityRun r₂ input importer toolchain all count prior seen₁ i wireHash installed =
                    Result.ok next from nextRun)
                cases next with
                | inl stopped =>
                  obtain ⟨err, hErr⟩ := hIdentity
                  cases Result.ok_injective h
                  obtain ⟨_, _⟩ := stopped
                  dsimp only at hErr verdict
                  rw [hErr] at verdict
                  cases Result.ok_injective verdict
                | inr next =>
                  obtain ⟨prior₁, rfl, hToolchain, hHash, hPush⟩ := hIdentity
                  obtain ⟨refs, hReadRest, hOut, hDistinct, hClosed⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ h verdict
                  obtain ⟨moduleName, hash, hName, hashBytes, hRead⟩ := reader_dependency_fields hText hDigest
                  have spec : SparseRefAt input importer toolchain ((moduleName, hash), index, installed) := by
                    refine ⟨spelling, hName, hRegistered, hIncluded, hEntry, hToolchain, ?_⟩
                    rw [hashBytes, hHash]
                    simp [Array.to_slice]
                  obtain ⟨fresh, _, members⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hInsert
                  have nextIndex := usize_wrapping_succ_val i (len := count.val) (by scalar_tac) (by scalar_tac)
                  change i.val < count.val at more
                  have remaining : count.val - i.val = count.val - (i.wrapping_add 1#usize).val + 1 := by
                    rw [nextIndex]
                    omega
                  obtain ⟨hReadAll, hNoDup, hRefs⟩ := sparse_read_prepend
                    hRead hReadRest hDistinct hClosed (fresh rfl) members spec
                  refine ⟨_, remaining.symm ▸ hReadAll, ?_, hNoDup, hRefs⟩
                  rw [hOut, vec_push_val hPush, List.append_assoc]
                  rfl
  · simp only [more, ↓reduceIte] at h
    cases Result.ok_injective h
    obtain ⟨hOut, rfl⟩ := Prod.mk.inj (Result.ok_injective verdict)
    cases core.result.Result.Ok.inj hOut
    have done : count.val - i.val = 0 := by
      change ¬i.val < count.val at more
      omega
    exact ⟨[], by simp [reads, readMany, done, Pure.pure, StateT.pure], by simp, by simp, by simp⟩

theorem read_references_fields {r tail : parse.artifact.wire.Reader} {input : parse.Input}
    {arg : parse.artifact.Module} {out : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    (h : parse.artifact.manifest.read_references r input arg = Result.ok (.Ok out, tail)) :
    ∃ refs : List SparseRef,
      reads (readVec 36 readDependency) (remainingBytes r) (refs.map Prod.fst) (remainingBytes tail) ∧
      out.val = refs.map (·.2.2) ∧ (refs.map (·.2.1)).Nodup ∧
      ∀ ref ∈ refs, SparseRefAt input arg.index arg.toolchain ref := by
  unfold parse.artifact.manifest.read_references at h
  obtain ⟨⟨size, cursor⟩, hCount, h⟩ := bind_eq_ok h
  cases size with
  | Err _ => cases Result.ok_injective h
  | Ok count =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨result, hLoop, hReturn⟩ := bind_eq_ok h
    have returned : sparseReadReturn result = Result.ok (.Ok out, tail) := by
      cases result <;> exact hReturn
    obtain ⟨refs, hRefs, hOut, hDistinct, hProperties⟩ :=
      sparse_read_loop_fields _ _ _ _ _ _ _ _ _ _ _ _ hLoop returned
    have countRead := reader_count_fields (by decide : 0 < (36#usize).val) hCount
    change readCount 36 (remainingBytes r) = some (count.val, remainingBytes cursor) at countRead
    change readMany (count.val - (0#usize).val) readDependency (remainingBytes cursor) =
      some (refs.map Prod.fst, remainingBytes tail) at hRefs
    have zero : (0#usize).val = 0 := rfl
    simp only [zero, Nat.sub_zero] at hRefs
    refine ⟨refs, ?_, ?_, hDistinct, fun ref mem => (hProperties ref mem).1⟩
    · simp only [reads, readVec, Bind.bind, StateT.bind, countRead, Option.bind_some, hRefs]
    · change out.val = [] ++ refs.map (·.2.2) at hOut
      simpa only [List.nil_append] using hOut

def DirectRefAt (installed : alloc.sync.Arc parse.artifact.Installed) (ref : String × Digest) : Prop :=
  Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref installed).name) = some ref.1 ∧
  ref.2.toArray = ((alloc.sync.Arc.as_ref installed).hash.val.map (fun b => UInt8.ofNat b.val)).toArray

private abbrev ManifestReadResult :=
  core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic) ×
    parse.artifact.wire.Reader

private def manifestReadReturn :
    ManifestReadResult ⊕ (parse.artifact.manifest.Provenance × parse.artifact.wire.Reader) →
      Result ManifestReadResult
  | .inl stopped => Result.ok stopped
  | .inr pair =>
    let (tag, tail) := pair
    Result.ok (.Ok tag, tail)

private theorem read_direct_loop_fields (direct : Slice (alloc.sync.Arc parse.artifact.Installed)) :
    ∀ (r : parse.artifact.wire.Reader) (importer : U32) (toolchain : Array U8 32#usize)
      (all : Bool) (tag : parse.artifact.manifest.Provenance) (i : Usize)
      (a b : Slice U8) (v : U32) (c d e f g : Slice U8)
      (retTag : parse.artifact.manifest.Provenance) (tail : parse.artifact.wire.Reader) result,
      parse.artifact.manifest.read_loop direct r importer toolchain all tag i a b v c d e f g = Result.ok result →
      manifestReadReturn result = Result.ok (.Ok retTag, tail) →
      retTag = tag ∧ ∃ fields : List (String × Digest),
        reads (readMany (direct.val.length - i.val) readDependency) (remainingBytes r)
          fields (remainingBytes tail) ∧ List.Forall₂ DirectRefAt (direct.val.drop i.val) fields := by
  partial_induct parse.artifact.manifest.read_loop
  intro loop ih r importer toolchain all tag i a b v c d e f g retTag tail result h verdict
  dsimp only at h
  by_cases more : i < Slice.len direct
  · simp only [more, ↓reduceIte] at h
    obtain ⟨installed, hInstalled, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨text, r₁⟩, hText, h⟩ := bind_eq_ok h
    cases text with
    | Err _ =>
      cases Result.ok_injective h
      cases Result.ok_injective verdict
    | Ok spelling =>
      obtain ⟨different, hDifferent, h⟩ := bind_eq_ok h
      obtain ⟨guarded, hGuarded, h⟩ := bind_eq_ok h
      cases different with
      | true =>
        cases Result.ok_injective hGuarded
        obtain ⟨_, hStop, h⟩ := bind_eq_ok h
        obtain ⟨_, _, hStop⟩ := bind_eq_ok hStop
        cases Result.ok_injective hStop
        cases Result.ok_injective h
        cases Result.ok_injective verdict
      | false =>
        obtain ⟨⟨hash, r₂⟩, hHash, hGuarded⟩ := bind_eq_ok hGuarded
        cases hash with
        | Err _ =>
          cases Result.ok_injective hGuarded
          rw [bind_ok] at h
          cases Result.ok_injective h
          cases Result.ok_injective verdict
        | Ok wireHash =>
          obtain ⟨diffHash, hDiffHash, hGuarded⟩ := bind_eq_ok hGuarded
          cases diffHash with
          | true =>
            cases Result.ok_injective hGuarded
            obtain ⟨_, hStop, h⟩ := bind_eq_ok h
            obtain ⟨_, _, hStop⟩ := bind_eq_ok hStop
            cases Result.ok_injective hStop
            cases Result.ok_injective h
            cases Result.ok_injective verdict
          | false =>
            cases Result.ok_injective hGuarded
            rw [bind_ok] at h
            obtain ⟨tagEq, fields, hRest, hFields⟩ :=
              ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h verdict
            obtain ⟨moduleName, digest, textRead, hashBytes, fieldRead⟩ :=
              reader_dependency_fields hText hHash
            have textEq := str_ne_false hDifferent
            have hashEq := slice_u8_ne_false hDiffHash
            have related : DirectRefAt installed (moduleName, digest) := by
              refine ⟨?_, ?_⟩
              · change Leap.EndStatement.strToUTF8? installed.as_ref.name.as_ref = some moduleName
                rw [← textEq]
                exact textRead
              · rw [hashBytes, hashEq]
                simp [Array.to_slice]
            obtain ⟨bound, atIndex⟩ := slice_index_val hInstalled
            have advance := usize_wrapping_succ_val i bound (by scalar_tac)
            have countEq : direct.val.length - i.val =
                direct.val.length - (i.wrapping_add 1#usize).val + 1 := by rw [advance]; omega
            refine ⟨tagEq, (moduleName, digest) :: fields, ?_, ?_⟩
            · change readDependency (remainingBytes r) = some ((moduleName, digest), remainingBytes r₂) at fieldRead
              change readMany (direct.val.length - (i.wrapping_add 1#usize).val) readDependency
                (remainingBytes r₂) = some (fields, remainingBytes tail) at hRest
              rw [countEq]
              simp only [reads, readMany, Bind.bind, StateT.bind, fieldRead, Option.bind_some, hRest]
              rfl
            · rw [advance] at hFields
              rw [List.drop_eq_getElem_cons bound, ← atIndex]
              exact .cons related hFields
  · simp only [more, ↓reduceIte] at h
    cases Result.ok_injective h
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective verdict)
    cases core.result.Result.Ok.inj same
    have done : direct.val.length ≤ i.val := by
      change ¬i.val < (Slice.len direct).val at more
      simpa only [Slice.len_val] using Nat.le_of_not_gt more
    refine ⟨rfl, [], ?_, ?_⟩
    · simp [reads, Nat.sub_eq_zero_of_le done, readMany, Pure.pure, StateT.pure]
    · rw [List.drop_eq_nil_of_le done]
      exact .nil

def provenanceView : parse.artifact.manifest.Provenance → Provenance
  | .Source => .source
  | .StandIn => .standIn
  | .StockBootstrap => .stockBootstrap

private def provenanceByte : parse.artifact.manifest.Provenance → U8
  | .Source => 0#u8
  | .StandIn => 1#u8
  | .StockBootstrap => 2#u8

private theorem reader_provenance_fields {r tail : parse.artifact.wire.Reader}
    {tag : parse.artifact.manifest.Provenance}
    (h : parse.artifact.wire.Reader.byte r = Result.ok (.Ok (provenanceByte tag), tail)) :
    reads readProvenance (remainingBytes r) (provenanceView tag) (remainingBytes tail) := by
  have read := reader_byte_fields h
  change readByte (remainingBytes r) =
    some (UInt8.ofNat (provenanceByte tag).val, remainingBytes tail) at read
  simp only [reads, readProvenance, Bind.bind, StateT.bind, read, Option.bind_some]
  cases tag <;> rfl

private theorem take_magic_fields {r tail : parse.artifact.wire.Reader} {bytes : Slice U8}
    (h : parse.artifact.wire.Reader.bytes r (Slice.len parse.artifact.wire.MAGIC) =
      Result.ok (.Ok bytes, tail)) (magic : bytes = parse.artifact.wire.MAGIC) :
    takeBytes 19 (remainingBytes r) = some ("leap-kernel-section".toUTF8.data.toList, remainingBytes tail) := by
  subst bytes
  have fields := reader_bytes_fields h
  have width : (Slice.len parse.artifact.wire.MAGIC).val = 19 := by
    rw [parse.artifact.wire.MAGIC]
    rfl
  have payload : parse.artifact.wire.MAGIC.val.map (fun b => UInt8.ofNat b.val) =
      "leap-kernel-section".toUTF8.data.toList := by
    rw [parse.artifact.wire.MAGIC]
    decide
  simpa only [reads, width, payload] using fields

private theorem compose_manifest_prefix {r r₁ r₂ r₃ r₄ r₅ r₆ r₇ : parse.artifact.wire.Reader}
    {count : Nat} {digest : Digest} {tag : Provenance} {moduleName : String}
    {parents : List (String × Digest)}
    (magic : takeBytes 19 (remainingBytes r) =
      some ("leap-kernel-section".toUTF8.data.toList, remainingBytes r₁))
    (version : reads readU32 (remainingBytes r₁) 2 (remainingBytes r₂))
    (toolchain : reads readDigest (remainingBytes r₂) digest (remainingBytes r₃))
    (tagRead : reads readProvenance (remainingBytes r₃) tag (remainingBytes r₄))
    (nameRead : reads readText (remainingBytes r₄) moduleName (remainingBytes r₅))
    (directCount : reads (readCount 36) (remainingBytes r₅) count (remainingBytes r₆))
    (direct : reads (readMany count readDependency) (remainingBytes r₆) parents (remainingBytes r₇)) :
    reads readManifestPrefix (remainingBytes r) ⟨digest, tag, moduleName, parents, []⟩
      (remainingBytes r₇) := by
  simp only [reads] at version toolchain tagRead nameRead directCount direct ⊢
  simp [readManifestPrefix, readVec, Bind.bind, StateT.bind, magic, version, toolchain, tagRead,
    nameRead, directCount, direct, Pure.pure, StateT.pure, guard]

/-- Successful manifest preflight consumes the independent prefix, including the registered
direct dependencies in their original order. -/
theorem read_manifest_fields {r tail : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {direct : Slice (alloc.sync.Arc parse.artifact.Installed)}
    {tag : parse.artifact.manifest.Provenance}
    (h : parse.artifact.manifest.read r arg direct = Result.ok (.Ok tag, tail)) :
    ∃ records : Manifest, reads readManifestPrefix (remainingBytes r) records (remainingBytes tail) ∧
      Leap.EndStatement.strToUTF8? arg.name = some records.name ∧
      records.toolchain.toArray = (arg.toolchain.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      records.tag = provenanceView tag ∧ records.sparse = [] ∧
      List.Forall₂ DirectRefAt direct.val records.direct := by
  unfold parse.artifact.manifest.read at h
  obtain ⟨⟨field, r₁⟩, hMagic, h⟩ := bind_eq_ok h
  cases field with
  | Err _ => cases Result.ok_injective h
  | Ok magic =>
    obtain ⟨different, hDifferent, h⟩ := bind_eq_ok h
    cases different with
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | false =>
      obtain ⟨⟨word, r₂⟩, hVersion, h⟩ := bind_eq_ok h
      cases word with
      | Err _ => cases Result.ok_injective h
      | Ok version =>
        change (if version != parse.artifact.wire.VERSION then (_ : Result ManifestReadResult) else _) = _ at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
        · rename_i hVersionEq
          have versionEq : version = parse.artifact.wire.VERSION :=
            UScalar.eq_of_val_eq (by simpa using hVersionEq)
          obtain ⟨⟨rawHash, r₃⟩, hToolchain, h⟩ := bind_eq_ok h
          cases rawHash with
          | Err _ => cases Result.ok_injective h
          | Ok bytes =>
            simp only [lift, bind_ok] at h
            obtain ⟨different, hDifferentToolchain, h⟩ := bind_eq_ok h
            cases different with
            | true =>
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
            | false =>
              obtain ⟨⟨rawTag, r₄⟩, hByte, h⟩ := bind_eq_ok h
              cases rawTag with
              | Err _ => cases Result.ok_injective h
              | Ok byte =>
                obtain ⟨selected, hSelect, h⟩ := bind_eq_ok h
                have selection : ∃ t, selected = .inl (r₄, t) ∧
                    parse.artifact.wire.Reader.byte r₃ = Result.ok (.Ok (provenanceByte t), r₄) := by
                  split at hSelect
                  · cases Result.ok_injective hSelect
                    exact ⟨.Source, rfl, hByte⟩
                  · cases Result.ok_injective hSelect
                    exact ⟨.StandIn, rfl, hByte⟩
                  · cases Result.ok_injective hSelect
                    exact ⟨.StockBootstrap, rfl, hByte⟩
                  · obtain ⟨_, _, hSelect⟩ := bind_eq_ok hSelect
                    cases Result.ok_injective hSelect
                    cases Result.ok_injective h
                obtain ⟨parsedTag, rfl, tagByte⟩ := selection
                obtain ⟨⟨text, r₅⟩, hText, h⟩ := bind_eq_ok h
                cases text with
                | Err _ => cases Result.ok_injective h
                | Ok spelling =>
                  obtain ⟨different, hNameEq, h⟩ := bind_eq_ok h
                  cases different with
                  | true =>
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases Result.ok_injective h
                  | false =>
                    obtain ⟨⟨size, r₆⟩, hCount, h⟩ := bind_eq_ok h
                    cases size with
                    | Err _ => cases Result.ok_injective h
                    | Ok count =>
                      change (if count != Slice.len direct then (_ : Result ManifestReadResult) else _) = _ at h
                      split at h
                      · obtain ⟨_, _, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                      · rename_i hCountEq
                        have countEq : count = Slice.len direct :=
                          UScalar.eq_of_val_eq (by simpa using hCountEq)
                        obtain ⟨result, hLoop, hReturn⟩ := bind_eq_ok h
                        have returned : manifestReadReturn result = Result.ok (.Ok tag, tail) := by
                          cases result <;> exact hReturn
                        obtain ⟨rfl, parents, hDirect, hParents⟩ :=
                          read_direct_loop_fields direct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLoop returned
                        obtain ⟨digest, hashBytes, toolchainRead⟩ := reader_digest_fields hToolchain
                        obtain ⟨moduleName, textRead, nameRead⟩ := reader_text_fields hText
                        have magicRead := take_magic_fields hMagic (slice_u8_ne_false hDifferent)
                        have versionRead := reader_u32_fields hVersion
                        have versionValue : version.val = 2 := by rw [versionEq, parse.artifact.wire.VERSION]; rfl
                        rw [versionValue] at versionRead
                        have countRead := reader_count_fields (by decide : 0 < (36#usize).val) hCount
                        rw [countEq, Slice.len_val] at countRead
                        have parentsRead : reads (readMany direct.val.length readDependency)
                            (remainingBytes r₆) parents (remainingBytes tail) := by
                          simpa using hDirect
                        have tagRead := reader_provenance_fields tagByte
                        refine ⟨⟨digest, provenanceView tag, moduleName, parents, []⟩, ?_, ?_, ?_,
                          rfl, rfl, ?_⟩
                        · exact compose_manifest_prefix magicRead versionRead toolchainRead tagRead
                            nameRead countRead parentsRead
                        · exact str_ne_false hNameEq ▸ textRead
                        · rw [hashBytes, slice_u8_ne_false hDifferentToolchain]
                          simp [Array.to_slice]
                        · simpa using hParents

end Layered.Check.ModuleCodec
