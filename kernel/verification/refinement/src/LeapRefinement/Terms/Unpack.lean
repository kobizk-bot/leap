module

public import LeapRefinement.Decode
public import LeapRefinement.Fixpoint
public import LeapRefinement.Terms.ArenaWF

/-!
# The physical node read is the statement's term cell

`Storage::unpack` reads a packed cell and decodes it through its side arenas. Whenever that read
returns a node, `termCell` reads the same node at that handle (`termCell_of_unpack`).
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

theorem arenaCell_of_tryGet {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {v : α}
    (h : verified_arena.Arena.try_get ArenaRecord.record a i = ok (some v)) : arenaCell a i.val = some v := by
  unfold arenaCell
  have hi : i.val ≤ Usize.max := by scalar_tac
  simp only [hi, ↓reduceDIte]
  have hidx : Usize.ofNatCore i.val (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega) = i := by
    apply UScalar.eq_of_val_eq; simp
  rw [hidx]
  have hex : ∃ o : Option α, verified_arena.Arena.try_get ArenaRecord.record a i = ok o := ⟨_, h⟩
  simp only [hex, ↓reduceDIte]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans h)

/-- An arena index that returns reads the cell `arenaCell` reads. -/
theorem arenaCell_of_index {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {v : α}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record a i = ok v) :
    arenaCell a i.val = some v := by
  apply arenaCell_of_tryGet
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at h
  unfold verified_arena.Arena.try_get
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect, Result.ofOption] at h
  | some x =>
    simp only [core.option.Option.expect, Result.ofOption, ok.injEq] at h
    subst h
    exact ho

private theorem cast_usize_val (e : U32) : (UScalar.cast .Usize e).val = e.val := by
  scalar_tac

private theorem getElem?_of_index_usize {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : a.index_usize i = ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem vec_push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : v.push x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · exact (vis_not_ok h).elim

/-- Under a 64-bit build, the pooled level loop reads, from position `i` on, the run
`level_args[off + 1 + j]` for `i ≤ j < len`. -/
theorem levelArgsLoop_of_ok (w64 : System.Platform.numBits = 64) {sc : scope_backend.Storage}
    (hla : Leap.Refinement.Terms.ArenaWF sc.level_args)
    {off len : Usize} (hoff : off.val < 2 ^ 32) (hlen : len.val < 2 ^ 32) :
    ∀ (k : Nat) (i : Usize) (out res : smallvec.SmallVec (Array U32 4#usize) U32),
      len.val - i.val = k → i.val ≤ len.val →
      scope_backend.Storage.level_args_at_loop sc off len out i = ok res →
      ∃ tail, res.data.val = out.data.val ++ tail ∧
        (List.range' i.val k).mapM (fun j => arenaCell sc.level_args (off.val + 1 + j)) = some tail
  | 0, i, out, res, hk, hi, h => by
    unfold scope_backend.Storage.level_args_at_loop at h
    have hn : ¬ i < len := by scalar_tac
    simp only [hn, ite_false] at h
    cases Result.ok_injective h
    exact ⟨[], by simp, by simp⟩
  | k + 1, i, out, res, hk, hi, h => by
    unfold scope_backend.Storage.level_args_at_loop at h
    have hlt : i < len := by scalar_tac
    simp only [hlt, ite_true, lift, bind_ok] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨out1, hpush, h⟩ := bind_eq_ok h
    have hsize : Usize.size = 2 ^ 64 := by
      rw [Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq, w64]
    have hw : (Usize.wrapping_add (Usize.wrapping_add off 1#usize) i).val = off.val + 1 + i.val := by
      simp only [Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize, hsize]
      have : (1#usize).val = 1 := rfl
      rw [this]
      omega
    have hcell : arenaCell sc.level_args (off.val + 1 + i.val) = some x := by
      rw [← hw]; exact hla.arenaCell_of_level_args_uncached hx
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      simp only [Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize, hsize]
      have : (1#usize).val = 1 := rfl
      rw [this]
      omega
    obtain ⟨tail, htail, hmap⟩ := levelArgsLoop_of_ok w64 hla hoff hlen k _ out1 res
      (by rw [hi1]; omega) (by rw [hi1]; omega) h
    have hout1 : out1.data.val = out.data.val ++ [x] := by
      unfold smallvec.SmallVec.push at hpush
      obtain ⟨d, hd, hpush⟩ := bind_eq_ok hpush
      cases Result.ok_injective hpush
      exact vec_push_val hd
    refine ⟨x :: tail, by rw [htail, hout1]; simp, ?_⟩
    rw [hi1] at hmap
    simp only [List.range'_succ, List.mapM_cons, hcell, hmap]
    rfl

theorem constLevels_of_ok (w64 : System.Platform.numBits = 64) {sc : scope_backend.Storage}
    (hla : Leap.Refinement.Terms.ArenaWF sc.level_args)
    {p : scope_backend.PackedNode} {us : smallvec.SmallVec (Array U32 4#usize) U32}
    (h : scope_backend.Storage.const_universe_args_from_packed sc p = ok us) :
    constLevels sc p = some us.data.val := by
  unfold scope_backend.Storage.const_universe_args_from_packed scope_backend.PackedNode.decode_const_levels at h
  unfold constLevels
  by_cases h0 : p.b = 0#u32
  · simp only [h0, ite_true, bind_ok] at h ⊢
    unfold smallvec.SmallVec.new at h
    cases Result.ok_injective h; rfl
  · simp only [h0, ite_false] at h ⊢
    have hwide : scope_backend.WIDE_BIT = ok 0x80000000#u32 := by
      unfold scope_backend.WIDE_BIT; rfl
    simp only [hwide, bind_ok, lift] at h
    by_cases hw : (p.b &&& 0x80000000#u32) ≠ 0#u32
    · have hbne : ((p.b &&& 0x80000000#u32) != 0#u32) = true := by simpa using hw
      simp only [hbne, ite_true, bind_ok] at h ⊢
      have hmask : (~~~ 0x80000000#u32 : U32) = 0x7fffffff#u32 := by decide
      simp only [hmask] at h
      unfold smallvec.SmallVec.new at h
      simp only [bind_ok] at h
      unfold smallvec.SmallVec.push at h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw), vec_push_val hd]
      simp
    · have hz : (p.b &&& 0x80000000#u32) = 0#u32 := not_not.mp hw
      have hbne : ((p.b &&& 0x80000000#u32) != 0#u32) = false := by simp [hz]
      simp only [hbne, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
      unfold scope_backend.Storage.level_args_at at h
      obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨out, hcap, h⟩ := bind_eq_ok h
      have hout : out.data.val = [] := by
        unfold smallvec.SmallVec.with_capacity at hcap
        obtain ⟨sz, -, hcap⟩ := bind_eq_ok hcap
        dsimp only at hcap
        split at hcap
        · cases Result.ok_injective hcap; rfl
        · exact (vis_not_ok hcap).elim
      have hb0 : p.b.val ≠ 0 := fun hb => h0 (UScalar.eq_of_val_eq (by simpa using hb))
      have hoffv : (UScalar.cast .Usize (U32.wrapping_sub p.b 1#u32)).val = p.b.val - 1 := by
        rw [cast_usize_val]
        simp only [U32.wrapping_sub_val_eq]
        have : (1#u32).val = 1 := rfl
        have hlt : p.b.val < 2 ^ 32 := by scalar_tac
        have hs : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
        rw [this, hs]
        omega
      have hcell := hla.arenaCell_of_level_args_uncached hlen
      rw [hoffv] at hcell
      have hlenv : (UScalar.cast .Usize len).val = len.val := cast_usize_val len
      obtain ⟨tail, htail, hmap⟩ := levelArgsLoop_of_ok w64 hla (sc := sc)
        (off := UScalar.cast .Usize (U32.wrapping_sub p.b 1#u32)) (len := UScalar.cast .Usize len)
        (by rw [hoffv]; have : p.b.val < 2 ^ 32 := by scalar_tac
            omega) (by rw [hlenv]; scalar_tac)
        _ 0#usize out us (by rfl) (by simp) h
      rw [hcell, htail, hout, List.nil_append]
      simp only [hoffv, hlenv] at hmap
      have hz0 : (0#usize).val = 0 := rfl
      simp only [hz0, Nat.sub_zero] at hmap
      simpa [List.range_eq_range'] using hmap
  
/-- Under a 64-bit build, a node `Storage::unpack` returns at handle `e` is the node `termCell`
reads at `e`. `w64` is the end statement's `ExtractionAndHostPremises.platform64`, the target width of
the certified image. -/
theorem termCell_of_unpack (w64 : System.Platform.numBits = 64) {sc : scope_backend.Storage}
    (hpk : Leap.Refinement.Terms.ArenaWF sc.packed)
    (hex : Leap.Refinement.Terms.ArenaWF sc.extra)
    (hla : Leap.Refinement.Terms.ArenaWF sc.level_args)
    {e : U32}
    {n : expr_ast.Node} (h : scope_backend.Storage.unpack sc e = ok n) : termCell sc e.val = some n := by
  unfold scope_backend.Storage.unpack at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := hpk.arenaCell_of_packed_uncached hp
    rwa [cast_usize_val] at this
  unfold termCell
  simp only [hcell, Option.bind_eq_bind, Option.bind_some]
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view at h
  cases hk : p.kind <;> simp only [hk, bind_ok] at h ⊢
  case Bound | Free | «Sort» | App | Lam | Pi => cases Result.ok_injective h; rfl
  case Const =>
    obtain ⟨us, hus, h⟩ := bind_eq_ok h
    rw [constLevels_of_ok w64 hla hus]
    simp only [smallvec.SmallVec.into_vec, bind_ok] at h
    unfold expr_ast.universe_args.UniverseArgs.new at h
    simp only [alloc.vec.Vec.is_empty, bind_ok, lift] at h
    unfold universeArgsOfList
    by_cases he : us.data.val = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, bind_ok] at h ⊢
      cases Result.ok_injective h
      simp
    · have hne : us.data.val.isEmpty = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      dsimp only [Option.bind]
      rw [ite_eq_right he, dite_eq_left (alloc.vec.Vec.property _)]
      dsimp only [Option.bind]
      congr
      exact Slice.ext _ _ (by rw [Slice.from_val]; rfl)
  case Let | Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b, hb, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    dsimp only at h
    cases Result.ok_injective h
    unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once at ha
    simp only [lift, bind_ok] at ha
    have hx := hex.arenaCell_of_extra_uncached ha
    rw [cast_usize_val] at hx
    have h0 := getElem?_of_index_usize hv
    have h1 := getElem?_of_index_usize hb
    have hz0 : (0#usize).val = 0 := rfl
    have hz1 : (1#usize).val = 1 := rfl
    rw [hz0] at h0
    rw [hz1] at h1
    rw [hx]
    dsimp only [Option.bind]
    rw [h0]
    dsimp only [Option.bind]
    rw [h1]
  case Nat =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.nats) ha
    rw [cast_usize_val] at hx
    simp [hx]
  case Str =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.strs) ha
    rw [cast_usize_val] at hx
    simp [hx]

end Leap.EndStatement

