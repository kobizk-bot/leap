module

public import LeapRefinement.Host.Twin.Aliases
public import LeapRefinement.Host.Twin.Program
public import LeapRefinement.Host.PureRun
public import LeapRefinement.Terms.ArenaWF

/-! Accessor transfers: a returning pure run of a page-reading accessor on a legal cursor is the source accessor's
result, for a base whose pages read the image's records (`FlatBaseOK`). -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Generated (PageRecordKind)

@[expose] public section

namespace Leap.Host.Accessors

/-- A legal `pagesGet` reply is the record decoded from the image at its index. -/
theorem pagesGet_decode {o : Option InputId} {k : PageRecordKind} {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {v : k.Elem} {t : Nat}
    (h : LegalReply pureClosures o ⟨.pagesGet k, (p, i), v, t⟩) : k.record.decode p.cache.image i = ok v := by
  obtain ⟨σ, σ', hr⟩ := h
  cases hr with
  | pagesGet _ hdec =>
    have hrun : (pureDecodeUncached k p i).core _ = ok (v, []) := hdec
    cases k <;>
    · simp only [pureDecodeUncached, BodyImplementation.implementation] at hrun
      obtain ⟨hv, -⟩ := body_lift_ok hrun
      try simp only [storage.page_cache.Pages.decode_uncached, storage.page_cache.Cache.decode_uncached] at hv
      simpa [lift, alloc.sync.Arc.deref, PageRecordKind.record] using hv

theorem as_ref_ok {T : Type} {x : Option T} {y : Option T} (h : core.option.Option.as_ref x = ok y) : x = y := by
  simpa [core.option.Option.as_ref] using h

/-- The twin's `Base::get_packed` core at each page record kind. -/
noncomputable def twinGetPacked : (k : PageRecordKind) → storage.Base k.Elem → Usize → Body pureSignature (Option k.Elem)
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .PairArcStrU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Arc_Str_U32_PairArcStrU32
  | .PairNameKeyU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_NameKey_U32_PairNameKeyU32
  | .PairU32ArcDecl => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Decl_PairU32ArcDecl
  | .PairU32ArcInstalled => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Installed_PairU32ArcInstalled
  | .PairU32ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Str_PairU32ArcStr
  | .PairU32U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_PairU32U32
  | .PairU32VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Vec_PairU32VecU32
  | .PairUnivU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Univ_U32_PairUnivU32
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U64
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_String_ArcString
  | .VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U32_VecU32
  | .VecU64 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U64_VecU64
  | .OptionArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Option_Arc_Str_OptionArcStr
  | .NameKey => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.NameKey
  | .Univ => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Univ
  | .PackedNode => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.PackedNode

/-- The page record kinds whose `Base::get` the kernel calls. -/
inductive GetKind where
  | PairArcStrU32
  | PairNameKeyU32
  | PairU32ArcDecl
  | PairU32ArcInstalled
  | PairU32ArcStr
  | PairU32U32
  | PairU32VecU32
  | PairUnivU32
  | U32
  | ArcStr
  | VecU32
  | VecU64
  | OptionArcStr

/-- The page record kind of a `GetKind`. -/
abbrev GetKind.kind : GetKind → PageRecordKind
  | .PairArcStrU32 => .PairArcStrU32
  | .PairNameKeyU32 => .PairNameKeyU32
  | .PairU32ArcDecl => .PairU32ArcDecl
  | .PairU32ArcInstalled => .PairU32ArcInstalled
  | .PairU32ArcStr => .PairU32ArcStr
  | .PairU32U32 => .PairU32U32
  | .PairU32VecU32 => .PairU32VecU32
  | .PairUnivU32 => .PairUnivU32
  | .U32 => .U32
  | .ArcStr => .ArcStr
  | .VecU32 => .VecU32
  | .VecU64 => .VecU64
  | .OptionArcStr => .OptionArcStr

/-- The twin's `Base::get` core at each kind it is called at. -/
noncomputable def twinGet : (g : GetKind) → storage.Base g.kind.Elem → Usize → Body pureSignature (Option g.kind.Elem)
  | .PairArcStrU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32
  | .PairNameKeyU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_NameKey_U32_PairNameKeyU32
  | .PairU32ArcDecl => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Decl_PairU32ArcDecl
  | .PairU32ArcInstalled => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled
  | .PairU32ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Str_PairU32ArcStr
  | .PairU32U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_PairU32U32
  | .PairU32VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Vec_PairU32VecU32
  | .PairUnivU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Univ_U32_PairUnivU32
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.U32
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get.Arc_Str_ArcStr
  | .VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U32_VecU32
  | .VecU64 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64
  | .OptionArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr

private theorem packed_lift_replay {α : Type} {v : Result α} {o : α} {q rest : Cursor pureSignature}
    (h : (Body.lift v).eval (Body.lift v).entry q = ok (o, rest)) :
    v = ok o ∧ ∃ used, q = used ++ rest ∧ Matches pureSourceCall used := by
  obtain ⟨hv, hrest⟩ := body_lift_ok h
  exact ⟨hv, [], hrest.symm, by simp [Matches]⟩

private def pageKindSplitsElse : PageRecordKind → Bool
  | .PairU32ArcInstalled | .PairU32ArcStr | .PairU32U32 | .PairU32VecU32
  | .VecU32 | .VecU64 | .OptionArcStr => false
  | _ => true

private def twinGetPackedElse (split : Bool) (k : PageRecordKind)
    (val : storage.Flat k.Elem) (i : Usize) : Body pureSignature (Option k.Elem) :=
  let pp := core.slice.Slice.partition_point
    {
      FnOnceInst :=
        {
          call_once := fun (c : Usize) (c1 : storage.Chunk k.Elem) => do
            let (b, _) ← ok (decide (c1.start ≤ c), c)
            ok b },
      call_mut := fun (c : Usize) (tupled_args : storage.Chunk k.Elem) =>
        ok (decide (tupled_args.start ≤ c), c) }
    val.chunks.deref i
  let after (i1 : Usize) : Result (Option k.Elem) := do
    let o1 ← lift (i1.checked_sub 1#usize)
    match o1 with
    | some val1 => do
      let chunk ←
        alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice (storage.Chunk k.Elem))
            val.chunks val1
      let v ← lift chunk.values.deref
      let s1 : Slice k.Elem := v.deref
      let i2 ← lift (i.wrapping_sub chunk.start)
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice k.Elem) s1 i2
    | none => ok none
  if split then
    (Body.lift pp).bind fun i1 => Body.lift (after i1)
  else
    Body.lift (do let i1 ← pp; after i1)

private theorem twinGetPacked_eq_body (k : PageRecordKind) (self : storage.Base k.Elem) (i : Usize) :
    twinGetPacked k self i =
      (Body.lift (core.option.Option.as_ref self.flat)).bind fun a =>
        Option.casesOn a (Body.lift (ok none)) fun val =>
          if _ : i ≥ val.sealed_len then
            Body.lift
              (have s := val.tail.deref;
              do
              let i1 ← lift (i.wrapping_sub val.sealed_len)
              core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice k.Elem) s i1)
          else
            if _ : i < val.prefix_len then
              (Body.lift (core.option.Option.as_ref val.pages)).bind fun a =>
                Option.casesOn a (Body.lift (ok none)) fun val =>
                  (Body.read (σ := pureSignature) (PureSite.pagesGet k) (val, i)).bind fun a => Body.lift (ok (some a))
            else
              twinGetPackedElse (pageKindSplitsElse k) k val i := by
  cases k with
  | ArrayU322 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body self i
  | PairArcStrU32 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Arc_Str_U32_PairArcStrU32.eq_body self i
  | PairNameKeyU32 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_NameKey_U32_PairNameKeyU32.eq_body self i
  | PairU32ArcDecl => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body self i
  | PairU32ArcInstalled => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body self i
  | PairU32ArcStr => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Str_PairU32ArcStr.eq_body self i
  | PairU32U32 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_PairU32U32.eq_body self i
  | PairU32VecU32 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Vec_PairU32VecU32.eq_body self i
  | PairUnivU32 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Univ_U32_PairUnivU32.eq_body self i
  | U32 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U32.eq_body self i
  | U64 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U64.eq_body self i
  | ArcBigUint => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_BigUint_ArcBigUint.eq_body self i
  | ArcStr => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_Str_ArcStr.eq_body self i
  | ArcString => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_String_ArcString.eq_body self i
  | VecU32 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U32_VecU32.eq_body self i
  | VecU64 => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U64_VecU64.eq_body self i
  | OptionArcStr => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Option_Arc_Str_OptionArcStr.eq_body self i
  | NameKey => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.NameKey.eq_body self i
  | Univ => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Univ.eq_body self i
  | PackedNode => exact Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.PackedNode.eq_body self i

/-- The page replies consumed by a packed-base read agree with the source calls. -/
theorem get_packed_replay (k : PageRecordKind) {b : storage.Base k.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {o : Option k.Elem}
    (hb : FlatBaseOK k.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGetPacked k b i).eval (twinGetPacked k b i).entry q = ok (o, rest)) :
    storage.Base.get_packed k.record b i = ok o ∧
      ∃ used, q = used ++ rest ∧ Matches pureSourceCall used := by
  rw [twinGetPacked_eq_body] at h
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  have hfl := as_ref_ok hfo
  unfold storage.Base.get_packed
  rw [hfo, bind_ok]
  cases fo with
  | none => exact packed_lift_replay h
  | some fl =>
    dsimp only at h ⊢
    by_cases hs : i ≥ fl.sealed_len
    · replace h := (body_dite_pos hs).symm.trans h
      simp only [hs, ↓reduceIte]
      exact packed_lift_replay h
    · replace h := (body_dite_neg hs).symm.trans h
      simp only [hs, ↓reduceIte]
      by_cases hp : i < fl.prefix_len
      · replace h := (body_dite_pos hp).symm.trans h
        simp only [hp, ↓reduceIte]
        obtain ⟨po, hpo, h⟩ := body_bind_lift_ok h
        rw [hpo, bind_ok]
        cases po with
        | none => exact packed_lift_replay h
        | some pg =>
          dsimp only at h ⊢
          obtain ⟨(v : k.Elem), mid, hr, h⟩ := body_bind_ok h
          obtain ⟨t, hqe⟩ := body_read_ok hr
          obtain ⟨hv, hrest⟩ := body_lift_ok h
          have hdec := pagesGet_decode (hq _ (by rw [hqe]; exact List.mem_cons_self ..))
          obtain ⟨-, -, -, -, -, hpages, -⟩ := hb.flatOK fl hfl
          obtain ⟨hcl, hread⟩ := hpages pg (as_ref_ok hpo)
          obtain ⟨v', hv', hget⟩ := hread.get (show i.val < pg.cache.len.val by rw [hcl]; exact hp)
          cases Result.ok_injective (hdec.symm.trans hv')
          rw [hget, bind_ok]
          subst rest
          subst q
          refine ⟨hv, [_], rfl, ?_⟩
          intro reply mem
          obtain rfl := List.mem_singleton.mp mem
          exact hget
      · replace h := (body_dite_neg hp).symm.trans h
        simp only [hp, ↓reduceIte]
        cases hsp : pageKindSplitsElse k <;> rw [hsp] at h <;> dsimp only [twinGetPackedElse, ite_true, ite_false] at h
        · exact packed_lift_replay h
        · obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
          obtain ⟨hsrc, used, hpre, hm⟩ := packed_lift_replay h
          have hi1' :
              core.slice.Slice.partition_point
                (storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool k.record)
                fl.chunks.deref i = ok i1 := hi1
          exact ⟨by rw [hi1', bind_ok]; exact hsrc, used, hpre, hm⟩


/-- A returning pure run of `Base::get_packed` on a cursor of legal replies reads what the source reads, for a
well-formed flat base. -/
theorem get_packed_transfer (k : PageRecordKind) {b : storage.Base k.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {o : Option k.Elem}
    (hb : FlatBaseOK k.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGetPacked k b i).eval (twinGetPacked k b i).entry q = ok (o, rest)) :
    storage.Base.get_packed k.record b i = ok o := by
  exact (get_packed_replay k hb hq h).1

/-- A returning pure run of `Base::get` on a cursor of legal replies reads what the source reads, for a well-formed
flat base. -/
theorem get_transfer (g : GetKind) {b : storage.Base g.kind.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {o : Option g.kind.Elem}
    (hb : FlatBaseOK g.kind.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGet g b i).eval (twinGet g b i).entry q = ok (o, rest)) :
    storage.Base.get g.kind.record b i = ok o := by
  cases g <;> simp only [twinGet] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_NameKey_U32_PairNameKeyU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Str_PairU32ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_PairU32U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Vec_PairU32VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Univ_U32_PairUnivU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U32_VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr.eq_body] at h) <;>
  · obtain ⟨vo, hvo, h⟩ := body_bind_lift_ok h
    unfold storage.Base.get
    dsimp only
    rw [hvo, bind_ok]
    cases vo with
    | none =>
      dsimp only at h ⊢
      by_cases hn : core.option.Option.is_none b.flat = true
      · replace h := (body_dite_pos hn).symm.trans h
        simp only [hn, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hn).symm.trans h
        simp only [hn, ↓reduceIte, Bool.false_eq_true]
        exact get_packed_transfer _ hb hq h
    | some v =>
      dsimp only at h ⊢
      exact (body_lift_ok h).1

/-- The twin's `Base::index` core at each kind `Base::get` is called at. -/
noncomputable def twinBaseIndex : (g : GetKind) → storage.Base g.kind.Elem → Usize → Body pureSignature g.kind.Elem
  | .PairArcStrU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32
  | .PairNameKeyU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_NameKey_U32_PairNameKeyU32
  | .PairU32ArcDecl =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Decl_PairU32ArcDecl
  | .PairU32ArcInstalled =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled
  | .PairU32ArcStr =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Str_PairU32ArcStr
  | .PairU32U32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_PairU32U32
  | .PairU32VecU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Vec_PairU32VecU32
  | .PairUnivU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Univ_U32_PairUnivU32
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.U32
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr
  | .VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U32_VecU32
  | .VecU64 => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U64_VecU64
  | .OptionArcStr =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Option_Arc_Str_OptionArcStr

/-- A returning pure run of `Base::get_packed` on a legal cursor gives the source equation without a
`FlatBaseOK` premise whenever the record kind's decoder always panics, ruling out a returning `pagesGet`. -/
theorem get_packed_transfer_of_panic (k : PageRecordKind)
    (hpanic : ∀ img i, k.record.decode img i = .fail .panic)
    {b : storage.Base k.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {o : Option k.Elem}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGetPacked k b i).eval (twinGetPacked k b i).entry q = ok (o, rest)) :
    storage.Base.get_packed k.record b i = ok o := by
  rw [twinGetPacked_eq_body] at h
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  unfold storage.Base.get_packed
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some fl =>
    dsimp only at h ⊢
    by_cases hs : i ≥ fl.sealed_len
    · replace h := (body_dite_pos hs).symm.trans h
      simp only [hs, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hs).symm.trans h
      simp only [hs, ↓reduceIte]
      by_cases hp : i < fl.prefix_len
      · replace h := (body_dite_pos hp).symm.trans h
        simp only [hp, ↓reduceIte]
        obtain ⟨po, hpo, h⟩ := body_bind_lift_ok h
        rw [hpo, bind_ok]
        cases po with
        | none => exact (body_lift_ok h).1
        | some pg =>
          dsimp only at h ⊢
          obtain ⟨(v : k.Elem), _, hr, _⟩ := body_bind_ok h
          obtain ⟨t, hqe⟩ := body_read_ok hr
          have hdec := pagesGet_decode (hq _ (by rw [hqe]; exact List.mem_cons_self ..))
          rw [hpanic] at hdec
          exact absurd hdec (by simp)
      · replace h := (body_dite_neg hp).symm.trans h
        simp only [hp, ↓reduceIte]
        cases hsp : pageKindSplitsElse k <;> rw [hsp] at h <;> dsimp only [twinGetPackedElse, ite_true, ite_false] at h
        · exact (body_lift_ok h).1
        · obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
          have hi1' :
              core.slice.Slice.partition_point
                (storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool k.record)
                fl.chunks.deref i = ok i1 := hi1
          rw [hi1', bind_ok]
          exact (body_lift_ok h).1

/-- A returning pure run of `Base::get` on a legal cursor gives the source equation without a
`FlatBaseOK` premise whenever the record kind's decoder always panics. -/
theorem get_transfer_of_panic (g : GetKind)
    (hpanic : ∀ img i, g.kind.record.decode img i = .fail .panic)
    {b : storage.Base g.kind.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {o : Option g.kind.Elem}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGet g b i).eval (twinGet g b i).entry q = ok (o, rest)) :
    storage.Base.get g.kind.record b i = ok o := by
  cases g <;> simp only [twinGet] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_NameKey_U32_PairNameKeyU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Str_PairU32ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_PairU32U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Vec_PairU32VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Univ_U32_PairUnivU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U32_VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr.eq_body] at h) <;>
  · obtain ⟨vo, hvo, h⟩ := body_bind_lift_ok h
    unfold storage.Base.get
    dsimp only
    rw [hvo, bind_ok]
    cases vo with
    | none =>
      dsimp only at h ⊢
      by_cases hn : core.option.Option.is_none b.flat = true
      · replace h := (body_dite_pos hn).symm.trans h
        simp only [hn, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hn).symm.trans h
        simp only [hn, ↓reduceIte, Bool.false_eq_true]
        exact get_packed_transfer_of_panic _ hpanic hq h
    | some v =>
      dsimp only at h ⊢
      exact (body_lift_ok h).1

/-- A returning pure run of `Base::index` on a legal cursor gives the source equation without a
`FlatBaseOK` premise whenever the record kind's decoder always panics. -/
theorem baseIndex_of_panic (g : GetKind)
    (hpanic : ∀ img i, g.kind.record.decode img i = .fail .panic)
    {b : storage.Base g.kind.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {v : g.kind.Elem}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinBaseIndex g b i).eval (twinBaseIndex g b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index g.kind.record b i = ok v := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  cases g <;> simp only [twinBaseIndex] at h <;>
    (first
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_NameKey_U32_PairNameKeyU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Str_PairU32ArcStr.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_PairU32U32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Vec_PairU32VecU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Univ_U32_PairUnivU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.U32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U32_VecU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U64_VecU64.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Option_Arc_Str_OptionArcStr.eq_body] at h) <;>
  · obtain ⟨o, _, hg, h⟩ := body_bind_ok h
    rw [get_transfer_of_panic _ hpanic hq hg, bind_ok]
    exact (body_lift_ok h).1

/-- The page record kinds whose `Base::get_with_tail` (through `Arena::get`, `Arena::index`, `Arena::try_get`) the kernel
calls. -/
inductive TailKind where
  | ArcBigUint
  | ArcStr
  | ArcString
  | ArrayU322
  | NameKey
  | PackedNode
  | U32
  | U64
  | Univ

/-- The page record kind of a `TailKind`. -/
abbrev TailKind.kind : TailKind → PageRecordKind
  | .ArcBigUint => .ArcBigUint
  | .ArcStr => .ArcStr
  | .ArcString => .ArcString
  | .ArrayU322 => .ArrayU322
  | .NameKey => .NameKey
  | .PackedNode => .PackedNode
  | .U32 => .U32
  | .U64 => .U64
  | .Univ => .Univ

/-- The kinds whose `Arena::try_get` the kernel calls. -/
inductive TryKind where
  | ArcStr
  | NameKey
  | Univ

/-- The `TailKind` of a `TryKind`. -/
abbrev TryKind.tail : TryKind → TailKind
  | .ArcStr => .ArcStr
  | .NameKey => .NameKey
  | .Univ => .Univ

/-- The twin's `storage.Base.get_with_tail` core at each kind. -/
noncomputable def twinGetWithTail : (t : TailKind) → storage.Base t.kind.Elem → Usize → Slice t.kind.Elem → Body pureSignature (Option t.kind.Elem)
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Univ

/-- The twin's `verified_arena.Arena.get` core at each kind. -/
noncomputable def twinArenaGet : (t : TailKind) → verified_arena.Arena t.kind.Elem → Usize → Body pureSignature t.kind.Elem
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Univ

/-- The twin's `verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index` core at each kind. -/
noncomputable def twinArenaIndex : (t : TailKind) → verified_arena.Arena t.kind.Elem → Usize → Body pureSignature t.kind.Elem
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Univ

/-- The twin's `storage.producer.Base.get_uncached` core at each kind. -/
noncomputable def twinBaseGetUncached : (t : TailKind) → storage.Base t.kind.Elem → Usize → Body pureSignature (storage.producer.EntryRef t.kind.Elem)
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Univ

/-- The twin's `storage.producer.Arena.get_uncached` core at each kind. -/
noncomputable def twinArenaGetUncached : (t : TailKind) → verified_arena.Arena t.kind.Elem → Usize → Body pureSignature (storage.producer.EntryRef t.kind.Elem)
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Univ

/-- The twin's `Arena::try_get` core at each kind. -/
noncomputable def twinArenaTryGet : (t : TryKind) → verified_arena.Arena t.tail.kind.Elem → Usize → Body pureSignature (Option t.tail.kind.Elem)
  | .ArcStr => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Arc_Str_ArcStr
  | .NameKey => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.NameKey
  | .Univ => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Univ

/-- The shared payloads whose `arc_exclusive_mut` the kernel calls. -/
inductive ExclKind where
  | natsBase
  | nameBase
  | strsBase
  | pairBase
  | nameKeyBase
  | packedBase
  | levelArgsBase
  | wideMasksBase
  | levelBase
  | nameMap
  | hintMap
  | declMap
  | levelInterner

/-- The `PureArcKind` of an `ExclKind`. -/
abbrev ExclKind.arc : ExclKind → PureArcKind
  | .natsBase => .natsBase
  | .nameBase => .nameBase
  | .strsBase => .strsBase
  | .pairBase => .pairBase
  | .nameKeyBase => .nameKeyBase
  | .packedBase => .packedBase
  | .levelArgsBase => .levelArgsBase
  | .wideMasksBase => .wideMasksBase
  | .levelBase => .levelBase
  | .nameMap => .nameMap
  | .hintMap => .hintMap
  | .declMap => .declMap
  | .levelInterner => .levelInterner

/-- The twin's `arc_exclusive_mut` core at each payload. -/
noncomputable def twinArcExclusiveMut : (x : ExclKind) → alloc.sync.Arc x.arc.Val → Body pureSignature (x.arc.Val × (x.arc.Val → alloc.sync.Arc x.arc.Val))
  | .natsBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_BigUint
  | .nameBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_Str
  | .strsBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_String
  | .pairBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Array_U32_ofNat_Nat_instOfNatNat__proof_1
  | .nameKeyBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_NameKey
  | .packedBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_PackedNode
  | .levelArgsBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U32
  | .wideMasksBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U64
  | .levelBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Univ
  | .nameMap => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Arc_Str_U32
  | .hintMap => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32
  | .declMap => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32_Arc_Decl
  | .levelInterner => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Univ_U32

/-- A returning pure run of `Base::get_with_tail` on a cursor of legal replies reads what the source reads, for a
well-formed flat base. -/
theorem get_with_tail_transfer (t : TailKind) {b : storage.Base t.kind.Elem} {i : Usize} {tail : Slice t.kind.Elem}
    {own : Option InputId} {q rest : Cursor pureSignature} {o : Option t.kind.Elem}
    (hb : FlatBaseOK t.kind.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGetWithTail t b i tail).eval (twinGetWithTail t b i tail).entry q = ok (o, rest)) :
    storage.Base.get_with_tail t.kind.record b i tail = ok o := by
  cases t <;> simp only [twinGetWithTail] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Univ.eq_body] at h) <;>
  · obtain ⟨vo, hvo, h⟩ := body_bind_lift_ok h
    unfold storage.Base.get_with_tail
    dsimp only
    rw [hvo, bind_ok]
    cases vo with
    | none =>
      dsimp only at h ⊢
      obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
      rw [hi1, bind_ok]
      obtain ⟨o1, ho1, h⟩ := body_bind_lift_ok h
      rw [ho1, bind_ok]
      cases o1 with
      | none => exact get_packed_transfer _ hb hq h
      | some v => exact (body_lift_ok h).1
    | some v => exact (body_lift_ok h).1

/-- A returning pure run of `Arena::get` on a cursor of legal replies reads what the source reads, for an arena whose
base is a well-formed flat base. -/
theorem arena_get_transfer (t : TailKind) {a : verified_arena.Arena t.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {v : t.kind.Elem}
    (hb : FlatBaseOK t.kind.record a.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArenaGet t a i).eval (twinArenaGet t a i).entry q = ok (v, rest)) :
    verified_arena.Arena.get t.kind.record a i = ok v := by
  cases t <;> simp only [twinArenaGet] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Univ.eq_body] at h) <;>
  · obtain ⟨b, hb', h⟩ := body_bind_lift_ok h
    obtain ⟨o, mid, h1, h2⟩ := body_bind_ok h
    cases Result.ok_injective hb'
    unfold verified_arena.Arena.get
    rw [hb', bind_ok]
    dsimp only
    rw [get_with_tail_transfer _ (b := a.base.deref) hb hq h1, bind_ok]
    exact (body_lift_ok h2).1

/-- `Arena::index` is `Arena::get`. -/
theorem arena_index_transfer (t : TailKind) {a : verified_arena.Arena t.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {v : t.kind.Elem}
    (hb : FlatBaseOK t.kind.record a.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArenaIndex t a i).eval (twinArenaIndex t a i).entry q = ok (v, rest)) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.kind.record a i = ok v := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
  cases t <;> simp only [twinArenaIndex] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Univ.eq_body] at h) <;>
  exact arena_get_transfer _ hb hq h

/-- A returning pure run of `Base::get_uncached` on a cursor of legal replies reads what the source reads, for a
well-formed flat base. -/
theorem base_get_uncached_transfer (t : TailKind) {b : storage.Base t.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {er : storage.producer.EntryRef t.kind.Elem}
    (hb : FlatBaseOK t.kind.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinBaseGetUncached t b i).eval (twinBaseGetUncached t b i).entry q = ok (er, rest)) :
    storage.producer.Base.get_uncached t.kind.record b i = ok er := by
  cases t <;> simp only [twinBaseGetUncached] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.Univ.eq_body] at h) <;>
  · obtain ⟨vo, hvo, h⟩ := body_bind_lift_ok h
    unfold storage.producer.Base.get_uncached
    dsimp only
    rw [hvo, bind_ok]
    cases vo with
    | some v => exact (body_lift_ok h).1
    | none =>
      dsimp only at h ⊢
      obtain ⟨o1, ho1, h⟩ := body_bind_lift_ok h
      rw [ho1, bind_ok]
      obtain ⟨fl, hfl, h⟩ := body_bind_lift_ok h
      rw [hfl, bind_ok]
      by_cases hge : i ≥ fl.prefix_len
      · replace h := (body_dite_pos hge).symm.trans h
        simp only [hge, ↓reduceIte]
        obtain ⟨o2, mid, hp, h⟩ := body_bind_ok h
        rw [get_packed_transfer _ hb hq hp, bind_ok]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hge).symm.trans h
        simp only [hge, ↓reduceIte]
        obtain ⟨o2, ho2, h⟩ := body_bind_lift_ok h
        obtain ⟨p, hp, h⟩ := body_bind_lift_ok h
        obtain ⟨val, hval, h⟩ := body_bind_lift_ok h
        rw [ho2, bind_ok, hp, bind_ok]
        unfold storage.page_cache.Pages.decode_uncached storage.page_cache.Cache.decode_uncached
        erw [hval, bind_ok]
        exact (body_lift_ok h).1

/-- A returning pure run of `Arena::get_uncached` on a cursor of legal replies reads what the source reads, for an
arena whose base is a well-formed flat base. -/
theorem arena_get_uncached_transfer (t : TailKind) {a : verified_arena.Arena t.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {er : storage.producer.EntryRef t.kind.Elem}
    (hb : FlatBaseOK t.kind.record a.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArenaGetUncached t a i).eval (twinArenaGetUncached t a i).entry q = ok (er, rest)) :
    storage.producer.Arena.get_uncached t.kind.record a i = ok er := by
  cases t <;> simp only [twinArenaGetUncached] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.Univ.eq_body] at h) <;>
  · obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
    unfold storage.producer.Arena.get_uncached
    rw [hi1, bind_ok]
    by_cases hlt : i < i1
    · replace h := (body_dite_pos hlt).symm.trans h
      simp only [hlt, ↓reduceIte]
      obtain ⟨b, hb', h⟩ := body_bind_lift_ok h
      rw [hb', bind_ok]
      unfold verified_arena.Arena.impl.base at hb'
      simp only [alloc.sync.Arc.deref] at hb'
      cases Result.ok_injective hb'
      exact base_get_uncached_transfer _ hb hq h
    · replace h := (body_dite_neg hlt).symm.trans h
      simp only [hlt, ↓reduceIte]
      obtain ⟨v, mid, hi, h⟩ := body_bind_ok h
      rw [arena_index_transfer _ hb hq hi, bind_ok]
      exact (body_lift_ok h).1

/-- A returning pure run of `Arena::try_get` on a cursor of legal replies reads what the source reads, for an arena
whose base is a well-formed flat base. -/
theorem arena_try_get_transfer (t : TryKind) {a : verified_arena.Arena t.tail.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {o : Option t.tail.kind.Elem}
    (hb : FlatBaseOK t.tail.kind.record a.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArenaTryGet t a i).eval (twinArenaTryGet t a i).entry q = ok (o, rest)) :
    verified_arena.Arena.try_get t.tail.kind.record a i = ok o := by
  cases t <;> simp only [twinArenaTryGet] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Univ.eq_body] at h) <;>
  · obtain ⟨b, hb', h⟩ := body_bind_lift_ok h
    cases Result.ok_injective hb'
    unfold verified_arena.Arena.try_get
    rw [hb', bind_ok]
    exact get_with_tail_transfer _ hb hq h

/-- A returning pure run of `arc_exclusive_mut` on a cursor of legal replies returns what the source returns: a legal
`Arc::get_mut` reply that lets the run return hands out the payload with the identity write-back. -/
theorem arc_exclusive_mut_transfer (x : ExclKind) {a : alloc.sync.Arc x.arc.Val} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : x.arc.Val × (x.arc.Val → alloc.sync.Arc x.arc.Val)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArcExclusiveMut x a).eval (twinArcExclusiveMut x a).entry q = ok (r, rest)) :
    verified_exclusive.arc_exclusive_mut a = ok r := by
  cases x <;> simp only [twinArcExclusiveMut] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_BigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_Str.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_String.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Array_U32_ofNat_Nat_instOfNatNat__proof_1.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Univ.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Arc_Str_U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32_Arc_Decl.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Univ_U32.eq_body] at h) <;>
  · obtain ⟨⟨ro, back⟩, mid, hr, h⟩ := body_bind_ok h
    obtain ⟨tk, hqe⟩ := body_read_ok hr
    obtain ⟨σ, σ', hok⟩ := hq _ (by rw [hqe]; exact List.mem_cons_self ..)
    have hv := (body_lift_ok h).1
    unfold verified_exclusive.arc_exclusive_mut
    rw [alloc.sync.Arc.get_mut.eq_source]
    unfold alloc.sync.Arc.get_mut.source
    cases hok with
    | arcGetMut hsome hnone =>
      cases ro with
      | none => simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv
      | some y =>
        obtain ⟨rfl, hback⟩ := hsome y rfl
        simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv ⊢
        rw [← hv]
        congr 1
        funext t1
        exact (hback t1).symm


/-- A successful exclusive borrow lends the original payload and its write-back returns the replacement. -/
theorem arc_exclusive_mut_frame {T : Type} {a : alloc.sync.Arc T}
    {payload : T} {back : T → alloc.sync.Arc T}
    (h : verified_exclusive.arc_exclusive_mut a = ok (payload, back)) :
    payload = a ∧ ∀ value, back value = value := by
  have source : verified_exclusive.arc_exclusive_mut a = ok (a, fun value => value) := by
    unfold verified_exclusive.arc_exclusive_mut
    rw [alloc.sync.Arc.get_mut.eq_source]
    simp [alloc.sync.Arc.get_mut.source, bind_ok, core.option.Option.expect0Mut1T0,
      core.option.Option.unwrapMut0T0]
  have frame := Result.ok_injective (h.symm.trans source)
  cases frame
  exact ⟨rfl, fun _ => rfl⟩

/-- `Arena::push` writes the tail only: the base the arena transfers read is the same. -/
theorem arena_push_base {T : Type} {a a' : verified_arena.Arena T} {x : T}
    (h : verified_arena.Arena.push a x = ok a') : a'.base = a.base := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- A legal raw `Arc::get_mut` reply (`PureSite.arcGetMut`): either the payload, with the identity write-back, which
is what the source's `Arc::get_mut` returns, or `none` with a write-back of the `Arc` itself. The source never returns
`none`, so a run that takes the `none` arm has no source equation of its own: its caller relates that arm to the
source's `some` arm. -/
theorem arc_get_mut_reply (k : PureArcKind) {a : alloc.sync.Arc k.Val} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option k.Val × (Option k.Val → alloc.sync.Arc k.Val)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Body.read (σ := pureSignature) (PureSite.arcGetMut k) a).eval
      (Body.read (σ := pureSignature) (PureSite.arcGetMut k) a).entry q = ok (r, rest)) :
    (r.1 = some a ∧ (∀ y, r.2 (some y) = y) ∧
        alloc.sync.Arc.get_mut alloc.alloc.Global a = ok (some a, fun o => o.getD a)) ∨
      (r.1 = none ∧ r.2 none = a) := by
  obtain ⟨t, hqe⟩ := body_read_ok h
  obtain ⟨σ, σ', hok⟩ := hq _ (by rw [hqe]; exact List.mem_cons_self ..)
  cases hok with
  | arcGetMut hsome hnone =>
    obtain ⟨o, back⟩ := r
    cases o with
    | none => exact .inr ⟨rfl, hnone rfl⟩
    | some x =>
      obtain ⟨rfl, hback⟩ := hsome x rfl
      exact .inl ⟨rfl, hback, by rw [alloc.sync.Arc.get_mut.eq_source]; rfl⟩

/-! ### `storage.Map` at each instantiation the kernel calls

One lemma per twin alias, stated on the source call exactly as the kernel makes it. A map's reads go through its flat
backing's entries (`Base::index`), so the premise is `FlatBaseOK` of those entries. -/

theorem bind_ok_of {α β : Type} {x : Result α} {a : α} {f : α → Result β} (h : x = ok a) :
    Std.bind x f = f a := by rw [h, bind_ok]

/-- `Base::index` at `PairArcStrU32`. -/
theorem baseIndex_PairArcStrU32 {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hb : FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32 b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32 b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord b i = ok v := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32.eq_body] at h
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  obtain ⟨o, mid, hg, h2⟩ := body_bind_ok h
  have hg' : storage.Base.get Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord b i = ok o := get_transfer .PairArcStrU32 hb hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h2).1

/-- `Base::index` at `PairNameKeyU32`. -/
theorem baseIndex_PairNameKeyU32 {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hb : FlatBaseOK Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_NameKey_U32_PairNameKeyU32 b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_NameKey_U32_PairNameKeyU32 b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord b i = ok v := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_NameKey_U32_PairNameKeyU32.eq_body] at h
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  obtain ⟨o, mid, hg, h2⟩ := body_bind_ok h
  have hg' : storage.Base.get Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord b i = ok o := get_transfer .PairNameKeyU32 hb hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h2).1

/-- `Base::index` at `PairU32ArcDecl`. -/
theorem baseIndex_PairU32ArcDecl {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hb : FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Decl_PairU32ArcDecl b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Decl_PairU32ArcDecl b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord b i = ok v := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body] at h
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  obtain ⟨o, mid, hg, h2⟩ := body_bind_ok h
  have hg' : storage.Base.get Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord b i = ok o := get_transfer .PairU32ArcDecl hb hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h2).1

/-- `Base::index` at `PairU32ArcInstalled` (`PairU32ArcInstalled.decode` panics). -/
theorem baseIndex_PairU32ArcInstalled {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord b i = ok v :=
  baseIndex_of_panic .PairU32ArcInstalled (fun _ _ => rfl) hq h

/-- `Base::index` at `PairU32ArcStr` (`PairU32ArcStr.decode` panics). -/
theorem baseIndex_PairU32ArcStr {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Str_PairU32ArcStr b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Str_PairU32ArcStr b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord b i = ok v :=
  baseIndex_of_panic .PairU32ArcStr (fun _ _ => rfl) hq h

/-- `Base::index` at `PairU32U32` (`PairU32U32.decode` panics). -/
theorem baseIndex_PairU32U32 {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_PairU32U32 b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_PairU32U32 b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord b i = ok v :=
  baseIndex_of_panic .PairU32U32 (fun _ _ => rfl) hq h

/-- `Base::index` at `PairU32VecU32` (`PairU32VecU32.decode` panics). -/
theorem baseIndex_PairU32VecU32 {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Vec_PairU32VecU32 b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Vec_PairU32VecU32 b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord b i = ok v :=
  baseIndex_of_panic .PairU32VecU32 (fun _ _ => rfl) hq h

/-- `Base::index` at `PairUnivU32`. -/
theorem baseIndex_PairUnivU32 {b} {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v}
    (hb : FlatBaseOK Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Univ_U32_PairUnivU32 b i).eval (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Univ_U32_PairUnivU32 b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord b i = ok v := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Univ_U32_PairUnivU32.eq_body] at h
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  obtain ⟨o, mid, hg, h2⟩ := body_bind_ok h
  have hg' : storage.Base.get Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord b i = ok o := get_transfer .PairUnivU32 hb hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h2).1

theorem mapGetBaseLoop_Arc_Str_U32_Global_Blanket_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32)} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str × Aeneas.Std.U32)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option (Aeneas.Std.U32) ⊕ Unit}
    (hb : FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_Blanket_PairArcStrU32 m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_Blanket_PairArcStrU32 m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) (Kernel.core.borrow.Borrow.Blanket (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_Blanket_PairArcStrU32.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option (Aeneas.Std.U32) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option (Aeneas.Std.U32) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q → p.2.2.1 = val →
        Kernel.storage.Map.get_base_loop (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) (Kernel.core.borrow.Borrow.Blanket (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq rfl
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq hval => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at hval run ⊢
  subst v0
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    have hval_t : ∀ t, s1 = Sum.inr t → t.2.2.1 = val := by
      intro t ht
      subst ht
      have hX' := hX
      by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX'
        cases Result.ok_injective (MBody.evalWith_lift_ok hX').1
      · rw [dite_eq_right he] at hX'
        obtain ⟨i, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨i1, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨s2, mid2, -, hX'⟩ := MBody.evalWith_bind_ok hX'
        have hl := (MBody.evalWith_lift_ok hX').1
        cases s2 with
        | inl _ =>
          simp only [lift, bind_ok] at hl
          cases Result.ok_injective hl
          rfl
        | inr o => cases Result.ok_injective hl
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i3 = ok kv :=
              baseIndex_PairArcStrU32 hb hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        obtain ⟨u2, hu2⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 (allReplies_suffix (hu2 ▸ hq)) (hval_t t rfl)
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_Arc_Str_U32_Global_BorrowArc_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.Str} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32)} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str × Aeneas.Std.U32)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option (Aeneas.Std.U32) ⊕ Unit}
    (hb : FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_BorrowArc_PairArcStrU32 m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_BorrowArc_PairArcStrU32 m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) Kernel.Str.Insts.CoreCmpEq (Aeneas.Std.core.borrow.BorrowArc Aeneas.Std.Str) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_BorrowArc_PairArcStrU32.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32) × (Aeneas.Std.Str) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option (Aeneas.Std.U32) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32) × (Aeneas.Std.Str) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option (Aeneas.Std.U32) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q → p.2.2.1 = val →
        Kernel.storage.Map.get_base_loop (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) Kernel.Str.Insts.CoreCmpEq (Aeneas.Std.core.borrow.BorrowArc Aeneas.Std.Str) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq rfl
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq hval => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at hval run ⊢
  subst v0
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    have hval_t : ∀ t, s1 = Sum.inr t → t.2.2.1 = val := by
      intro t ht
      subst ht
      have hX' := hX
      by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX'
        cases Result.ok_injective (MBody.evalWith_lift_ok hX').1
      · rw [dite_eq_right he] at hX'
        obtain ⟨i, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨i1, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨s2, mid2, -, hX'⟩ := MBody.evalWith_bind_ok hX'
        have hl := (MBody.evalWith_lift_ok hX').1
        cases s2 with
        | inl _ =>
          simp only [lift, bind_ok] at hl
          cases Result.ok_injective hl
          rfl
        | inr o => cases Result.ok_injective hl
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i3 = ok kv :=
              baseIndex_PairArcStrU32 hb hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        obtain ⟨u2, hu2⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 (allReplies_suffix (hu2 ▸ hq)) (hval_t t rfl)
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_NameKey_U32_Blanket_PairNameKeyU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.env.NameKey Aeneas.Std.U32} {key : Kernel.env.NameKey} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Kernel.env.NameKey Aeneas.Std.U32)} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Kernel.env.NameKey × Aeneas.Std.U32)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option (Aeneas.Std.U32) ⊕ Unit}
    (hb : FlatBaseOK Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.NameKey_U32_Blanket_PairNameKeyU32 m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.NameKey_U32_Blanket_PairNameKeyU32 m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq (Kernel.core.borrow.Borrow.Blanket Kernel.env.NameKey) Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.NameKey_U32_Blanket_PairNameKeyU32.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map Kernel.env.NameKey Aeneas.Std.U32) × (Kernel.env.NameKey) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Kernel.env.NameKey Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Kernel.env.NameKey × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option (Aeneas.Std.U32) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map Kernel.env.NameKey Aeneas.Std.U32) × (Kernel.env.NameKey) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Kernel.env.NameKey Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Kernel.env.NameKey × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option (Aeneas.Std.U32) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q → p.2.2.1 = val →
        Kernel.storage.Map.get_base_loop Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq (Kernel.core.borrow.Borrow.Blanket Kernel.env.NameKey) Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq rfl
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq hval => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at hval run ⊢
  subst v0
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    have hval_t : ∀ t, s1 = Sum.inr t → t.2.2.1 = val := by
      intro t ht
      subst ht
      have hX' := hX
      by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX'
        cases Result.ok_injective (MBody.evalWith_lift_ok hX').1
      · rw [dite_eq_right he] at hX'
        obtain ⟨i, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨i1, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨s2, mid2, -, hX'⟩ := MBody.evalWith_bind_ok hX'
        have hl := (MBody.evalWith_lift_ok hX').1
        cases s2 with
        | inl _ =>
          simp only [lift, bind_ok] at hl
          cases Result.ok_injective hl
          rfl
        | inr o => cases Result.ok_injective hl
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i3 = ok kv :=
              baseIndex_PairNameKeyU32 hb hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        obtain ⟨u2, hu2⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 (allReplies_suffix (hu2 ▸ hq)) (hval_t t rfl)
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)} {key : Aeneas.Std.U32} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl))} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option ((Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)) ⊕ Unit}
    (hb : FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option ((Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option ((Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q → p.2.2.1 = val →
        Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq rfl
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq hval => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at hval run ⊢
  subst v0
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    have hval_t : ∀ t, s1 = Sum.inr t → t.2.2.1 = val := by
      intro t ht
      subst ht
      have hX' := hX
      by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX'
        cases Result.ok_injective (MBody.evalWith_lift_ok hX').1
      · rw [dite_eq_right he] at hX'
        obtain ⟨i, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨i1, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨s2, mid2, -, hX'⟩ := MBody.evalWith_bind_ok hX'
        have hl := (MBody.evalWith_lift_ok hX').1
        cases s2 with
        | inl _ =>
          simp only [lift, bind_ok] at hl
          cases Result.ok_injective hl
          rfl
        | inr o => cases Result.ok_injective hl
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i3 = ok kv :=
              baseIndex_PairU32ArcDecl hb hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        obtain ⟨u2, hu2⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 (allReplies_suffix (hu2 ▸ hq)) (hval_t t rfl)
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)} {key : Aeneas.Std.U32} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed))} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option ((Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)) ⊕ Unit}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option ((Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option ((Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q →
        Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at run ⊢
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref v0).entries i3 = ok kv :=
              baseIndex_PairU32ArcInstalled hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 hq1
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)} {key : Aeneas.Std.U32} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str))} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option ((Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) ⊕ Unit}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option ((Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option ((Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q →
        Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at run ⊢
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref v0).entries i3 = ok kv :=
              baseIndex_PairU32ArcStr hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 hq1
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_U32_EqU32_Blanket_PairU32U32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32} {key : Aeneas.Std.U32} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 Aeneas.Std.U32)} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.U32)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option (Aeneas.Std.U32) ⊕ Unit}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_EqU32_Blanket_PairU32U32 m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_EqU32_Blanket_PairU32U32 m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_EqU32_Blanket_PairU32U32.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option (Aeneas.Std.U32) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option (Aeneas.Std.U32) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q →
        Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at run ⊢
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref v0).entries i3 = ok kv :=
              baseIndex_PairU32U32 hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 hq1
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_U32_Vec_EqU32_Blanket_PairU32VecU32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)} {key : Aeneas.Std.U32} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32))} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option ((Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)) ⊕ Unit}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Vec_EqU32_Blanket_PairU32VecU32 m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Vec_EqU32_Blanket_PairU32VecU32 m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.U32_Vec_EqU32_Blanket_PairU32VecU32.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option ((Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)) × (Aeneas.Std.U32) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32))) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Aeneas.Std.U32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option ((Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q →
        Kernel.storage.Map.get_base_loop Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at run ⊢
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref v0).entries i3 = ok kv :=
              baseIndex_PairU32VecU32 hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 hq1
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBaseLoop_Univ_U32_Blanket_PairUnivU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32} {key : Kernel.level_ast.Univ} {val : Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Kernel.level_ast.Univ Aeneas.Std.U32)} {slots : Aeneas.Std.Slice Aeneas.Std.U64} {hash : Aeneas.Std.U32} {s : Aeneas.Std.Usize} {remaining : Aeneas.Std.Usize} {b : Kernel.storage.Base (Kernel.level_ast.Univ × Aeneas.Std.U32)} {slots1 : Kernel.storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option (Aeneas.Std.U32) ⊕ Unit}
    (hb : FlatBaseOK Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Univ_U32_Blanket_PairUnivU32 m key val slots hash s remaining b slots1).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Univ_U32_Blanket_PairUnivU32 m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    Kernel.storage.Map.get_base_loop Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq (Kernel.core.borrow.Borrow.Blanket Kernel.level_ast.Univ) Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord m key val slots hash s remaining b slots1 = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base_loop.Univ_U32_Blanket_PairUnivU32.eq_body] at h
  refine (Body.mutual_spec (σ := pureSignature) (I := Unit) (In := fun _ => (Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32) × (Kernel.level_ast.Univ) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Kernel.level_ast.Univ Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Kernel.level_ast.Univ × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots))
    (Out := fun _ => Option (Aeneas.Std.U32) ⊕ Unit)
    (spec := fun (_ : Unit) (p : (Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32) × (Kernel.level_ast.Univ) × (Aeneas.Std.alloc.sync.Arc (Kernel.storage.FlatMap Kernel.level_ast.Univ Aeneas.Std.U32)) × (Aeneas.Std.Slice Aeneas.Std.U64) × (Aeneas.Std.U32) × (Aeneas.Std.Usize) × (Aeneas.Std.Usize) × (Kernel.storage.Base (Kernel.level_ast.Univ × Aeneas.Std.U32)) × (Kernel.storage.packed.HashSlots)) (q : Cursor pureSignature) (w : Option (Aeneas.Std.U32) ⊕ Unit) mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q → p.2.2.1 = val →
        Kernel.storage.Map.get_base_loop Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq (Kernel.core.borrow.Borrow.Blanket Kernel.level_ast.Univ) Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq rfl
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq hval => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at hval run ⊢
  subst v0
  rw [storage.Map.get_base_loop]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    have hval_t : ∀ t, s1 = Sum.inr t → t.2.2.1 = val := by
      intro t ht
      subst ht
      have hX' := hX
      by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX'
        cases Result.ok_injective (MBody.evalWith_lift_ok hX').1
      · rw [dite_eq_right he] at hX'
        obtain ⟨i, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨i1, -, hX'⟩ := bind_lift_ok hX'
        obtain ⟨s2, mid2, -, hX'⟩ := MBody.evalWith_bind_ok hX'
        have hl := (MBody.evalWith_lift_ok hX').1
        cases s2 with
        | inl _ =>
          simp only [lift, bind_ok] at hl
          cases Result.ok_injective hl
          rfl
        | inr o => cases Result.ok_injective hl
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine (bind_ok_of (a := s1) ?_).trans ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine (bind_ok_of (a := s2) ?_).trans ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, mid3, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i3 = ok kv :=
              baseIndex_PairUnivU32 hb hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o =>
        exact (MBody.evalWith_lift_ok run2).1
      | inr t =>
        obtain ⟨u2, hu2⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
        exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 (allReplies_suffix (hu2 ▸ hq)) (hval_t t rfl)
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

theorem mapGetBase_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  have hflat := as_ref_ok hfo
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    have hbase := hfm val hflat
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := by first | exact mapGetBaseLoop_Arc_Str_U32_Global_Blanket_PairArcStrU32 hbase hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairArcStrU32 hbase hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.Str} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Kernel.Str.Insts.CoreHashHash Kernel.Str.Insts.CoreCmpEq Kernel.Str.Insts.Leap_kernelStorageStableHash (Aeneas.Std.core.borrow.BorrowArc Aeneas.Std.Str) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  have hflat := as_ref_ok hfo
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    have hbase := hfm val hflat
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := by first | exact mapGetBaseLoop_Arc_Str_U32_Global_BorrowArc_PairArcStrU32 hbase hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairArcStrU32 hbase hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_NameKey_U32_Blanket_PairNameKeyU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.env.NameKey Aeneas.Std.U32} {key : Kernel.env.NameKey} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.NameKey_U32_Blanket_PairNameKeyU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.NameKey_U32_Blanket_PairNameKeyU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Kernel.env.NameKey) Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.NameKey_U32_Blanket_PairNameKeyU32.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  have hflat := as_ref_ok hfo
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    have hbase := hfm val hflat
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := by first | exact mapGetBaseLoop_NameKey_U32_Blanket_PairNameKeyU32 hbase hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairNameKeyU32 hbase hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  have hflat := as_ref_ok hfo
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    have hbase := hfm val hflat
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := by first | exact mapGetBaseLoop_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hbase hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairU32ArcDecl hbase hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := mapGetBaseLoop_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairU32ArcInstalled hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := mapGetBaseLoop_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairU32ArcStr hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_U32_EqU32_Blanket_PairU32U32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_EqU32_Blanket_PairU32U32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_EqU32_Blanket_PairU32U32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_EqU32_Blanket_PairU32U32.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := mapGetBaseLoop_U32_EqU32_Blanket_PairU32U32 hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairU32U32 hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_U32_Vec_EqU32_Blanket_PairU32VecU32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.U32_Vec_EqU32_Blanket_PairU32VecU32.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := mapGetBaseLoop_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairU32VecU32 hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGetBase_Univ_U32_Blanket_PairUnivU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32} {key : Kernel.level_ast.Univ} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Univ_U32_Blanket_PairUnivU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Univ_U32_Blanket_PairUnivU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get_base Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Kernel.level_ast.Univ) Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get_base.Univ_U32_Blanket_PairUnivU32.eq_body] at h
  unfold storage.Map.get_base
  obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
  have hflat := as_ref_ok hfo
  rw [hfo, bind_ok]
  cases fo with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    have hbase := hfm val hflat
    obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
    rw [hfmv, bind_ok]
    cases Result.ok_injective hfmv
    generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
    cases lk with
    | MappedHash slots =>
      dsimp only at h ⊢
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
      obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
      obtain ⟨r, mid, hloop, h⟩ := body_bind_ok h
      have hloop' := by first | exact mapGetBaseLoop_Univ_U32_Blanket_PairUnivU32 hbase hq hloop
      rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
      cases r <;> exact (body_lift_ok h).1
    | MappedDense index =>
      dsimp only at h ⊢
      obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
      obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
      rw [hsl, bind_ok, hd, bind_ok]
      cases d with
      | none => exact (body_lift_ok h).1
      | some v1 =>
        dsimp only at h ⊢
        obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
        rw [hg, bind_ok]
        cases g with
        | none => exact (body_lift_ok h).1
        | some v2 =>
          dsimp only at h ⊢
          by_cases hz : v2 = 0#u32
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte]
            obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
            obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
            obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
            obtain ⟨kv, mid, hidx, h⟩ := body_bind_ok h
            rw [bind_ok]
            rw [hi, bind_ok, hi1, bind_ok]
            cases Result.ok_injective hfm1
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref val).entries i1 = ok kv :=
              baseIndex_PairUnivU32 hbase hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (body_lift_ok h).1

theorem mapGet_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.Str} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Kernel.Str.Insts.CoreHashHash Kernel.Str.Insts.CoreCmpEq Kernel.Str.Insts.Leap_kernelStorageStableHash (Aeneas.Std.core.borrow.BorrowArc Aeneas.Std.Str) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 hfm hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_NameKey_U32_Blanket_PairNameKeyU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.env.NameKey Aeneas.Std.U32} {key : Kernel.env.NameKey} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.NameKey_U32_Blanket_PairNameKeyU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.NameKey_U32_Blanket_PairNameKeyU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Kernel.env.NameKey) Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.NameKey_U32_Blanket_PairNameKeyU32.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_NameKey_U32_Blanket_PairNameKeyU32 hfm hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_U32_EqU32_Blanket_PairU32U32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_U32_EqU32_Blanket_PairU32U32 hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {o}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.U32_Vec_EqU32_Blanket_PairU32VecU32.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_U32_Vec_EqU32_Blanket_PairU32VecU32 hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapGet_Univ_U32_Blanket_PairUnivU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32} {key : Kernel.level_ast.Univ} {q rest : Cursor pureSignature} {o}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.get.Univ_U32_Blanket_PairUnivU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.get.Univ_U32_Blanket_PairUnivU32 m key).entry q = ok (o, rest)) :
    Kernel.storage.Map.get Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Kernel.level_ast.Univ) Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.get.Univ_U32_Blanket_PairUnivU32.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, ↓reduceIte, Bool.false_eq_true]
        exact mapGetBase_Univ_U32_Blanket_PairUnivU32 hfm hq h
  | some v =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapContainsKey_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str} {q rest : Cursor pureSignature} {b : Bool}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.Str} {q rest : Cursor pureSignature} {b : Bool}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Kernel.Str.Insts.CoreHashHash Kernel.Str.Insts.CoreCmpEq Kernel.Str.Insts.Leap_kernelStorageStableHash (Aeneas.Std.core.borrow.BorrowArc Aeneas.Std.Str) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 hfm hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_NameKey_U32_Blanket_PairNameKeyU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.env.NameKey Aeneas.Std.U32} {key : Kernel.env.NameKey} {q rest : Cursor pureSignature} {b : Bool}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.NameKey_U32_Blanket_PairNameKeyU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.NameKey_U32_Blanket_PairNameKeyU32 m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Kernel.env.NameKey) Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.NameKey_U32_Blanket_PairNameKeyU32.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_NameKey_U32_Blanket_PairNameKeyU32 hfm hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {b : Bool}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {b : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {b : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Str_EqU32_Blanket_PairU32ArcStr.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_U32_EqU32_Blanket_PairU32U32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {b : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_EqU32_Blanket_PairU32U32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_EqU32_Blanket_PairU32U32 m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_EqU32_Blanket_PairU32U32.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_U32_EqU32_Blanket_PairU32U32 hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_U32_Vec_EqU32_Blanket_PairU32VecU32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)} {key : Aeneas.Std.U32} {q rest : Cursor pureSignature} {b : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Aeneas.Std.U32) Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.U32_Vec_EqU32_Blanket_PairU32VecU32.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem mapContainsKey_Univ_U32_Blanket_PairUnivU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32} {key : Kernel.level_ast.Univ} {q rest : Cursor pureSignature} {b : Bool}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Univ_U32_Blanket_PairUnivU32 m key).eval (Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Univ_U32_Blanket_PairUnivU32 m key).entry q = ok (b, rest)) :
    Kernel.storage.Map.contains_key Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket Kernel.level_ast.Univ) Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord m key = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.Univ_U32_Blanket_PairUnivU32.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  rw [mapGet_Univ_U32_Blanket_PairUnivU32 hfm hq hg, bind_ok]
  exact (body_lift_ok h).1

private theorem mapInsert_tail_of_split {α β γ : Type} {f : Result α} {g : α → Result β}
    {k : β → Result γ} {q rest : Cursor pureSignature} {out : γ}
    (h : ((Body.lift f).bind fun a => (Body.lift (g a)).bind fun b => Body.lift (k b)).eval
      ((Body.lift f).bind fun a => (Body.lift (g a)).bind fun b => Body.lift (k b)).entry q = ok (out, rest)) :
    (do let a ← f; let b ← g a; k b) = ok out := by
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
  exact (bind_ok_of (a := a) ha).trans ((bind_ok_of (a := b) hb).trans (body_lift_ok h).1)

theorem mapInsert_Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32 {own : Option InputId} {m : Kernel.storage.Map (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str) Aeneas.Std.U32} {key : Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str} {value : Aeneas.Std.U32}
    {q rest : Cursor pureSignature} {m'}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32 m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32 m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (Aeneas.Std.core.clone.CloneArc Aeneas.Std.Str) Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (mapInsert_tail_of_split h)
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      first | rw [mapContainsKey_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_NameKey_U32_PairNameKeyU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.env.NameKey Aeneas.Std.U32} {key : Kernel.env.NameKey} {value : Aeneas.Std.U32}
    {q rest : Cursor pureSignature} {m'}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.NameKey_U32_PairNameKeyU32 m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.NameKey_U32_PairNameKeyU32 m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash Kernel.env.NameKey.Insts.CoreCloneClone Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.NameKey_U32_PairNameKeyU32.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (mapInsert_tail_of_split h)
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      first | rw [mapContainsKey_NameKey_U32_Blanket_PairNameKeyU32 hfm hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.env.Decl)} {key : Aeneas.Std.U32} {value : Aeneas.Std.alloc.sync.Arc Kernel.env.Decl}
    {q rest : Cursor pureSignature} {m'}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Aeneas.Std.core.clone.CloneU32 Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (mapInsert_tail_of_split h)
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      first | rw [mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_U32_Arc_Installed_EqU32_CloneU32_PairU32ArcInstalled {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed)} {key : Aeneas.Std.U32} {value : Aeneas.Std.alloc.sync.Arc Kernel.parse.artifact.Installed}
    {q rest : Cursor pureSignature} {m'}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Installed_EqU32_CloneU32_PairU32ArcInstalled m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Installed_EqU32_CloneU32_PairU32ArcInstalled m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Aeneas.Std.core.clone.CloneU32 Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Installed_EqU32_CloneU32_PairU32ArcInstalled.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (body_lift_ok h).1
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      rw [mapContainsKey_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_U32_Arc_Str_EqU32_CloneU32_PairU32ArcStr {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str)} {key : Aeneas.Std.U32} {value : Aeneas.Std.alloc.sync.Arc Aeneas.Std.Str}
    {q rest : Cursor pureSignature} {m'}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Str_EqU32_CloneU32_PairU32ArcStr m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Str_EqU32_CloneU32_PairU32ArcStr m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Aeneas.Std.core.clone.CloneU32 Kernel.PairU32ArcStr.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Arc_Str_EqU32_CloneU32_PairU32ArcStr.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (body_lift_ok h).1
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      rw [mapContainsKey_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_U32_EqU32_CloneU32_PairU32U32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32} {key : Aeneas.Std.U32} {value : Aeneas.Std.U32}
    {q rest : Cursor pureSignature} {m'}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32 m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32 m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Aeneas.Std.core.clone.CloneU32 Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (body_lift_ok h).1
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      rw [mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_U32_EqU32_cloneInst_CopyU32_PairU32U32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 Aeneas.Std.U32} {key : Aeneas.Std.U32} {value : Aeneas.Std.U32}
    {q rest : Cursor pureSignature} {m'}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_cloneInst_CopyU32_PairU32U32 m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_cloneInst_CopyU32_PairU32U32 m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Aeneas.Std.core.marker.CopyU32.cloneInst Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_EqU32_cloneInst_CopyU32_PairU32U32.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (body_lift_ok h).1
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      rw [mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32 {own : Option InputId} {m : Kernel.storage.Map Aeneas.Std.U32 (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32)} {key : Aeneas.Std.U32} {value : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U32}
    {q rest : Cursor pureSignature} {m'}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Vec_EqU32_CloneU32_PairU32VecU32 m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Vec_EqU32_CloneU32_PairU32VecU32 m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash Aeneas.Std.core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash Aeneas.Std.core.clone.CloneU32 Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.U32_Vec_EqU32_CloneU32_PairU32VecU32.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (body_lift_ok h).1
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      rw [mapContainsKey_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_Univ_U32_PairUnivU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32} {key : Kernel.level_ast.Univ} {value : Aeneas.Std.U32}
    {q rest : Cursor pureSignature} {m'}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.Univ_U32_PairUnivU32 m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.Univ_U32_PairUnivU32 m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreCloneClone Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.Univ_U32_PairUnivU32.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (mapInsert_tail_of_split h)
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      first | rw [mapContainsKey_Univ_U32_Blanket_PairUnivU32 hfm hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

theorem mapInsert_Univ_U32_cloneInst_PairUnivU32 {own : Option InputId} {m : Kernel.storage.Map Kernel.level_ast.Univ Aeneas.Std.U32} {key : Kernel.level_ast.Univ} {value : Aeneas.Std.U32}
    {q rest : Cursor pureSignature} {m'}
    (hfm : ∀ fm, m.flat = some fm → FlatBaseOK Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.insert.Univ_U32_cloneInst_PairUnivU32 m key value).eval (Leap.Host.Twin.Body.Kernel.storage.Map.insert.Univ_U32_cloneInst_PairUnivU32 m key value).entry q = ok (m', rest)) :
    Kernel.storage.Map.insert Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreMarkerCopy.cloneInst Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord m key value = ok m' := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert.Univ_U32_cloneInst_PairUnivU32.eq_body] at h
  unfold storage.Map.insert
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of (a := s) hs).trans ?_
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨i, mid, hi, h⟩ := body_bind_ok h
    refine (bind_ok_of (a := i) ?_).trans (mapInsert_tail_of_split h)
    by_cases hb : core.option.Option.is_some m.flat = true
    · rw [dite_eq_left hb] at hi
      simp only [hb, ↓reduceIte]
      obtain ⟨c, mid2, hc, hi⟩ := body_bind_ok hi
      first | rw [mapContainsKey_Univ_U32_Blanket_PairUnivU32 hfm hq hc, bind_ok]
      exact (body_lift_ok hi).1
    · rw [dite_eq_right hb] at hi
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok hi).1
  | inr m2 =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

end Leap.Host.Accessors
