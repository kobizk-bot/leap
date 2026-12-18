module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Terms.MapBacking

/-! Transfers for the `storage` sources: a returning twin run on a cursor of legal replies is the source's result.
`Base::index` is `Base::get` followed by an `expect`, so it goes on `Accessors.get_transfer`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (GetKind twinGet get_transfer twinBaseIndex)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Base::index` on a cursor of legal replies reads what the source reads, for a well-formed
flat base. -/
theorem storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src (g : GetKind) {b : storage.Base g.kind.Elem}
    {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v : g.kind.Elem}
    (hb : FlatBaseOK g.kind.record b)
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
  · obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
    rw [get_transfer _ hb hq hg, bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Map::overlay_entry` on a cursor of legal replies gives the source equation. The kernel
calls it at one instantiation only, `Map<NameKey, U32>`, and its one read is `Map::get` there, so it is
`mapGet_NameKey_U32_Blanket_PairNameKeyU32`. -/
theorem storage.Map.overlay_entry_src {m : storage.Map env.NameKey U32} {key : env.NameKey}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : storage.Entry env.NameKey U32 × (storage.Entry env.NameKey U32 → storage.Map env.NameKey U32)}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.overlay_entry.NameKey_U32_CloneU32_PairNameKeyU32 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.overlay_entry.NameKey_U32_CloneU32_PairNameKeyU32 m key).entry q =
      ok (r, rest)) :
    storage.Map.overlay_entry env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.overlay_entry.NameKey_U32_CloneU32_PairNameKeyU32.eq_body] at h
  unfold storage.Map.overlay_entry
  obtain ⟨o, mid, hget, h⟩ := body_bind_ok h
  have hget' : storage.Map.get env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket env.NameKey)
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key = ok o :=
    Leap.Host.Accessors.mapGet_NameKey_U32_Blanket_PairNameKeyU32 hfm hq hget
  rw [hget', bind_ok]
  cases o with
  | none => dsimp only at h ⊢; exact (body_lift_ok h).1
  | some value => dsimp only at h ⊢; exact (body_lift_ok h).1

/-- A returning pure run of `Map::entry` on a cursor of legal replies gives the source equation. At the kernel's one
instantiation its reads are `Map::overlay_entry` (the callee in two of the three arms); `local_entry` reaches no site. -/
theorem storage.Map.entry_src {m : storage.Map env.NameKey U32} {key : env.NameKey}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : storage.Entry env.NameKey U32 × (storage.Entry env.NameKey U32 → storage.Map env.NameKey U32)}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.entry.NameKey_U32_CloneU32_PairNameKeyU32 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.entry.NameKey_U32_CloneU32_PairNameKeyU32 m key).entry q =
      ok (r, rest)) :
    storage.Map.entry env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.entry.NameKey_U32_CloneU32_PairNameKeyU32.eq_body] at h
  unfold storage.Map.entry
  by_cases hb : (core.option.Option.is_none m.flat) = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    by_cases hb1 : (core.option.Option.is_none m.undo) = true
    · replace h := (body_dite_pos hb1).symm.trans h
      simp only [hb1, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb1).symm.trans h
      simp only [hb1]
      exact storage.Map.overlay_entry_src hfm hq h
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb]
    exact storage.Map.overlay_entry_src hfm hq h

/-- A returning pure run of `VacantEntry::insert` on a cursor of legal replies gives the source equation. Its
`Overlay` arm inserts into the map through `Map::insert` (`mapInsert_`); its `Local` arm touches no arena. The
premise is the overlay map's flat form, which is vacuous on the `Local` arm. -/
theorem storage.VacantEntry.insert_src {self : storage.VacantEntry env.NameKey U32} {value : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : storage.VacantEntry env.NameKey U32}
    (hfm : ∀ fm, (match self with
      | storage.VacantEntry.Local _ => none
      | storage.VacantEntry.Overlay m _ => m.flat) = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.VacantEntry.insert.NameKey_U32_PairNameKeyU32 self value).eval
      (Leap.Host.Twin.Body.Kernel.storage.VacantEntry.insert.NameKey_U32_PairNameKeyU32 self value).entry q =
      ok (r, rest)) :
    storage.VacantEntry.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord self value = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.VacantEntry.insert.NameKey_U32_PairNameKeyU32.eq_body] at h
  unfold storage.VacantEntry.insert
  cases self with
  | Local entry => dsimp only at h ⊢; exact (body_lift_ok h).1
  | Overlay map key =>
    dsimp only at h ⊢
    obtain ⟨map1, mid, hins, h⟩ := body_bind_ok h
    have hins' : storage.Map.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
        env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
        PairNameKeyU32.Insts.Leap_kernelStoragePageRecord map key value = ok map1 :=
      Leap.Host.Accessors.mapInsert_NameKey_U32_PairNameKeyU32 hfm hq hins
    rw [hins', bind_ok]
    exact (body_lift_ok h).1

/-- The twin's `Map::insert_if_absent` core. The kernel instantiates it once, at `Map (Arc Str) U32`; naming the
hashed core here keeps the hash in one place. -/
noncomputable def twinInsertIfAbsent :
    storage.Map (alloc.sync.Arc Str) U32 → alloc.sync.Arc Str → U32 →
    Body pureSignature (Bool × storage.Map (alloc.sync.Arc Str) U32) :=
  Leap.Host.Twin.Body.Kernel.storage.Map.insert_if_absent.i4220855287.LeapRefinement.Host.Twin.Bodies.L000_1

/-- A returning pure run of `Map::insert_if_absent` on a cursor of legal replies gives the source equation. Its
hash-map arm is site-free and lifts whole; the other reads are `Map::contains_key` and `Map::insert` on the same map. -/
theorem storage.Map.insert_if_absent_src {self : storage.Map (alloc.sync.Arc Str) U32}
    {key : alloc.sync.Arc Str} {value : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × storage.Map (alloc.sync.Arc Str) U32}
    (hfm : ∀ fm, self.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinInsertIfAbsent self key value).eval (twinInsertIfAbsent self key value).entry q = ok (r, rest)) :
    storage.Map.insert_if_absent
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord self key value = ok r := by
  unfold twinInsertIfAbsent at h
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.insert_if_absent.i4220855287.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at h
  unfold storage.Map.insert_if_absent
  dsimp only
  obtain ⟨s, c0, h⟩ := body_bind_lift_ok h
  rw [c0, bind_ok]
  cases s with
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨b1, mid, hck, h⟩ := body_bind_ok h
    have hck' : storage.Map.contains_key
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord self key = ok b1 :=
      Leap.Host.Accessors.mapContainsKey_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hq hck
    obtain ⟨u0, hu0⟩ := body_prefix _ _ hck
    have hq0 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
    rw [hck', bind_ok]
    by_cases hb : b1 = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp only [hb, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb]
      obtain ⟨self1, mid2, hins, h⟩ := body_bind_ok h
      have hins' : storage.Map.insert
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
          PairArcStrU32.Insts.Leap_kernelStoragePageRecord self key value = ok self1 :=
        Leap.Host.Accessors.mapInsert_Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32 hfm hq0 hins
      rw [hins', bind_ok]
      exact (body_lift_ok h).1
  | inr p =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- The `Map` instantiations the kernel indexes at: `K = Q = U32`, differing only in `V`. -/
inductive MapIndexKind where
  | u32decl
  | u32installed
  | u32vec

/-- The value type of a `MapIndexKind`. -/
abbrev MapIndexKind.V : MapIndexKind → Type
  | .u32decl => alloc.sync.Arc env.Decl
  | .u32installed => alloc.sync.Arc parse.artifact.Installed
  | .u32vec => alloc.vec.Vec U32

/-- The page record of a `MapIndexKind`. -/
abbrev MapIndexKind.record : (k : MapIndexKind) → storage.PageRecord (U32 × k.V)
  | .u32decl => PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
  | .u32installed => PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
  | .u32vec => PairU32VecU32.Insts.Leap_kernelStoragePageRecord

/-- The twin's `Map::index` core at each instantiation. -/
noncomputable def twinMapIndex :
    (k : MapIndexKind) → storage.Map U32 k.V → U32 → Body pureSignature k.V
  | .u32decl =>
    Leap.Host.Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
  | .u32installed =>
    Leap.Host.Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled
  | .u32vec =>
    Leap.Host.Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Vec_EqU32_Blanket_PairU32VecU32

/-- A returning pure run of `Map::index` on a cursor of legal replies gives the source equation: `Map::get` of the
key, then an `expect`, so it goes on `mapGet_` at each instantiation. -/
theorem storage.Map.Insts.CoreOpsIndexIndexShared0QV.index_src (k : MapIndexKind)
    {m : storage.Map U32 k.V} {key : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {v : k.V}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK (k.record) (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinMapIndex k m key).eval (twinMapIndex k m key).entry q = ok (v, rest)) :
    storage.Map.Insts.CoreOpsIndexIndexShared0QV.index
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket Std.U32) (k.record) m key = ok v := by
  unfold storage.Map.Insts.CoreOpsIndexIndexShared0QV.index
  cases k with
  | u32decl =>
    simp only [twinMapIndex] at h
    rw [Leap.Host.Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl.eq_body] at h
    obtain ⟨o, mid, hget, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq hget, bind_ok]
    exact (body_lift_ok h).1
  | u32installed =>
    simp only [twinMapIndex] at h
    rw [Leap.Host.Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
    obtain ⟨o, mid, hget, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapGet_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled hq hget, bind_ok]
    exact (body_lift_ok h).1
  | u32vec =>
    simp only [twinMapIndex] at h
    rw [Leap.Host.Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Vec_EqU32_Blanket_PairU32VecU32.eq_body] at h
    obtain ⟨o, mid, hget, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hget, bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `storage.Map.remove` on `Map U32 (Arc env.Decl)` gives the source equation. -/
theorem storage.Map.remove.i3613161407_src
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)} {key : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × storage.Map U32 (alloc.sync.Arc env.Decl)}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3613161407.LeapRefinement.Host.Twin.Bodies.L000_3 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3613161407.LeapRefinement.Host.Twin.Bodies.L000_3 m key).entry q =
        ok (r, rest)) :
    storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3613161407.LeapRefinement.Host.Twin.Bodies.L000_3.eq_body] at h
  unfold storage.Map.remove
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  cases s with
  | inr val => exact (body_lift_ok h).1
  | inl _ =>
    dsimp only
    obtain ⟨b1, mid1, hck, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq hck, bind_ok]
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hck
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1]
      replace h := (body_dite_pos hb1).symm.trans h
      obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
      rw [hrem, bind_ok]
      obtain ⟨o, _, hgb, h⟩ := body_bind_ok h
      rw [Leap.Host.Accessors.mapGetBase_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq1 hgb, bind_ok]
      exact (body_lift_ok h).1
    · rw [ite_eq_right hb1]
      exact (body_lift_ok ((body_dite_neg hb1).symm.trans h)).1

/-- A returning pure run of `storage.Map.remove` on `Map (Arc Str) U32` gives the source equation. -/
theorem storage.Map.remove.i3831448445_src
    {m : storage.Map (alloc.sync.Arc Str) U32} {key : alloc.sync.Arc Str}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × storage.Map (alloc.sync.Arc Str) U32}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_7 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_7 m key).entry q =
        ok (r, rest)) :
    storage.Map.remove
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body] at h
  unfold storage.Map.remove
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  cases s with
  | inr val => exact (body_lift_ok h).1
  | inl _ =>
    dsimp only
    obtain ⟨b1, mid1, hck, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapContainsKey_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hq hck, bind_ok]
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hck
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1]
      replace h := (body_dite_pos hb1).symm.trans h
      obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
      rw [hrem, bind_ok]
      obtain ⟨o, _, hgb, h⟩ := body_bind_ok h
      rw [Leap.Host.Accessors.mapGetBase_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hq1 hgb, bind_ok]
      exact (body_lift_ok h).1
    · rw [ite_eq_right hb1]
      exact (body_lift_ok ((body_dite_neg hb1).symm.trans h)).1

/-- A returning pure run of `storage.Map.remove` on `Map Univ U32` gives the source equation. -/
theorem storage.Map.remove.i3869475355_src
    {m : storage.Map level_ast.Univ U32} {key : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × storage.Map level_ast.Univ U32}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_12 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_12 m key).entry q =
        ok (r, rest)) :
    storage.Map.remove level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_12.eq_body] at h
  unfold storage.Map.remove
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  cases s with
  | inr val => exact (body_lift_ok h).1
  | inl _ =>
    dsimp only
    obtain ⟨b1, mid1, hck, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapContainsKey_Univ_U32_Blanket_PairUnivU32 hfm hq hck, bind_ok]
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hck
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1]
      replace h := (body_dite_pos hb1).symm.trans h
      obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
      rw [hrem, bind_ok]
      obtain ⟨o, _, hgb, h⟩ := body_bind_ok h
      rw [Leap.Host.Accessors.mapGetBase_Univ_U32_Blanket_PairUnivU32 hfm hq1 hgb, bind_ok]
      exact (body_lift_ok h).1
    · rw [ite_eq_right hb1]
      exact (body_lift_ok ((body_dite_neg hb1).symm.trans h)).1

/-- A returning pure run of `storage.Map.remove` on `Map U32 U32` gives the source equation. -/
theorem storage.Map.remove.i457470440_src
    {m : storage.Map U32 U32} {key : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × storage.Map U32 U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11 m key).entry q =
        ok (r, rest)) :
    storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body] at h
  unfold storage.Map.remove
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  cases s with
  | inr val => exact (body_lift_ok h).1
  | inl _ =>
    dsimp only
    obtain ⟨b1, mid1, hck, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq hck, bind_ok]
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hck
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1]
      replace h := (body_dite_pos hb1).symm.trans h
      obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
      rw [hrem, bind_ok]
      obtain ⟨o, _, hgb, h⟩ := body_bind_ok h
      rw [Leap.Host.Accessors.mapGetBase_U32_EqU32_Blanket_PairU32U32 hq1 hgb, bind_ok]
      exact (body_lift_ok h).1
    · rw [ite_eq_right hb1]
      exact (body_lift_ok ((body_dite_neg hb1).symm.trans h)).1

end Leap.Host.Transfer

end
