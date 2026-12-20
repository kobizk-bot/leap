import Layered.Nbe.Physical.RegionResume

/-! # Conversion evidence for the current pair and its predecessors -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

variable {W : World} {Δ : Ctx} {start en dst : nbe.Engine} {initial G H : Ghost}
  {x y u v : nbe.V} {owned : Bool} {a b p q : CVal} {answer : ConvAnswer}
  {trail : ConvTrail} {key : U64}

/-- Each step justifies the preceding comparison in any future local context. -/
structure ConvLink (W : World) (G H : Ghost) (x y u v : nbe.V) (a b p q : CVal) : Prop where
  grows : LocalTable.Grows G.locals H.locals
  uses : UsableBy ((G.handles.val x).join (G.handles.val y)) ((H.handles.val u).join (H.handles.val v))
  back : ∀ Δ, LocalsExtends (H.locals Δ.context) Δ.locals →
    ((G.handles.val x).join (G.handles.val y)).Allows Δ →
    (Derives W Δ (.conv p q) ∨ Derives W Δ (.conv q p)) →
    (Derives W Δ (.conv a b) ∨ Derives W Δ (.conv b a))

theorem ConvLink.copy (grows : LocalTable.Grows G.locals H.locals)
    (left : H.handles.val u = G.handles.val x) (right : H.handles.val v = G.handles.val y) :
    ConvLink W G H x y u v a b a b :=
  ⟨grows, by rw [left, right]; exact LocalOrigin.Refines.refl _, fun _ _ _ h => h⟩

theorem ConvWalkResult.prepend (tail : ConvWalkResult W Δ start initial H u v p q answer)
    (link : ConvLink W G H x y u v a b p q) : ConvWalkResult W Δ start initial G x y a b answer := by
  obtain ⟨J, state, grows, result⟩ := tail
  refine ⟨J, state, fun c i l h => grows c i l (link.grows c i l h), ?_⟩
  split at result
  · exact result
  obtain ⟨live, positive⟩ := result
  refine ⟨live, fun yes => ⟨?_, (positive yes).2⟩⟩
  intro d current allow
  exact link.back d (fun i l h => by rw [current i]; exact grows d.context i l h) allow
    ((positive yes).1 d current (link.uses d allow))

theorem VisitedPair.advance (seen : VisitedPair W (EngineRd en) G x y a b key)
    (post : EnginePost W G Δ en dst H) (link : ConvLink W G H x y u v a b p q) :
    VisitedPair W (EngineRd dst) H u v p q key := by
  obtain ⟨i, j, s, t, packed, first, second, uses, back⟩ := seen
  refine ⟨i, j, s, t, packed, first.mono post.ext, second.mono post.ext, ?_⟩
  rw [post.ghost.valOrigin first, post.ghost.valOrigin second]
  refine ⟨link.uses.trans uses, ?_⟩
  intro d ext allow eq
  exact back d (fun k l h => ext k l (link.grows d.context k l h)) allow
    (link.back d ext (uses d allow) eq)

theorem VisitedPair.current {order : Bool}
    (left : ReadsVal (EngineRd en) x a) (right : ReadsVal (EngineRd en) y b)
    (useX : (G.handles.val x).Allows Δ) (useY : (G.handles.val y).Allows Δ)
    (packed : (order = true ∧ key.val = x.val * 2 ^ 32 + y.val) ∨
      (order = false ∧ key.val = y.val * 2 ^ 32 + x.val)) :
    VisitedPair W (EngineRd en) G x y a b key := by
  rcases packed with ⟨_, eq⟩ | ⟨_, eq⟩
  · exact ⟨x, y, a, b, eq, left, right, LocalOrigin.Refines.refl _, fun _ _ _ h => h⟩
  · refine ⟨y, x, b, a, eq, right, left, ?_, fun _ _ _ h => h.symm⟩
    intro d ok
    have allowed := LocalOrigin.join_allows_refines useY useX
    exact (LocalOrigin.join_allows_refines (allowed.2.2 d ok) (allowed.2.1 d ok)).1

theorem WalkState.converted {verdict : Bool} (state : WalkState W Δ start initial owned en G)
    (seen : ∀ k ∈ trail.data.val, VisitedPair W (EngineRd en) G x y a b k)
    (post : EnginePost W G Δ en dst H)
    (positive : verdict = true →
      ConversionEvidence W H.locals ((G.handles.val x).join (G.handles.val y)) a b) :
    ConvWalkResult W Δ start initial G x y a b (.Ok verdict, dst, owned, trail) := by
  refine ⟨H, state.advance post, post.ghost.locals, ?_, fun yes => ⟨positive yes, ?_⟩⟩
  · intro k mem
    obtain ⟨_, _, _, _, packed, read, _⟩ := seen k mem
    exact table_key_pair_live packed (.inl (val_read_lt_max state.inv.clearable read))
  · intro k mem
    obtain ⟨i, j, s, t, packed, first, second, uses, back⟩ := seen k mem
    refine ⟨i, j, s, t, packed, first.mono post.ext, second.mono post.ext, ?_⟩
    rw [post.ghost.valOrigin first, post.ghost.valOrigin second]
    intro d current allow
    exact back d (fun n l hit => by rw [current n]; exact post.ghost.locals d.context n l hit)
      allow (positive yes d current (uses d allow))

theorem WalkState.conv_error {err : nbe.Fail} (state : WalkState W Δ start initial owned en G)
    (post : EnginePost W G Δ en dst H) (failure : FailureIn W H Δ dst err) :
    ConvWalkResult W Δ start initial G x y a b (.Err err, dst, owned, trail) :=
  ⟨H, state.advance post, post.ghost.locals, failure⟩

theorem WalkState.conv_recur {loop eager entry unfolded e c}
    (state : WalkState W Δ start initial owned en G) (spec : ConvLoop0Spec W loop)
    (left : ReadsVal (EngineRd en) x a) (right : ReadsVal (EngineRd en) y b)
    (lo : a.Below en.d.val) (hi : b.Below en.d.val)
    (useX : (G.handles.val x).Allows Δ) (useY : (G.handles.val y).Allows Δ)
    (seen : ∀ k ∈ trail.data.val, VisitedPair W (EngineRd en) G x y a b k)
    (call : (if alloc.vec.Vec.len en.s.vals >= en.region_at then
        if core.option.Option.is_none en.region then do
          let (b, next) ← nbe.region.Engine.maybe_open_region en entry
          if b then loop next x y eager true trail entry unfolded e c
          else loop next x y eager owned trail entry unfolded e c
        else loop en x y eager owned trail entry unfolded e c
      else loop en x y eager owned trail entry unfolded e c) = ok answer) :
    ConvWalkResult W Δ start initial G x y a b answer := by
  have run : ∀ {dst owner}, WalkState W Δ start initial owner dst G →
      EngineRd dst = EngineRd en → dst.d = en.d →
      loop dst x y eager owner trail entry unfolded e c = ok answer →
      ConvWalkResult W Δ start initial G x y a b answer := by
    intro dst owner active same depth tail
    exact spec active (same.symm ▸ left) (same.symm ▸ right)
      (by rw [depth]; exact lo) (by rw [depth]; exact hi) useX useY (by rw [same]; exact seen) tail
  split at call
  · split at call
    · rename_i idle
      obtain ⟨⟨b, dst⟩, openCall, call⟩ := bind_eq_ok call
      obtain ⟨nextState, same, depth, rfl⟩ := state.admission idle openCall
      cases b <;> exact run nextState same depth call
    · exact run state rfl rfl call
  · exact run state rfl rfl call

end Layered.Nbe.Physical
