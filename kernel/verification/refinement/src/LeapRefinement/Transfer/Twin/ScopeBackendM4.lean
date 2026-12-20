module

public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Storage transfers used by the identical-declaration check. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- A returning optional node view reads the same packed node and extras as the source. -/
theorem scope_backend.Storage.try_view_node_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : Option scope_backend.NodeView}
    (packedWF : ArenaWF self.packed) (extraWF : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (h : (Twin.Body.Kernel.scope_backend.Storage.try_view_node self e).eval
      (Twin.Body.Kernel.scope_backend.Storage.try_view_node self e).entry q = ok (r, rest)) :
    scope_backend.Storage.try_view_node self e = ok r := by
  rw [Twin.Body.Kernel.scope_backend.Storage.try_view_node.eq_body] at h
  unfold scope_backend.Storage.try_view_node
  obtain ⟨i, castRun, run⟩ := body_bind_lift_ok h
  rw [castRun, bind_ok]
  obtain ⟨node, mid, read, run⟩ := body_bind_ok run
  have sourceRead : scope_backend.Storage.try_packed_uncached self i = ok node :=
    scope_backend.Storage.try_packed_uncached_src packedWF.base hq read
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures own) mid := by
    obtain ⟨_, rfl⟩ := body_prefix _ _ read
    exact allReplies_suffix hq
  rw [sourceRead, bind_ok]
  cases node with
  | none => exact (body_lift_ok run).1
  | some packed =>
    obtain ⟨view, _, viewRun, run⟩ := body_bind_ok run
    have sourceView :
        scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once
          self packed = ok view :=
      scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once_src
        extraWF legalMid viewRun
    change (do
      let v ← scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once
        self packed
      ok (some v)) = ok r
    rw [sourceView, bind_ok]
    exact (body_lift_ok run).1

/-- A returning natural-literal read agrees with the source on the packed cell and payload. -/
theorem scope_backend.Storage.nat_literal_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : num_bigint.biguint.BigUint}
    (packedWF : ArenaWF self.packed) (natWF : ArenaWF self.nats)
    (hq : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (h : (Twin.Body.Kernel.scope_backend.Storage.nat_literal self e).eval
      (Twin.Body.Kernel.scope_backend.Storage.nat_literal self e).entry q = ok (r, rest)) :
    scope_backend.Storage.nat_literal self e = ok r := by
  rw [Twin.Body.Kernel.scope_backend.Storage.nat_literal.eq_body] at h
  unfold scope_backend.Storage.nat_literal
  obtain ⟨i, castNode, run⟩ := body_bind_lift_ok h
  obtain ⟨packed, mid, readNode, run⟩ := body_bind_ok run
  have sourceNode : scope_backend.Storage.packed_uncached self i = ok packed :=
    scope_backend.Storage.packed_uncached_src packedWF.base hq readNode
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures own) mid := by
    obtain ⟨_, rfl⟩ := body_prefix _ _ readNode
    exact allReplies_suffix hq
  obtain ⟨j, castLiteral, run⟩ := body_bind_lift_ok run
  obtain ⟨literal, _, readLiteral, run⟩ := body_bind_ok run
  have sourceLiteral : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord self.nats j = ok literal :=
    arena_index_transfer .ArcBigUint natWF.base legalMid readLiteral
  rw [castNode, bind_ok, sourceNode, bind_ok, castLiteral, bind_ok, sourceLiteral, bind_ok]
  exact (body_lift_ok run).1

/-- A returning string-literal read agrees with the source on the packed cell and payload. -/
theorem scope_backend.Storage.str_literal_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : Str}
    (packedWF : ArenaWF self.packed) (strWF : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (h : (Twin.Body.Kernel.scope_backend.Storage.str_literal self e).eval
      (Twin.Body.Kernel.scope_backend.Storage.str_literal self e).entry q = ok (r, rest)) :
    scope_backend.Storage.str_literal self e = ok r := by
  rw [Twin.Body.Kernel.scope_backend.Storage.str_literal.eq_body] at h
  unfold scope_backend.Storage.str_literal
  obtain ⟨i, castNode, run⟩ := body_bind_lift_ok h
  obtain ⟨packed, mid, readNode, run⟩ := body_bind_ok run
  have sourceNode : scope_backend.Storage.packed_uncached self i = ok packed :=
    scope_backend.Storage.packed_uncached_src packedWF.base hq readNode
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures own) mid := by
    obtain ⟨_, rfl⟩ := body_prefix _ _ readNode
    exact allReplies_suffix hq
  obtain ⟨j, castLiteral, run⟩ := body_bind_lift_ok run
  obtain ⟨literal, _, readLiteral, run⟩ := body_bind_ok run
  have sourceLiteral : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord self.strs j = ok literal :=
    arena_index_transfer .ArcString strWF.base legalMid readLiteral
  rw [castNode, bind_ok, sourceNode, bind_ok, castLiteral, bind_ok, sourceLiteral, bind_ok]
  exact (body_lift_ok run).1

end Leap.Host.Transfer

end
