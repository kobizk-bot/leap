import Layered.Stateful.PackedTermFrames
import Layered.Stateful.CheckerFrames
import Layered.Stateful.Query
import Layered.Session.ValidateMap
import Layered.Check.Declarations
import Layered.Check.BuiltinsValidateFrame
import Layered.Check.NestedRestore
import Layered.Check.NestedPrefix
import Layered.Check.MapFlat
import Layered.Session.MapKeep

/-! Packed term backing through nested parameter instantiation and binder abstraction. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Fixpoint Leap.Refinement.Models
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Check.ModuleCodec

namespace Layered.Stateful

private theorem tryPushInline_nonstr {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {out : Option (Option U32) × scope_backend.Storage}
    (other : ∀ str, node ≠ .Str str)
    (call : s.try_push_inline node leaf = .ok out) : out.2.strs = s.strs := by
  rcases tryPushInline_strs call with same | ⟨str, kind, _⟩
  · exact same
  · exact (other str kind).elim

set_option hygiene false in
local macro "strs_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all [foundStore, stepStore]))

private theorem storage_node_nonstr {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf useHints : Bool} {out : Option U32 × scope_backend.Storage}
    (other : ∀ str, node ≠ .Str str)
    (call : s.node node leaf useHints = .ok out) : out.2.strs = s.strs := by
  unfold scope_backend.Storage.node at call
  cases node with
  | Free var =>
    exact freeVariable_strs call
  | Bound _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ | Proj _ _ _ =>
    obtain ⟨i, -, call⟩ := bind_eq_ok call
    obtain ⟨b, -, call⟩ := bind_eq_ok call
    cases b with
    | false =>
      cases Result.ok_injective call; rfl
    | true =>
      obtain ⟨hash, -, call⟩ := bind_eq_ok call
      obtain ⟨s0, hs0, call⟩ := bind_eq_ok call
      have hs0_inr : ∀ p, s0 = .inr p → p.2 = s := by
        intro p hp
        cases useHints with
        | false => cases Result.ok_injective hs0; cases hp
        | true =>
          obtain ⟨inc, -, hs0⟩ := bind_eq_ok hs0
          obtain ⟨o, -, hs0⟩ := bind_eq_ok hs0
          cases o with
          | none => cases Result.ok_injective hs0; cases hp
          | some _ => cases Result.ok_injective hs0; cases hp; rfl
      cases s0 with
      | inr p =>
        have hp := hs0_inr p rfl
        cases Result.ok_injective call
        rw [hp]
      | inl _ =>
        obtain ⟨⟨o, self1⟩, hinline, call⟩ := bind_eq_ok call
        have h1 : self1.strs = s.strs := tryPushInline_nonstr other hinline
        obtain ⟨s1, hs1, call⟩ := bind_eq_ok call
        have hs1_strs : match s1 with | .inl p => p.1.strs = s.strs | .inr p => p.2.strs = s.strs := by
          cases o with
          | none =>
            obtain ⟨⟨o1, self2⟩, hslow, hs1⟩ := bind_eq_ok hs1
            have h2 : self2.strs = s.strs := (storage_push_node_slow_strs other hslow).trans h1
            cases o1 <;> (cases Result.ok_injective hs1; exact h2)
          | some res =>
            cases res <;> (cases Result.ok_injective hs1; exact h1)
        cases s1 with
        | inr p =>
          cases Result.ok_injective call
          exact hs1_strs
        | inl p =>
          cases useHints with
          | false => cases Result.ok_injective call; exact hs1_strs
          | true =>
            obtain ⟨i1, -, call⟩ := bind_eq_ok call
            obtain ⟨th, -, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            exact hs1_strs

private theorem makeNoStr {shape : scope_store.Shape} {str : alloc.sync.Arc String}
    (h : scope_backend.make_node shape = .ok (some (.Str str))) : False := by
  cases shape <;> simp [scope_backend.make_node] at h
  split at h <;> simp_all

private theorem pushSlowBound_strs {s : scope_backend.Storage} {i : U32}
    {leaf : Bool} {out : Option U32 × scope_backend.Storage}
    (call : s.push_node_slow (.Bound i) leaf = .ok out) : out.2.strs = s.strs :=
  storage_push_node_slow_strs (by intro _ eq; cases eq) call

private theorem boundCandidates_strs (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (i1 : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi =
      Result.ok out → (foundStore s out).strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | strs_return h

private theorem boundCandidates_strs' {s : scope_backend.Storage} {i : U32} {hash : U64} {tag : U32}
    {ph : alloc.sync.Arc hint_index.HintIndex} {i1 : U32} {hi : hint_index.HintIndex} {iter} {out}
    (h : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi = Result.ok out) :
    (foundStore s out).strs = s.strs :=
  boundCandidates_strs s i hash tag ph i1 hi iter out h

private theorem binaryCandidates_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool)
    (ph : alloc.sync.Arc hint_index.HintIndex) (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out → (foundStore s out).strs = s.strs := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | strs_return h

private theorem binaryCandidates_strs' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool}
    {ph : alloc.sync.Arc hint_index.HintIndex} {nd : expr_ast.Node} {hi : hint_index.HintIndex} {iter}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out) : (foundStore s out).strs = s.strs :=
  binaryCandidates_strs s kind binder tw a b len hash tag ib ph nd hi iter out h

private theorem internBoundLoop_strs (s : scope_backend.Storage) (i : U32) (hash : U64)
    (tag : U32) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok r →
      r.2.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  cases next with
  | none =>
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hinr : ∀ p, s1 = .inr p → p.2.strs = s.strs := by
      intro p hp
      cases o with
      | none =>
        cases Result.ok_injective hs1
        cases hp
      | some packed_hints =>
        obtain ⟨hi, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨iter, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        have hc := boundCandidates_strs' hs2
        cases s2 with
        | inl _ =>
          cases Result.ok_injective hs1
          cases hp
        | inr q =>
          cases Result.ok_injective hs1
          cases hp
          simpa [foundStore] using hc
    cases s1 with
    | inr p =>
      have hp := hinr p rfl
      cases Result.ok_injective h
      exact hp
    | inl _ =>
      dsimp only at h
      split at h
      · obtain ⟨i1, -, h⟩ := bind_eq_ok h
        obtain ⟨o1, -, h⟩ := bind_eq_ok h
        cases o1 with
        | none => cases Result.ok_injective h; rfl
        | some val =>
          iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; rfl
      · split at h
        · obtain ⟨i1, -, h⟩ := bind_eq_ok h
          obtain ⟨o1, -, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h; rfl
          | some val =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨o2, -, h⟩ := bind_eq_ok h
            cases o2 with
            | none =>
              cases Result.ok_injective h; rfl
            | some val1 =>
              iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
              split at h
              · cases Result.ok_injective h; rfl
              · iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
                cases Result.ok_injective h; rfl
        · iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i3, -, h⟩ := bind_eq_ok h
            obtain ⟨o1, -, h⟩ := bind_eq_ok h
            cases o1 with
            | none => cases Result.ok_injective h; rfl
            | some val =>
              iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h; rfl
          · obtain ⟨⟨o1, self⟩, hpush, h⟩ := bind_eq_ok h
            have hs := pushSlowBound_strs hpush
            cases o1 with
            | none => cases Result.ok_injective h; exact hs
            | some val =>
              obtain ⟨th, -, h⟩ := bind_eq_ok h
              cases Result.ok_injective h; exact hs
  | some id =>
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hinr : ∀ p, s1 = .inr p → p.2.strs = s.strs := by
      intro p hp
      cases o with
      | none =>
        cases Result.ok_injective hs1
        cases hp
      | some nd =>
        obtain ⟨b, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        have hs2r : ∀ q, s2 = .inr q → q.2.strs = s.strs := by
          intro q hq
          split at hs2
          · split at hs2
            · cases Result.ok_injective hs2; cases hq; rfl
            · cases Result.ok_injective hs2; cases hq
          · cases Result.ok_injective hs2; cases hq
        cases s2 with
        | inl _ => cases Result.ok_injective hs1; cases hp
        | inr q =>
          have hq := hs2r q rfl
          cases Result.ok_injective hs1; cases hp; exact hq
    cases s1 with
    | inr p =>
      have hp := hinr p rfl
      cases Result.ok_injective h
      exact hp
    | inl _ =>
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨next1, -, h⟩ := bind_eq_ok h
      exact ih next1 r h

private theorem internBinaryLoop_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out → (stepStore out).strs = s.strs := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have hs1_strs : match s1 with
      | .inl p => p.2.strs = s.strs
      | .inr (.inl t) => ∃ next1, t = (s, kind, binder, tw, a, b, len, hash, tag, ib, next1)
      | .inr (.inr p) => p.2.strs = s.strs := by
    cases next with
    | none =>
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      have hs2_inr : ∀ p, s2 = .inr p → p.2.strs = s.strs := by
        intro p hp
        split at hs2
        · obtain ⟨o, -, hs2⟩ := bind_eq_ok hs2
          cases o with
          | none => cases Result.ok_injective hs2; cases hp
          | some packed_hints =>
            obtain ⟨node, -, hs2⟩ := bind_eq_ok hs2
            obtain ⟨hi, -, hs2⟩ := bind_eq_ok hs2
            obtain ⟨iter, -, hs2⟩ := bind_eq_ok hs2
            obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
            have hc := binaryCandidates_strs' hs3
            cases s3 with
            | inl _ => cases Result.ok_injective hs2; cases hp
            | inr q => cases Result.ok_injective hs2; cases hp; simpa [foundStore] using hc
        · cases Result.ok_injective hs2; cases hp
      cases s2 with
      | inr p =>
        cases Result.ok_injective hs1
        exact hs2_inr p rfl
      | inl kind1 =>
        obtain ⟨⟨o, self⟩, hinline, hs1⟩ := bind_eq_ok hs1
        have hself := storage_push_binary_inline_strs hinline
        obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
        have hs3_strs : match s3 with
            | .inl p => p.1.strs = self.strs
            | .inr p => p.2.strs = self.strs := by
          cases o with
          | none =>
            obtain ⟨node, hnd, hs3⟩ := bind_eq_ok hs3
            have hnostr : ∀ str, node ≠ .Str str := by
              cases kind1 <;> (cases Result.ok_injective hnd; intro _ eq; cases eq)
            obtain ⟨⟨o1, self1⟩, hslow, hs3⟩ := bind_eq_ok hs3
            have hst := storage_push_node_slow_strs hnostr hslow
            cases o1 <;> (cases Result.ok_injective hs3; exact hst)
          | some res =>
            cases res <;> (cases Result.ok_injective hs3; rfl)
        obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
        have hs4_strs : match s4 with
            | .inl p => p.2.strs = s.strs
            | .inr p => p.2.strs = s.strs := by
          cases s3 with
          | inl p =>
            obtain ⟨th, -, hs4⟩ := bind_eq_ok hs4
            cases Result.ok_injective hs4
            exact hs3_strs.trans hself
          | inr p =>
            cases Result.ok_injective hs4
            exact hs3_strs.trans hself
        cases s4 with
        | inl p => cases Result.ok_injective hs1; exact hs4_strs
        | inr p => cases Result.ok_injective hs1; exact hs4_strs
    | some id =>
      obtain ⟨i, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨o, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      have hs2_inr : ∀ p, s2 = .inr p → p.2.strs = s.strs := by
        intro p hp
        cases o with
        | none => cases Result.ok_injective hs2; cases hp
        | some nd =>
          obtain ⟨b1, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
          have hs3_inr : ∀ q, s3 = .inr q → q.2.strs = s.strs := by
            intro q hq
            split at hs3
            · obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
              have hs4_inr : ∀ u, s4 = .inr u → u.2.strs = s.strs := by
                intro u hu
                split at hs4
                · split at hs4
                  · cases Result.ok_injective hs4; cases hu; rfl
                  · cases Result.ok_injective hs4; cases hu
                · cases Result.ok_injective hs4; cases hu
              cases s4 with
              | inl _ => cases Result.ok_injective hs3; cases hq
              | inr u =>
                have hu := hs4_inr u rfl
                cases Result.ok_injective hs3; cases hq; exact hu
            · cases Result.ok_injective hs3; cases hq
          cases s3 with
          | inl _ => cases Result.ok_injective hs2; cases hp
          | inr q =>
            have hq := hs3_inr q rfl
            cases Result.ok_injective hs2; cases hp; exact hq
      cases s2 with
      | inl _ =>
        obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨next1, -, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ⟨next1, rfl⟩
      | inr p =>
        cases Result.ok_injective hs1
        exact hs2_inr p rfl
  cases s1 with
  | inl p =>
    cases Result.ok_injective h
    simpa [stepStore] using hs1_strs
  | inr s2 =>
    cases s2 with
    | inl t =>
      obtain ⟨next1, rfl⟩ := hs1_strs
      exact ih next1 out h
    | inr p =>
      cases Result.ok_injective h
      simpa [stepStore] using hs1_strs

private theorem internBinaryLoop_strs' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool} {next}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out) : (stepStore out).strs = s.strs :=
  internBinaryLoop_strs s kind binder tw a b len hash tag ib next out h

private theorem internBound_strs {s : scope_backend.Storage} {i : U32}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_bound s i = Result.ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_bound at h
  wind_using h []
  exact internBoundLoop_strs _ _ _ _ _ _ h

private theorem internBinary_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_binary s kind binder tw a b = Result.ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_binary at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨i1, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; rfl
    · iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hstrs := internBinaryLoop_strs' hs1
      cases s1 with
      | inl p => cases Result.ok_injective h; simpa [stepStore] using hstrs
      | inr p => cases Result.ok_injective h; simpa [stepStore] using hstrs

private theorem scopeIntern_strs {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  wind_using h []
  all_goals first
    | exact internBound_strs h
    | exact internBinary_strs h
    | exact storage_node_nonstr (by intro str eq; cases eq; exact makeNoStr (by assumption)) h
    | strs_return h

private theorem save_subst_strs {s s' : scope_backend.Storage} {e v d r : U32}
    (run : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at run
  wind_using run []
  all_goals strs_return run

private theorem scope_subst_strs (v : U32) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e v d = .ok out →
        out.2.strs = s.strs :=
  scope_subst_preserves (·.strs) scopeIntern_strs save_subst_strs v

theorem scope_single_strs {s s' : scope_backend.Storage} {e v d : U32}
    {o : Option U32} (run : scope_backend.Storage.single s e v d = .ok (o, s')) :
    s'.strs = s.strs :=
  scope_subst_strs v s e d (o, s') run

private theorem save_abstract_strs {s s' : scope_backend.Storage} {e target depth v : U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth v = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  wind_using h []
  strs_return h

private theorem scope_close_strs (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = .ok out →
        out.2.strs = s.strs :=
  scope_close_preserves (·.strs) scopeIntern_strs save_abstract_strs target

private theorem terms_subst_strs {t t' : term.Terms} {e v result : U32}
    (call : term.Terms.subst t e v = .ok (result, t')) : t'.scope.strs = t.scope.strs := by
  unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single at call
  obtain ⟨⟨read, sc⟩, step, call⟩ := bind_eq_ok call
  obtain ⟨r, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact scope_single_strs step

private theorem termsNodeNonstr {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (other : ∀ str, node ≠ .Str str) (call : term.Terms.node t node = .ok (out, t')) :
    t'.scope.strs = t.scope.strs := by
  obtain ⟨_, made⟩ := terms_node_storage_call call
  exact storage_node_nonstr other made

private theorem scopePageBases_trans {a b c : scope_backend.Storage}
    (ab : ScopePageBasesKept a b) (bc : ScopePageBasesKept b c) : ScopePageBasesKept a c :=
  ⟨bc.packed.trans ab.packed, bc.extra.trans ab.extra, bc.levelArgs.trans ab.levelArgs,
    bc.wideMasks.trans ab.wideMasks, bc.nats.trans ab.nats, bc.strs.trans ab.strs,
    bc.freeBounds.trans ab.freeBounds, bc.packedHints.trans ab.packedHints⟩

private theorem termsAbstractFreeBases {t t' : term.Terms} {e var depth r : U32}
    (run : term.Terms.abstract_free t e var depth = .ok (r, t')) :
    ScopePageBasesKept t.scope t'.scope ∧ t'.scope.strs = t.scope.strs := by
  unfold term.Terms.abstract_free at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · cases Result.ok_injective run
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · unfold term.scope_adapter.close scope_backend.Storage.close at run
    obtain ⟨⟨idx, t1⟩, node, run⟩ := bind_eq_ok run
    obtain ⟨⟨v, sc⟩, close, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨scopePageBases_trans (terms_node_page_bases node) (scope_close_page_bases close),
      (scope_close_strs idx t1.scope e depth _ close).trans
        (termsNodeNonstr (by intro _ eq; cases eq) node)⟩

private abbrev AbstractEdit (a b : term.Terms) : Prop :=
  ScopePageBasesKept a.scope b.scope ∧ b.scope.strs = a.scope.strs

private theorem abstractEditNode {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
    (other : ∀ str, node ≠ .Str str) (run : term.Terms.node t node = .ok out) :
    AbstractEdit t out.2 :=
  ⟨terms_node_page_bases run, termsNodeNonstr other run⟩

private theorem abstractEditBound {t : term.Terms} {n : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Bound n) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditApp {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.App a b) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditLam {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Lam a b) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditPi {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Pi a b) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditLet {t : term.Terms} {a b c : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Let a b c) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditProj {t : term.Terms} {n i a : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Proj n i a) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private abbrev RangeMemo := std.collections.hash.map.HashMap (U32 × U32) U32
  rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem abstractEditRefl (t : term.Terms) : AbstractEdit t t :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem abstractEditTrans {a b c : term.Terms} (ab : AbstractEdit a b) (bc : AbstractEdit b c) :
    AbstractEdit a c :=
  ⟨scopePageBases_trans ab.1 bc.1, bc.2.trans ab.2⟩

private theorem abstractRangeEdit (bounds : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMemo) (out : U32 × term.Terms × RangeMemo),
      term.Terms.abstract_range.go t e bounds depth cache = .ok out → AbstractEdit t out.2.1 := by
  rcases bounds with ⟨lo, hi⟩
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact abstractEditRefl _
  · obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; exact abstractEditRefl _
    | none =>
      obtain ⟨s1, -, h⟩ := bind_eq_ok h
      obtain ⟨nv, -, h⟩ := bind_eq_ok h
      cases nv with
      | Free i1 =>
        by_cases hle : i1 ≤ hi
        · simp only [hle, ↓reduceIte] at h
          iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨r, t1⟩, hnd, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, cache1⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact abstractEditBound hnd
        · simp only [hle, ↓reduceIte] at h
          cases Result.ok_injective h; exact abstractEditRefl _
      | App a b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨i2, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnd, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, cache3⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact abstractEditTrans (ih t a depth cache _ h1)
          (abstractEditTrans (ih t1 b depth cache1 _ h2) (abstractEditApp hnd))
      | Lam a b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnd, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, cache3⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact abstractEditTrans (ih t a depth cache _ h1)
          (abstractEditTrans (ih t1 b _ cache1 _ h2) (abstractEditLam hnd))
      | Pi a b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnd, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, cache3⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact abstractEditTrans (ih t a depth cache _ h1)
          (abstractEditTrans (ih t1 b _ cache1 _ h2) (abstractEditPi hnd))
      | Let a v b =>
        obtain ⟨⟨i1, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨i2, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨i4, t3, cache3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t4⟩, hnd, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, cache4⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact abstractEditTrans (ih t a depth cache _ h1)
          (abstractEditTrans (ih t1 v depth cache1 _ h2)
            (abstractEditTrans (ih t2 b _ cache2 _ h3) (abstractEditLet hnd)))
      | Proj n i1 a =>
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t2⟩, hnd, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, cache2⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact abstractEditTrans (ih t a depth cache _ h1) (abstractEditProj hnd)
      | _ =>
        cases Result.ok_injective h; exact abstractEditRefl _

private theorem termsAbstractRangeBases {t t' : term.Terms} {e lo hi r : U32}
    (run : term.Terms.abstract_range t e lo hi = .ok (r, t')) : AbstractEdit t t' := by
  unfold term.Terms.abstract_range at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _, _⟩, step, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact abstractRangeEdit _ _ _ _ _ _ step
private theorem abstractEdit_binder {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {lambda : Bool} {domain body : U32}
    (made : (if lambda = true then Result.ok (expr_ast.Node.Lam domain body) else Result.ok (expr_ast.Node.Pi domain body)) = Result.ok node)
    (run : term.Terms.node t node = .ok out) :
    AbstractEdit t out.2 := by
  apply abstractEditNode _ run
  intro str eq
  cases eq
  cases lambda <;> simp at made

private theorem bind_loop0_abstractEdit {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {lambda : Bool}
    {first last first1 last1 lo : U32} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out) →
      AbstractEdit t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact abstractEditRefl _
  | some i =>
    obtain ⟨locals, read, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at read
    cases Result.ok_injective read
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, ty'⟩, openDomain, h⟩ := bind_eq_ok h
    have domainBacking : AbstractEdit t t1 := by
      split at openDomain
      · obtain ⟨⟨e, terms⟩, abstract, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact termsAbstractRangeBases abstract
      · cases Result.ok_injective openDomain
        exact abstractEditRefl _
    obtain ⟨nd, node, h⟩ := bind_eq_ok h
    obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
    exact abstractEditTrans domainBacking (abstractEditTrans (abstractEdit_binder node built) (ih h))

private theorem bind_loop1_abstractEdit {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {lambda : Bool} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out) →
      AbstractEdit t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact abstractEditRefl _
  | some var =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Free index =>
      obtain ⟨⟨abstracted, t1⟩, abstract, h⟩ := bind_eq_ok h
      have opened : term.Terms.abstract_free t body index 0#u32 = .ok (abstracted, t1) := by
        unfold term.Terms.abstract_free
        exact abstract
      simp only [nbe.Engine.impl.locals, lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨nd, node, h⟩ := bind_eq_ok h
      obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
      exact abstractEditTrans (termsAbstractFreeBases opened) (abstractEditTrans (abstractEdit_binder node built) (ih h))
    | _ => simp at h

private theorem checker_bind_abstractEdit {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) : AbstractEdit ck.en.t ck'.en.t := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals steps_with bind_loop0_abstractEdit
  all_goals steps_with bind_loop1_abstractEdit
  all_goals steps_with (fun h => termsAbstractRangeBases h)
  all_goals
    cases Result.ok_injective h
    first | assumption | apply abstractEditTrans <;> assumption

/-- Binding local variables in the checker preserves exact flat term bases and string validity. -/
theorem checkerBindPacked {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker} (h : check.Checker.bind ck vars body lam = .ok out) :
    Layered.Session.TermsFlatBasesKept ck.en.t out.2.en.t ∧ (StrsUtf8 ck.en.t → StrsUtf8 out.2.en.t) := by
  have edit := checker_bind_abstractEdit (res := out.1) h
  have sameU : out.2.en.t.u = ck.en.t.u := (checker_bind_scopeOnly (r := out.1) h).u
  refine ⟨⟨congrArg (·.flat) edit.1.packed, congrArg (·.flat) edit.1.extra,
      congrArg (·.flat) edit.1.levelArgs, congrArg (·.flat) edit.1.wideMasks,
      congrArg (·.flat) edit.1.nats, congrArg (·.flat) edit.1.strs, congrArg (·.flat) edit.1.freeBounds,
      congrArg (fun u : term.Universes => u.levels.base.flat) sameU,
      congrArg (fun u : term.Universes => u.map.base.flat) sameU⟩, ?_⟩
  intro keep i value read
  apply keep i value
  rwa [edit.2] at read

/-- Binding a nested term keeps the term-store backing and transports the name and string bounds. -/
theorem nested_bind_storage_frame {nst : inductive.Nested} {s s' : parse.Input}
    {e value : U32} {lambda : Bool}
    (terms : TermsPhysOK s.t) (bounds : NestedTermsWF nst s.t) (body : e.val < termLen s.t.scope)
    (run : inductive.Nested.bind nst s e lambda = .ok (value, s')) :
    s' = { s with t := s'.t } ∧ TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧
      TermsBackingKept s.t s'.t ∧ Layered.Session.TermsFlatBasesKept s.t s'.t ∧
      (StrsUtf8 s.t → StrsUtf8 s'.t) ∧ (TermNamesIn s.t s.env.names → TermNamesIn s'.t s.env.names) ∧
      value.val < termLen s'.t.scope := by
  unfold inductive.Nested.bind at run
  obtain ⟨context, captured, run⟩ := bind_eq_ok run
  have eq := input_context_eq captured
  subst context
  obtain ⟨⟨t, _⟩, take, run⟩ := bind_eq_ok run
  cases Layered.Session.mem_take_terms take
  simp only [lift, bind_ok] at run
  obtain ⟨st, fresh, run⟩ := bind_eq_ok run
  obtain ⟨ps, clone, run⟩ := bind_eq_ok run
  rw [vec_clone_ok (fun _ => rfl)] at clone
  cases Result.ok_injective clone
  obtain ⟨ck, started, run⟩ := bind_eq_ok run
  unfold check.Checker.new at started
  have freshPhys : StorePhysOK st s.t.scope s.env.names := storePhysOK_default fresh
  obtain ⟨start, sameTerms, _⟩ := checker_with_safety_terms_phys_ok terms freshPhys.termsIn started
  obtain ⟨_, clone, run⟩ := bind_eq_ok run
  rw [vec_clone_ok (fun _ => rfl)] at clone
  cases Result.ok_injective clone
  obtain ⟨en, initialized, run⟩ := bind_eq_ok run
  unfold nbe.Engine.initialize_locals at initialized
  obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
  obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
  cases Result.ok_injective initialized
  obtain ⟨binders, _, run⟩ := bind_eq_ok run
  let next := { ck with en := { ck.en with locals := nst.locals, local_binders := binders } }
  have initial : EngineTermsPhysOK next.en :=
    { start with locals := sameTerms.symm ▸ bounds.locals }
  obtain ⟨⟨result, finish⟩, bindRun, run⟩ := bind_eq_ok run
  change check.Checker.bind next (alloc.vec.Vec.deref nst.params) e lambda = .ok (result, finish) at bindRun
  obtain ⟨step, extension, _, valueBound, keptNames⟩ := checker_bind_frame initial
    (by simpa only [next, vec_deref_val, sameTerms] using bounds.params)
    (sameTerms.symm ▸ body) bindRun
  have termPrefix : TermsPrefix s.t finish.en.t := sameTerms ▸ extension
  have bindKept := checker_bind_backing bindRun
  have kept : TermsBackingKept s.t finish.en.t := sameTerms ▸ bindKept
  obtain ⟨bases, utf8⟩ : Layered.Session.TermsFlatBasesKept s.t finish.en.t ∧
      (StrsUtf8 s.t → StrsUtf8 finish.en.t) :=
    sameTerms ▸ checkerBindPacked (ck := next) (out := (result, finish)) bindRun
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  cases Result.ok_injective run
  exact ⟨rfl, step.terms, termPrefix, kept, bases, utf8,
    fun names => keptNames (sameTerms.symm ▸ names), valueBound⟩

theorem nested_bind_packed_frame {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e value : U32} {lambda : Bool}
    (phys : RepStoreCore s rows)
    (bounds : NestedTermsWF nst s.t) (body : e.val < termLen s.t.scope)
    (run : inductive.Nested.bind nst s e lambda = .ok (value, s')) :
    RepStoreCore s' rows ∧ ArenasExtend s s' ∧ BlockPackedFrame s s' ∧
      value.val < termLen s'.t.scope := by
  obtain ⟨shape, terms, pre, kept, bases, utf8, names, bounded⟩ :=
    nested_bind_storage_frame phys.terms bounds body run
  have core := phys.of_terms_growth terms (names phys.termNames) pre kept bases.2.2.2.2.2.2.2.2
  have growth := arenasExtend_terms_of_prefix (s := s) phys.terms terms pre
  have frame := BlockPackedFrame.of_terms_growth (s := s) phys.terms terms pre kept bases utf8
  rw [← shape] at core growth frame
  exact ⟨core, growth, frame, bounded⟩

/-- Single substitution grows the term store and carries its exact flat bases and leases. -/
theorem terms_subst_storage_frame {t t' : term.Terms} {body arg value : U32}
    (phys : TermsPhysOK t) (bodyIn : body.val < termLen t.scope) (argIn : arg.val < termLen t.scope)
    (call : term.Terms.subst t body arg = .ok (value, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsBackingKept t t' ∧
      Layered.Session.TermsFlatBasesKept t t' ∧ (StrsUtf8 t → StrsUtf8 t') ∧
      (∀ {names}, TermNamesIn t names → TermNamesIn t' names) ∧ value.val < termLen t'.scope := by
  let singleton : Slice U32 := { leng := 1, list := .cons arg .nil, bound := by scalar_tac }
  have many : term.Terms.subst_many t body singleton = .ok (value, t') := by
    have len : Slice.len singleton = 1#usize := by
      apply UScalar.eq_of_val_eq
      rfl
    have index : Slice.index_usize singleton 0#usize = .ok arg := by
      rfl
    unfold term.Terms.subst_many term.scope_adapter.many
    rw [len, ite_eq_left rfl, index, bind_ok]
    exact call
  obtain ⟨_, bodyRead⟩ := phys.store.terms.decodes body bodyIn
  obtain ⟨_, argRead⟩ := phys.store.terms.decodes arg argIn
  obtain ⟨shape, store, grow, decoded⟩ := terms_subst_ok phys.store bodyRead argRead call
  obtain ⟨nodes, extra, levels, masks, nats, strs, bounds, sameU⟩ := terms_subst_many_bases many
  have post : TermsPhysOK t' := ⟨store, sameU.symm ▸ phys.levels, phys.inst.scope_grow shape grow⟩
  have a := phys.store.terms.store
  have b := store.terms.store
  have pre : TermsPrefix t t' :=
    ⟨arenaVals_prefix_of_extends a.packed b.packed grow.packed,
      arenaVals_prefix_of_extends a.extra b.extra grow.extra,
      arenaVals_prefix_of_extends a.level_args b.level_args grow.level_args,
      arenaVals_prefix_of_extends a.wide_masks b.wide_masks grow.wide_masks,
      arenaVals_prefix_of_extends a.nats b.nats grow.nats,
      arenaVals_prefix_of_extends a.strs b.strs grow.strs, by rw [sameU]⟩
  have bases : Layered.Session.TermsFlatBasesKept t t' :=
    ⟨congrArg (·.flat) nodes, congrArg (·.flat) extra, congrArg (·.flat) levels,
      congrArg (·.flat) masks, congrArg (·.flat) nats, congrArg (·.flat) strs,
      congrArg (·.flat) bounds, congrArg (fun u : term.Universes => u.levels.base.flat) sameU,
      congrArg (fun u : term.Universes => u.map.base.flat) sameU⟩
  obtain ⟨_, read⟩ := rawTermDenotes_cell decoded
  refine ⟨post, pre, terms_subst_many_backing many, bases, ?_, ?_, termCell_some_lt b.packed read⟩
  · intro utf8 i str cell
    apply utf8 i str
    rwa [terms_subst_strs call] at cell
  · intro names bounded
    exact (terms_subst_phys_frame phys bounded bodyIn argIn call).2.1

private theorem termsSubstOneCore {s : parse.Input} {t' : term.Terms} {body arg value : U32}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (bodyIn : body.val < termLen s.t.scope) (argIn : arg.val < termLen s.t.scope)
    (call : term.Terms.subst s.t body arg = .ok (value, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ value.val < termLen t'.scope := by
  obtain ⟨terms, pre, kept, bases, utf8, names, bound⟩ :=
    terms_subst_storage_frame core.terms bodyIn argIn call
  exact ⟨arenasExtend_terms_of_prefix core.terms terms pre,
    core.of_terms_growth terms (names core.termNames) pre kept bases.2.2.2.2.2.2.2.2,
    BlockPackedFrame.of_terms_growth (s := s) core.terms terms pre kept bases utf8, bound⟩

private abbrev InstantiateParamsOut :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input

private theorem instantiateParamsLoopCore (rows : U32 → Option env.Decl) :
    ∀ (it : core.slice.iter.Iter U32) (s : parse.Input) (e : U32) (out : InstantiateParamsOut),
      inductive.Nested.instantiate_params_loop it s e = .ok out →
      RepStoreCore s rows → e.val < termLen s.t.scope →
      (∀ arg ∈ sliceRest it, arg.val < termLen s.t.scope) →
      ArenasExtend s out.2 ∧ RepStoreCore out.2 rows ∧ BlockPackedFrame s out.2 ∧
        ∀ value, out.1 = .Ok value → value.val < termLen out.2.t.scope := by
  partial_induct inductive.Nested.instantiate_params_loop
  intro loop ih it s e out call phys eIn argsIn
  obtain ⟨⟨step, it'⟩, iter, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases step with
  | none =>
    cases Result.ok_injective call
    exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _, fun _ accepted => by cases accepted; exact eIn⟩
  | some arg =>
    obtain ⟨sc, deref, call⟩ := bind_eq_ok call
    cases Result.ok_injective deref
    obtain ⟨view, read, call⟩ := bind_eq_ok call
    cases view with
    | Pi domain body =>
      obtain ⟨⟨value, next⟩, subst, call⟩ := bind_eq_ok call
      have bodyIn : body.val < termLen s.t.scope :=
        (children_lt_of_storeOK phys.terms.store (view_node_spec phys.terms.store.terms.store.packed phys.terms.store.terms.store.extra read)).2
      have argMem : arg ∈ sliceRest it := List.mem_of_mem_head? head.symm
      obtain ⟨grow, phys', frame, valueIn⟩ := termsSubstOneCore phys bodyIn (argsIn arg argMem) subst
      have termsLe := arenaLen_le_of_extends phys.terms.store.terms.store.packed
        phys'.terms.store.terms.store.packed grow.2.2.1.packed
      obtain ⟨grow', core, kept, good⟩ := ih _ _ _ _ call phys' valueIn
        (fun p member => (argsIn p (sliceRest_tail_mem tail member)).trans_le termsLe)
      exact ⟨grow.trans grow', core, frame.trans kept, good⟩
    | _ =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _, fun _ impossible => by cases impossible⟩

theorem nested_instantiate_params_core {self : inductive.Nested} {s s' : parse.Input} {e : U32}
    {params : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows) (eIn : e.val < termLen s.t.scope)
    (paramsIn : ∀ arg ∈ params.val, arg.val < termLen s.t.scope)
    (call : inductive.Nested.instantiate_params self s e params = .ok (r, s')) :
    ArenasExtend s s' ∧ RepStoreCore s' rows ∧ BlockPackedFrame s s' ∧
      ∀ value, r = .Ok value → value.val < termLen s'.t.scope := by
  unfold inductive.Nested.instantiate_params at call
  obtain ⟨it, iter, call⟩ := bind_eq_ok call
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iter
  cases Result.ok_injective iter
  exact instantiateParamsLoopCore rows _ _ _ _ call core eIn (by simpa [sliceRest] using paramsIn)

private theorem terms_level_store_core {s : parse.Input} {t' : term.Terms}
    {rows : U32 → Option env.Decl} {u : level_ast.Univ} {l : U32}
    (phys : RepStoreCore s rows) (names : UnivNamesIn (arenaLen s.env.names) u)
    (call : term.Terms.level s.t u = .ok (l, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } := by
  obtain ⟨terms, names', pre, _⟩ := terms_level_phys_frame phys.terms phys.termNames names call
  obtain ⟨scope, backing⟩ := terms_level_backing call
  have levelBases : t'.u.levels.base.flat = s.t.u.levels.base.flat ∧ t'.u.map.base.flat = s.t.u.map.base.flat := by
    unfold term.Terms.level at call
    obtain ⟨⟨_, u'⟩, made, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨?_, universes_level_flat made⟩
    unfold term.Universes.level at made
    obtain ⟨⟨_, _, _⟩, intern, made⟩ := bind_eq_ok made
    obtain ⟨_, _, made⟩ := bind_eq_ok made
    cases Result.ok_injective made
    rw [(level_intern_backing intern).2.1]
  have grow := arenasExtend_terms_of_prefix phys.terms terms pre
  have post := phys.of_terms_growth terms names' pre backing levelBases.2
  have refl := BlockPackedFrame.refl s
  refine ⟨grow, post, backing, ?_, refl.envBases, ?_, refl.displayUtf8, ?_, ?_, ?_⟩
  · exact ⟨congrArg (·.packed.base.flat) scope, congrArg (·.extra.base.flat) scope,
      congrArg (·.level_args.base.flat) scope, congrArg (·.wide_masks.base.flat) scope,
      congrArg (·.nats.base.flat) scope, congrArg (·.strs.base.flat) scope,
      congrArg (·.free_bounds.base.flat) scope, levelBases.1, levelBases.2⟩
  · intro utf8
    change ∀ i value, arenaCell t'.scope.strs i = some value → _
    rw [scope]
    exact utf8
  · change HintIndexOK s.t.scope.hints s.t.scope s.env.names → HintIndexOK t'.scope.hints t'.scope s.env.names
    rw [scope]
    exact id
  · change Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK t'.scope
    rw [scope]
    exact id
  · intro img base
    exact extendingBase_of_arena_growth phys.terms.store.terms.store terms.store.terms.store
      grow.2.2.1 grow.2.2.2.1 (ArenaExtends.refl _) (ArenaExtends.refl _)
      (arenaLen_le_of_extends phys.terms.levels.mem terms.levels.mem grow.2.2.2.1) le_rfl rfl base

private def CopyGrowth (a b : term.Terms) : Prop :=
  ∀ s : parse.Input, s.t = a → ∀ rows, RepStoreCore s rows →
    ArenasExtend s { s with t := b } ∧ RepStoreCore { s with t := b } rows ∧
      BlockPackedFrame s { s with t := b }

private theorem CopyGrowth.refl (a : term.Terms) : CopyGrowth a a := by
  intro s eq rows phys
  cases eq
  exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _⟩

private theorem CopyGrowth.trans {a b c : term.Terms} (ab : CopyGrowth a b)
    (bc : CopyGrowth b c) : CopyGrowth a c := by
  intro s eq rows phys
  obtain ⟨grow, core, kept⟩ := ab s eq rows phys
  obtain ⟨grow', core', kept'⟩ := bc { s with t := b } rfl rows core
  exact ⟨grow.trans grow', core', kept.trans kept'⟩

private theorem copyLevelWrite {t t' : term.Terms} {node : level_ast.Univ} {l : U32}
    (call : term.Terms.level t node = .ok (l, t'))
    (names : ∀ bound, UnivNamesIn bound node) : CopyGrowth t t' := by
  intro s eq rows phys
  exact terms_level_store_core phys (names _) (eq.symm ▸ call)

private theorem copySuccWrite {t t' : term.Terms} {a l : U32}
    (call : term.Terms.level t (.Succ a) = .ok (l, t')) : CopyGrowth t t' :=
  copyLevelWrite call (fun _ => trivial)

private theorem copyMaxWrite {t t' : term.Terms} {a b l : U32}
    (call : term.Terms.level t (.Max a b) = .ok (l, t')) : CopyGrowth t t' :=
  copyLevelWrite call (fun _ => trivial)

private theorem copyIMaxWrite {t t' : term.Terms} {a b l : U32}
    (call : term.Terms.level t (.IMax a b) = .ok (l, t')) : CopyGrowth t t' :=
  copyLevelWrite call (fun _ => trivial)

private theorem copyMakeMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (h : inductive.LevelCopy.mk_max self t a b = .ok out) :
    CopyGrowth t out.2.2 := by
  unfold inductive.LevelCopy.mk_max at h
  obtain ⟨⟨b1, k1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨b2, k2⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨bz1, -, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0_inr : ∀ p, s0 = .inr p → p.2.2 = t := by
    intro p hp
    cases bz1 with
    | false => cases Result.ok_injective hs0; cases hp
    | true =>
      obtain ⟨bz2, -, hs0⟩ := bind_eq_ok hs0
      cases bz2 with
      | false => cases Result.ok_injective hs0; cases hp
      | true =>
        by_cases hge : k1 ≥ k2
        · simp only [hge, ↓reduceIte] at hs0; cases Result.ok_injective hs0; cases hp; rfl
        · simp only [hge, ↓reduceIte] at hs0; cases Result.ok_injective hs0; cases hp; rfl
  cases s0 with
  | inr p =>
    have hp := hs0_inr p rfl
    cases Result.ok_injective h
    rw [hp]; exact CopyGrowth.refl _
  | inl _ =>
    obtain ⟨bEq, -, h⟩ := bind_eq_ok h
    cases bEq with
    | true => cases Result.ok_injective h; exact CopyGrowth.refl _
    | false =>
      obtain ⟨b3, -, h⟩ := bind_eq_ok h
      cases b3 with
      | true => cases Result.ok_injective h; exact CopyGrowth.refl _
      | false =>
        obtain ⟨b4, -, h⟩ := bind_eq_ok h
        cases b4 with
        | true => cases Result.ok_injective h; exact CopyGrowth.refl _
        | false =>
          obtain ⟨i, -, h⟩ := bind_eq_ok h
          obtain ⟨u, -, h⟩ := bind_eq_ok h
          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
          have hs1_inr : ∀ p, s1 = .inr p → p.2.2 = t := by
            intro p hp
            cases u with
            | Max x y =>
              dsimp only at hs1
              obtain ⟨b6, -, hs1⟩ := bind_eq_ok hs1
              cases b6 with
              | true => cases Result.ok_injective hs1; cases hp; rfl
              | false =>
                obtain ⟨b7, -, hs1⟩ := bind_eq_ok hs1
                cases b7 with
                | true => cases Result.ok_injective hs1; cases hp; rfl
                | false => cases Result.ok_injective hs1; cases hp
            | _ => cases Result.ok_injective hs1; cases hp
          cases s1 with
          | inr p =>
            have hp := hs1_inr p rfl
            cases Result.ok_injective h
            rw [hp]; exact CopyGrowth.refl _
          | inl _ =>
            obtain ⟨i1, -, h⟩ := bind_eq_ok h
            obtain ⟨u1, -, h⟩ := bind_eq_ok h
            obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
            have hs2_inr : ∀ p, s2 = .inr p → p.2.2 = t := by
              intro p hp
              cases u1 with
              | Max x y =>
                dsimp only at hs2
                obtain ⟨b6, -, hs2⟩ := bind_eq_ok hs2
                cases b6 with
                | true => cases Result.ok_injective hs2; cases hp; rfl
                | false =>
                  obtain ⟨b7, -, hs2⟩ := bind_eq_ok hs2
                  cases b7 with
                  | true => cases Result.ok_injective hs2; cases hp; rfl
                  | false => cases Result.ok_injective hs2; cases hp
              | _ => cases Result.ok_injective hs2; cases hp
            cases s2 with
            | inr p =>
              have hp := hs2_inr p rfl
              cases Result.ok_injective h
              rw [hp]; exact CopyGrowth.refl _
            | inl _ =>
              dsimp only at h
              obtain ⟨b6, -, h⟩ := bind_eq_ok h
              cases b6 with
              | true =>
                by_cases hgt : k1 > k2
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)] at h; cases Result.ok_injective h; exact CopyGrowth.refl _
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h; cases Result.ok_injective h; exact CopyGrowth.refl _
              | false =>
                obtain ⟨⟨l11, t1⟩, hlev, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                exact copyMaxWrite hlev

private theorem copyMakeIMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (h : inductive.LevelCopy.mk_imax self t a b = .ok out) :
    CopyGrowth t out.2.2 := by
  unfold inductive.LevelCopy.mk_imax at h
  unwind h using [copyIMaxWrite]
  all_goals
    first | exact copyMakeMax h |
      (cases Result.ok_injective h; first | exact CopyGrowth.refl _ | apply copyIMaxWrite; assumption)

private theorem copyLevelGrowth :
    ∀ self t l (out : (U32 × Bool) × inductive.LevelCopy × term.Terms),
      inductive.LevelCopy.level self t l = .ok out → CopyGrowth t out.2.2 := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h; exact CopyGrowth.refl _
  | none =>
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨u, -, h⟩ := bind_eq_ok h
    cases u with
    | Zero =>
      obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact CopyGrowth.refl _
    | Param p =>
      obtain ⟨i1, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o1, _⟩, -, h⟩ := bind_eq_ok h
      cases o1 with
      | none =>
        obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact CopyGrowth.refl _
      | some i2 =>
        obtain ⟨i3, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact CopyGrowth.refl _
    | Succ a =>
      obtain ⟨⟨⟨a1, rep⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      have g1 := ih self t a _ h1
      cases rep with
      | true =>
        obtain ⟨⟨i1, t2⟩, hlev, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact g1.trans (copySuccWrite hlev)
      | false =>
        obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact g1
    | Max a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, h2, h⟩ := bind_eq_ok h
      have g12 := (ih self t a _ h1).trans (ih self1 t1 b _ h2)
      cases ra with
      | true =>
        obtain ⟨⟨i1, self3, t3⟩, hmk, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact g12.trans (copyMakeMax hmk)
      | false =>
        cases rb with
        | true =>
          obtain ⟨⟨i1, self3, t3⟩, hmk, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact g12.trans (copyMakeMax hmk)
        | false =>
          obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact g12
    | IMax a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, h2, h⟩ := bind_eq_ok h
      have g12 := (ih self t a _ h1).trans (ih self1 t1 b _ h2)
      cases ra with
      | true =>
        obtain ⟨⟨i1, self3, t3⟩, hmk, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact g12.trans (copyMakeIMax hmk)
      | false =>
        cases rb with
        | true =>
          obtain ⟨⟨i1, self3, t3⟩, hmk, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact g12.trans (copyMakeIMax hmk)
        | false =>
          obtain ⟨⟨_, hm⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact g12

private theorem copyLevelStep {self : inductive.LevelCopy} {t : term.Terms} {l : U32}
    {out : (U32 × Bool) × inductive.LevelCopy × term.Terms}
    (call : inductive.LevelCopy.level self t l = .ok out) :
    CopyGrowth t out.2.2 :=
  copyLevelGrowth _ _ _ _ call

private abbrev CopyCache :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem copyLevelArgsGrowth (e c c' : U32) (empty empty' : Bool)
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (memo : CopyCache) :
    ∀ iter t copy acc (out : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32),
      inductive.copy_levels.go_loop iter t e copy memo c empty c' empty' us acc = .ok out →
        CopyGrowth t out.1 := by
  partial_induct inductive.copy_levels.go_loop
  intro loop ih iter t copy acc out call
  obtain ⟨⟨item, it⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact .refl _
  | some l =>
    obtain ⟨⟨⟨value, changed⟩, next, t'⟩, level, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    exact (copyLevelStep level).trans (ih _ _ _ _ _ call)

private theorem copyArgsGrowth {e c c' : U32} {empty empty' : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {memo : CopyCache}
    {iter t copy acc out}
    (call : inductive.copy_levels.go_loop iter t e copy memo c empty c' empty' us acc = .ok out) :
    CopyGrowth t out.1 :=
  copyLevelArgsGrowth _ _ _ _ _ _ _ _ _ _ _ _ call

private theorem copyConstNameIn {s : parse.Input} {rows : U32 → Option env.Decl} {e c : U32}
    {empty : Bool} (phys : RepStoreCore s rows)
    (read : scope_backend.Storage.view_node s.t.scope e = .ok (.Const c empty)) :
    c.val < arenaLen s.env.names := by
  have inside : e.val < termLen s.t.scope := by
    unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed at read
    simp only [lift, bind_ok] at read
    obtain ⟨p, index, _⟩ := bind_eq_ok read
    have cell := phys.terms.store.terms.store.packed.arenaCell_of_packed_uncached index
    rw [cast_usize_val] at cell
    exact phys.terms.store.terms.store.packed.some_lt cell
  obtain ⟨raw, decoded⟩ := phys.terms.store.terms.decodes e inside
  obtain ⟨node, readCell⟩ := rawTermDenotes_cell decoded
  obtain ⟨_, _, us, _, _, _, rfl, _⟩ := view_node_cell phys.terms.store.terms.store.packed phys.terms.store.terms.store.extra read readCell
  exact phys.termNames.nodes e.val (.Const c us) readCell

private theorem copyExprGrowth :
    ∀ t e copy memo (out : U32 × term.Terms × inductive.LevelCopy × CopyCache),
      inductive.copy_levels.go t e copy memo = .ok out → CopyGrowth t out.2.1 := by
  partial_induct inductive.copy_levels.go
  intro loop ih t e copy memo out run
  obtain ⟨hit, _, run⟩ := bind_eq_ok run
  cases hit with
  | some v => cases Result.ok_injective run; exact .refl _
  | none =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
    obtain ⟨view, read, run⟩ := bind_eq_ok run
    obtain ⟨stage, select, run⟩ := bind_eq_ok run
    have beforeNode : match stage with
        | .inr reused => CopyGrowth t reused.2.1
        | .inl built => CopyGrowth t built.1 ∧ ∀ s rows, s.t = t → RepStoreCore s rows →
            NodeNamesIn (arenaLen s.env.names) built.2.2.2 := by
      cases view with
      | «Sort» level =>
        obtain ⟨⟨⟨_, _⟩, _, _⟩, levelStep, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        exact ⟨copyLevelStep levelStep, fun _ _ _ _ => trivial⟩
      | Const c empty =>
        obtain ⟨⟨t1, _, _⟩, levels, select⟩ := bind_eq_ok select
        have growth : CopyGrowth t t1 := by
          split at levels
          · obtain ⟨_, _, levels⟩ := bind_eq_ok levels
            cases Result.ok_injective levels
            exact .refl _
          · iterate 3 obtain ⟨_, _, levels⟩ := bind_eq_ok levels
            obtain ⟨⟨_, _, _⟩, copied, levels⟩ := bind_eq_ok levels
            obtain ⟨_, _, levels⟩ := bind_eq_ok levels
            cases Result.ok_injective levels
            exact copyArgsGrowth copied
        cases Result.ok_injective select
        exact ⟨growth, fun s rows eq phys => copyConstNameIn phys (eq.symm ▸ read)⟩
      | App a b | Lam a b | Pi a b =>
        obtain ⟨⟨_, _, _, _⟩, left, select⟩ := bind_eq_ok select
        obtain ⟨⟨_, _, _, _⟩, right, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        exact ⟨(ih _ _ _ _ _ left).trans (ih _ _ _ _ _ right), fun _ _ _ _ => trivial⟩
      | Let a b c =>
        obtain ⟨⟨_, _, _, _⟩, type, select⟩ := bind_eq_ok select
        obtain ⟨⟨_, _, _, _⟩, value, select⟩ := bind_eq_ok select
        obtain ⟨⟨_, _, _, _⟩, body, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        exact ⟨((ih _ _ _ _ _ type).trans (ih _ _ _ _ _ value)).trans (ih _ _ _ _ _ body),
          fun _ _ _ _ => trivial⟩
      | Proj n i a =>
        obtain ⟨⟨_, _, _, _⟩, arg, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        refine ⟨ih _ _ _ _ _ arg, ?_⟩
        intro s rows eq phys
        rw [← eq] at read
        exact phys.termNames.nodes e.val (.Proj n i a) (view_node_spec phys.terms.store.terms.store.packed phys.terms.store.terms.store.extra read)
      | _ =>
        cases Result.ok_injective select
        exact CopyGrowth.refl _
    cases stage with
    | inr reused => cases Result.ok_injective run; exact beforeNode
    | inl built =>
      obtain ⟨stageTerms, stageCopy, stageMemo, node⟩ := built
      obtain ⟨before, names⟩ := beforeNode
      obtain ⟨same, _, run⟩ := bind_eq_ok run
      split at run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact before
      · obtain ⟨⟨value, after⟩, build, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        intro s eq rows phys
        obtain ⟨grow, core, kept⟩ := before s eq rows phys
        obtain ⟨grown, post, frame, _⟩ := terms_node_store_core core (names s rows eq phys) build
        exact ⟨grow.trans grown, post, kept.trans frame⟩

private theorem copyLevelsGrowth {t t' : term.Terms} {e : U32} {ps ls : Slice U32} {verdict}
    (call : inductive.copy_levels t e ps ls = .ok (verdict, t')) :
    CopyGrowth t t' := by
  unfold inductive.copy_levels at call
  unwind call
  all_goals
    cases Result.ok_injective call
    first | exact CopyGrowth.refl _ | exact copyExprGrowth _ _ _ _ _ (by assumption)

/-- Level copying preserves the common store and packed backing, including on refusal. -/
theorem nested_copy_levels_store_core {s : parse.Input} {t' : term.Terms} {e : U32}
    {rows : U32 → Option env.Decl} {ps ls : Slice U32} {verdict}
    (phys : RepStoreCore s rows) (eIn : e.val < termLen s.t.scope)
    (lsIn : ∀ l ∈ ls.val, l.val < arenaLen s.t.u.levels)
    (call : inductive.copy_levels s.t e ps ls = .ok (verdict, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ ∀ value, verdict = .Ok value → value.val < termLen t'.scope := by
  obtain ⟨grow, core, kept⟩ := copyLevelsGrowth call s rfl rows phys
  refine ⟨grow, core, kept, ?_⟩
  intro value same
  cases same
  have source : RawScoped s.t.scope e (fun _ => True) := by
    obtain ⟨raw, read⟩ := phys.terms.store.terms.decodes e eIn
    exact ⟨raw, read, fun _ _ => trivial⟩
  obtain ⟨_, _, read, _⟩ :=
    copyLevelsScoped phys.terms.store phys.terms.levels phys.terms.inst lsIn source call
  exact rawTermDenotes_lt core.terms.store.terms.store read

private theorem nestedRootStoreCore {s : parse.Input} {ev : env.Environment} {resultName : U32}
    {rows : U32 → Option env.Decl} (phys : RepStoreCore s rows)
    (call : env.Environment.name s.env (toStr "_nested") = .ok (resultName, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧ resultName.val < arenaLen ev.names := by
  let text := toStr "_nested"
  have encoded : StdModel.strOfString "_nested" = .ok text :=
    strOfString_toStr (lit_fits "_nested" (by decide))
  have bytes := bv_strOfString encoded
  unfold env.Environment.name at call
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at call
  obtain ⟨lookup, lookupRun, call⟩ := bind_eq_ok call
  cases lookup with
  | some _ =>
    cases Result.ok_injective call
    have read := phys.keys.tables.2.2.2.2.2.1 text resultName lookupRun
    exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _, phys.keys.tables.1.some_lt read⟩
  | none =>
    have literal : bv text = [95, 110, 101, 115, 116, 101, 100] := by
      rw [bytes, Layered.Session.sbv_eq_encode]
      decide
    have hlen : 0 < text.val.length := by
      have := congrArg List.length literal
      simp [bv] at this
      omega
    have clean : ∀ b ∈ text.val, b.val ≠ 46 := by
      intro b hb
      have hm : b.val ∈ bv text := List.mem_map_of_mem hb
      rw [literal] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    obtain ⟨_, byteRun, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at byteRun
    cases Result.ok_injective byteRun
    have step := (name_loop_plain text text s.env 0#u32 0#usize 0#usize (resultName, ev) call rfl clean hlen).2
      (Nat.zero_le _) rfl rfl
    have rootIn : (0#u32).val < arenaLen s.env.names :=
      phys.keys.tables.1.some_lt phys.keys.tables.2.2.2.2.1
    obtain ⟨grow, core, kept, _, nameIn⟩ := str_name_store_core phys rootIn ⟨_, strToUTF8_of_bytes bytes⟩ step
    exact ⟨grow, core, kept, nameIn⟩

private theorem appendAfterStoreCore {s : parse.Input} {ev : env.Environment} {n resultName : U32} {suffix : Str}
    {rows : U32 → Option env.Decl} (phys : RepStoreCore s rows)
    (utf : ∃ str, strToUTF8? suffix = some str)
    (call : env.Environment.append_after s.env n suffix = .ok (resultName, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧ resultName.val < arenaLen ev.names := by
  unfold env.Environment.append_after at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  obtain ⟨key, read, call⟩ := bind_eq_ok call
  obtain ⟨shape, clone, call⟩ := bind_eq_ok call
  rw [nameKey_clone] at clone
  cases Result.ok_injective clone
  obtain ⟨⟨mid, value⟩, append, call⟩ := bind_eq_ok call
  have cell := Layered.Session.name_key_cell_of read
  have baseIn : base.val < arenaLen s.env.names := by
    rw [phys.keys.tables.2.2.1]
    exact phys.keys.tables.2.1.some_lt cell
  have update : ArenasExtend s { s with env := mid } ∧ RepStoreCore { s with env := mid } rows ∧
      BlockPackedFrame s { s with env := mid } ∧ value.val < arenaLen mid.names := by
    cases key with
    | Root | Num =>
      obtain ⟨⟨_, _⟩, step, append⟩ := bind_eq_ok append
      cases Result.ok_injective append
      obtain ⟨grow, core, frame, _, bound⟩ := str_name_store_core phys baseIn utf step
      exact ⟨grow, core, frame, bound⟩
    | Str parent component =>
      simp only [lift, bind_ok, alloc.sync.Arc.deref,
        alloc.string.String.push_str, Aeneas.Std.bind_assoc] at append
      iterate 5 obtain ⟨_, _, append⟩ := bind_eq_ok append
      obtain ⟨part, encoded, append⟩ := bind_eq_ok append
      obtain ⟨⟨_, _⟩, step, append⟩ := bind_eq_ok append
      cases Result.ok_injective append
      have parentIn := (phys.keys.strParent base.val parent component cell).trans baseIn
      obtain ⟨grow, core, frame, _, bound⟩ :=
        str_name_store_core phys parentIn ⟨_, strToUTF8_of_bytes (bv_strOfString encoded)⟩ step
      exact ⟨grow, core, frame, bound⟩
  obtain ⟨grow, midCore, frame, valueIn⟩ := update
  split at call
  · cases Result.ok_injective call
    exact ⟨grow, midCore, frame, valueIn⟩
  · split at call
    · cases Result.ok_injective call
      exact ⟨grow, midCore, frame, valueIn⟩
    · obtain ⟨⟨renamed, last⟩, replace, call⟩ := bind_eq_ok call
      obtain ⟨grown, post, kept, renamedIn⟩ := replace_prefix_store_core midCore valueIn replace
      cases renamed with
      | none => simp [core.option.Option.expect, Result.ofOption] at call
      | some found =>
        obtain ⟨selected, select, call⟩ := bind_eq_ok call
        simp [core.option.Option.expect, Result.ofOption] at select
        subst selected
        cases Result.ok_injective call
        exact ⟨grow.trans grown, post, frame.trans kept, renamedIn _ rfl⟩

/-- Preserve packed name storage across rejected candidates until the allocator finds a fresh name. -/
theorem auxiliaryNameLoopStoreCore (rows : U32 → Option env.Decl) (j : U32) :
    ∀ (nst : inductive.Nested) (s : parse.Input) (out : inductive.Nested × parse.Input × U32),
      inductive.Nested.auxiliary_name_loop nst s j = .ok out → RepStoreCore s rows →
      ArenasExtend s out.2.1 ∧ RepStoreCore out.2.1 rows ∧ BlockPackedFrame s out.2.1 ∧
        out.2.2.val < arenaLen out.2.1.env.names := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih nst s out call phys
  obtain ⟨⟨root, ev1⟩, make, call⟩ := bind_eq_ok call
  obtain ⟨grow1, core1, frame1, rootIn⟩ := nestedRootStoreCore phys make
  obtain ⟨⟨named, ev2⟩, rename, call⟩ := bind_eq_ok call
  obtain ⟨grow2, core2, frame2, namedIn⟩ := replace_prefix_store_core core1 rootIn rename
  cases named with
  | none => simp [core.option.Option.unwrap, Result.ofOption] at call
  | some base =>
    obtain ⟨val, unwrap, call⟩ := bind_eq_ok call
    change Result.ok base = .ok val at unwrap
    cases Result.ok_injective unwrap
    iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨suffix, encode, call⟩ := bind_eq_ok call
    obtain ⟨⟨aux, ev3⟩, append, call⟩ := bind_eq_ok call
    obtain ⟨grow3, core3, frame3, auxIn⟩ :=
      appendAfterStoreCore core2 ⟨_, strToUTF8_of_bytes (bv_strOfString encode)⟩ append
    have grow := (grow1.trans grow2).trans grow3
    have frame := (frame1.trans frame2).trans frame3
    iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨later, post, kept, last⟩ := ih _ _ _ call core3
      exact ⟨grow.trans later, post, frame.trans kept, last⟩
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      split at call
      · obtain ⟨later, post, kept, last⟩ := ih _ _ _ call core3
        exact ⟨grow.trans later, post, frame.trans kept, last⟩
      · cases Result.ok_injective call
        exact ⟨grow, core3, frame, auxIn⟩

private theorem arenaCell_after_push {T : Type} [ArenaRecord T]
    {a b : verified_arena.Arena T} {x y : T} {i : Nat}
    (call : a.push x = .ok b) (read : arenaCell b i = some y) :
    arenaCell a i = some y ∨ y = x := by
  unfold verified_arena.Arena.push at call
  obtain ⟨tail, appended, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have values := Layered.Nbe.vec_push appended
  by_cases bounded : i ≤ Usize.max
  · have fits : i < 2 ^ UScalarTy.Usize.numBits := by
      have maxLt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have positive : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      exact bounded.trans_lt maxLt
    let idx : Usize := Usize.ofNatCore i fits
    let pos := (core.num.Usize.wrapping_sub idx a.base.len).val
    by_cases new : pos = a.tail.val.length
    · have returned : ∃ o, verified_arena.Arena.try_get ArenaRecord.record
          { a with tail } idx = .ok o ∧ o = some y := by
        have hi : idx.val = i := rfl
        unfold arenaCell at read
        simp only [bounded, ↓reduceDIte] at read
        split at read
        · exact ⟨_, Classical.choose_spec (by assumption), read⟩
        · cases read
      obtain ⟨o, lookup, rfl⟩ := returned
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail at lookup
      simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
        Slice.from_val, values] at lookup
      cases baseRead : a.base.values.val[idx.val]? with
      | some found =>
        left
        have readOld : verified_arena.Arena.try_get ArenaRecord.record a idx = .ok (some found) := by
          unfold verified_arena.Arena.try_get storage.Base.get_with_tail
          simp [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
            Slice.from_val, baseRead]
        have same : Result.ok (some found) = Result.ok (some y) := by
          simpa only [baseRead, bind_ok] using lookup
        exact (arenaCell_of_try_get readOld).trans (Result.ok_injective same)
      | none =>
        right
        have tailHit : (a.tail.val ++ [x])[pos]? = some x := by
          rw [new, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        simp only [pos] at tailHit
        simp only [baseRead, tailHit] at lookup
        exact (Option.some.inj (Result.ok_injective lookup)).symm
    · left
      suffices equal : arenaCell { a with tail } i = arenaCell a i by rw [← equal]; exact read
      apply arenaCell_congr
      intro index same
      have indexEq : index = idx := UScalar.eq_of_val_eq same
      subst index
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail
      simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
        Slice.from_val, values]
      have tailEq : (a.tail.val ++ [x])[pos]? = a.tail.val[pos]? := by
        by_cases inside : pos < a.tail.val.length
        · rw [List.getElem?_append_left inside]
        · have over : a.tail.val.length < pos := by omega
          have oldNone : a.tail.val[pos]? = none := List.getElem?_eq_none (Nat.le_of_lt over)
          have newNone : (a.tail.val ++ [x])[pos]? = none := List.getElem?_eq_none (by simp; omega)
          exact newNone.trans oldNone.symm
      simp only [pos] at tailEq
      rw [tailEq]
  · rw [arenaCell_of_gt_max _ bounded] at read
    cases read

private def StringCellValid (s : alloc.sync.Arc String) : Prop :=
  ∃ bs v, alloc.string.String.as_bytes s = .ok bs ∧
    alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
    alloc.string.String.from_utf8 v = .ok (.Ok s)

private def ValidStringArena (arena : verified_arena.Arena (alloc.sync.Arc String)) : Prop :=
  ∀ i value, arenaCell arena i = some value → StringCellValid value

private theorem StrArenaStep.valid {a b : verified_arena.Arena (alloc.sync.Arc String)}
    {node : expr_ast.Node}
    (move : StrArenaStep a node b) (literal : ∀ str, node = .Str str → StringCellValid str)
    (prior : ValidStringArena a) : ValidStringArena b := by
  intro i value read
  rcases move with rfl | ⟨str, kind, push⟩
  · exact prior i value read
  · rcases arenaCell_after_push push read with kept | rfl
    · exact prior i value kept
    · exact literal _ kind

private theorem storageNodeKeepsStrings {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {key : U32}
    (call : s.node node leaf true = .ok (some key, sc))
    (prior : ValidStringArena s.strs) : ValidStringArena sc.strs := by
  have literal (str : alloc.sync.Arc String) (kind : node = .Str str) : StringCellValid str :=
    nodeStringBytesOK (kind ▸ call)
  have inline {st : scope_backend.Storage} {ret} (made : st.try_push_inline node leaf = .ok ret) :
      ValidStringArena st.strs → ValidStringArena ret.2.strs :=
    StrArenaStep.valid (tryPushInline_strs made) literal
  have slow {st : scope_backend.Storage} {ret} (made : st.push_node_slow node leaf = .ok ret) :
      ValidStringArena st.strs → ValidStringArena ret.2.strs :=
    StrArenaStep.valid (pushSlow_strs made) literal
  unfold scope_backend.Storage.node at call
  split at call
  · rw [freeVariable_strs call]; exact prior
  · obtain ⟨i, -, call⟩ := bind_eq_ok call
    obtain ⟨b, -, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨hash, -, call⟩ := bind_eq_ok call
      obtain ⟨s0, hs0, call⟩ := bind_eq_ok call
      have hs0_inr : ∀ p, s0 = .inr p → p.2 = s := by
        intro p hp
        simp only [↓reduceIte] at hs0
        obtain ⟨inc, -, hs0⟩ := bind_eq_ok hs0
        obtain ⟨o, -, hs0⟩ := bind_eq_ok hs0
        cases o with
        | none => cases Result.ok_injective hs0; cases hp
        | some _ => cases Result.ok_injective hs0; cases hp; rfl
      cases s0 with
      | inr p =>
        have hp := hs0_inr p rfl
        cases Result.ok_injective call
        dsimp only at hp
        rw [hp]
        exact prior
      | inl _ =>
        obtain ⟨⟨o, self1⟩, hinline, call⟩ := bind_eq_ok call
        have h1 := inline hinline prior
        obtain ⟨s1, hs1, call⟩ := bind_eq_ok call
        have hs1_post : match s1 with
            | .inl p => ValidStringArena p.1.strs
            | .inr p => ValidStringArena p.2.strs := by
          cases o with
          | none =>
            obtain ⟨⟨o1, self2⟩, hslow, hs1⟩ := bind_eq_ok hs1
            have h2 := slow hslow h1
            cases o1 <;> (cases Result.ok_injective hs1; exact h2)
          | some res =>
            cases res <;> (cases Result.ok_injective hs1; exact h1)
        cases s1 with
        | inr p =>
          cases Result.ok_injective call
          exact hs1_post
        | inl p =>
          simp only [↓reduceIte] at call
          obtain ⟨i1, -, call⟩ := bind_eq_ok call
          obtain ⟨th, -, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact hs1_post
    · cases Result.ok_injective call

private theorem termsNodeKeepsUtf8 {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (call : term.Terms.node t node = .ok (out, t')) :
    ValidStringArena t.scope.strs → ValidStringArena t'.scope.strs := by
  obtain ⟨_, made⟩ := terms_node_storage_call call
  exact storageNodeKeepsStrings made

private theorem save_block_strs {s s' : scope_backend.Storage} {e d r : U32}
    (run : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at run
  wind_using run []
  strs_return run

private theorem scope_block_strs :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d = .ok out →
        out.2.strs = s.strs :=
  scope_block_preserves (·.strs) scopeIntern_strs save_block_strs

private theorem scope_block_strs' {s : scope_backend.Storage} {e d : U32}
    {out : Option U32 × scope_backend.Storage}
    (run : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d = .ok out) :
    out.2.strs = s.strs :=
  scope_block_strs s e d out run

private theorem scope_set_arguments_strs {s s' : scope_backend.Storage} {vs : alloc.vec.Vec U32}
    (run : scope_backend.Storage.set_arguments s vs = .ok s') : s'.strs = s.strs := by
  unfold scope_backend.Storage.set_arguments at run
  wind_using run []
  all_goals strs_return run

theorem scope_many_strs {s s' : scope_backend.Storage} {e : U32} {vs : alloc.vec.Vec U32}
    {o : Option U32} (run : scope_backend.Storage.many s e vs = .ok (o, s')) :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.many at run
  wind_using run [scope_set_arguments_strs]
  all_goals first
    | exact scope_single_strs run
    | simpa only [*] using scope_block_strs' run
    | strs_return run

private theorem terms_subst_many_strs {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (run : term.Terms.subst_many t e vs = .ok (r, t')) :
    t'.scope.strs = t.scope.strs := by
  unfold term.Terms.subst_many term.scope_adapter.many at run
  dsimp only at run
  split at run
  · peel run as ⟨v, _ignored⟩
    exact terms_subst_strs run
  · peel run as ⟨v, _ignored⟩
    peel run as ⟨out, step⟩
    obtain ⟨o, sc⟩ := out
    peel run as ⟨i, _ignored⟩
    cases Result.ok_injective run
    exact scope_many_strs step

private theorem substLevelStrs {t : term.Terms} {l : U32} {ps us : Slice U32}
    {out : U32 × term.Terms} (call : term.Terms.subst_level t l ps us = .ok out) :
    out.2.scope.strs = t.scope.strs := by
  unfold term.Terms.subst_level at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rfl

private theorem substLevelArgsStrs {t : term.Terms} {ls ps us : Slice U32}
    {out : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = .ok out) :
    out.2.scope.strs = t.scope.strs := by
  have work : ∀ it t acc (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us it t acc = .ok out →
        out.1.scope.strs = t.scope.strs := by
    partial_induct term.Terms.instantiate_levels.subst_levels_loop
    intro loop ih it t acc out call
    obtain ⟨⟨item, it'⟩, _, call⟩ := bind_eq_ok call
    cases item with
    | none => cases Result.ok_injective call; rfl
    | some l =>
      obtain ⟨⟨idx, mid⟩, made, call⟩ := bind_eq_ok call
      obtain ⟨acc', _, call⟩ := bind_eq_ok call
      exact (ih it' mid acc' out call).trans (substLevelStrs made)
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨it, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, copied, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact work _ _ _ _ copied
private theorem instantiateGoStrs (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = .ok out →
        out.2.1.scope.strs = t.scope.strs := by
  partial_induct term.Terms.instantiate_levels.go
  intro loop ih t e cache out call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨cached, _, call⟩ := bind_eq_ok call
    cases cached with
    | some found => cases Result.ok_injective call; rfl
    | none =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨view, _, call⟩ := bind_eq_ok call
      obtain ⟨step, inspect, call⟩ := bind_eq_ok call
      cases step with
      | inr reused =>
        have same : reused.2.1 = t := by
          cases view with
          | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ =>
            unwind inspect
            all_goals cases Result.ok_injective inspect
          | _ => cases Result.ok_injective inspect; rfl
        cases Result.ok_injective call
        rw [same]
      | inl built =>
        obtain ⟨mid, scratch, node⟩ := built
        have update : mid.scope.strs = t.scope.strs ∧ ∀ str, node ≠ .Str str := by
          cases view with
          | «Sort» l =>
            obtain ⟨⟨_, _⟩, subst, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact ⟨substLevelStrs subst, by intro str eq; cases eq⟩
          | Const c empty =>
            obtain ⟨⟨_, _⟩, levels, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            refine ⟨?_, by intro str eq; cases eq⟩
            split at levels
            · obtain ⟨_, _, levels⟩ := bind_eq_ok levels
              cases Result.ok_injective levels
              rfl
            · iterate 3 obtain ⟨_, _, levels⟩ := bind_eq_ok levels
              obtain ⟨⟨_, _⟩, subst, levels⟩ := bind_eq_ok levels
              cases Result.ok_injective levels
              exact substLevelArgsStrs subst
          | App a b | Lam a b | Pi a b =>
            obtain ⟨⟨_, _, _⟩, left, inspect⟩ := bind_eq_ok inspect
            obtain ⟨⟨_, _, _⟩, right, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact ⟨(ih _ _ _ _ right).trans (ih _ _ _ _ left), by intro str eq; cases eq⟩
          | Let a b c =>
            obtain ⟨⟨_, _, _⟩, type, inspect⟩ := bind_eq_ok inspect
            obtain ⟨⟨_, _, _⟩, value, inspect⟩ := bind_eq_ok inspect
            obtain ⟨⟨_, _, _⟩, body, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact ⟨(ih _ _ _ _ body).trans ((ih _ _ _ _ value).trans (ih _ _ _ _ type)),
              by intro str eq; cases eq⟩
          | Proj n i a =>
            obtain ⟨⟨_, _, _⟩, child, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact ⟨ih _ _ _ _ child, by intro str eq; cases eq⟩
          | _ => cases Result.ok_injective inspect
        iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact update.1
        · obtain ⟨⟨_, _⟩, made, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact (termsNodeNonstr update.2 made).trans update.1
  · cases Result.ok_injective call; rfl

private theorem terms_instantiate_levels_strs {t t' : term.Terms} {e r : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels t e ps us = .ok (r, t')) :
    t'.scope.strs = t.scope.strs := by
  unfold term.Terms.instantiate_levels at call
  unwind call
  all_goals
    cases Result.ok_injective call
    first | rfl | exact instantiateGoStrs ps us _ _ _ _ (by assumption)

private theorem exactTermBasesOfGrowth {before after : term.Terms}
    (growth : TermArenaGrowth before after) (levelMap : MapKeep before after) :
    Layered.Session.TermsFlatBasesKept before after :=
  ⟨congrArg (·.flat) growth.scope.packed.base, congrArg (·.flat) growth.scope.extra.base,
    congrArg (·.flat) growth.scope.level_args.base, congrArg (·.flat) growth.scope.wide_masks.base,
    congrArg (·.flat) growth.scope.nats.base, congrArg (·.flat) growth.scope.strs.base,
    congrArg (·.base.flat) growth.scope.freeBounds, congrArg (·.flat) growth.levels.base, levelMap⟩

private theorem termLevelExactMap {t t' : term.Terms} {node : level_ast.Univ} {l : U32}
    (call : term.Terms.level t node = .ok (l, t')) :
    MapKeep t t' := by
  unfold term.Terms.level at call
  obtain ⟨⟨_, _⟩, made, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact universes_level_flat made

/-- Checker term writes preserve the exact flat-base handles of `term.Terms`. -/
theorem checkerPackedBases : CheckerTermFrame Layered.Session.TermsFlatBasesKept where
  sameStores := by
    intro a b scope levels
    simp [Layered.Session.TermsFlatBasesKept, scope, levels]
  trans := Layered.Session.TermsFlatBasesKept.trans
  node := fun run => exactTermBasesOfGrowth (term_node_arena_growth run)
    (congrArg (fun u : term.Universes => u.map.base.flat) (terms_node_scope run).u)
  level := fun run => exactTermBasesOfGrowth (term_level_arena_growth run) (termLevelExactMap run)
  instantiate := fun run =>
    exactTermBasesOfGrowth (terms_instantiate_levels_growth run) (instantiate_levels_mapKeep run)
  substMany := by
    intro _ _ _ _ _ run
    obtain ⟨packed, extra, args, masks, nats, strs, bounds, u⟩ := terms_subst_many_bases run
    exact ⟨congrArg (·.flat) packed, congrArg (·.flat) extra, congrArg (·.flat) args,
      congrArg (·.flat) masks, congrArg (·.flat) nats, congrArg (·.flat) strs,
      congrArg (·.flat) bounds, congrArg (fun u : term.Universes => u.levels.base.flat) u, congrArg (fun u : term.Universes => u.map.base.flat) u⟩

/-- Checker term writes preserve UTF-8 validity of all string cells. -/
theorem checkerUtf8Frame : CheckerTermFrame (fun a b => StrsUtf8 a → StrsUtf8 b) where
  sameStores := by intro a b scope _; unfold StrsUtf8; rw [scope]; exact id
  trans := fun ab bc => bc ∘ ab
  node := fun run => termsNodeKeepsUtf8 run
  level := by
    intro a node out run
    have same := (terms_level_backing run).1
    unfold StrsUtf8
    rw [same]
    exact id
  instantiate := by
    intro a b e r ps us run
    unfold StrsUtf8
    rw [terms_instantiate_levels_strs run]
    exact id
  substMany := by
    intro a b e r ps run
    unfold StrsUtf8
    rw [terms_subst_many_strs run]
    exact id

/-- Checking computation rules preserves exact term bases and validity of all string cells. -/
theorem recursorRulesPackedBacking {ck : check.Checker} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (call : inductive.recursor_rules_preserve_types ck d = .ok out) :
    Layered.Session.TermsFlatBasesKept ck.en.t out.2.en.t ∧ (StrsUtf8 ck.en.t → StrsUtf8 out.2.en.t) :=
  ⟨recursorRulesPreserveTypesFrame checkerPackedBases call,
    recursorRulesPreserveTypesFrame checkerUtf8Frame call⟩

private theorem checkerBindPackedBases : CheckerBindFrame Layered.Session.TermsFlatBasesKept :=
  fun h => (checkerBindPacked h).1

private theorem checkerBindUtf8 : CheckerBindFrame (fun a b => StrsUtf8 a → StrsUtf8 b) :=
  fun h => (checkerBindPacked h).2

/-- Recursor generation preserves exact term bases and validity of all string cells on every
returned verdict. -/
theorem recursorDeclarationsPackedBacking {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {flag : Bool} {elim : U32} {out}
    (call : inductive.recursor_declarations ck inds ctors shapes recnames recps levels flag elim = .ok out) :
    Layered.Session.TermsFlatBasesKept ck.en.t out.2.en.t ∧ (StrsUtf8 ck.en.t → StrsUtf8 out.2.en.t) :=
  ⟨recursorDeclarationsFrame checkerPackedBases checkerBindPackedBases call,
    recursorDeclarationsFrame checkerUtf8Frame checkerBindUtf8 call⟩

/-- Built-in signature validation preserves exact term bases and validity of all string cells on both verdicts. -/
theorem builtins_validate_packed {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) :
    Layered.Session.TermsFlatBasesKept t out.2 ∧ (StrsUtf8 t → StrsUtf8 out.2) :=
  ⟨builtins_validate_frame checkerPackedBases checkerBindPackedBases h,
    builtins_validate_frame checkerUtf8Frame checkerBindUtf8 h⟩

/-- Allocating parameter levels keeps the exact packed term bases. -/
theorem termsParamLevelsPackedBacking {t : term.Terms} {ps : Slice U32} {out : alloc.vec.Vec U32 × term.Terms}
    (call : term.Terms.param_levels t ps = .ok out) : Layered.Session.TermsFlatBasesKept t out.2 :=
  termsParamLevelsFrame checkerPackedBases call

/-- Opening parameter locals preserves the packed term bases and validity of all string cells. -/
theorem paramLocalsPackedBacking {ck : check.Checker} {ty : U32} {count : Usize}
    {out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (call : inductive.param_locals ck ty count = .ok out) :
    Layered.Session.TermsFlatBasesKept ck.en.t out.2.en.t ∧ (StrsUtf8 ck.en.t → StrsUtf8 out.2.en.t) :=
  ⟨paramLocalsFrame checkerPackedBases call, paramLocalsFrame checkerUtf8Frame call⟩

/-- Checking formers and constructor parameter domains keeps the packed term bases
and the validity of all string cells on both verdicts. -/
theorem checkFormersAndDomainsPackedBacking {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32} {out}
    (call : inductive.check_formers_and_domains ck inds ctors np params = .ok out) :
    Layered.Session.TermsFlatBasesKept ck.en.t out.2.1.en.t ∧
      (StrsUtf8 ck.en.t → StrsUtf8 out.2.1.en.t) :=
  ⟨(checkFormersAndDomainsFrame checkerPackedBases call).1,
    (checkFormersAndDomainsFrame checkerUtf8Frame call).1⟩

/-- Checking constructors in either field mode preserves the packed bases and
the validity of string cells on both verdicts. -/
theorem checkCtorsPackedBacking {ck : check.Checker} {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {res : U32} {fields : inductive.Fields} {out}
    (call : inductive.check_ctors ck ctors inds params levels res names fields = .ok out) :
    Layered.Session.TermsFlatBasesKept ck.en.t out.2.en.t ∧ (StrsUtf8 ck.en.t → StrsUtf8 out.2.en.t) :=
  ⟨(checkCtorsFrame checkerPackedBases checkerBindPackedBases call).1,
    (checkCtorsFrame checkerUtf8Frame checkerBindUtf8 call).1⟩

end Layered.Stateful
