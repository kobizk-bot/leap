import Layered.Check.EnvOK
import Layered.Check.StringSchema
import Layered.Terms.Spine

/-! Definition bodies and application arguments read by the native bitwise and fixpoint schemas. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem bitwise_function_row {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {op bitwise f : U32} (hw : TermStoreWF t.scope) (table : EnvRows ev rows)
    (call : native.bitwise_function t ev op bitwise = Result.ok (some f)) :
    ∃ d v hints head empty, rows op = some d ∧ d.kind = .Definition v hints ∧
      termCell t.scope v.val = some (.App head f) ∧
      scope_backend.Storage.view_node t.scope head = Result.ok (.Const bitwise empty) := by
  unfold native.bitwise_function at call
  simp only [env.Environment.impl.decls, bind_ok] at call
  obtain ⟨entry, found, call⟩ := bind_eq_ok call
  have row : rows op = entry := Result.ok_injective ((table.map op).symm.trans found)
  cases entry with
  | none => cases Result.ok_injective call
  | some d =>
    simp only [lift, bind_ok, alloc.sync.Arc.deref] at call
    cases kind : d.kind <;> simp only [kind] at call <;> try exact nomatch Result.ok_injective call
    rename_i v hints
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
    obtain ⟨nv, hnv, call1⟩ := bind_eq_ok call
    cases nv <;> dsimp only at call1 <;> try exact nomatch Result.ok_injective call1
    rename_i head fn
    obtain ⟨nv1, hnv1, call2⟩ := bind_eq_ok call1
    cases nv1 <;> dsimp only at call2 <;> try exact nomatch Result.ok_injective call2
    rename_i c empty
    split at call2
    · rename_i hcb
      subst hcb
      cases Option.some.inj (Result.ok_injective call2)
      exact ⟨d, v, hints, head, empty, row, kind, by simpa using view_node_spec hw.packed hw.extra hnv, hnv1⟩
    · cases Result.ok_injective call2

theorem fix_functional_row {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {unary f : U32} {over : Bool} {domain : Option U32}
    (hw : TermStoreWF t.scope) (table : EnvRows ev rows)
    (call : native.fix_functional t ev unary over = Result.ok (some (domain, f))) :
    ∃ d v hints body head args sl, rows unary = some d ∧ d.kind = .Definition v hints ∧
      ((over = false ∧ domain = none ∧ body = v) ∨
       (over = true ∧ ∃ dom, domain = some dom ∧ termCell t.scope v.val = some (.Lam dom body))) ∧
      term.Terms.spine t body = Result.ok (head, args) ∧
      small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = Result.ok sl ∧
      sl.val.length = 4 ∧ sl.val[3]? = some f := by
  unfold native.fix_functional at call
  simp only [env.Environment.impl.decls, bind_ok] at call
  obtain ⟨entry, found, call⟩ := bind_eq_ok call
  have row : rows unary = entry := Result.ok_injective ((table.map unary).symm.trans found)
  cases entry with
  | none => cases Result.ok_injective call
  | some d =>
    simp only [lift, bind_ok, alloc.sync.Arc.deref] at call
    cases kind : d.kind <;> simp only [kind] at call <;> try exact nomatch Result.ok_injective call
    rename_i v hints
    obtain ⟨route, routed, call⟩ := bind_eq_ok call
    have routed' : (∃ dp body, route = Sum.inl (dp, body) ∧
          ((over = false ∧ dp = none ∧ body = v) ∨
           (over = true ∧ ∃ dom, dp = some dom ∧ termCell t.scope v.val = some (.Lam dom body)))) ∨
        route = Sum.inr none := by
      cases over with
      | false =>
        cases Result.ok_injective routed
        exact .inl ⟨none, v, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      | true =>
        simp only [↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at routed
        obtain ⟨node, read, routed⟩ := bind_eq_ok routed
        cases node <;> dsimp only at routed <;> cases Result.ok_injective routed <;> try exact .inr rfl
        exact .inl ⟨_, _, rfl, .inr ⟨rfl, _, rfl, by simpa using view_node_spec hw.packed hw.extra read⟩⟩
    rcases routed' with ⟨dp, body, rfl, arm⟩ | rfl
    · obtain ⟨⟨head, args⟩, spine, call⟩ := bind_eq_ok call
      obtain ⟨sl, sliced, call⟩ := bind_eq_ok call
      simp only [sliced, bind_ok] at call
      split at call <;> try (solve | cases Result.ok_injective call)
      rename_i four
      obtain ⟨x, idx, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      have size : sl.val.length = 4 := by simpa using four
      exact ⟨d, v, hints, body, head, args, sl, row, kind, arm, spine, sliced, size,
        Leap.Refinement.Levels.slice_index_val idx⟩
    · cases Result.ok_injective call

private theorem fourth_spine_argument {t : term.Terms} {body f head : U32}
    {args : small_args.Arguments} {sl : Slice U32} {raw : RawTerm}
    (hw : TermStoreWF t.scope)
    (value : RawTermDenotes (termCell t.scope) body raw)
    (spine : term.Terms.spine t body = Result.ok (head, args))
    (sliced : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = Result.ok sl)
    (four : sl.val.length = 4) (last : sl.val[3]? = some f) :
    ∃ left right, raw = .app left right ∧ RawTermDenotes (termCell t.scope) f right := by
  obtain ⟨okArgs, headRead, all⟩ := terms_spine_spec hw.packed hw.extra value spine
  clear headRead
  rw [← args_deref okArgs sliced] at all
  have length := all.length_eq
  rw [four] at length
  cases raw <;> simp only [RawTerm.spine, List.length_append, List.length_cons, List.length_nil] at length
  all_goals try omega
  rename_i fn arg
  refine ⟨fn, arg, rfl, ?_⟩
  have offset : (RawTerm.spine fn).2.length = 3 := by omega
  obtain ⟨hi, atIdx⟩ := List.getElem?_eq_some_iff.mp last
  have rhsLen : 3 < ((RawTerm.spine fn).2 ++ [arg]).length := by simp [offset]
  have atArg := (List.forall₂_iff_get.mp all).2 3 hi rhsLen
  change RawTermDenotes _ sl.val[3] ((RawTerm.spine fn).2 ++ [arg])[3] at atArg
  rw [atIdx] at atArg
  simpa [List.getElem_append_right, offset] using atArg

/-- At the boolean-function parameter, the fourth argument is read under the row's lambda.
The bitwise verifier wraps that domain and argument together before applying them. -/
theorem fix_functional_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {unary f : U32} {over : Bool} {domain : Option U32}
    (hw : TermStoreWF t.scope) (envOK : EnvOK t ev ctx rows)
    (call : native.fix_functional t ev unary over = Result.ok (some (domain, f))) :
    ∃ d v hints left right, rows unary = some d ∧ d.kind = .Definition v hints ∧
      RawTermDenotes (termCell t.scope) f right ∧
      ((over = false ∧ domain = none ∧ RawTermDenotes (termCell t.scope) v (.app left right)) ∨
       (over = true ∧ ∃ dom rd, domain = some dom ∧ RawTermDenotes (termCell t.scope) dom rd ∧
          RawTermDenotes (termCell t.scope) v (.lam rd (.app left right)))) := by
  obtain ⟨d,v,hints,body,head,args,sl,row,kind,arm,spine,sliced,four,last⟩ :=
    fix_functional_row hw envOK.table call
  obtain ⟨rv, val, _⟩ := envOK.valueClosed unary d v hints row kind
  rcases arm with ⟨rfl,rfl,rfl⟩ | ⟨rfl, dom, rfl, lam⟩
  · obtain ⟨left, right, rfl, selected⟩ := fourth_spine_argument hw val spine sliced four last
    exact ⟨d,_,hints,left,right,row,kind,selected,.inl ⟨rfl,rfl,val⟩⟩
  · obtain ⟨rd, rb, rfl, hd, hb⟩ := raw_inv lam val
    obtain ⟨left, right, rfl, selected⟩ := fourth_spine_argument hw hb spine sliced four last
    exact ⟨d,v,hints,left,right,row,kind,selected,.inr ⟨rfl,dom,rd,rfl,hd,val⟩⟩

theorem bitwise_function_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {op bitwise f : U32}
    (hw : TermStoreWF t.scope) (envOK : EnvOK t ev ctx rows)
    (call : native.bitwise_function t ev op bitwise = Result.ok (some f)) :
    ∃ d v hints us rf, rows op = some d ∧ d.kind = .Definition v hints ∧
      RawTermDenotes (termCell t.scope) v (.app (.const bitwise us) rf) ∧
      RawTermDenotes (termCell t.scope) f rf := by
  obtain ⟨d,v,hints,head,empty,row,kind,app,named⟩ := bitwise_function_row hw envOK.table call
  obtain ⟨rv,val,_⟩ := envOK.valueClosed op d v hints row kind
  obtain ⟨rc,rf,rfl,hc,hf⟩ := raw_inv app val
  obtain ⟨p, hp, hkind, hpa, -⟩ := const_view_node hw.packed named
  have ⟨us, hcell⟩ : ∃ us, termCell t.scope head.val = some (.Const bitwise us) := by
    have ⟨nd, hnd⟩ : ∃ nd, termCell t.scope head.val = some nd := by
      cases hc <;> exact ⟨_, ‹_›⟩
    rw [termCell_eq, hp, Option.bind_some] at hnd
    simp only [packedTerm, hkind, hpa] at hnd
    cases hcl : constLevels t.scope p with
    | none => simp [hcl] at hnd
    | some ls =>
      cases hua : universeArgsOfList ls with
      | none => simp [hcl, hua] at hnd
      | some us =>
        exact ⟨us, by rw [termCell_eq, hp, Option.bind_some]; simp [packedTerm, hkind, hpa, hcl, hua]⟩
  have eq := raw_inv hcell hc
  change rc = .const bitwise (UniverseArgs.toList us) at eq
  subst rc
  exact ⟨d,v,hints,_,rf,row,kind,val,hf⟩

end Layered.Check
