import JS.Types.Import
import JS.Types.Check
import JS.Types.Safety

/-!
# Type safety of the sorting programs

The type checker accepts the program of `sort.ts`, which imports `insert` and `isSorted` from
`insert.ts`, and the program of `mergeSort.ts`, a module without imports, evaluated in the kernel.
So evaluating either program from the initial realm reaches no unmodelled case, and every module
whose evaluation does not throw binds its exports to functions of their declared types.
-/

namespace Sorting

open JS JS.Types

deriving instance DecidableEq for VarTy

import_typed_js "../sorting/sort.ts"
import_typed_js "../sorting/mergeSort.ts"

/-- The type of a sort: a function from number arrays to number arrays. -/
abbrev sortTy : Ty := .fn [] .unknown [.array .number false] none (.array .number false)

/-- The type of `isSorted`: a predicate on number arrays. -/
abbrev isSortedTy : Ty := .fn [] .unknown [.array .number false] none .boolean

/-- The type of `insert`. -/
abbrev insertTy : Ty := .fn [] .unknown [.number, .array .number false] none (.array .number false)

/-- The top-level declarations of the modules of `sort.ts`'s program: `sort.ts`, then `insert.ts`. -/
abbrev sortDecls : List (List (String × VarTy)) :=
  [[("sort", ⟨sortTy, false⟩)],
    [("isSorted", ⟨isSortedTy, false⟩),
      ("isSortedFrom", ⟨.fn [] .unknown [.number, .array .number false] none .boolean, false⟩),
      ("insert", ⟨insertTy, false⟩)]]

/-- The local export types of the modules of `sort.ts`'s program. -/
abbrev sortSigs : List (List (String × Ty)) :=
  [[("sort", sortTy)], [("isSorted", isSortedTy), ("insert", insertTy)]]

/-- The top-level declarations of `mergeSort.ts`. -/
abbrev mergeSortDecls : List (List (String × VarTy)) :=
  [[("mergeSort", ⟨sortTy, false⟩), ("isSorted", ⟨isSortedTy, false⟩),
    ("isSortedFrom", ⟨.fn [] .unknown [.number, .array .number false] none .boolean, false⟩),
    ("merge", ⟨.fn [] .unknown [.array .number false, .array .number false] none (.array .number false), false⟩)]]

/-- The local export types of `mergeSort.ts`. -/
abbrev mergeSortSigs : List (List (String × Ty)) := [[("mergeSort", sortTy)]]

private theorem typecheck_eq {tp : TypedProgram} {D : List (List (String × VarTy))}
    {sigs : List (List (String × Ty))} (h : (typecheck tp).toOption = some (D, sigs)) :
    typecheck tp = .ok (D, sigs) := by
  cases hc : typecheck tp <;> rw [hc] at h <;> cases h; rfl

/-- The program of `sort.ts`, irreducible so that elaboration does not evaluate its modules. -/
@[irreducible] def sortProgram : Program := sort.typedProgram.program

/-- The program of `mergeSort.ts`, irreducible so that elaboration does not evaluate its module. -/
@[irreducible] def mergeSortProgram : Program := mergeSort.typedProgram.program

theorem sort_hasProgram : HasProgram sortProgram sortDecls sortSigs := by
  unfold sortProgram; exact typecheck_sound (typecheck_eq (by decide +kernel))

theorem mergeSort_hasProgram : HasProgram mergeSortProgram mergeSortDecls mergeSortSigs := by
  unfold mergeSortProgram; exact typecheck_sound (typecheck_eq (by decide +kernel))

/-- Evaluating the program of `sort.ts` from the initial realm binds `sort`, and `isSorted` and
`insert` of `insert.ts`, to functions of their declared types, unless it throws or runs out of
fuel or a resource limit. -/
theorem sort_programSafety (k : Nat) :
    ProgramOutcome sortProgram sortSigs ((evalProgram k sortProgram).run initialState) :=
  programSafety _ _ _ sort_hasProgram k

/-- Evaluating the program of `mergeSort.ts` from the initial realm binds `mergeSort` to a
function of its declared type, unless it throws or runs out of fuel or a resource limit. -/
theorem mergeSort_programSafety (k : Nat) :
    ProgramOutcome mergeSortProgram mergeSortSigs ((evalProgram k mergeSortProgram).run initialState) :=
  programSafety _ _ _ mergeSort_hasProgram k

/-- Calling the export `e` of a sort type of a typed program's entry module, in the state the
program leaves when its evaluation does not throw, on arguments of the parameter types completes as
the type says. -/
theorem export_callSafety {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    {pm : ProgramModule} {sig : List (String × Ty)} {e : String} {k : Nat} {v : Value} {s : State}
    (hP : HasProgram p D sigs) (hpm : p.modules[0]? = some pm) (hsig : sigs[0]? = some sig)
    (he : (e, e) ∈ pm.module.exports) (hes : (e, sortTy) ∈ sig)
    (hk : (evalProgram k p).run initialState = (.ok v, s))
    (hev : (s.modules[0]?).bind (·.evaluationError) = none) :
    ∃ W r menv b f, StoreOK W s ∧ LibraryOK W s ∧ s.modules[0]? = some r ∧ r.environment = some menv ∧
      BindingAt s menv e menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) := by
  have h := typed_programSafety hP k
  rw [hk] at h
  obtain ⟨⟨W, hs, hl, h0, hex⟩, hfc⟩ := h
  have hst := h0 hev
  obtain ⟨r, hr, hrs⟩ := Option.map_eq_some_iff.mp hst
  have hre : r.evaluationError = none := by simpa [hr] using hev
  obtain ⟨menv, hmenv, hexs⟩ := hex 0 pm sig r hpm hsig hr hrs hre
  obtain ⟨b, f, hb, hv, hft⟩ := hexs e e sortTy he hes
  refine ⟨W, r, menv, b, f, hs, hl, hr, hmenv, hb, hv, fun k' args ha hav => ?_⟩
  have := fragment_callSafety W f sortTy hft [] .unknown [.array .number false] none (.array .number false) []
    rfl rfl (fun _ h => by cases h) W s k' .undefined args (WorldExtends.refl W) hs hl (hfc _ _ rfl)
    (by simp [ValueHasType]) trivial (by simpa using ha) hav
  simpa using this

/-- Calling `sort`, once the program of `sort.ts` has evaluated without throwing, on a number array
completes as its type says. -/
theorem sort_callSafety {k : Nat} {v : Value} {s : State}
    (hk : (evalProgram k sortProgram).run initialState = (.ok v, s))
    (hev : (s.modules[0]?).bind (·.evaluationError) = none) :
    ∃ W r menv b f, StoreOK W s ∧ LibraryOK W s ∧ s.modules[0]? = some r ∧ r.environment = some menv ∧
      BindingAt s menv "sort" menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) := by
  have h : (sortProgram.modules[0]?).map (·.module.exports) = some [("sort", "sort")] := by
    unfold sortProgram; decide +kernel
  obtain ⟨pm, hpm, hex⟩ := Option.map_eq_some_iff.mp h
  exact export_callSafety sort_hasProgram hpm rfl (by rw [hex]; simp) (by simp) hk hev

end Sorting
