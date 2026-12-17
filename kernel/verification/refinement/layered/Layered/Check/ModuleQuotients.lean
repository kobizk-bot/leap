import Layered.Check.QuotientCalls
import Layered.Session.ValidateKind
import Layered.Check.ModuleDeclarationReads

/-! # Quotient display names and the successful member exclusion check -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Leap.Refinement.Terms Leap.Refinement.Fixpoint Layered.Terms Layered.Session

namespace Layered.Check

private theorem NameTablesOK.key_unique {ev : env.Environment} (tables : NameTablesOK ev)
    {a b : U32} {key : env.NameKey}
    (one : arenaCell ev.name_keys a.val = some key)
    (two : arenaCell ev.name_keys b.val = some key) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, lookup, _⟩ := tables
  obtain ⟨x, ix, hx⟩ := lookup a.val key one
  obtain ⟨y, iy, hy⟩ := lookup b.val key two
  have same := Option.some.inj (Result.ok_injective (hx.symm.trans hy))
  exact UScalar.eq_of_val_eq (ix.symm.trans ((congrArg UScalar.val same).trans iy))

private theorem NameTablesOK.denotes_injective {ev : env.Environment} (tables : NameTablesOK ev)
    {a b : U32} {nameA nameB : Lean.Name}
    (one : NameKeyDenotes (arenaCell ev.name_keys) a nameA)
    (two : NameKeyDenotes (arenaCell ev.name_keys) b nameB)
    (same : nameA = nameB) : a = b := by
  induction one generalizing b nameB with
  | root atA =>
    cases two with
    | root atB => exact tables.key_unique atA atB
    | str _ _ _ | num _ _ => cases same
  | str atA textA _ ih =>
    cases two with
    | str atB textB prefixB =>
      obtain ⟨parent, rfl⟩ := Lean.Name.str.inj same
      rw [ih prefixB parent, strToUTF8_inj textA textB] at atA
      exact tables.key_unique atA atB
    | root _ | num _ _ => cases same
  | @num a p x pre atA _ ih =>
    cases two with
    | @num b p' y pre' atB prefixB =>
      obtain ⟨parent, number⟩ := Lean.Name.num.inj same
      have value : x = y := num_bigint.biguint.BigUint.ext_iff.mpr number
      rw [ih prefixB parent, value] at atA
      exact tables.key_unique atA atB
    | root _ | str _ _ _ => cases same

/-- The canonical text of a quotient primitive, at its display slot. -/
def quotientDisplayText : Metalean.Export.QuotKind → String
  | .type => "Quot"
  | .ctor => "Quot.mk"
  | .lift => "Quot.lift"
  | .ind => "Quot.ind"

theorem quotient_display_denotes {ev : env.Environment} (valid : NameTablesOK ev)
    (kind : Metalean.Export.QuotKind) {display : U32}
    (text : arenaCell ev.names display.val = some (toStr (quotientDisplayText kind))) :
    NameKeyDenotes (arenaCell ev.name_keys) display (quotName kind) := by
  have plain : plainNameB (quotName kind) = true := by cases kind <;> decide
  obtain ⟨plain, nonempty⟩ := plainName_of plain
  have bytes : bv (toStr (quotientDisplayText kind)) = joinBytes (quotName kind) := by
    have reserved : quotientDisplayText kind ∈ constReservedStrings := by cases kind <;> decide
    rw [bv, toStr_ascii (lit_fits _ (constReserved_short _ reserved)) (constReserved_ascii _ reserved)]
    cases kind <;> rfl
  exact display_denotes valid plain nonempty text bytes

theorem quotient_display_slot_unique {ev : env.Environment} (valid : NameTablesOK ev)
    (kind : Metalean.Export.QuotKind) {one two : U32}
    (first : arenaCell ev.names one.val = some (toStr (quotientDisplayText kind)))
    (second : arenaCell ev.names two.val = some (toStr (quotientDisplayText kind))) : one = two :=
  valid.denotes_injective (quotient_display_denotes valid kind first)
    (quotient_display_denotes valid kind second) rfl

/-- The successful member guard excludes every matching row in the actual bucket,
including rows the active view does not select. -/
theorem check_quotient_member_excludes {inp : parse.Input} {quot display : U32} {kind : Str}
    (call : parse.views.Input.check_quotient_member inp quot kind display = Result.ok (.Ok ())) :
    storage.packed.OwnerMap.owner inp.views.owners quot = Result.ok inp.views.current ∧
    ∀ key, (copyBucket inp display = Result.ok none ∧ key = display ∨
      ∃ copies, copyBucket inp display = Result.ok (some copies) ∧ key ∈ copies.val) →
      ¬ QuotientMemberAt inp quot kind key := by
  classical
  obtain ⟨owner, noneFound⟩ := check_quotient_member_ok call
  obtain ⟨candidates, selected, scan⟩ := quotient_member_slice noneFound
  have noneInSlice := (quotient_member_among_first scan).symm
  refine ⟨owner, ?_⟩
  intro key inBucket isMember
  have inSlice : key ∈ candidates.val := by
    rcases selected with ⟨noBucket, single⟩ | ⟨copies, found, many⟩
    · rcases inBucket with ⟨_, rfl⟩ | ⟨_, other, _⟩
      · simp [single]
      · rw [noBucket] at other
        cases Result.ok_injective other
    · rcases inBucket with ⟨other, _⟩ | ⟨bucket, selected, mem⟩
      · rw [found] at other
        cases Result.ok_injective other
      · rw [found] at selected
        cases Option.some.inj (Result.ok_injective selected)
        rwa [many]
  have absent := List.find?_eq_none.mp noneInSlice key inSlice
  exact absent (by simpa using isMember)

private theorem signature_into_decl_loop_fields (sig : declaration.Signature)
    (input : parse.Input) (unsafeFlag partialFlag : Bool) :
    ∀ iter result,
      declaration.Signature.into_decl_loop iter sig input unsafeFlag partialFlag = Result.ok result →
      match result with
      | .inl (.Err _) => True
      | .inl (.Ok _) => False
      | .inr fields => fields = (sig.name, sig.ty, unsafeFlag, partialFlag) := by
  partial_induct declaration.Signature.into_decl_loop
  intro rec ih iter result call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    dsimp! only at call
    obtain ⟨duplicate, _, call⟩ := bind_eq_ok call
    cases duplicate
    · simp only [Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨status, _, call⟩ := bind_eq_ok call
      cases status <;> cases Result.ok_injective call <;> trivial
    · simp only [↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      trivial
  | some _ =>
    dsimp! only at call
    obtain ⟨status, _, call⟩ := bind_eq_ok call
    cases status with
    | Err _ => cases Result.ok_injective call; trivial
    | Ok _ => exact ih rest result call

/-- A quotient's typed submission constructs exactly the unflagged row passed
to the primitive checker. -/
theorem typed_quotient_row {sig : declaration.Signature} {input : parse.Input}
    {kind : String} {row : env.Decl}
    (call : declaration.Signature.into_decl sig input (.Quot kind) false false = Result.ok (.Ok row)) :
    row = ⟨sig.name, sig.params, sig.ty, .Quot kind, false, false, none⟩ := by
  unfold declaration.Signature.into_decl at call
  obtain ⟨status, _, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok _ =>
    dsimp! only at call
    obtain ⟨iter, _, call⟩ := bind_eq_ok call
    obtain ⟨checked, loop, call⟩ := bind_eq_ok call
    have fields := signature_into_decl_loop_fields sig input false false iter checked loop
    cases checked with
    | inl status =>
      cases Result.ok_injective call
      exact fields.elim
    | inr checked =>
      change checked = _ at fields
      subst checked
      exact (core.result.Result.Ok.inj (Result.ok_injective call)).symm

/-- A successful new quotient submission checks this same unflagged row before
finishing the package. -/
theorem typed_quotient_admission_at {input output : parse.Input} {sig : declaration.Signature}
    {kind : declaration.QuotientKind}
    (fresh : declaration.identical.Input.identical_redeclaration input (.Quotient sig kind) =
      Result.ok (.Ok false))
    (call : declaration.Input.declare_inner input (.Quotient sig kind) = Result.ok (.Ok (), output)) :
    ∃ spelling text row status checked,
      declaration.QuotientKind.as_str kind = Result.ok spelling ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = Result.ok text ∧
      row = ⟨sig.name, sig.params, sig.ty, .Quot text, false, false, none⟩ ∧
      quotient.declare input row spelling = Result.ok (status, checked) ∧
      parse.Input.finish_package checked status = Result.ok (.Ok (), output) := by
  unfold declaration.Input.declare_inner at call
  rw [fresh] at call
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at call
  obtain ⟨spelling, spelled, call⟩ := bind_eq_ok call
  obtain ⟨text, copied, call⟩ := bind_eq_ok call
  obtain ⟨row, constructed, call⟩ := bind_eq_ok call
  cases row with
  | Err err => cases Result.ok_injective call
  | Ok row =>
    dsimp! only at call
    obtain ⟨⟨status, checked⟩, primitive, finished⟩ := bind_eq_ok call
    exact ⟨spelling, text, row, status, checked, spelled, copied, typed_quotient_row constructed,
      primitive, finished⟩

end Layered.Check
