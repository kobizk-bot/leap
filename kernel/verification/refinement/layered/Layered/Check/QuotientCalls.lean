import Layered.Check.KnownResolutions
import LeapRefinement.Models.Host
import LeapRefinement.Levels.Universe

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- An occupied inductive row supplies its first constructor to the visibility check. -/
theorem first_constructor_of_row {inp : parse.Input} {n ctor : U32} {d : env.Decl}
    {params indices ctors recursive reflexive nested all result index}
    (get : env.Environment.get inp.env n = Result.ok (.Ok d))
    (kind : d.kind = .Inductive params indices ctors recursive reflexive nested all result index)
    (first : ctors.val.head? = some ctor) :
    quotient.first_constructor inp n = Result.ok (some ctor) := by
  unfold quotient.first_constructor
  simp only [get, bind_ok, kind]
  cases values : ctors.val with
  | nil => simp [values] at first
  | cons x xs =>
    simp [values] at first
    subst x
    simp [alloc.vec.Vec.is_empty, values, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]

/-- The selected constructor is the head of the stored inductive row. -/
theorem row_of_first_constructor {inp : parse.Input} {n ctor : U32}
    (call : quotient.first_constructor inp n = Result.ok (some ctor)) :
    ∃ d params indices ctors recursive reflexive nested all result index,
      env.Environment.get inp.env n = Result.ok (.Ok d) ∧
      d.kind = .Inductive params indices ctors recursive reflexive nested all result index ∧
      ctors.val.head? = some ctor := by
  unfold quotient.first_constructor at call
  obtain ⟨row, get, call⟩ := bind_eq_ok call
  cases row with
  | Err err => cases Result.ok_injective call
  | Ok d =>
    cases kind : d.kind <;> simp only [kind] at call <;> try cases Result.ok_injective call
    rename_i params indices ctors recursive reflexive nested all result index
    refine ⟨d, params, indices, ctors, recursive, reflexive, nested, all, result, index, get, kind, ?_⟩
    cases values : ctors.val with
    | nil => simp [alloc.vec.Vec.is_empty, values] at call
    | cons x xs =>
      have first := first_constructor_of_row get kind (show ctors.val.head? = some x by simp [values])
      have eq := Result.ok_injective (first.symm.trans (by
        unfold quotient.first_constructor; simp only [get, bind_ok, kind]; exact call))
      simpa [values] using eq

noncomputable abbrev copyBucket (inp : parse.Input) (display : U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
    PairU32VecU32.Insts.Leap_kernelStoragePageRecord inp.views.copies display

/-- The selected slice preserves bucket order, including an empty bucket. -/
theorem quotient_member_slice {inp : parse.Input} {quot display : U32} {kind : Str} {out : Option U32}
    (call : parse.views.Input.quotient_member inp quot kind display = Result.ok out) :
    ∃ candidates : Slice U32,
      ((copyBucket inp display = Result.ok none ∧ candidates.val = [display]) ∨
       ∃ copies, copyBucket inp display = Result.ok (some copies) ∧ candidates.val = copies.val) ∧
      parse.views.Input.quotient_member_among inp candidates quot kind = Result.ok out := by
  unfold parse.views.Input.quotient_member at call
  obtain ⟨bucket, selected, call⟩ := bind_eq_ok call
  cases bucket with
  | none =>
    obtain ⟨slice, hs, call⟩ := bind_eq_ok call
    cases Result.ok_injective hs
    exact ⟨_, .inl ⟨selected, rfl⟩, call⟩
  | some copies =>
    obtain ⟨slice, hs, call⟩ := bind_eq_ok call
    cases Result.ok_injective hs
    exact ⟨_, .inr ⟨copies, selected, rfl⟩, call⟩

/-- Success requires the family's current owner and absence of an existing member. -/
theorem check_quotient_member_ok {inp : parse.Input} {quot display : U32} {kind : Str}
    (call : parse.views.Input.check_quotient_member inp quot kind display = Result.ok (.Ok ())) :
    storage.packed.OwnerMap.owner inp.views.owners quot = Result.ok inp.views.current ∧
    parse.views.Input.quotient_member inp quot kind display = Result.ok none := by
  unfold parse.views.Input.check_quotient_member at call
  obtain ⟨owner, found, call⟩ := bind_eq_ok call
  obtain ⟨other, test, call⟩ := bind_eq_ok call
  change (do let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 owner inp.views.current
             Result.ok (!b)) = Result.ok other at test
  rw [Leap.Refinement.Models.option_eq_u32_spec, bind_ok] at test
  cases Result.ok_injective test
  by_cases same : owner = inp.views.current
  · simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨member, hm, call⟩ := bind_eq_ok call
    cases member with
    | none => exact ⟨same ▸ found, hm⟩
    | some old =>
      obtain ⟨_, _, contra⟩ := bind_eq_ok call
      cases Result.ok_injective contra
  · simp only [decide_eq_false same, Bool.not_false, ↓reduceIte] at call
    obtain ⟨_, _, contra⟩ := bind_eq_ok call
    cases Result.ok_injective contra

noncomputable abbrev memberRow (inp : parse.Input) (candidate : U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
    PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord inp.env.decls candidate

def QuotientMemberAt (inp : parse.Input) (quot : U32) (kind : Str) (candidate : U32) : Prop :=
  ∃ (d : env.Decl) (k : String), memberRow inp candidate = Result.ok (some d) ∧ d.kind = .Quot k ∧
    alloc.string.String.Insts.CoreCmpPartialEqStr.eq k kind = Result.ok true ∧
    quotient.family inp d = Result.ok (some quot)

private theorem quotient_member_loop_first (inp : parse.Input) (quot : U32) (kind : Str)
    (xs : Slice U32) : ∀ i out,
    parse.views.Input.quotient_member_among_loop xs kind inp quot i = Result.ok out →
    out = (xs.val.drop i.val).find? (fun n => @decide (QuotientMemberAt inp quot kind n) (Classical.propDecidable _)) := by
  classical
  partial_induct parse.views.Input.quotient_member_among_loop
  intro f ih i out call
  dsimp only at call
  split at call
  · next bound =>
    simp only [env.Environment.impl.decls, bind_ok] at call
    obtain ⟨cand, indexed, call⟩ := bind_eq_ok call
    simp only [indexed, bind_ok] at call
    obtain ⟨row, found, call⟩ := bind_eq_ok call
    change memberRow inp cand = Result.ok row at found
    obtain ⟨choice, selected, call⟩ := bind_eq_ok call
    have hc : choice = (if QuotientMemberAt inp quot kind cand then Sum.inr (some cand) else Sum.inl ()) := by
      cases row with
      | none =>
        have miss : ¬ QuotientMemberAt inp quot kind cand := by simp [QuotientMemberAt, found]
        simpa [miss] using (Result.ok_injective selected).symm
      | some d =>
        simp only [alloc.sync.Arc.deref, lift, bind_ok] at selected
        obtain ⟨isKind, checked, selected⟩ := bind_eq_ok selected
        cases hk : d.kind with
        | Quot k =>
          simp only [hk] at checked
          obtain ⟨same, hs, checked⟩ := bind_eq_ok checked
          cases same <;> cases Result.ok_injective checked
          · have miss : ¬ QuotientMemberAt inp quot kind cand := by simp [QuotientMemberAt, found, hk, hs]
            simp [bind_ok] at selected
            simpa [miss] using selected.symm
          · simp only [↓reduceIte] at selected
            obtain ⟨branch, hb, selected⟩ := bind_eq_ok selected
            obtain ⟨family, hf, hb⟩ := bind_eq_ok hb
            simp only [Leap.Refinement.Models.option_eq_u32_spec, bind_ok] at hb
            by_cases yes : family = some quot
            · subst family
              have hit : QuotientMemberAt inp quot kind cand := ⟨_, _, found, hk, hs, hf⟩
              simp only [decide_true, ↓reduceIte, Result.ok.injEq] at hb
              subst branch
              simpa [hit] using (Result.ok_injective selected).symm
            · have miss : ¬ QuotientMemberAt inp quot kind cand := by simp [QuotientMemberAt, found, hk, hf, yes]
              simp only [decide_eq_false yes, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hb
              subst branch
              simpa [miss] using (Result.ok_injective selected).symm
        | _ =>
          simp only [hk] at checked
          cases Result.ok_injective checked
          have miss : ¬ QuotientMemberAt inp quot kind cand := by simp [QuotientMemberAt, found, hk]
          simp [bind_ok] at selected
          simpa [miss] using selected.symm
    obtain ⟨lt, eq⟩ := Leap.Refinement.Models.slice_index_val indexed
    rw [List.drop_eq_getElem_cons lt, ← eq]
    rw [hc] at call
    by_cases hit : QuotientMemberAt inp quot kind cand
    · simpa [hit] using (Result.ok_injective (by simpa only [hit, ↓reduceIte] using call)).symm
    · simp [hit, lift, bind_ok] at call ⊢
      have step := Leap.Refinement.Models.usize_wrapping_succ_val i lt xs.property
      simpa only [step] using ih _ _ call
  · next done =>
    have bound : xs.val.length ≤ i.val := Nat.le_of_not_gt done
    cases Result.ok_injective call
    simp [List.drop_eq_nil_of_le bound]

theorem quotient_member_among_first {inp : parse.Input} {quot : U32} {kind : Str}
    {xs : Slice U32} {out : Option U32}
    (call : parse.views.Input.quotient_member_among inp xs quot kind = Result.ok out) :
    out = xs.val.find? (fun n => @decide (QuotientMemberAt inp quot kind n) (Classical.propDecidable _)) := by
  simpa using quotient_member_loop_first inp quot kind xs 0#usize out call


private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

private theorem guardChoice {α : Type} {enabled : Bool} {test : Result Verdict}
    {inp : parse.Input} {x : α} {stage : Sum α (Verdict × parse.Input)}
    (call : (if enabled then do
          let r ← test
          match r with
          | .Ok _ => Result.ok (Sum.inl x)
          | .Err _ => Result.ok (Sum.inr (r, inp))
        else Result.ok (Sum.inl x)) = Result.ok stage) :
    (stage = .inl x ∧ (enabled = true → test = Result.ok (.Ok ()))) ∨
    ∃ err, stage = .inr (.Err err, inp) := by
  cases enabled with
  | false => cases Result.ok_injective call; exact .inl ⟨rfl, by simp⟩
  | true =>
    obtain ⟨r, checked, call⟩ := bind_eq_ok call
    cases r with
    | Err e => cases Result.ok_injective call; exact .inr ⟨e, rfl⟩
    | Ok _ => cases Result.ok_injective call; exact .inl ⟨rfl, fun _ => checked⟩

private theorem ctorChoice {ctor : Option U32} {inp : parse.Input} {stage : Sum Unit (Verdict × parse.Input)}
    (call : (match ctor with
        | none => Result.ok (Sum.inl ())
        | some c => do
          let r ← parse.views.Input.check_dependency_visibility inp c
          match r with
          | .Ok _ => Result.ok (Sum.inl ())
          | .Err _ => Result.ok (Sum.inr (r, inp))) = Result.ok stage) :
    (stage = .inl () ∧ (∀ c, ctor = some c → parse.views.Input.check_dependency_visibility inp c = Result.ok (.Ok ()))) ∨
    ∃ err, stage = .inr (.Err err, inp) := by
  cases ctor with
  | none => cases Result.ok_injective call; exact .inl ⟨rfl, by simp⟩
  | some c =>
    obtain ⟨r, checked, call⟩ := bind_eq_ok call
    cases r with
    | Err e => cases Result.ok_injective call; exact .inr ⟨e, rfl⟩
    | Ok _ => cases Result.ok_injective call; exact .inl ⟨rfl, by rintro _ ⟨⟩; exact checked⟩

/-- `quotient.declare` (`quotient.rs`) after its `Limits::declaring()` read, at the configuration `cfg` that read returned. -/
noncomputable def quotientDeclareAt
  (cfg : limits.Config) (input : parse.Input) (d : env.Decl) (kind : Str) :
  Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input)
  := do
  let r ← parse.Input.check_closed input d.name d.ty
  match r with
  | core.result.Result.Ok _ =>
    let r1 ← quotient.primitive_name kind
    match r1 with
    | core.result.Result.Ok val =>
      let b ← parse.Input.is_root input
      let (input1, display) ←
        if b
        then
          do
          let (display1, input2) ← parse.views.Input.display_name input d.name
          _root_.Aeneas.Std.Result.ok (input2, display1)
        else _root_.Aeneas.Std.Result.ok (input, d.name)
      let a ← env.Environment.impl.names input1.env
      let i ← lift (UScalar.cast .Usize display)
      let a1 ←
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
      let s ← lift (alloc.sync.Arc.as_ref a1)
      let b1 ←
        core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr s val
      if b1
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
            "invalid quotient name")
        _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input1)
      else
        let b2 ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "type")
        let (input2, quot) ←
          if b2
          then _root_.Aeneas.Std.Result.ok (input1, d.name)
          else
            do
            let (quot1, input3) ← quotient.prerequisite input1 (toStr "Quot")
            _root_.Aeneas.Std.Result.ok (input3, quot1)
        let (mk1, input3) ← quotient.prerequisite input2 (toStr "Quot.mk")
        let b3 ←
          core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr kind
            (toStr "type")
        let s1 ←
          if b3
          then
            do
            let r2 ← parse.views.Input.check_dependency_visibility input3 quot
            match r2 with
            | core.result.Result.Ok _ =>
              _root_.Aeneas.Std.Result.ok (Sum.inl input3)
            | core.result.Result.Err _ =>
              _root_.Aeneas.Std.Result.ok (Sum.inr (r2, input3))
          else _root_.Aeneas.Std.Result.ok (Sum.inl input3)
        match s1 with
        | Sum.inl input4 =>
          let b4 ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "lift")
          let b5 ←
            if b4
            then _root_.Aeneas.Std.Result.ok true
            else
              do
              let b6 ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "ind")
              if b6
              then _root_.Aeneas.Std.Result.ok true
              else _root_.Aeneas.Std.Result.ok false
          let s2 ←
            if b5
            then
              do
              let r2 ← parse.views.Input.check_dependency_visibility input4 mk1
              match r2 with
              | core.result.Result.Ok _ =>
                _root_.Aeneas.Std.Result.ok (Sum.inl ())
              | core.result.Result.Err _ =>
                _root_.Aeneas.Std.Result.ok (Sum.inr (r2, input4))
            else _root_.Aeneas.Std.Result.ok (Sum.inl ())
          match s2 with
          | Sum.inl _ =>
            let (eq, input5) ← quotient.prerequisite input4 (toStr "Eq")
            let r2 ← parse.views.Input.check_dependency_visibility input5 eq
            match r2 with
            | core.result.Result.Ok _ =>
              let o ← quotient.first_constructor input5 eq
              let s3 ←
                match o with
                | none => _root_.Aeneas.Std.Result.ok (Sum.inl ())
                | some ctor =>
                  do
                  let r3 ←
                    parse.views.Input.check_dependency_visibility input5 ctor
                  match r3 with
                  | core.result.Result.Ok _ =>
                    _root_.Aeneas.Std.Result.ok (Sum.inl ())
                  | core.result.Result.Err _ =>
                    _root_.Aeneas.Std.Result.ok (Sum.inr (r3, input5))
              match s3 with
              | Sum.inl _ =>
                let (r3, input6) ←
                  quotient.check_primitive cfg input5 d kind quot mk1
                    (some eq)
                match r3 with
                | core.result.Result.Ok _ =>
                  let b6 ←
                    core.cmp.impls.PartialEqShared.ne
                      Str.Insts.CoreCmpPartialEqStr kind (toStr "type")
                  let s4 ←
                    if b6
                    then
                      do
                      let b7 ← quotient.member_rule
                      if b7
                      then
                        let r4 ←
                          parse.views.Input.check_quotient_member input6 quot
                            kind display
                        match r4 with
                        | core.result.Result.Ok _ =>
                          _root_.Aeneas.Std.Result.ok (Sum.inl input6)
                        | core.result.Result.Err _ =>
                          _root_.Aeneas.Std.Result.ok (Sum.inr (r4, input6))
                      else _root_.Aeneas.Std.Result.ok (Sum.inl input6)
                    else _root_.Aeneas.Std.Result.ok (Sum.inl input6)
                  match s4 with
                  | Sum.inl input7 =>
                    let live ← parse.views.Input.live_context input7
                    let (r4, t) ← builtins.validate input7.t input7.env live d
                    match r4 with
                    | core.result.Result.Ok _ =>
                      parse.Input.insert_decl { input7 with t } d
                    | core.result.Result.Err _ =>
                      _root_.Aeneas.Std.Result.ok (r4, { input7 with t })
                  | Sum.inr p => _root_.Aeneas.Std.Result.ok p
                | core.result.Result.Err _ =>
                  _root_.Aeneas.Std.Result.ok (r3, input6)
              | Sum.inr p => _root_.Aeneas.Std.Result.ok p
            | core.result.Result.Err _ =>
              _root_.Aeneas.Std.Result.ok (r2, input5)
          | Sum.inr p => _root_.Aeneas.Std.Result.ok p
        | Sum.inr p => _root_.Aeneas.Std.Result.ok p
    | core.result.Result.Err e =>
      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input)
  | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r, input)

/-- `quotient.check_replayed` (`quotient.rs`) after its `Limits::declaring()` read, at the configuration `cfg` that read returned. -/
noncomputable def quotientReplayedAt
  (cfg : limits.Config) (input : parse.Input) (d : env.Decl) (display : Std.U32) :
  Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input)
  := do
  match d.kind with
  | env.Kind.Quot kind =>
    let kind1 ← alloc.string.String.Insts.CoreCloneClone.clone kind
    let a ← env.Environment.impl.names input.env
    let i ← lift (UScalar.cast .Usize display)
    let a1 ←
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
    let s ← lift (alloc.sync.Arc.as_ref a1)
    let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref kind1
    let r ← quotient.primitive_name s1
    match r with
    | core.result.Result.Ok val =>
      let b ←
        core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr s val
      if b
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
            "invalid kernel artifact quotient name")
        _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input)
      else
        let o ← quotient.family input d
        let r1 ←
          core.option.Option.ok_or o (toStr
            "kernel artifact quotient primitive names no single Quot")
        match r1 with
        | core.result.Result.Ok val1 =>
          let s2 ← alloc.string.String.as_str kind1
          let b1 ← Str.Insts.CoreCmpPartialEqStr.eq s2 (toStr "lift")
          let b2 ←
            if b1
            then _root_.Aeneas.Std.Result.ok true
            else
              do
              let b3 ← Str.Insts.CoreCmpPartialEqStr.eq s2 (toStr "ind")
              if b3
              then _root_.Aeneas.Std.Result.ok true
              else _root_.Aeneas.Std.Result.ok false
          let s3 : _root_.Sum _ ((core.result.Result Unit (error_ast.Error
            error.Diagnostic)) × _) ←
            if b2
            then
              do
              let (mk_display, e) ←
                env.Environment.name input.env (toStr "Quot.mk")
              let o1 ←
                parse.views.Input.quotient_member { input with env := e } val1
                  (toStr "ctor") mk_display
              let r2 ←
                core.option.Option.ok_or o1 (toStr
                  "kernel artifact quotient eliminator has no Quot.mk")
              match r2 with
              | core.result.Result.Ok val2 =>
                _root_.Aeneas.Std.Result.ok (Sum.inl (e, val2))
              | core.result.Result.Err e1 =>
                let e2 ←
                  error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
                    e1
                _root_.Aeneas.Std.Result.ok (Sum.inr (core.result.Result.Err
                  e2, { input with env := e }))
            else _root_.Aeneas.Std.Result.ok (Sum.inl (input.env, 0#u32))
          match s3 with
          | Sum.inl p =>
            let (e, mk1) := p
            let b3 ←
              alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq kind1
                (toStr "lift")
            let s4 : _root_.Sum (Option Std.U32) ((core.result.Result Unit
              (error_ast.Error error.Diagnostic)) × _) ←
              if b3
              then
                do
                let o1 ← quotient.single_inductive { input with env := e } d.ty
                let r2 ←
                  core.option.Option.ok_or o1 (toStr
                    "kernel artifact Quot.lift names no single Eq")
                match r2 with
                | core.result.Result.Ok val2 =>
                  _root_.Aeneas.Std.Result.ok (Sum.inl (some val2))
                | core.result.Result.Err e1 =>
                  let e2 ←
                    error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
                      e1
                  _root_.Aeneas.Std.Result.ok (Sum.inr (core.result.Result.Err
                    e2, { input with env := e }))
              else _root_.Aeneas.Std.Result.ok (Sum.inl none)
            match s4 with
            | Sum.inl eq =>
              let s5 ←
                alloc.string.String.Insts.CoreOpsDerefDerefStr.deref kind1
              let (r2, input1) ←
                quotient.check_primitive cfg { input with env := e } d s5
                  val1 mk1 eq
              match r2 with
              | core.result.Result.Ok _ =>
                let b4 ←
                  alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne kind1
                    (toStr "type")
                if b4
                then
                  let b5 ← quotient.member_rule
                  if b5
                  then
                    let s6 ←
                      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
                        kind1
                    let r3 ←
                      parse.views.Input.check_quotient_member input1 val1 s6
                        display
                    match r3 with
                    | core.result.Result.Ok _ =>
                      _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (),
                        input1)
                    | core.result.Result.Err _ =>
                      _root_.Aeneas.Std.Result.ok (r3, input1)
                  else
                    _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (),
                      input1)
                else
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (),
                    input1)
              | core.result.Result.Err _ =>
                _root_.Aeneas.Std.Result.ok (r2, input1)
            | Sum.inr p1 => _root_.Aeneas.Std.Result.ok p1
          | Sum.inr p => _root_.Aeneas.Std.Result.ok p
        | core.result.Result.Err e =>
          let e1 ←
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from» e
          _root_.Aeneas.Std.Result.ok (core.result.Result.Err e1, input)
    | core.result.Result.Err e =>
      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input)
  | _ => _root_.Aeneas.Std.Result.fail .panic

/-- `BlockReader::read_block`'s loop at the configuration `cfg` the `Limits::declaring()` read of the block's
quotient check returns. -/
noncomputable def readBlockLoop0At
  (cfg : limits.Config) (self : parse.artifact.decls.BlockReader) (i : Std.U32) (input : parse.Input)
  (reader : parse.artifact.wire.Reader) (group : parse.artifact.decls.Group)
  (size : Std.Usize) (start : Std.Usize)
  (declarations : alloc.vec.Vec env.Decl) (i1 : Std.Usize) :
  Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input × parse.artifact.wire.Reader)
  := do
  if i1 < size
  then
    let i2 ← lift (Std.Usize.wrapping_add start i1)
    let (r, reader1) ←
      parse.artifact.decls.BlockReader.declaration { self with block := i }
        input reader group i2
    match r with
    | core.result.Result.Ok val =>
      let declarations1 ← alloc.vec.Vec.push declarations val
      let i3 ← lift (Std.Usize.wrapping_add i1 1#usize)
      readBlockLoop0At cfg self i input reader1
        group size start declarations1 i3
    | core.result.Result.Err e =>
      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input, reader1)
  else
    let b ←
      parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq group
        parse.artifact.decls.Group.Partial
    let s : _root_.Sum _ ((core.result.Result Unit (error_ast.Error
      error.Diagnostic)) × _ × _) ←
      if b
      then
        do
        let b1 ← parse.views.Input.has_partial_axioms input
        if b1
        then
          let s1 := alloc.vec.Vec.deref declarations
          let i2 ← core.slice.Slice.iter s1
          let m ←
            core.iter.traits.iterator.Iterator.map.default
              (core.iter.traits.iterator.IteratorSliceIter env.Decl)
              parse.artifact.decls.BlockReader.read_block.closure.Insts.CoreOpsFunctionFnMutTupleShared2DeclU32
              i2 ()
          let names ←
            core.iter.traits.iterator.Iterator.collect.default
              (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter env.Decl)
              parse.artifact.decls.BlockReader.read_block.closure.Insts.CoreOpsFunctionFnMutTupleShared2DeclU32)
              (core.iter.traits.collect.FromIteratorVec Std.U32) m
          let ii ← alloc.vec.IntoIteratorVec.into_iter declarations
          let m1 ←
            core.iter.traits.iterator.Iterator.map.default
              (core.iter.traits.iterator.IteratorVecIntoIter env.Decl)
              parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32
              ii ()
          let definitions ←
            core.iter.traits.iterator.Iterator.collect.default
              (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorVecIntoIter env.Decl)
              parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32)
              (core.iter.traits.collect.FromIteratorVec (env.Decl × Std.U32))
              m1
          let (r, input1) ← parse.Input.mutual_definitions input definitions
          match r with
          | core.result.Result.Ok _ =>
            let ii1 ← alloc.vec.IntoIteratorVec.into_iter names
            let iter ←
              core.iter.traits.iterator.Iterator.enumerate.trait_default
                (core.iter.traits.iterator.IteratorVecIntoIter Std.U32) ii1
            let (input2, r1) ←
              parse.artifact.decls.BlockReader.read_block_loop0_loop0 self iter
                i input1 reader group size start i1
                parse.artifact.decls.Group.Partial
            _root_.Aeneas.Std.Result.ok (Sum.inr (core.result.Result.Ok (),
              input2, r1))
          | core.result.Result.Err _ =>
            _root_.Aeneas.Std.Result.ok (Sum.inr (r, input1, reader))
        else _root_.Aeneas.Std.Result.ok (Sum.inl ())
      else _root_.Aeneas.Std.Result.ok (Sum.inl ())
    match s with
    | Sum.inl _ =>
      let b1 ←
        parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq group
          parse.artifact.decls.Group.Inductive
      let s1 : _root_.Sum _ ((core.result.Result Unit (error_ast.Error
        error.Diagnostic)) × _ × _) ←
        if b1
        then
          do
          let d ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              env.Decl) declarations 0#usize
          let b2 ←
            match d.kind with
            | env.Kind.Inductive _ _ _ _ _ _ _ _ _ =>
              _root_.Aeneas.Std.Result.ok true
            | _ => _root_.Aeneas.Std.Result.ok false
          if b2
          then
            let s2 := alloc.vec.Vec.deref declarations
            let r ← parse.artifact.decls.validate_inductive_links input s2
            match r with
            | core.result.Result.Ok _ =>
              _root_.Aeneas.Std.Result.ok (Sum.inl ())
            | core.result.Result.Err _ =>
              _root_.Aeneas.Std.Result.ok (Sum.inr (r, input, reader))
          else
            let e ←
              core.convert.IntoFrom.into
                error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr
                "kernel artifact inductive block does not start with a former")
            _root_.Aeneas.Std.Result.ok (Sum.inr (core.result.Result.Err e,
              input, reader))
        else _root_.Aeneas.Std.Result.ok (Sum.inl ())
      match s1 with
      | Sum.inl _ =>
        let b2 ←
          parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq group
            parse.artifact.decls.Group.BootstrapInductive
        let s2 : _root_.Sum _ ((core.result.Result Unit (error_ast.Error
          error.Diagnostic)) × _ × _) ←
          if b2
          then
            do
            let d ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                env.Decl) declarations 0#usize
            let o ←
              core.option.Option.as_deref (core.ops.deref.DerefArc
                env.Identity) d.identity
            let b3 ←
              match o with
              | none => _root_.Aeneas.Std.Result.ok false
              | some i2 =>
                match i2 with
                | env.Identity.Inductive _ _ _ _ _ _ _ _ =>
                  _root_.Aeneas.Std.Result.ok true
                | _ => _root_.Aeneas.Std.Result.ok false
            if b3
            then _root_.Aeneas.Std.Result.ok (Sum.inl ())
            else
              let e ←
                core.convert.IntoFrom.into
                  error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr
                  "kernel bootstrap inductive block does not start with a former")
              _root_.Aeneas.Std.Result.ok (Sum.inr (core.result.Result.Err e,
                input, reader))
          else _root_.Aeneas.Std.Result.ok (Sum.inl ())
        match s2 with
        | Sum.inl _ =>
          let b3 ←
            parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq group
              parse.artifact.decls.Group.Single
          let s3 : _root_.Sum (parse.artifact.decls.Directory × parse.Input)
            ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
            parse.Input × parse.artifact.wire.Reader) ←
            if b3
            then
              do
              let d ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  env.Decl) declarations 0#usize
              let b4 ←
                match d.kind with
                | env.Kind.Quot _ => _root_.Aeneas.Std.Result.ok true
                | _ => _root_.Aeneas.Std.Result.ok false
              let s4 ←
                if b4
                then
                  do
                  let d1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      env.Decl) declarations 0#usize
                  let i2 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U32) self.directory.display start
                  let (r, input1) ← quotientReplayedAt cfg input d1 i2
                  match r with
                  | core.result.Result.Ok _ =>
                    _root_.Aeneas.Std.Result.ok (Sum.inl (self.directory,
                      input1))
                  | core.result.Result.Err _ =>
                    _root_.Aeneas.Std.Result.ok (Sum.inr (r, input1, reader))
                else
                  _root_.Aeneas.Std.Result.ok (Sum.inl (self.directory, input))
              match s4 with
              | Sum.inl _ => _root_.Aeneas.Std.Result.ok s4
              | Sum.inr _ => _root_.Aeneas.Std.Result.ok s4
            else _root_.Aeneas.Std.Result.ok (Sum.inl (self.directory, input))
          match s3 with
          | Sum.inl p =>
            let (d, input1) := p
            let b4 ←
              match group with
              | parse.artifact.decls.Group.Inductive =>
                _root_.Aeneas.Std.Result.ok true
              | parse.artifact.decls.Group.BootstrapInductive =>
                _root_.Aeneas.Std.Result.ok true
              | _ => _root_.Aeneas.Std.Result.ok false
            let size1 ←
              if b4
              then _root_.Aeneas.Std.Result.ok 1#usize
              else _root_.Aeneas.Std.Result.ok size
            let o ← lift (Usize.checked_add input1.count size1)
            let r ←
              core.option.Option.ok_or o (toStr
                "kernel artifact declaration count overflow")
            match r with
            | core.result.Result.Ok val =>
              let (s4, deref_mut_back) ←
                lift (alloc.vec.Vec.deref_mut declarations)
              let s5 ← lift (core.slice.Slice.reverse s4)
              let declarations1 := deref_mut_back s5
              let s6 : _root_.Sum (parse.Input × parse.artifact.wire.Reader)
                ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
                parse.Input × parse.artifact.wire.Reader) ←
                parse.artifact.decls.BlockReader.read_block_loop0_loop1 d
                  declarations1 { input1 with count := val } reader start
                  0#usize
              match s6 with
              | Sum.inl p1 =>
                let (input2, r1) := p1
                _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (), input2,
                  r1)
              | Sum.inr t => _root_.Aeneas.Std.Result.ok t
            | core.result.Result.Err e =>
              let e1 ←
                error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
                  e
              _root_.Aeneas.Std.Result.ok (core.result.Result.Err e1, input1,
                reader)
          | Sum.inr t => _root_.Aeneas.Std.Result.ok t
        | Sum.inr t => _root_.Aeneas.Std.Result.ok t
      | Sum.inr t => _root_.Aeneas.Std.Result.ok t
    | Sum.inr t => _root_.Aeneas.Std.Result.ok t
partial_fixpoint monotonicity by kernel_monotonicity

/-- `BlockReader::read_block` at the configuration `cfg` of its quotient check's read. -/
noncomputable def readBlockAt
  (cfg : limits.Config) (self : parse.artifact.decls.BlockReader) (input : parse.Input)
  (reader : parse.artifact.wire.Reader) (group : parse.artifact.decls.Group)
  (size : Std.Usize) (start : Std.Usize) :
  Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input × parse.artifact.wire.Reader)
  := do
  readBlockLoop0At cfg self self.block input
    reader group size start (alloc.vec.Vec.new env.Decl) 0#usize

/-- `read_blocks`'s loop, the quotient check of block `block` at the configuration `cfgAt block`. -/
noncomputable def readBlocksLoopAt
  (cfgAt : Std.Usize → limits.Config) (imported : Slice parse.artifact.InstalledRows)
  (needs : Slice parse.artifact.arena.Needs) (input : parse.Input)
  (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
  (directory : parse.artifact.decls.Directory) (index : Std.Usize)
  (block : Std.Usize) :
  Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input × parse.artifact.wire.Reader)
  := do
  let i := alloc.vec.Vec.len directory.groups
  if block < i
  then
    let group ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        parse.artifact.decls.Group) directory.groups block
    let size ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        directory.sizes block
    let i1 ← lift (Std.Usize.wrapping_add block 1#usize)
    let r ← parse.artifact.wire.index32 i1
    match r with
    | core.result.Result.Ok val =>
      let (r1, input1, reader1) ←
        readBlockAt (cfgAt block)
          { imported, rows, needs, directory, block := val } input reader group
          size index
      match r1 with
      | core.result.Result.Ok _ =>
        let index1 ← lift (Std.Usize.wrapping_add index size)
        let block1 ← lift (Std.Usize.wrapping_add block 1#usize)
        readBlocksLoopAt cfgAt imported needs input1 reader1
          rows directory index1 block1
      | core.result.Result.Err _ =>
        _root_.Aeneas.Std.Result.ok (r1, input1, reader1)
    | core.result.Result.Err e =>
      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input, reader)
  else _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (), input, reader)
partial_fixpoint monotonicity by kernel_monotonicity

/-- `read_blocks` with the configurations `cfgAt` of its blocks' quotient checks. -/
noncomputable def readBlocksAt
  (cfgAt : Std.Usize → limits.Config) (input : parse.Input) (reader : parse.artifact.wire.Reader)
  (imported : Slice parse.artifact.InstalledRows)
  (rows : parse.artifact.arena.Rows)
  (directory : parse.artifact.decls.Directory)
  (needs : Slice parse.artifact.arena.Needs) :
  Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input × parse.artifact.wire.Reader)
  := do
  readBlocksLoopAt cfgAt imported needs input reader rows
    directory 0#usize 0#usize

/-- `artifact::replay` with the configurations `cfgAt` of the quotient checks of its blocks. -/
noncomputable def replayAt
  (cfgAt : Std.Usize → limits.Config) (input : parse.Input) (reader : parse.artifact.wire.Reader)
  (module : parse.artifact.Module)
  (provenance : parse.artifact.manifest.Provenance) :
  Result ((core.result.Result (parse.artifact.arena.Rows × (alloc.vec.Vec
    ((Array Std.U8 32#usize) × Std.U32))) (error_ast.Error error.Diagnostic)) ×
    parse.Input)
  := do
  let (r, reader1) ←
    parse.artifact.manifest.read_references reader input module
  match r with
  | core.result.Result.Ok val =>
    let i := alloc.vec.Vec.len val
    let imported := alloc.vec.Vec.with_capacity parse.artifact.InstalledRows i
    let imported1 ← parse.artifact.replay_loop val imported 0#usize
    let rows ← parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default
    let s := alloc.vec.Vec.deref imported1
    let (r1, input1, reader2, rows1) ←
      parse.artifact.arena.read_tables input reader1 s rows
    match r1 with
    | core.result.Result.Ok _ =>
      let s1 := alloc.vec.Vec.deref imported1
      let (r2, input2, reader3, rows2) ←
        parse.artifact.decls.read_directory input1 reader2 s1 rows1 provenance
      match r2 with
      | core.result.Result.Ok val1 =>
        let s2 := alloc.vec.Vec.deref imported1
        let s3 := alloc.vec.Vec.deref val1.blocks
        let s4 := alloc.vec.Vec.deref val1.arities
        let (r3, input3, reader4, rows3) ←
          parse.artifact.arena.read_terms input2 reader3 s2 rows2 s3 s4
        match r3 with
        | core.result.Result.Ok val2 =>
          let (needs, literals) := val2
          let s5 := alloc.vec.Vec.deref imported1
          let s6 := alloc.vec.Vec.deref needs
          let (r4, input4, reader5) ←
            readBlocksAt cfgAt input3 reader4 s5 rows3 val1 s6
          match r4 with
          | core.result.Result.Ok _ =>
            let r5 ← parse.artifact.wire.Reader.end reader5
            match r5 with
            | core.result.Result.Ok _ =>
              if literals.string
              then
                let s7 ← lift (Array.to_slice term.STRING_LITERAL_NAMES)
                let r6 ← parse.Input.literal_dependencies input4 s7
                match r6 with
                | core.result.Result.Ok _ =>
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (rows3,
                    val1.addresses), input4)
                | core.result.Result.Err e =>
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                    input4)
              else
                if literals.nat
                then
                  let s7 ← lift (Array.to_slice term.NAT_LITERAL_NAMES)
                  let r6 ← parse.Input.literal_dependencies input4 s7
                  match r6 with
                  | core.result.Result.Ok _ =>
                    _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (rows3,
                      val1.addresses), input4)
                  | core.result.Result.Err e =>
                    _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                      input4)
                else
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (rows3,
                    val1.addresses), input4)
            | core.result.Result.Err e =>
              _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input4)
          | core.result.Result.Err e =>
            _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input4)
        | core.result.Result.Err e =>
          _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input3)
      | core.result.Result.Err e =>
        _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input2)
    | core.result.Result.Err e =>
      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input1)
  | core.result.Result.Err e =>
    _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input)

/-- Successful declaration preserves the actual arguments, environments and returned terms of each admission check. -/
theorem quotient_declare_calls {cfg : limits.Config} {inp out : parse.Input} {d : env.Decl} {kind : Str}
    (call : quotientDeclareAt cfg inp d kind = Result.ok (.Ok (), out)) :
    ∃ spelling display first quot selected mk atMk eq atEq ctor checked t,
    parse.Input.check_closed inp d.name d.ty = Result.ok (.Ok ()) ∧
    quotient.primitive_name kind = Result.ok (.Ok spelling) ∧
    ((inp.root = false ∧ first = inp ∧ display = d.name) ∨
      (inp.root = true ∧ parse.views.Input.display_name inp d.name = Result.ok (display, first))) ∧
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord first.env.names
        (UScalar.cast .Usize display) = Result.ok spelling ∧
    ((kind = toStr "type" ∧ quot = d.name ∧ selected = first) ∨
     (kind ≠ toStr "type" ∧ quotient.prerequisite first (toStr "Quot") = Result.ok (quot, selected))) ∧
    quotient.prerequisite selected (toStr "Quot.mk") = Result.ok (mk, atMk) ∧
    (kind ≠ toStr "type" → parse.views.Input.check_dependency_visibility atMk quot = Result.ok (.Ok ())) ∧
    ((kind = toStr "lift" ∨ kind = toStr "ind") → parse.views.Input.check_dependency_visibility atMk mk = Result.ok (.Ok ())) ∧
    quotient.prerequisite atMk (toStr "Eq") = Result.ok (eq, atEq) ∧
    parse.views.Input.check_dependency_visibility atEq eq = Result.ok (.Ok ()) ∧
    quotient.first_constructor atEq eq = Result.ok ctor ∧
    (∀ c, ctor = some c → parse.views.Input.check_dependency_visibility atEq c = Result.ok (.Ok ())) ∧
    quotient.check_primitive cfg atEq d kind quot mk (some eq) = Result.ok (.Ok (), checked) ∧
    (kind ≠ toStr "type" → parse.views.Input.check_quotient_member checked quot kind display = Result.ok (.Ok ())) ∧
    builtins.validate checked.t checked.env (liveContext checked.views.current_opaque) d = Result.ok (.Ok (), t) ∧
    parse.Input.insert_decl_arc {checked with t} d = Result.ok (.Ok (), out) := by
  unfold quotientDeclareAt at call
  obtain ⟨r, closed, call⟩ := bind_eq_ok call
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
  obtain ⟨r, primitiveName, call⟩ := bind_eq_ok call
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok spelling =>
  simp only [parse.Input.is_root, bind_ok] at call
  obtain ⟨⟨first, display⟩, shown, call⟩ := bind_eq_ok call
  have route : (inp.root = false ∧ first = inp ∧ display = d.name) ∨
      (inp.root = true ∧ parse.views.Input.display_name inp d.name = Result.ok (display, first)) := by
    cases hr : inp.root with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at shown
      cases Result.ok_injective shown
      exact .inl ⟨rfl, rfl, rfl⟩
    | true =>
      simp only [hr, ↓reduceIte] at shown
      obtain ⟨⟨_, _⟩, chose, shown⟩ := bind_eq_ok shown
      cases Result.ok_injective shown
      exact .inr ⟨rfl, chose⟩
  simp only [env.Environment.impl.names, bind_ok, lift, alloc.sync.Arc.as_ref] at call
  obtain ⟨nm, named, call⟩ := bind_eq_ok call
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok, bind_ok] at call
  split at call
  · obtain ⟨_, _, contra⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective contra)).1
  · next valid =>
    have same : nm = spelling := by simpa using valid
    subst nm
    obtain ⟨⟨selected, quot⟩, choose, call⟩ := bind_eq_ok call
    have family : (kind = toStr "type" ∧ quot = d.name ∧ selected = first) ∨
        (kind ≠ toStr "type" ∧ quotient.prerequisite first (toStr "Quot") = Result.ok (quot, selected)) := by
      by_cases ty : kind = toStr "type"
      · simp [ty] at choose
        exact .inl ⟨ty, choose.2.symm, choose.1.symm⟩
      · simp [ty] at choose
        obtain ⟨⟨_, _⟩, take, choose⟩ := bind_eq_ok choose
        cases Result.ok_injective choose
        exact .inr ⟨ty, take⟩
    obtain ⟨⟨mk, atMk⟩, nameMk, call⟩ := bind_eq_ok call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    rcases guardChoice (x := atMk) (inp := atMk)
      (enabled := decide (¬decide (kind = toStr "type") = true))
      (test := parse.views.Input.check_dependency_visibility atMk quot) gate with ⟨rfl, qvis⟩ | ⟨_, rfl⟩
    case inr => cases (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨elim, kelim, call⟩ := bind_eq_ok call
    have eflags : (kind = toStr "lift" ∨ kind = toStr "ind") → elim = true := by
      rintro (rfl | rfl)
      · simpa using kelim.symm
      · by_cases eq : toStr "ind" = toStr "lift" <;> simpa [eq] using kelim.symm
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    rcases guardChoice (x := ()) (inp := atMk) (enabled := elim)
      (test := parse.views.Input.check_dependency_visibility atMk mk) gate with ⟨rfl, mvis⟩ | ⟨_, rfl⟩
    case inr => cases (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨⟨eq, atEq⟩, nameEq, call⟩ := bind_eq_ok call
    obtain ⟨rv, eqvis, call⟩ := bind_eq_ok call
    cases rv with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
    | Ok _ =>
    obtain ⟨ctor, ctorEq, call⟩ := bind_eq_ok call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    rcases ctorChoice (ctor := ctor) (inp := atEq) gate with ⟨rfl, cvis⟩ | ⟨_, rfl⟩
    case inr => cases (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨⟨rv, checked⟩, primitive, call⟩ := bind_eq_ok call
    cases rv with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
    | Ok _ =>
    simp only [quotient.member_rule, bind_ok, ↓reduceIte] at call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    rcases guardChoice (x := checked) (inp := checked)
      (enabled := decide (¬decide (kind = toStr "type") = true))
      (test := parse.views.Input.check_quotient_member checked quot kind display) gate with ⟨rfl, member⟩ | ⟨_, rfl⟩
    case inr => cases (Prod.mk.inj (Result.ok_injective call)).1
    simp only [input_live_context, bind_ok] at call
    obtain ⟨⟨rv, t⟩, validate, call⟩ := bind_eq_ok call
    cases rv with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective call)).1
    | Ok _ =>
    obtain ⟨d', hd', call⟩ := bind_eq_ok call
    cases Result.ok_injective hd'
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, closed, primitiveName, route, named, family, nameMk,
      fun ne => qvis (by simp [ne]), fun el => mvis (eflags el), nameEq, eqvis, ctorEq,
      cvis, primitive, fun ne => member (by simp [ne]), validate, call⟩


-- The primitive checker inlines the guards for the family, constructor and equality rows.
theorem check_primitive_first_constructor {cfg : limits.Config} {inp out : parse.Input} {d : env.Decl} {kind : Str}
    {quot mk eq : U32}
    (run : quotient.check_primitive cfg inp d kind quot mk (some eq) = Result.ok (.Ok (), out)) :
    ∃ ctor, quotient.first_constructor inp eq = Result.ok (some ctor) := by
  unfold quotient.check_primitive at run
  obtain ⟨b, liftFlag, run⟩ := bind_eq_ok run
  simp only [liftFlag, bind_ok] at run
  obtain ⟨count, _, run⟩ := bind_eq_ok run
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run; cases (Prod.mk.inj (Result.ok_injective run)).1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨first, guardQ, run⟩ := bind_eq_ok run
    cases first with
    | inr pair =>
      cases Result.ok_injective run
      split at guardQ
      · obtain ⟨rv, _, guardQ⟩ := bind_eq_ok guardQ
        cases rv with
        | Err _ => cases Result.ok_injective guardQ
        | Ok _ =>
          obtain ⟨⟨row, good⟩, _, guardQ⟩ := bind_eq_ok guardQ
          change (if good then (if row.unsafe_ then _ else (if row.«partial» then _ else _)) else _) = _ at guardQ
          cases good <;> cases safe : row.unsafe_ <;> cases total : row.«partial» <;>
            simp only [safe, total, Bool.false_eq_true, ↓reduceIte] at guardQ
          all_goals first
            | exact nomatch Result.ok_injective guardQ
            | obtain ⟨_, _, refuted⟩ := bind_eq_ok guardQ; cases Result.ok_injective refuted
      · cases Result.ok_injective guardQ
    | inl _ =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨second, guardMk, run⟩ := bind_eq_ok run
    cases second with
    | inr pair =>
      cases Result.ok_injective run
      split at guardMk
      · obtain ⟨rv, _, guardMk⟩ := bind_eq_ok guardMk
        cases rv with
        | Err _ => cases Result.ok_injective guardMk
        | Ok _ =>
          obtain ⟨⟨row, good⟩, _, guardMk⟩ := bind_eq_ok guardMk
          change (if good then (if row.unsafe_ then _ else (if row.«partial» then _ else _)) else _) = _ at guardMk
          cases good <;> cases safe : row.unsafe_ <;> cases total : row.«partial» <;>
            simp only [safe, total, Bool.false_eq_true, ↓reduceIte] at guardMk
          all_goals first
            | exact nomatch Result.ok_injective guardMk
            | obtain ⟨_, _, refuted⟩ := bind_eq_ok guardMk; cases Result.ok_injective refuted
      · cases Result.ok_injective guardMk
    | inl _ =>
    obtain ⟨third, guardEq, run⟩ := bind_eq_ok run
    have noErr (err : error_ast.Error error.Diagnostic) (state : parse.Input) :
        third ≠ .inr (.Err err, state) := by
      intro contradiction
      rw [contradiction] at run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨rv, eqRow, guardEq⟩ := bind_eq_ok guardEq
    cases rv with
    | Err _ => exact False.elim (noErr _ _ (Result.ok_injective guardEq).symm)
    | Ok row =>
      cases hk : row.kind <;> simp only [hk] at guardEq
      all_goals try (obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq; exact False.elim (noErr _ _ (Result.ok_injective guardEq).symm))
      rename_i np ni ctors recursive reflexive nested all result index
      split at guardEq
      case h_2 => obtain ⟨_, _, h⟩ := bind_eq_ok guardEq; exact False.elim (noErr _ _ (Result.ok_injective h).symm)
      split at guardEq
      case h_2 => obtain ⟨_, _, h⟩ := bind_eq_ok guardEq; exact False.elim (noErr _ _ (Result.ok_injective h).symm)
      obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
      obtain ⟨wrongBlock, _, guardEq⟩ := bind_eq_ok guardEq
      by_cases wrong : wrongBlock = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at guardEq
        obtain ⟨_, _, h⟩ := bind_eq_ok guardEq
        exact False.elim (noErr _ _ (Result.ok_injective h).symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at guardEq
      by_cases wrong : (nested != 0#usize) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at guardEq
        obtain ⟨_, _, h⟩ := bind_eq_ok guardEq
        exact False.elim (noErr _ _ (Result.ok_injective h).symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at guardEq
      by_cases wrong : (alloc.vec.Vec.len row.params != 1#usize) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at guardEq
        obtain ⟨_, _, h⟩ := bind_eq_ok guardEq
        exact False.elim (noErr _ _ (Result.ok_injective h).symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at guardEq
      by_cases wrong : (alloc.vec.Vec.len ctors != 1#usize) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at guardEq
        obtain ⟨_, _, h⟩ := bind_eq_ok guardEq
        exact False.elim (noErr _ _ (Result.ok_injective h).symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at guardEq
      have len : ctors.val.length = 1 := by simpa using wrong
      obtain ⟨ctor, singleton⟩ := List.length_eq_one_iff.mp len
      exact ⟨ctor, first_constructor_of_row eqRow hk (by simp [singleton])⟩


theorem quotient_prerequisite_nonroot {inp inp' : parse.Input} {text : Str} {n : U32}
    (hroot : inp.root = false) (h : quotient.prerequisite inp text = Result.ok (n, inp')) :
    ∃ e', env.Environment.name inp.env text = Result.ok (n, e') ∧ inp' = { inp with env := e' } := by
  unfold quotient.prerequisite at h
  obtain ⟨⟨n0, e'⟩, hnm, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold parse.Input.is_root at hb
  rw [hroot] at hb
  cases Result.ok_injective hb
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨e', hnm, rfl⟩

/-- For a session input, each executed lookup threads its returned name table. The last visibility
test is forced by the one-constructor check on Eq in the successful primitive admission. -/
theorem quotient_declare_nonroot_calls {cfg : limits.Config} {inp out : parse.Input} {d : env.Decl} {kind : Str}
    (root : inp.root = false) (call : quotientDeclareAt cfg inp d kind = Result.ok (.Ok (), out)) :
    ∃ spelling quot mk eq ctor eA eB eC checked t,
    parse.Input.check_closed inp d.name d.ty = Result.ok (.Ok ()) ∧
    quotient.primitive_name kind = Result.ok (.Ok spelling) ∧
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names
        (UScalar.cast .Usize d.name) = Result.ok spelling ∧
    ((kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env) ∨
     (kind ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
    env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
    env.Environment.name eB (toStr "Eq") = Result.ok (eq, eC) ∧
    (kind ≠ toStr "type" → parse.views.Input.check_dependency_visibility {inp with env := eB} quot = Result.ok (.Ok ())) ∧
    ((kind = toStr "lift" ∨ kind = toStr "ind") →
      parse.views.Input.check_dependency_visibility {inp with env := eB} mk = Result.ok (.Ok ())) ∧
    parse.views.Input.check_dependency_visibility {inp with env := eC} eq = Result.ok (.Ok ()) ∧
    quotient.first_constructor {inp with env := eC} eq = Result.ok (some ctor) ∧
    parse.views.Input.check_dependency_visibility {inp with env := eC} ctor = Result.ok (.Ok ()) ∧
    quotient.check_primitive cfg {inp with env := eC} d kind quot mk (some eq) = Result.ok (.Ok (), checked) ∧
    (kind ≠ toStr "type" → storage.packed.OwnerMap.owner checked.views.owners quot = Result.ok checked.views.current ∧
      parse.views.Input.quotient_member checked quot kind d.name = Result.ok none) ∧
    builtins.validate checked.t checked.env (liveContext checked.views.current_opaque) d = Result.ok (.Ok (), t) ∧
    parse.Input.insert_decl_arc {checked with t} d = Result.ok (.Ok (), out) := by
  obtain ⟨spelling, display, first, quot, selected, mk, atMk, eq, atEq, oc, checked, t,
    closed, primName, route, named, family, nameMk, qvis, mvis, nameEq, eqvis, firstCtor,
    cvis, primitive, member, validate, inserted⟩ := quotient_declare_calls call
  rcases route with ⟨_, sameFirst, sameDisplay⟩ | ⟨live, _⟩
  case inr => simp [root] at live
  subst first display
  have pick : ∃ eA, selected = {inp with env := eA} ∧
      ((kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env) ∨
       (kind ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) := by
    rcases family with ⟨ty, key, rfl⟩ | ⟨other, get⟩
    · exact ⟨_, rfl, .inl ⟨ty, key, rfl⟩⟩
    · obtain ⟨eA, found, rfl⟩ := quotient_prerequisite_nonroot root get
      exact ⟨_, rfl, .inr ⟨other, found⟩⟩
  obtain ⟨eA, rfl, pick⟩ := pick
  obtain ⟨eB, foundMk, rfl⟩ := quotient_prerequisite_nonroot (inp := {inp with env := eA}) root nameMk
  obtain ⟨eC, foundEq, rfl⟩ := quotient_prerequisite_nonroot (inp := {inp with env := eB}) root nameEq
  obtain ⟨ctor, actual⟩ := check_primitive_first_constructor primitive
  exact ⟨_, _, _, _, _, _, _, _, _, _, closed, primName, named, pick, foundMk, foundEq,
    qvis, mvis, eqvis, actual, cvis _ (Result.ok_injective (firstCtor.symm.trans actual)),
    primitive, fun hk => check_quotient_member_ok (member hk), validate, inserted⟩


unseal Result in
private theorem failed_replay {α : Type} {v : α} (h : Result.fail .panic = Result.ok v) : False := vis_not_ok h

/-- A replayed primitive gets its family from the declaration and its eliminator
dependencies from that family and the row's type. The member check sees the
returned primitive state, before the artifact reader installs the row. -/
theorem quotient_replayed_calls {cfg : limits.Config} {inp out : parse.Input} {d : env.Decl} {display : U32}
    (call : quotientReplayedAt cfg inp d display = Result.ok (.Ok (), out)) :
    ∃ k kind spelling quot e mk eq,
      d.kind = .Quot k ∧ StdModel.strOfString k = Result.ok kind ∧
      quotient.primitive_name kind = Result.ok (.Ok spelling) ∧
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names
        (UScalar.cast .Usize display) = Result.ok spelling ∧
      quotient.family inp d = Result.ok (some quot) ∧
      (((kind = toStr "lift" ∨ kind = toStr "ind") ∧ ∃ mkDisplay,
         env.Environment.name inp.env (toStr "Quot.mk") = Result.ok (mkDisplay, e) ∧
         parse.views.Input.quotient_member {inp with env := e} quot (toStr "ctor") mkDisplay = Result.ok (some mk)) ∨
       (kind ≠ toStr "lift" ∧ kind ≠ toStr "ind" ∧ e = inp.env ∧ mk = 0#u32)) ∧
      ((kind = toStr "lift" ∧ ∃ n, eq = some n ∧ quotient.single_inductive {inp with env := e} d.ty = Result.ok (some n)) ∨
       (kind ≠ toStr "lift" ∧ eq = none)) ∧
      quotient.check_primitive cfg {inp with env := e} d kind quot mk eq = Result.ok (.Ok (), out) ∧
      (kind ≠ toStr "type" → parse.views.Input.check_quotient_member out quot kind display = Result.ok (.Ok ())) := by
  unfold quotientReplayedAt at call
  cases dk : d.kind <;> simp only [dk] at call <;> try exact (failed_replay call).elim
  rename_i k
  simp only [alloc.string.String.Insts.CoreCloneClone.clone, env.Environment.impl.names, lift, bind_ok] at call
  obtain ⟨nm, named, call⟩ := bind_eq_ok call
  simp only [alloc.sync.Arc.as_ref] at call
  obtain ⟨kind, encoded, call⟩ := bind_eq_ok call
  change StdModel.strOfString k = Result.ok kind at encoded
  simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, encoded, bind_ok] at call
  obtain ⟨r, spelling, call⟩ := bind_eq_ok call
  cases r with
  | Err err => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok text =>
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok, bind_ok] at call
  split at call
  · obtain ⟨_, _, contra⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective contra)).1
  · next valid =>
    have same : nm = text := by simpa using valid
    have nameAt := named.trans (congrArg Result.ok same)
    obtain ⟨family, familyEq, call⟩ := bind_eq_ok call
    cases family with
    | none =>
      simp only [core.option.Option.ok_or, bind_ok] at call
      obtain ⟨_, _, contra⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective contra)).1
    | some quot =>
    simp only [core.option.Option.ok_or, bind_ok, alloc.string.String.as_str, encoded] at call
    obtain ⟨elim, kelim, call⟩ := bind_eq_ok call
    have eflags : elim = decide (kind = toStr "lift" ∨ kind = toStr "ind") := by
      clear call
      by_cases lift : kind = toStr "lift" <;> by_cases ind : kind = toStr "ind" <;>
        simp [lift, ind] at kelim ⊢ <;> exact kelim
    subst elim
    obtain ⟨stage, choice, call⟩ := bind_eq_ok call
    have picked : (∃ e mk, stage = .inl (e, mk) ∧
        (((kind = toStr "lift" ∨ kind = toStr "ind") ∧ ∃ m,
          env.Environment.name inp.env (toStr "Quot.mk") = Result.ok (m, e) ∧
          parse.views.Input.quotient_member {inp with env := e} quot (toStr "ctor") m = Result.ok (some mk)) ∨
         (kind ≠ toStr "lift" ∧ kind ≠ toStr "ind" ∧ e = inp.env ∧ mk = 0#u32))) ∨
        ∃ err j, stage = .inr (.Err err, j) := by
      by_cases elim : kind = toStr "lift" ∨ kind = toStr "ind"
      · simp only [elim, decide_true, ↓reduceIte] at choice
        obtain ⟨⟨m, e⟩, namedMk, choice⟩ := bind_eq_ok choice
        obtain ⟨o, found, choice⟩ := bind_eq_ok choice
        cases o with
        | none =>
          simp only [bind_ok] at choice
          obtain ⟨_, _, choice⟩ := bind_eq_ok choice
          exact .inr ⟨_, _, (Result.ok_injective choice).symm⟩
        | some mk =>
          simp only [bind_ok] at choice
          exact .inl ⟨e, mk, (Result.ok_injective choice).symm, .inl ⟨elim, m, namedMk, found⟩⟩
      · simp only [decide_eq_false elim, Bool.false_eq_true, ↓reduceIte] at choice
        exact .inl ⟨_, _, (Result.ok_injective choice).symm, .inr ⟨fun h => elim (.inl h), fun h => elim (.inr h), rfl, rfl⟩⟩
    rcases picked with ⟨e, mk, rfl, hmk⟩ | ⟨_, _, rfl⟩
    case inr => cases (Prod.mk.inj (Result.ok_injective call)).1
    simp only [alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq, alloc.string.String.Insts.CoreCmpPartialEqStr.eq,
      encoded, bind_ok, uncurry_apply_pair] at call
    obtain ⟨stage, chooseEq, call⟩ := bind_eq_ok call
    have pickedEq : (∃ eq, stage = .inl eq ∧
        ((kind = toStr "lift" ∧ ∃ n, eq = some n ∧ quotient.single_inductive {inp with env := e} d.ty = Result.ok (some n)) ∨
          (kind ≠ toStr "lift" ∧ eq = none))) ∨ ∃ err j, stage = .inr (.Err err, j) := by
      by_cases lift : kind = toStr "lift"
      · simp only [lift, decide_true, ↓reduceIte] at chooseEq
        obtain ⟨o, found, chooseEq⟩ := bind_eq_ok chooseEq
        cases o with
        | none =>
          simp only [bind_ok] at chooseEq
          obtain ⟨_, _, chooseEq⟩ := bind_eq_ok chooseEq
          exact .inr ⟨_, _, (Result.ok_injective chooseEq).symm⟩
        | some n =>
          simp only [bind_ok] at chooseEq
          exact .inl ⟨_, (Result.ok_injective chooseEq).symm, .inl ⟨lift, n, rfl, found⟩⟩
      · simp only [decide_eq_false lift, Bool.false_eq_true, ↓reduceIte] at chooseEq
        exact .inl ⟨_, (Result.ok_injective chooseEq).symm, .inr ⟨lift, rfl⟩⟩
    rcases pickedEq with ⟨eq, rfl, heq⟩ | ⟨_, _, rfl⟩
    case inr => cases (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨⟨r, checked⟩, primitive, call⟩ := bind_eq_ok call
    cases r with
    | Err err => cases (Prod.mk.inj (Result.ok_injective call)).1
    | Ok _ =>
    simp only [alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne, alloc.string.String.Insts.CoreCmpPartialEqStr.eq,
      encoded, quotient.member_rule, bind_ok, ↓reduceIte] at call
    by_cases ty : kind = toStr "type"
    · simp [ty] at call
      subst checked
      exact ⟨k, kind, text, quot, e, mk, eq, rfl, encoded, spelling, nameAt, familyEq, hmk, heq, primitive, fun h => (h ty).elim⟩
    · simp [ty] at call
      obtain ⟨r, member, call⟩ := bind_eq_ok call
      cases r with
      | Err err => cases (Prod.mk.inj (Result.ok_injective call)).1
      | Ok _ =>
        cases (Prod.mk.inj (Result.ok_injective call)).2
        exact ⟨k, kind, text, quot, e, mk, eq, rfl, encoded, spelling, nameAt, familyEq, hmk, heq, primitive, fun _ => member⟩


def BucketKind (inp : parse.Input) (kind : Str) (n : U32) (d : env.Decl) : Prop :=
  memberRow inp n = Result.ok (some d) ∧ ∃ k, d.kind = .Quot k ∧
    alloc.string.String.Insts.CoreCmpPartialEqStr.eq k kind = Result.ok true

noncomputable abbrev MemberOwner (inp : parse.Input) (n : U32) := storage.packed.OwnerMap.owner inp.views.owners n

/-- Each kind starts with its own family list. A failing row retains the order of the
family, owner, and duplicate tests and the diagnostic produced at that branch. -/
inductive BucketScan (inp : parse.Input) (kind : Str) :
    List U32 → List U32 → core.result.Result Unit (error_ast.Error error.Diagnostic) → Prop where
  | done {seen} : BucketScan inp kind seen ([] : List _) (.Ok ())
  | skip {n ns seen r} (absent : ∀ d, ¬ BucketKind inp kind n d)
      (rest : BucketScan inp kind seen ns r) : BucketScan inp kind seen (n :: ns) r
  | keep {n ns seen d q owner r} (row : BucketKind inp kind n d)
      (family : quotient.family inp d = Result.ok (some q))
      (memberOwner : MemberOwner inp n = Result.ok owner) (familyOwner : MemberOwner inp q = Result.ok owner)
      (fresh : q ∉ seen) (rest : BucketScan inp kind (seen ++ [q]) ns r) :
      BucketScan inp kind seen (n :: ns) r
  | missingFamily {n ns seen d err} (row : BucketKind inp kind n d) (family : quotient.family inp d = Result.ok none)
      (diag : error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
        (toStr "quotient primitive names no single Quot") = Result.ok err) :
      BucketScan inp kind seen (n :: ns) (.Err err)
  | wrongOwner {n ns seen d q owner other err} (row : BucketKind inp kind n d)
      (family : quotient.family inp d = Result.ok (some q))
      (memberOwner : MemberOwner inp n = Result.ok owner) (familyOwner : MemberOwner inp q = Result.ok other)
      (mismatch : owner ≠ other) (diag : core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "quotient primitive outside the module of its Quot") = Result.ok err) :
      BucketScan inp kind seen (n :: ns) (.Err err)
  | duplicate {n ns seen d q owner err} (row : BucketKind inp kind n d)
      (family : quotient.family inp d = Result.ok (some q))
      (memberOwner : MemberOwner inp n = Result.ok owner) (familyOwner : MemberOwner inp q = Result.ok owner)
      (repeated : q ∈ seen) (diag : core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "second quotient primitive of its kind for one Quot") = Result.ok err) :
      BucketScan inp kind seen (n :: ns) (.Err err)

private theorem bucketLoopScan (xs : Slice U32) (kind : Str) : ∀ inp seen i r,
    parse.views.Input.check_quotient_bucket_loop xs kind inp seen i = Result.ok r →
    BucketScan inp kind seen.val (xs.val.drop i.val) r := by
  partial_induct parse.views.Input.check_quotient_bucket_loop
  intro loop ih inp seen i r h
  dsimp only at h
  split at h
  · simp only [env.Environment.impl.decls, bind_ok] at h
    obtain ⟨cand, indexed, h⟩ := bind_eq_ok h
    simp only [indexed, bind_ok] at h
    obtain ⟨row, found, h⟩ := bind_eq_ok h
    change memberRow inp cand = Result.ok row at found
    obtain ⟨stage, selectRow, h⟩ := bind_eq_ok h
    obtain ⟨lt, eq⟩ := Leap.Refinement.Models.slice_index_val indexed
    rw [List.drop_eq_getElem_cons lt, ← eq]
    have tail (s : alloc.vec.Vec U32) (selected : stage = .inl (inp.views, s)) :
        BucketScan inp kind s.val (xs.val.drop (i.val + 1)) r := by
      rw [selected] at h
      simp only [uncurry_apply_pair, lift, bind_ok] at h
      have step := Leap.Refinement.Models.usize_wrapping_succ_val i lt xs.property
      simpa only [step] using ih inp s _ r h
    have failed {err} (selected : stage = .inr (.Err err)) : r = .Err err := by
      rw [selected] at h
      exact (Result.ok_injective h).symm
    have skip (absent : ∀ d, ¬ BucketKind inp kind cand d) (selected : stage = .inl (inp.views, seen)) :=
      BucketScan.skip absent (tail seen selected)
    cases row with
    | none =>
      exact skip (by simp [BucketKind, found]) (Result.ok_injective selectRow).symm
    | some d =>
      simp only [alloc.sync.Arc.deref, lift, bind_ok] at selectRow
      obtain ⟨kindFlag, isKind, selectRow⟩ := bind_eq_ok selectRow
      have classified : (kindFlag = true ∧ BucketKind inp kind cand d) ∨
          (kindFlag = false ∧ ∀ d', ¬ BucketKind inp kind cand d') := by
        cases hk : d.kind with
        | Quot k =>
          simp only [hk] at isKind
          obtain ⟨b, same, isKind⟩ := bind_eq_ok isKind
          cases b <;> cases Result.ok_injective isKind
          · exact .inr ⟨rfl, by simp [BucketKind, found, hk, same]⟩
          · exact .inl ⟨rfl, found, k, hk, same⟩
        | _ =>
          simp only [hk] at isKind
          cases Result.ok_injective isKind
          exact .inr ⟨rfl, by simp [BucketKind, found, hk]⟩
      rcases classified with ⟨rfl, relevant⟩ | ⟨rfl, absent⟩
      case inr => exact skip absent (Result.ok_injective selectRow).symm
      simp only [↓reduceIte] at selectRow
      obtain ⟨family, familyEq, selectRow⟩ := bind_eq_ok selectRow
      cases family with
      | none =>
        simp only [core.option.Option.ok_or, bind_ok] at selectRow
        obtain ⟨err, diag, selectRow⟩ := bind_eq_ok selectRow
        rw [failed (Result.ok_injective selectRow).symm]
        exact .missingFamily relevant familyEq diag
      | some q =>
        simp only [core.option.Option.ok_or, bind_ok] at selectRow
        obtain ⟨owner, ownerEq, selectRow⟩ := bind_eq_ok selectRow
        obtain ⟨other, otherEq, selectRow⟩ := bind_eq_ok selectRow
        obtain ⟨different, compareEq, selectRow⟩ := bind_eq_ok selectRow
        change (do let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 owner other
                   Result.ok (!b)) = Result.ok different at compareEq
        rw [Leap.Refinement.Models.option_eq_u32_spec, bind_ok] at compareEq
        cases Result.ok_injective compareEq
        by_cases same : owner = other
        · subst other
          simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok] at selectRow
          simp only [alloc.vec.Vec.deref, Slice.from_val] at selectRow
          by_cases member : q ∈ seen.val
          · simp only [member, decide_true, ↓reduceIte] at selectRow
            obtain ⟨err, diag, selectRow⟩ := bind_eq_ok selectRow
            rw [failed (Result.ok_injective selectRow).symm]
            exact .duplicate relevant familyEq ownerEq otherEq member diag
          · simp only [decide_eq_false member, Bool.false_eq_true, ↓reduceIte] at selectRow
            obtain ⟨s, push, selectRow⟩ := bind_eq_ok selectRow
            apply BucketScan.keep relevant familyEq ownerEq otherEq member
            rw [← Leap.Refinement.Models.vec_push_val push]
            exact tail s (Result.ok_injective selectRow).symm
        · simp only [decide_eq_false same, Bool.not_false, ↓reduceIte] at selectRow
          obtain ⟨err, diag, selectRow⟩ := bind_eq_ok selectRow
          rw [failed (Result.ok_injective selectRow).symm]
          exact .wrongOwner relevant familyEq ownerEq otherEq same diag
  · next done =>
    have bound : xs.val.length ≤ i.val := Nat.le_of_not_gt done
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le bound]
    exact .done

theorem quotient_bucket_scan {inp : parse.Input} {kind : Str} {xs : Slice U32} {r}
    (call : parse.views.Input.check_quotient_bucket inp xs kind = Result.ok r) :
    BucketScan inp kind ([] : List _) xs.val r := by
  simpa using bucketLoopScan xs kind inp (alloc.vec.Vec.new U32) 0#usize r call


noncomputable abbrev displayLookup (inp : parse.Input) (text : Str) :=
  storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord inp.env.name_map text

def BucketSelected (inp : parse.Input) (display : U32) (candidates : List U32) : Prop :=
  (copyBucket inp display = Result.ok none ∧ candidates = [display]) ∨
    ∃ copies, copyBucket inp display = Result.ok (some copies) ∧ candidates = copies.val

inductive ImageMemberScan (inp : parse.Input) :
    List (Str × Str) → core.result.Result Unit (error_ast.Error error.Diagnostic) → Prop where
  | done : ImageMemberScan inp ([] : List _) (.Ok ())
  | skip {kind text rest r} (absent : displayLookup inp text = Result.ok none)
      (next : ImageMemberScan inp rest r) : ImageMemberScan inp ((kind, text) :: rest) r
  | pass {kind text rest display xs r} (found : displayLookup inp text = Result.ok (some display))
      (bucket : BucketSelected inp display xs) (accepted : BucketScan inp kind ([] : List _) xs (.Ok ()))
      (next : ImageMemberScan inp rest r) : ImageMemberScan inp ((kind, text) :: rest) r
  | reject {kind text rest display xs err} (found : displayLookup inp text = Result.ok (some display))
      (bucket : BucketSelected inp display xs) (rejected : BucketScan inp kind ([] : List _) xs (.Err err)) :
      ImageMemberScan inp ((kind, text) :: rest) (.Err err)

private theorem imageMemberLoop (inp : parse.Input) : ∀ (iter : core.array.iter.IntoIter (Str × Str) 3#usize) r,
    parse.views.Input.check_quotient_members_loop iter inp = Result.ok r →
    ImageMemberScan inp iter.remaining r := by
  partial_induct parse.views.Input.check_quotient_members_loop
  intro loop ih iter r h
  obtain ⟨xs⟩ := iter
  cases xs with
  | nil =>
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext, bind_ok, uncurry_apply_pair] at h
    cases Result.ok_injective h
    exact .done
  | cons pair rest =>
    obtain ⟨kind, text⟩ := pair
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext, bind_ok, uncurry_apply_pair, env.Environment.impl.name_map] at h
    obtain ⟨o, named, h⟩ := bind_eq_ok h
    change displayLookup inp text = Result.ok o at named
    cases o with
    | none => exact .skip named (ih ⟨rest⟩ r h)
    | some display =>
      obtain ⟨bucket, found, h⟩ := bind_eq_ok h
      change copyBucket inp display = Result.ok bucket at found
      obtain ⟨stage, checked, h⟩ := bind_eq_ok h
      have useSlice (xs : Slice U32) (selected : BucketSelected inp display xs.val)
          (call : (do let outcome ← parse.views.Input.check_quotient_bucket inp xs kind
                      match outcome with
                      | .Ok _ => Result.ok (Sum.inl (⟨rest⟩ : core.array.iter.IntoIter (Str × Str) 3#usize))
                      | .Err _ => Result.ok (Sum.inr outcome)) = Result.ok stage) :
          ImageMemberScan inp ((kind, text) :: rest) r := by
        obtain ⟨outcome, called, call⟩ := bind_eq_ok call
        cases outcome with
        | Ok _ =>
          cases Result.ok_injective call
          exact .pass named selected (quotient_bucket_scan called) (ih ⟨rest⟩ r h)
        | Err err =>
          cases Result.ok_injective call
          cases Result.ok_injective h
          exact .reject named selected (quotient_bucket_scan called)
      cases bucket with
      | none =>
        obtain ⟨slice, hs, checked⟩ := bind_eq_ok checked
        cases Result.ok_injective hs
        exact useSlice _ (.inl ⟨found, rfl⟩) checked
      | some copies =>
        obtain ⟨slice, hs, checked⟩ := bind_eq_ok checked
        cases Result.ok_injective hs
        exact useSlice _ (.inr ⟨copies, found, rfl⟩) checked

/-- The image checks one independent candidate slice for each named kind, in reader order. -/
theorem image_quotient_members_scan {inp : parse.Input} {r}
    (call : parse.views.Input.check_quotient_members inp = Result.ok r) :
    ImageMemberScan inp [(toStr "ctor", toStr "Quot.mk"), (toStr "lift", toStr "Quot.lift"),
      (toStr "ind", toStr "Quot.ind")] r := by
  unfold parse.views.Input.check_quotient_members at call
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok] at call
  exact imageMemberLoop inp _ _ call


def FamilyAssignment (inp : parse.Input) (kind : Str) (candidate : U32) : Option U32 → Prop
  | none => ∀ d, ¬ BucketKind inp kind candidate d
  | some q => ∃ d owner, BucketKind inp kind candidate d ∧ quotient.family inp d = Result.ok (some q) ∧
      MemberOwner inp candidate = Result.ok owner ∧ MemberOwner inp q = Result.ok owner

/-- On an accepted bucket the assigned families of all matching rows are distinct,
including across different positions in the same copies slice. -/
theorem BucketScan.unique_families {inp kind seen xs}
    (scan : BucketScan inp kind seen xs (.Ok ())) (prior : seen.Nodup) :
    ∃ families, List.Forall₂ (FamilyAssignment inp kind) xs families ∧
      (seen ++ families.filterMap id).Nodup := by
  generalize result : core.result.Result.Ok () = r at scan
  induction scan with
  | done => exact ⟨[], .nil, by simpa using prior⟩
  | skip absent _ ih =>
    obtain ⟨families, assigned, unique⟩ := ih prior result
    exact ⟨none :: families, .cons absent assigned, by simpa using unique⟩
  | @keep n ns seen d q owner r row family memberOwner familyOwner fresh _ ih =>
    have next : (seen ++ [q]).Nodup := by
      rw [List.nodup_append]
      refine ⟨prior, by simp, ?_⟩
      rintro x hx y hy rfl
      simp only [List.mem_singleton] at hy
      exact fresh (hy ▸ hx)
    obtain ⟨families, assigned, unique⟩ := ih next result
    exact ⟨some q :: families, .cons ⟨d, owner, row, family, memberOwner, familyOwner⟩ assigned,
      by simpa [List.append_assoc] using unique⟩
  | missingFamily | wrongOwner | duplicate => cases result


private theorem ImageMemberScan.assigned {inp pairs} (scan : ImageMemberScan inp pairs (.Ok ())) :
    ∀ kind text, (kind, text) ∈ pairs →
      displayLookup inp text = Result.ok none ∨ ∃ display xs families,
        displayLookup inp text = Result.ok (some display) ∧ BucketSelected inp display xs ∧
        List.Forall₂ (FamilyAssignment inp kind) xs families ∧ (families.filterMap id).Nodup := by
  generalize result : core.result.Result.Ok () = r at scan
  induction scan with
  | done => simp
  | skip absent _ ih =>
    intro kind text mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; exact .inl absent
    · exact ih result kind text later
  | pass found selected accepted _ ih =>
    intro kind text mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      obtain ⟨families, assigned, unique⟩ := accepted.unique_families (by simp)
      exact .inr ⟨_, _, families, found, selected, assigned, by simpa using unique⟩
    · exact ih result kind text later
  | reject => cases result

/-- Each named canonical bucket has owner-matched and pairwise distinct families
after successful validation of the image. -/
theorem image_quotient_members_unique {inp : parse.Input}
    (call : parse.views.Input.check_quotient_members inp = Result.ok (.Ok ())) {kind text : Str}
    (pair : (kind, text) ∈ [(toStr "ctor", toStr "Quot.mk"), (toStr "lift", toStr "Quot.lift"),
      (toStr "ind", toStr "Quot.ind")]) :
    displayLookup inp text = Result.ok none ∨ ∃ display xs families,
      displayLookup inp text = Result.ok (some display) ∧ BucketSelected inp display xs ∧
      List.Forall₂ (FamilyAssignment inp kind) xs families ∧ (families.filterMap id).Nodup :=
  (image_quotient_members_scan call).assigned kind text pair

end Layered.Check

