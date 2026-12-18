import Layered.Check.ModuleDirectory
import Layered.Check.ModuleRulePayloads

/-! # Declaration payload reads for module artifacts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

open Lean.Parser.Tactic in
local macro "unpack_replay " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

open Lean.Parser.Tactic in
local macro "reject_replay " h:ident : tactic => `(tactic|
  (repeat' first
    | solve | contradiction | cases Result.ok_injective $h:ident
    | (directory_next_bind $h
       obtain ⟨stepValue, stepAt, $h:ident⟩ := bind_eq_ok $h:ident)
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
    | split at $h:ident))

private theorem declaration_loop_not_ok (block : parse.artifact.decls.BlockReader)
    (row : env.Decl) (tail : parse.artifact.wire.Reader) :
    ∀ i input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
      induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10,
      block.declaration_loop i input reader group index unsafeFlag partialFlag params tyRef tag
        ty np ni nm nn k induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 =
        Result.ok (.inl (.Ok row, tail)) → False := by
  partial_induct parse.artifact.decls.BlockReader.declaration_loop
  intro loop ih i input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
    induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 read
  dsimp! only at read
  split at read
  · obtain ⟨⟨ref, _⟩, _, read⟩ := bind_eq_ok read
    cases ref with
    | Err _ =>
      unpack_replay read
      cases Result.ok_injective read
    | Ok _ =>
      unpack_replay read
      obtain ⟨decl, _, read⟩ := bind_eq_ok read
      cases decl with
      | Err _ =>
        unpack_replay read
        cases Result.ok_injective read
      | Ok _ =>
        unpack_replay read
        obtain ⟨⟨count, _⟩, _, read⟩ := bind_eq_ok read
        cases count with
        | Err _ =>
          unpack_replay read
          cases Result.ok_injective read
        | Ok _ =>
          unpack_replay read
          obtain ⟨⟨ref, _⟩, _, read⟩ := bind_eq_ok read
          cases ref with
          | Err _ =>
            unpack_replay read
            cases Result.ok_injective read
          | Ok _ =>
            unpack_replay read
            obtain ⟨term, _, read⟩ := bind_eq_ok read
            cases term with
            | Err _ =>
              unpack_replay read
              cases Result.ok_injective read
            | Ok _ =>
              unpack_replay read
              obtain ⟨_, _, read⟩ := bind_eq_ok read
              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read
  · cases Result.ok_injective read

theorem group_eq_single {g : parse.artifact.decls.Group}
    (h : parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq g .Single = Result.ok true) :
    g = .Single := by
  have agrees := Result.ok_injective h
  cases g <;> simp [parse.artifact.decls.Group.read_discriminant] at agrees ⊢

open Lean.Parser.Tactic in
local macro "read_payload_field " h:ident " as " val:ident ", " atField:ident : tactic => `(tactic|
  (obtain ⟨⟨field, cursor⟩, $atField:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases field
   all_goals unpack_replay $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)
   rename_i $val:ident))

open Lean.Parser.Tactic in
local macro "resolve_payload_field " h:ident " as " val:ident ", " atField:ident : tactic => `(tactic|
  (obtain ⟨field, $atField:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases field
   all_goals unpack_replay $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)
   rename_i $val:ident))

private theorem payload_wire_tags :
    UInt8.ofNat ((0#8#uscalar : U8)).val = 0 ∧ UInt8.ofNat ((1#8#uscalar : U8)).val = 1 ∧
    UInt8.ofNat ((2#8#uscalar : U8)).val = 2 ∧ UInt8.ofNat ((3#8#uscalar : U8)).val = 3 ∧
    UInt8.ofNat ((4#8#uscalar : U8)).val = 4 ∧
    UInt8.ofNat ((5#8#uscalar : U8)).val = 5 ∧ UInt8.ofNat ((6#8#uscalar : U8)).val = 6 := by decide

private theorem quotient_kind_text
    (text : Str) (valid : (do
      let isType ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "type")
      if isType then Result.ok true else
        let isCtor ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "ctor")
        if isCtor then Result.ok true else
          let isLift ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "lift")
          if isLift then Result.ok true else
            let isInd ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "ind")
            if isInd then Result.ok true else Result.ok false) = Result.ok true) :
    text = toStr "type" ∨ text = toStr "ctor" ∨ text = toStr "lift" ∨ text = toStr "ind" := by
  simp only [Leap.Refinement.Models.str_partialEq_spec, bind_ok] at valid
  by_cases ty : text = toStr "type"
  · exact .inl ty
  by_cases ctor : text = toStr "ctor"
  · exact .inr (.inl ctor)
  by_cases liftName : text = toStr "lift"
  · exact .inr (.inr (.inl liftName))
  exact .inr (.inr (.inr (by simpa [ty, ctor, liftName] using valid)))

private theorem native_text {s : String} (h : s.toByteArray.size ≤ U32.max) :
    Leap.EndStatement.strToUTF8? (toStr s) = String.fromUTF8? s.toByteArray := by
  simp only [toStr, h, ↓reduceDIte]
  unfold Leap.EndStatement.strToUTF8? toStrOfLe
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  simp only [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, Array.toList_map, List.map_map]
  rw [Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
  conv_rhs => rw [← List.map_id s.toByteArray.data.toList]
  apply List.map_congr_left
  intro b _
  change UInt8.ofNat b.toNat = b
  exact UInt8.ofNat_toNat

theorem quotient_wire_strings :
    Leap.EndStatement.strToUTF8? (toStr "type") = some "type" ∧
    Leap.EndStatement.strToUTF8? (toStr "ctor") = some "ctor" ∧
    Leap.EndStatement.strToUTF8? (toStr "lift") = some "lift" ∧
    Leap.EndStatement.strToUTF8? (toStr "ind") = some "ind" := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rw [native_text (by rw [U32.max_eq]; decide +kernel)]
  all_goals decide +kernel

private theorem stringOfStr_eq_of_strToUTF8 {s : Str} {text : String}
    (h : Leap.EndStatement.strToUTF8? s = some text) :
    core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str s = Result.ok text := by
  change StdModel.stringOfStr s = Result.ok text
  unfold Leap.EndStatement.strToUTF8? at h
  have hba :
      ByteArray.mk (s.val.map fun b => UInt8.ofNat b.val).toArray =
      ByteArray.mk (s.val.toArray.map fun b => b.val.toUInt8) := by
    congr 1
    simp [Nat.toUInt8]
  simp only [StdModel.stringOfStr, hba, h]

private theorem cast_u32_to_usize_val (n : U32) : (UScalar.cast .Usize n).val = n.val := by
  scalar_tac

/-- Resolve a decoded wire row against the section's local tables and imported
dependency tables. -/
def WireRefResolves (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (table : parse.artifact.arena.Table) (wire : WireRow) (key : U32) : Prop :=
  ∃ ref : parse.artifact.wire.Row,
    wire = wireRow ref ∧ parse.artifact.arena.resolve ref rows imported table = Result.ok (.Ok key)

/-- A recursor rule's decoded constructor, field count and right-hand side match
the installed rule's resolved handles. -/
def PayloadRuleRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (wire : RuleRec) (rule : env.Rule) : Prop :=
  WireRefResolves rows imported .Declarations wire.ctor rule.ctor ∧
  wire.fields = rule.nfields.val ∧
  WireRefResolves rows imported .Terms wire.rhs rule.rhs

/-- A definition hint decoded from the wire matches the installed `env.Hints`. -/
def PayloadHintRead : DefHint → env.Hints → Prop
  | .opaque, .Opaque => True
  | .abbrev, .Abbrev => True
  | .regular priority, .Regular stored => priority = stored.val
  | _, _ => False

/-- A quotient kind decoded from the wire matches the installed string tag. -/
def PayloadQuotKindRead : QuotKind → String → Prop
  | .type, s => s = "type"
  | .ctor, s => s = "ctor"
  | .lift, s => s = "lift"
  | .ind, s => s = "ind"

/-- Every constructor and operand of a decoded `KindRec` matches the installed `env.Kind`. -/
def PayloadKindRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows) :
    KindRec → env.Kind → Prop
  | .axiom, .Axiom => True
  | .definition body hint, .Definition value hints =>
    WireRefResolves rows imported .Terms body value ∧ PayloadHintRead hint hints
  | .opaque, .Opaque => True
  | .inductive params indices ctors recursive reflexive nested all resultLevel indexLevel,
      .Inductive p i cs rec refl n a res idx =>
    params = p.val ∧ indices = i.val ∧ recursive = rec ∧ reflexive = refl ∧ nested = n.val ∧
    List.Forall₂ (WireRefResolves rows imported .Declarations) ctors cs.val ∧
    List.Forall₂ (WireRefResolves rows imported .Declarations) all a.val ∧
    WireRefResolves rows imported .Levels resultLevel res ∧
    WireRefResolves rows imported .Levels indexLevel idx
  | .ctor owner params fields, .Constructor induct p f =>
    WireRefResolves rows imported .Declarations owner induct ∧ params = p.val ∧ fields = f.val
  | .recursor params indices motives minors k owner rules, .Recursor p i m n rs hasK induct =>
    params = p.val ∧ indices = i.val ∧ motives = m.val ∧ minors = n.val ∧ k = hasK ∧
    WireRefResolves rows imported .Declarations owner induct ∧
    List.Forall₂ (PayloadRuleRead rows imported) rules rs.val
  | .quotient q, .Quot s => PayloadQuotKindRead q s
  | _, _ => False

/-- Every constructor and operand of a decoded `IdentityRec` matches the installed `env.Identity`. -/
def PayloadIdentityRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows) :
    IdentityRec → Option (alloc.sync.Arc env.Identity) → Prop
  | .absent, none => True
  | .opaqueBody body, some id =>
    ∃ value, alloc.sync.Arc.deref id = .Body value false ∧ WireRefResolves rows imported .Terms body value
  | .theoremFingerprint fp, some id =>
    ∃ raw, alloc.sync.Arc.deref id = .Theorem raw ∧ fp = raw.val
  | .former params indices ctors all nested recursive reflexive unsafeFlag, some id =>
    ∃ p i cs a n rec refl u, alloc.sync.Arc.deref id = .Inductive p i cs a n rec refl u ∧
      params = p.val ∧ indices = i.val ∧ nested = n.val ∧ recursive = rec ∧
      reflexive = refl ∧ unsafeFlag = u ∧
      List.Forall₂ (WireRefResolves rows imported .Declarations) ctors cs.val ∧
      List.Forall₂ (WireRefResolves rows imported .Declarations) all a.val
  | .ctor parent params fields unsafeFlag, some id =>
    ∃ induct p f u, alloc.sync.Arc.deref id = .Constructor induct p f u ∧
      WireRefResolves rows imported .Declarations parent induct ∧
      params = p.val ∧ fields = f.val ∧ unsafeFlag = u
  | _, _ => False

/-- Every field of a decoded `PayloadRec` matches the corresponding field of the installed `env.Decl`,
with all row operands resolved against the section's local and imported tables. -/
def PayloadFieldsRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (record : PayloadRec) (row : env.Decl) : Prop :=
  record.unsafeFlag = row.unsafe_ ∧
  record.partialFlag = row.«partial» ∧
  List.Forall₂ (WireRefResolves rows imported .Names) record.params row.params.val ∧
  WireRefResolves rows imported .Terms record.ty row.ty ∧
  PayloadKindRead rows imported record.kind row.kind ∧
  PayloadIdentityRead rows imported record.identity row.identity

private theorem forall2_wireRefResolves_of_payloadNames {block : parse.artifact.decls.BlockReader}
    {declarations : Bool} {operands : List (parse.artifact.wire.Row × U32)}
    (h : ∀ op ∈ operands, PayloadNameAt block declarations op.1 op.2) :
    List.Forall₂
      (WireRefResolves block.rows block.imported (if declarations then .Declarations else .Names))
      (operands.map (wireRow ∘ Prod.fst)) (operands.map Prod.snd) := by
  induction operands with
  | nil => exact .nil
  | cons op rest ih =>
    refine .cons ?_ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    have hop := h op (List.mem_cons_self ..)
    cases declarations
    · exact ⟨op.1, rfl, hop⟩
    · exact ⟨op.1, rfl, (block_decl_fields hop).1⟩

private theorem forall2_payloadRuleRead {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {records : List (RuleRec × env.Rule)}
    (h : ∀ r ∈ records, RuleReadAt block input r.1 r.2) :
    List.Forall₂ (PayloadRuleRead block.rows block.imported)
      (records.map Prod.fst) (records.map Prod.snd) := by
  induction records with
  | nil => exact .nil
  | cons r rest ih =>
    refine .cons ?_ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    obtain ⟨ctor, rhs, hCtor, hRhs, hFields, hDecl, hTerm⟩ := h r (List.mem_cons_self ..)
    exact ⟨⟨ctor, hCtor, (block_decl_fields hDecl).1⟩, hFields, ⟨rhs, hRhs, (block_term_fields hTerm).1⟩⟩

private theorem option_map_arc_identity {o : Option env.Identity}
    {mapped : Option (alloc.sync.Arc env.Identity)}
    (h : core.option.Option.map
      parse.artifact.decls.BlockReader.declaration.closure_1.Insts.CoreOpsFunctionFnOnceTupleIdentityArcIdentity
      o () = Result.ok mapped) :
    mapped = o.map alloc.sync.Arc.new := by
  unfold core.option.Option.map at h
  cases o with
  | none => exact (Result.ok_injective h).symm
  | some x =>
    simp [parse.artifact.decls.BlockReader.declaration.closure_1.Insts.CoreOpsFunctionFnOnceTupleIdentityArcIdentity.call_once] at h
    exact h.symm

/-- The two flags, level-parameter vector and type reference at the start of
each accepted declaration payload. -/
def readPayloadHeader : Leap.EndStatement.ModuleWire.Field (Bool × Bool × List WireRow × WireRow) := do
  pure (← readFlag, ← readFlag, ← readVec 8 readRow, ← readRow)

/-- The three independently parsed payload segments form one declaration. -/
theorem read_payload_of_fields {before kindStart identityStart tail : WireBytes}
    {unsafeFlag partialFlag : Bool} {params : List WireRow} {ty : WireRow}
    {kind : KindRec} {identity : IdentityRec}
    (header : reads readPayloadHeader before (unsafeFlag, partialFlag, params, ty) kindStart)
    (kindAt : reads readKind kindStart kind identityStart)
    (identityAt : reads readIdentity identityStart identity tail) :
    reads readPayload before ⟨unsafeFlag, partialFlag, params, ty, kind, identity⟩ tail := by
  have splitPayload : readPayload = (do
      let (u, p, ps, t) ← readPayloadHeader
      let k ← readKind
      let i ← readIdentity
      pure ⟨u, p, ps, t, k, i⟩) := by
    simp [readPayload, readPayloadHeader, bind_assoc]
  simp only [reads] at header kindAt identityAt ⊢
  simp [splitPayload, Bind.bind, StateT.bind, Pure.pure, StateT.pure, header, kindAt, identityAt]

/-- Guarded reads of a declaration kind's expression operands. -/
def PayloadTermReads (block : parse.artifact.decls.BlockReader)
    (input : parse.Input) : env.Kind → Prop
  | .Definition value _ => ∃ ref allowed, block.term input ref allowed = Result.ok (.Ok value)
  | .Recursor _ _ _ _ rules _ _ => ∀ rule ∈ rules.val, ∃ ref,
      block.term input ref true = Result.ok (.Ok rule.rhs)
  | _ => True

private abbrev DeclarationReadReturn :=
  core.result.Result env.Decl (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader

private abbrev PayloadKindReadReturn :=
  (parse.artifact.wire.Reader × env.Kind) ⊕ DeclarationReadReturn

private abbrev PayloadIdentityReadReturn :=
  (parse.artifact.wire.Reader × Option env.Identity) ⊕ DeclarationReadReturn

private noncomputable def readPayloadDefinition (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (unsafeFlag partialFlag : Bool) (kindBody : parse.artifact.wire.Reader) :
    Result PayloadKindReadReturn := do
  let (r6, reader7) ←
    parse.artifact.wire.Reader.row kindBody
  match r6 with
  | core.result.Result.Ok val6 =>
    let val7 ← if unsafeFlag
               then Result.ok true
               else Result.ok partialFlag
    let r7 ←
      parse.artifact.decls.BlockReader.term block input
        val6 val7
    match r7 with
    | core.result.Result.Ok val8 =>
      let (r8, reader8) ←
        parse.artifact.wire.Reader.byte reader7
      match r8 with
      | core.result.Result.Ok val9 =>
        match val9 with
        | 0#uscalar =>
          Result.ok (Sum.inl (reader8, env.Kind.Definition
            val8 env.Hints.Opaque))
        | 1#uscalar =>
          Result.ok (Sum.inl (reader8, env.Kind.Definition
            val8 env.Hints.Abbrev))
        | 2#uscalar =>
          let (r9, reader9) ←
            parse.artifact.wire.Reader.u32 reader8
          match r9 with
          | core.result.Result.Ok val10 =>
            Result.ok (Sum.inl (reader9, env.Kind.Definition
              val8 (env.Hints.Regular val10)))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e,
              reader9))
        | _ =>
          let e ←
            core.convert.IntoFrom.into
              error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr
              "invalid kernel artifact reducibility hint")
          Result.ok (Sum.inr (core.result.Result.Err e,
            reader8))
      | core.result.Result.Err e =>
        Result.ok (Sum.inr (core.result.Result.Err e,
          reader8))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, reader7))
  | core.result.Result.Err e =>
    Result.ok (Sum.inr (core.result.Result.Err e, reader7))

private noncomputable def readPayloadInductive (block : parse.artifact.decls.BlockReader)
    (kindBody : parse.artifact.wire.Reader) :
    Result PayloadKindReadReturn := do
  let (r6, reader7) ←
    parse.artifact.wire.Reader.u32 kindBody
  match r6 with
  | core.result.Result.Ok val6 =>
    let i2 ← lift (UScalar.cast .Usize val6)
    let (r7, reader8) ←
      parse.artifact.wire.Reader.u32 reader7
    match r7 with
    | core.result.Result.Ok val7 =>
      let i3 ← lift (UScalar.cast .Usize val7)
      let (r8, reader9) ←
        parse.artifact.decls.BlockReader.names block
          reader8 true
      match r8 with
      | core.result.Result.Ok val8 =>
        let (r9, reader10) ←
          parse.artifact.wire.Reader.flag reader9
        match r9 with
        | core.result.Result.Ok val9 =>
          let (r10, reader11) ←
            parse.artifact.wire.Reader.flag reader10
          match r10 with
          | core.result.Result.Ok val10 =>
            let (r11, reader12) ←
              parse.artifact.wire.Reader.u32 reader11
            match r11 with
            | core.result.Result.Ok val11 =>
              let i4 ← lift (UScalar.cast .Usize val11)
              let (r12, reader13) ←
                parse.artifact.decls.BlockReader.names
                  block reader12 true
              match r12 with
              | core.result.Result.Ok val12 =>
                let (r13, reader14) ←
                  parse.artifact.wire.Reader.row
                    reader13
                match r13 with
                | core.result.Result.Ok val13 =>
                  let r14 ←
                    parse.artifact.arena.resolve val13
                      block.rows block.imported
                      parse.artifact.arena.Table.Levels
                  match r14 with
                  | core.result.Result.Ok val14 =>
                    let (r15, reader15) ←
                      parse.artifact.wire.Reader.row
                        reader14
                    match r15 with
                    | core.result.Result.Ok val15 =>
                      let r16 ←
                        parse.artifact.arena.resolve
                          val15 block.rows block.imported
                          parse.artifact.arena.Table.Levels
                      match r16 with
                      | core.result.Result.Ok val16 =>
                        Result.ok (Sum.inl (reader15,
                          env.Kind.Inductive i2 i3 val8
                          val9 val10 i4 val12 val14
                          val16))
                      | core.result.Result.Err e =>
                        Result.ok (Sum.inr
                          (core.result.Result.Err e,
                          reader15))
                    | core.result.Result.Err e =>
                      Result.ok (Sum.inr
                        (core.result.Result.Err e,
                        reader15))
                  | core.result.Result.Err e =>
                    Result.ok (Sum.inr (core.result.Result.Err
                      e, reader14))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (core.result.Result.Err
                    e, reader14))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err e,
                  reader13))
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err e,
                reader12))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e,
              reader11))
        | core.result.Result.Err e =>
          Result.ok (Sum.inr (core.result.Result.Err e,
            reader10))
      | core.result.Result.Err e =>
        Result.ok (Sum.inr (core.result.Result.Err e,
          reader9))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, reader8))
  | core.result.Result.Err e =>
    Result.ok (Sum.inr (core.result.Result.Err e, reader7))

private noncomputable def readPayloadConstructor (block : parse.artifact.decls.BlockReader)
    (kindBody : parse.artifact.wire.Reader) :
    Result PayloadKindReadReturn := do
  let (r6, reader7) ←
    parse.artifact.wire.Reader.row kindBody
  match r6 with
  | core.result.Result.Ok val6 =>
    let r7 ←
      parse.artifact.decls.BlockReader.decl block val6
        true
    match r7 with
    | core.result.Result.Ok val7 =>
      let (r8, reader8) ←
        parse.artifact.wire.Reader.u32 reader7
      match r8 with
      | core.result.Result.Ok val8 =>
        let i2 ← lift (UScalar.cast .Usize val8)
        let (r9, reader9) ←
          parse.artifact.wire.Reader.u32 reader8
        match r9 with
        | core.result.Result.Ok val9 =>
          let i3 ← lift (UScalar.cast .Usize val9)
          Result.ok (Sum.inl (reader9, env.Kind.Constructor
            val7 i2 i3))
        | core.result.Result.Err e =>
          Result.ok (Sum.inr (core.result.Result.Err e,
            reader9))
      | core.result.Result.Err e =>
        Result.ok (Sum.inr (core.result.Result.Err e,
          reader8))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, reader7))
  | core.result.Result.Err e =>
    Result.ok (Sum.inr (core.result.Result.Err e, reader7))

private noncomputable def readPayloadRecursor (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (group : parse.artifact.decls.Group) (index : Usize) (unsafeFlag partialFlag : Bool)
    (universeParams : alloc.vec.Vec U32) (typeRef : parse.artifact.wire.Row) (tag : U8) (ty : U32)
    (afterUnsafe afterFlags afterParams kindStart kindBody : parse.artifact.wire.Reader) :
    Result PayloadKindReadReturn := do
  let (r6, reader7) ←
    parse.artifact.wire.Reader.u32 kindBody
  match r6 with
  | core.result.Result.Ok val6 =>
    let params ← lift (UScalar.cast .Usize val6)
    let (r7, reader8) ←
      parse.artifact.wire.Reader.u32 reader7
    match r7 with
    | core.result.Result.Ok val7 =>
      let indices ← lift (UScalar.cast .Usize val7)
      let (r8, reader9) ←
        parse.artifact.wire.Reader.u32 reader8
      match r8 with
      | core.result.Result.Ok val8 =>
        let motives ← lift (UScalar.cast .Usize val8)
        let (r9, reader10) ←
          parse.artifact.wire.Reader.u32 reader9
        match r9 with
        | core.result.Result.Ok val9 =>
          let minors ← lift (UScalar.cast .Usize val9)
          let (r10, reader11) ←
            parse.artifact.wire.Reader.flag reader10
          match r10 with
          | core.result.Result.Ok val10 =>
            let (r11, reader12) ←
              parse.artifact.wire.Reader.row reader11
            match r11 with
            | core.result.Result.Ok val11 =>
              let r12 ←
                parse.artifact.decls.BlockReader.decl
                  block val11 true
              match r12 with
              | core.result.Result.Ok val12 =>
                let (r13, reader13) ←
                  parse.artifact.wire.Reader.count
                    reader12 20#usize
                match r13 with
                | core.result.Result.Ok val13 =>
                  let s4 : _root_.Sum
                    ((core.result.Result env.Decl
                    (error_ast.Error error.Diagnostic))
                    × parse.artifact.wire.Reader)
                    (parse.artifact.wire.Reader ×
                    Std.Usize × Std.Usize × Std.Usize ×
                    Std.Usize × (alloc.vec.Vec
                    env.Rule) × Bool × Std.U32) ←
                    parse.artifact.decls.BlockReader.declaration_loop
                      block block.block input reader13
                      group index unsafeFlag partialFlag universeParams typeRef
                      tag ty params indices motives
                      minors val10 val12 val13
                      (alloc.vec.Vec.new env.Rule)
                      0#usize afterUnsafe.remaining
                      afterFlags.remaining
                      afterParams.remaining
                      kindStart.remaining
                      kindBody.remaining
                      reader7.remaining
                      reader8.remaining
                      reader9.remaining
                      reader10.remaining
                      reader11.remaining
                      reader12.remaining
                  match s4 with
                  | Sum.inl p => Result.ok (Sum.inr p)
                  | Sum.inr t =>
                    let (r14, i2, i3, i4, i5, v, b4,
                      i6) :=
                      t
                    Result.ok (Sum.inl (r14, env.Kind.Recursor
                      i2 i3 i4 i5 v b4 i6))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (core.result.Result.Err
                    e, reader13))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err e,
                  reader12))
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err e,
                reader12))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e,
              reader11))
        | core.result.Result.Err e =>
          Result.ok (Sum.inr (core.result.Result.Err e,
            reader10))
      | core.result.Result.Err e =>
        Result.ok (Sum.inr (core.result.Result.Err e,
          reader9))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, reader8))
  | core.result.Result.Err e =>
    Result.ok (Sum.inr (core.result.Result.Err e, reader7))

private noncomputable def readPayloadQuotient (kindBody : parse.artifact.wire.Reader) :
    Result PayloadKindReadReturn := do
  let (r6, reader7) ←
    parse.artifact.wire.Reader.text kindBody
  match r6 with
  | core.result.Result.Ok val6 =>
    let b4 ←
      Str.Insts.CoreCmpPartialEqStr.eq val6 (toStr
        "type")
    let b5 ←
      if b4
      then Result.ok true
      else
        do
        let b6 ←
          Str.Insts.CoreCmpPartialEqStr.eq val6 (toStr
            "ctor")
        if b6
        then Result.ok true
        else
          let b7 ←
            Str.Insts.CoreCmpPartialEqStr.eq val6
              (toStr "lift")
          if b7
          then Result.ok true
          else
            let b8 ←
              Str.Insts.CoreCmpPartialEqStr.eq val6
                (toStr "ind")
            if b8
            then Result.ok true
            else Result.ok false
    if b5
    then
      let s4 ←
        core.convert.IntoFrom.into
          alloc.string.String.Insts.CoreConvertFromShared0Str
          val6
      Result.ok (Sum.inl (reader7, env.Kind.Quot s4))
    else
      let e ←
        core.convert.IntoFrom.into
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr
          "invalid kernel artifact quotient kind")
      Result.ok (Sum.inr (core.result.Result.Err e, reader7))
  | core.result.Result.Err e =>
    Result.ok (Sum.inr (core.result.Result.Err e, reader7))

private noncomputable def readPayloadKind (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (group : parse.artifact.decls.Group) (index : Usize) (unsafeFlag partialFlag : Bool)
    (universeParams : alloc.vec.Vec U32) (typeRef : parse.artifact.wire.Row) (tag : U8) (ty : U32)
    (afterUnsafe afterFlags afterParams kindStart kindBody : parse.artifact.wire.Reader) :
    Result PayloadKindReadReturn := do
  match tag with
  | 0#uscalar => Result.ok (Sum.inl (kindBody, env.Kind.Axiom))
  | 1#uscalar => readPayloadDefinition block input unsafeFlag partialFlag kindBody
  | 2#uscalar => Result.ok (Sum.inl (kindBody, env.Kind.Opaque))
  | 3#uscalar => readPayloadInductive block kindBody
  | 4#uscalar => readPayloadConstructor block kindBody
  | 5#uscalar => readPayloadRecursor block input group index unsafeFlag partialFlag universeParams typeRef tag ty afterUnsafe afterFlags afterParams kindStart kindBody
  | 6#uscalar => readPayloadQuotient kindBody
  | _ =>
    do
    let e ←
      core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr
        "invalid kernel artifact declaration kind")
    Result.ok (Sum.inr (core.result.Result.Err e, kindBody))

private noncomputable def readPayloadFormerIdentity (block : parse.artifact.decls.BlockReader)
    (body : parse.artifact.wire.Reader) : Result PayloadIdentityReadReturn := do
  let (r7, reader9) ←
    parse.artifact.wire.Reader.u32 body
  match r7 with
  | core.result.Result.Ok val7 =>
    let i2 ← lift (UScalar.cast .Usize val7)
    let (r8, reader10) ←
      parse.artifact.wire.Reader.u32 reader9
    match r8 with
    | core.result.Result.Ok val8 =>
      let i3 ← lift (UScalar.cast .Usize val8)
      let (r9, reader11) ←
        parse.artifact.decls.BlockReader.names block
          reader10 true
      match r9 with
      | core.result.Result.Ok val9 =>
        let (r10, reader12) ←
          parse.artifact.decls.BlockReader.names
            block reader11 true
        match r10 with
        | core.result.Result.Ok val10 =>
          let (r11, reader13) ←
            parse.artifact.wire.Reader.u32 reader12
          match r11 with
          | core.result.Result.Ok val11 =>
            let i4 ←
              lift (UScalar.cast .Usize val11)
            let (r12, reader14) ←
              parse.artifact.wire.Reader.flag
                reader13
            match r12 with
            | core.result.Result.Ok val12 =>
              let (r13, reader15) ←
                parse.artifact.wire.Reader.flag
                  reader14
              match r13 with
              | core.result.Result.Ok val13 =>
                let (r14, reader16) ←
                  parse.artifact.wire.Reader.flag
                    reader15
                match r14 with
                | core.result.Result.Ok val14 =>
                  Result.ok (Sum.inl (reader16, some
                    (env.Identity.Inductive i2 i3
                    val9 val10 i4 val12 val13
                    val14)))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr
                    (core.result.Result.Err e,
                    reader16))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err
                  e, reader15))
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err
                e, reader14))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e,
              reader13))
        | core.result.Result.Err e =>
          Result.ok (Sum.inr (core.result.Result.Err e,
            reader12))
      | core.result.Result.Err e =>
        Result.ok (Sum.inr (core.result.Result.Err e,
          reader11))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e,
        reader10))
  | core.result.Result.Err e =>
    Result.ok (Sum.inr (core.result.Result.Err e,
      reader9))

noncomputable def readPayloadIdentity (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (tag : U8) (body : parse.artifact.wire.Reader) : Result PayloadIdentityReadReturn := do
  match tag with
  | 0#uscalar => Result.ok (Sum.inl (body, none))
  | 1#uscalar =>
    do
    let (r7, reader9) ←
      parse.artifact.wire.Reader.row body
    match r7 with
    | core.result.Result.Ok val7 =>
      let r8 ←
        parse.artifact.decls.BlockReader.term block
          input val7 false
      match r8 with
      | core.result.Result.Ok val8 =>
        Result.ok (Sum.inl (reader9, some (env.Identity.Body
          val8 false)))
      | core.result.Result.Err e =>
        Result.ok (Sum.inr (core.result.Result.Err e,
          reader9))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e,
        reader9))
  | 2#uscalar =>
    do
    let (r7, reader9) ←
      parse.artifact.wire.Reader.bytes body
        16#usize
    match r7 with
    | core.result.Result.Ok val7 =>
      let r8 ←
        core.array.TryFromArrayCopySlice.try_from
          16#usize core.marker.CopyU8 val7
      let r9 ←
        core.result.Result.map_err
          parse.artifact.decls.BlockReader.declaration.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorShared2Str
          r8 ()
      match r9 with
      | core.result.Result.Ok val8 =>
        let i2 ←
          lift (core.num.U128.from_le_bytes val8)
        Result.ok (Sum.inl (reader9, some
          (env.Identity.Theorem i2)))
      | core.result.Result.Err e =>
        let e1 ←
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
            e
        Result.ok (Sum.inr (core.result.Result.Err e1,
          reader9))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e,
        reader9))
  | 3#uscalar => readPayloadFormerIdentity block body
  | 4#uscalar =>
    do
    let (r7, reader9) ←
      parse.artifact.wire.Reader.row body
    match r7 with
    | core.result.Result.Ok val7 =>
      let r8 ←
        parse.artifact.decls.BlockReader.decl block
          val7 true
      match r8 with
      | core.result.Result.Ok val8 =>
        let (r9, reader10) ←
          parse.artifact.wire.Reader.u32 reader9
        match r9 with
        | core.result.Result.Ok val9 =>
          let i2 ← lift (UScalar.cast .Usize val9)
          let (r10, reader11) ←
            parse.artifact.wire.Reader.u32 reader10
          match r10 with
          | core.result.Result.Ok val10 =>
            let i3 ← lift (UScalar.cast .Usize val10)
            let (r11, reader12) ←
              parse.artifact.wire.Reader.flag
                reader11
            match r11 with
            | core.result.Result.Ok val11 =>
              Result.ok (Sum.inl (reader12, some
                (env.Identity.Constructor val8 i2 i3
                val11)))
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err e,
                reader12))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e,
              reader11))
        | core.result.Result.Err e =>
          Result.ok (Sum.inr (core.result.Result.Err e,
            reader10))
      | core.result.Result.Err e =>
        Result.ok (Sum.inr (core.result.Result.Err e,
          reader9))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e,
        reader9))
  | _ =>
    do
    let e ←
      core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr
        "invalid kernel artifact declaration identity")
    Result.ok (Sum.inr (core.result.Result.Err e, body))

noncomputable def approvePayloadKind (group : parse.artifact.decls.Group)
    (unsafeFlag partialFlag : Bool) (kind : env.Kind) (identity : Option env.Identity) :
    Result (env.Kind ⊕ (env.Kind × Bool)) := do
  match kind with
  | env.Kind.Axiom =>
    do
    let s6 : _root_.Sum _ (_root_.Sum _ (env.Kind ×
      Bool)) ←
      match identity with
      | none =>
        do
        let b4 ←
          parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
            group
            parse.artifact.decls.Group.BootstrapInductive
        if b4
        then Result.ok (Sum.inl ())
        else
          let b5 ←
            parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
              group
              parse.artifact.decls.Group.Single
          if b5
          then
            Result.ok (Sum.inr (Sum.inr (env.Kind.Axiom, ¬
              partialFlag)))
          else
            Result.ok (Sum.inr (Sum.inr (env.Kind.Axiom,
              false)))
      | some i2 =>
        do
        let s7 : _root_.Sum _ env.Kind ←
          match i2 with
          | env.Identity.Inductive _ _ _ _ _ _ _ b4
            =>
            if b4
            then
              do
              let b5 ←
                parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
                  group
                  parse.artifact.decls.Group.BootstrapInductive
              if b5
              then Result.ok (Sum.inl ())
              else Result.ok (Sum.inr env.Kind.Axiom)
            else Result.ok (Sum.inr env.Kind.Axiom)
          | env.Identity.Constructor _ _ _ b4 =>
            if b4
            then
              do
              let b5 ←
                parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
                  group
                  parse.artifact.decls.Group.BootstrapInductive
              if b5
              then Result.ok (Sum.inl ())
              else Result.ok (Sum.inr env.Kind.Axiom)
            else Result.ok (Sum.inr env.Kind.Axiom)
          | _ => Result.ok (Sum.inr env.Kind.Axiom)
        match s7 with
        | Sum.inl _ => Result.ok (Sum.inl ())
        | Sum.inr k => Result.ok (Sum.inr (Sum.inl k))
    match s6 with
    | Sum.inl _ =>
      if unsafeFlag
      then Result.ok (Sum.inr (env.Kind.Axiom, !partialFlag))
      else Result.ok (Sum.inr (env.Kind.Axiom, false))
    | Sum.inr s7 => Result.ok s7
  | env.Kind.Definition _ _ =>
    match identity with
    | none =>
      do
      let g ←
        parse.artifact.decls.Group.of kind unsafeFlag partialFlag
      let allowed ←
        parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
          group g
      Result.ok (Sum.inr (kind, allowed))
    | some _ => Result.ok (Sum.inl kind)
  | env.Kind.Opaque =>
    match identity with
    | none => Result.ok (Sum.inl env.Kind.Opaque)
    | some i2 =>
      match i2 with
      | env.Identity.Body _ _ =>
        do
        let b4 ←
          parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
            group parse.artifact.decls.Group.Single
        if b4
        then Result.ok (Sum.inr (env.Kind.Opaque, !partialFlag))
        else Result.ok (Sum.inr (env.Kind.Opaque, false))
      | env.Identity.Theorem _ =>
        do
        let b4 ←
          parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
            group parse.artifact.decls.Group.Single
        let allowed ←
          if b4
          then
            if partialFlag
            then Result.ok false
            else Result.ok (¬ unsafeFlag)
          else Result.ok false
        Result.ok (Sum.inr (env.Kind.Opaque, allowed))
      | _ => Result.ok (Sum.inl env.Kind.Opaque)
  | env.Kind.Inductive _ _ _ _ _ _ _ _ _ =>
    match identity with
    | none => Result.ok (Sum.inl kind)
    | some i2 =>
      match i2 with
      | env.Identity.Inductive _ _ _ _ _ _ _ _ =>
        do
        let b4 ←
          parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
            group
            parse.artifact.decls.Group.Inductive
        if b4
        then Result.ok (Sum.inr (kind, !partialFlag))
        else Result.ok (Sum.inr (kind, false))
      | _ => Result.ok (Sum.inl kind)
  | env.Kind.Constructor _ _ _ =>
    do
    let s6 ←
      match identity with
      | none => Result.ok (Sum.inl ())
      | some i2 =>
        match i2 with
        | env.Identity.Constructor _ _ _ _ =>
          Result.ok (Sum.inl ())
        | _ => Result.ok (Sum.inr kind)
    match s6 with
    | Sum.inl _ =>
      let b4 ←
        parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
          group
          parse.artifact.decls.Group.Inductive
      if b4
      then Result.ok (Sum.inr (kind, !partialFlag))
      else Result.ok (Sum.inr (kind, false))
    | Sum.inr k => Result.ok (Sum.inl k)
  | env.Kind.Recursor _ _ _ _ _ _ _ =>
    match identity with
    | none =>
      do
      let b4 ←
        parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
          group
          parse.artifact.decls.Group.Inductive
      if b4
      then Result.ok (Sum.inr (kind, !partialFlag))
      else Result.ok (Sum.inr (kind, false))
    | some _ => Result.ok (Sum.inl kind)
  | env.Kind.Quot _ =>
    match identity with
    | none =>
      do
      let b4 ←
        parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq
          group parse.artifact.decls.Group.Single
      let allowed ←
        if b4
        then if partialFlag
             then Result.ok false
             else Result.ok (¬ unsafeFlag)
        else Result.ok false
      Result.ok (Sum.inr (kind, allowed))
    | some _ => Result.ok (Sum.inl kind)

noncomputable def finishPayloadRead (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (group : parse.artifact.decls.Group) (index : Usize) (unsafeFlag partialFlag : Bool)
    (universeParams : alloc.vec.Vec U32) (ty : U32) (kind : env.Kind)
    (step : PayloadIdentityReadReturn) : Result DeclarationReadReturn := do
  match step with
  | .inl decoded =>
    let (reader9, identity) := decoded
    let o ← core.option.Option.as_ref identity
    let s5 ← approvePayloadKind group unsafeFlag partialFlag kind o
    let (kind1, allowed) ←
      match s5 with
      | Sum.inl kind2 => Result.ok (kind2, false)
      | Sum.inr p2 => Result.ok p2
    if allowed
    then
      let s6 := alloc.vec.Vec.deref universeParams
      let o1 ← core.option.Option.as_ref identity
      let b4 ←
        parse.artifact.decls.valid_universes input s6
          ty kind1 o1
      if b4
      then
        let i2 ←
          alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice
            Std.U32) block.rows.declarations index
        let o2 ←
          core.option.Option.map
            parse.artifact.decls.BlockReader.declaration.closure_1.Insts.CoreOpsFunctionFnOnceTupleIdentityArcIdentity
            identity ()
        Result.ok (core.result.Result.Ok
          {
            «name» := i2,
            params := universeParams,
            ty := ty,
            kind := kind1,
            unsafe_ := unsafeFlag,
            «partial» := partialFlag,
            identity := o2
          }, reader9)
      else
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
            (toStr
            "kernel artifact declaration contains a foreign universe parameter")
        Result.ok (core.result.Result.Err e, reader9)
    else
      let e ←
        core.convert.IntoFrom.into
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr
          "kernel artifact declaration doesn't match its block or identity")
      Result.ok (core.result.Result.Err e, reader9)
  | .inr stopped => Result.ok stopped

noncomputable def readPayloadAfterKind (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (group : parse.artifact.decls.Group) (index : Usize) (unsafeFlag partialFlag : Bool)
    (universeParams : alloc.vec.Vec U32) (ty : U32)
    (step : PayloadKindReadReturn) : Result DeclarationReadReturn := do
  match step with
  | .inl decoded =>
    let (identityStart, kind) := decoded
    let (tag, body) ← identityStart.byte
    match tag with
    | .Ok tag =>
      let identity ← readPayloadIdentity block input tag body
      finishPayloadRead block input group index unsafeFlag partialFlag universeParams ty kind identity
    | .Err err => Result.ok (.Err err, body)
  | .inr stopped => Result.ok stopped

private theorem payload_wire_bind {α β : Type} {field : Leap.EndStatement.ModuleWire.Field α}
    {rest : α → Leap.EndStatement.ModuleWire.Field β}
    {start middle tail : WireBytes} {value : α} {out : β}
    (read : reads field start value middle) (next : reads (rest value) middle out tail) :
    reads (field >>= rest) start out tail := by
  simp only [reads] at read next ⊢
  simp only [Bind.bind, StateT.bind, read, Option.bind_some]
  exact next

private theorem read_inductive_kind_wire {start body afterParams afterIndices afterCtors afterRecursive
    afterReflexive afterNested afterAll afterResult tail : WireBytes}
    {params indices nested : Nat} {ctors all : List WireRow} {recursive reflexive : Bool}
    {result index : WireRow}
    (readTag : reads readByte start 3 body)
    (readParams : reads readU32 body params afterParams)
    (readIndices : reads readU32 afterParams indices afterIndices)
    (readCtors : reads (readVec 8 readRow) afterIndices ctors afterCtors)
    (readRecursive : reads readFlag afterCtors recursive afterRecursive)
    (readReflexive : reads readFlag afterRecursive reflexive afterReflexive)
    (readNested : reads readU32 afterReflexive nested afterNested)
    (readAll : reads (readVec 8 readRow) afterNested all afterAll)
    (readResult : reads readRow afterAll result afterResult)
    (readIndex : reads readRow afterResult index tail) :
    reads readKind start (.inductive params indices ctors recursive reflexive nested all result index) tail := by
  unfold readKind
  apply payload_wire_bind readTag
  apply payload_wire_bind readParams
  apply payload_wire_bind readIndices
  apply payload_wire_bind readCtors
  apply payload_wire_bind readRecursive
  apply payload_wire_bind readReflexive
  apply payload_wire_bind readNested
  apply payload_wire_bind readAll
  apply payload_wire_bind readResult
  apply payload_wire_bind readIndex
  rfl

private theorem read_recursor_kind_wire {start body afterParams afterIndices afterMotives afterMinors
    afterK afterOwner afterCount tail : WireBytes}
    {params indices motives minors count : Nat} {k : Bool} {owner : WireRow} {rules : List RuleRec}
    (readTag : reads readByte start 5 body)
    (readParams : reads readU32 body params afterParams)
    (readIndices : reads readU32 afterParams indices afterIndices)
    (readMotives : reads readU32 afterIndices motives afterMotives)
    (readMinors : reads readU32 afterMotives minors afterMinors)
    (readK : reads readFlag afterMinors k afterK)
    (readOwner : reads readRow afterK owner afterOwner)
    (readCountField : reads (readCount 20) afterOwner count afterCount)
    (readRules : reads (readMany count readRule) afterCount rules tail) :
    reads readKind start (.recursor params indices motives minors k owner rules) tail := by
  unfold readKind readVec
  apply payload_wire_bind readTag
  apply payload_wire_bind readParams
  apply payload_wire_bind readIndices
  apply payload_wire_bind readMotives
  apply payload_wire_bind readMinors
  apply payload_wire_bind readK
  apply payload_wire_bind readOwner
  rw [bind_assoc]
  apply payload_wire_bind readCountField
  apply payload_wire_bind readRules
  rfl

private theorem read_former_identity_wire {start body afterParams afterIndices afterCtors afterAll afterNested
    afterRecursive afterReflexive tail : WireBytes}
    {params indices nested : Nat} {ctors all : List WireRow} {recursive reflexive unsafeFlag : Bool}
    (readTag : reads readByte start 3 body)
    (readParams : reads readU32 body params afterParams)
    (readIndices : reads readU32 afterParams indices afterIndices)
    (readCtors : reads (readVec 8 readRow) afterIndices ctors afterCtors)
    (readAll : reads (readVec 8 readRow) afterCtors all afterAll)
    (readNested : reads readU32 afterAll nested afterNested)
    (readRecursive : reads readFlag afterNested recursive afterRecursive)
    (readReflexive : reads readFlag afterRecursive reflexive afterReflexive)
    (readUnsafe : reads readFlag afterReflexive unsafeFlag tail) :
    reads readIdentity start (.former params indices ctors all nested recursive reflexive unsafeFlag) tail := by
  unfold readIdentity
  apply payload_wire_bind readTag
  apply payload_wire_bind readParams
  apply payload_wire_bind readIndices
  apply payload_wire_bind readCtors
  apply payload_wire_bind readAll
  apply payload_wire_bind readNested
  apply payload_wire_bind readRecursive
  apply payload_wire_bind readReflexive
  apply payload_wire_bind readUnsafe
  rfl

private theorem read_payload_definition_kind
    {block : parse.artifact.decls.BlockReader} {input : parse.Input} {unsafeFlag partialFlag : Bool}
    {kindStart kindBody identityStart : parse.artifact.wire.Reader} {physicalKind : env.Kind}
    (kindAt : kindStart.byte = Result.ok (.Ok 1#u8, kindBody))
    (readKindAt : readPayloadDefinition block input unsafeFlag partialFlag kindBody =
      Result.ok (.inl (identityStart, physicalKind))) :
    ∃ rec, reads readKind (remainingBytes kindStart) rec (remainingBytes identityStart) ∧
      PayloadKindRead block.rows block.imported rec physicalKind ∧
      PayloadTermReads block input physicalKind := by
  unfold readPayloadDefinition at readKindAt
  have tagWire := reader_byte_fields kindAt
  simp only [reads] at tagWire
  read_payload_field readKindAt as body, bodyAt
  obtain ⟨permitted, _, readKindAt⟩ := bind_eq_ok readKindAt
  resolve_payload_field readKindAt as value, valueAt
  read_payload_field readKindAt as hint, hintAt
  have bodyWire := readRow_of_raw (reader_row_fields bodyAt)
  have hintWire := reader_byte_fields hintAt
  have bodyResolved : WireRefResolves block.rows block.imported .Terms (wireRow body) value :=
    ⟨body, rfl, (block_term_fields valueAt).1⟩
  simp only [reads] at hintWire
  split at readKindAt
  · cases Result.ok_injective readKindAt
    exact ⟨.definition (wireRow body) .opaque,
      by simp [reads, readKind, readHint, Bind.bind, StateT.bind, Pure.pure,
        StateT.pure, payload_wire_tags, tagWire, bodyWire, hintWire],
      ⟨bodyResolved, trivial⟩, ⟨body, permitted, valueAt⟩⟩
  · cases Result.ok_injective readKindAt
    exact ⟨.definition (wireRow body) .abbrev,
      by simp [reads, readKind, readHint, Bind.bind, StateT.bind, Pure.pure,
        StateT.pure, payload_wire_tags, tagWire, bodyWire, hintWire],
      ⟨bodyResolved, trivial⟩, ⟨body, permitted, valueAt⟩⟩
  · read_payload_field readKindAt as priority, priorityAt
    cases Result.ok_injective readKindAt
    have priorityWire := reader_u32_fields priorityAt
    simp only [reads] at priorityWire
    exact ⟨.definition (wireRow body) (.regular priority.val),
      by simp [reads, readKind, readHint, Bind.bind, StateT.bind, Pure.pure,
        StateT.pure, payload_wire_tags, tagWire, bodyWire, hintWire, priorityWire],
      ⟨bodyResolved, rfl⟩, ⟨body, permitted, valueAt⟩⟩
  · obtain ⟨_, _, readKindAt⟩ := bind_eq_ok readKindAt
    cases Result.ok_injective readKindAt

private theorem read_payload_inductive_kind
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {kindStart kindBody identityStart : parse.artifact.wire.Reader} {physicalKind : env.Kind}
    (kindAt : kindStart.byte = Result.ok (.Ok 3#u8, kindBody))
    (readKindAt : readPayloadInductive block kindBody =
      Result.ok (.inl (identityStart, physicalKind))) :
    ∃ rec, reads readKind (remainingBytes kindStart) rec (remainingBytes identityStart) ∧
      PayloadKindRead block.rows block.imported rec physicalKind ∧
      PayloadTermReads block input physicalKind := by
  unfold readPayloadInductive at readKindAt
  have tagWire := reader_byte_fields kindAt
  read_payload_field readKindAt as params, paramsAt
  read_payload_field readKindAt as indices, indicesAt
  read_payload_field readKindAt as ctors, ctorsAt
  read_payload_field readKindAt as recursive, recursiveAt
  read_payload_field readKindAt as reflexive, reflexiveAt
  read_payload_field readKindAt as nested, nestedAt
  read_payload_field readKindAt as all, allAt
  read_payload_field readKindAt as resultRef, resultAt
  resolve_payload_field readKindAt as result, resultResolved
  read_payload_field readKindAt as indexRef, indexAt
  resolve_payload_field readKindAt as indexLevel, indexResolved
  cases Result.ok_injective readKindAt
  obtain ⟨ctorRefs, ctorWire, ctorReads, ctorVals⟩ := read_payload_names ctorsAt
  obtain ⟨allRefs, allWire, allReads, allVals⟩ := read_payload_names allAt
  have paramsWire := reader_u32_fields paramsAt
  have indicesWire := reader_u32_fields indicesAt
  have nestedWire := reader_u32_fields nestedAt
  have recursiveWire := reader_flag_fields recursiveAt
  have reflexiveWire := reader_flag_fields reflexiveAt
  have resultWire := readRow_of_raw (reader_row_fields resultAt)
  have indexWire := readRow_of_raw (reader_row_fields indexAt)
  refine ⟨.inductive params.val indices.val (ctorRefs.map (wireRow ∘ Prod.fst))
    recursive reflexive nested.val (allRefs.map (wireRow ∘ Prod.fst))
    (wireRow resultRef) (wireRow indexRef), ?_, ?_, trivial⟩
  · exact read_inductive_kind_wire tagWire paramsWire indicesWire ctorWire recursiveWire
      reflexiveWire nestedWire allWire resultWire indexWire
  · refine ⟨(cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val indices).symm,
      rfl, rfl, (cast_u32_to_usize_val nested).symm, ?_, ?_,
      ⟨resultRef, rfl, resultResolved⟩, ⟨indexRef, rfl, indexResolved⟩⟩
    · rw [ctorVals]
      exact forall2_wireRefResolves_of_payloadNames ctorReads
    · rw [allVals]
      exact forall2_wireRefResolves_of_payloadNames allReads

private theorem read_payload_constructor_kind
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {kindStart kindBody identityStart : parse.artifact.wire.Reader} {physicalKind : env.Kind}
    (kindAt : kindStart.byte = Result.ok (.Ok 4#u8, kindBody))
    (readKindAt : readPayloadConstructor block kindBody =
      Result.ok (.inl (identityStart, physicalKind))) :
    ∃ rec, reads readKind (remainingBytes kindStart) rec (remainingBytes identityStart) ∧
      PayloadKindRead block.rows block.imported rec physicalKind ∧
      PayloadTermReads block input physicalKind := by
  unfold readPayloadConstructor at readKindAt
  have tagWire := reader_byte_fields kindAt
  simp only [reads] at tagWire
  read_payload_field readKindAt as owner, ownerAt
  resolve_payload_field readKindAt as ownerKey, ownerResolved
  read_payload_field readKindAt as params, paramsAt
  read_payload_field readKindAt as fields, fieldsAt
  cases Result.ok_injective readKindAt
  have ownerWire := readRow_of_raw (reader_row_fields ownerAt)
  have paramsWire := reader_u32_fields paramsAt
  have fieldsWire := reader_u32_fields fieldsAt
  simp only [reads] at paramsWire fieldsWire
  refine ⟨.ctor (wireRow owner) params.val fields.val, ?_, ?_⟩
  · simp [reads, readKind, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
      tagWire, ownerWire, paramsWire, fieldsWire]
  · exact ⟨⟨⟨owner, rfl, (block_decl_fields ownerResolved).1⟩,
      (cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val fields).symm⟩, trivial⟩

private theorem read_payload_recursor_kind
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {index : Usize} {unsafeFlag partialFlag : Bool}
    {params : alloc.vec.Vec U32} {typeRef : parse.artifact.wire.Row} {tag : U8} {ty : U32}
    {afterUnsafe afterFlags afterParams : parse.artifact.wire.Reader}
    {kindStart kindBody identityStart : parse.artifact.wire.Reader} {physicalKind : env.Kind}
    (kindAt : kindStart.byte = Result.ok (.Ok 5#u8, kindBody))
    (readKindAt : readPayloadRecursor block input group index unsafeFlag partialFlag params typeRef tag ty afterUnsafe afterFlags afterParams kindStart kindBody =
      Result.ok (.inl (identityStart, physicalKind))) :
    ∃ rec, reads readKind (remainingBytes kindStart) rec (remainingBytes identityStart) ∧
      PayloadKindRead block.rows block.imported rec physicalKind ∧
      PayloadTermReads block input physicalKind := by
  unfold readPayloadRecursor at readKindAt
  have tagWire := reader_byte_fields kindAt
  read_payload_field readKindAt as params, paramsAt
  read_payload_field readKindAt as indices, indicesAt
  read_payload_field readKindAt as motives, motivesAt
  read_payload_field readKindAt as minors, minorsAt
  read_payload_field readKindAt as k, kAt
  read_payload_field readKindAt as owner, ownerAt
  resolve_payload_field readKindAt as ownerKey, ownerResolved
  read_payload_field readKindAt as count, countAt
  obtain ⟨rules, rulesAt, readKindAt⟩ := bind_eq_ok readKindAt
  cases rules with
  | inl stopped => cases Result.ok_injective readKindAt
  | inr completed =>
    rcases completed with ⟨_, _, _, _, _, _, _, _⟩
    cases Result.ok_injective readKindAt
    obtain ⟨hnp, hni, hnm, hnn, hk, hind, records, len, ruleWire, ruleReads, ruleVals⟩ :=
      read_rule_payloads_header rulesAt
    have counted := reader_count_fields (by decide : 0 < (20#usize).val) countAt
    have paramsWire := reader_u32_fields paramsAt
    have indicesWire := reader_u32_fields indicesAt
    have motivesWire := reader_u32_fields motivesAt
    have minorsWire := reader_u32_fields minorsAt
    have kWire := reader_flag_fields kAt
    have ownerWire := readRow_of_raw (reader_row_fields ownerAt)
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at len
    refine ⟨.recursor params.val indices.val motives.val minors.val k (wireRow owner)
      (records.map Prod.fst), ?_, ?_, ?_⟩
    · exact read_recursor_kind_wire tagWire paramsWire indicesWire motivesWire minorsWire kWire ownerWire
        counted (len ▸ ruleWire)
    · refine ⟨by rw [hnp]; exact (cast_u32_to_usize_val params).symm,
        by rw [hni]; exact (cast_u32_to_usize_val indices).symm,
        by rw [hnm]; exact (cast_u32_to_usize_val motives).symm,
        by rw [hnn]; exact (cast_u32_to_usize_val minors).symm, hk.symm,
        ⟨owner, rfl, hind ▸ (block_decl_fields ownerResolved).1⟩, ?_⟩
      rw [ruleVals]
      simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append]
      exact forall2_payloadRuleRead ruleReads
    · intro rule mem
      rw [ruleVals] at mem
      simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at mem
      obtain ⟨record, found, rfl⟩ := List.mem_map.mp mem
      obtain ⟨_, rhs, _, _, _, _, read⟩ := ruleReads record found
      exact ⟨rhs, read⟩

private theorem read_payload_quotient_kind
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {kindStart kindBody identityStart : parse.artifact.wire.Reader} {physicalKind : env.Kind}
    (kindAt : kindStart.byte = Result.ok (.Ok 6#u8, kindBody))
    (readKindAt : readPayloadQuotient kindBody =
      Result.ok (.inl (identityStart, physicalKind))) :
    ∃ rec, reads readKind (remainingBytes kindStart) rec (remainingBytes identityStart) ∧
      PayloadKindRead block.rows block.imported rec physicalKind ∧
      PayloadTermReads block input physicalKind := by
  unfold readPayloadQuotient at readKindAt
  have tagWire := reader_byte_fields kindAt
  simp only [reads] at tagWire
  read_payload_field readKindAt as quotientKind, quotientAt
  obtain ⟨isType, tested, readKindAt⟩ := bind_eq_ok readKindAt
  obtain ⟨accepted, alternatives, readKindAt⟩ := bind_eq_ok readKindAt
  simp only [Leap.Refinement.Models.str_partialEq_spec] at tested
  rw [← Result.ok_injective tested] at alternatives
  split at readKindAt
  · have okKind : accepted = true := by assumption
    rw [okKind] at alternatives
    have shape := quotient_kind_text quotientKind (by
      simpa only [Leap.Refinement.Models.str_partialEq_spec, bind_ok] using alternatives)
    obtain ⟨strVal, strAt, readKindAt⟩ := bind_eq_ok readKindAt
    cases Result.ok_injective readKindAt
    rcases shape with rfl | rfl | rfl | rfl
    · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
      simp only [quotient_wire_strings, Option.some.injEq] at text
      subst spelling
      simp only [reads] at bytes
      have hStr : strVal = "type" := Result.ok_injective
        (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.1))
      exact ⟨.quotient .type, by simp [reads, readKind, readQuotKind, Bind.bind,
        StateT.bind, Pure.pure, StateT.pure, tagWire, bytes], hStr, trivial⟩
    · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
      simp only [quotient_wire_strings, Option.some.injEq] at text
      subst spelling
      simp only [reads] at bytes
      have hStr : strVal = "ctor" := Result.ok_injective
        (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.2.1))
      exact ⟨.quotient .ctor, by simp [reads, readKind, readQuotKind, Bind.bind,
        StateT.bind, Pure.pure, StateT.pure, tagWire, bytes], hStr, trivial⟩
    · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
      simp only [quotient_wire_strings, Option.some.injEq] at text
      subst spelling
      simp only [reads] at bytes
      have hStr : strVal = "lift" := Result.ok_injective
        (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.2.2.1))
      exact ⟨.quotient .lift, by simp [reads, readKind, readQuotKind, Bind.bind,
        StateT.bind, Pure.pure, StateT.pure, tagWire, bytes], hStr, trivial⟩
    · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
      simp only [quotient_wire_strings, Option.some.injEq] at text
      subst spelling
      simp only [reads] at bytes
      have hStr : strVal = "ind" := Result.ok_injective
        (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.2.2.2))
      exact ⟨.quotient .ind, by simp [reads, readKind, readQuotKind, Bind.bind,
        StateT.bind, Pure.pure, StateT.pure, tagWire, bytes], hStr, trivial⟩
  · obtain ⟨_, _, readKindAt⟩ := bind_eq_ok readKindAt
    cases Result.ok_injective readKindAt

private theorem read_payload_kind_decoded
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {index : Usize} {unsafeFlag partialFlag : Bool}
    {params : alloc.vec.Vec U32} {typeRef : parse.artifact.wire.Row} {tag : U8} {ty : U32}
    {afterUnsafe afterFlags afterParams kindStart kindBody identityStart : parse.artifact.wire.Reader}
    {physicalKind : env.Kind}
    (kindAt : kindStart.byte = Result.ok (.Ok tag, kindBody))
    (readKindAt : readPayloadKind block input group index unsafeFlag partialFlag params typeRef tag ty
      afterUnsafe afterFlags afterParams kindStart kindBody = Result.ok (.inl (identityStart, physicalKind))) :
    ∃ rec, reads readKind (remainingBytes kindStart) rec (remainingBytes identityStart) ∧
      PayloadKindRead block.rows block.imported rec physicalKind ∧
      PayloadTermReads block input physicalKind := by
  unfold readPayloadKind at readKindAt
  have tagWire := reader_byte_fields kindAt
  simp only [reads] at tagWire
  split at readKindAt
  · cases Result.ok_injective readKindAt
    exact ⟨.axiom, by simp [reads, readKind, Bind.bind, StateT.bind,
      Pure.pure, StateT.pure, payload_wire_tags, tagWire], trivial, trivial⟩
  · exact read_payload_definition_kind kindAt readKindAt
  · cases Result.ok_injective readKindAt
    exact ⟨.opaque, by simp [reads, readKind, Bind.bind, StateT.bind,
      Pure.pure, StateT.pure, payload_wire_tags, tagWire], trivial, trivial⟩
  · exact read_payload_inductive_kind kindAt readKindAt
  · exact read_payload_constructor_kind kindAt readKindAt
  · exact read_payload_recursor_kind kindAt readKindAt
  · exact read_payload_quotient_kind kindAt readKindAt
  · obtain ⟨_, _, readKindAt⟩ := bind_eq_ok readKindAt
    cases Result.ok_injective readKindAt

private theorem read_payload_kind_no_early_success
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {index : Usize} {unsafeFlag partialFlag : Bool}
    {params : alloc.vec.Vec U32} {typeRef : parse.artifact.wire.Row} {tag : U8} {ty : U32}
    {afterUnsafe afterFlags afterParams kindStart kindBody tail : parse.artifact.wire.Reader} {row : env.Decl}
    (readKindAt : readPayloadKind block input group index unsafeFlag partialFlag params typeRef tag ty
      afterUnsafe afterFlags afterParams kindStart kindBody = Result.ok (.inr (.Ok row, tail))) : False := by
  unfold readPayloadKind at readKindAt
  split at readKindAt
  · cases Result.ok_injective readKindAt
  · unfold readPayloadDefinition at readKindAt
    reject_replay readKindAt
  · cases Result.ok_injective readKindAt
  · unfold readPayloadInductive at readKindAt
    reject_replay readKindAt
  · unfold readPayloadConstructor at readKindAt
    reject_replay readKindAt
  · unfold readPayloadRecursor at readKindAt
    reject_replay readKindAt
    cases Result.ok_injective readKindAt
    exact declaration_loop_not_ok block row tail _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · unfold readPayloadQuotient at readKindAt
    reject_replay readKindAt
  · obtain ⟨err, errAt, readKindAt⟩ := bind_eq_ok readKindAt
    cases Result.ok_injective readKindAt


private theorem read_payload_former_identity_decoded
    {block : parse.artifact.decls.BlockReader}
    {identityStart identityBody identityEnd : parse.artifact.wire.Reader} {identity : Option env.Identity}
    (tagAt : identityStart.byte = Result.ok (.Ok 3#u8, identityBody))
    (readIdAt : readPayloadFormerIdentity block identityBody = Result.ok (.inl (identityEnd, identity))) :
    ∃ rec, reads readIdentity (remainingBytes identityStart) rec (remainingBytes identityEnd) ∧
      PayloadIdentityRead block.rows block.imported rec (identity.map alloc.sync.Arc.new) := by
  unfold readPayloadFormerIdentity at readIdAt
  have tagWire := reader_byte_fields tagAt
  read_payload_field readIdAt as params, paramsAt
  read_payload_field readIdAt as indices, indicesAt
  read_payload_field readIdAt as ctors, ctorsAt
  read_payload_field readIdAt as all, allAt
  read_payload_field readIdAt as nested, nestedAt
  read_payload_field readIdAt as recursive, recursiveAt
  read_payload_field readIdAt as reflexive, reflexiveAt
  read_payload_field readIdAt as unsafeFlag, unsafeAt
  cases Result.ok_injective readIdAt
  obtain ⟨ctorRefs, ctorWire, ctorReads, ctorVals⟩ := read_payload_names ctorsAt
  obtain ⟨allRefs, allWire, allReads, allVals⟩ := read_payload_names allAt
  have paramsWire := reader_u32_fields paramsAt
  have indicesWire := reader_u32_fields indicesAt
  have nestedWire := reader_u32_fields nestedAt
  have recursiveWire := reader_flag_fields recursiveAt
  have reflexiveWire := reader_flag_fields reflexiveAt
  have unsafeWire := reader_flag_fields unsafeAt
  refine ⟨.former params.val indices.val (ctorRefs.map (wireRow ∘ Prod.fst))
    (allRefs.map (wireRow ∘ Prod.fst)) nested.val recursive reflexive unsafeFlag, ?_, ?_⟩
  · exact read_former_identity_wire tagWire paramsWire indicesWire ctorWire allWire nestedWire
      recursiveWire reflexiveWire unsafeWire
  · refine ⟨_, _, _, _, _, _, _, _, rfl,
      (cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val indices).symm,
      (cast_u32_to_usize_val nested).symm, rfl, rfl, rfl, ?_, ?_⟩
    · rw [ctorVals]
      exact forall2_wireRefResolves_of_payloadNames ctorReads
    · rw [allVals]
      exact forall2_wireRefResolves_of_payloadNames allReads

private theorem read_payload_identity_decoded
    {block : parse.artifact.decls.BlockReader} {input : parse.Input} {tag : U8}
    {identityStart identityBody identityEnd : parse.artifact.wire.Reader} {identity : Option env.Identity}
    (tagAt : identityStart.byte = Result.ok (.Ok tag, identityBody))
    (readIdAt : readPayloadIdentity block input tag identityBody = Result.ok (.inl (identityEnd, identity))) :
    ∃ rec, reads readIdentity (remainingBytes identityStart) rec (remainingBytes identityEnd) ∧
      PayloadIdentityRead block.rows block.imported rec (identity.map alloc.sync.Arc.new) := by
  unfold readPayloadIdentity at readIdAt
  have tagWire := reader_byte_fields tagAt
  simp only [reads] at tagWire
  split at readIdAt
  · cases Result.ok_injective readIdAt
    exact ⟨.absent, by simp [reads, readIdentity, Bind.bind, StateT.bind,
      Pure.pure, StateT.pure, payload_wire_tags, tagWire], trivial⟩
  · read_payload_field readIdAt as body, bodyAt
    resolve_payload_field readIdAt as term, termAt
    cases Result.ok_injective readIdAt
    have bodyWire := readRow_of_raw (reader_row_fields bodyAt)
    exact ⟨.opaqueBody (wireRow body), by simp [reads, readIdentity, Bind.bind,
      StateT.bind, Pure.pure, StateT.pure, payload_wire_tags, tagWire, bodyWire],
      ⟨term, rfl, ⟨body, rfl, (block_term_fields termAt).1⟩⟩⟩
  · read_payload_field readIdAt as bytes, bytesAt
    obtain ⟨array, arrayAt, readIdAt⟩ := bind_eq_ok readIdAt
    obtain ⟨converted, convertedAt, readIdAt⟩ := bind_eq_ok readIdAt
    cases converted with
    | Err _ =>
      unpack_replay readIdAt
      obtain ⟨_, _, readIdAt⟩ := bind_eq_ok readIdAt
      cases Result.ok_injective readIdAt
    | Ok native =>
      unpack_replay readIdAt
      cases Result.ok_injective readIdAt
      have fingerprint := reader_bytes_fields bytesAt
      change takeBytes 16 (remainingBytes identityBody) =
        some (bytes.val.map (fun b => UInt8.ofNat b.val), remainingBytes identityEnd)
        at fingerprint
      have hArrayOk : array = .Ok native := by
        unfold core.result.Result.map_err at convertedAt
        cases array with
        | Ok v =>
          cases Result.ok_injective convertedAt
          rfl
        | Err e =>
          obtain ⟨_, _, hErr⟩ := bind_eq_ok convertedAt
          cases Result.ok_injective hErr
      subst hArrayOk
      have hNativeVal : native.val = bytes.val := by
        unfold core.array.TryFromArrayCopySlice.try_from at arrayAt
        split at arrayAt
        · cases core.result.Result.Ok.inj (Result.ok_injective arrayAt)
          exact Array.from_val _ _
        · cases Result.ok_injective arrayAt
      exact ⟨.theoremFingerprint (leValue (bytes.val.map fun b => UInt8.ofNat b.val)),
        by simp [reads, readIdentity, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
          payload_wire_tags, tagWire, fingerprint],
        ⟨core.num.U128.from_le_bytes native, rfl,
          by rw [u128_from_le_bytes_val, hNativeVal]⟩⟩
  · exact read_payload_former_identity_decoded tagAt readIdAt
  · read_payload_field readIdAt as parent, parentAt
    resolve_payload_field readIdAt as member, memberAt
    read_payload_field readIdAt as params, paramsAt
    read_payload_field readIdAt as fields, fieldsAt
    read_payload_field readIdAt as unsafeFlag, unsafeAt
    cases Result.ok_injective readIdAt
    have parentWire := readRow_of_raw (reader_row_fields parentAt)
    have paramsWire := reader_u32_fields paramsAt
    have fieldsWire := reader_u32_fields fieldsAt
    have unsafeWire := reader_flag_fields unsafeAt
    simp only [reads] at parentWire paramsWire fieldsWire unsafeWire
    refine ⟨.ctor (wireRow parent) params.val fields.val unsafeFlag, ?_, ?_⟩
    · simp [reads, readIdentity, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
        payload_wire_tags, tagWire, parentWire, paramsWire, fieldsWire, unsafeWire]
    · exact ⟨member, _, _, unsafeFlag, rfl,
        ⟨parent, rfl, (block_decl_fields memberAt).1⟩,
        (cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val fields).symm, rfl⟩
  · obtain ⟨_, _, readIdAt⟩ := bind_eq_ok readIdAt
    cases Result.ok_injective readIdAt

private theorem read_payload_identity_no_early_success
    {block : parse.artifact.decls.BlockReader} {input : parse.Input} {tag : U8}
    {identityBody tail : parse.artifact.wire.Reader} {row : env.Decl}
    (readIdAt : readPayloadIdentity block input tag identityBody = Result.ok (.inr (.Ok row, tail))) : False := by
  unfold readPayloadIdentity at readIdAt
  split at readIdAt
  · cases Result.ok_injective readIdAt
  · reject_replay readIdAt
  · reject_replay readIdAt
  · unfold readPayloadFormerIdentity at readIdAt
    reject_replay readIdAt
  · reject_replay readIdAt
  · obtain ⟨err, errAt, readIdAt⟩ := bind_eq_ok readIdAt
    cases Result.ok_injective readIdAt

private theorem approve_payload_kind_fields
    {group : parse.artifact.decls.Group} {unsafeFlag partialFlag : Bool}
    {physicalKind storedKind : env.Kind} {idRef : Option env.Identity} {allowed : Bool}
    (acceptedAt : approvePayloadKind group unsafeFlag partialFlag physicalKind idRef =
      Result.ok (.inr (storedKind, allowed))) :
    storedKind = physicalKind ∧
    (partialFlag = true → allowed = true → ∃ value hints, storedKind = .Definition value hints) ∧
    (∀ tag, storedKind = .Quot tag → allowed = true →
      group = .Single ∧ unsafeFlag = false ∧ partialFlag = false ∧ idRef = none) := by
  have kindEq : storedKind = physicalKind := by
    unfold approvePayloadKind at acceptedAt
    cases physicalKind <;> unwind acceptedAt
    all_goals cases Result.ok_injective acceptedAt
    all_goals rfl
  refine ⟨kindEq, ?_, ?_⟩
  · intro isPartial admitted
    subst partialFlag
    unfold approvePayloadKind at acceptedAt
    cases physicalKind <;>
      simp only [↓reduceIte, not_true_eq_false, decide_false] at acceptedAt <;>
      unwind acceptedAt
    all_goals cases Result.ok_injective acceptedAt
    all_goals first | exact ⟨_, _, rfl⟩ | contradiction
  · intro tag quotient admitted
    rw [← kindEq, quotient, admitted] at acceptedAt
    unfold approvePayloadKind at acceptedAt
    cases idRef with
    | some identity => cases Result.ok_injective acceptedAt
    | none =>
      obtain ⟨single, singleAt, acceptedAt⟩ := bind_eq_ok acceptedAt
      cases single <;> cases partialFlag <;> cases unsafeFlag <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true] at acceptedAt <;>
        try exact False.elim (Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj (Result.ok_injective acceptedAt))))
      exact ⟨group_eq_single singleAt, rfl, rfl, rfl⟩

private theorem finish_payload_read_fields
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {index : Usize}
    {unsafeFlag partialFlag : Bool} {params : alloc.vec.Vec U32} {ty : U32} {physicalKind : env.Kind}
    {identity : Option env.Identity} {identityEnd tail : parse.artifact.wire.Reader} {row : env.Decl}
    (call : finishPayloadRead block input group index unsafeFlag partialFlag params ty physicalKind
      (.inl (identityEnd, identity)) = Result.ok (.Ok row, tail)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.rows.declarations index =
      Result.ok row.name ∧ row.params = params ∧ row.ty = ty ∧ row.unsafe_ = unsafeFlag ∧
    row.«partial» = partialFlag ∧
    (row.«partial» = true → ∃ value hints, row.kind = .Definition value hints) ∧
    row.kind = physicalKind ∧ row.identity = identity.map alloc.sync.Arc.new ∧ tail = identityEnd ∧
    (∀ tag, row.kind = .Quot tag →
      group = .Single ∧ row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none) := by
  unfold finishPayloadRead at call
  dsimp! only at call
  obtain ⟨idRef, idRefAt, call⟩ := bind_eq_ok call
  obtain ⟨accepted, acceptedAt, call⟩ := bind_eq_ok call
  cases accepted with
  | inl denied =>
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨err, errAt, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  | inr approved =>
    rcases approved with ⟨storedKind, allowed⟩
    obtain ⟨kindEq, definition, quotient⟩ := approve_payload_kind_fields acceptedAt
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at call
    by_cases permitted : allowed = true
    · rw [ite_eq_left permitted] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨universeOK, universeAt, call⟩ := bind_eq_ok call
      by_cases supported : universeOK = true
      · rw [ite_eq_left supported] at call
        obtain ⟨key, keyAt, call⟩ := bind_eq_ok call
        obtain ⟨mappedId, mappedIdAt, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have idEq := option_map_arc_identity mappedIdAt
        refine ⟨keyAt, rfl, rfl, rfl, rfl, fun isPartial => definition isPartial permitted,
          kindEq, idEq, rfl, ?_⟩
        intro tag tagged
        obtain ⟨one, safe, total, absent⟩ := quotient tag tagged permitted
        have identityEq : identity = none := Result.ok_injective (idRefAt.trans (congrArg Result.ok absent))
        exact ⟨one, safe, total, idEq.trans (by simp only [identityEq, Option.map_none])⟩
      · rw [ite_eq_right supported] at call
        obtain ⟨err, errAt, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
    · rw [ite_eq_right permitted] at call
      obtain ⟨err, errAt, call⟩ := bind_eq_ok call
      cases Result.ok_injective call

private theorem read_payload_after_kind_fields
    {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {index : Usize} {unsafeFlag partialFlag : Bool}
    {params : alloc.vec.Vec U32} {typeRef : parse.artifact.wire.Row} {tag : U8} {ty : U32}
    {afterUnsafe afterFlags afterParams kindStart kindBody tail : parse.artifact.wire.Reader}
    {step : PayloadKindReadReturn} {row : env.Decl}
    (kindAt : kindStart.byte = Result.ok (.Ok tag, kindBody))
    (readKindAt : readPayloadKind block input group index unsafeFlag partialFlag params typeRef tag ty
      afterUnsafe afterFlags afterParams kindStart kindBody = Result.ok step)
    (call : readPayloadAfterKind block input group index unsafeFlag partialFlag params ty step =
      Result.ok (.Ok row, tail)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.rows.declarations index =
      Result.ok row.name ∧ row.params = params ∧ row.ty = ty ∧ row.unsafe_ = unsafeFlag ∧
    row.«partial» = partialFlag ∧
    (row.«partial» = true → ∃ value hints, row.kind = .Definition value hints) ∧
    ∃ (identityStart : parse.artifact.wire.Reader) (kind : KindRec) (identity : IdentityRec),
      reads readKind (remainingBytes kindStart) kind (remainingBytes identityStart) ∧
      reads readIdentity (remainingBytes identityStart) identity (remainingBytes tail) ∧
      PayloadKindRead block.rows block.imported kind row.kind ∧
      PayloadIdentityRead block.rows block.imported identity row.identity ∧
      PayloadTermReads block input row.kind ∧
      (∀ tag, row.kind = .Quot tag →
        group = .Single ∧ row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none) := by
  cases step with
  | inr stopped =>
    cases Result.ok_injective call
    exact (read_payload_kind_no_early_success readKindAt).elim
  | inl decoded =>
    obtain ⟨identityStart, kind⟩ := decoded
    obtain ⟨kindRec, kindWire, kindFields, termReads⟩ := read_payload_kind_decoded kindAt readKindAt
    unfold readPayloadAfterKind at call
    dsimp! only at call
    obtain ⟨⟨identityTag, identityBody⟩, tagAt, call⟩ := bind_eq_ok call
    cases identityTag with
    | Err err => cases Result.ok_injective call
    | Ok tag =>
      dsimp! only at call
      obtain ⟨identityStep, identityAt, call⟩ := bind_eq_ok call
      cases identityStep with
      | inr stopped =>
        cases Result.ok_injective call
        exact (read_payload_identity_no_early_success identityAt).elim
      | inl decoded =>
        obtain ⟨identityEnd, identity⟩ := decoded
        obtain ⟨identityRec, identityWire, identityFields⟩ := read_payload_identity_decoded tagAt identityAt
        obtain ⟨nameAt, paramsEq, tyEq, unsafeEq, partialEq, partialKind, kindEq, idEq, tailEq, quotient⟩ :=
          finish_payload_read_fields call
        exact ⟨nameAt, paramsEq, tyEq, unsafeEq, partialEq, partialKind,
          identityStart, kindRec, identityRec, kindWire, tailEq.symm ▸ identityWire,
          kindEq.symm ▸ kindFields, idEq.symm ▸ identityFields, kindEq.symm ▸ termReads, quotient⟩

-- The decoder inverts the nested acceptance, kind and identity results.
private theorem declaration_payload_header_with_terms {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl}
    (call : block.declaration input reader group index = Result.ok (.Ok row, tail)) :
    ∃ (unsafeFlag partialFlag : Bool) (params : alloc.vec.Vec U32)
      (operands : List (parse.artifact.wire.Row × U32)) (typeRef : parse.artifact.wire.Row)
      (kindStart kindBody : parse.artifact.wire.Reader) (kindTag : U8) (allowOwnBlock : Bool) (ty : U32),
      reads readPayloadHeader (remainingBytes reader)
        (unsafeFlag, partialFlag, operands.map (wireRow ∘ Prod.fst), wireRow typeRef)
        (remainingBytes kindStart) ∧
      kindStart.byte = Result.ok (.Ok kindTag, kindBody) ∧
      (∀ op ∈ operands, PayloadNameAt block false op.1 op.2) ∧
      params.val = operands.map Prod.snd ∧
      block.term input typeRef allowOwnBlock = Result.ok (.Ok ty) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.rows.declarations index =
        Result.ok row.name ∧ row.params = params ∧ row.ty = ty ∧ row.unsafe_ = unsafeFlag ∧
      row.«partial» = partialFlag ∧
      (row.«partial» = true → ∃ value hints, row.kind = .Definition value hints) ∧
      ∃ (identityStart : parse.artifact.wire.Reader) (kind : KindRec) (identity : IdentityRec),
        reads readKind (remainingBytes kindStart) kind (remainingBytes identityStart) ∧
        reads readIdentity (remainingBytes identityStart) identity (remainingBytes tail) ∧
        PayloadKindRead block.rows block.imported kind row.kind ∧
        PayloadIdentityRead block.rows block.imported identity row.identity ∧
        PayloadTermReads block input row.kind ∧
        (∀ tag, row.kind = .Quot tag →
          group = .Single ∧ row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none) := by
  unfold parse.artifact.decls.BlockReader.declaration at call
  obtain ⟨⟨flag, afterUnsafe⟩, unsafeAt, call⟩ := bind_eq_ok call
  cases flag with
  | Err err => cases Result.ok_injective call
  | Ok unsafeFlag =>
    dsimp! only at call
    obtain ⟨⟨flag, afterPartial⟩, partialAt, call⟩ := bind_eq_ok call
    cases flag with
    | Err err => cases Result.ok_injective call
    | Ok partialFlag =>
      dsimp! only at call
      obtain ⟨safety, safetyAt, call⟩ := bind_eq_ok call
      cases safety with
      | inr stopped =>
        cases Result.ok_injective call
        reject_replay safetyAt
      | inl namesStart =>
        have same : namesStart = afterPartial := by
          split at safetyAt
          · split at safetyAt
            · obtain ⟨_, _, safetyAt⟩ := bind_eq_ok safetyAt
              cases Result.ok_injective safetyAt
            · cases Result.ok_injective safetyAt
              rfl
          · cases Result.ok_injective safetyAt
            rfl
        subst namesStart
        dsimp! only at call
        obtain ⟨⟨params, afterParams⟩, paramsAt, call⟩ := bind_eq_ok call
        cases params with
        | Err err => cases Result.ok_injective call
        | Ok params =>
          dsimp! only at call
          obtain ⟨arity, _, call⟩ := bind_eq_ok call
          by_cases wrongArity : (alloc.vec.Vec.len params != arity) = true
          · rw [ite_eq_left wrongArity] at call
            obtain ⟨err, errAt, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
          · rw [ite_eq_right wrongArity] at call
            obtain ⟨dup, _, call⟩ := bind_eq_ok call
            by_cases repeated : dup = true
            · rw [ite_eq_left repeated] at call
              obtain ⟨err, errAt, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
            · rw [ite_eq_right repeated] at call
              obtain ⟨⟨typeRef, kindStart⟩, typeAt, call⟩ := bind_eq_ok call
              cases typeRef with
              | Err err => cases Result.ok_injective call
              | Ok typeRef =>
                dsimp! only at call
                obtain ⟨⟨kindTag, kindBody⟩, kindAt, call⟩ := bind_eq_ok call
                cases kindTag with
                | Err err => cases Result.ok_injective call
                | Ok kindTag =>
                  dsimp! only at call
                  obtain ⟨generated, _, call⟩ := bind_eq_ok call
                  split at call
                  · reject_replay call
                  · obtain ⟨_, _, call⟩ := bind_eq_ok call
                    obtain ⟨_, _, call⟩ := bind_eq_ok call
                    obtain ⟨allowOwnBlock, _, call⟩ := bind_eq_ok call
                    obtain ⟨ty, tyAt, call⟩ := bind_eq_ok call
                    cases ty with
                    | Err err => cases Result.ok_injective call
                    | Ok ty =>
                      obtain ⟨operands, paramsWire, paramReads, handles⟩ := read_payload_names paramsAt
                      have unsafeWire := reader_flag_fields unsafeAt
                      have partialWire := reader_flag_fields partialAt
                      have typeWire := readRow_of_raw (reader_row_fields typeAt)
                      simp only [reads] at unsafeWire partialWire paramsWire typeWire
                      refine ⟨unsafeFlag, partialFlag, params, operands, typeRef, kindStart, kindBody,
                        kindTag, allowOwnBlock, ty, ?_, kindAt, paramReads, handles, tyAt, ?_⟩
                      · simp [reads, readPayloadHeader, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                          unsafeWire, partialWire, paramsWire, typeWire]
                      · dsimp! only at call
                        obtain ⟨step, readKindAt, call⟩ := bind_eq_ok call
                        have kindRead : readPayloadKind block input group index unsafeFlag partialFlag params
                            typeRef kindTag ty afterUnsafe afterPartial afterParams kindStart kindBody =
                            Result.ok step := readKindAt
                        have finished : readPayloadAfterKind block input group index unsafeFlag partialFlag params
                            ty step = Result.ok (.Ok row, tail) := call
                        exact read_payload_after_kind_fields kindAt kindRead finished


/-- Wire header, kind and identity witnesses for an accepted declaration payload. -/
theorem declaration_payload_header {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl}
    (call : block.declaration input reader group index = Result.ok (.Ok row, tail)) :
    ∃ (unsafeFlag partialFlag : Bool) (params : alloc.vec.Vec U32)
      (operands : List (parse.artifact.wire.Row × U32)) (typeRef : parse.artifact.wire.Row)
      (kindStart kindBody : parse.artifact.wire.Reader) (kindTag : U8) (allowOwnBlock : Bool) (ty : U32),
      reads readPayloadHeader (remainingBytes reader)
        (unsafeFlag, partialFlag, operands.map (wireRow ∘ Prod.fst), wireRow typeRef)
        (remainingBytes kindStart) ∧
      kindStart.byte = Result.ok (.Ok kindTag, kindBody) ∧
      (∀ op ∈ operands, PayloadNameAt block false op.1 op.2) ∧
      params.val = operands.map Prod.snd ∧
      block.term input typeRef allowOwnBlock = Result.ok (.Ok ty) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.rows.declarations index =
        Result.ok row.name ∧ row.params = params ∧ row.ty = ty ∧ row.unsafe_ = unsafeFlag ∧
      row.«partial» = partialFlag ∧
      (row.«partial» = true → ∃ value hints, row.kind = .Definition value hints) ∧
      ∃ (identityStart : parse.artifact.wire.Reader) (kind : KindRec) (identity : IdentityRec),
        reads readKind (remainingBytes kindStart) kind (remainingBytes identityStart) ∧
        reads readIdentity (remainingBytes identityStart) identity (remainingBytes tail) ∧
        PayloadKindRead block.rows block.imported kind row.kind ∧
        PayloadIdentityRead block.rows block.imported identity row.identity := by
  obtain ⟨u, p, ps, ops, ref, ks, kb, tag, ownBlock, ty, header, tagAt, opsAt, params, typeAt, nameAt,
    psEq, tyEq, uEq, pEq, partialKind, identityStart, kind, id, kindAt, idAt, kindRead, idRead, _⟩ :=
    declaration_payload_header_with_terms call
  exact ⟨u, p, ps, ops, ref, ks, kb, tag, ownBlock, ty, header, tagAt, opsAt, params, typeAt, nameAt,
    psEq, tyEq, uEq, pEq, partialKind, identityStart, kind, id, kindAt, idAt, kindRead, idRead⟩

/-- Each type, definition body and recursor right-hand side goes through the
block reader's term guard, including operands from imported sections. -/
theorem declaration_payload_term_reads {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl}
    (call : block.declaration input reader group index = Result.ok (.Ok row, tail)) :
    (∃ ref allowed, block.term input ref allowed = Result.ok (.Ok row.ty)) ∧
    PayloadTermReads block input row.kind := by
  obtain ⟨_, _, _, _, ref, _, _, _, allowed, _, _, _, _, _, typeAt, _, _, tyEq, _, _, _,
    _, _, _, _, _, _, _, kindReads, _⟩ := declaration_payload_header_with_terms call
  exact ⟨⟨ref, allowed, tyEq ▸ typeAt⟩, kindReads⟩

/-- The independent payload parser consumes the complete row accepted by
the artifact reader and matches every decoded field to the installed declaration. -/
theorem declaration_payload_decoded {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl}
    (call : block.declaration input reader group index = Result.ok (.Ok row, tail)) :
    ∃ record : PayloadRec,
      reads readPayload (remainingBytes reader) record (remainingBytes tail) ∧
      PayloadFieldsRead block.rows block.imported record row := by
  obtain ⟨unsafeFlag, partialFlag, params, operands, typeRef, _, _, _, _, ty, header, _,
    paramReads, paramVals, tyAt, _, paramsEq, tyEq, unsafeAt, partialAt, _, _, kind, identity,
    kindRead, identityRead, kindFields, identityFields⟩ :=
    declaration_payload_header call
  refine ⟨⟨unsafeFlag, partialFlag, operands.map (wireRow ∘ Prod.fst), wireRow typeRef, kind, identity⟩,
    read_payload_of_fields header kindRead identityRead, unsafeAt.symm, partialAt.symm, ?_, ?_,
    kindFields, identityFields⟩
  · rw [paramsEq, paramVals]
    exact forall2_wireRefResolves_of_payloadNames paramReads
  · exact ⟨typeRef, rfl, tyEq ▸ (block_term_fields tyAt).1⟩

-- The extracted declaration reader puts its early returns in nested result sums.
/-- The artifact reader returns a quotient declaration only in a single group, with both safety
flags clear and no identity. -/
theorem replayed_quotient_row_shape {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl} {tag : String}
    (read : block.declaration input reader group index = Result.ok (.Ok row, tail))
    (kind : row.kind = .Quot tag) :
    group = .Single ∧ row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, quotient⟩ :=
    declaration_payload_header_with_terms read
  exact quotient tag kind


theorem usize_wrapping_add_zero (n : Usize) : n.wrapping_add 0#usize = n := by
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq]
  change (n.val + 0) % _ = n.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt n.hSize

private theorem wrapping_zero_add_one : (0#usize : Usize).wrapping_add 1#usize = 1#usize := by
  apply UScalar.eq_of_val_eq
  exact (Usize.wrapping_add_val_eq 0#usize 1#usize).trans (Nat.mod_eq_of_lt (1#usize : Usize).hSize)

private theorem singleton_insert {dir : parse.artifact.decls.Directory}
    {rows : alloc.vec.Vec env.Decl} {row : env.Decl} {before : parse.Input}
    {reader : parse.artifact.wire.Reader} {start : Usize}
    {out : (parse.Input × parse.artifact.wire.Reader) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader)}
    (onlyRow : rows.val = [row])
    (call : parse.artifact.decls.BlockReader.read_block_loop0_loop1 dir rows before reader start
      0#usize = Result.ok out) :
    match out with
    | .inl (after, tail) =>
      tail = reader ∧ ∃ inserted display,
        parse.Input.insert_decl before row = Result.ok (core.result.Result.Ok (), inserted) ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) dir.display start = Result.ok display ∧
        parse.views.Input.register_artifact_declaration inserted
          row.name display = Result.ok after
    | .inr (.Err _, _, _) => True
    | .inr (.Ok _, _, _) => False := by
  rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1] at call
  obtain ⟨⟨o, rest⟩, popped, call⟩ := bind_eq_ok call
  unfold alloc.vec.Vec.pop at popped
  obtain ⟨ho, hrestEq⟩ := Prod.mk.inj (Result.ok_injective popped)
  have hpop : o = some row := by rw [← ho, onlyRow]; rfl
  have hrest : rest.val = [] := by
    rw [← hrestEq, alloc.vec.Vec.from_val, onlyRow]
    rfl
  subst hpop
  obtain ⟨⟨r1, inserted⟩, hins, call⟩ := bind_eq_ok call
  cases r1 with
  | Err err =>
    cases Result.ok_injective call
    trivial
  | Ok _ =>
    simp only [lift, usize_wrapping_add_zero, bind_ok] at call
    obtain ⟨display, hdisp, call⟩ := bind_eq_ok call
    obtain ⟨after, hreg, call⟩ := bind_eq_ok call
    rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1] at call
    obtain ⟨⟨o2, rest2⟩, popped2, call⟩ := bind_eq_ok call
    unfold alloc.vec.Vec.pop at popped2
    obtain ⟨ho2, -⟩ := Prod.mk.inj (Result.ok_injective popped2)
    have hpop2 : o2 = none := by rw [← ho2, hrest]; rfl
    subst hpop2
    cases Result.ok_injective call
    exact ⟨rfl, inserted, display, hins, hdisp, hreg⟩

-- The single-member specialization eliminates the other generated group branches.
/-- Replay reads the member once, validates a quotient with the directory display slot
and inserts and registers that same row. -/
theorem single_block_calls {block : parse.artifact.decls.BlockReader} {before after : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {start : Usize}
    (call : block.read_block before reader .Single 1#usize start = Result.ok (.Ok (), after, tail)) :
    ∃ row checked count inserted display,
      block.declaration before reader .Single start = Result.ok (.Ok row, tail) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.directory.display start = Result.ok display ∧
      (∀ tag, row.kind = .Quot tag →
        row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none ∧
        quotient.check_replayed before row display = Result.ok (.Ok (), checked)) ∧
      parse.Input.insert_decl { checked with count } row = Result.ok (core.result.Result.Ok (), inserted) ∧
      parse.views.Input.register_artifact_declaration inserted
        row.name display = Result.ok after := by
  unfold parse.artifact.decls.BlockReader.read_block at call
  rw [parse.artifact.decls.BlockReader.read_block_loop0] at call <;>
      try (intro impossible; cases impossible)
  have one : (0#usize : Usize) < 1#usize := by decide
  simp only [one, ↓reduceIte] at call
  obtain ⟨index, added, call⟩ := bind_eq_ok call
  have sameIndex : index = start := by
    simp only [lift, usize_wrapping_add_zero] at added
    exact (Result.ok_injective added).symm
  subst index
  obtain ⟨⟨status, payloadTail⟩, decoded, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok row =>
    dsimp! only at call
    obtain ⟨rows, pushed, call⟩ := bind_eq_ok call
    obtain ⟨next, nextAt, call⟩ := bind_eq_ok call
    have nextOne : next = 1#usize := by
      have added := (Result.ok_injective nextAt).symm
      exact added.trans wrapping_zero_add_one
    subst next
    rw [parse.artifact.decls.BlockReader.read_block_loop0] at call <;>
      try (intro impossible; cases impossible)
    simp only [lt_irrefl, ↓reduceIte] at call
    simp [parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq,
      parse.artifact.decls.Group.read_discriminant, lift, bind_ok] at call
    have singleRow : rows.val = [row] := by
      simp [alloc.vec.Vec.push, alloc.vec.Vec.new] at pushed
      split at pushed
      · cases Result.ok_injective pushed
        rfl
      · simp at pushed
    obtain ⟨first, firstAt, call⟩ := bind_eq_ok call
    have actual : first = row := by
      simp [alloc.vec.Vec.index_usize, singleRow] at firstAt
      exact firstAt.symm
    subst first
    obtain ⟨isQuot, tested, call⟩ := bind_eq_ok call
    obtain ⟨stage, checkedAt, call⟩ := bind_eq_ok call
    have ready : ∃ checked, stage = .inl (block.directory, checked) ∧
        ∀ tag, row.kind = .Quot tag → ∃ display,
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.directory.display start = Result.ok display ∧
          quotient.check_replayed before row display = Result.ok (.Ok (), checked) := by
      cases round : row.kind <;> rw [round] at tested <;> cases Result.ok_injective tested
      all_goals try (solve | exact ⟨before, (Result.ok_injective checkedAt).symm, by simp⟩)
      simp only [↓reduceIte, firstAt, bind_ok] at checkedAt
      obtain ⟨display, displayAt, checkedAt⟩ := bind_eq_ok checkedAt
      obtain ⟨⟨status, checked⟩, primitive, checkedAt⟩ := bind_eq_ok checkedAt
      cases status with
      | Ok _ =>
        exact ⟨checked, (Result.ok_injective checkedAt).symm, fun _ _ => ⟨display, displayAt, primitive⟩⟩
      | Err _ =>
        cases Result.ok_injective checkedAt
        simp only [bind_ok] at call
        cases Result.ok_injective call
    obtain ⟨checked, rfl, checkQuot⟩ := ready
    simp only [bind_ok] at call
    obtain ⟨status, _, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    | Ok count =>
      dsimp! only at call
      obtain ⟨inserted, installedAt, call⟩ := bind_eq_ok call
      have onlyRow :
          ((alloc.vec.Vec.deref_mut rows).2 (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut rows).1)).val =
          [row] := by
        simp only [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse,
          Slice.from_val]
        simpa [alloc.vec.Vec.val] using singleRow
      have installed := singleton_insert onlyRow installedAt
      cases inserted with
      | inr stopped =>
        cases Result.ok_injective call
        exact installed.elim
      | inl success =>
        rcases success with ⟨out, rest⟩
        cases Result.ok_injective call
        obtain ⟨rfl, env', display, inserted, displayAt, registered⟩ := installed
        refine ⟨row, checked, count, env', display, decoded, displayAt, ?_, inserted, registered⟩
        intro tag tagged
        obtain ⟨other, otherAt, checked⟩ := checkQuot tag tagged
        rw [displayAt] at otherAt
        cases Result.ok_injective otherAt
        obtain ⟨_, safe, total, noIdentity⟩ := replayed_quotient_row_shape decoded tagged
        exact ⟨safe, total, noIdentity, checked⟩

end Layered.Check.ModuleCodec
