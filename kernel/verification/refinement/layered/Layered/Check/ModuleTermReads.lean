import Layered.Check.ModuleDirectory
import Layered.Terms.Abstract
import LeapRefinement.Image.DecodeAgrees
import LeapRefinement.Image.DeclRecord

/-! # Ordered term reads and their physical operands -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement Leap.EndStatement.ModuleWire
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Layered.Check (strOfString_stringOfStr)

namespace Layered.Check.ModuleCodec

/-- An operand resolves against the tables at the entry to the term iteration. -/
def TermRowOperand (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (table : parse.artifact.arena.Table) (ref : WireRow) (key : U32) : Prop :=
  ∃ physical : parse.artifact.wire.Row, wireRow physical = ref ∧
    parse.artifact.arena.resolve physical rows imports table = Result.ok (.Ok key)

/-- The term node constructed from the independent wire reading's operands. -/
def TermNodeAt (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows) :
    TermRec → expr_ast.Node → Prop
  | .bound v, .Bound w => v = w.val
  | .sort u, .Sort v => ∃ r flag, wireRow r = u ∧ LevelRowAt rows imports r v flag
  | .const n us, .Const m vs =>
    TermRowOperand rows imports .Declarations n m ∧
    ∃ (levels : alloc.vec.Vec U32) (ops : List LevelOperand),
      us = ops.map (wireRow ∘ Prod.fst) ∧ levels.val = ops.map (·.2.1) ∧
      (∀ op ∈ ops, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok vs
  | .app a b, .App x y | .lam a b, .Lam x y | .pi a b, .Pi x y =>
    TermRowOperand rows imports .Terms a x ∧ TermRowOperand rows imports .Terms b y
  | .letE a b c, .Let x y z =>
    TermRowOperand rows imports .Terms a x ∧ TermRowOperand rows imports .Terms b y ∧
    TermRowOperand rows imports .Terms c z
  | .proj o f a, .Proj p g x =>
    TermRowOperand rows imports .Declarations o p ∧ f = g.val ∧
    TermRowOperand rows imports .Terms a x
  | .natLit words, .Nat val =>
    ∃ limbs : alloc.vec.Vec U32, words = limbs.val.map UScalar.val ∧
      num_bigint.biguint.BigUint.new limbs = Result.ok (alloc.sync.Arc.deref val)
  | .strLit text, .Str val =>
    ∃ field : Str, Leap.EndStatement.strToUTF8? field = some text ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str field =
        Result.ok (alloc.sync.Arc.deref val)
  | _, _ => False

/-- The parameter flag passed to the term interner comes from the same
universe operands as the decoded Sort or constant. -/
def TermLeafOperands (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (poly : Bool) : expr_ast.Node → Prop
  | .«Sort» key => ∃ operand, LevelRowAt rows imports operand key poly
  | .Const _ args => ∃ (levels : alloc.vec.Vec U32) (operands : List LevelOperand),
      levels.val = operands.map (·.2.1) ∧
      (∀ op ∈ operands, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok args ∧ poly = operands.any (·.2.2)
  | _ => True

/-- The parameter flag of a level-bearing node comes from its own wire operands. -/
def TermLeafOnWire (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (poly : Bool) : TermRec → expr_ast.Node → Prop
  | .sort ref, .«Sort» key =>
    ∃ operand, wireRow operand = ref ∧ LevelRowAt rows imports operand key poly
  | .const _ refs, .Const _ args =>
    ∃ (levels : alloc.vec.Vec U32) (operands : List LevelOperand),
      refs = operands.map (wireRow ∘ Prod.fst) ∧ levels.val = operands.map (·.2.1) ∧
      (∀ op ∈ operands, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok args ∧ poly = operands.any (·.2.2)
  | _, node => TermLeafOperands rows imports poly node

private theorem TermLeafOnWire.operands {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {poly : Bool} {record : TermRec} {node : expr_ast.Node}
    (h : TermLeafOnWire rows imports poly record node) : TermLeafOperands rows imports poly node := by
  cases record <;> cases node <;> try exact h
  · obtain ⟨ref, _, level⟩ := h
    exact ⟨ref, level⟩
  · obtain ⟨levels, ops, _, handles, reads, packed, flag⟩ := h
    exact ⟨levels, ops, handles, reads, packed, flag⟩

private abbrev Reader := parse.artifact.wire.Reader
private abbrev Rows := parse.artifact.arena.Rows
private abbrev Needs := parse.artifact.arena.Needs
private abbrev Imports := Slice parse.artifact.InstalledRows
private abbrev TermStatus := core.result.Result ((alloc.vec.Vec Needs) × Needs) (error_ast.Error error.Diagnostic)
private abbrev TermStop := TermStatus × parse.Input × Reader
private abbrev TermField := parse.Input × Reader × Needs × Needs × Bool × expr_ast.Node
private abbrev TermResult := (TermStatus × parse.Input × Reader × Rows) ⊕
    ((alloc.vec.Vec Needs) × Needs × parse.Input × Reader × Rows)

private def termRecordLiterals (literals : Needs) : TermRec → Needs
  | .natLit _ => { literals with nat := true }
  | .strLit _ => { literals with string := true }
  | _ => literals

private def TermFieldResult (input : parse.Input) (reader : Reader) (rows : Rows) (imports : Imports)
    (literals : Needs) : TermField ⊕ TermStop → Prop
  | .inl (selected, tail, nextLiterals, _, poly, node) =>
    selected = input ∧ ∃ record, TermLeafOnWire rows imports poly record node ∧
      reads readTerm (remainingBytes reader) record (remainingBytes tail) ∧
      TermNodeAt rows imports record node ∧ nextLiterals = termRecordLiterals literals record
  | .inr (.Err _, stopped, _) => stopped = input
  | .inr (.Ok _, _, _) => False

/-- Term records retain the cursor, term-node operands and actual interner
result for each table slot, even when the arena deduplicates a node. -/
inductive TermRowsRead (imports : Imports) :
    parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs →
    List (TermRec × U32) → parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs → Prop
  | nil {input reader rows needs literals} :
    TermRowsRead imports input reader rows needs literals ([] : List _) input reader rows needs literals
  | cons {input : parse.Input}
      {reader : Reader} {rows : Rows} {needs : alloc.vec.Vec Needs}
      {literals literals' : Needs} {after need poly node record
      scope key termRows nextNeeds rest out endReader outRows outNeeds outLiterals}
      (wire : reads readTerm (remainingBytes reader) record (remainingBytes after) ∧
        literals' = termRecordLiterals literals record)
      (operands : TermNodeAt rows imports record node)
      (leaf : TermLeafOnWire rows imports poly record node)
      (intern : scope_backend.Storage.construct_artifact input.t.scope node poly = Result.ok (some key, scope))
      (assign : rows.terms.push key = Result.ok termRows)
      (needAt : needs.push need = Result.ok nextNeeds)
      (restRead : TermRowsRead imports
        {input with t := {input.t with scope}} after {rows with terms := termRows}
        nextNeeds literals' rest out endReader outRows outNeeds outLiterals) :
    TermRowsRead imports input reader rows needs literals ((record, key) :: rest)
      out endReader outRows outNeeds outLiterals

open Lean.Parser.Tactic in
local macro "term_reduce " h:ident : tactic => `(tactic|
  (repeat' first
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident))

open Lean.Parser.Tactic in
local macro "term_rejected " h:ident : tactic => `(tactic|
  (term_reduce $h:ident
   cases Result.ok_injective $h:ident
   trivial))

private theorem term_wire_tags :
    UInt8.ofNat ((0#8#uscalar : U8).val) = 0 ∧ UInt8.ofNat ((1#8#uscalar : U8).val) = 1 ∧
    UInt8.ofNat ((2#8#uscalar : U8).val) = 2 ∧ UInt8.ofNat ((6#8#uscalar : U8).val) = 6 ∧
    UInt8.ofNat ((7#8#uscalar : U8).val) = 7 ∧ UInt8.ofNat ((8#8#uscalar : U8).val) = 8 ∧
    UInt8.ofNat ((9#8#uscalar : U8).val) = 9 := by decide

private theorem term_binary_tags :
    UInt8.ofNat ((3#8#uscalar : U8).val) = 3 ∧ UInt8.ofNat ((4#8#uscalar : U8).val) = 4 ∧
    UInt8.ofNat ((5#8#uscalar : U8).val) = 5 := by decide

/-- A terminal term-reader operation either keeps the store or returns an interner refusal.
The refusal's store equality follows from the node specification once the input store is valid. -/
def TermReaderStop (before after : parse.Input) : Prop :=
  after = before ∨ ∃ node poly scope,
    before.t.scope.construct_artifact node poly = Result.ok (none, scope) ∧
    after = { before with t := { before.t with scope } }

theorem TermReaderStop.eq_of_wf {before after : parse.Input} (stop : TermReaderStop before after)
    (wf : TermStoreWF before.t.scope) : after = before := by
  rcases stop with same | ⟨node, poly, scope, call, rfl⟩
  · exact same
  have same := storage_node_spec wf
    (show before.t.scope.node node poly true = Result.ok (none, scope) from call)
  change scope = before.t.scope at same
  rw [same]

noncomputable def readTermConstant (imports : Imports) (blocks : Slice U32) (arities : Slice Usize)
    (input : parse.Input) (afterTag : Reader) (rows : Rows) (literals required : Needs) :
    Result (TermField ⊕ TermStop) := do
  let (r1, reader2) ← parse.artifact.wire.Reader.row afterTag
  let s2 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
    parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
    (error_ast.Error error.Diagnostic)) × parse.Input ×
    parse.artifact.wire.Reader) (parse.Input ×
    parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
    parse.artifact.arena.Needs × Bool × expr_ast.Node) ←
    match r1 with
    | core.result.Result.Ok val1 =>
      do
      let r2 ←
        parse.artifact.arena.resolve val1 rows imports
          parse.artifact.arena.Table.Declarations
      let s3 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
        parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
        (error_ast.Error error.Diagnostic)) × parse.Input ×
        parse.artifact.wire.Reader) (parse.Input ×
        parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
        parse.artifact.arena.Needs × Bool × expr_ast.Node) ←
        match r2 with
        | core.result.Result.Ok val2 =>
          do
          let s4 : _root_.Sum _ ((core.result.Result ((alloc.vec.Vec
            parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
            (error_ast.Error error.Diagnostic)) × _ × _) ←
            if val1.slot = parse.artifact.wire.SELF_SLOT
            then
              do
              let i1 ← lift (UScalar.cast .Usize val1.index)
              let i2 ← Slice.index_usize blocks i1
              let i3 ← lift (UScalar.cast .Usize val1.index)
              let arity ← Slice.index_usize arities i3
              Result.ok (Sum.inl (input, reader2,
                { required with block := i2 }, arity))
            else
              do
              let r3 ← env.Environment.get input.env val2
              match r3 with
              | core.result.Result.Ok val3 =>
                let arity := alloc.vec.Vec.len val3.params
                Result.ok (Sum.inl (input, reader2, required, arity))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err e, input,
                  reader2))
          let s5 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
            parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
            (error_ast.Error error.Diagnostic)) × parse.Input ×
            parse.artifact.wire.Reader) (_ × _ × _ × _ × _ ×
            expr_ast.Node) ←
            match s4 with
            | Sum.inl t =>
              do
              let (input1, reader3, required1, arity) := t
              let (r3, reader4) ←
                parse.artifact.arena.read_arguments reader3 rows
                  imports arity
              match r3 with
              | core.result.Result.Ok val3 =>
                let (levels, parameters) := val3
                let s6 := alloc.vec.Vec.deref levels
                let ua ← term.universe_args s6
                Result.ok (Sum.inr (input1, reader4, literals, required1,
                  parameters, expr_ast.Node.Const val2 ua))
              | core.result.Result.Err e =>
                Result.ok (Sum.inl (core.result.Result.Err e, input1,
                  reader4))
            | Sum.inr t => Result.ok (Sum.inl t)
          match s5 with
          | Sum.inl _ => Result.ok s5
          | Sum.inr _ => Result.ok s5
        | core.result.Result.Err e =>
          Result.ok (Sum.inl (core.result.Result.Err e, input, reader2))
      match s3 with
      | Sum.inl _ => Result.ok s3
      | Sum.inr _ => Result.ok s3
    | core.result.Result.Err e =>
      Result.ok (Sum.inl (core.result.Result.Err e, input, reader2))
  match s2 with
  | Sum.inl t => Result.ok (Sum.inr t)
  | Sum.inr t => Result.ok (Sum.inl t)

private noncomputable def readTermLet (imports : Imports) (input : parse.Input) (afterTag : Reader) (rows : Rows)
    (needs : alloc.vec.Vec Needs) (literals required : Needs) :
    Result (TermField ⊕ TermStop) := do
  let s2 := alloc.vec.Vec.deref needs
  let (r1, reader2, required1) ←
    parse.artifact.arena.read_child afterTag rows imports s2 required
  let s3 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
    parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
    (error_ast.Error error.Diagnostic)) × parse.artifact.wire.Reader)
    (parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Needs × parse.artifact.arena.Needs × Bool ×
    expr_ast.Node) ←
    match r1 with
    | core.result.Result.Ok val1 =>
      do
      let s4 := alloc.vec.Vec.deref needs
      let (r2, reader3, required2) ←
        parse.artifact.arena.read_child reader2 rows imports s4
          required1
      let s5 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
        parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
        (error_ast.Error error.Diagnostic)) × _) (_ × _ × _ × _ × _ ×
        expr_ast.Node) ←
        match r2 with
        | core.result.Result.Ok val2 =>
          do
          let s6 := alloc.vec.Vec.deref needs
          let (r3, reader4, required3) ←
            parse.artifact.arena.read_child reader3 rows imports s6
              required2
          match r3 with
          | core.result.Result.Ok val3 =>
            Result.ok (Sum.inr (input, reader4, literals, required3, false,
              expr_ast.Node.Let val1 val2 val3))
          | core.result.Result.Err e =>
            Result.ok (Sum.inl (core.result.Result.Err e, reader4))
        | core.result.Result.Err e =>
          Result.ok (Sum.inl (core.result.Result.Err e, reader3))
      match s5 with
      | Sum.inl _ => Result.ok s5
      | Sum.inr _ => Result.ok s5
    | core.result.Result.Err e =>
      Result.ok (Sum.inl (core.result.Result.Err e, reader2))
  match s3 with
  | Sum.inl p =>
    let (r2, reader3) := p
    Result.ok (Sum.inr (r2, input, reader3))
  | Sum.inr t => Result.ok (Sum.inl t)

private noncomputable def readTermProjection (imports : Imports) (blocks : Slice U32) (input : parse.Input) (afterTag : Reader) (rows : Rows)
    (needs : alloc.vec.Vec Needs) (literals required : Needs) :
    Result (TermField ⊕ TermStop) := do
  let (r1, reader2) ← parse.artifact.wire.Reader.row afterTag
  let s2 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
    parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
    (error_ast.Error error.Diagnostic)) × parse.artifact.wire.Reader)
    (parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Needs × parse.artifact.arena.Needs × Bool ×
    expr_ast.Node) ←
    match r1 with
    | core.result.Result.Ok val1 =>
      do
      let r2 ←
        parse.artifact.arena.resolve val1 rows imports
          parse.artifact.arena.Table.Declarations
      let s3 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
        parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
        (error_ast.Error error.Diagnostic)) ×
        parse.artifact.wire.Reader) (parse.Input ×
        parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
        parse.artifact.arena.Needs × Bool × expr_ast.Node) ←
        match r2 with
        | core.result.Result.Ok val2 =>
          do
          let (r3, reader3) ← parse.artifact.wire.Reader.u32 reader2
          let s4 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
            parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
            (error_ast.Error error.Diagnostic)) × _) (_ × _ × _ × _ ×
            _ × expr_ast.Node) ←
            match r3 with
            | core.result.Result.Ok val3 =>
              do
              let s5 := alloc.vec.Vec.deref needs
              let (r4, reader4, required1) ←
                parse.artifact.arena.read_child reader3 rows imports
                  s5 required
              match r4 with
              | core.result.Result.Ok val4 =>
                if val1.slot = parse.artifact.wire.SELF_SLOT
                then
                  let i1 ← lift (UScalar.cast .Usize val1.index)
                  let i2 ← Slice.index_usize blocks i1
                  let i3 ←
                    lift (core.cmp.impls.OrdU32.max required1.block
                      i2)
                  Result.ok (Sum.inr (input, reader4, literals,
                    { required1 with block := i3 }, false,
                    expr_ast.Node.Proj val2 val3 val4))
                else
                  Result.ok (Sum.inr (input, reader4, literals, required1,
                    false, expr_ast.Node.Proj val2 val3 val4))
              | core.result.Result.Err e =>
                Result.ok (Sum.inl (core.result.Result.Err e, reader4))
            | core.result.Result.Err e =>
              Result.ok (Sum.inl (core.result.Result.Err e, reader3))
          match s4 with
          | Sum.inl _ => Result.ok s4
          | Sum.inr _ => Result.ok s4
        | core.result.Result.Err e =>
          Result.ok (Sum.inl (core.result.Result.Err e, reader2))
      match s3 with
      | Sum.inl _ => Result.ok s3
      | Sum.inr _ => Result.ok s3
    | core.result.Result.Err e =>
      Result.ok (Sum.inl (core.result.Result.Err e, reader2))
  match s2 with
  | Sum.inl p =>
    let (r2, reader3) := p
    Result.ok (Sum.inr (r2, input, reader3))
  | Sum.inr t => Result.ok (Sum.inl t)

noncomputable def readTermBinary (imports : Imports) (input : parse.Input) (afterTag : Reader) (rows : Rows)
    (needs : alloc.vec.Vec Needs) (literals required : Needs) (tag : U8) :
    Result (TermField ⊕ TermStop) := do
  let s2 ←
    if 3#u8 <= tag
    then
      if tag <= 5#u8
      then
        do
        let s3 := alloc.vec.Vec.deref needs
        let (r1, reader2, required1) ←
          parse.artifact.arena.read_child afterTag rows imports s3
            required
        let s4 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
          parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
          (error_ast.Error error.Diagnostic)) × _) (_ × _ × _ × _ × _
          × expr_ast.Node) ←
          match r1 with
          | core.result.Result.Ok val1 =>
            do
            let s5 := alloc.vec.Vec.deref needs
            let (r2, reader3, required2) ←
              parse.artifact.arena.read_child reader2 rows imports
                s5 required1
            match r2 with
            | core.result.Result.Ok val2 =>
              match tag with
              | 3#uscalar =>
                Result.ok (Sum.inr (input, reader3, literals, required2,
                  false, expr_ast.Node.App val1 val2))
              | 4#uscalar =>
                Result.ok (Sum.inr (input, reader3, literals, required2,
                  false, expr_ast.Node.Lam val1 val2))
              | _ =>
                Result.ok (Sum.inr (input, reader3, literals, required2,
                  false, expr_ast.Node.Pi val1 val2))
            | core.result.Result.Err e =>
              Result.ok (Sum.inl (core.result.Result.Err e, reader3))
          | core.result.Result.Err e =>
            Result.ok (Sum.inl (core.result.Result.Err e, reader2))
        match s4 with
        | Sum.inl p =>
          let (r2, reader3) := p
          Result.ok (Sum.inr (Sum.inr (r2, input, reader3)))
        | Sum.inr t => Result.ok (Sum.inr (Sum.inl t))
      else Result.ok (Sum.inl afterTag)
    else Result.ok (Sum.inl afterTag)
  match s2 with
  | Sum.inl reader2 =>
    let e ←
      core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "invalid kernel artifact term tag")
    Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | Sum.inr s3 => Result.ok s3

noncomputable def readTermFields (imports : Imports) (blocks : Slice U32) (arities : Slice Usize)
    (input : parse.Input) (afterTag : Reader) (rows : Rows) (needs : alloc.vec.Vec Needs)
    (literals required : Needs) (tag : U8) : Result (TermField ⊕ TermStop) := do
  match tag with
  | 0#uscalar =>
    do
    let (r1, reader2) ← parse.artifact.wire.Reader.u32 afterTag
    match r1 with
    | core.result.Result.Ok val1 =>
      Result.ok (Sum.inl (input, reader2, literals, required, false,
        expr_ast.Node.Bound val1))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | 1#uscalar =>
    do
    let (r1, reader2) ←
      parse.artifact.arena.read_level afterTag rows imports
    match r1 with
    | core.result.Result.Ok val1 =>
      let (level, parameters) := val1
      Result.ok (Sum.inl (input, reader2, literals, required, parameters,
        expr_ast.Node.Sort level))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | 2#uscalar => readTermConstant imports blocks arities input afterTag rows literals required
  | 6#uscalar => readTermLet imports input afterTag rows needs literals required
  | 7#uscalar => readTermProjection imports blocks input afterTag rows needs literals required
  | 8#uscalar =>
    do
    let (r1, reader2) ← parse.artifact.arena.read_nat afterTag
    match r1 with
    | core.result.Result.Ok val1 =>
      let a ← lift (alloc.sync.Arc.new val1)
      Result.ok (Sum.inl (input, reader2, { literals with nat := true },
        { required with nat := true }, false, expr_ast.Node.Nat a))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | 9#uscalar =>
    do
    let (r1, reader2) ← parse.artifact.wire.Reader.text afterTag
    match r1 with
    | core.result.Result.Ok val1 =>
      let s2 ←
        core.convert.IntoFrom.into
          alloc.string.String.Insts.CoreConvertFromShared0Str val1
      let a ← lift (alloc.sync.Arc.new s2)
      Result.ok (Sum.inl (input, reader2, { literals with string := true },
        { required with string := true }, false, expr_ast.Node.Str a))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | _ => readTermBinary imports input afterTag rows needs literals required tag

private theorem read_term_constant_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {blocks : Slice U32} {arities : Slice Usize}
    (readTag : reader.byte = Result.ok (.Ok 2#u8, afterTag))
    (decoded : readTermConstant imports blocks arities input afterTag rows literals required = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermConstant at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  obtain ⟨⟨refResult, middle⟩, refAt, decoded⟩ := bind_eq_ok decoded
  cases refResult with
  | Err _ => term_rejected decoded
  | Ok ref =>
    term_reduce decoded
    obtain ⟨resolved, resolveAt, decoded⟩ := bind_eq_ok decoded
    cases resolved with
    | Err _ => term_rejected decoded
    | Ok key =>
      term_reduce decoded
      obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
      cases route with
      | inr stopped =>
        rcases stopped with ⟨reason, _, _⟩
        cases reason with
        | Err _ =>
          split at routed
          · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            cases Result.ok_injective routed
          · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
            cases lookup <;> cases Result.ok_injective routed
            term_rejected decoded
        | Ok _ =>
          split at routed
          · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            cases Result.ok_injective routed
          · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
            cases lookup <;> cases Result.ok_injective routed
      | inl ready =>
        rcases ready with ⟨selected, argsReader, required, arity⟩
        have cursor : selected = input ∧ argsReader = middle := by
          split at routed
          · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            cases Result.ok_injective routed
            exact ⟨rfl, rfl⟩
          · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
            cases lookup <;> cases Result.ok_injective routed; exact ⟨rfl, rfl⟩
        rw [cursor.1, cursor.2] at decoded
        term_reduce decoded
        obtain ⟨⟨argsResult, after⟩, argsAt, decoded⟩ := bind_eq_ok decoded
        cases argsResult with
        | Err _ => term_rejected decoded
        | Ok args =>
          rcases args with ⟨levels, poly⟩
          term_reduce decoded
          obtain ⟨ua, packed, decoded⟩ := bind_eq_ok decoded
          cases Result.ok_injective decoded
          obtain ⟨ops, _, argumentsWire, lookup, handles, parameters⟩ := read_arguments_fields argsAt
          have refWire := readRow_of_raw (reader_row_fields refAt)
          simp only [reads] at refWire argumentsWire
          refine ⟨rfl, .const (wireRow ref) (ops.map (wireRow ∘ Prod.fst)),
            ⟨levels, ops, rfl, handles, lookup, packed, parameters⟩, ?_,
            ⟨⟨ref, rfl, resolveAt⟩, levels, ops, rfl, handles, lookup, packed⟩, rfl⟩
          simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
            tagWire, refWire, argumentsWire]

private theorem read_term_let_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {needs : alloc.vec.Vec Needs}
    (readTag : reader.byte = Result.ok (.Ok 6#u8, afterTag))
    (decoded : readTermLet imports input afterTag rows needs literals required = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermLet at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  obtain ⟨⟨head, middle₁, need₁⟩, headAt, decoded⟩ := bind_eq_ok decoded
  cases head with
  | Err _ => term_rejected decoded
  | Ok x =>
    term_reduce decoded
    obtain ⟨⟨value, middle₂, need₂⟩, valueAt, decoded⟩ := bind_eq_ok decoded
    cases value with
    | Err _ => term_rejected decoded
    | Ok y =>
      term_reduce decoded
      obtain ⟨⟨body, after, required⟩, bodyAt, decoded⟩ := bind_eq_ok decoded
      cases body with
      | Err _ => term_rejected decoded
      | Ok z =>
        term_reduce decoded
        cases Result.ok_injective decoded
        obtain ⟨r₁, b₁, k₁, _⟩ := reader_child_fields headAt
        obtain ⟨r₂, b₂, k₂, _⟩ := reader_child_fields valueAt
        obtain ⟨r₃, b₃, k₃, _⟩ := reader_child_fields bodyAt
        have wire₁ := readRow_of_raw b₁
        have wire₂ := readRow_of_raw b₂
        have wire₃ := readRow_of_raw b₃
        refine ⟨rfl, .letE (wireRow r₁) (wireRow r₂) (wireRow r₃), trivial, ?_,
          ⟨⟨r₁, rfl, k₁⟩, ⟨r₂, rfl, k₂⟩, ⟨r₃, rfl, k₃⟩⟩, rfl⟩
        simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagWire, wire₁, wire₂, wire₃]

private theorem read_term_projection_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {needs : alloc.vec.Vec Needs} {blocks : Slice U32}
    (readTag : reader.byte = Result.ok (.Ok 7#u8, afterTag))
    (decoded : readTermProjection imports blocks input afterTag rows needs literals required = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermProjection at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  obtain ⟨⟨owner, middle₁⟩, ownerAt, decoded⟩ := bind_eq_ok decoded
  cases owner with
  | Err _ => term_rejected decoded
  | Ok parent =>
    term_reduce decoded
    obtain ⟨resolved, resolveAt, decoded⟩ := bind_eq_ok decoded
    cases resolved with
    | Err _ => term_rejected decoded
    | Ok slot =>
      term_reduce decoded
      obtain ⟨⟨field, middle₂⟩, fieldAt, decoded⟩ := bind_eq_ok decoded
      cases field with
      | Err _ => term_rejected decoded
      | Ok index =>
        term_reduce decoded
        obtain ⟨⟨operand, after, required⟩, operandAt, decoded⟩ := bind_eq_ok decoded
        cases operand with
        | Err _ => term_rejected decoded
        | Ok child =>
          obtain ⟨r, byteRead, bound, _⟩ := reader_child_fields operandAt
          have ownerWire := readRow_of_raw (reader_row_fields ownerAt)
          have indexWire := reader_u32_fields fieldAt
          have childWire := readRow_of_raw byteRead
          simp only [reads] at ownerWire indexWire childWire
          by_cases isLocal : parent.slot = parse.artifact.wire.SELF_SLOT
          · simp only [isLocal, ↓reduceIte] at decoded
            term_reduce decoded
            obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .proj (wireRow parent) index.val (wireRow r), trivial, ?_,
              ⟨⟨parent, rfl, resolveAt⟩, rfl, ⟨r, rfl, bound⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
              tagWire, ownerWire, indexWire, childWire]
          · simp only [isLocal, ↓reduceIte] at decoded
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .proj (wireRow parent) index.val (wireRow r), trivial, ?_,
              ⟨⟨parent, rfl, resolveAt⟩, rfl, ⟨r, rfl, bound⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
              tagWire, ownerWire, indexWire, childWire]

private theorem read_term_binary_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {needs : alloc.vec.Vec Needs} {tag : U8}
    (readTag : reader.byte = Result.ok (.Ok tag, afterTag))
    (decoded : readTermBinary imports input afterTag rows needs literals required tag = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermBinary at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  by_cases low : (3#u8 : U8) ≤ tag
  · by_cases high : tag ≤ 5#u8
    · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
      simp only [low, high, ↓reduceIte] at routed
      obtain ⟨⟨left, middle, needLeft⟩, leftAt, routed⟩ := bind_eq_ok routed
      cases left with
      | Err _ =>
        term_reduce routed
        cases Result.ok_injective routed
        term_rejected decoded
      | Ok x =>
        term_reduce routed
        obtain ⟨⟨right, after, required⟩, rightAt, routed⟩ := bind_eq_ok routed
        cases right with
        | Err _ =>
          term_reduce routed
          cases Result.ok_injective routed
          term_rejected decoded
        | Ok y =>
          obtain ⟨a, aAt, aKey, _⟩ := reader_child_fields leftAt
          obtain ⟨b, bAt, bKey, _⟩ := reader_child_fields rightAt
          have aWire := readRow_of_raw aAt
          have bWire := readRow_of_raw bAt
          have tags : tag = (3#8#uscalar : U8) ∨ tag = (4#8#uscalar : U8) ∨ tag = (5#8#uscalar : U8) := by
            have hLow : 3 ≤ tag.val := low
            have hHigh : tag.val ≤ 5 := high
            have h : tag.val = 3 ∨ tag.val = 4 ∨ tag.val = 5 := by omega
            exact h.elim (fun h => .inl (UScalar.eq_of_val_eq h))
              (fun h => h.elim (fun h => .inr (.inl (UScalar.eq_of_val_eq h)))
                (fun h => .inr (.inr (UScalar.eq_of_val_eq h))))
          rcases tags with rfl | rfl | rfl
          · term_reduce routed
            cases Result.ok_injective routed
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .app (wireRow a) (wireRow b), trivial, ?_, ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_binary_tags,
              StateT.pure, tagWire, aWire, bWire]
          · term_reduce routed
            cases Result.ok_injective routed
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .lam (wireRow a) (wireRow b), trivial, ?_, ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_binary_tags,
              StateT.pure, tagWire, aWire, bWire]
          · simp at routed
            cases routed
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .pi (wireRow a) (wireRow b), trivial, ?_, ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_binary_tags,
              StateT.pure, tagWire, aWire, bWire]
    · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
      simp only [low, high, ↓reduceIte] at routed
      cases Result.ok_injective routed
      term_reduce decoded
      obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
      term_rejected decoded
  · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
    simp only [low, ↓reduceIte] at routed
    cases Result.ok_injective routed
    term_reduce decoded
    obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
    term_rejected decoded

theorem read_term_fields
    {imports : Imports} {blocks : Slice U32} {arities : Slice Usize}
    {input : parse.Input} {reader afterTag : Reader} {rows : Rows} {needs : alloc.vec.Vec Needs}
    {literals required : Needs} {tag : U8} {candidate : TermField ⊕ TermStop}
    (readTag : reader.byte = Result.ok (.Ok tag, afterTag))
    (decoded : readTermFields imports blocks arities input afterTag rows needs literals required tag =
      Result.ok candidate) : TermFieldResult input reader rows imports literals candidate := by
  unfold readTermFields at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  split at decoded
  · obtain ⟨⟨wordResult, after⟩, wordAt, decoded⟩ := bind_eq_ok decoded
    cases wordResult with
    | Err _ => cases Result.ok_injective decoded; trivial
    | Ok word =>
      cases Result.ok_injective decoded
      refine ⟨rfl, .bound word.val, trivial, ?_, rfl, rfl⟩
      have wordWire := reader_u32_fields wordAt
      simp only [reads] at wordWire
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, wordWire]
  · obtain ⟨⟨levelResult, after⟩, levelAt, decoded⟩ := bind_eq_ok decoded
    cases levelResult with
    | Err _ => cases Result.ok_injective decoded; trivial
    | Ok level =>
      rcases level with ⟨key, flag⟩
      cases Result.ok_injective decoded
      obtain ⟨ref, fields, lookup⟩ := reader_level_fields levelAt
      refine ⟨rfl, .sort (wireRow ref), ⟨ref, rfl, lookup⟩, ?_, ⟨ref, flag, rfl, lookup⟩, rfl⟩
      have levelWire := readRow_of_raw fields
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
        tagWire, levelWire, term_wire_tags]
  · exact read_term_constant_fields readTag decoded
  · exact read_term_let_fields readTag decoded
  · exact read_term_projection_fields readTag decoded
  · obtain ⟨⟨nat, after⟩, natAt, decoded⟩ := bind_eq_ok decoded
    cases nat with
    | Err _ => term_rejected decoded
    | Ok val =>
      term_reduce decoded
      cases Result.ok_injective decoded
      obtain ⟨limbs, bytes, built⟩ := reader_nat_fields natAt
      simp only [reads] at bytes
      refine ⟨rfl, .natLit (limbs.val.map UScalar.val), trivial, ?_, ⟨limbs, rfl, built⟩, rfl⟩
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, bytes]
  · obtain ⟨⟨str, after⟩, textAt, decoded⟩ := bind_eq_ok decoded
    cases str with
    | Err _ => term_rejected decoded
    | Ok val =>
      term_reduce decoded
      obtain ⟨owned, ownAt, decoded⟩ := bind_eq_ok decoded
      cases Result.ok_injective decoded
      obtain ⟨text, utf8, bytes⟩ := reader_text_fields textAt
      simp only [reads] at bytes
      refine ⟨rfl, .strLit text, trivial, ?_, ⟨val, utf8, ownAt⟩, rfl⟩
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, bytes]
  · exact read_term_binary_fields readTag decoded

private abbrev TermNext := parse.Input × Reader × Rows × alloc.vec.Vec Needs × Needs × Usize × Usize

private abbrev TermRecurse :=
  parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs → Usize → Usize → Result TermResult

private noncomputable def finishTermField (rows : Rows) (needs : alloc.vec.Vec Needs) (count i : Usize)
    (recurse : TermRecurse) (candidate : TermField ⊕ TermStop) : Result TermResult := do
  let s : TermStop ⊕ TermNext ← do
    let s2 : TermStop ⊕ TermNext ←
      match candidate with
      | Sum.inl t =>
        do
        let (input1, reader2, literals1, required1, polymorphic, node) := t
        let (o, s3) ←
          scope_backend.Storage.construct_artifact input1.t.scope node
            polymorphic
        let r1 ←
          core.option.Option.ok_or o (toStr "invalid kernel artifact term")
        match r1 with
        | core.result.Result.Ok val1 =>
          let v ← alloc.vec.Vec.push rows.terms val1
          let needs1 ← alloc.vec.Vec.push needs required1
          let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
          Result.ok (Sum.inr ({ input1 with t := { input1.t with scope := s3 } },
            reader2, { rows with terms := v }, needs1, literals1, count,
            i1))
        | core.result.Result.Err e =>
          let e1 ←
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
              e
          Result.ok (Sum.inl (core.result.Result.Err e1,
            { input1 with t := { input1.t with scope := s3 } }, reader2))
      | Sum.inr t => Result.ok (Sum.inl t)
    match s2 with
    | Sum.inl _ => Result.ok s2
    | Sum.inr _ => Result.ok s2
  match s with
  | Sum.inl t =>
    let (r1, input1, reader2) := t
    Result.ok (Sum.inl (r1, input1, reader2, rows))
  | Sum.inr t =>
    let (i1, r1, r2, v, n, i2, i3) := t
    recurse i1 r1 r2 v n i2 i3

private def termLoopPost (imports : Imports) (input : parse.Input) (reader : Reader)
    (rows : Rows) (needs : alloc.vec.Vec Needs) (literals : Needs) (remaining : Nat) : TermResult → Prop
  | .inl (.Err _, output, _, outRows) =>
    ∃ records processed cursor outNeeds outLiterals,
      TermRowsRead imports input reader rows needs literals records processed cursor outRows outNeeds outLiterals ∧
      TermReaderStop processed output
  | .inl (.Ok _, _, _, _) => False
  | .inr (outNeeds, outLiterals, out, tail, outRows) =>
    ∃ records, records.length = remaining ∧
      TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals

private theorem finish_term_fields
    {imports : Imports} {input : parse.Input} {reader : Reader} {rows : Rows} {needs : alloc.vec.Vec Needs}
    {literals : Needs} {candidate : TermField ⊕ TermStop} {count i : Usize} {result : TermResult}
    {recurse : TermRecurse} (more : i < count)
    (fields : TermFieldResult input reader rows imports literals candidate)
    (recurseOK : ∀ input reader rows needs literals,
      recurse input reader rows needs literals count (i.wrapping_add 1#usize) = Result.ok result →
      termLoopPost imports input reader rows needs literals (count.val - (i.wrapping_add 1#usize).val) result)
    (call : finishTermField rows needs count i recurse candidate = Result.ok result) :
    termLoopPost imports input reader rows needs literals (count.val - i.val) result := by
  unfold finishTermField at call
  rcases candidate with ⟨selected, after, literals', need, poly, node⟩ | ⟨reason, stopped, stop⟩
  · obtain ⟨sameInput, record, leaf, wire, operands, literalFlags⟩ := fields
    subst selected
    term_reduce call
    obtain ⟨⟨interned, scope⟩, intern, call⟩ := bind_eq_ok call
    cases interned with
    | none =>
      simp only [core.option.Option.ok_or] at call
      term_reduce call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨[], input, reader, needs, literals, .nil, .inr ⟨node, poly, scope, intern, rfl⟩⟩
    | some key =>
      simp only [core.option.Option.ok_or] at call
      term_reduce call
      obtain ⟨termRows, assign, call⟩ := bind_eq_ok call
      obtain ⟨nextNeeds, needAt, call⟩ := bind_eq_ok call
      have advance : (i.wrapping_add 1#usize).val = i.val + 1 :=
        usize_wrapping_succ_val i more (by scalar_tac)
      have within : i.val < count.val := more
      have following := recurseOK _ _ _ _ _ call
      cases result with
      | inl bad =>
        rcases bad with ⟨reason, output, cursor, table⟩
        cases reason with
        | Ok _ => exact following
        | Err _ =>
          obtain ⟨rest, processed, prefixEnd, outNeeds, outLiterals, readRest, stop⟩ := following
          exact ⟨(record, key) :: rest, processed, prefixEnd, outNeeds, outLiterals,
            .cons ⟨wire, literalFlags⟩ operands leaf intern assign needAt readRest, stop⟩
      | inr out =>
        rcases out with ⟨outNeeds, outLiterals, out, tail, outRows⟩
        obtain ⟨rest, len, readRest⟩ := following
        exact ⟨(record, key) :: rest, by simp only [List.length_cons, len, advance]; omega,
          .cons ⟨wire, literalFlags⟩ operands leaf intern assign needAt readRest⟩
  · dsimp! only at call
    simp only [bind_ok] at call
    cases Result.ok_injective call
    cases reason with
    | Ok _ => exact fields
    | Err _ => exact ⟨[], input, reader, needs, literals, .nil, .inl fields⟩

private theorem read_terms_loop_prefix (imports : Imports)
    (blocks : Slice U32) (arities : Slice Usize) (count : Usize) :
    ∀ input reader rows needs literals i result,
      parse.artifact.arena.read_terms_loop imports blocks arities input reader rows
        needs literals count i = Result.ok result →
      termLoopPost imports input reader rows needs literals (count.val - i.val) result := by
  intro input reader rows needs literals i result
  generalize measured : count.val - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows needs literals i result with
  | ind remaining ih =>
    intro call
    rw [parse.artifact.arena.read_terms_loop] at call
    by_cases more : i < count
    · rw [ite_eq_left more] at call
      obtain ⟨⟨status, afterTag⟩, readTag, call⟩ := bind_eq_ok call
      cases status with
      | Err _ =>
        dsimp! only at call
        simp only [bind_ok] at call
        cases Result.ok_injective call
        exact ⟨[], input, reader, needs, literals, .nil, .inl rfl⟩
      | Ok tag =>
        dsimp! only at call
        rw [Aeneas.Std.bind_assoc] at call
        obtain ⟨required, requiredAt, call⟩ := bind_eq_ok call
        rw [Aeneas.Std.bind_assoc] at call
        obtain ⟨candidate, decoded, call⟩ := bind_eq_ok call
        have decodedFields : readTermFields imports blocks arities input afterTag rows needs literals required tag =
            Result.ok candidate := decoded
        have fields := read_term_fields readTag decodedFields
        have finish : finishTermField rows needs count i
            (parse.artifact.arena.read_terms_loop imports blocks arities) candidate = Result.ok result := call
        rw [← measured]
        apply finish_term_fields more fields ?_ finish
        intro nextInput nextReader nextRows nextNeeds nextLiterals run
        have within : i.val < count.val := more
        have advance : (i.wrapping_add 1#usize).val = i.val + 1 :=
          usize_wrapping_succ_val i more (by scalar_tac)
        have shorter : count.val - (i.wrapping_add 1#usize).val < remaining := by omega
        exact ih _ shorter nextInput nextReader nextRows nextNeeds nextLiterals _ result rfl run
    · rw [ite_eq_right more] at call
      cases Result.ok_injective call
      have past : count.val ≤ i.val := le_of_not_gt more
      exact ⟨[], (Nat.sub_eq_zero_of_le past).symm.trans measured, .nil⟩

private theorem read_terms_loop_rows (imports : Imports)
    (blocks : Slice U32) (arities : Slice Usize) (count : Usize) :
    ∀ input reader rows needs literals i result,
      parse.artifact.arena.read_terms_loop imports blocks arities input reader rows
        needs literals count i = Result.ok result →
      match result with
      | .inl (.Err _, _, _, _) => True
      | .inl (.Ok _, _, _, _) => False
      | .inr (outNeeds, outLiterals, out, tail, outRows) =>
        ∃ records, records.length = count.val - i.val ∧
          TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals := by
  intro input reader rows needs literals i result call
  have trace := read_terms_loop_prefix imports blocks arities count input reader rows needs literals i result call
  cases result with
  | inl bad =>
    obtain ⟨status, _, _, _⟩ := bad
    cases status
    · exact trace
    · trivial
  | inr out =>
    obtain ⟨_, _, _, _, _⟩ := out
    exact trace

/-- The term reader's accepted prefix and its final interner outcome are available
independently of the remaining wire bytes. -/
theorem read_terms_prefix {imports : Imports} {blocks : Slice U32} {arities : Slice Usize}
    {input output : parse.Input} {reader tail : Reader} {rows outRows : Rows} {status : TermStatus}
    (call : parse.artifact.arena.read_terms input reader imports rows blocks arities =
      Result.ok (status, output, tail, outRows)) :
    ∃ records base start processed cursor needs literals,
      TermRowsRead imports input start rows (alloc.vec.Vec.new Needs) base records
        processed cursor outRows needs literals ∧ TermReaderStop processed output := by
  unfold parse.artifact.arena.read_terms at call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨size, start⟩, _, call⟩ := bind_eq_ok call
  cases size with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨[], base, reader, input, reader, _, _, .nil, .inl rfl⟩
  | Ok count =>
    obtain ⟨returned, loop, call⟩ := bind_eq_ok call
    have trace := read_terms_loop_prefix imports blocks arities count _ _ _ _ _ _ _ loop
    cases returned with
    | inl bad =>
      obtain ⟨status, out, cursor, outRows⟩ := bad
      cases Result.ok_injective call
      cases status with
      | Ok _ => exact trace.elim
      | Err _ =>
        obtain ⟨records, processed, tail, needs, literals, read, stop⟩ := trace
        exact ⟨records, base, start, processed, tail, needs, literals, read, stop⟩
    | inr out =>
      obtain ⟨needs, literals, output, cursor, outRows⟩ := out
      cases Result.ok_injective call
      obtain ⟨records, _, trace⟩ := trace
      exact ⟨records, base, start, output, tail, needs, literals, trace, .inl rfl⟩

theorem TermRowsRead.term_handles {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    outRows.terms.val = rows.terms.val ++ records.map Prod.snd := by
  induction trace with
  | nil => simp
  | cons _ _ _ _ assign _ _ ih =>
    rw [ih]
    simp only [vec_push_val assign, List.map_cons, List.append_assoc, List.singleton_append]

theorem TermRowsRead.decoded {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    reads (readMany records.length readTerm) (remainingBytes reader) (records.map Prod.fst)
      (remainingBytes tail) := by
  induction trace with
  | nil => rfl
  | cons wire _ _ _ _ _ _ ih =>
    have read := wire.1
    simp only [reads] at read ih ⊢
    simp only [List.length_cons, List.map_cons, readMany, Bind.bind, StateT.bind, read, ih,
      Option.bind_some, Pure.pure, StateT.pure]

theorem TermRowsRead.literal_records {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    (∀ words, .natLit words ∈ records.map Prod.fst → outLiterals.nat = true) ∧
    (∀ text, .strLit text ∈ records.map Prod.fst → outLiterals.string = true) := by
  suffices (∀ words, .natLit words ∈ records.map Prod.fst → outLiterals.nat = true) ∧
      (∀ text, .strLit text ∈ records.map Prod.fst → outLiterals.string = true) ∧
      (literals.nat = true → outLiterals.nat = true) ∧
      (literals.string = true → outLiterals.string = true) from ⟨this.1, this.2.1⟩
  induction trace with
  | nil => simp
  | cons wire _ _ _ _ _ _ ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro words mem
      rcases List.mem_cons.mp mem with same | tail
      · dsimp only at same
        exact ih.2.2.1 (by rw [wire.2, ← same]; rfl)
      · exact ih.1 words tail
    · intro text mem
      rcases List.mem_cons.mp mem with same | tail
      · dsimp only at same
        exact ih.2.2.2 (by rw [wire.2, ← same]; rfl)
      · exact ih.2.1 text tail
    · intro set
      apply ih.2.2.1
      rw [wire.2]
      unfold termRecordLiterals
      split <;> first | rfl | exact set
    · intro set
      apply ih.2.2.2
      rw [wire.2]
      unfold termRecordLiterals
      split <;> first | rfl | exact set

/-- The replay term phase consumes the independent term vector and appends exactly
its ordered term handles, with a construction and operand trace at every index. -/
theorem read_terms_decoded {imports : Imports} {blocks : Slice U32} {arities : Slice Usize}
    {input output : parse.Input} {reader tail : Reader} {rows outRows : Rows}
    {needs : alloc.vec.Vec Needs} {literals : Needs}
    (call : parse.artifact.arena.read_terms input reader imports rows blocks arities =
      Result.ok (.Ok (needs, literals), output, tail, outRows)) :
    ∃ records base start,
      reads (readVec 1 readTerm) (remainingBytes reader) (records.map Prod.fst) (remainingBytes tail) ∧
      outRows.terms.val = rows.terms.val ++ records.map Prod.snd ∧
      TermRowsRead imports input start rows (alloc.vec.Vec.new Needs) base records
        output tail outRows needs literals := by
  unfold parse.artifact.arena.read_terms at call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨size, start⟩, countAt, call⟩ := bind_eq_ok call
  cases size with
  | Err _ => cases Result.ok_injective call
  | Ok count =>
    obtain ⟨returned, loop, call⟩ := bind_eq_ok call
    have trace := read_terms_loop_rows imports blocks arities count _ _ _ _ _ _ _ loop
    cases returned with
    | inl returned =>
      cases Result.ok_injective call
      exact trace.elim
    | inr returned =>
      rcases returned with ⟨_, _, _, _, _⟩
      cases Result.ok_injective call
      obtain ⟨records, len, trace⟩ := trace
      have countWire := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countAt
      change readCount 1 (remainingBytes reader) = some (count.val, remainingBytes start) at countWire
      have wire := trace.decoded
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at len
      refine ⟨records, base, start, ?_, trace.term_handles, trace⟩
      simpa only [reads, readVec, Bind.bind, StateT.bind, countWire, Option.bind_some, ← len] using wire

/-- The actual acquisition reads the independent section prefix through the end
of the terms, leaving the precise start of the declaration payloads. -/
theorem ReaderBinds.term_prefix {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (manifest : Manifest) (names : List NameRec) (levels : List LevelRec) (layout : List DirectoryBlockRead)
      (terms : List (TermRec × U32)) (base : Needs) (start : Reader),
      manifest.tag = provenanceView tag ∧
      reads (do
        let hd ← readManifestPrefix
        let sparse ← readVec 36 readDependency
        let names ← readVec 1 readName
        let levels ← readVec 1 readLevel
        let blocks ← readVec 37 (readDirBlock hd.tag)
        pure ({hd with sparse}, names, levels, blocks))
        (bytes.val.map fun b => UInt8.ofNat b.val) (manifest, names, levels, layout.map DirectoryBlockRead.record)
        (remainingBytes call.replay.dirTail) ∧
      (layout.map DirectoryBlockRead.record).map (fun b => b.members.length) =
        call.replay.directory.sizes.val.map UScalar.val ∧
      DirectoryMembersAligned layout ∧
      DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows layout ∧
      (layout.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ layout, ∀ member ∈ b.placed,
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
      reads (readVec 1 readTerm) (remainingBytes call.replay.dirTail) (terms.map Prod.fst)
        (remainingBytes call.replay.termsTail) ∧
      call.rows.terms.val = call.replay.dirRows.terms.val ++ terms.map Prod.snd ∧
      TermRowsRead call.replay.imported.deref call.replay.afterDir start call.replay.dirRows
        (alloc.vec.Vec.new Needs) base terms call.replay.afterTerms call.replay.termsTail
        call.rows call.replay.needs call.replay.literals ∧
      StructuralReadsAt call.replay.initialRows call.replay.tables call.replay.imported.deref names levels ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (layout.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) := by
  obtain ⟨manifest, names, levels, layout, prov, prefixRead, counts, aligned, columns, distinct, fields, structural, dirAt⟩ := call.directory_prefix
  obtain ⟨terms, base, start, read, handles, trace⟩ := read_terms_decoded call.replay.readTerms
  exact ⟨manifest, names, levels, layout, terms, base, start, prov, prefixRead, counts, aligned, columns, distinct, fields,
    read, handles, trace, structural, dirAt⟩

private theorem ReadNameFields.decl_frame {rows imported input tag start appended id tail}
    (fields : ReadNameFields rows imported input tag start appended id tail) :
    DeclarationFrame input appended := by
  cases fields with
  | root => exact .refl _
  | str _ _ text intern =>
    obtain ⟨_, utf8, _⟩ := reader_text_fields text
    exact .str intern (.decoded utf8)
  | num _ _ _ intern => exact .num intern

theorem NameRowReads.decl_frame {imported input reader rows names out tail result}
    (run : NameRowReads imported input reader rows names out tail result) :
    DeclarationFrame input out ∧ result.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ fields _ _ ih => exact ⟨fields.decl_frame.trans ih.1, ih.2⟩

theorem LevelRowReads.decl_frame {imported input reader rows levels out tail result}
    (run : LevelRowReads imported input reader rows levels out tail result) :
    DeclarationFrame input out ∧ result.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

theorem TermRowsRead.decl_frame {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (run : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    DeclarationFrame input out ∧ outRows.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ _ _ _ _ _ _ ih => exact ih

private theorem TermLeafOperands.checked {rows : Rows} {imports : Imports} {poly : Bool} {node : expr_ast.Node}
    {levels : verified_arena.Arena level_ast.Univ} (leaf : TermLeafOperands rows imports poly node)
    (columns : UniverseOperandsOK levels rows imports) :
    NodeLevelsOK (fun l => l.val < arenaLen levels) node ∧
    (poly = false → NodeLevelsOK (LevelClosedA (arenaCell levels)) node) := by
  cases node <;> try exact ⟨trivial, fun _ => trivial⟩
  case «Sort» key =>
    obtain ⟨reference, found⟩ := leaf
    exact columns reference key poly found
  case Const key args =>
    obtain ⟨values, operands, content, found, arguments, params⟩ := leaf
    have levelsAt : UniverseArgs.toList args = operands.map (·.2.1) := by
      rw [universe_args_toList arguments]
      simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using content
    refine ⟨?_, ?_⟩
    · intro l included
      rw [levelsAt] at included
      obtain ⟨operand, selected, rfl⟩ := List.mem_map.mp included
      exact (columns operand.1 operand.2.1 operand.2.2 (found operand selected)).1
    · intro noParams l included
      rw [levelsAt] at included
      obtain ⟨operand, selected, rfl⟩ := List.mem_map.mp included
      have closed : operand.2.2 = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp (params.symm.trans noParams) operand selected)
      exact (columns operand.1 operand.2.1 operand.2.2 (found operand selected)).2 closed

/-- The levels admitted by the wire operands are live, and a monomorphic flag certifies closedness. -/
theorem termLeafWireChecked {rows : Rows} {imports : Imports} {poly : Bool} {node : expr_ast.Node}
    {rec : TermRec} {levels : verified_arena.Arena level_ast.Univ}
    (leaf : TermLeafOnWire rows imports poly rec node) (columns : UniverseOperandsOK levels rows imports) :
    NodeLevelsOK (fun l => l.val < arenaLen levels) node ∧
    (poly = false → NodeLevelsOK (LevelClosedA (arenaCell levels)) node) :=
  leaf.operands.checked columns

/-- Artifact term interning extends the same store as the ordinary node builder.
The name, universe and declaration columns are read-only during this phase. -/
theorem TermRowsRead.store_ok {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals)
    (columns : UniverseOperandsOK input.t.u.levels rows imports)
    (store : StoreOK input.t.u.levels input.t.scope) (inst : InstOK input.t) :
    StoreOK out.t.u.levels out.t.scope ∧ InstOK out.t ∧ out.t.u = input.t.u ∧
      TermArenasExtend input.t.scope out.t.scope := by
  induction trace with
  | nil => exact ⟨store, inst, rfl, TermArenasExtend.refl _⟩
  | @cons input reader rows needs literals literals' after need poly node record scope key termRows nextNeeds
      rest out endReader outRows outNeeds outLiterals _ _ leaf intern _ _ _ ih =>
    obtain ⟨live, closed⟩ := leaf.operands.checked columns
    obtain ⟨newStore, grows⟩ := storage_node_store_ok store closed live intern
    obtain ⟨values, valuesAt, cached⟩ := inst
    have newInst : InstOK { input.t with scope } :=
      ⟨values, valuesAt, cached.mono grows (ArenaExtends.refl _)⟩
    have sameColumns : UniverseOperandsOK input.t.u.levels { rows with terms := termRows } imports := by
      intro reference level params found
      have preserved : LevelRowAt rows imports reference level params := by
        simpa only [LevelRowAt, parse.artifact.arena.Rows.level] using found
      exact columns reference level params preserved
    obtain ⟨final, finalInst, levelsAt, growth⟩ := ih sameColumns newStore newInst
    exact ⟨final, finalInst, levelsAt, grows.trans growth⟩

private theorem recordFree_strs {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.strs = s.strs :=
  (record_free_bound_arenas call).2.2.2.2.2.1

private abbrev InlineWriteResult := Option (Option U32) × scope_backend.Storage
private abbrev BinaryInlineRoute := (scope_backend.PackedNode × scope_backend.PackedNode × U32) ⊕ InlineWriteResult

private noncomputable def binaryWideInlineWrite (self : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (a b : U32) (pa pb : scope_backend.PackedNode) (combined : U64) :
    Result (U32 ⊕ InlineWriteResult) := do
  let i10 ← verified_arena.Arena.len self.packed
  let o ← scope_backend.next_index i10
  match o with
  | none => Result.ok (Sum.inr (some none, self))
  | some index =>
    let i11 ← verified_arena.Arena.len self.wide_masks
    let r ←
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
        i11
    match r with
    | core.result.Result.Ok wide_idx =>
      let i12 ← scope_backend.WIDE_BIT
      let i13 ← lift (Std.U32.wrapping_sub i12 1#u32)
      if wide_idx >= i13
      then Result.ok (Sum.inr (some none, self))
      else
        let fa ← scope_backend.PackedNode.inline_free pa
        let fb ← scope_backend.PackedNode.inline_free pb
        let i14 ←
          lift (core.convert.num.FromU16Bool.from binder)
        let right_bound ←
          lift (core.num.U16.saturating_sub pb.rng i14)
        let rng ←
          lift (core.cmp.impls.OrdU16.max pa.rng
            right_bound)
        let i15 ← lift (pa.flags ||| pb.flags)
        let i16 ← scope_backend.FLAG_POLY
        let poly ← lift (i15 &&& i16)
        let a1 ←
          verified_arena.Arena.push self.wide_masks
            combined
        let i17 ← scope_backend.WIDE_BIT
        let u_wide ← lift (i17 ||| wide_idx)
        let s4 : _root_.Sum _ ((Option (Option Std.U32))
          × _) ←
          if fa < scope_backend.FREE_SAT
          then
            if fb < scope_backend.FREE_SAT
            then
              do
              let i18 ←
                lift (core.cmp.impls.OrdU8.max fa fb)
              let i19 ←
                lift (Std.UScalar.wrapping_shl_UScalar
                  i18 scope_backend.FREE_SHIFT)
              let flags ← lift (i19 ||| poly)
              let a2 ←
                verified_arena.Arena.push self.packed
                  ({ a, b, u := u_wide, kind, flags, rng
                   } : scope_backend.PackedNode)
              Result.ok (Sum.inr (some o,
                {
                  self
                    with
                    packed := a2, wide_masks := a1
                }))
            else Result.ok (Sum.inl ())
          else Result.ok (Sum.inl ())
        match s4 with
        | Sum.inl _ =>
          let free_a ←
            if fa < scope_backend.FREE_SAT
            then Result.ok (core.convert.num.FromU32U8.from fa)
            else
              scope_backend.Storage.free_slow
                { self with wide_masks := a1 } a
          if fb < scope_backend.FREE_SAT
          then
            let free_b ←
              lift (core.convert.num.FromU32U8.from fb)
            let free ←
              lift (core.cmp.impls.OrdU32.max free_a
                free_b)
            let i18 ←
              lift (Std.UScalar.wrapping_shl_UScalar
                scope_backend.FREE_SAT
                scope_backend.FREE_SHIFT)
            let flags ← lift (i18 ||| poly)
            let a2 ←
              verified_arena.Arena.push self.packed
                ({ a, b, u := u_wide, kind, flags, rng }
                : scope_backend.PackedNode)
            let self1 ←
              scope_backend.Storage.record_free_bound
                {
                  self
                    with
                    packed := a2, wide_masks := a1
                } index free
            Result.ok (Sum.inr (some o, self1))
          else
            let free_b ←
              scope_backend.Storage.free_slow
                { self with wide_masks := a1 } b
            let free ←
              lift (core.cmp.impls.OrdU32.max free_a
                free_b)
            let i18 ←
              lift (Std.UScalar.wrapping_shl_UScalar
                scope_backend.FREE_SAT
                scope_backend.FREE_SHIFT)
            let flags ← lift (i18 ||| poly)
            let a2 ←
              verified_arena.Arena.push self.packed
                ({ a, b, u := u_wide, kind, flags, rng }
                : scope_backend.PackedNode)
            let self1 ←
              scope_backend.Storage.record_free_bound
                {
                  self
                    with
                    packed := a2, wide_masks := a1
                } index free
            Result.ok (Sum.inr (some o, self1))
        | Sum.inr p => Result.ok (Sum.inr p)
    | core.result.Result.Err _ =>
      Result.ok (Sum.inr (some none, self))

private noncomputable def binaryNarrowInlineWrite (self : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (a b : U32) (pn pn1 : scope_backend.PackedNode) (u : U32) :
    Result InlineWriteResult := do
  let i5 ← verified_arena.Arena.len self.packed
  let o ← scope_backend.next_index i5
  match o with
  | none => Result.ok (some none, self)
  | some index =>
    let fa ← scope_backend.PackedNode.inline_free pn
    let fb ← scope_backend.PackedNode.inline_free pn1
    let i6 ← lift (core.convert.num.FromU16Bool.from binder)
    let right_bound ← lift (core.num.U16.saturating_sub pn1.rng i6)
    let rng ← lift (core.cmp.impls.OrdU16.max pn.rng right_bound)
    let i7 ← lift (pn.flags ||| pn1.flags)
    let i8 ← scope_backend.FLAG_POLY
    let poly ← lift (i7 &&& i8)
    let s1 : _root_.Sum _ ((Option (Option Std.U32)) × _) ←
      if fa < scope_backend.FREE_SAT
      then
        if fb < scope_backend.FREE_SAT
        then
          do
          let i9 ← lift (core.cmp.impls.OrdU8.max fa fb)
          let i10 ←
            lift (Std.UScalar.wrapping_shl_UScalar i9
              scope_backend.FREE_SHIFT)
          let flags ← lift (i10 ||| poly)
          let a1 ←
            verified_arena.Arena.push self.packed
              ({ a, b, u, kind, flags, rng } : scope_backend.PackedNode)
          Result.ok (Sum.inr (some o, { self with packed := a1 }))
        else Result.ok (Sum.inl poly)
      else Result.ok (Sum.inl poly)
    match s1 with
    | Sum.inl poly1 =>
      let free_a ←
        if fa < scope_backend.FREE_SAT
        then Result.ok (core.convert.num.FromU32U8.from fa)
        else scope_backend.Storage.free_slow self a
      if fb < scope_backend.FREE_SAT
      then
        let free_b ← lift (core.convert.num.FromU32U8.from fb)
        let free ← lift (core.cmp.impls.OrdU32.max free_a free_b)
        let i9 ←
          lift (Std.UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT
            scope_backend.FREE_SHIFT)
        let flags ← lift (i9 ||| poly1)
        let a1 ←
          verified_arena.Arena.push self.packed
            ({ a, b, u, kind, flags, rng } : scope_backend.PackedNode)
        let self1 ←
          scope_backend.Storage.record_free_bound { self with packed := a1 }
            index free
        Result.ok (some o, self1)
      else
        let free_b ← scope_backend.Storage.free_slow self b
        let free ← lift (core.cmp.impls.OrdU32.max free_a free_b)
        let i9 ←
          lift (Std.UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT
            scope_backend.FREE_SHIFT)
        let flags ← lift (i9 ||| poly1)
        let a1 ←
          verified_arena.Arena.push self.packed
            ({ a, b, u, kind, flags, rng } : scope_backend.PackedNode)
        let self1 ←
          scope_backend.Storage.record_free_bound { self with packed := a1 }
            index free
        Result.ok (some o, self1)
    | Sum.inr p => Result.ok p

private noncomputable def chooseWideBinaryInlineWrite (self : scope_backend.Storage)
    (kind : scope_backend.PackedKind) (binder : Bool) (a b : U32) (pa pb : scope_backend.PackedNode) :
    Result (U32 ⊕ InlineWriteResult) := do
  if pa.u = scope_backend.U_ALL
  then Result.ok (Sum.inl scope_backend.U_ALL)
  else
    if pb.u = scope_backend.U_ALL
    then Result.ok (Sum.inl scope_backend.U_ALL)
    else
      do
      let i5 ← scope_backend.WIDE_BIT
      let i6 ← lift (pa.u &&& i5)
      let ma ←
        if i6 = 0#u32
        then Result.ok (core.convert.num.FromU64U32.from pa.u)
        else
          do
          let i7 ← scope_backend.WIDE_BIT
          let i8 ← lift (~~~ i7)
          let i9 ← lift (pa.u &&& i8)
          let i10 ← lift (UScalar.cast .Usize i9)
          scope_backend.Storage.wide_masks_uncached self i10
      let i7 ← scope_backend.WIDE_BIT
      let i8 ← lift (pb.u &&& i7)
      let mb ←
        if i8 = 0#u32
        then Result.ok (core.convert.num.FromU64U32.from pb.u)
        else
          do
          let i9 ← scope_backend.WIDE_BIT
          let i10 ← lift (~~~ i9)
          let i11 ← lift (pb.u &&& i10)
          let i12 ← lift (UScalar.cast .Usize i11)
          scope_backend.Storage.wide_masks_uncached self i12
      let mb1 ←
        if binder
        then Result.ok (Std.UScalar.wrapping_shr_IScalar mb 1#i32)
        else Result.ok mb
      let combined ← lift (ma ||| mb1)
      let i9 ← lift (Std.UScalar.wrapping_shl_IScalar 1#u64 31#i32)
      if combined < i9
      then let u ← lift (UScalar.cast .U32 combined)
           Result.ok (Sum.inl u)
      else
        if combined = scope_backend.ALL_VARIABLES
        then Result.ok (Sum.inl scope_backend.U_ALL)
        else
          let s2 ←
            if combined = ma
            then
              do
              let i10 ← scope_backend.WIDE_BIT
              let i11 ← lift (pa.u &&& i10)
              if i11 != 0#u32
              then Result.ok (Sum.inr pa.u)
              else Result.ok (Sum.inl ())
            else Result.ok (Sum.inl ())
          match s2 with
          | Sum.inl _ =>
            let s3 ←
              if combined = mb
              then
                do
                let i10 ← scope_backend.WIDE_BIT
                let i11 ← lift (pb.u &&& i10)
                if i11 != 0#u32
                then Result.ok (Sum.inr pb.u)
                else Result.ok (Sum.inl ())
              else Result.ok (Sum.inl ())
            match s3 with
            | Sum.inl _ =>
              binaryWideInlineWrite self kind binder a b pa pb combined
            | Sum.inr i10 => Result.ok (Sum.inl i10)
          | Sum.inr i10 => Result.ok (Sum.inl i10)

private noncomputable def chooseBinaryInlineWrite (self : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (a b : U32) (pa pb : scope_backend.PackedNode) (i4 : U32) :
    Result BinaryInlineRoute := do
  if i4 = 0#u32
  then
    do
    let right_mask ←
      if binder
      then Result.ok (Std.UScalar.wrapping_shr_IScalar pb.u 1#i32)
      else Result.ok pb.u
    let u ← lift (pa.u ||| right_mask)
    Result.ok (Sum.inl (pa, pb, u))
  else
    if pa.rng < core.num.U16.MAX
    then
      if pb.rng < core.num.U16.MAX
      then
        do
        let s1 : _root_.Sum Std.U32 ((Option (Option Std.U32)) ×
          scope_backend.Storage) ←
          chooseWideBinaryInlineWrite self kind binder a b pa pb
        match s1 with
        | Sum.inl u => Result.ok (Sum.inl (pa, pb, u))
        | Sum.inr p => Result.ok (Sum.inr p)
      else Result.ok (Sum.inr (none, self))
    else Result.ok (Sum.inr (none, self))

private theorem binary_wide_inline_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {pa pb : scope_backend.PackedNode} {combined : U64} {r : InlineWriteResult}
    (call : binaryWideInlineWrite s kind binder a b pa pb combined = .ok (.inr r)) :
    r.2.strs = s.strs := by
  unfold binaryWideInlineWrite at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem binary_narrow_inline_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {pa pb : scope_backend.PackedNode} {u : U32} {r : InlineWriteResult}
    (call : binaryNarrowInlineWrite s kind binder a b pa pb u = .ok r) :
    r.2.strs = s.strs := by
  unfold binaryNarrowInlineWrite at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem choose_wide_binary_inline_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {pa pb : scope_backend.PackedNode} {r : InlineWriteResult}
    (call : chooseWideBinaryInlineWrite s kind binder a b pa pb = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold chooseWideBinaryInlineWrite at call
  by_cases leftAll : pa.u = scope_backend.U_ALL
  · rw [ite_eq_left leftAll] at call
    cases Result.ok_injective call
  · rw [ite_eq_right leftAll] at call
    by_cases rightAll : pb.u = scope_backend.U_ALL
    · rw [ite_eq_left rightAll] at call
      cases Result.ok_injective call
    · rw [ite_eq_right rightAll] at call
      simp only [lift, bind_ok] at call
      obtain ⟨leftWide, leftWideAt, call⟩ := bind_eq_ok call
      obtain ⟨leftMask, leftMaskAt, call⟩ := bind_eq_ok call
      obtain ⟨rightWide, rightWideAt, call⟩ := bind_eq_ok call
      obtain ⟨rightMask, rightMaskAt, call⟩ := bind_eq_ok call
      obtain ⟨shifted, shiftedAt, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call
      · split at call
        · cases Result.ok_injective call
        · obtain ⟨left, leftAt, call⟩ := bind_eq_ok call
          cases left with
          | inr mask => cases Result.ok_injective call
          | inl more =>
            obtain ⟨right, rightAt, call⟩ := bind_eq_ok call
            cases right with
            | inr mask => cases Result.ok_injective call
            | inl more => exact binary_wide_inline_strs call

private theorem choose_binary_inline_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b mask : U32} {pa pb : scope_backend.PackedNode} {r : InlineWriteResult}
    (call : chooseBinaryInlineWrite s kind binder a b pa pb mask = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold chooseBinaryInlineWrite at call
  by_cases narrow : mask = 0#u32
  · rw [ite_eq_left narrow] at call
    simp only [lift, bind_ok] at call
    obtain ⟨shifted, shiftedAt, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  · rw [ite_eq_right narrow] at call
    by_cases leftShort : pa.rng < core.num.U16.MAX
    · rw [ite_eq_left leftShort] at call
      by_cases rightShort : pb.rng < core.num.U16.MAX
      · rw [ite_eq_left rightShort] at call
        obtain ⟨route, routed, call⟩ := bind_eq_ok call
        cases route with
        | inl inlineMask => cases Result.ok_injective call
        | inr out =>
          cases Result.ok_injective call
          exact choose_wide_binary_inline_strs routed
      · rw [ite_eq_right rightShort] at call
        cases Result.ok_injective call
        rfl
    · rw [ite_eq_right leftShort] at call
      cases Result.ok_injective call
      rfl


theorem storage_push_binary_inline_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {r : Option (Option U32) × scope_backend.Storage}
    (call : s.push_binary_inline kind binder a b = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.push_binary_inline at call
  simp only [lift, bind_ok] at call
  obtain ⟨pa, leftAt, call⟩ := bind_eq_ok call
  obtain ⟨pb, rightAt, call⟩ := bind_eq_ok call
  obtain ⟨wide, wideAt, call⟩ := bind_eq_ok call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  have selected : chooseBinaryInlineWrite s kind binder a b pa pb ((pa.u ||| pb.u) &&& wide) =
      Result.ok route := by
    unfold chooseBinaryInlineWrite chooseWideBinaryInlineWrite binaryWideInlineWrite
    simp only [lift, bind_ok]
    exact routed
  cases route with
  | inl ready =>
    obtain ⟨pa, pb, u⟩ := ready
    apply binary_narrow_inline_strs (pa := pa) (pb := pb) (u := u) (kind := kind) (binder := binder)
      (a := a) (b := b)
    unfold binaryNarrowInlineWrite
    simp only [lift, bind_ok]
    exact call
  | inr ready =>
    cases Result.ok_injective call
    exact choose_binary_inline_strs selected

/-- The string arena is either preserved or extended with the literal from the node. -/
def StrArenaStep (arena : verified_arena.Arena (alloc.sync.Arc String)) (node : expr_ast.Node)
    (after : verified_arena.Arena (alloc.sync.Arc String)) : Prop :=
  after = arena ∨ ∃ str, node = .Str str ∧ arena.push str = .ok after

private abbrev InlineNodeStep := scope_backend.PackedNode ⊕ InlineWriteResult
private abbrev InlineLetRoute :=
  (scope_backend.PackedNode × scope_backend.PackedNode × scope_backend.PackedNode × U32) ⊕ InlineWriteResult

private noncomputable def chooseInlineLetWrite (self : scope_backend.Storage)
    (pt pv pb : scope_backend.PackedNode) (i6 : U32) : Result InlineLetRoute := do
  if i6 = 0#u32
  then
    do
    let i7 ← lift (pt.u ||| pv.u)
    let i8 ← lift (Std.UScalar.wrapping_shr_IScalar pb.u 1#i32)
    let u ← lift (i7 ||| i8)
    Result.ok (Sum.inl (pt, pv, pb, u))
  else
    if pt.rng < core.num.U16.MAX
    then
      if pv.rng < core.num.U16.MAX
      then
        if pb.rng < core.num.U16.MAX
        then
          do
          let i7 ← scope_backend.WIDE_BIT
          let i8 ← lift (pt.u &&& i7)
          let s2 : _root_.Sum _ ((Option (Option Std.U32)) × _) ←
            if i8 = 0#u32
            then Result.ok (Sum.inl ())
            else
              if pt.u = scope_backend.U_ALL
              then Result.ok (Sum.inl ())
              else Result.ok (Sum.inr (none, self))
          match s2 with
          | Sum.inl _ =>
            let i9 ← scope_backend.WIDE_BIT
            let i10 ← lift (pv.u &&& i9)
            let s3 : _root_.Sum _ ((Option (Option Std.U32)) × _) ←
              if i10 = 0#u32
              then Result.ok (Sum.inl ())
              else
                if pv.u = scope_backend.U_ALL
                then Result.ok (Sum.inl ())
                else Result.ok (Sum.inr (none, self))
            match s3 with
            | Sum.inl _ =>
              let i11 ← scope_backend.WIDE_BIT
              let i12 ← lift (pb.u &&& i11)
              if i12 = 0#u32
              then Result.ok (Sum.inl (pt, pv, pb, scope_backend.U_ALL))
              else
                if pb.u = scope_backend.U_ALL
                then Result.ok (Sum.inl (pt, pv, pb, scope_backend.U_ALL))
                else Result.ok (Sum.inr (none, self))
            | Sum.inr p => Result.ok (Sum.inr p)
          | Sum.inr p => Result.ok (Sum.inr p)
        else Result.ok (Sum.inr (none, self))
      else Result.ok (Sum.inr (none, self))
    else Result.ok (Sum.inr (none, self))

private noncomputable def finishInlineLetWrite (self : scope_backend.Storage) (t v b : U32)
    (pn pn1 pn2 : scope_backend.PackedNode) (u : U32) : Result InlineNodeStep := do
  let i7 ← verified_arena.Arena.len self.packed
  let o ← scope_backend.next_index i7
  match o with
  | none => Result.ok (Sum.inr (some none, self))
  | some index =>
    let i8 ← verified_arena.Arena.len self.extra
    let r ←
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i8
    match r with
    | core.result.Result.Ok extra_idx =>
      let ft ← scope_backend.PackedNode.inline_free pn
      let fv ← scope_backend.PackedNode.inline_free pn1
      let fb ← scope_backend.PackedNode.inline_free pn2
      let i9 ← lift (core.cmp.impls.OrdU16.max pn.rng pn1.rng)
      let i10 ← lift (core.num.U16.saturating_sub pn2.rng 1#u16)
      let rng ← lift (core.cmp.impls.OrdU16.max i9 i10)
      let i11 ← lift (pn.flags ||| pn1.flags)
      let i12 ← lift (i11 ||| pn2.flags)
      let i13 ← scope_backend.FLAG_POLY
      let poly ← lift (i12 &&& i13)
      let s2 : _root_.Sum Unit ((Option (Option Std.U32)) ×
        scope_backend.Storage) ←
        if ft < scope_backend.FREE_SAT
        then
          do
          let s3 : _root_.Sum _ ((Option (Option Std.U32)) × _) ←
            if fv < scope_backend.FREE_SAT
            then
              if fb < scope_backend.FREE_SAT
              then
                do
                let i14 ← lift (core.cmp.impls.OrdU8.max ft fv)
                let i15 ← lift (core.cmp.impls.OrdU8.max i14 fb)
                let i16 ←
                  lift (Std.UScalar.wrapping_shl_UScalar i15
                    scope_backend.FREE_SHIFT)
                let flags ← lift (i16 ||| poly)
                let a ←
                  verified_arena.Arena.push self.extra
                    (Array.make 2#usize ([v, b]) : Array Std.U32 2#usize)
                let a1 ←
                  verified_arena.Arena.push self.packed
                    ({
                       a := t,
                       b := extra_idx,
                       u,
                       kind := scope_backend.PackedKind.Let,
                       flags,
                       rng
                     } : scope_backend.PackedNode)
                Result.ok (Sum.inr (some o,
                  { self with packed := a1, extra := a }))
              else Result.ok (Sum.inl ())
            else Result.ok (Sum.inl ())
          match s3 with
          | Sum.inl _ => Result.ok (Sum.inl ())
          | Sum.inr _ => Result.ok s3
        else Result.ok (Sum.inl ())
      match s2 with
      | Sum.inl _ =>
        let free_t ←
          if ft < scope_backend.FREE_SAT
          then Result.ok (core.convert.num.FromU32U8.from ft)
          else scope_backend.Storage.free_slow self t
        let free_v ←
          if fv < scope_backend.FREE_SAT
          then Result.ok (core.convert.num.FromU32U8.from fv)
          else scope_backend.Storage.free_slow self v
        if fb < scope_backend.FREE_SAT
        then
          let free_b ← lift (core.convert.num.FromU32U8.from fb)
          let i14 ← lift (core.cmp.impls.OrdU32.max free_t free_v)
          let free ← lift (core.cmp.impls.OrdU32.max i14 free_b)
          let i15 ←
            lift (Std.UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT
              scope_backend.FREE_SHIFT)
          let flags ← lift (i15 ||| poly)
          let a ←
            verified_arena.Arena.push self.extra
              (Array.make 2#usize ([v, b]) : Array Std.U32 2#usize)
          let a1 ←
            verified_arena.Arena.push self.packed
              ({
                 a := t,
                 b := extra_idx,
                 u,
                 kind := scope_backend.PackedKind.Let,
                 flags,
                 rng
               } : scope_backend.PackedNode)
          let self1 ←
            scope_backend.Storage.record_free_bound
              { self with packed := a1, extra := a } index free
          Result.ok (Sum.inr (some o, self1))
        else
          let free_b ← scope_backend.Storage.free_slow self b
          let i14 ← lift (core.cmp.impls.OrdU32.max free_t free_v)
          let free ← lift (core.cmp.impls.OrdU32.max i14 free_b)
          let i15 ←
            lift (Std.UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT
              scope_backend.FREE_SHIFT)
          let flags ← lift (i15 ||| poly)
          let a ←
            verified_arena.Arena.push self.extra
              (Array.make 2#usize ([v, b]) : Array Std.U32 2#usize)
          let a1 ←
            verified_arena.Arena.push self.packed
              ({
                 a := t,
                 b := extra_idx,
                 u,
                 kind := scope_backend.PackedKind.Let,
                 flags,
                 rng
               } : scope_backend.PackedNode)
          let self1 ←
            scope_backend.Storage.record_free_bound
              { self with packed := a1, extra := a } index free
          Result.ok (Sum.inr (some o, self1))
      | Sum.inr p => Result.ok (Sum.inr p)
    | core.result.Result.Err _ => Result.ok (Sum.inr (some none, self))

private noncomputable def prepareInlineLet (self : scope_backend.Storage) (t v b : U32) : Result InlineNodeStep := do
  let i ← lift (UScalar.cast .Usize t)
  let pt ← scope_backend.Storage.packed_uncached self i
  let i1 ← lift (UScalar.cast .Usize v)
  let pv ← scope_backend.Storage.packed_uncached self i1
  let i2 ← lift (UScalar.cast .Usize b)
  let pb ← scope_backend.Storage.packed_uncached self i2
  let i3 ← lift (pt.u ||| pv.u)
  let i4 ← lift (i3 ||| pb.u)
  let i5 ← scope_backend.WIDE_BIT
  let i6 ← lift (i4 &&& i5)
  let step ← chooseInlineLetWrite self pt pv pb i6
  match step with
  | .inl ready =>
    let (pn, pn1, pn2, u) := ready
    finishInlineLetWrite self t v b pn pn1 pn2 u
  | .inr stopped => Result.ok (.inr stopped)

private noncomputable def prepareInlineNode (self : scope_backend.Storage) (node : expr_ast.Node)
    (leaf : Bool) : Result InlineNodeStep := do
  match node with
  | expr_ast.Node.Bound i =>
    do
    let s1 : _root_.Sum (_ × Std.U32 × _) ((Option (Option Std.U32)) × _) ←
      if i < 31#u32
      then
        do
        let i1 ← lift (Std.U32.wrapping_shl 1#u32 i)
        let i2 ← lift (Std.U32.wrapping_add i 1#u32)
        let i3 ← lift (UScalar.cast .U16 i2)
        Result.ok (Sum.inl (i, i1, i3))
      else
        if i < 64#u32
        then
          do
          let i1 ← verified_arena.Arena.len self.packed
          let o ← scope_backend.next_index i1
          match o with
          | none => Result.ok (Sum.inr (some none, self))
          | some _ =>
            let i2 ← verified_arena.Arena.len self.wide_masks
            let r ←
              core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i2
            match r with
            | core.result.Result.Ok wide_idx =>
              let i3 ← scope_backend.WIDE_BIT
              let i4 ← lift (Std.U32.wrapping_sub i3 1#u32)
              if wide_idx >= i4
              then Result.ok (Sum.inr (some none, self))
              else
                let i5 ← lift (Std.U64.wrapping_shl 1#u64 i)
                let a ← verified_arena.Arena.push self.wide_masks i5
                let i6 ← scope_backend.WIDE_BIT
                let i7 ← lift (i6 ||| wide_idx)
                let i8 ← lift (Std.U32.wrapping_add i 1#u32)
                let i9 ← lift (UScalar.cast .U16 i8)
                let a1 ←
                  verified_arena.Arena.push self.packed
                    ({
                       a := i,
                       b := 0#u32,
                       u := i7,
                       kind := scope_backend.PackedKind.Bound,
                       flags := 0#u8,
                       rng := i9
                     } : scope_backend.PackedNode)
                Result.ok (Sum.inr (some o,
                  { self with packed := a1, wide_masks := a }))
            | core.result.Result.Err _ => Result.ok (Sum.inr (some none, self))
        else
          do
          let i1 ← lift (core.convert.num.FromU32U16.from core.num.U16.MAX)
          let i2 ← lift (Std.U32.wrapping_sub i1 1#u32)
          let b ←
            core.ops.range.Range.contains core.cmp.PartialOrdU32
              core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
              { start := 64#u32, «end» := i2 } i
          if b
          then
            let i3 ← lift (Std.U32.wrapping_add i 1#u32)
            let i4 ← lift (UScalar.cast .U16 i3)
            Result.ok (Sum.inl (i, scope_backend.U_ALL, i4))
          else Result.ok (Sum.inr (none, self))
    match s1 with
    | Sum.inl t =>
      let (i1, i2, i3) := t
      Result.ok (Sum.inl
        ({
           a := i1,
           b := 0#u32,
           u := i2,
           kind := scope_backend.PackedKind.Bound,
           flags := 0#u8,
           rng := i3
         } : scope_backend.PackedNode))
    | Sum.inr p => Result.ok (Sum.inr p)
  | expr_ast.Node.Free _ => Result.ok (Sum.inr (none, self))
  | expr_ast.Node.Sort l =>
    do
    let i ← lift (core.convert.num.FromU8Bool.from leaf)
    Result.ok (Sum.inl
      ({
         a := l,
         b := 0#u32,
         u := 0#u32,
         kind := scope_backend.PackedKind.Sort,
         flags := i,
         rng := 0#u16
       } : scope_backend.PackedNode))
  | expr_ast.Node.Const n us =>
    do
    let slice ← expr_ast.universe_args.UniverseArgs.as_slice us
    let b ← core.slice.Slice.is_empty slice
    let s1 : _root_.Sum _ ((Option (Option Std.U32)) × _) ←
      if b
      then Result.ok (Sum.inl 0#u32)
      else
        let i := Slice.len slice
        if i = 1#usize
        then
          do
          let i1 ← Slice.index_usize slice 0#usize
          let i2 ← scope_backend.WIDE_BIT
          if i1 < i2
          then
            let i3 ← Slice.index_usize slice 0#usize
            let i4 ← scope_backend.WIDE_BIT
            let b1 ← lift (i4 ||| i3)
            Result.ok (Sum.inl b1)
          else Result.ok (Sum.inr (none, self))
        else Result.ok (Sum.inr (none, self))
    match s1 with
    | Sum.inl b1 =>
      let i ← lift (core.convert.num.FromU8Bool.from leaf)
      Result.ok (Sum.inl
        ({
           a := n,
           b := b1,
           u := 0#u32,
           kind := scope_backend.PackedKind.Const,
           flags := i,
           rng := 0#u16
         } : scope_backend.PackedNode))
    | Sum.inr p => Result.ok (Sum.inr p)
  | expr_ast.Node.App a b =>
    do
    let (o, self1) ←
      scope_backend.Storage.push_binary_inline self
        scope_backend.PackedKind.App false a b
    Result.ok (Sum.inr (o, self1))
  | expr_ast.Node.Lam a b =>
    do
    let (o, self1) ←
      scope_backend.Storage.push_binary_inline self
        scope_backend.PackedKind.Lam true a b
    Result.ok (Sum.inr (o, self1))
  | expr_ast.Node.Pi a b =>
    do
    let (o, self1) ←
      scope_backend.Storage.push_binary_inline self
        scope_backend.PackedKind.Pi true a b
    Result.ok (Sum.inr (o, self1))
  | .Let ty value body => prepareInlineLet self ty value body
  | expr_ast.Node.Proj n i s1 =>
    do
    let i1 ← lift (UScalar.cast .Usize s1)
    let ps ← scope_backend.Storage.packed_uncached self i1
    if ps.rng = core.num.U16.MAX
    then Result.ok (Sum.inr (none, self))
    else
      let i2 ← scope_backend.WIDE_BIT
      let i3 ← lift (ps.u &&& i2)
      let s2 : _root_.Sum _ ((Option (Option Std.U32)) × _) ←
        if i3 != 0#u32
        then
          if ps.u != scope_backend.U_ALL
          then Result.ok (Sum.inr (none, self))
          else Result.ok (Sum.inl ())
        else Result.ok (Sum.inl ())
      match s2 with
      | Sum.inl _ =>
        let i4 ← verified_arena.Arena.len self.packed
        let o ← scope_backend.next_index i4
        match o with
        | none => Result.ok (Sum.inr (some none, self))
        | some index =>
          let i5 ← verified_arena.Arena.len self.extra
          let r ←
            core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i5
          match r with
          | core.result.Result.Ok extra_idx =>
            let a ←
              verified_arena.Arena.push self.extra
                (Array.make 2#usize ([n, i]) : Array Std.U32 2#usize)
            let a1 ←
              verified_arena.Arena.push self.packed
                {
                  ps
                    with
                    a := s1,
                    b := extra_idx,
                    kind := scope_backend.PackedKind.Proj
                }
            let i6 ← scope_backend.PackedNode.inline_free ps
            if i6 = scope_backend.FREE_SAT
            then
              let free ←
                scope_backend.Storage.free_slow
                  { self with packed := a1, extra := a } s1
              let self1 ←
                scope_backend.Storage.record_free_bound
                  { self with packed := a1, extra := a } index free
              Result.ok (Sum.inr (some o, self1))
            else
              Result.ok (Sum.inr (some o, { self with packed := a1, extra := a }))
          | core.result.Result.Err _ => Result.ok (Sum.inr (some none, self))
      | Sum.inr p => Result.ok (Sum.inr p)
  | expr_ast.Node.Nat v =>
    do
    let i ← verified_arena.Arena.len self.packed
    let o ← scope_backend.next_index i
    match o with
    | none => Result.ok (Sum.inr (some none, self))
    | some _ =>
      let i1 ← verified_arena.Arena.len self.nats
      let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i1
      match r with
      | core.result.Result.Ok nat_idx =>
        let a ← lift (alloc.sync.Arc.clone v)
        let a1 ← verified_arena.Arena.push self.nats a
        let a2 ←
          verified_arena.Arena.push self.packed
            ({
               a := nat_idx,
               b := 0#u32,
               u := 0#u32,
               kind := scope_backend.PackedKind.Nat,
               flags := 0#u8,
               rng := 0#u16
             } : scope_backend.PackedNode)
        Result.ok (Sum.inr (some o, { self with packed := a2, nats := a1 }))
      | core.result.Result.Err _ => Result.ok (Sum.inr (some none, self))
  | expr_ast.Node.Str v =>
    do
    let i ← verified_arena.Arena.len self.packed
    let o ← scope_backend.next_index i
    match o with
    | none => Result.ok (Sum.inr (some none, self))
    | some _ =>
      let i1 ← verified_arena.Arena.len self.strs
      let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i1
      match r with
      | core.result.Result.Ok str_idx =>
        let a ← lift (alloc.sync.Arc.clone v)
        let a1 ← verified_arena.Arena.push self.strs a
        let a2 ←
          verified_arena.Arena.push self.packed
            ({
               a := str_idx,
               b := 0#u32,
               u := 0#u32,
               kind := scope_backend.PackedKind.Str,
               flags := 0#u8,
               rng := 0#u16
             } : scope_backend.PackedNode)
        Result.ok (Sum.inr (some o, { self with packed := a2, strs := a1 }))
      | core.result.Result.Err _ => Result.ok (Sum.inr (some none, self))

private theorem choose_inline_let_strs {s : scope_backend.Storage} {pt pv pb : scope_backend.PackedNode}
    {mask : U32} {r : InlineWriteResult}
    (call : chooseInlineLetWrite s pt pv pb mask = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold chooseInlineLetWrite at call
  simp only [lift, bind_ok] at call
  wind_using call []
  all_goals cases Result.ok_injective call
  all_goals rfl

private theorem finish_inline_let_strs {s : scope_backend.Storage} {ty value body : U32}
    {pt pv pb : scope_backend.PackedNode} {mask : U32} {r : InlineWriteResult}
    (call : finishInlineLetWrite s ty value body pt pv pb mask = .ok (.inr r)) :
    r.2.strs = s.strs := by
  unfold finishInlineLetWrite at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem prepare_inline_let_strs {s : scope_backend.Storage} {ty value body : U32} {r : InlineWriteResult}
    (call : prepareInlineLet s ty value body = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold prepareInlineLet at call
  simp only [lift, bind_ok] at call
  obtain ⟨pt, tyAt, call⟩ := bind_eq_ok call
  obtain ⟨pv, valueAt, call⟩ := bind_eq_ok call
  obtain ⟨pb, bodyAt, call⟩ := bind_eq_ok call
  obtain ⟨wide, wideAt, call⟩ := bind_eq_ok call
  obtain ⟨step, stepAt, call⟩ := bind_eq_ok call
  cases step with
  | inl ready =>
    obtain ⟨pn, pn1, pn2, mask⟩ := ready
    exact finish_inline_let_strs (ty := ty) (value := value) (body := body)
      (pt := pn) (pv := pn1) (pb := pn2) (mask := mask) call
  | inr stopped =>
    cases Result.ok_injective call
    exact choose_inline_let_strs stepAt

private theorem prepare_inline_bound_strs {s : scope_backend.Storage} {r : InlineWriteResult}
    {index : U32} {leaf : Bool}
    (call : prepareInlineNode s (.Bound index) leaf = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold prepareInlineNode at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals cases Result.ok_injective call
  all_goals rfl

private theorem prepare_inline_const_strs {s : scope_backend.Storage} {r : InlineWriteResult}
    {key : U32} {args : expr_ast.universe_args.UniverseArgs} {leaf : Bool}
    (call : prepareInlineNode s (.Const key args) leaf = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold prepareInlineNode at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals cases Result.ok_injective call
  all_goals rfl

private theorem prepare_inline_proj_strs {s : scope_backend.Storage} {r : InlineWriteResult}
    {key field operand : U32} {leaf : Bool}
    (call : prepareInlineNode s (.Proj key field operand) leaf = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold prepareInlineNode at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem prepare_inline_nat_strs {s : scope_backend.Storage} {r : InlineWriteResult}
    {literal : alloc.sync.Arc num_bigint.biguint.BigUint} {leaf : Bool}
    (call : prepareInlineNode s (.Nat literal) leaf = .ok (.inr r)) : r.2.strs = s.strs := by
  unfold prepareInlineNode at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals cases Result.ok_injective call
  all_goals rfl

private theorem prepare_inline_str_strs {s : scope_backend.Storage} {r : InlineWriteResult}
    {literal : alloc.sync.Arc String} {leaf : Bool}
    (call : prepareInlineNode s (.Str literal) leaf = .ok (.inr r)) : StrArenaStep s.strs (.Str literal) r.2.strs := by
  unfold prepareInlineNode at call
  simp only [lift, bind_ok] at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | exact .inl rfl | exact .inr ⟨_, rfl, by assumption⟩

private theorem prepare_inline_node_strs {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : InlineWriteResult} (call : prepareInlineNode s node leaf = .ok (.inr r)) :
    StrArenaStep s.strs node r.2.strs := by
  cases node with
  | Bound index => exact .inl (prepare_inline_bound_strs call)
  | Const key args => exact .inl (prepare_inline_const_strs call)
  | Proj key field operand => exact .inl (prepare_inline_proj_strs call)
  | Nat literal => exact .inl (prepare_inline_nat_strs call)
  | Str literal => exact prepare_inline_str_strs call
  | Let ty value body =>
    exact .inl (prepare_inline_let_strs (ty := ty) (value := value) (body := body) call)
  | Free key =>
    unfold prepareInlineNode at call
    cases Result.ok_injective call
    exact .inl rfl
  | «Sort» key =>
    unfold prepareInlineNode at call
    simp only [lift, bind_ok] at call
    cases Result.ok_injective call
  | App left right | Lam left right | Pi left right =>
    unfold prepareInlineNode at call
    obtain ⟨⟨out, store⟩, pushed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .inl (storage_push_binary_inline_strs pushed)

theorem tryPushInline_strs {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (call : s.try_push_inline node leaf = .ok r) : StrArenaStep s.strs node r.2.strs := by
  unfold scope_backend.Storage.try_push_inline at call
  obtain ⟨step, prepared, call⟩ := bind_eq_ok call
  have nodeStep : prepareInlineNode s node leaf = Result.ok step := prepared
  cases step with
  | inl packed =>
    obtain ⟨length, lenAt, call⟩ := bind_eq_ok call
    obtain ⟨index, indexAt, call⟩ := bind_eq_ok call
    cases index with
    | none => cases Result.ok_injective call; exact .inl rfl
    | some index =>
      obtain ⟨arena, arenaAt, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact .inl rfl
  | inr done =>
    cases Result.ok_injective call
    exact prepare_inline_node_strs nodeStep

private def packedString : expr_ast.Node → Option (alloc.sync.Arc String)
  | .Str text => some text
  | _ => none

private abbrev PackFields :=
  U32 × scope_backend.PackedKind × U32 × U32 × Option (Array U32 2#usize) ×
    Option expr_ast.universe_args.UniverseArgs × Option (alloc.sync.Arc num_bigint.biguint.BigUint) ×
    Option (alloc.sync.Arc String)

private noncomputable def preparePackedNode (self : scope_backend.Storage) (node : expr_ast.Node) (val : U32) :
    Result (PackFields ⊕ (Option U32 × scope_backend.Storage)) := do
  match node with
  | expr_ast.Node.Bound i1 =>
    Result.ok (Sum.inl (val, scope_backend.PackedKind.Bound, i1, 0#u32, none,
      none, none, none))
  | expr_ast.Node.Free i1 =>
    Result.ok (Sum.inl (val, scope_backend.PackedKind.Free, i1, 0#u32, none, none,
      none, none))
  | expr_ast.Node.Sort l =>
    Result.ok (Sum.inl (val, scope_backend.PackedKind.Sort, l, 0#u32, none, none,
      none, none))
  | expr_ast.Node.Const n us =>
    do
    let slice ← expr_ast.universe_args.UniverseArgs.as_slice us
    let b ← core.slice.Slice.is_empty slice
    let s1 : _root_.Sum (Std.U32 × Std.U32 × (Option
      expr_ast.universe_args.UniverseArgs)) ((Option Std.U32) ×
      scope_backend.Storage) ←
      if b
      then Result.ok (Sum.inl (n, 0#u32, none))
      else
        do
        let i1 := Slice.len slice
        let s2 : _root_.Sum _ (_ × _ × (Option
          expr_ast.universe_args.UniverseArgs)) ←
          if i1 = 1#usize
          then
            do
            let i2 ← Slice.index_usize slice 0#usize
            let i3 ← scope_backend.WIDE_BIT
            if i2 < i3
            then
              let i4 ← Slice.index_usize slice 0#usize
              let i5 ← scope_backend.WIDE_BIT
              let i6 ← lift (i5 ||| i4)
              Result.ok (Sum.inr (n, i6, none))
            else Result.ok (Sum.inl ())
          else Result.ok (Sum.inl ())
        let s3 : _root_.Sum (Std.U32 × Std.U32 × (Option
          expr_ast.universe_args.UniverseArgs)) ((Option Std.U32) × _) ←
          match s2 with
          | Sum.inl _ =>
            do
            let i2 := Slice.len slice
            let r ←
              core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
                i2
            let o1 ← core.result.Result.ok r
            match o1 with
            | some _ =>
              let off ← verified_arena.Arena.len self.level_args
              let o2 ← lift (Usize.checked_add off 1#usize)
              match o2 with
              | some val1 =>
                let i3 := Slice.len slice
                let o3 ← lift (Usize.checked_add val1 i3)
                match o3 with
                | some val2 =>
                  let i4 ← scope_backend.WIDE_BIT
                  let i5 ← lift (UScalar.cast .Usize i4)
                  let i6 ← lift (Std.Usize.wrapping_sub i5 1#usize)
                  if val2 > i6
                  then Result.ok (Sum.inr (none, self))
                  else
                    let i7 ← lift (Std.Usize.wrapping_add off 1#usize)
                    let r1 ←
                      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
                        i7
                    let o4 ← core.result.Result.ok r1
                    match o4 with
                    | some val3 => Result.ok (Sum.inl (n, val3, some us))
                    | none => Result.ok (Sum.inr (none, self))
                | none => Result.ok (Sum.inr (none, self))
              | none => Result.ok (Sum.inr (none, self))
            | none => Result.ok (Sum.inr (none, self))
          | Sum.inr t => Result.ok (Sum.inl t)
        match s3 with
        | Sum.inl _ => Result.ok s3
        | Sum.inr _ => Result.ok s3
    match s1 with
    | Sum.inl t =>
      let (i1, i2, o1) := t
      Result.ok (Sum.inl (val, scope_backend.PackedKind.Const, i1, i2, none, o1,
        none, none))
    | Sum.inr p => Result.ok (Sum.inr p)
  | expr_ast.Node.App f x =>
    Result.ok (Sum.inl (val, scope_backend.PackedKind.App, f, x, none, none, none,
      none))
  | expr_ast.Node.Lam d body =>
    Result.ok (Sum.inl (val, scope_backend.PackedKind.Lam, d, body, none, none,
      none, none))
  | expr_ast.Node.Pi d body =>
    Result.ok (Sum.inl (val, scope_backend.PackedKind.Pi, d, body, none, none,
      none, none))
  | expr_ast.Node.Let t v body =>
    do
    let i1 ← verified_arena.Arena.len self.extra
    let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i1
    let o1 ← core.result.Result.ok r
    match o1 with
    | some val1 =>
      Result.ok (Sum.inl (val, scope_backend.PackedKind.Let, t, val1, some
        (Array.make 2#usize ([v, body]) : Array Std.U32 2#usize), none,
        none, none))
    | none => Result.ok (Sum.inr (none, self))
  | expr_ast.Node.Proj n i1 s1 =>
    do
    let i2 ← verified_arena.Arena.len self.extra
    let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i2
    let o1 ← core.result.Result.ok r
    match o1 with
    | some val1 =>
      Result.ok (Sum.inl (val, scope_backend.PackedKind.Proj, s1, val1, some
        (Array.make 2#usize ([n, i1]) : Array Std.U32 2#usize), none, none,
        none))
    | none => Result.ok (Sum.inr (none, self))
  | expr_ast.Node.Nat v =>
    do
    let i1 ← verified_arena.Arena.len self.nats
    let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i1
    let o1 ← core.result.Result.ok r
    match o1 with
    | some val1 =>
      Result.ok (Sum.inl (val, scope_backend.PackedKind.Nat, val1, 0#u32, none,
        none, some v, none))
    | none => Result.ok (Sum.inr (none, self))
  | expr_ast.Node.Str v =>
    do
    let i1 ← verified_arena.Arena.len self.strs
    let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i1
    let o1 ← core.result.Result.ok r
    match o1 with
    | some val1 =>
      Result.ok (Sum.inl (val, scope_backend.PackedKind.Str, val1, 0#u32, none,
        none, none, some v))
    | none => Result.ok (Sum.inr (none, self))

private theorem prepare_packed_node_fields {store : scope_backend.Storage} {node : expr_ast.Node}
    {index : U32} {step : PackFields ⊕ (Option U32 × scope_backend.Storage)}
    (call : preparePackedNode store node index = Result.ok step) :
    match step with
    | .inl (_, _, _, _, _, _, _, text) => text = packedString node
    | .inr stopped => stopped.1 = none := by
  cases node <;> unfold preparePackedNode at call <;> simp only [lift, bind_ok] at call <;> unwind call
  all_goals cases Result.ok_injective call
  all_goals rfl

private theorem packed_string_step {before after : verified_arena.Arena (alloc.sync.Arc String)}
    {node : expr_ast.Node}
    (write : (match packedString node with
      | none => Result.ok before
      | some text => before.push text) = Result.ok after) :
    StrArenaStep before node after := by
  cases node
  case Str text => exact .inr ⟨text, rfl, write⟩
  all_goals exact .inl (Result.ok_injective write).symm

private theorem packPush_strs {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (call : s.pack_and_push node mt = .ok r) : StrArenaStep s.strs node r.2.strs := by
  obtain ⟨out, store⟩ := r
  cases out with
  | none => exact .inl (congrArg scope_backend.Storage.strs (pack_and_push_none call))
  | some result =>
    unfold scope_backend.Storage.pack_and_push at call
    obtain ⟨length, lenAt, call⟩ := bind_eq_ok call
    obtain ⟨index, indexAt, call⟩ := bind_eq_ok call
    cases index with
    | none => cases (Prod.mk.inj (Result.ok_injective call)).1
    | some index =>
      obtain ⟨step, stepAt, call⟩ := bind_eq_ok call
      have prepared : preparePackedNode s node index = Result.ok step := stepAt
      have selection := prepare_packed_node_fields prepared
      cases step with
      | inr stopped =>
        cases Result.ok_injective call
        cases selection
      | inl next =>
        obtain ⟨index, kind, a, b, extra, levels, nat, string⟩ := next
        have stringAt : string = packedString node := selection
        dsimp only at call
        obtain ⟨range, rangeAt, call⟩ := bind_eq_ok call
        obtain ⟨mask, maskAt, call⟩ := bind_eq_ok call
        cases mask with
        | inr stopped =>
          have refused : stopped.1 = none := by
            split at maskAt <;> simp only [wide_bit_eq, lift, bind_ok] at maskAt <;> unwind maskAt
            all_goals cases Result.ok_injective maskAt
            all_goals rfl
          cases Result.ok_injective call
          cases refused
        | inl fields =>
          obtain ⟨u, wide, range⟩ := fields
          dsimp only at call
          obtain ⟨extraArena, extraAt, call⟩ := bind_eq_ok call
          obtain ⟨levelArena, levelAt, call⟩ := bind_eq_ok call
          obtain ⟨natArena, natAt, call⟩ := bind_eq_ok call
          obtain ⟨strArena, push, call⟩ := bind_eq_ok call
          obtain ⟨wideArena, wideAt, call⟩ := bind_eq_ok call
          obtain ⟨flags, flagsAt, call⟩ := bind_eq_ok call
          obtain ⟨packedArena, packedAt, call⟩ := bind_eq_ok call
          have step := packed_string_step (stringAt ▸ push)
          simp only [lift, bind_ok] at call
          split at call
          · obtain ⟨updated, recorded, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            rw [recordFree_strs recorded]
            exact step
          · cases Result.ok_injective call
            exact step

theorem pushSlow_strs {s : scope_backend.Storage} {node : expr_ast.Node} {poly : Bool}
    {r : Option U32 × scope_backend.Storage}
    (call : s.push_node_slow node poly = .ok r) : StrArenaStep s.strs node r.2.strs := by
  unfold scope_backend.Storage.push_node_slow at call
  obtain ⟨metadata, _, call⟩ := bind_eq_ok call
  cases metadata with
  | none => cases Result.ok_injective call; exact .inl rfl
  | some => exact packPush_strs call

/-- Pushing any node other than a string literal leaves the string arena intact. -/
theorem storage_push_node_slow_strs {s : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {out : Option U32 × scope_backend.Storage}
    (other : ∀ str, node ≠ .Str str)
    (call : s.push_node_slow node poly = .ok out) : out.2.strs = s.strs := by
  rcases pushSlow_strs call with same | ⟨str, kind, _⟩
  · exact same
  · exact (other str kind).elim

/-- Constructing a free variable preserves the string arena. -/
theorem freeVariable_strs {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.free_variable at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem same_after_hint {st output : scope_backend.Storage} {hash : U64} {key id : U32}
    (call : (do
      let tag ← lift (UScalar.cast .U32 hash)
      let hints ← st.hints.insert tag id
      .ok (some id, { st with hints := hints })) = Result.ok (some key, output)) :
    output.strs = st.strs := by
  simp only [lift, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rfl

private theorem constructArtifact_strs {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (wf : TermStoreWF s)
    (call : s.construct_artifact node poly = .ok (some key, s')) : StrArenaStep s.strs node s'.strs := by
  unfold scope_backend.Storage.construct_artifact scope_backend.Storage.node at call
  split at call
  · exact .inl (freeVariable_strs call)
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
        obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
        cases hit with
        | none => cases Result.ok_injective foundAt
        | some =>
          cases Sum.inr.inj (Result.ok_injective foundAt)
          cases Result.ok_injective call
          exact .inl rfl
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        cases inlineResult with
        | none =>
          cases (try_push_inline_spec wf inlineAt : inline = s)
          obtain ⟨⟨slowResult, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
          cases slowResult with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            rw [same_after_hint call]
            exact pushSlow_strs slowAt
        | some inlineKey =>
          cases inlineKey with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            rw [same_after_hint call]
            exact tryPushInline_strs inlineAt
    · simp only [Bool.eq_false_iff.mpr okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call

private def StringBytesOK (str : alloc.sync.Arc String) : Prop :=
  ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
    alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
    alloc.string.String.from_utf8 v = .ok (.Ok str)

private theorem strBytesOK_of_owned {str : alloc.sync.Arc String} {field : Str}
    (made : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str field =
      .ok (alloc.sync.Arc.deref str)) : StringBytesOK str := by
  have asStr : StdModel.stringOfStr field = .ok str := made
  have valid : StdModel.utf8Error field.val 0 = none := by
    unfold StdModel.stringOfStr at asStr
    split at asStr
    · exact Leap.Image.utf8Error_of_fromUTF8 _ (by assumption) _
    · exact (vis_not_ok asStr).elim
  obtain ⟨vec, converted, val⟩ :=
    Leap.Image.spec_eq_ok (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 field (fun _ _ => rfl))
  have same : alloc.vec.Vec.deref vec = field := by
    subst field
    apply Slice.ext
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  refine ⟨field, vec, strOfString_stringOfStr asStr, converted, ?_⟩
  unfold alloc.string.String.from_utf8 core.str.converts.from_utf8
  simp only [same, valid, bind_ok, asStr]

/-- A completed hinted string-node write has read the literal's UTF-8 bytes. -/
theorem nodeStringBytesOK {s sc : scope_backend.Storage} {str : alloc.sync.Arc String}
    {poly : Bool} {key : U32}
    (call : s.node (.Str str) poly true = .ok (some key, sc)) : StringBytesOK str := by
  unfold scope_backend.Storage.node at call
  simp only [↓reduceIte] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨ready, _, call⟩ := bind_eq_ok call
  cases ready with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨hash, hashAt, _⟩ := bind_eq_ok call
    unfold verified_node_eq.fingerprint at hashAt
    simp only [lift, bind_ok] at hashAt
    obtain ⟨bytes, encoded, _⟩ := bind_eq_ok hashAt
    change StdModel.strOfString str = .ok bytes at encoded
    have roundtrip := Leap.Image.utf8_strOfString encoded
    have owned : StdModel.stringOfStr bytes = .ok str := by
      unfold StdModel.stringOfStr
      change (match Leap.Image.utf8 (Leap.Image.bytesN bytes.val) with
        | some text => Result.ok text
        | none => Result.fail _) = .ok str
      rw [roundtrip]
    exact strBytesOK_of_owned owned

private theorem preserveNodeStrs {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (store : TermStoreWF s)
    (stringBytes : ∀ str, node = .Str str → StringBytesOK str)
    (prior : ∀ i str, arenaCell s.strs i = some str → StringBytesOK str)
    (call : s.node node poly true = .ok (some key, sc)) :
    ∀ i str, arenaCell sc.strs i = some str → StringBytesOK str := by
  have spec := storage_node_spec store call
  intro i str cell
  rcases constructArtifact_strs store (show s.construct_artifact node poly = _ from call) with same | ⟨added, rfl, push⟩
  · exact prior i str (by rwa [← same])
  · have room : arenaLen s.strs < Usize.max := by
      have addedCall := push
      unfold verified_arena.Arena.push at addedCall
      obtain ⟨tail, written, done⟩ := bind_eq_ok addedCall
      have length := congrArg List.length (Leap.Refinement.Models.vec_push_val written)
      have after := spec.1.strs.bounded
      have newTail : sc.strs.tail = tail :=
        (congrArg verified_arena.Arena.tail (Result.ok_injective done)).symm
      have baseEq : sc.strs.base = s.strs.base :=
        (congrArg verified_arena.Arena.base (Result.ok_injective done)).symm
      simp only [arenaLen, baseEq, newTail, length, List.length_append, List.length_singleton] at after ⊢
      omega
    obtain ⟨_, _, _, latest, others⟩ := arena_push_wf store.strs room push
    by_cases new : i = arenaLen s.strs
    · rw [new, latest] at cell
      cases Option.some.inj cell
      exact stringBytes _ rfl
    · exact prior i str (by rwa [others i new] at cell)

/-- String arena entries remain UTF-8 during hinted node construction. The
fingerprint of a newly interned string reads its UTF-8 bytes first. -/
theorem storage_node_strs_utf8 {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (store : TermStoreWF s)
    (prior : ∀ i str, arenaCell s.strs i = some str → StringBytesOK str)
    (call : s.node node poly true = .ok (some key, sc)) :
    ∀ i str, arenaCell sc.strs i = some str → StringBytesOK str := by
  apply preserveNodeStrs store _ prior call
  intro str isString
  subst node
  exact nodeStringBytesOK call

/-- The term reader's node construction preserves the UTF-8 round trip of every
string-arena entry. A new string comes from the decoded byte slice of its wire record. -/
theorem TermNodeAt.construct_strs_utf8 {s sc : scope_backend.Storage}
    {a : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {rec : ModuleWire.TermRec} {node : expr_ast.Node} {poly : Bool} {key : U32}
    (operand : TermNodeAt a imports rec node) (store : TermStoreWF s)
    (prior : ∀ i str, arenaCell s.strs i = some str → StringBytesOK str)
    (call : s.construct_artifact node poly = .ok (some key, sc)) :
    ∀ i str, arenaCell sc.strs i = some str → StringBytesOK str := by
  apply preserveNodeStrs store _ prior call
  intro str isString
  subst node
  cases rec <;> try exact operand.elim
  obtain ⟨field, _, made⟩ := operand
  exact strBytesOK_of_owned made

private theorem TermRowsRead.level_frame {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    outRows.levels = rows.levels ∧ outRows.level_parameters = rows.level_parameters := by
  induction trace with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ ih => exact ih

/-- The ordered syntax passes preserve the physical store before any payload
row is checked. Imported universe operands are read at their actual table slots. -/
theorem ReplayBinds.syntax_store {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses)
    (store : StoreOK opened.t.u.levels opened.t.scope)
    (levels : LevelArenaWF opened.t.u.levels) (inst : InstOK opened.t)
    (imported : ImportedUniversesOK opened.t.u.levels call.imported.deref) :
    StoreOK call.afterTerms.t.u.levels call.afterTerms.t.scope ∧
      LevelArenaWF call.afterTerms.t.u.levels ∧ InstOK call.afterTerms.t ∧
      ArenaExtends opened.t.u.levels call.afterTerms.t.u.levels ∧
      TermArenasExtend opened.t.scope call.afterTerms.t.scope ∧
      LocalUniversesOK call.afterTerms.t.u.levels rows := by
  obtain ⟨_, _, _, afterNames, _, named, _, _, _, _, _, names, _, _, levelRows⟩ := read_tables_rows call.readTables
  obtain ⟨namedTerms, namedLevels, namedFlags⟩ := names.level_frame
  have initialLevels : LocalUniversesOK afterNames.t.u.levels named := by
    have initial := call.init
    unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at initial
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initial
    simp [LocalUniversesOK, namedLevels, namedFlags, ← Result.ok_injective initial, alloc.vec.Vec.new]
  obtain ⟨tablesWF, levelGrowth, localColumns, importedColumns, tablesTerms⟩ :=
    levelRows.universe_store (namedTerms.symm ▸ levels) initialLevels (namedTerms.symm ▸ imported)
  obtain ⟨_, _, _, _, _, _, _, _, dirTerms, dirLevels, dirFlags, _, _⟩ := directory_placement call.readDirectory
  have skeleton := congrArg term.Terms.scope tablesTerms
  have tablesScope : call.afterTables.t.scope = afterNames.t.scope := skeleton
  have storeAt : StoreOK call.afterDir.t.u.levels call.afterDir.t.scope := by
    rw [dirTerms, tablesScope]
    exact (namedTerms.symm ▸ store).mono_levels levelGrowth tablesWF.mem
  have instAt : InstOK call.afterDir.t := by
    rw [dirTerms, tablesTerms]
    exact (namedTerms.symm ▸ inst).level_grow levelGrowth
  have levelOperands : UniverseOperandsOK call.afterDir.t.u.levels call.dirRows call.imported.deref := by
    apply UniverseOperandsOK.of_columns
    · simpa only [LocalUniversesOK, dirTerms, dirLevels, dirFlags] using localColumns
    · rw [dirTerms]
      exact importedColumns
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.readTerms
  obtain ⟨output, instOutput, outputLevels, nodes⟩ := terms.store_ok levelOperands storeAt instAt
  refine ⟨output, ?_, instOutput, ?_, ?_, ?_⟩
  · rwa [outputLevels, dirTerms]
  · rw [outputLevels, dirTerms]
    simpa only [namedTerms] using levelGrowth
  · simpa only [dirTerms, tablesScope, namedTerms] using nodes
  · obtain ⟨levelsKept, flagsKept⟩ := terms.level_frame
    simpa only [LocalUniversesOK, outputLevels, dirTerms, levelsKept, flagsKept, dirLevels, dirFlags]
      using localColumns

/-- At the first payload block, every reserved declaration key is absent from
the opened receiver. Reading the syntax tables and directory preserves both
the effective declaration table and the rows saved by its active mask. -/
theorem ReplayBinds.payload_prefix_fresh {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses) :
    DirectoryRowFrame opened call.afterTerms rows.declarations.val ∧ rows.declarations.val.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, _, levels⟩ := read_tables_rows call.readTables
  obtain ⟨namesFrame, namesDecls⟩ := names.decl_frame
  obtain ⟨levelsFrame, levelsDecls⟩ := levels.decl_frame
  have tablesFrame := namesFrame.trans levelsFrame
  have empty : call.tables.declarations.val = [] := by
    rw [levelsDecls, namesDecls]
    have initial := call.init
    unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at initial
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initial
    rw [← Result.ok_injective initial]
    rfl
  obtain ⟨blocks, _, _, _, columns, distinct, _, directoryFrame⟩ := directory_placement call.readDirectory
  obtain ⟨_, _, declared, _, _, _, _, _⟩ := columns
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.readTerms
  obtain ⟨termsFrame, termsDecls⟩ := terms.decl_frame
  simp only [empty, List.nil_append] at declared
  rw [termsDecls, declared]
  refine ⟨⟨(tablesFrame.trans directoryFrame.1.1).trans termsFrame, ?_⟩, distinct⟩
  intro key found
  simpa only [tablesFrame.1.1] using directoryFrame.1.2 key found

end Layered.Check.ModuleCodec
