import JS.Import
import JS.Shallow
import JS.Verify.State
import JS.Verify.Lib
import JS.Verify.Display


namespace JS
open Lean Elab Command

syntax "verify_commands" command* "end_verify" : command
syntax "ts_source " str " in\n" command : command

elab_rules : command
  | `(verify_commands $cmds:command* end_verify) => do
    for cmd in cmds do
      elabCommand cmd
  | `(ts_source $pos:str in $cmd:command) => do
    let before := (← getThe Command.State).messages
    modify fun s => { s with messages := {} }
    elabCommand cmd
    let messages := (← getThe Command.State).messages
    modify fun s => { s with messages := before }
    for msg in messages.toList do
      logMessage { msg with data := m!"{pos.getString}: {msg.data}" }

namespace Contract
open Lean Meta Elab

open Command Term in
/-- Proves `type` after introducing its binders, by `tac`, without info trees; `none` when the tactic leaves goals, fails, or produces `sorry`. -/
def attempt (o : Obligation) : CommandElabM (Option Lean.Expr) := withScope (fun _ => o.scope) do
  let messages := (← get).messages
  modify fun s => { s with messages := {} }
  let start ← IO.monoMsNow
  let result : Except MessageData Lean.Expr ← withEnableInfoTree false <| liftTermElabM <| withCurrHeartbeats do
    let goal ← mkFreshExprMVar o.type .syntheticOpaque
    let (_, g) ← goal.mvarId!.introNP o.arity
    tryCatchRuntimeEx
      (do
        let gs ← withoutErrToSorry <| Tactic.run g (Tactic.evalTactic o.proof)
        let value ← instantiateMVars goal
        if gs.isEmpty && !value.hasSorry && !value.hasMVar then return .ok value
        let pending ← getMVars value
        return .error m!"stage proof validation: open goals{(gs ++ pending.toList).foldl (fun m g => m ++ m!"\n\n{g}") m!""}")
      fun e => return .error e.toMessageData
  let logged := (← get).messages.toList
  modify fun s => { s with messages }
  if ts.traceObligations.get (← getOptions) then
    for msg in logged do
      if msg.severity == .information then
        logMessage { msg with data := m!"{o.name}: {msg.data}" }
  match result with
  | .ok value =>
    if ts.traceObligations.get (← getOptions) then
      logInfoAt o.ref m!"{o.name}: {if o.generated then "generated" else "proved"} ({(← IO.monoMsNow) - start} ms)"
    return some value
  | .error e =>
    if ts.traceObligations.get (← getOptions) then
      let errors := logged.filter (·.severity == .error)
      logInfoAt o.ref m!"{o.name}: residual ({(← IO.monoMsNow) - start} ms): {e}{errors.foldl (fun m msg => m ++ m!"\n{msg.data}") m!""}"
    return none

def addTheorem (name : Name) (type value : Lean.Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Proves every waiting obligation whose dependencies exist; a proved obligation can complete others. -/
partial def discharge : CommandElabM Unit := do
  let ready ← (obligations.getState (← Lean.getEnv)).filterM fun o => do
    return !o.residual && o.deps.all (← Lean.getEnv).contains
  let some o := ready[0]? | return
  modifyEnv fun env => obligations.modifyState env (·.filter (·.name != o.name))
  match ← attempt o with
  | some value => addTheorem o.name o.type value
  | none =>
    if o.generated then logErrorAt o.ref m!"{o.pos}: cannot prove the generated theorem {o.name}"
    else modifyEnv fun env => obligations.modifyState env (·.push { o with residual := true })
  discharge

open Term in
/-- The statement `∀ binders, concl` and its number of binders. -/
def statement (binders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (concl : Term) : CommandElabM (Lean.Expr × Nat) :=
  liftTermElabM do
    let (type, arity) ← elabBinders binders fun xs => do
      let t ← elabType concl
      synthesizeSyntheticMVarsNoPostponing
      return (← mkForallFVars xs (← instantiateMVars t), xs.size)
    let type ← instantiateMVars type
    if type.hasMVar then throwError "contract statement has unresolved parts{indentExpr type}"
    return (type, arity)

/-- A contract obligation: proved by its tactic when its dependencies exist, otherwise or on failure left for a user proof `theorem name := …`. -/
syntax (name := tsObligation) "ts_obligation " ident str str str " [" ident,* "] " bracketedBinder* " : " term " := " "by " Lean.Parser.Tactic.tacticSeq : command

/-- A generated theorem whose proof uses obligations; it is added once they are proved. -/
syntax (name := tsTheorem) "ts_theorem " ident str " [" ident,* "] " bracketedBinder* " : " term " := " "by " Lean.Parser.Tactic.tacticSeq : command

def register (name : Ident) (file pos what : String) (deps : Array Ident) (binders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (concl : Term) (proof : TSyntax ``Lean.Parser.Tactic.tacticSeq) (generated : Bool) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let (type, arity) ← statement binders concl
  let scope ← getScope
  modifyEnv fun env => obligations.modifyState env (·.push {
    name := ns ++ name.getId, type, arity, file, pos, what, deps := deps.map (ns ++ ·.getId), proof, generated,
    scope, ref := verifyRef.getState env })
  discharge

elab_rules : command
  | `(ts_obligation $name $file $pos $what [$deps,*] $binders* : $concl := by $proof) =>
    register name file.getString pos.getString what.getString deps binders concl proof false
  | `(ts_theorem $name $pos [$deps,*] $binders* : $concl := by $proof) =>
    register name "" pos.getString "" deps binders concl proof true

/-- Proves the open obligation `name` of a `verify_ts` command earlier in this file; its statement is the generated one. A proof of a function's `_spec` theorem, which waits for the obligations of its contract, proves those obligations: `ts_summary` derives each from it. -/
syntax (name := tsProof) (docComment)? "theorem " ident " := " term : command

/-- Registers a summary of a function, a proved theorem in the shape of its `_spec` theorem, `∀ xs, hyps → ∃ r, f xs = some r ∧ post`, such as one step of a recursive function from its induction hypothesis, and proves the open obligations of `f`'s contract from it. -/
syntax (name := tsSummary) "ts_summary " ident : command

open Command Term in
@[command_elab tsProof] def elabProof : CommandElab := fun stx => do
  let id := stx[2].getId
  let names := (← getCurrNamespace).components.foldl (fun ns c => (ns.head! ++ c) :: ns) [Name.anonymous] |>.map (· ++ id)
  let spec (o : Obligation) : Bool := o.generated && match o.name with
    | .str _ last => last.endsWith "_spec"
    | _ => false
  let some o := (obligations.getState (← Lean.getEnv)).find? fun o => (!o.generated || spec o) && names.contains o.name
    | if names.any (← Lean.getEnv).contains then throwError "obligation {id} is already proved; remove this theorem"
      else throwError "no open contract obligation named {id}"
  modifyEnv fun env => obligations.modifyState env (·.filter (·.name != o.name))
  let proof : Term := ⟨stx[4]⟩
  let value ← liftTermElabM do
    let value ← match proof with
      | `(by $tac) => do
        let goal ← mkFreshExprMVar o.type .syntheticOpaque
        let (_, g) ← goal.mvarId!.introNP o.arity
        let gs ← Tactic.run g (Tactic.evalTactic tac)
        unless gs.isEmpty do reportUnsolvedGoals gs
        pure goal
      | _ => do
        let v ← elabTermEnsuringType proof o.type
        synthesizeSyntheticMVarsNoPostponing
        pure v
    instantiateMVars value
  unless value.hasSorry || value.hasMVar do
    addTheorem o.name o.type value
    liftTermElabM <| addDocString' o.name .missing (stx[0].getOptional?.map (⟨·⟩))
    if spec o then elabCommand (← `(command| ts_summary $(mkCIdent o.name):ident))
    discharge

/-- Refutes the open obligation `name` of a `verify_ts` command earlier in this file: the term proves the negation of its statement, the theorem `name.refuted`. The obligations that wait for it, directly or through generated theorems, stay unproved without errors. -/
syntax (name := tsRefute) (docComment)? "ts_refute " ident " := " term : command

open Command Term in
@[command_elab tsRefute] def elabRefute : CommandElab := fun stx => do
  let id := stx[2].getId
  let names := (← getCurrNamespace).components.foldl (fun ns c => (ns.head! ++ c) :: ns) [Name.anonymous] |>.map (· ++ id)
  let some o := (obligations.getState (← Lean.getEnv)).find? fun o => !o.generated && names.contains o.name
    | throwError "no open contract obligation named {id}"
  let type := mkNot o.type
  let proof : Term := ⟨stx[4]⟩
  let value ← liftTermElabM do
    let v ← elabTermEnsuringType proof type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  if value.hasSorry || value.hasMVar then throwError "the refutation of {id} is incomplete"
  modifyEnv fun env => obligations.modifyState env (·.filter (·.name != o.name))
  modifyEnv fun env => refuted.modifyState env (·.push o.name)
  addTheorem (o.name ++ `refuted) type value
  liftTermElabM <| addDocString' (o.name ++ `refuted) .missing (stx[0].getOptional?.map (⟨·⟩))

/-- The waiting obligations and generated theorems that use a refuted obligation, directly or through other waiting ones. -/
partial def blocked (env : Environment) : NameSet :=
  let os := obligations.getState env
  let rec go (s : NameSet) : NameSet :=
    let s' := os.foldl (fun s o => if o.deps.any s.contains then s.insert o.name else s) s
    if s'.size == s.size then s else go s'
  go ((refuted.getState env).foldl NameSet.insert {})

@[command_elab Lean.Parser.Command.eoi] def elabEoi : CommandElab := fun _ => do
  let env ← Lean.getEnv
  let blocked := blocked env
  for o in obligations.getState env do
    withScope (fun _ => o.scope) do
      if blocked.contains o.name then
        if !o.generated then
          logInfoAt o.ref m!"{o.pos}: {o.what} is not proved: it waits for {o.deps.filter (!env.contains ·)}, which use a refuted obligation"
      else if o.residual then
        logErrorAt o.ref m!"{o.pos}: {o.what} not proved: prove `theorem {o.name} := …` in this file{indentExpr o.type}"
      else if !o.generated then
        logErrorAt o.ref m!"{o.pos}: {o.what} waits for {o.deps.filter (!env.contains ·)}"

/-- Lists the open obligations of the contracts in a TypeScript module verified earlier in this file. -/
elab "#ts_obligations " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file ← IO.FS.realPath (dir / path.getString)
  let env ← Lean.getEnv
  let mut open_ := #[]
  for o in obligations.getState env do
    if o.generated then continue
    if (← IO.FS.realPath o.file) == file then
      open_ := open_.push m!"theorem {o.name} -- {o.pos}: {o.what}{if o.residual then m!"" else m!", waits for {o.deps.filter (!env.contains ·)}"}{indentExpr o.type}"
  logInfo (if open_.isEmpty then m!"no open obligations" else MessageData.joinSep open_.toList "\n\n")

end Contract

private def generatorPath : System.FilePath :=
  System.FilePath.mk frontend_path% / ".." / ".." / "parse" / "verify.ts"

/-- Generates shallow models and kernel-checked links for a TypeScript module. The modules it
imports are verified by earlier `verify_ts` commands, in this file or in the Lean modules it
imports. -/
elab "verify_ts " path:str : command => withRef path do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let real ← IO.FS.realPath file
  let verified := (Contract.verifiedModules.getState (← Lean.getEnv)).map fun (f, ns) => s!"--verified={f}={ns}"
  let out ← IO.Process.output { cmd := "node", args := #[generatorPath.toString, file.toString] ++ verified.toArray }
  if out.exitCode != 0 then throwError "{out.stderr.trimAsciiEnd}"
  let header := "import JS.Verify\n\n"
  unless out.stdout.startsWith header do throwError "invalid generated Lean header"
  let commands := (out.stdout.drop header.length).toString
  let stx ← ofExcept (Parser.runParserCategory (← Lean.getEnv) `command commands file.toString)
  let before ← Lean.getEnv
  unless (← getOptions).contains `ts.pp do
    modifyScope fun scope => { scope with opts := scope.opts.setBool `ts.pp true }
  modifyEnv fun env => Contract.verifyRef.setState env path
  withReader (fun ctx => { ctx with fileName := file.toString, fileMap := commands.toFileMap }) do
    elabCommand stx
  liftCoreM (Verify.registerModels before)
  modifyEnv (Contract.verifiedModules.addEntry · (real.toString, ← getCurrNamespace))

end JS

namespace JS

/-! The lemmas `ts_auto` adds to the default `simp` and `grind` sets. -/

attribute [ts_model] Verify.Lib.bind_some' Verify.Lib.map_some'

attribute [ts_model] Shallow.SM.seq Shallow.SM.bind Shallow.SM.step Shallow.SM.skip Shallow.SM.ite Shallow.SM.lift
  Shallow.SM.ret Shallow.SM.retWith Shallow.SM.brk Shallow.SM.cont Shallow.runModel Shallow.safe Shallow.iadd
  Shallow.isub Shallow.imul Shallow.iushr1 Shallow.isar1 Shallow.ihalf Shallow.idx Shallow.read Shallow.upd Shallow.len
  Shallow.toIntP_floor_half Shallow.lt Shallow.gt Shallow.le Shallow.ge Shallow.eq beq_iff_eq Shallow.arrayOf Shallow.sliceA Shallow.pushA Shallow.slen Shallow.sidx Shallow.headTail Shallow.tmpl List.zip_cons_cons
  List.zip_nil_left List.zip_nil_right JSString.length_append Option.bind_none Option.map_none Option.map_id' Option.map_id
  List.size_toArray List.length_cons List.length_nil Array.push_extract_getElem Array.size_empty Array.size_push Array.size_append Array.append_empty Array.empty_append Array.extract_size Nat.zero_le
  Int.natAbs_zero Int.natAbs_neg Int.toNat_zero Int.toNat_one Int.toNat_natCast Option.getD_none Option.getD_some reduceIte reduceDIte
  Int.reduceAdd Int.reduceSub Int.reduceMul Int.reduceNeg Int.reduceLE Int.reduceLT Nat.reducePow Nat.reduceLeDiff

attribute [ts_model] Verify.Lib.toNum_number Verify.Lib.toNum_option Verify.Lib.num_some

@[ts_model] theorem Shallow.toNum_int (i : Int) : Shallow.Numeric.toNum i = Number.ofInt i := rfl
@[ts_model] theorem Shallow.natAbs_lit (n : Nat) : Int.natAbs (no_index (OfNat.ofNat n : Int)) = OfNat.ofNat n := rfl
@[ts_model] theorem Shallow.eqU_some (n t : Number) : Shallow.eqU (some n) t = Number.equal n t := rfl
@[ts_model] theorem Shallow.eqU_none (t : Number) : Shallow.eqU none t = false := rfl

/-- The length of a string literal. -/
dsimproc [ts_model] Shallow.reduceLiteralLength (JSString.length (JSString.ofString _)) := fun e => do
  let_expr JSString.length a ← e | return .continue
  let_expr JSString.ofString l ← a | return .continue
  let .lit (.strVal str) := l | return .continue
  return .done (Lean.mkNatLit (JSString.ofString str).length)

theorem Shallow.ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem Shallow.ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]
theorem Shallow.dite_pos {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : c) : dite c a b = a h := by simp [h]
theorem Shallow.dite_neg {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : ¬c) : dite c a b = b h := by simp [h]

open Lean Meta Elab Tactic

/-- Times an automation stage of an obligation that runs `loops` loops and identifies it in a failed
obligation's diagnostic. The stage's heartbeat budget grows with the loops it runs, and the closing
stage's with its goals. -/
elab "ts_stage " label:str loops:num " => " body:tacticSeq : tactic => do
  let start ← IO.monoMsNow
  let before := (← getGoals).length
  let base := if label.getString == "loop execution" then 200000000
    else if label.getString == "execution" then 80000000 else 40000000
  -- the closing stage closes each of its goals separately, with a budget for each
  let goals := if label.getString == "closing" then max before 1 else 1
  let limit := base * (loops.getNat + 1) * goals
  tryCatchRuntimeEx
    (do
      withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := limit }) <| evalTactic body
      if Contract.ts.traceObligations.get (← getOptions) then
        logInfo m!"stage {label.getString}: {(← IO.monoMsNow) - start} ms, {before} → {(← getUnsolvedGoals).length} goals")
    fun e => do
      let reason := match e with
        | .internal _ _ => m!"tactic did not close the goal"
        | _ => e.toMessageData
      throwError "stage {label.getString} ({(← IO.monoMsNow) - start} ms): {reason}"

/-- Adds the lengths of the permutations in the local context for arithmetic side conditions. -/
elab "ts_lengths" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``List.Perm 3 then
      let name := Name.mkSimple s!"{d.userName}_length"
      if ((← getMainDecl).lctx.findFromUserName? name).isSome then continue
      evalTactic (← `(tactic| have $(mkIdent name) := List.Perm.length_eq $(mkIdent d.userName)))
      evalTactic (← `(tactic| simp only [Array.length_toList, Array.toList_append, Array.toList_push,
        List.length_append, List.length_cons, List.length_nil, Array.size_append, Array.size_push,
        Array.size_extract] at $(mkIdent name):ident))

/-- `simp` with `ts_model`, deciding the tests of `if`s by a hypothesis or `omega`. -/
syntax "ts_model_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ts_model_simp $[$loc]?) => `(tactic| simp (config := { failIfUnchanged := true }) (disch := first | assumption | omega | (ts_lengths; omega)) only [ts_model, Shallow.ite_pos,
      Shallow.ite_neg, Shallow.dite_pos, Shallow.dite_neg, decide_eq_true, decide_eq_false, decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, reduceCtorEq,
      Shallow.Res.ok.injEq, Shallow.Res.ret.injEq, Shallow.Res.brk.injEq, and_true, true_and, and_self, not_true_eq_false, not_false_eq_true,
      imp_false, false_implies, implies_true, Bool.true_eq_false, Bool.false_eq_true, exists_eq', exists_eq_left', and_imp,
      forall_eq', forall_apply_eq_imp_iff, id] $[$loc]?)

/-- Whether `e` branches: an `if`, a `decide` or a `match`. -/
def branches (e : Lean.Expr) (env : Environment) : Bool :=
  e.isAppOf ``ite || e.isAppOf ``dite || e.isAppOf ``Decidable.decide || (Meta.isMatcherAppCore? env e).isSome

def simpleTerm (env : Environment) (y : Lean.Expr) : Bool :=
  !y.hasLooseBVars && !y.hasMVar && (y.find? (branches · env)).isNone

def ctorApp (env : Environment) (y : Lean.Expr) : Bool :=
  match y.getAppFn.constName? with
  | some c => (env.find? c).any (·.isCtor)
  | none => false

/-- A smallest subterm of `y` that is a value of type `Option`, `Bool` or `Res` and not a constructor application. -/
partial def smallestValue (env : Environment) (y : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if y.isAppOf ``Shallow.SM.whileLoop || y.isAppOf ``Shallow.SM.forLoop || y.isAppOf ``Shallow.SM.forOf then return none
  for a in y.getAppArgs do
    if let some z ← smallestValue env a then return some z
  if !simpleTerm env y || ctorApp env y || !y.getAppFn.isConst then return none
  let t ← whnfR (← inferType y)
  return if t.isAppOf ``Option || t.isConstOf ``Bool || t.isAppOf ``Shallow.Res then some y else none

/-- An open test or value that a branch of the term `x` depends on: the test of an `if` or `decide`, or, in a discriminant of a `match`, a smallest value of type `Option`, `Bool` or `Res` that is not a constructor application; neither has branches. `true` for a test. -/
def splitAt (env : Environment) (x : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  let simple := simpleTerm env
  let ctor := ctorApp env
  if (x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5) && simple (x.getArg! 1) then return some (x.getArg! 1, true)
  if x.isAppOfArity ``Decidable.decide 2 && simple (x.getArg! 0) then return some (x.getArg! 0, true)
  let some info := Meta.isMatcherAppCore? env x | return none
  for d in x.getAppArgs.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs) do
    if simple d && !ctor d then
      if let some z ← smallestValue env d then return some (z, false)
  return none

/-- The first open test or value of `e`, by `splitAt`. -/
partial def splitCandidateCore (env : Environment) (e : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  if e.isAppOf ``Shallow.SM.whileLoop || e.isAppOf ``Shallow.SM.forLoop || e.isAppOf ``Shallow.SM.forOf then return none
  if let some r ← splitAt env e then return some r
  match e with
  | .app f a => return (← splitCandidateCore env f) <|> (← splitCandidateCore env a)
  | .lam _ t b _ => return (← splitCandidateCore env t) <|> (← splitCandidateCore env b)
  | .forallE .. => return none
  | .letE _ t v b _ => return (← splitCandidateCore env t) <|> (← splitCandidateCore env v) <|> (← splitCandidateCore env b)
  | .mdata _ b | .proj _ _ b => splitCandidateCore env b
  | _ => return none

/-- Discovers executable branches with nested proof terms abstracted into opaque constants. -/
def splitCandidate (env : Environment) (e : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  splitCandidateCore env (← abstractNestedProofs e)

/-- Side conditions of calls: hypotheses, arithmetic with permutation lengths, or simplification. -/
elab "ts_side" : tactic => do
  evalTactic (← `(tactic|
    first
      | assumption
      | omega
      | (ts_lengths; simp only [ts_model, ts_measure, Array.size_extract, Array.size_push, Array.size_pop, Array.size_append,
          Array.length_toList, List.length_append, Array.toList_append] at *; omega)
      | (subst_vars; simp only [ts_model, ts_measure, Array.size_extract, Array.size_push, Array.size_pop, Array.size_append] at *; omega)
      | (simp_all only [Array.size_push, Array.size_pop, Array.size_append, Array.size_extract, List.size_toArray,
          List.length_cons, List.length_nil]; omega)
      | (simp_all [ts_predicate, ts_simp, ts_model] <;> omega)))

/-- The model at the head of a call contract's result equation. -/
def factHeadOf (f : Term) : TermElabM (Option Name) := do
  let e ← Term.elabTerm f none
  forallTelescopeReducing (← inferType e) fun _ t => do
    unless t.isAppOfArity ``Exists 2 do return none
    let .lam _ _ post _ := t.getArg! 1 | return none
    unless post.isAppOfArity ``And 2 do return none
    let some (_, lhs, _) := (post.getArg! 0).eq? | return none
    return lhs.getAppFn.constName?

/-- `factHeadOf` in the main goal's context. -/
def factHead (f : Term) : TacticM (Option Name) := withMainContext (factHeadOf f)

/-- A readable stem for a symbolic test or computed value. -/
partial def valueStem (e : Lean.Expr) : MetaM String := do
  let e := e.consumeMData
  if e.isFVar then return (← e.fvarId!.getUserName).toString
  if let .proj _ i a := e then return s!"{← valueStem a}_{i}"
  if e.isAppOfArity ``Eq 3 then return ← valueStem (e.getArg! 1)
  if e.isAppOfArity ``Not 1 then return ← valueStem e.appArg!
  if let some n := e.getAppFn.constName? then
    let stem := n.getString!
    if stem == "size" || stem == "length" then return stem
    return stem
  return "test"

/-- A stable unused local name, with an ordinal only when its stem is repeated. -/
def factName (stem : String) : TacticM Name := do
  let ctx := (← getMainDecl).lctx
  let mut n := Name.mkSimple stem
  let mut k := 1
  while (ctx.findFromUserName? n).isSome do
    k := k + 1
    n := Name.mkSimple s!"{stem}_{k}"
  return n

/-- Applies the fact `f`, a theorem `∀ xs, hyps → ∃ r, g xs = some r ∧ post`, to the call `call` of `g`, proving `hyps` by `ts_side`, and rewrites the call to its result everywhere. With `predicates`, `post` is stated with the registered library predicates (`ts_predicate`). -/
def useFact (f : Term) (call : Lean.Expr) (predicates : Bool) : TacticM Bool := do
  let s ← saveState
  try
    let fe ← Term.elabTerm f none
    let n := (← inferType fe).getForallArity
    let args := call.getAppArgs
    if n < args.size then throwError "no fact"
    let mut applied := mkAppN fe args
    for _ in [:n - args.size] do
      let .forallE _ premise _ _ ← whnfR (← inferType applied) | throwError "expected a call precondition"
      let side ← mkFreshExprMVar premise .syntheticOpaque
      let goals ← Term.withoutErrToSorry <| withoutRecover <|
        Tactic.run side.mvarId! (evalTactic (← `(tactic| ts_side)))
      let proof ← instantiateMVars side
      unless goals.isEmpty && !proof.hasMVar && !proof.hasSorry do throwError "call precondition was not proved: {premise}"
      applied := mkApp applied proof
    let contract ← mkFreshUserName `contract
    let (_, next) ← (← getMainGoal).note contract applied
    replaceMainGoal [next]
    let callee := call.getAppFn.constName!.getString!
    let mut k := 1
    while ((← getMainDecl).lctx.findFromUserName? (Name.mkSimple s!"r_{callee}_{k}")).isSome do
      k := k + 1
    let r := mkIdent (Name.mkSimple s!"r_{callee}_{k}")
    let hr := mkIdent (← factName s!"h_{callee}_{k}_result")
    let hp := mkIdent (Name.mkSimple s!"h_{callee}_{k}")
    evalTactic (← `(tactic| rcases $(mkIdent contract):ident with ⟨$r, $hr, $hp⟩))
    let ok ← withMainContext do
      let some d := (← getLCtx).findFromUserName? hr.getId | return false
      let some (_, lhs, _) := (← instantiateMVars d.type).eq? | return false
      isDefEq lhs call
    unless ok do throwError "no fact"
    let others := (← getMainDecl).lctx.foldl (init := #[]) fun hs d =>
      if d.isImplementationDetail || d.userName == hr.getId then hs else hs.push (mkIdent d.userName)
    evalTactic (← `(tactic| simp only [$hr:ident] at $(others.map (⟨·.raw⟩)):term* ⊢))
    evalTactic (← `(tactic| clear $hr:ident))
    if predicates then evalTactic (← `(tactic| try simp only [ts_predicate] at $hp:ident))
    return true
  catch e =>
    s.restore
    if Contract.ts.traceObligations.get (← getOptions) then
      logInfo m!"call contract failed: {e.toMessageData}"
    return false

/-- Whether a fact contains an executable operation that model normalization can reduce. -/
def modelFact (e : Lean.Expr) : Bool :=
  (e.find? fun x =>
    x.isAppOf ``ite || x.isAppOf ``dite ||
    match x.getAppFn.constName? with
    | some n => n == ``Option.bind || n == ``Option.map || n == ``Option.some || n == ``Option.none || n == ``Decidable.decide ||
        n == ``Array.extract || n == ``Array.push || n == ``Array.append ||
        (`JS.Shallow).isPrefixOf n || n.getString! == "Inv"
    | none => false).isSome

/-- One step of `ts_exec` on the main goal: `ts_model_simp` at the goal and the hypotheses, else introducing a leading binder, substituting an equation of a variable or taking apart a conjunction, existential or disjunction, else a case split on an open test or value, which the next steps decide by the new hypothesis. -/
def tsExecStep (facts : Array Term) (keepVariables : Bool) : TacticM Bool := do
  let attempt (tac : Syntax) : TacticM Bool := do
    let s ← saveState
    try evalTactic tac; return true catch _ => s.restore; return false
  for d in (← getMainDecl).lctx do
    if d.isImplementationDetail then continue
    let absurdity := if d.type.isConstOf ``False then some (mkFVar d.fvarId)
      else if d.type.isAppOfArity ``Not 1 && d.type.appArg!.isConstOf ``True then
        some (mkApp (mkFVar d.fvarId) (mkConst ``True.intro))
      else none
    if let some proof := absurdity then
      (← getMainGoal).assign (← mkFalseElim (← getMainTarget) proof)
      replaceMainGoal []
      return true
  let mut g ← getMainGoal
  if (← g.getType).isForall then
    let (_, next) ← g.intro1P
    replaceMainGoal [next]
    return true
  -- Hypotheses are referred to by name: shadowed and inaccessible ones get unique names first.
  let mut seen : NameSet := {}
  for d in (← g.getDecl).lctx.decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    if d.userName.hasMacroScopes || seen.contains d.userName then
      g ← g.rename d.fvarId (← mkFreshUserName d.userName.eraseMacroScopes)
    seen := seen.insert d.userName
  replaceMainGoal [g]
  let hyps := (← getMainDecl).lctx.foldl (init := #[]) fun hs d => if d.isImplementationDetail then hs else hs.push d
  for d in hyps do
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    let candidate := if b.isFVar && !a.containsFVar b.fvarId! then some b
      else if a.isFVar && !b.containsFVar a.fvarId! then some a else none
    if let some v := candidate then
      let ty ← withMainContext do whnfR (← inferType v)
      if !keepVariables || ty.isConstOf ``Int || ty.isConstOf ``Nat then
        if ← attempt (← `(tactic| subst $(mkIdent d.userName):ident)) then return true
  for d in hyps do
    let raw ← instantiateMVars d.type
    if raw.isAppOfArity ``Contract.Tag 2 then
      let stem := if d.userName.toString.startsWith "hexit" then "hexit_invariant" else "hinv"
      let some index := (raw.getArg! 0).nat? | throwError "invariant tag requires a natural index"
      let name := Name.mkSimple s!"{stem}_{index}"
      let next ← (← getMainGoal).rename d.fvarId name
      let next ← next.changeLocalDecl d.fvarId (raw.getArg! 1)
      replaceMainGoal [next]
      return true
    let t ← whnfR raw
    let h := mkIdent d.userName
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
      let tagged := t.isAppOfArity ``And 2 && (t.getArg! 0).isAppOfArity ``Contract.Tag 2
      let stem := if d.userName.toString.startsWith "hexit" then "hexit_invariant" else "hinv"
      let a := mkIdent (← factName (if tagged then s!"{stem}_tag" else s!"{d.userName}_1"))
      let b := mkIdent (← factName (if tagged then s!"{stem}_tail" else s!"{d.userName}_2"))
      if ← attempt (← `(tactic| obtain ⟨$a, $b⟩ := $h:ident)) then return true
    if let some (_, a, b) := t.eq? then
      let candidate := if b.isFVar && !a.containsFVar b.fvarId! then some b
        else if a.isFVar && !b.containsFVar a.fvarId! then some a else none
      if let some v := candidate then
        let ty ← withMainContext do whnfR (← inferType v)
        if !keepVariables || ty.isConstOf ``Int || ty.isConstOf ``Nat then
          if ← attempt (← `(tactic| subst $h:ident)) then return true
    if t.isAppOfArity ``Or 2 then
      let a := mkIdent (← factName s!"{d.userName}_case")
      if ← attempt (← `(tactic| rcases $h:ident with $a:ident | $a:ident)) then return true
  -- The simplifier detects unchanged targets and hypotheses without copying the context.
  let simpAt (tac : Syntax) : TacticM Bool := do
    let before ← getMainDecl
    let saved ← saveState
    unless ← attempt tac do return false
    if (← getUnsolvedGoals).isEmpty then return true
    let after ← getMainDecl
    if before.type == after.type && (before.lctx.decls.toList.map (·.map LocalDecl.type)) == (after.lctx.decls.toList.map (·.map LocalDecl.type)) then
      saved.restore
      return false
    return true
  -- One pass of `ts_model_simp` over the goal and every hypothesis.
  let mut progress ← simpAt (← `(tactic| ts_model_simp))
  for d in hyps do
    if (← getGoals).isEmpty then return true
    if ((← getMainDecl).lctx.findFromUserName? d.userName).isNone then continue
    if d.type.isForall || !modelFact d.type then continue
    if ← simpAt (← `(tactic| ts_model_simp at $(mkIdent d.userName):ident)) then progress := true
  if progress then return true
  let env ← Lean.getEnv
  -- Computed arguments can expose successful calls as equations without an executable branch.
  for d in hyps do
    let some (_, call, result) := (← instantiateMVars d.type).eq? | continue
    unless result.isAppOf ``Option.some && call.getAppFn.isConst do continue
    for f in facts do
      unless (← factHead f) == call.getAppFn.constName? do continue
      if ← withMainContext (useFact f call true) then return true
  let types := #[← instantiateMVars (← getMainTarget)] ++ (← hyps.mapM fun d => instantiateMVars d.type)
  let some (x, test) ← withMainContext <| types.findSomeM? (fun e => (splitCandidate env e : MetaM _)) | return false
  let stem ← withMainContext <| valueStem x
  let h := mkIdent (← factName ("h_" ++ stem))
  if !test && x.getAppFn.isConst then
    let mut blocked := false
    for f in facts do
      if (← factHead f) == x.getAppFn.constName? then
        blocked := true
        if ← withMainContext (useFact f x true) then return true
    if blocked then
      if Contract.ts.traceObligations.get (← getOptions) then
        logInfo m!"execution stopped at {x}: call preconditions were not proved"
      return false
  let x ← withMainContext <| Term.exprToSyntax x
  if test then
    attempt (← `(tactic| by_cases $h:ident : $x))
  else
    let y := mkIdent (← factName ("v_" ++ stem))
    let before := (← getMainDecl).lctx
    unless ← attempt (← `(tactic| (generalize $h:ident : $x = $y at *; cases $y:ident))) do return false
    let mut goals := []
    for goal in ← getGoals do
      let mut goal := goal
      for d in (← goal.getDecl).lctx do
        if before.contains d.fvarId || d.isImplementationDetail then continue
        if ← goal.withContext (isProp d.type) then continue
        goal ← goal.rename d.fvarId y.getId
      goals := goals ++ [goal]
    setGoals goals
    return true

/-- Repeats `tsExecStep` on each goal, at most `fuel` times. -/
partial def tsExec (facts : Array Term) (fuel : Nat) (budget : IO.Ref Nat) (keepVariables : Bool) : TacticM Unit := do
  if fuel = 0 then return
  let gs ← getUnsolvedGoals
  let mut out := #[]
  for g in gs do
    setGoals [g]
    let remaining ← budget.get
    if remaining == 0 then throwError "ts_exec: execution search limit (512 steps)"
    budget.set (remaining - 1)
    if ← tsExecStep facts keepVariables then
      tsExec facts (fuel - 1) budget keepVariables
    out := out ++ (← getUnsolvedGoals)
  setGoals out.toList

/-- Executes the prefix of a model up to its invariant-annotated loops. -/
elab "ts_prepare " "[" facts:term,* "]" : tactic => do
  tsExec facts.getElems 64 (← IO.mkRef 512) true

/-- Runs a model on a symbolic state: `simp` with `ts_model`, deciding the tests of `if`s by a hypothesis or `omega`, the `facts` at calls, and case splits where a test or a value stays open. -/
elab "ts_exec " "[" facts:term,* "]" : tactic => do
  if (← getUnsolvedGoals).isEmpty then return
  withMainContext do
    let unsupported (e : Lean.Expr) : Bool := !e.hasLooseBVars &&
      (e.isAppOfArity ``Shallow.SM.whileLoop 7 || e.isAppOfArity ``Shallow.SM.forLoop 8 ||
        e.isAppOfArity ``Shallow.SM.forOf 10)
    let mut types := #[← getMainTarget]
    for d in ← getLCtx do
      unless d.isImplementationDetail do types := types.push d.type
    if types.any (fun t => (t.find? unsupported).isSome) then
      throwError "ts_exec: loop requires an invariant and ts_loop"
  evalTactic (← `(tactic| all_goals try simp only [ts_predicate] at *))
  tsExec facts.getElems 64 (← IO.mkRef 512) false


open Lean Meta Elab Tactic

/-- Arithmetic discharge during model normalization, including recursive measures. -/
def specDischarge : Meta.Simp.Discharge := fun prop => do
  let goal ← mkFreshExprMVar prop
  try
    try
      goal.mvarId!.assumption
      return some (← instantiateMVars goal)
    catch _ => pure ()
    if let some g ← goal.mvarId!.falseOrByContra then
      g.withContext do
        Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g
    return some (← instantiateMVars goal)
  catch _ => return none

/-- The equation of a specification model after executing its state operations. -/
def cacheSpecEquation (name : Name) : MetaM Name := do
  let cached := name ++ `ts_unfold
  if (← Lean.getEnv).contains cached then return cached
  let some #[eq] ← Meta.getEqnsFor? name | throwError "expected one model equation for {name}"
  let some ext ← Meta.getSimpExtension? `ts_model | throwError "missing ts_model"
  let some measures ← Meta.getSimpExtension? `ts_measure | throwError "missing ts_measure"
  let mut thms ← (← ext.getTheorems).addDeclToUnfold (name ++ `body)
  for n in #[``Shallow.ite_pos, ``Shallow.ite_neg, ``Shallow.dite_pos, ``Shallow.dite_neg,
      ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``beq_iff_eq, ``Option.some.injEq,
      ``and_true, ``true_and, ``Array.size_extract] do
    thms ← thms.addConst n
  let ctx ← Meta.Simp.mkContext (config := { contextual := true })
    (simpTheorems := #[(← (← Meta.getSimpTheorems).erase (.decl ``Array.size_eq_zero_iff)), thms, (← measures.getTheorems)])
    (congrTheorems := ← Meta.getSimpCongrTheorems)
  let info ← getConstInfo eq
  let (type, value) ← forallTelescope info.type fun xs type => do
    let some (_, lhs, rhs) := type.eq? | throwError "expected a model equation"
    let (r, _) ← Meta.simp rhs ctx (simprocs := #[(← Meta.Simp.getSimprocs)])
      (discharge? := some specDischarge)
    let proof ← mkEqTrans (mkAppN (mkConst eq (info.levelParams.map mkLevelParam)) xs) (← r.getProof)
    return (← mkForallFVars xs (← mkEq lhs r.expr), ← mkLambdaFVars xs proof)
  addDecl (.thmDecl { name := cached, levelParams := info.levelParams, type, value })
  let fn := mkConst name (info.levelParams.map mkLevelParam)
  forallTelescope (← inferType fn) fun xs _ => do
    let mut args := #[]
    let mut binders := #[]
    let mut hasArray := false
    for x in xs do
      let t ← whnfR (← inferType x)
      if t.isAppOfArity ``Array 1 then
        args := args.push (← mkArrayLit t.appArg! [])
        hasArray := true
      else
        args := args.push x
        binders := binders.push x
    if hasArray then
      let lhs := mkAppN fn args
      let equation := mkAppN (mkConst cached (info.levelParams.map mkLevelParam)) args
      let some (_, _, body) := (← inferType equation).eq? | throwError "expected a cached equation"
      let rhs ← withTransparency .all <| whnf body
      let type ← mkForallFVars binders (← mkEq lhs rhs)
      let proof ← mkEqTrans equation (← mkEqRefl rhs)
      let value ← mkLambdaFVars binders proof
      addDecl (.thmDecl { name := name ++ `ts_empty, levelParams := info.levelParams, type, value })
  return cached

open Command in
/-- Caches a specification model's equation once, for every obligation that uses it. -/
elab "ts_spec_equations " f:ident : command => do
  liftTermElabM do
    discard <| cacheSpecEquation (← realizeGlobalConstNoOverloadWithInfo f)

open Command in
/-- Registers a proved specification bridge and retries the waiting contract obligations. -/
elab "ts_spec_bridge " lemma:ident : command => do
  elabCommand (← `(command| attribute [ts_predicate] $lemma:ident))
  modifyEnv fun env => Contract.obligations.modifyState env (·.map fun o => { o with residual := false })
  Contract.discharge

/-- The integers next to the ends of the range of the natural index `k` that `e` bounds: `a` for
`a ≤ ↑k`, `a + 1` for `a < ↑k`, `b - 1` for `↑k < b` and `b` for `↑k ≤ b`, and the same for natural
bounds. -/
partial def rangeEnds (k : FVarId) (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``And 2 then return (← rangeEnds k (e.getArg! 0)) ++ (← rangeEnds k (e.getArg! 1))
  let isK (x : Lean.Expr) : Bool := x.isFVarOf k ||
    (x.isAppOfArity ``Nat.cast 3 && (x.getArg! 2).isFVarOf k) || (x.isAppOfArity ``Int.ofNat 1 && x.appArg!.isFVarOf k)
  let int (x : Lean.Expr) : MetaM Lean.Expr := do
    if (← whnfR (← inferType x)).isConstOf ``Nat then return mkApp (mkConst ``Int.ofNat) x else return x
  let one := mkApp (mkConst ``Int.ofNat) (mkNatLit 1)
  let some (strict, a, b) := (if e.isAppOfArity ``LT.lt 4 then some (true, e.getArg! 2, e.getArg! 3)
    else if e.isAppOfArity ``LE.le 4 then some (false, e.getArg! 2, e.getArg! 3) else none) | return #[]
  -- `x` for `x - 1 + 1` and `x + 1 - 1`, which the end points of ranges of loop counters often are
  let offset (x : Lean.Expr) (op : Name) : Option Lean.Expr :=
    if x.isAppOfArity op 6 && ((x.getArg! 5).int? == some 1 || (x.getArg! 5).nat? == some 1) then some (x.getArg! 4) else none
  if isK b && !a.containsFVar k then
    let a ← int a
    if !strict then return #[a]
    return #[← match offset a ``HSub.hSub with | some x => pure x | none => mkAppM ``HAdd.hAdd #[a, one]]
  if isK a && !b.containsFVar k then
    let b ← int b
    if !strict then return #[b]
    return #[← match offset b ``HAdd.hAdd with | some x => pure x | none => mkAppM ``HSub.hSub #[b, one]]
  return #[]

/-- Closes a goal `∀ k : Nat, ∀ h : R k, P k` from a hypothesis `∀ k, ∀ h : R' k, P k` whose range
`R'` contains `R` or misses one of the ends of `R`, where `close` proves `P` at that end. -/
def tsRange (close : TacticM Unit) : TacticM Unit := do
  let t ← whnfR (← getMainTarget)
  let .forallE _ dom (.forallE ..) _ := t | throwError "ts_range: not a quantified range"
  unless dom.isConstOf ``Nat do throwError "ts_range: not a natural index"
  let k := mkIdent `ts_k
  let hk := mkIdent `ts_hk
  let hend := mkIdent `ts_hend
  evalTactic (← `(tactic| intro $k:ident $hk:ident))
  let hyps ← withMainContext do
    let mut hs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if let .forallE _ dom' (.forallE ..) _ ← whnfR (← instantiateMVars d.type) then
        if dom'.isConstOf ``Nat then hs := hs.push (mkIdent d.userName)
    return hs
  let attempt (tac : TacticM Unit) : TacticM Bool := do
    let s ← saveState
    try
      Term.withoutErrToSorry tac
      if (← getUnsolvedGoals).isEmpty then return true else s.restore; return false
    catch _ => s.restore; return false
  let fromHyp : TacticM Bool := do
    for h in hyps do
      if ← attempt (evalTactic (← `(tactic| exact $h:ident $k:ident (by omega)))) then return true
    return false
  if ← fromHyp then return
  let ends ← withMainContext do
    let some k := (← getLCtx).findFromUserName? `ts_k | return #[]
    let some hk := (← getLCtx).findFromUserName? `ts_hk | return #[]
    rangeEnds k.fvarId hk.type
  for c in ends do
    let c ← withMainContext <| Term.exprToSyntax c
    let ok ← attempt do
      evalTactic (← `(tactic| by_cases $hend:ident : ($k:ident : Int) = $c))
      let [pos, neg] ← getGoals | throwError "ts_range: expected two cases"
      setGoals [neg]
      unless ← fromHyp do throwError "ts_range: no hypothesis covers the range"
      setGoals [pos]
      evalTactic (← `(tactic| obtain rfl : $k:ident = Int.toNat $c := by omega))
      close
    if ok then return
  throwError "ts_range: no hypothesis extends to the range"

/-- Runs `body` within `budget` thousand heartbeats; running out of them, or of recursion depth, is an ordinary failure, so that a `first` alternative falls through to the next. -/
elab "ts_bounded " budget:num " => " body:tacticSeq : tactic => do
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget.getNat * 1000 }) <|
      evalTactic body)
    fun e => throwError "ts_bounded: {e.toMessageData}"

/-- Discharges the bounds in the hypotheses of index steps. -/
macro "ts_step_disch" : tactic => `(tactic| first | omega |
  (simp only [Array.size_push, Array.size_extract, Array.size_setIfInBounds, Array.size_pop]; omega))

/-- `tsRange`, closing the end points by index steps, hypotheses and bounded saturation. -/
elab "ts_range" : tactic => tsRange do
  evalTactic (← `(tactic| (
    try simp (disch := ts_step_disch) only [ts_step] at *
    first | assumption | omega | (simp_all; done) | grind (gen := 3) (splits := 4))))

/-- Closes symbolic executions with cheap simplification and arithmetic before bounded saturation. -/
elab "ts_auto " "[" facts:term,* "]" " [" eqs:term,* "]" : tactic => do
  let mut simps := #[← `(Lean.Parser.Tactic.simpLemma| ts_predicate), ← `(Lean.Parser.Tactic.simpLemma| ts_simp), ← `(Lean.Parser.Tactic.simpLemma| ts_measure),
    ← `(Lean.Parser.Tactic.simpLemma| getElem!_pos), ← `(Lean.Parser.Tactic.simpLemma| Shallow.len)]
  for f in facts.getElems ++ eqs.getElems do
    let e ← Term.elabTerm f none
    if let .const n _ := e then
      if !(← getConstInfo n).isTheorem && (← Lean.getEnv).contains (n ++ `body) then
        let empty := n ++ `ts_empty
        let equation := if (← Lean.getEnv).contains empty then empty else n ++ `ts_unfold
        simps := simps.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent equation):term))
        continue
    simps := simps.push (← `(Lean.Parser.Tactic.simpLemma| $f:term))
  evalTactic (← `(tactic|
    first
      | assumption
      | omega
      | ts_bounded 10000 => (
        try simp (disch := ts_step_disch) only [ts_step]
        and_intros
        all_goals first | assumption | omega | ts_range)
      | (
        ts_lengths
        try simp only [ts_model, ts_measure, Array.size_extract, Array.length_toList, List.length_append, List.length_cons, List.length_nil] at *
        omega)
      | (
        try simp only [ts_predicate, Contract.Tag] at *
        solve | repeat first | assumption | apply And.intro | exact List.Perm.refl _ | omega)
      | (
        try simp only [Array.toList_append, List.cons_append, List.nil_append] at *
        grind (gen := 2) (splits := 0) only [Int.ofNat_eq_zero, Verify.Lib.perm_partition_trans,
          Verify.Lib.perm_head_tail_trans, Verify.Lib.perm_insert_tail])
      | (
        try simp (disch := omega) [$simps,*] at *
        all_goals try simp_all [$simps,*]
        all_goals first
          | omega
          | (
            ts_lengths
            try simp_all only [ts_model, ts_measure, Array.size_extract, Array.length_toList, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]
            omega)
          | grind (gen := 3) (splits := 4)
          | (
            try simp (disch := ts_step_disch) only [ts_step] at *
            and_intros
            all_goals first | assumption | omega | ts_range | grind (gen := 3) (splits := 4) | (simp_all; done)))))


/-- The proof `e` and the proofs of the conjuncts of its statement. -/
partial def conjuncts (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  unless (← whnfR (← inferType e)).isAppOfArity ``And 2 do return #[e]
  return #[e] ++ (← conjuncts (← mkAppM ``And.left #[e])) ++ (← conjuncts (← mkAppM ``And.right #[e]))

/-- Closes the goal by a hypothesis or one of the conjuncts of a hypothesis, up to definitional unfolding. -/
def closeByConjunct : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    for c in ← conjuncts (mkFVar d.fvarId) do
      let s ← saveState
      if ← isDefEq (← inferType c) target then
        goal.assign c
        replaceMainGoal []
        return true
      s.restore
  return false

/-- Proves an obligation of the model `f` from a summary of `f`: a theorem `∀ xs, hyps → ∃ r, f xs = some r ∧ post` in the shape of `f_spec`. The binders up to the call of `f` are introduced, the call becomes its result, and the goal is one of the summary's conjuncts or follows from them by execution and closing. -/
elab "ts_summary_close " fact:term : tactic => do
  let some f ← factHead fact | throwError "ts_summary_close: {fact} is not a summary `∀ xs, hyps → ∃ r, f xs = some r ∧ post`"
  let arity := (← inferType (← mkConstWithLevelParams f)).getForallArity
  let findCall : TacticM (Option Lean.Expr) := withMainContext do
    let mut types := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do types := types.push (← instantiateMVars d.type)
    let isCall (e : Lean.Expr) : Bool := !e.hasLooseBVars && e.isAppOfArity f arity
    return types.findSome? (·.find? isCall)
  let mut call? ← findCall
  while call?.isNone do
    let g ← getMainGoal
    unless (← whnfR (← g.getType)).isForall do throwError "ts_summary_close: no call of {f}"
    let (_, g') ← g.intro1P
    replaceMainGoal [g']
    call? ← findCall
  let some call := call? | throwError "ts_summary_close: no call of {f}"
  unless ← withMainContext (useFact fact call false) do throwError "ts_summary_close: the summary does not apply to {call}"
  evalTactic (← `(tactic| try simp only [Option.some.injEq, forall_eq', forall_eq] at *))
  evalTactic (← `(tactic| try subst_vars))
  if ← closeByConjunct then return
  evalTactic (← `(tactic| ts_exec []))
  evalTactic (← `(tactic| all_goals ts_auto [] []))

namespace Contract
open Command

/-- Proves the open obligations of `f`'s contract (`returns`, `ensures_k`, `invariant`) from the summary `name` of `f`, a proved theorem in the shape of its `_spec` theorem, `∀ xs, hyps → ∃ r, f xs = some r ∧ post`; the number of obligations proved. The other obligations, such as those of its loops and calls, keep their proofs. -/
def summarize (name : Name) : CommandElabM Nat := do
  let fact := mkCIdent name
  let some f ← liftTermElabM <| factHeadOf fact
    | throwError "{name} is not a summary `∀ xs, hyps → ∃ r, f xs = some r ∧ post`"
  let open_ := (obligations.getState (← Lean.getEnv)).filter fun o => !o.generated && o.name.getPrefix == f
  let mut proved := 0
  for o in open_ do
    modifyEnv fun env => obligations.modifyState env (·.filter (·.name != o.name))
    match ← attempt { o with proof := ← `(Lean.Parser.Tactic.tacticSeq| ts_summary_close $fact) } with
    | some value =>
      addTheorem o.name o.type value
      proved := proved + 1
    | none => modifyEnv fun env => obligations.modifyState env (·.push o)
  discharge
  return proved

elab_rules : command
  | `(ts_summary $lemma) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo lemma
    if (← summarize name) == 0 then throwError "ts_summary: {name} proves no open obligation"

end Contract

/-- A loop body without `break` statements never leaves by `break`. -/
macro "ts_no_break" : tactic => `(tactic| repeat' (first | apply Shallow.SM.NoBrk.seq | apply Shallow.SM.NoBrk.ite | apply Shallow.SM.NoBrk.forOf | apply Shallow.SM.NoBrk.forLoop | apply Shallow.SM.NoBrk.whileLoop | apply Shallow.SM.NoBrk.step | apply Shallow.SM.NoBrk.skip | apply Shallow.SM.NoBrk.lift | apply Shallow.SM.NoBrk.ret | apply Shallow.SM.NoBrk.retWith | apply Shallow.SM.NoBrk.cont))

/-- A loop body without `return` statements never leaves by `return`. -/
macro "ts_no_return" : tactic => `(tactic| repeat' (first | apply Shallow.SM.NoRet.seq | apply Shallow.SM.NoRet.ite | apply Shallow.SM.NoRet.forOf | apply Shallow.SM.NoRet.forLoop | apply Shallow.SM.NoRet.whileLoop | apply Shallow.SM.NoRet.step | apply Shallow.SM.NoRet.skip | apply Shallow.SM.NoRet.lift | apply Shallow.SM.NoRet.brk | apply Shallow.SM.NoRet.cont))

/-- Replays a loop entry using normalized copies of its branch facts. Explicit rewrite proofs keep the kernel from reducing a whole entry computation across integer coercions. -/
elab "ts_entry " "[" eqs:term,* "]" : tactic => do
  let mut simps ← eqs.getElems.mapM fun f => `(Lean.Parser.Tactic.simpLemma| $f:term)
  let mut copies := #[]
  let declarations := (← getMainDecl).lctx.decls.toList.filterMap id
  for d in declarations do
    if d.isImplementationDetail || d.type.isForall then continue
    let prop ← withMainContext <| isProp d.type
    if !prop && d.value?.isNone then continue
    simps := simps.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent d.userName):term))
    if prop then
      let name ← mkFreshUserName `entry_fact
      let (_, next) ← (← getMainGoal).note name (mkFVar d.fvarId)
      replaceMainGoal [next]
      copies := copies.push (mkIdent name)
  let normalize ← `(tactic| simp (config := { implicitDefEqProofs := false }) (disch := first | assumption | omega)
    [ts_model, Shallow.ite_pos, Shallow.ite_neg, Shallow.dite_pos, Shallow.dite_neg,
      $simps,*, -Array.size_eq_zero_iff] at $copies:ident*)
  unless copies.isEmpty do evalTactic normalize
  let facts ← copies.mapM fun f => `(Lean.Parser.Tactic.simpLemma| $f:ident)
  evalTactic (← `(tactic| simp (config := { implicitDefEqProofs := false }) (disch := first | assumption | omega)
    [ts_model, Shallow.ite_pos, Shallow.ite_neg, Shallow.dite_pos, Shallow.dite_neg,
      $simps,*, $facts,*, -Array.size_eq_zero_iff]))

/-- Runs the loop with the measure `μ` in the goal or a hypothesis on its state `s`: `ts_entry` replays its entry, `exit` gives its invariant-based outcome, and case analysis replaces the run by that outcome. -/
elab "ts_loop " μ:ident " (" exit:term ") " "[" eqs:term,* "]" : tactic => do
  let m ← realizeGlobalConstNoOverloadWithInfo μ
  let loop ← withMainContext do
    let mut types := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do types := types.push (← instantiateMVars d.type)
    let isLoop (e : Lean.Expr) : Bool := !e.hasLooseBVars && (
      (e.isAppOfArity ``Shallow.SM.whileLoop 7 && (e.getArg! 3).isConstOf m) ||
      (e.isAppOfArity ``Shallow.SM.forLoop 8 && (e.getArg! 3).isConstOf m) ||
      (e.isAppOfArity ``Shallow.SM.forOf 10 && (e.getArg! 5).isConstOf m))
    let some loop := types.findSome? (·.find? isLoop) | throwError "no run of the loop with the measure {m} from a known state"
    return loop
  let s ← Term.exprToSyntax loop.appArg!
  let call ← Term.exprToSyntax loop
  let simps ← eqs.getElems.mapM fun f => `(Lean.Parser.Tactic.simpLemma| $f:term)
  let h := mkIdent `hexit
  evalTactic (← `(tactic| have $h := $exit $s (by ts_entry [$eqs,*])))
  let breaks := m.getPrefix ++ `breaks
  if (← Lean.getEnv).contains breaks then
    -- `breaks` takes the parameters of the loop's body, the models of callbacks and recursive calls
    let some body := loop.getAppArgs.find? (·.getAppFn.isConstOf (m.getPrefix ++ `body))
      | throwError "no body of the loop with the measure {m}"
    let args ← body.getAppArgs.mapM fun a => Term.exprToSyntax a
    let fact ← if args.isEmpty then `($(mkIdent breaks)) else `($(mkIdent breaks) $args*)
    evalTactic (← `(tactic| replace $h := Shallow.SM.LoopExit.withBreak $h $fact))
  let result := mkIdent (← factName "loop_result")
  evalTactic (← `(tactic| generalize $call = $result:ident at *))
  let before := (← getMainDecl).lctx
  evalTactic (← `(tactic| cases $result:ident))
  let mut goals := []
  for goal in ← getGoals do
    let mut goal := goal
    for d in (← goal.getDecl).lctx do
      if before.contains d.fvarId || d.isImplementationDetail then continue
      if ← goal.withContext (isProp d.type) then continue
      let stem := if d.type.isConstOf ``Unit || d.type.isConstOf ``PUnit then "loop_value"
        else if d.type.isAppOf ``Option then "loop_label" else "loop_state"
      goal ← goal.rename d.fvarId (Name.mkSimple stem)
    goals := goals ++ [goal]
  setGoals goals
  evalTactic (← `(tactic| all_goals simp only [Shallow.SM.LoopExit, Shallow.SM.LoopExitWithBreak, Shallow.SM.ForOfExit, reduceCtorEq, ne_eq, not_true_eq_false,
    false_and, true_and, and_false, exists_const, exists_false, or_false, Shallow.Res.ok.injEq, forall_eq', forall_const,
    imp_false, not_false_eq_true, false_implies, implies_true, $simps,*] at $h:ident))

end JS
