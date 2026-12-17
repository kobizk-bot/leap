import Lean
import JS.Number.Conversion

/-! TypeScript presentation and bounded testing of executable shallow models. -/

open Lean Meta Elab PrettyPrinter Delaborator SubExpr

set_option Elab.async false

register_option ts.pp : Bool := {
  defValue := false
  descr := "display the shallow TypeScript model vocabulary in TypeScript syntax"
}

namespace JS.Verify

/-- Names of shallow models and record types introduced by `verify_ts`. -/
initialize models : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun entries => entries.foldl (fun s ns => ns.foldl NameSet.insert s) {}
  }

private partial def modelType (env : Environment) (type : Expr) : Bool :=
  match type with
  | .forallE _ domain body _ => modelType env domain && modelType env body
  | _ =>
    let name := type.getAppFn.constName?.getD .anonymous
    if name == ``Array || name == ``Prod || name == ``Option then type.getAppArgs.all (modelType env)
    else [``Number, ``JSString, ``Nat, ``Int, ``Bool, ``Unit].contains name ||
      (isStructure env name && (env.contains (name.appendAfter "_fields") || env.contains (name.appendAfter "_keys")))

/-- Registers the shallow declarations after elaborating generated commands. -/
def registerModels (before : Environment) : CoreM Unit := do
  let env ← getEnv
  for (name, info) in env.constants.map₂.toList do
    unless before.contains name do
      if (info matches .defnInfo _) && (env.getProjectionFnInfo? name).isNone && modelType env info.type then
        modifyEnv (models.addEntry · name)
      if isStructure env name && (env.contains (name.appendAfter "_fields") || env.contains (name.appendAfter "_keys")) then
        modifyEnv (models.addEntry · name)

/-- Shortest round-tripping decimal, preserving the sign of zero. -/
def numberText (n : Number) : String :=
  if n.bits == Number.negZero.bits then "-0" else n.toJSString.toString

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

/-- Escapes UTF-16 units individually, including lone surrogates. -/
def stringText (s : JSString) : String :=
  "\"" ++ String.join (s.units.map fun u =>
    let n := u.toNat
    if n == 34 then "\\\""
    else if n == 92 then "\\\\"
    else if 32 ≤ n && n < 127 then String.singleton (Char.ofNat n)
    else "\\u" ++ String.ofList ([n / 4096, n / 256 % 16, n / 16 % 16, n % 16].map hexDigit)) ++ "\""

-- This category supplies formatters without adding TypeScript notation to Lean terms.
declare_syntax_cat tsDisplay
syntax:50 term:51 " <= " term:51 : tsDisplay
syntax:50 term:51 " < " term:51 : tsDisplay
syntax:50 term:51 " === " term:51 : tsDisplay
syntax:50 term:51 " !== " term:51 : tsDisplay
syntax:65 term:66 " + " term:66 : tsDisplay
syntax:65 term:66 " - " term:66 : tsDisplay
syntax:70 term:71 " * " term:71 : tsDisplay
syntax (name := tsLength) term:max noWs "." ident : tsDisplay
syntax (name := tsSliceFrom) term:max noWs "." ident noWs "(" term ")" : tsDisplay
syntax (name := tsSliceRange) term:max noWs "." ident noWs "(" term ", " term ")" : tsDisplay
syntax "[..." term ", " term "]" : tsDisplay
syntax term:max noWs "(" term,* ")" : tsDisplay
declare_syntax_cat tsField
syntax ident ": " term : tsField
syntax "{" tsField,* "}" : tsDisplay
syntax (name := text) str : tsDisplay

@[formatter JS.Verify.text] def formatText : Formatter := do
  let stx ← Syntax.MonadTraverser.getCur
  let some value := stx[0].isStrLit? | throwError "expected display text"
  Formatter.pushToken .none value false
  Syntax.MonadTraverser.goLeft

private def ts (stx : TSyntax `tsDisplay) : Term := ⟨stx.raw⟩
private def rawText (s : String) : Term :=
  ts ⟨mkNode ``text #[Syntax.mkStrLit s]⟩

private def enabled : DelabM Unit := do
  unless (← getOptions).getBool `ts.pp false do failure

private def arg (i : Nat) : DelabM Term := withNaryArg i delab

private def boolValue (e : Expr) : Option Bool :=
  if e.isConstOf ``Bool.true then some true
  else if e.isConstOf ``Bool.false then some false else none

@[delab app.Eq]
def delabComparison : Delab := do
  enabled
  let args := (← getExpr).getAppArgs
  guard (args.size == 3)
  let lhs := args[1]!
  let rhs := args[2]!
  if lhs.isAppOfArity ``Number.lessThan 2 && rhs.isAppOfArity ``Option.some 2 then
    let some b := boolValue rhs.appArg! | failure
    let a ← withNaryArg 1 <| arg (if b then 0 else 1)
    let c ← withNaryArg 1 <| arg (if b then 1 else 0)
    return ts (← if b then `(tsDisplay| $a:term < $c:term) else `(tsDisplay| $a:term <= $c:term))
  if lhs.isAppOfArity ``Number.equal 2 then
    let some b := boolValue rhs | failure
    let a ← withNaryArg 1 <| arg 0
    let c ← withNaryArg 1 <| arg 1
    return ts (← if b then `(tsDisplay| $a:term === $c:term) else `(tsDisplay| $a:term !== $c:term))
  failure

@[delab app.JS.Number.equal]
def delabStrictEqual : Delab := do
  enabled
  guard ((← getExpr).getAppNumArgs == 2)
  let a ← arg 0
  let b ← arg 1
  return ts (← `(tsDisplay| $a:term === $b:term))

@[delab app.JS.Number.add, delab app.JS.Number.sub, delab app.JS.Number.mul]
def delabArithmetic : Delab := do
  enabled
  let e ← getExpr
  guard (e.getAppNumArgs == 2)
  let a ← arg 0
  let b ← arg 1
  return ts (← match e.getAppFn.constName! with
    | ``Number.add => `(tsDisplay| $a:term + $b:term)
    | ``Number.sub => `(tsDisplay| $a:term - $b:term)
    | _ => `(tsDisplay| $a:term * $b:term))

@[delab app.Array.size]
def delabLength : Delab := do
  enabled
  guard ((← getExpr).getAppNumArgs == 2)
  let a ← arg 1
  return ⟨mkNode ``tsLength #[a, mkAtom ".", mkIdent `length]⟩

@[delab app.Array.extract]
def delabSlice : Delab := do
  enabled
  let args := (← getExpr).getAppArgs
  guard (args.size == 4)
  let a ← arg 1
  let i ← arg 2
  if args[3]!.isAppOfArity ``Array.size 2 && args[3]!.appArg! == args[1]! then
    return ⟨mkNode ``tsSliceFrom #[a, mkAtom ".", mkIdent `slice, mkAtom "(", i, mkAtom ")"]⟩
  let j ← arg 3
  return ⟨mkNode ``tsSliceRange #[a, mkAtom ".", mkIdent `slice, mkAtom "(", i, mkAtom ",", j, mkAtom ")"]⟩

@[delab app.Array.push]
def delabPush : Delab := do
  enabled
  guard ((← getExpr).getAppNumArgs == 3)
  let a ← arg 1
  let x ← arg 2
  return ts (← `(tsDisplay| [...$a:term, $x:term]))

@[delab app.JS.Number.ofNat]
def delabOfNat : Delab := do
  enabled
  guard ((← getExpr).getAppNumArgs == 1)
  let e := (← getExpr).appArg!
  if let some n ← getNatValue? e then return rawText (numberText (Number.ofNat n))
  arg 0

@[delab app.JS.Number.mk]
def delabNumberBits : Delab := do
  enabled
  guard ((← getExpr).getAppNumArgs == 1)
  guard (!(← getExpr).hasFVar && !(← getExpr).hasMVar)
  let bits ← whnf (mkApp (mkConst ``UInt64.toNat) (← getExpr).appArg!)
  let some n ← getNatValue? bits | failure
  return rawText (numberText ⟨n.toUInt64⟩)

@[delab app.JS.Number.nan, delab app.JS.Number.posInf, delab app.JS.Number.negInf,
  delab app.JS.Number.posZero, delab app.JS.Number.negZero]
def delabNumberConstant : Delab := do
  enabled
  return rawText (match (← getExpr).constName! with
    | ``Number.nan => "NaN" | ``Number.posInf => "Infinity" | ``Number.negInf => "-Infinity"
    | ``Number.negZero => "-0" | _ => "0")

@[delab app.JS.JSString.mk]
def delabStringUnits : Delab := do
  enabled
  guard ((← getExpr).getAppNumArgs == 1)
  let some units ← getListLitOf? (← getExpr).appArg! (fun u => do
    let n ← getNatValue? (← whnf (mkApp (mkConst ``UInt16.toNat) u))
    return n.map Nat.toUInt16) | failure
  return rawText (stringText ⟨units.toList⟩)

@[delab app.JS.JSString.ofString]
def delabString : Delab := do
  enabled
  guard ((← getExpr).getAppNumArgs == 1)
  let .lit (.strVal s) := (← getExpr).appArg! | failure
  return rawText (stringText (JSString.ofString s))

@[delab app]
def delabModel : Delab := do
  enabled
  let e ← getExpr
  guard e.isApp
  let .const name _ := e.getAppFn | failure
  let env ← getEnv
  if let some info := env.find? name then
    if let .ctorInfo ctor := info then
      guard ((models.getState env).contains ctor.induct)
      let some structInfo := getStructureInfo? env ctor.induct | failure
      guard (e.getAppNumArgs == structInfo.fieldNames.size)
      let fields ← structInfo.fieldNames.mapM fun n => pure (mkIdent (Name.mkSimple n.getString!))
      let values ← (List.range e.getAppNumArgs).toArray.mapM arg
      let pairs ← fields.zip values |>.mapM fun (f, v) => `(tsField| $f:ident : $v:term)
      return ts (← `(tsDisplay| {$pairs:tsField,*}))
  guard ((models.getState env).contains name)
  let fn ← withNaryFn delab
  let args ← (List.range e.getAppNumArgs).toArray.mapM arg
  return ts (← `(tsDisplay| $fn:term($args,*)))

/-- Repeatable pseudorandom seeds keep diagnostics reproducible. -/
def mix (seed : Nat) : Nat :=
  let x := seed.toUInt64 + 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  ((x ^^^ (x >>> 31)) &&& 0xffffffff).toNat

/-- Executable test data and TypeScript rendering for a shallow value type. -/
class Samples (α : Type) where
  sample : Nat → α
  render : α → String

def sampleValue {α : Type} (dict : Samples α) (seed : Nat) : α := dict.sample seed

def renderValue {α : Type} (dict : Samples α) (value : α) : String := dict.render value

private def numberEdges : Array Number :=
  #[Number.posZero, Number.ofNat 1, Number.ofInt (-1), Number.nan, Number.negZero,
    Number.posInf, Number.negInf, Number.ofNat 9007199254740991,
    Number.ofNat 9007199254740992, Number.ofNat 9007199254740993,
    Number.ofInt (-9007199254740991), Number.ofInt (-9007199254740992),
    Number.ofRat (1/2), Number.ofRat (-1/2), ⟨1⟩, ⟨0x7fefffffffffffff⟩,
    ⟨0xfff8000000000001⟩, Number.ofNat 2]

instance : Samples Number where
  sample seed :=
    if seed < numberEdges.size then numberEdges[seed]!
    else if seed % 3 == 0 then Number.ofInt (Int.ofNat (mix seed % 201) - 100)
    else if seed % 3 == 1 then numberEdges[mix seed % numberEdges.size]!
    else ⟨(mix seed * 4294967296 + mix (mix seed)).toUInt64⟩
  render := numberText

instance : Samples Nat where
  sample seed := if seed < 8 then seed else mix seed % 32
  render := toString

instance : Samples Int where
  sample seed := Int.ofNat (mix seed % 65) - 32
  render := toString

instance : Samples Bool where
  sample seed := seed % 2 == 1
  render := fun b => if b then "true" else "false"

instance : Samples JSString where
  sample seed :=
    let edges : Array JSString := #[⟨[]⟩, JSString.ofString "a", ⟨[0]⟩, ⟨[0xd800]⟩,
      ⟨[0xdc00]⟩, ⟨[0xd83d, 0xde00]⟩, ⟨[34, 92, 10]⟩, JSString.ofString "abc"]
    if seed < edges.size then edges[seed]!
    else ⟨(List.range (mix seed % 6)).map fun i => (mix (seed + i) % 65536).toUInt16⟩
  render := stringText

/-- Arrays include empty, singleton, NaN-between-numbers and random short inputs. -/
@[instance_reducible] def arraySamples {α : Type} (element : Samples α) : Samples (Array α) where
  sample seed :=
    match seed with
    | 0 => #[]
    | 1 => #[element.sample 1]
    | 2 => #[element.sample 3]
    | 3 => #[element.sample 1, element.sample 3, element.sample 0]
    | 4 => #[element.sample 1, element.sample 3]
    | 5 => #[element.sample 0, element.sample 1]
    | 6 => #[element.sample 1, element.sample 0]
    | _ => (List.range (mix seed % 6)).toArray.map fun i =>
        element.sample (if seed < 64 then mix (seed + i) % 18 else mix (seed + i))
  render xs := "[" ++ String.intercalate ", " (xs.toList.map element.render) ++ "]"

instance [element : Samples α] : Samples (Array α) := arraySamples element

/-- Enumerates early edge combinations, then separates pseudorandom argument streams. -/
def inputSeed (seed argument : Nat) : Nat :=
  if seed < 64 then
    if argument == 0 then seed % 8 else seed / (8 ^ argument) % 8
  else mix (seed + argument)

private partial def samplesFor (type : Expr) : MetaM Expr := do
  let type ← whnf type
  if type.isAppOfArity ``Array 1 then
    return ← mkAppM ``arraySamples #[← samplesFor type.appArg!]
  let name := type.getAppFn.constName?.getD .anonymous
  if (models.getState (← getEnv)).contains name && isStructure (← getEnv) name then
    let some info := getStructureInfo? (← getEnv) name | throwError "unknown record {name}"
    return ← withLocalDeclD `seed (mkConst ``Nat) fun seed => do
      let mut values := #[]
      for i in [:info.fieldNames.size] do
        let field := (info.getProjFn? i).get!
        let fieldInfo ← getConstInfo field
        let fieldType ← forallTelescope fieldInfo.type fun _ result => pure result
        let dict ← samplesFor fieldType
        let fieldSeed ← mkAppM ``inputSeed #[seed, toExpr i]
        values := values.push (← mkAppM ``sampleValue #[dict, fieldSeed])
      let ctor := mkAppN (mkConst (name ++ `mk)) values
      let sample ← mkLambdaFVars #[seed] ctor
      let render ← withLocalDeclD `value type fun value => do
        let mut text := toExpr "{"
        for i in [:info.fieldNames.size] do
          let field := (info.getProjFn? i).get!
          let v ← mkAppM field #[value]
          let dict ← samplesFor (← inferType v)
          let rendered ← mkAppM ``renderValue #[dict, v]
          let label := (if i == 0 then "" else ", ") ++ field.getString! ++ ": "
          text ← mkAppM ``String.append #[text, toExpr label]
          text ← mkAppM ``String.append #[text, rendered]
        text ← mkAppM ``String.append #[text, toExpr "}"]
        mkLambdaFVars #[value] text
      return ← mkAppM ``Samples.mk #[sample, render]
  try synthInstance (mkApp (mkConst ``Samples) type)
  catch _ => throwError "ts_check cannot sample {type}; expected numbers, booleans, strings, small arrays, or generated records"

/-- Searches a fixed budget; this is a diagnostic, never a proof procedure. -/
def checkCases (test : Nat → Bool) : Option Nat :=
  (List.range 512).find? fun seed => !(test seed)

private partial def checkProposition (proposition : Expr) : TermElabM MessageData := do
  unless ← isProp proposition do throwError "ts_check expects a proposition"
  withLocalDeclD `seed (mkConst ``Nat) fun seed => do
    let mut body := proposition
    let mut inputs : Array (Name × Expr × Expr) := #[]
    repeat
      body ← whnf body
      let .forallE name type rest _ := body | break
      if ← isProp type then break
      let dict ← samplesFor type
      let offset ← mkAppM ``inputSeed #[seed, toExpr inputs.size]
      let value ← mkAppM ``sampleValue #[dict, offset]
      inputs := inputs.push (name, dict, value)
      body := rest.instantiate1 value
    let decision ← try mkDecide body catch _ =>
      throwError "ts_check needs an executable Decidable instance for the sampled proposition:{indentExpr body}"
    let test ← mkLambdaFVars #[seed] decision
    let search ← mkAppM ``checkCases #[test]
    let result ← unsafe evalExpr (Option Nat) (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat)) search
    match result with
    | none => return m!"No counterexample found in 512 tests (not a proof)."
    | some index =>
      let mut assignments : Array String := #[]
      for (name, dict, value) in inputs do
        let rendered ← mkAppM ``renderValue #[dict, value]
        let rendered := rendered.replaceFVar seed (toExpr index)
        let text ← unsafe evalExpr String (mkConst ``String) rendered
        assignments := assignments.push s!"{name} = {text}"
      return m!"Counterexample (test {index + 1}/512):\n{String.intercalate "\n" assignments.toList}"

elab "#ts_check " proposition:term : command => do
  let message ← Command.liftTermElabM do
    let p ← Term.elabTermEnsuringType proposition (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    checkProposition (← instantiateMVars p)
  logInfo message

/-- Reports a sampled counterexample without changing or discharging the goal. -/
elab "ts_counterexample" : tactic => do
  let goal ← Tactic.getMainGoal
  goal.withContext do
    let mut locals := #[]
    for decl in (← getLCtx) do
      unless decl.isImplementationDetail do locals := locals.push decl.toExpr
    let proposition ← mkForallFVars locals (← goal.getType)
    logInfo (← checkProposition proposition)

end JS.Verify
