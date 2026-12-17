import JS.Builtins.Object
import JS.RegExp.Parser
import JS.RegExp.Matcher

/-!
# RegExp abstract operations

The abstract operations of §22.2 that the RegExp and String built-ins and regular expression
literals share: RegExpAlloc, RegExpInitialize and RegExpCreate (§22.2.3), IsRegExp (§7.2.6),
RegExpExec and RegExpBuiltinExec (§22.2.7), AdvanceStringIndex (§22.2.7.3) and GetSubstitution
(§22.1.3.19.1).
-/

namespace JS.Builtins.RegExp

open JSString (ofString)
open JS.Builtins.Object (toLength set)

def lastIndexKey : PropertyKey := .ofString "lastIndex"

def num (n : Nat) : Value := .number (.ofNat n)

/-- Whether a RegExp's flags contain a flag. -/
def hasFlag (flags : JSString) (c : Char) : Bool := flags.units.contains (UInt16.ofNat c.toNat)

/-- The RegExp Record (§22.2.2.1.1) of a RegExp's flags. -/
def rerOf (flags : JSString) : JS.RegExp.Rer :=
  { ignoreCase := hasFlag flags 'i', multiline := hasFlag flags 'm', dotAll := hasFlag flags 's',
    unicode := hasFlag flags 'u', unicodeSets := hasFlag flags 'v' }

/-- RegExpAlloc (§22.2.3.2). -/
def regExpAlloc (call : CallFn) (newTarget : Loc) : M Loc := do
  let proto ← getPrototypeFromConstructor call newTarget (← intrinsics).regExpPrototype
  let lastIndex : Property := .data .undefined (writable := true) (enumerable := false) (configurable := false)
  allocObj { kind := .ordinary, proto := some proto, props := [(lastIndexKey, lastIndex)] }

/-- RegExpInitialize (§22.2.3.3), with ParsePattern (§22.2.3.4) and CompilePattern. -/
def regExpInitialize (call : CallFn) (obj : Loc) (pattern flags : Value) : M Value := do
  let p ← if pattern matches .undefined then pure (ofString "") else toJSString call pattern
  let f ← if flags matches .undefined then pure (ofString "") else toJSString call flags
  let some fs := JS.RegExp.parseFlags f | throwError .syntax "Invalid regular expression flags"
  let u := fs.contains 'u'
  let v := fs.contains 'v'
  match JS.RegExp.parsePattern (JS.RegExp.characters p (u || v)) u v with
  | .error (.syntax message) => throwError .syntax s!"Invalid regular expression: {message}"
  | .error (.unsupported what) => unsupported what
  | .ok parsed =>
    modifyObj obj fun o => { o with kind := .regexp p f parsed }
    set call obj lastIndexKey (num 0)
    pure (.object obj)

/-- RegExpCreate (§22.2.3.1). -/
def regExpCreate (call : CallFn) (p f : Value) : M Value := do
  regExpInitialize call (← regExpAlloc call (← intrinsics).regExp) p f

/-- IsRegExp (§7.2.6). -/
def isRegExp (call : CallFn) (v : Value) : M Bool := do
  let .object l := v | return false
  let matcher ← getProp call l (.ofWellKnown .match)
  unless matcher matches .undefined do return toBoolean matcher
  pure ((← getObj l).kind matches .regexp ..)

/-- AdvanceStringIndex (§22.2.7.3). -/
def advanceStringIndex (s : JSString) (index : Nat) (unicode : Bool) : Nat :=
  if !unicode || index + 1 ≥ s.length then index + 1
  else index + ((s.codePointAt index).map (·.codeUnitCount)).getD 1

/-- The code unit index at which each code point of a string starts, and for each code unit
index up to the length the index of the code point it belongs to (the code point count at the
length). -/
def codePointIndices (s : JSString) : Array Nat × Array Nat := Id.run do
  let us := s.units.toArray
  let mut starts : Array Nat := #[]
  let mut owner : Array Nat := #[]
  let mut i := 0
  for _ in [0:us.size] do
    if i ≥ us.size then break
    let pair := JSString.isLeadingSurrogate us[i]! && i + 1 < us.size &&
      JSString.isTrailingSurrogate us[i + 1]!
    let k := starts.size
    starts := starts.push i
    owner := owner.push k
    if pair then owner := owner.push k
    i := i + (if pair then 2 else 1)
  return (starts, owner.push starts.size)

/-- The result of a successful match (RegExpBuiltinExec, §22.2.7.2, steps 12 to 31): the match
array with its `index`, `input` and `groups`, and with MakeMatchIndicesIndexPairArray
(§22.2.7.8) its `indices` under the `d` flag. `toStringIndex` is GetStringIndex (§22.2.7.4) under
either Unicode flag. -/
def matchResult (call : CallFn) (s : JSString) (pattern : JS.RegExp.Pattern) (hasIndices : Bool)
    (lastIndex e : Nat) (y : JS.RegExp.MatchState) (toStringIndex : Nat → Nat) : M Value := do
  let hasGroups := pattern.groupNames.any Option.isSome
  let groups ← if hasGroups then some <$> ordinaryObjectCreate none else pure none
  let mut values : Array Value := #[.string (s.substring lastIndex e)]
  let mut indices : Array (Option (Nat × Nat)) := #[some (lastIndex, e)]
  let mut groupNames : Array (Option JSString) := #[]
  let mut matchedGroupNames : List JSString := []
  for (name, i) in pattern.groupNames.zipIdx do
    let capture := (y.captures[i + 1]?.join).map fun (a, b) => (toStringIndex a, toStringIndex b)
    let capturedValue : Value := match capture with
      | some (a, b) => .string (s.substring a b)
      | none => .undefined
    values := values.push capturedValue
    indices := indices.push capture
    match name, groups with
    | some n, some g =>
      if matchedGroupNames.contains n then groupNames := groupNames.push none
      else
        if capture.isSome then matchedGroupNames := n :: matchedGroupNames
        createDataPropertyOrThrow call g (.string n) capturedValue
        groupNames := groupNames.push (some n)
    | _, _ => groupNames := groupNames.push none
  let a ← allocArray values.toList
  createDataPropertyOrThrow call a (.ofString "index") (num lastIndex)
  createDataPropertyOrThrow call a (.ofString "input") (.string s)
  createDataPropertyOrThrow call a (.ofString "groups") (match groups with | some g => .object g | none => .undefined)
  if hasIndices then
    let indexGroups ← if hasGroups then some <$> ordinaryObjectCreate none else pure none
    let mut pairs : Array Value := #[]
    for (m, i) in indices.toList.zipIdx do
      let pair ← match m with
        | some (a, b) => do pure (.object (← allocArray [num a, num b]))
        | none => pure .undefined
      pairs := pairs.push pair
      if let some (some n) := (if i > 0 then groupNames[i - 1]? else none) then
        if let some g := indexGroups then createDataPropertyOrThrow call g (.string n) pair
    let indicesArray ← allocArray pairs.toList
    createDataPropertyOrThrow call indicesArray (.ofString "groups")
      (match indexGroups with | some g => .object g | none => .undefined)
    createDataPropertyOrThrow call a (.ofString "indices") (.object indicesArray)
  pure (.object a)

/-- RegExpBuiltinExec (§22.2.7.2) of a RegExp. The search from `lastIndex` advances at least one
code unit per failed attempt, so it ends within the string's length plus one attempts. Under
either Unicode flag, a `lastIndex` inside a surrogate pair starts the match at the pair, and the
match array's `index` is `lastIndex` (step 19), which the end of an empty match precedes; engines
report the pair's start instead, so a match found there is not modelled. -/
def regExpBuiltinExec (call : CallFn) (r : Loc) (s : JSString) : M Value := do
  let length := s.length
  let mut lastIndex ← toLength call (← getProp call r lastIndexKey)
  let .regexp _ flags pattern := (← getObj r).kind
    | throwError .type "RegExp exec method called on incompatible receiver"
  let global := hasFlag flags 'g'
  let sticky := hasFlag flags 'y'
  let hasIndices := hasFlag flags 'd'
  if !global && !sticky then lastIndex := 0
  let fullUnicode := hasFlag flags 'u' || hasFlag flags 'v'
  let matcher := JS.RegExp.compilePattern pattern (rerOf flags)
  let input := JS.RegExp.characters s fullUnicode
  let (starts, owner) := if fullUnicode then codePointIndices s else (#[], #[])
  let toInputIndex (i : Nat) : Nat := if fullUnicode then owner[i]! else i
  let toStringIndex (k : Nat) : Nat := if fullUnicode then starts.getD k length else k
  for _ in [0:length + 2] do
    if lastIndex > length then
      if global || sticky then set call r lastIndexKey (num 0)
      return .null
    let inputIndex := toInputIndex lastIndex
    match matcher input inputIndex with
    | .success y =>
      if toStringIndex inputIndex != lastIndex then
        unsupported "a match from a lastIndex inside a surrogate pair"
      let e := toStringIndex y.endIndex
      if global || sticky then set call r lastIndexKey (num e)
      return ← matchResult call s pattern hasIndices lastIndex e y toStringIndex
    | .exhausted => throw .outOfFuel
    | .failure =>
      if sticky then
        set call r lastIndexKey (num 0)
        return .null
      lastIndex := advanceStringIndex s lastIndex fullUnicode
  unsupported "a RegExp search beyond the end of its string"

/-- RegExpExec (§22.2.7.1). -/
def regExpExec (call : CallFn) (r : Loc) (s : JSString) : M Value := do
  let exec ← getProp call r (.ofString "exec")
  if ← isCallable exec then
    let result ← call exec (.object r) [.string s]
    unless result matches .object _ | .null do
      throwError .type "The exec method must return an object or null"
    return result
  unless (← getObj r).kind matches .regexp .. do
    throwError .type "RegExp exec method called on incompatible receiver"
  regExpBuiltinExec call r s

def isDigit (u : UInt16) : Bool := 0x30 ≤ u.toNat && u.toNat ≤ 0x39

/-- GetSubstitution (§22.1.3.19.1): the replacement template with its `$` references replaced.
`captures` are Strings or undefined, `namedCaptures` undefined or an Object. -/
def getSubstitution (call : CallFn) (matched str : JSString) (position : Nat) (captures : List Value)
    (namedCaptures : Value) (template : JSString) : M JSString := do
  let stringLength := str.length
  let dollar := UInt16.ofNat '$'.toNat
  let mut result : List UInt16 := []
  let mut rest := template.units
  for _ in [0:template.length] do
    let c0 :: tail := rest | break
    let c1 := tail.head?
    let follows (x : Char) := c1 == some (UInt16.ofNat x.toNat)
    let (refLength, replacement) ← if c0 != dollar then pure (1, [c0])
      else if follows '$' then pure (2, [dollar])
      else if follows '`' then pure (2, (str.substring 0 position).units)
      else if follows '&' then pure (2, matched.units)
      else if follows '\'' then
        pure (2, (str.substring (min (position + matched.length) stringLength) stringLength).units)
      else if c1.any isDigit then do
        let d1 := (c1.getD 0).toNat - 0x30
        let two := (tail.drop 1).head?.any isDigit
        let captureLen := captures.length
        let (digitCount, index) :=
          if two then
            let index := d1 * 10 + ((tail.drop 1).head?.getD 0).toNat - 0x30
            if index > captureLen then (1, d1) else (2, index)
          else (1, d1)
        let ref := rest.take (1 + digitCount)
        if 1 ≤ index && index ≤ captureLen then
          match captures[index - 1]! with
          | .string capture => pure (1 + digitCount, capture.units)
          | _ => pure (1 + digitCount, [])
        else pure (1 + digitCount, ref)
      else if follows '<' then do
        match rest.idxOf? (UInt16.ofNat '>'.toNat), namedCaptures with
        | some gtPos, .object groups =>
          let groupName : JSString := ⟨(rest.take gtPos).drop 2⟩
          let capture ← getProp call groups (.string groupName)
          if capture matches .undefined then pure (gtPos + 1, [])
          else pure (gtPos + 1, (← toJSString call capture).units)
        | _, _ => pure (2, rest.take 2)
      else pure (1, [c0])
    result := result ++ replacement
    rest := rest.drop refLength
  pure ⟨result⟩

end JS.Builtins.RegExp
