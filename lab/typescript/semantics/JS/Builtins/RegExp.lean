import JS.Builtins.String
import JS.Builtins.Promise

/-!
# RegExp

The RegExp constructor (§22.2.4), its properties (§22.2.5) and the properties of the RegExp
prototype object (§22.2.6). The legacy `RegExp.prototype.compile` (B.2.4) is not modelled.
-/

namespace JS.Builtins.RegExp

open JSString (ofString)
open JS.Builtins.Object (toLength set lengthOfArrayLike)

/-- RegExp (§22.2.4.1), with `newTarget` absent for a call. -/
def regExpConstructor (call : CallFn) (args : List Value) (newTarget? : Option Loc) : M Value := do
  let pattern := arg args 0
  let flags := arg args 1
  let patternIsRegExp ← isRegExp call pattern
  let newTarget ← match newTarget? with
    | some nt => pure nt
    | none => do
      let nt := (← intrinsics).regExp
      if let .object pl := pattern then
        if patternIsRegExp && flags matches .undefined then
          let patternConstructor ← getProp call pl (.ofString "constructor")
          if patternConstructor.sameValue (.object nt) then return pattern
      pure nt
  let (p, f) ← match pattern with
    | .object pl => do
      match (← getObj pl).kind with
      | .regexp source originalFlags _ =>
        pure (.string source, if flags matches .undefined then .string originalFlags else flags)
      | _ =>
        if patternIsRegExp then
          let p ← getProp call pl (.ofString "source")
          let f ← if flags matches .undefined then getProp call pl (.ofString "flags") else pure flags
          pure (p, f)
        else pure (pattern, flags)
    | _ => pure (pattern, flags)
  regExpInitialize call (← regExpAlloc call newTarget) p f

/-- UTF16EncodeCodePoint (§11.1.1), lone surrogates as themselves. -/
def utf16 (c : Nat) : List UInt16 :=
  if c < 0x10000 then [UInt16.ofNat c]
  else [UInt16.ofNat (0xD800 + (c - 0x10000) / 0x400), UInt16.ofNat (0xDC00 + (c - 0x10000) % 0x400)]

/-- EncodeForRegExpEscape (§22.2.5.1.1) of a code point. -/
def encodeForRegExpEscape (c : Nat) : List UInt16 :=
  let hex (n width : Nat) : List UInt16 :=
    let digits := Nat.toDigits 16 n
    (List.replicate (width - digits.length) '0' ++ digits).map fun d => UInt16.ofNat d.toNat
  let backslash := UInt16.ofNat '\\'.toNat
  let controls := [(0x09, 't'), (0x0A, 'n'), (0x0B, 'v'), (0x0C, 'f'), (0x0D, 'r')]
  if JS.RegExp.Parser.isSyntaxCharacter c || c == '/'.toNat then [backslash, UInt16.ofNat c]
  else if let some (_, l) := controls.find? (·.1 == c) then [backslash, UInt16.ofNat l.toNat]
  else if ",-=<>#&!%:;@~'`\"".toList.any (·.toNat == c) ||
      JS.RegExp.whiteSpaceOrLineTerminator.contains c || (0xD800 ≤ c && c ≤ 0xDFFF) then
    if c ≤ 0xFF then [backslash, UInt16.ofNat 'x'.toNat] ++ hex c 2
    else (utf16 c).flatMap fun u => [backslash, UInt16.ofNat 'u'.toNat] ++ hex u.toNat 4
  else utf16 c

/-- RegExp.escape (§22.2.5.1). -/
def escape (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let .string s := arg args 0 | throwError .type "RegExp.escape requires a string"
  let mut escaped : List UInt16 := []
  for c in s.stringToCodePoints do
    if escaped.isEmpty && (JS.RegExp.Parser.isDecimalDigit c || JS.RegExp.Parser.isAsciiLetter c) then
      escaped := [UInt16.ofNat '\\'.toNat, UInt16.ofNat 'x'.toNat] ++
        (Nat.toDigits 16 c).map fun d => UInt16.ofNat d.toNat
    else escaped := escaped ++ encodeForRegExpEscape c
  pure (.string ⟨escaped⟩)

/-- The RegExp receiver of a prototype method: an object. -/
def thisObject (this : Value) : M Loc := do
  let .object l := this | throwError .type "RegExp method called on a non-object"
  pure l

/-- exec (§22.2.6.2). -/
def exec (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let .object r := this | throwError .type "RegExp exec method called on incompatible receiver"
  unless (← getObj r).kind matches .regexp .. do
    throwError .type "RegExp exec method called on incompatible receiver"
  regExpBuiltinExec call r (← toJSString call (arg args 0))

/-- test (§22.2.6.16). -/
def test (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let r ← thisObject this
  let s ← toJSString call (arg args 0)
  pure (.bool !((← regExpExec call r s) matches .null))

/-- toString (§22.2.6.17). -/
def toString (call : CallFn) (this : Value) (_ : List Value) : M Value := do
  let r ← thisObject this
  let pattern ← toJSString call (← getProp call r (.ofString "source"))
  let flags ← toJSString call (← getProp call r (.ofString "flags"))
  pure (.string (ofString "/" ++ pattern ++ ofString "/" ++ flags))

/-- The flag getters, in the order of the `flags` getter (§22.2.6.4). -/
def flagGetters : List (String × Char) :=
  [("hasIndices", 'd'), ("global", 'g'), ("ignoreCase", 'i'), ("multiline", 'm'), ("dotAll", 's'),
   ("unicode", 'u'), ("unicodeSets", 'v'), ("sticky", 'y')]

/-- RegExpHasFlag (§22.2.6.4.1). -/
def hasFlagGetter (c : Char) (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let r ← thisObject this
  match (← getObj r).kind with
  | .regexp _ flags _ => pure (.bool (hasFlag flags c))
  | _ =>
    if r == (← intrinsics).regExpPrototype then return .undefined
    throwError .type "RegExp flag getter called on incompatible receiver"

/-- get flags (§22.2.6.4). -/
def flags (call : CallFn) (this : Value) (_ : List Value) : M Value := do
  let r ← thisObject this
  let mut codeUnits : List UInt16 := []
  for (name, c) in flagGetters do
    if toBoolean (← getProp call r (.ofString name)) then
      codeUnits := codeUnits ++ [UInt16.ofNat c.toNat]
  pure (.string ⟨codeUnits⟩)

/-- EscapeRegExpPattern (§22.2.6.13.1), escaping as V8 does: a `/` outside a class and line
terminators, and `(?:)` for the empty pattern. -/
def escapeRegExpPattern (source : JSString) : JSString := Id.run do
  if source.length = 0 then return ofString "(?:)"
  let us := source.units.toArray
  let mut out : List UInt16 := []
  let mut inClass := false
  let mut i := 0
  let code (c : Char) := UInt16.ofNat c.toNat
  for _ in [0:us.size] do
    if i ≥ us.size then break
    let c := us[i]!
    let next := us[i + 1]?
    if c == code '\\' then
      if next.any (JS.RegExp.isLineTerminator ·.toNat) then
        i := i + 1
        continue
      out := out ++ [c] ++ next.toList
      i := i + 2
      continue
    let escaped : List UInt16 :=
      if c == code '/' && !inClass then [code '\\', c]
      else if c == 0x0A then (ofString "\\n").units
      else if c == 0x0D then (ofString "\\r").units
      else if c == 0x2028 then (ofString "\\u2028").units
      else if c == 0x2029 then (ofString "\\u2029").units
      else [c]
    if c == code '[' then inClass := true
    if c == code ']' then inClass := false
    out := out ++ escaped
    i := i + 1
  return ⟨out⟩

/-- get source (§22.2.6.13). -/
def source (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let r ← thisObject this
  match (← getObj r).kind with
  | .regexp src _ _ => pure (.string (escapeRegExpPattern src))
  | _ =>
    if r == (← intrinsics).regExpPrototype then return .string (ofString "(?:)")
    throwError .type "RegExp source getter called on incompatible receiver"

/-- The flags of a RegExp as its `flags` property gives them. -/
def flagsOf (call : CallFn) (r : Loc) : M JSString := do
  toJSString call (← getProp call r (.ofString "flags"))

/-- RegExp.prototype[@@match] (§22.2.6.8). -/
def symbolMatch (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let rx ← thisObject this
  let s ← toJSString call (arg args 0)
  let flags ← flagsOf call rx
  if !hasFlag flags 'g' then return ← regExpExec call rx s
  let fullUnicode := hasFlag flags 'u' || hasFlag flags 'v'
  set call rx lastIndexKey (num 0)
  let mut found : Array Value := #[]
  for _ in [0:fuel] do
    let .object result ← regExpExec call rx s
      | if found.isEmpty then return .null else return .object (← allocArray found.toList)
    let matchStr ← toJSString call (← getProp call result (.ofNat 0))
    found := found.push (.string matchStr)
    if matchStr.length = 0 then
      let thisIndex ← toLength call (← getProp call rx lastIndexKey)
      set call rx lastIndexKey (num (advanceStringIndex s thisIndex fullUnicode))
  throw .outOfFuel

/-- RegExp.prototype[@@matchAll] (§22.2.6.9). -/
def symbolMatchAll (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let r ← thisObject this
  let s ← toJSString call (arg args 0)
  let c ← Promise.speciesConstructor call r (.object (← intrinsics).regExp)
  let flags ← flagsOf call r
  let .object matcher ← Promise.construct call c [.object r, .string flags]
    | throwError .type "The species constructor did not return an object"
  let lastIndex ← toLength call (← getProp call r lastIndexKey)
  set call matcher lastIndexKey (num lastIndex)
  let global := hasFlag flags 'g'
  let fullUnicode := hasFlag flags 'u' || hasFlag flags 'v'
  Iterator.createIteratorFromClosure .regExpStringIterator
    (← intrinsics).regExpStringIteratorPrototype (.regExpString matcher s global fullUnicode)

/-- RegExp.prototype[@@replace] (§22.2.6.11). -/
def symbolReplace (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let rx ← thisObject this
  let s ← toJSString call (arg args 0)
  let lengthS := s.length
  let replaceValue := arg args 1
  let functionalReplace ← isCallable replaceValue
  let template ← if functionalReplace then pure (ofString "") else toJSString call replaceValue
  let flags ← flagsOf call rx
  let global := hasFlag flags 'g'
  let fullUnicode := hasFlag flags 'u' || hasFlag flags 'v'
  if global then set call rx lastIndexKey (num 0)
  let mut results : Array Loc := #[]
  let mut done := false
  for _ in [0:fuel] do
    if done then break
    match ← regExpExec call rx s with
    | .object result =>
      results := results.push result
      if !global then done := true
      else
        let matchStr ← toJSString call (← getProp call result (.ofNat 0))
        if matchStr.length = 0 then
          let thisIndex ← toLength call (← getProp call rx lastIndexKey)
          set call rx lastIndexKey (num (advanceStringIndex s thisIndex fullUnicode))
    | _ => done := true
  unless done do throw .outOfFuel
  let mut accumulated := ofString ""
  let mut nextSourcePosition := 0
  for result in results do
    let resultLength ← lengthOfArrayLike call result
    let nCaptures := resultLength - 1
    let matched ← toJSString call (← getProp call result (.ofNat 0))
    let matchLength := matched.length
    let position ← toNumber call (← getProp call result (.ofString "index"))
    let position := (String.clamp position.toIntegerOrInfinity 0 lengthS).toNat
    let mut captures : Array Value := #[]
    for n in [1:nCaptures + 1] do
      let capN ← getProp call result (.ofNat n)
      captures := captures.push (← if capN matches .undefined then pure .undefined
        else do pure (.string (← toJSString call capN)))
    let namedCaptures ← getProp call result (.ofString "groups")
    let replacement ← if functionalReplace then do
        let replacerArgs := [.string matched] ++ captures.toList ++ [.number (.ofNat position), .string s] ++
          (if namedCaptures matches .undefined then [] else [namedCaptures])
        toJSString call (← call replaceValue .undefined replacerArgs)
      else do
        let namedCaptures ← if namedCaptures matches .undefined then pure .undefined
          else do pure (.object (← Object.toObject namedCaptures))
        getSubstitution call matched s position captures.toList namedCaptures template
    if position ≥ nextSourcePosition then
      accumulated := accumulated ++ s.substring nextSourcePosition position ++ replacement
      nextSourcePosition := position + matchLength
  if nextSourcePosition ≥ lengthS then return .string accumulated
  pure (.string (accumulated ++ s.substring nextSourcePosition lengthS))

/-- RegExp.prototype[@@search] (§22.2.6.12). -/
def symbolSearch (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let rx ← thisObject this
  let s ← toJSString call (arg args 0)
  let previousLastIndex ← getProp call rx lastIndexKey
  unless previousLastIndex.sameValue (num 0) do set call rx lastIndexKey (num 0)
  let result ← regExpExec call rx s
  let currentLastIndex ← getProp call rx lastIndexKey
  unless currentLastIndex.sameValue previousLastIndex do set call rx lastIndexKey previousLastIndex
  match result with
  | .object l => getProp call l (.ofString "index")
  | _ => pure (.number (.ofInt (-1)))

/-- RegExp.prototype[@@split] (§22.2.6.14). -/
def symbolSplit (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let rx ← thisObject this
  let s ← toJSString call (arg args 0)
  let c ← Promise.speciesConstructor call rx (.object (← intrinsics).regExp)
  let flags ← flagsOf call rx
  let unicodeMatching := hasFlag flags 'u' || hasFlag flags 'v'
  let newFlags := if hasFlag flags 'y' then flags else flags ++ ofString "y"
  let .object splitter ← Promise.construct call c [.object rx, .string newFlags]
    | throwError .type "The species constructor did not return an object"
  let a ← allocArray []
  let mut lengthA := 0
  let lim ← if arg args 1 matches .undefined then pure 4294967295
    else pure (← toNumber call (arg args 1)).toUint32Nat
  if lim = 0 then return .object a
  if s.length = 0 then
    unless (← regExpExec call splitter s) matches .null do return .object a
    createDataPropertyOrThrow call a (.ofNat 0) (.string s)
    return .object a
  let size := s.length
  let mut p := 0
  let mut q := p
  for _ in [0:fuel] do
    if q ≥ size then break
    set call splitter lastIndexKey (num q)
    match ← regExpExec call splitter s with
    | .object z =>
      let e := min (← toLength call (← getProp call splitter lastIndexKey)) size
      if e = p then q := advanceStringIndex s q unicodeMatching
      else
        createDataPropertyOrThrow call a (.ofNat lengthA) (.string (s.substring p q))
        lengthA := lengthA + 1
        if lengthA = lim then return .object a
        p := e
        let numberOfCaptures := (← lengthOfArrayLike call z) - 1
        for i in [1:numberOfCaptures + 1] do
          createDataPropertyOrThrow call a (.ofNat lengthA) (← getProp call z (.ofNat i))
          lengthA := lengthA + 1
          if lengthA = lim then return .object a
        q := p
    | _ => q := advanceStringIndex s q unicodeMatching
  if q < size then throw .outOfFuel
  createDataPropertyOrThrow call a (.ofNat lengthA) (.string (s.substring p size))
  pure (.object a)

def prototypeMethods : List (String × Nat × BuiltinCall) :=
  [("exec", 1, fun _ => exec), ("test", 1, fun _ => test), ("toString", 0, fun _ => toString)]

def symbolMethods : List (WellKnownSymbol × String × Nat × BuiltinCall) :=
  [(.match, "RegExp.prototype[@@match]", 1, symbolMatch),
   (.matchAll, "RegExp.prototype[@@matchAll]", 1, fun _ => symbolMatchAll),
   (.replace, "RegExp.prototype[@@replace]", 2, symbolReplace),
   (.search, "RegExp.prototype[@@search]", 1, fun _ => symbolSearch),
   (.split, "RegExp.prototype[@@split]", 2, symbolSplit)]

def builtins : List Builtin :=
  [{ name := "RegExp", call := fun _ call _ args => regExpConstructor call args none,
     construct := some fun _ call args newTarget => regExpConstructor call args (some newTarget) },
   { name := "RegExp.escape", call := fun _ => escape },
   { name := "get RegExp[@@species]", call := fun _ _ this _ => pure this },
   { name := "get RegExp.prototype.flags", call := fun _ => flags },
   { name := "get RegExp.prototype.source", call := fun _ => source }] ++
  flagGetters.map (fun (name, c) => { name := "get RegExp.prototype." ++ name, call := fun _ => hasFlagGetter c }) ++
  prototypeMethods.map (fun (name, _, f) => { name := "RegExp.prototype." ++ name, call := f }) ++
  symbolMethods.map (fun (_, name, _, f) => { name, call := f })

/-- The RegExp constructor and prototype (§22.2.4–6). -/
def install (global : EnvLoc) : M Unit := do
  let i ← intrinsics
  let ctor := i.regExp
  let proto := i.regExpPrototype
  modifyObj ctor fun o => { o with props := [
    (.string lengthKey, .data (.number (.ofNat 2)) (writable := false) (enumerable := false)),
    (.ofString "name", .data (.string (ofString "RegExp")) (writable := false) (enumerable := false))] }
  defineConstant ctor "prototype" (.object proto)
  defineMethod ctor "escape" "RegExp.escape" 1
  defineGetter ctor (.ofWellKnown .species) "[Symbol.species]" "get RegExp[@@species]"
  defineBuiltinProperty proto "constructor" (.object ctor)
  for (name, length, _) in prototypeMethods do defineMethod proto name ("RegExp.prototype." ++ name) length
  defineGetter proto (.ofString "flags") "flags" "get RegExp.prototype.flags"
  defineGetter proto (.ofString "source") "source" "get RegExp.prototype.source"
  for (name, _) in flagGetters do defineGetter proto (.ofString name) name ("get RegExp.prototype." ++ name)
  for (sym, name, length, _) in symbolMethods do
    defineOwnBuiltin proto (.ofWellKnown sym) (.data (← makeSymbolMethod name sym length) true false true)
  Object.declareGlobal global "RegExp" (.object ctor)

end JS.Builtins.RegExp
