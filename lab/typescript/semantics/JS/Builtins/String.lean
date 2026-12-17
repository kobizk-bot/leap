import JS.Builtins.Global
import JS.Builtins.Iterator

namespace JS.Builtins.String
open JSString (ofString)

/-- RequireObjectCoercible then ToString (§7.2.1, §7.1.17). -/
def receiver (call : CallFn) (this : Value) : M JSString := do
  if this == .undefined || this == .null then throwError .type "Nullish String receiver"
  toJSString call this

/-- thisStringValue (§22.1.3). -/
def thisStringValue (this : Value) : M JSString := do
  match this with
  | .string s => return s
  | .object l =>
    match (← getObj l).kind with
    | .stringWrapper s => return s
    | _ => throwError .type "String method called on incompatible receiver"
  | _ => throwError .type "String method called on incompatible receiver"

/-- A finite integer's mathematical value. -/
def integer (n : JS.Number) : Int :=
  (n.toRat?.map (fun q => q.num / Int.ofNat q.den)).getD 0

/-- Clamp an integer or infinity to an interval. -/
def clamp (n : JS.Number) (lo hi : Int) : Int :=
  if !n.isFinite then (if n.isNegative then lo else hi)
  else max lo (min hi (integer n))

/-- RelativeIndex for slice (§22.1.3.22). -/
def relative (n : JS.Number) (len : Nat) : Nat :=
  if n.isNegative && !n.isZero then (max 0 (Int.ofNat len + clamp n (-(Int.ofNat len)) 0)).toNat
  else (clamp n 0 len).toNat

def matchesAt (s needle : JSString) (i : Nat) : Bool :=
  i + needle.length ≤ s.length && (s.units.drop i).take needle.length == needle.units

/-- String (§22.1.1.1) called as a function. -/
def stringCall (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  if args.isEmpty then return .string (ofString "")
  if let .symbol sym := arg args 0 then return .string (← symbolDescriptiveString sym)
  return .string (← toJSString call (arg args 0))

/-- String (§22.1.1.1) as a constructor, with StringCreate (§10.4.3.4). -/
def stringConstruct (call : CallFn) (args : List Value) (ctor : Loc) : M Value := do
  let s ← if args.isEmpty then pure (ofString "") else toJSString call (arg args 0)
  let proto ← getPrototypeFromConstructor call ctor (← intrinsics).stringPrototype
  return .object (← allocObj { kind := .stringWrapper s, proto := some proto })

/-- String.fromCharCode and String.fromCodePoint (§22.1.2.1–2). -/
def fromCodes (points : Bool) (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let mut units : List UInt16 := []
  for v in args do
    let n ← toNumber call v
    if points then
      unless n.isFinite && JS.Number.equal n n.trunc &&
          JS.Number.lessThan n (.ofNat 0) != some true &&
          JS.Number.lessThan (.ofNat 1114111) n != some true do
        throwError .range "Invalid code point"
      let cp := (integer n).toNat
      if cp ≤ 65535 then units := units ++ [UInt16.ofNat cp]
      else units := units ++ [UInt16.ofNat (55296 + (cp - 65536) / 1024),
        UInt16.ofNat (56320 + (cp - 65536) % 1024)]
    else units := units ++ [UInt16.ofNat (n.toUint32Nat % 65536)]
  return .string ⟨units⟩

/-- charAt, charCodeAt, codePointAt and at (§22.1.3.1–4). -/
def character (name : _root_.String) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let s ← receiver call this
  let n := (← toNumber call (arg args 0)).toIntegerOrInfinity
  let mut i := clamp n (-(Int.ofNat s.length) - 1) (Int.ofNat s.length)
  if name = "at" && i < 0 then i := s.length + i
  if i < 0 || i ≥ Int.ofNat s.length then
    return if name = "charAt" then .string (ofString "")
      else if name = "charCodeAt" then .number .nan else .undefined
  let c := (s.units[i.toNat]!).toNat
  if name = "charAt" || name = "at" then return .string ⟨[UInt16.ofNat c]⟩
  if name = "codePointAt" && c ≥ 55296 && c ≤ 56319 then
    if let some next := s.units[i.toNat + 1]? then
      if next.toNat ≥ 56320 && next.toNat ≤ 57343 then
        return .number (.ofNat (65536 + (c - 55296) * 1024 + next.toNat - 56320))
  return .number (.ofNat c)

/-- Search UTF-16 code units at or beyond a clamped position, or backwards from it. -/
def findPosition (backward : Bool) (s needle : JSString) (pos : Nat) : Option Nat := Id.run do
  let mut found : Option Nat := none
  for i in [0:s.length + 1] do
    if (if backward then i ≤ pos else i ≥ pos) && matchesAt s needle i then
      found := some i
      if !backward then break
  return found

/-- The primitive result of a string search at a clamped position. -/
def searchResult (name : _root_.String) (s needle : JSString) (pos : Nat) : Value :=
  if name = "startsWith" then .bool (matchesAt s needle pos)
  else if name = "endsWith" then .bool (needle.length ≤ pos && matchesAt s needle (pos - needle.length))
  else
    let found := findPosition (name = "lastIndexOf") s needle pos
    if name = "includes" then .bool found.isSome
    else .number (match found with | some i => .ofNat i | none => .ofInt (-1))

/-- indexOf, lastIndexOf, includes, startsWith and endsWith (§22.1.3.7–9, §22.1.3.11, §22.1.3.24). -/
def search (name : _root_.String) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let s ← receiver call this
  if ["includes", "startsWith", "endsWith"].contains name then
    if ← RegExp.isRegExp call (arg args 0) then
      throwError .type "First argument must not be a regular expression"
  let needle ← toJSString call (arg args 0)
  let raw ← toNumber call (arg args 1)
  let n := if name = "lastIndexOf" && raw.isNaN then JS.Number.posInf
    else if name = "endsWith" && arg args 1 == .undefined then JS.Number.ofNat s.length
    else raw.toIntegerOrInfinity
  let pos := (clamp n 0 s.length).toNat
  return searchResult name s needle pos

/-- slice and substring (§22.1.3.22, §22.1.3.25). -/
def stringSection (slice : Bool) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let s ← receiver call this
  let a := (← toNumber call (arg args 0)).toIntegerOrInfinity
  let b ← if arg args 1 == .undefined then pure (JS.Number.ofNat s.length)
    else pure (← toNumber call (arg args 1)).toIntegerOrInfinity
  let start := if slice then relative a s.length else (clamp a 0 s.length).toNat
  let stop := if slice then relative b s.length else (clamp b 0 s.length).toNat
  let lo := if slice then start else min start stop
  let hi := max start stop
  return .string ⟨(s.units.drop lo).take (hi - lo)⟩

/-- TrimString (§22.1.3.32.1) with the ECMA whitespace set. -/
def trim (start finish : Bool) (call : CallFn) (this : Value) (_args : List Value) : M Value := do
  let s ← receiver call this
  let s := if start then s.trimStart else s
  return .string (if finish then s.trimEnd else s)

/-- StringPaddingBuiltinsImpl and StringPad (§22.1.3.17.1–2), including conversion order and empty filler. -/
def pad (start : Bool) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let s ← receiver call this
  let n := (← toNumber call (arg args 0)).toIntegerOrInfinity
  let len := (clamp n 0 9007199254740991).toNat
  if len ≤ s.length then return .string s
  let filler ← if arg args 1 == .undefined then pure (ofString " ") else toJSString call (arg args 1)
  if filler.length = 0 then return .string s
  let count := len - s.length
  if len > 1000000 then throw .outOfFuel
  let padding : JSString := ⟨((List.replicate (count / filler.length + 1) filler.units).flatten).take count⟩
  return .string (if start then padding ++ s else s ++ padding)

/-- repeat (§22.1.3.18). Resource exhaustion is not a JavaScript result. -/
def stringRepeat (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let s ← receiver call this
  let n := (← toNumber call (arg args 0)).toIntegerOrInfinity
  if (n.isNegative && !n.isZero) || !n.isFinite then throwError .range "Invalid count value"
  if s.length = 0 then return .string s
  let count := (integer n).toNat
  if count * s.length > 1000000 then throw .outOfFuel
  return .string ⟨(List.replicate count s.units).flatten⟩

/-- split (§22.1.3.23). -/
def split (call : CallFn) (this : Value) (args : List Value) : M Value := do
  if this == .undefined || this == .null then throwError .type "Nullish String receiver"
  unless arg args 0 matches .undefined | .null do
    let splitter ← getMethod call (arg args 0) (.ofWellKnown .split)
    unless splitter matches .undefined do return ← call splitter (arg args 0) [this, arg args 1]
  let s ← toJSString call this
  let limit ← if arg args 1 == .undefined then pure 4294967295
    else pure (← toNumber call (arg args 1)).toUint32Nat
  let sep ← toJSString call (arg args 0)
  let mut result : List Value := []
  if limit = 0 then return .object (← allocArray [])
  if arg args 0 == .undefined then return .object (← allocArray [.string s])
  if sep.length = 0 then
    result := (s.units.take limit).map (fun c => .string ⟨[c]⟩)
  else
    let mut start := 0
    for i in [0:s.length + 1] do
      if i ≥ start && matchesAt s sep i then
        result := result ++ [.string ⟨(s.units.drop start).take (i - start)⟩]
        if result.length = limit then return .object (← allocArray result)
        start := i + sep.length
    result := result ++ [.string ⟨s.units.drop start⟩]
  return .object (← allocArray result)

/-- StringIndexOf (§6.1.4.1). -/
def stringIndexOf (s search : JSString) (fromIndex : Nat) : Option Nat :=
  if search.length = 0 && fromIndex ≤ s.length then some fromIndex
  else (List.range (s.length + 1 - fromIndex)).map (· + fromIndex) |>.find? (matchesAt s search ·)

/-- The method of a well-known symbol of a value that is neither undefined nor null, if it has
one (steps 2 of match, matchAll, replace, replaceAll, search and split, §22.1.3). -/
def symbolMethod (call : CallFn) (v : Value) (sym : WellKnownSymbol) : M (Option Value) := do
  if v matches .undefined | .null then return none
  let m ← getMethod call v (.ofWellKnown sym)
  pure (if m matches .undefined then none else some m)

/-- match and search (§22.1.3.13, §22.1.3.21): the regular expression's @@match or @@search
method, or that of a new RegExp. -/
def matchOrSearch (sym : WellKnownSymbol) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  if this == .undefined || this == .null then throwError .type "Nullish String receiver"
  if let some m ← symbolMethod call (arg args 0) sym then return ← call m (arg args 0) [this]
  let s ← toJSString call this
  let rx ← RegExp.regExpCreate call (arg args 0) .undefined
  callValue call (← getV call rx (.ofWellKnown sym)) rx [.string s]

/-- Steps 2.a to 2.b of matchAll and replaceAll (§22.1.3.14, §22.1.3.20): a regular expression
argument must have the `g` flag. -/
def requireGlobal (call : CallFn) (v : Value) : M Unit := do
  unless v matches .undefined | .null do
    if ← RegExp.isRegExp call v then
      let .object l := v | pure ()
      let flags ← getProp call l (.ofString "flags")
      if flags matches .undefined | .null then throwError .type "RegExp flags are undefined or null"
      unless RegExp.hasFlag (← toJSString call flags) 'g' do
        throwError .type "A RegExp argument must have the g flag"

/-- matchAll (§22.1.3.14). -/
def matchAll (call : CallFn) (this : Value) (args : List Value) : M Value := do
  if this == .undefined || this == .null then throwError .type "Nullish String receiver"
  requireGlobal call (arg args 0)
  if let some m ← symbolMethod call (arg args 0) .matchAll then return ← call m (arg args 0) [this]
  let s ← toJSString call this
  let rx ← RegExp.regExpCreate call (arg args 0) (.string (ofString "g"))
  callValue call (← getV call rx (.ofWellKnown .matchAll)) rx [.string s]

/-- replace and replaceAll (§22.1.3.19, §22.1.3.20) of a string pattern, at its first or every
occurrence. -/
def replace (all : Bool) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  if this == .undefined || this == .null then throwError .type "Nullish String receiver"
  let searchValue := arg args 0
  let replaceValue := arg args 1
  if all then requireGlobal call searchValue
  if let some r ← symbolMethod call searchValue .replace then
    return ← call r searchValue [this, replaceValue]
  let string ← toJSString call this
  let searchString ← toJSString call searchValue
  let functionalReplace ← isCallable replaceValue
  let template ← if functionalReplace then pure (ofString "") else toJSString call replaceValue
  let searchLength := searchString.length
  let advanceBy := max 1 searchLength
  let mut positions : Array Nat := #[]
  let mut position := stringIndexOf string searchString 0
  for _ in [0:string.length + 2] do
    let some p := position | break
    positions := positions.push p
    position := if all then stringIndexOf string searchString (p + advanceBy) else none
  let mut endOfLastMatch := 0
  let mut result := ofString ""
  for p in positions do
    let preserved := string.substring endOfLastMatch p
    let replacement ← if functionalReplace then
        toJSString call (← call replaceValue .undefined [.string searchString, .number (.ofNat p), .string string])
      else RegExp.getSubstitution call searchString string p [] .undefined template
    result := result ++ preserved ++ replacement
    endOfLastMatch := p + searchLength
  if positions.isEmpty then return .string string
  pure (.string (result ++ string.substring endOfLastMatch string.length))

/-- concat (§22.1.3.5) converts arguments left to right. -/
def concat (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let mut s ← receiver call this
  for v in args do s := s ++ (← toJSString call v)
  return .string s

/-- toUpperCase/toLowerCase (§22.1.3.30, §22.1.3.28), exactly on ASCII code units. -/
def changeCase (upper : Bool) (call : CallFn) (this : Value) (_args : List Value) : M Value := do
  let s ← receiver call this
  unless s.units.all (fun c => c.toNat < 128) do unsupported "full Unicode case mapping"
  return .string ⟨s.units.map fun c =>
    let n := c.toNat
    UInt16.ofNat (if upper && 97 ≤ n && n ≤ 122 then n - 32
      else if !upper && 65 ≤ n && n ≤ 90 then n + 32 else n)⟩

/-- Locale-sensitive operations (§22.1.3.12, §22.1.3.26–27) require locale behavior outside the subset. -/
def localeOperation (compare : Bool) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let _ ← receiver call this
  if compare then
    let _ ← toJSString call (arg args 0)
    pure ()
  unsupported "locale-sensitive String operation"

def methods : List (_root_.String × Nat × (CallFn → Value → List Value → M Value)) :=
  [("charAt",1,character "charAt"), ("charCodeAt",1,character "charCodeAt"),
   ("codePointAt",1,character "codePointAt"), ("at",1,character "at"),
   ("indexOf",1,search "indexOf"), ("lastIndexOf",1,search "lastIndexOf"),
   ("includes",1,search "includes"), ("startsWith",1,search "startsWith"),
   ("endsWith",1,search "endsWith"), ("slice",2,stringSection true), ("substring",2,stringSection false),
   ("trim",0,trim true true), ("trimStart",0,trim true false), ("trimEnd",0,trim false true),
   ("padStart",1,pad true), ("padEnd",1,pad false), ("repeat",1,stringRepeat), ("split",2,split),
   ("concat",1,concat), ("toUpperCase",0,changeCase true), ("toLowerCase",0,changeCase false),
   ("match",1,matchOrSearch .match), ("matchAll",1,matchAll), ("replace",2,replace false),
   ("replaceAll",2,replace true), ("search",1,matchOrSearch .search),
   ("localeCompare",1,localeOperation true),
   ("toLocaleUpperCase",0,localeOperation false), ("toLocaleLowerCase",0,localeOperation false),
   ("toString",0,fun _ this _ => return .string (← thisStringValue this)),
   ("valueOf",0,fun _ this _ => return .string (← thisStringValue this))]

/-- String.prototype[@@iterator] (§22.1.3.36). -/
def iterator (call : CallFn) (this : Value) (_ : List Value) : M Value := do
  let s ← receiver call this
  Iterator.createIteratorFromClosure .stringIterator (← intrinsics).stringIteratorPrototype
    (.string s 0)

def builtins : List Builtin :=
  [{ name := "String", call := fun _ => stringCall, construct := some fun _ => stringConstruct },
   { name := "String.fromCharCode", call := fun _ => fromCodes false },
   { name := "String.fromCodePoint", call := fun _ => fromCodes true }] ++
  methods.map (fun (name, _, f) => { name := "String.prototype." ++ name, call := fun _ => f }) ++
  [{ name := "String.prototype[@@iterator]", call := fun _ => iterator }]

/-- String constructor, static methods and prototype methods (§22.1). -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).stringPrototype
  let ctor ← makeConstructor "String" "String" 1 proto
  Global.bindGlobal global "String" (.object ctor)
  defineMethod ctor "fromCharCode" "String.fromCharCode" 1
  defineMethod ctor "fromCodePoint" "String.fromCodePoint" 1
  for (name, length, _) in methods do defineMethod proto name ("String.prototype." ++ name) length
  defineOwnBuiltin proto (.ofWellKnown .iterator)
    (.data (← makeSymbolMethod "String.prototype[@@iterator]" .iterator 0) true false true)
end JS.Builtins.String
