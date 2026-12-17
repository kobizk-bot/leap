import JS.RegExp.Properties

/-!
# Parsing patterns

ParsePattern (§22.2.3.4) with the early errors of §22.2.1.1, by recursive descent over the
pattern's characters: Pattern[UnicodeMode, UnicodeSetsMode, NamedCaptureGroups] (§22.2.1), and,
without either Unicode flag, the grammar of Annex B (B.1.2), which a host such as a web browser
or Node uses: a pattern without a GroupName is parsed with ~NamedCaptureGroups, one with a
GroupName with +NamedCaptureGroups (B.1.2.9). The binary properties of strings, which `\p{…}`
can name with the `v` flag, are not modelled: a pattern that names one parses, with its early
errors, and then aborts.
-/

namespace JS.RegExp

/-- Why a pattern does not parse: a SyntaxError, or a construct the semantics does not model. -/
inductive ParseError where
  | syntax (message : String)
  | unsupported (what : String)

structure ParseConfig where
  input : Array Nat
  /-- UnicodeMode -/
  u : Bool
  /-- UnicodeSetsMode -/
  v : Bool
  /-- NamedCaptureGroups -/
  n : Bool
  /-- CountLeftCapturingParensWithin of the pattern, as a scan of the source finds it; Annex B
  reads it to tell a DecimalEscape from a legacy octal or identity escape. -/
  groupTotal : Nat

structure ParseState where
  pos : Nat := 0
  /-- The GroupName of each capturing group so far, with the alternatives of the disjunctions it
  is in, outermost first, as (disjunction, alternative). -/
  groups : Array (Option JSString × List (Nat × Nat)) := #[]
  disjunctions : Nat := 0
  path : List (Nat × Nat) := []
  maxBackreference : Nat := 0
  references : List JSString := []
  /-- Whether the pattern names a property of strings. -/
  stringProperties : Bool := false

abbrev Parser := ReaderT ParseConfig (StateT ParseState (Except ParseError))

/-- MayContainStrings (§22.2.1.8). -/
def ClassSet.mayContainStrings : ClassSet → Bool
  | .char _ | .range .. => false
  | .escape e => e.hasStrings
  | .strings ss => ss.any (·.length != 1)
  | .nested negated c => !negated && c.mayContainStrings
  | .union xs => xs.attach.any fun ⟨x, _⟩ => x.mayContainStrings
  | .intersection xs => xs.attach.all fun ⟨x, _⟩ => x.mayContainStrings
  | .subtraction xs => match xs with
    | x :: _ => x.mayContainStrings
    | [] => false

namespace Parser

def fail (message : String) : Parser α := throw (.syntax message)

def peekAt (k : Nat) : Parser (Option Nat) := do
  pure (← read).input[(← get).pos + k]?

def peek : Parser (Option Nat) := peekAt 0

def advance (k : Nat := 1) : Parser Unit := modify fun s => { s with pos := s.pos + k }

def isChar (c : Option Nat) (x : Char) : Bool := c == some x.toNat

/-- Consumes `k` characters and returns the value. -/
def skip (k : Nat) (x : α) : Parser α := do
  advance k
  pure x

def eat (x : Char) : Parser Bool := do
  if isChar (← peek) x then skip 1 true else pure false

def expect (x : Char) (message : String) : Parser Unit := do
  unless ← eat x do fail message

def isSyntaxCharacter (c : Nat) : Bool := "^$\\.*+?()[]{}|".toList.any (·.toNat == c)

def isDecimalDigit (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x39

def isOctalDigit (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x37

def isAsciiLetter (c : Nat) : Bool := (0x41 ≤ c && c ≤ 0x5A) || (0x61 ≤ c && c ≤ 0x7A)

def hexValue (c : Nat) : Option Nat :=
  if isDecimalDigit c then some (c - 0x30)
  else if 0x41 ≤ c && c ≤ 0x46 then some (c - 0x41 + 10)
  else if 0x61 ≤ c && c ≤ 0x66 then some (c - 0x61 + 10)
  else none

/-- Exactly `k` hexadecimal digits, consumed only when all are present. -/
def hexDigits (k : Nat) : Parser (Option Nat) := do
  let mut value := 0
  for i in [0:k] do
    match (← peekAt i).bind hexValue with
    | some d => value := value * 16 + d
    | none => return none
  advance k
  pure (some value)

/-- DecimalDigits, at least one. -/
def decimalDigits : Parser (Option Nat) := do
  let mut value : Option Nat := none
  repeat
    match ← peek with
    | some c =>
      if isDecimalDigit c then
        value := some ((value.getD 0) * 10 + (c - 0x30))
        advance
      else break
    | none => break
  pure value

/-- A braced QuantifierPrefix `{n}`, `{n,}` or `{n,m}` at `{`, consumed only when it is one. -/
def bracedQuantifier : Parser (Option (Nat × Option Nat)) := do
  let start := (← get).pos
  let restore : Parser (Option (Nat × Option Nat)) := do
    modify fun s => { s with pos := start }
    pure none
  advance
  let some min ← decimalDigits | restore
  if ← eat '}' then return some (min, some min)
  unless ← eat ',' do return ← restore
  if ← eat '}' then return some (min, none)
  let some max ← decimalDigits | restore
  unless ← eat '}' do return ← restore
  pure (some (min, some max))

def isLeadSurrogate (c : Nat) : Bool := 0xD800 ≤ c && c ≤ 0xDBFF
def isTrailSurrogate (c : Nat) : Bool := 0xDC00 ≤ c && c ≤ 0xDFFF

/-- RegExpUnicodeEscapeSequence[+UnicodeMode] after `\u`: `{CodePoint}`, a surrogate pair of
escapes, or four hexadecimal digits. -/
def unicodeEscapeU : Parser (Option Nat) := do
  if ← eat '{' then
    let mut value : Option Nat := none
    repeat
      match (← peek).bind hexValue with
      | some d =>
        value := some ((value.getD 0) * 16 + d)
        advance
      | none => break
    let some cp := value | return none
    unless ← eat '}' do return none
    if cp > 0x10FFFF then fail "Invalid Unicode escape"
    return some cp
  let some lead ← hexDigits 4 | return none
  if isLeadSurrogate lead && isChar (← peekAt 0) '\\' && isChar (← peekAt 1) 'u' then
    let start := (← get).pos
    advance 2
    if let some trail ← hexDigits 4 then
      if isTrailSurrogate trail then
        return some (0x10000 + (lead - 0xD800) * 0x400 + (trail - 0xDC00))
    modify fun s => { s with pos := start }
  pure (some lead)

/-- RegExpIdentifierName (§22.2.1) between `<` and `>`, and its CapturingGroupName as a String. -/
def groupName : Parser JSString := do
  expect '<' "Invalid capture group name"
  let mut points : Array Nat := #[]
  repeat
    let some c ← peek | fail "Invalid capture group name"
    if c == '>'.toNat then
      advance
      break
    advance
    let cp ← if c == '\\'.toNat then do
        unless ← eat 'u' do fail "Invalid Unicode escape in capture group name"
        let some cp ← unicodeEscapeU | fail "Invalid Unicode escape in capture group name"
        pure cp
      else if !(← read).u && isLeadSurrogate c then do
        match ← peek with
        | some t =>
          if isTrailSurrogate t then skip 1 (0x10000 + (c - 0xD800) * 0x400 + (t - 0xDC00)) else pure c
        | none => pure c
      else pure c
    let ok := if points.isEmpty then intervalsContain idStart cp || cp == '$'.toNat || cp == '_'.toNat
      else intervalsContain idContinue cp || cp == '$'.toNat || cp == 0x200C || cp == 0x200D
    unless ok do fail "Invalid capture group name"
    points := points.push cp
  if points.isEmpty then fail "Invalid capture group name"
  pure ⟨points.toList.flatMap fun cp =>
    if cp < 0x10000 then [UInt16.ofNat cp]
    else [UInt16.ofNat (0xD800 + (cp - 0x10000) / 0x400), UInt16.ofNat (0xDC00 + (cp - 0x10000) % 0x400)]⟩

/-- LegacyOctalEscapeSequence (B.1.2) at its first octal digit. -/
def legacyOctal : Parser Nat := do
  let some d0 ← peek | fail "Invalid escape"
  advance
  let mut value := d0 - 0x30
  let limit := if value ≤ 3 then 2 else 1
  for _ in [0:limit] do
    match ← peek with
    | some d =>
      if isOctalDigit d then
        value := value * 8 + (d - 0x30)
        advance
      else break
    | none => break
  pure value

/-- A CharacterEscape (§22.2.1, B.1.2) after `\`, other than `\c`, `\0` and the legacy octal
escapes, which the callers handle; `inClass` admits the IdentityEscape `\-` of a ClassEscape. -/
def characterEscape (inClass : Bool) : Parser Nat := do
  let cfg ← read
  let some c ← peek | fail "\\ at end of pattern"
  advance
  if c == 'f'.toNat then return 0x0C
  if c == 'n'.toNat then return 0x0A
  if c == 'r'.toNat then return 0x0D
  if c == 't'.toNat then return 0x09
  if c == 'v'.toNat then return 0x0B
  if c == 'x'.toNat then
    if let some x ← hexDigits 2 then return x
    if cfg.u then fail "Invalid escape"
    return c
  if c == 'u'.toNat then
    if cfg.u then
      let some cp ← unicodeEscapeU | fail "Invalid Unicode escape"
      return cp
    if let some x ← hexDigits 4 then return x
    return c
  if cfg.u then
    if isSyntaxCharacter c || c == '/'.toNat || (inClass && c == '-'.toNat) then return c
    fail "Invalid escape"
  if cfg.n && c == 'k'.toNat then fail "Invalid named reference"
  pure c

/-- The ClassEscape of a CharacterClassEscape letter, other than `p` and `P`. -/
def classEscapeOf (c : Nat) : Option ClassEscape :=
  if c == 'd'.toNat then some .digit else if c == 'D'.toNat then some .notDigit
  else if c == 's'.toNat then some .space else if c == 'S'.toNat then some .notSpace
  else if c == 'w'.toNat then some .word else if c == 'W'.toNat then some .notWord
  else none

/-- `\p{…}` or `\P{…}` at `p` or `P` (§22.2.1): a UnicodePropertyValueExpression, with its early
errors (§22.2.1.1). -/
def propertyEscape : Parser ClassEscape := do
  let negated := isChar (← peek) 'P'
  advance
  unless ← eat '{' do fail "Invalid property name"
  let mut text : Array Nat := #[]
  repeat
    let some c ← peek | fail "Invalid property name"
    advance
    if c == '}'.toNat then break
    unless isAsciiLetter c || isDecimalDigit c || c == '_'.toNat || c == '='.toNat do
      fail "Invalid property name"
    text := text.push c
  let str := String.ofList (text.toList.map Char.ofNat)
  let property := match str.splitOn "=" with
    | [name, value] => namedProperty name value
    | [lone] => loneProperty lone
    | _ => none
  match property with
  | some p => pure (.property p negated)
  | none =>
    unless (← read).v && !negated && stringPropertyNames.contains str do fail "Invalid property name"
    modify fun s => { s with stringProperties := true }
    pure (.property (.strings str) false)

/-- A ClassAtom (§22.2.1, B.1.2) of a class without the `v` flag. -/
def classAtom : Parser ClassAtom := do
  let cfg ← read
  let some c ← peek | fail "Unterminated character class"
  advance
  unless c == '\\'.toNat do return .char c
  let some e ← peek | fail "\\ at end of pattern"
  if e == 'b'.toNat then return ← skip 1 (.char 0x08)
  if let some k := classEscapeOf e then return ← skip 1 (.escape k)
  if (e == 'p'.toNat || e == 'P'.toNat) && cfg.u then return .escape (← propertyEscape)
  if e == 'c'.toNat then
    match ← peekAt 1 with
    | some l =>
      if isAsciiLetter l || (!cfg.u && (isDecimalDigit l || l == '_'.toNat)) then
        return ← skip 2 (.char (l % 32))
    | none => pure ()
    if cfg.u then fail "Invalid class escape"
    return .char '\\'.toNat
  if isDecimalDigit e then
    if e == '0'.toNat && !((← peekAt 1).any isDecimalDigit) then return ← skip 1 (.char 0)
    if cfg.u then fail "Invalid class escape"
    if isOctalDigit e then return .char (← legacyOctal)
    return ← skip 1 (.char e)
  pure (.char (← characterEscape true))

/-- The ClassContents of a class without the `v` flag, after `[` or `[^`, through `]`. -/
def classRanges : Parser (List ClassRange) := do
  let mut items : Array ClassRange := #[]
  repeat
    let some c ← peek | fail "Unterminated character class"
    if c == ']'.toNat then
      advance
      break
    let a ← classAtom
    if isChar (← peek) '-' && !isChar (← peekAt 1) ']' && (← peekAt 1).isSome then
      advance
      let b ← classAtom
      match a, b with
      | .char x, .char y => if x > y then fail "Range out of order in character class"
      | _, _ => if (← read).u then fail "Invalid character class"
      items := items.push (.range a b)
    else items := items.push (.atom a)
  pure items.toList

def isClassSetSyntaxCharacter (c : Nat) : Bool := "()[]{}/-\\|".toList.any (·.toNat == c)

def isClassSetReservedPunctuator (c : Nat) : Bool := "&-!#%,:;<=>@`~".toList.any (·.toNat == c)

def isClassSetReservedDoublePunctuatorCharacter (c : Nat) : Bool :=
  "&!#$%*+,.:;<=>?@^`~".toList.any (·.toNat == c)

/-- A ClassSetCharacter (§22.2.1). -/
def classSetCharacter : Parser Nat := do
  let some c ← peek | fail "Unterminated character class"
  if c == '\\'.toNat then
    advance
    let some e ← peek | fail "\\ at end of pattern"
    if e == 'b'.toNat then return ← skip 1 (0x08)
    if isClassSetReservedPunctuator e then return ← skip 1 (e)
    if e == 'c'.toNat then
      match ← peekAt 1 with
      | some l => if isAsciiLetter l then return ← skip 2 (l % 32)
      | none => pure ()
      fail "Invalid class escape"
    if e == '0'.toNat then
      if (← peekAt 1).any isDecimalDigit then fail "Invalid class escape"
      return ← skip 1 (0)
    if isDecimalDigit e then fail "Invalid class escape"
    return ← characterEscape false
  if isClassSetSyntaxCharacter c then fail "Invalid set operation in character class"
  if isClassSetReservedDoublePunctuatorCharacter c && (← peekAt 1) == some c then
    fail "Invalid set operation in character class"
  advance
  pure c

mutual

/-- A ClassSetOperand, or, when `allowRange`, a ClassSetRange (§22.2.1). -/
partial def classSetOperand (allowRange : Bool) : Parser ClassSet := do
  let some c ← peek | fail "Unterminated character class"
  if c == '['.toNat then
    advance
    let negated ← eat '^'
    let contents ← classSetContents
    if negated && contents.mayContainStrings then fail "Negated character class may contain strings"
    return .nested negated contents
  if c == '\\'.toNat then
    let e ← peekAt 1
    if isChar e 'q' && isChar (← peekAt 2) '{' then
      advance 3
      let mut strings : Array (List Nat) := #[]
      let mut current : Array Nat := #[]
      repeat
        let some d ← peek | fail "Unterminated class string disjunction"
        if d == '}'.toNat then
          advance
          strings := strings.push current.toList
          break
        if d == '|'.toNat then
          advance
          strings := strings.push current.toList
          current := #[]
        else current := current.push (← classSetCharacter)
      return .strings strings.toList
    if let some k := e.bind classEscapeOf then return ← skip 2 (.escape k)
    if isChar e 'p' || isChar e 'P' then
      advance
      return .escape (← propertyEscape)
  let lo ← classSetCharacter
  if allowRange && isChar (← peek) '-' && !isChar (← peekAt 1) '-' then
    advance
    let hi ← classSetCharacter
    if lo > hi then fail "Range out of order in character class"
    return .range lo hi
  pure (.char lo)

/-- The ClassContents of a class with the `v` flag, a ClassSetExpression or empty, after `[` or
`[^`, through `]`. -/
partial def classSetContents : Parser ClassSet := do
  if ← eat ']' then return .union []
  let first ← classSetOperand true
  let isOperator (x : Char) : Parser Bool := do
    pure (isChar (← peek) x && isChar (← peekAt 1) x)
  for (op, mk) in [('&', ClassSet.intersection), ('-', ClassSet.subtraction)] do
    if ← isOperator op then
      if first matches .range .. then fail "Invalid set operation in character class"
      let mut operands := #[first]
      repeat
        if ← eat ']' then break
        unless ← isOperator op do fail "Invalid set operation in character class"
        advance 2
        if op == '&' && isChar (← peek) '&' then fail "Invalid set operation in character class"
        operands := operands.push (← classSetOperand false)
      return mk operands.toList
  let mut operands := #[first]
  repeat
    if ← eat ']' then break
    if (← isOperator '&') || (← isOperator '-') then fail "Invalid set operation in character class"
    operands := operands.push (← classSetOperand true)
  pure (.union operands.toList)

end

/-- A CharacterClass (§22.2.1) after `[`. -/
def characterClass : Parser Node := do
  let negated ← eat '^'
  if (← read).v then
    let contents ← classSetContents
    if negated && contents.mayContainStrings then fail "Negated character class may contain strings"
    return .classSet negated contents
  pure (.classRanges negated (← classRanges))

/-- An AtomEscape (§22.2.1, B.1.2) after `\`. -/
def atomEscape : Parser Node := do
  let cfg ← read
  let some e ← peek | fail "\\ at end of pattern"
  if let some k := classEscapeOf e then return ← skip 1 (.classEscape k)
  if (e == 'p'.toNat || e == 'P'.toNat) && cfg.u then return .classEscape (← propertyEscape)
  if e == 'k'.toNat && cfg.n then
    advance
    let name ← groupName
    modify fun s => { s with references := name :: s.references }
    return .namedReference name
  if isDecimalDigit e && e != '0'.toNat then
    let start := (← get).pos
    let some n ← decimalDigits | fail "Invalid escape"
    if cfg.u || n ≤ cfg.groupTotal then
      modify fun s => { s with maxBackreference := max s.maxBackreference n }
      return .backreference n
    modify fun s => { s with pos := start }
    if isOctalDigit e then return .char (← legacyOctal)
    return ← skip 1 (.char e)
  if e == '0'.toNat then
    if (← peekAt 1).any isDecimalDigit then
      if cfg.u then fail "Invalid decimal escape"
      return .char (← legacyOctal)
    return ← skip 1 (.char 0)
  if e == 'c'.toNat then
    match ← peekAt 1 with
    | some l => if isAsciiLetter l then return ← skip 2 (.char (l % 32))
    | none => pure ()
    if cfg.u then fail "Invalid unicode escape"
    return .char '\\'.toNat
  pure (.char (← characterEscape false))

/-- RegularExpressionModifiers (§22.2.1) up to `:` or `-`, with the early error for a repeated
modifier across both lists. -/
def modifiers (seen : List Nat) : Parser (Modifiers × List Nat) := do
  let mut m : Modifiers := {}
  let mut seen := seen
  repeat
    let some c ← peek | fail "Invalid group"
    if c == ':'.toNat || c == '-'.toNat then break
    if seen.contains c then fail "Repeated flag in modifiers"
    if c == 'i'.toNat then m := { m with ignoreCase := true }
    else if c == 'm'.toNat then m := { m with multiline := true }
    else if c == 's'.toNat then m := { m with dotAll := true }
    else fail "Invalid group"
    seen := c :: seen
    advance
  pure (m, seen)

mutual

/-- A Disjunction (§22.2.1), up to `)` or the end. -/
partial def disjunction : Parser Node := do
  let id := (← get).disjunctions
  modify fun s => { s with disjunctions := id + 1 }
  let outer := (← get).path
  let mut alternatives : Array Node := #[]
  repeat
    modify fun s => { s with path := outer ++ [(id, alternatives.size)] }
    alternatives := alternatives.push (← alternative)
    unless ← eat '|' do break
  modify fun s => { s with path := outer }
  pure (if alternatives.size == 1 then alternatives[0]! else .disjunction alternatives.toList)

/-- An Alternative, up to `|`, `)` or the end. -/
partial def alternative : Parser Node := do
  let mut terms : Array Node := #[]
  repeat
    match ← peek with
    | none => break
    | some c =>
      if c == '|'.toNat || c == ')'.toNat then break
      terms := terms.push (← term)
  pure (.alternative terms.toList)

/-- A Term (§22.2.1, B.1.2). -/
partial def term : Parser Node := do
  let cfg ← read
  let some c ← peek | fail "Unexpected end of pattern"
  let parenIndex := (← get).groups.size
  if c == '^'.toNat then return ← skip 1 (.lineStart)
  if c == '$'.toNat then return ← skip 1 (.lineEnd)
  if c == '\\'.toNat && (isChar (← peekAt 1) 'b' || isChar (← peekAt 1) 'B') then
    let negated := isChar (← peekAt 1) 'B'
    advance 2
    return .wordBoundary negated
  if c == '('.toNat && isChar (← peekAt 1) '?' then
    let behind := isChar (← peekAt 2) '<'
    let k := if behind then 3 else 2
    let d ← peekAt k
    if isChar d '=' || isChar d '!' then
      advance (k + 1)
      let body ← disjunction
      expect ')' "Unterminated group"
      let node := Node.lookaround (!behind) (isChar d '!') body
      if behind || cfg.u then return node
      return ← quantifier node parenIndex
  let atom ← atomNode
  quantifier atom parenIndex

/-- A Quantifier (§22.2.1) after an atom, if there is one. -/
partial def quantifier (atom : Node) (parenIndex : Nat) : Parser Node := do
  let some c ← peek | return atom
  let range ← if c == '*'.toNat then skip 1 ((some (0, none)))
    else if c == '+'.toNat then skip 1 ((some (1, none)))
    else if c == '?'.toNat then skip 1 ((some (0, some 1)))
    else if c == '{'.toNat then do
      let q ← bracedQuantifier
      if q.isNone && (← read).u then fail "Incomplete quantifier"
      pure q
    else pure none
  let some (min, max) := range | return atom
  if let some max := max then
    if max < min then fail "numbers out of order in {} quantifier"
  let greedy := !(← eat '?')
  let parenCount := (← get).groups.size - parenIndex
  pure (.quantified atom min max greedy parenIndex parenCount)

/-- An Atom (§22.2.1) or ExtendedAtom (B.1.2). -/
partial def atomNode : Parser Node := do
  let cfg ← read
  let some c ← peek | fail "Unexpected end of pattern"
  if c == '*'.toNat || c == '+'.toNat || c == '?'.toNat then fail "Nothing to repeat"
  if c == '{'.toNat then
    if cfg.u then fail "Lone quantifier brackets"
    if (← bracedQuantifier).isSome then fail "Nothing to repeat"
    return ← skip 1 (.char c)
  if c == '}'.toNat || c == ']'.toNat then
    if cfg.u then fail "Lone quantifier brackets"
    return ← skip 1 (.char c)
  if c == '.'.toNat then return ← skip 1 (.dot)
  if c == '['.toNat then
    advance
    return ← characterClass
  if c == '\\'.toNat then
    advance
    return ← atomEscape
  if c == '('.toNat then
    advance
    if ← eat '?' then
      if ← eat ':' then
        let body ← disjunction
        expect ')' "Unterminated group"
        return .group none body
      if isChar (← peek) '<' then
        let name ← groupName
        return ← capturingGroup (some name)
      let (add, seen) ← modifiers []
      let mut remove : Modifiers := {}
      if ← eat '-' then
        let (r, _) ← modifiers seen
        remove := r
        if seen.isEmpty && !r.ignoreCase && !r.multiline && !r.dotAll then fail "Invalid group"
      expect ':' "Invalid group"
      let body ← disjunction
      expect ')' "Unterminated group"
      return .modified add remove body
    return ← capturingGroup none
  if c == ')'.toNat then fail "Unmatched ')'"
  advance
  pure (.char c)

/-- A capturing group after `(` or `(?<name>`. -/
partial def capturingGroup (name : Option JSString) : Parser Node := do
  let index := (← get).groups.size + 1
  modify fun s => { s with groups := s.groups.push (name, s.path) }
  let body ← disjunction
  expect ')' "Unterminated group"
  pure (.group (some index) body)

end

/-- MightBothParticipate (§22.2.1.4) of two groups, by the alternatives of the disjunctions they
are in: false exactly when some disjunction has them in different alternatives. -/
def mightBothParticipate : List (Nat × Nat) → List (Nat × Nat) → Bool
  | (d, a) :: xs, (e, b) :: ys => if d == e && a == b then mightBothParticipate xs ys else !(d == e)
  | _, _ => true

/-- The Pattern and the early errors that read all of it (§22.2.1.1). -/
def pattern : Parser Pattern := do
  let body ← disjunction
  if (← peek).isSome then fail "Unmatched ')'"
  let s ← get
  if s.maxBackreference > s.groups.size then fail "Invalid reference"
  let named := s.groups.toList.filterMap fun (name, path) => name.map (·, path)
  for r in s.references do
    unless named.any (·.1 == r) do fail "Invalid named capture referenced"
  for ((x, px), i) in named.zipIdx do
    for (y, py) in named.drop (i + 1) do
      if x == y && mightBothParticipate px py then fail "Duplicate capture group name"
  if s.stringProperties then throw (.unsupported "Unicode properties of strings")
  pure { body, groupNames := s.groups.toList.map (·.1) }

end Parser

/-- CountLeftCapturingParensWithin of a pattern, as a scan of its source finds it: the `(` not
followed by `?`, and the `(?<` not followed by `=` or `!`, outside character classes and escapes. -/
def scanGroups (input : Array Nat) : Nat := Id.run do
  let mut count := 0
  let mut inClass := false
  let mut i := 0
  for _ in [0:input.size] do
    if i ≥ input.size then break
    let c := input[i]!
    if c == '\\'.toNat then
      i := i + 2
      continue
    if inClass then
      if c == ']'.toNat then inClass := false
    else if c == '['.toNat then inClass := true
    else if c == '('.toNat then
      if input[i + 1]? != some '?'.toNat then count := count + 1
      else if input[i + 2]? == some '<'.toNat && input[i + 3]? != some '='.toNat &&
          input[i + 3]? != some '!'.toNat then
        count := count + 1
    i := i + 1
  return count

/-- The flags of a RegExp (§22.2.3.3, §13.2.7.2): its code units, which must be among
`dgimsuvy`, each at most once. -/
def parseFlags (f : JSString) : Option (List Char) := do
  let cs := f.units.map fun u => Char.ofNat u.toNat
  guard (cs.all ("dgimsuvy".toList.contains ·) && cs.eraseDups.length == cs.length)
  pure cs

/-- The characters of a pattern or input (§22.2.3.3, §22.2.7.2): its code points with either
Unicode flag, its code units otherwise. -/
def characters (s : JSString) (fullUnicode : Bool) : Array Nat :=
  if fullUnicode then (JSString.stringToCodePoints s).toArray else s.units.toArray.map (·.toNat)

/-- ParsePattern (§22.2.3.4, B.1.2.9) of a pattern's characters with the `u` and `v` flags. -/
def parsePattern (input : Array Nat) (u v : Bool) : Except ParseError Pattern := do
  if u && v then throw (.syntax "Invalid flags")
  let groupTotal := scanGroups input
  let run (n : Bool) := (Parser.pattern.run { input, u := u || v, v, n, groupTotal }).run' {}
  if u || v then return ← run true
  let p ← run false
  if p.groupNames.any Option.isSome then run true else pure p

/-- The early error of a RegularExpressionLiteral (§13.2.7.2, IsValidRegularExpressionLiteral):
the message of its SyntaxError, if it has one. A literal that uses an unmodelled construct has
none here; its evaluation aborts. -/
def literalSyntaxError (pattern flags : JSString) : Option String :=
  match parseFlags flags with
  | none => some "Invalid regular expression flags"
  | some fs =>
    let u := fs.contains 'u'
    let v := fs.contains 'v'
    match parsePattern (characters pattern (u || v)) u v with
    | .error (.syntax message) => some message
    | _ => none

end JS.RegExp
