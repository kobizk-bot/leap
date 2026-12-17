import JS.RegExp.Properties

/-!
# Pattern semantics

The pattern semantics of §22.2.2: CompilePattern turns a parsed pattern into an abstract closure
over an input, a List of characters, and an index into it, by matchers and continuations.

A MatchState's captures are indexed by group number; index 0 is unused. Each RepeatMatcher of a
quantifier unfolds at most `min + InputLength + 2` times along a match: after its minimum, an
iteration that does not move the end index in its direction fails (the empty check), and the end
index moves monotonically in the direction of the quantified atom. The matchers carry that bound
as fuel, and `exhausted` would report running out of it.
-/

namespace JS.RegExp

structure MatchState where
  input : Array Nat
  endIndex : Nat
  captures : Array (Option (Nat × Nat))
  deriving Inhabited

/-- A MatchResult: a MatchState or failure, or `exhausted` for a RepeatMatcher beyond its
bound. -/
inductive MatchResult where
  | success (y : MatchState)
  | failure
  | exhausted
  deriving Inhabited

abbrev MatcherContinuation := MatchState → MatchResult

abbrev Matcher := MatchState → MatcherContinuation → MatchResult

/-- EmptyMatcher (§22.2.2.3.2). -/
def emptyMatcher : Matcher := fun x c => c x

/-- MatchTwoAlternatives (§22.2.2.3.3). -/
def matchTwoAlternatives (m1 m2 : Matcher) : Matcher := fun x c =>
  match m1 x c with
  | .failure => m2 x c
  | r => r

/-- MatchSequence (§22.2.2.3.4). -/
def matchSequence (m1 m2 : Matcher) (forward : Bool) : Matcher :=
  if forward then fun x c => m1 x fun y => m2 y c
  else fun x c => m2 x fun y => m1 y c

/-- RepeatMatcher (§22.2.2.3.1), with the fuel of its bound. -/
def repeatMatcher (m : Matcher) (greedy : Bool) (parenIndex parenCount : Nat)
    (c : MatcherContinuation) : Nat → Nat → Option Nat → MatchState → MatchResult
  | 0, _, _, _ => .exhausted
  | fuel + 1, min, max, x =>
    if max == some 0 then c x else
    let d : MatcherContinuation := fun y =>
      if min == 0 && y.endIndex == x.endIndex then .failure
      else repeatMatcher m greedy parenIndex parenCount c fuel (min - 1) (max.map (· - 1)) y
    let cap := (List.range parenCount).foldl (fun cap k => cap.set! (parenIndex + 1 + k) none) x.captures
    let xr := { x with captures := cap }
    if min != 0 then m xr d
    else if !greedy then
      match c x with
      | .failure => m xr d
      | z => z
    else
      match m xr d with
      | .failure => c x
      | z => z

/-- CharacterSetMatcher (§22.2.2.7.1), with the membership test of its CharSet. -/
def characterSetMatcher (rer : Rer) (contains : Nat → Bool) (invert forward : Bool) : Matcher :=
  fun x c =>
    let e := x.endIndex
    let index? := if forward then (if e < x.input.size then some e else none)
      else (if e == 0 then none else some (e - 1))
    match index? with
    | none => .failure
    | some index =>
      let found := contains (canonicalize rer x.input[index]!)
      if found == invert then .failure
      else c { x with endIndex := if forward then e + 1 else e - 1 }

/-- The CharacterSetMatcher of a set of single characters. -/
def charSetMatcher (rer : Rer) (a : Intervals) (invert forward : Bool) : Matcher :=
  let contains := match a with
    | [(ch, ch')] => if ch == ch' then fun cc => canonicalize rer ch == cc else canonicalMembership rer a
    | _ => canonicalMembership rer a
  characterSetMatcher rer contains invert forward

/-- BackreferenceMatcher (§22.2.2.7.2) of the groups `ns`, of which at most one participates. -/
def backreferenceMatcher (rer : Rer) (ns : List Nat) (forward : Bool) : Matcher := fun x c =>
  match ns.findSome? fun n => x.captures[n]?.join with
  | none => c x
  | some (rs, re) =>
    let len := re - rs
    let e := x.endIndex
    let f? := if forward then (if e + len ≤ x.input.size then some (e + len) else none)
      else (if len ≤ e then some (e - len) else none)
    match f? with
    | none => .failure
    | some f =>
      let g := min e f
      if (List.range len).any fun i =>
          canonicalize rer x.input[rs + i]! != canonicalize rer x.input[g + i]! then .failure
      else c { x with endIndex := f }

/-- A CharSet of the `v` flag: single characters, and the strings of other lengths. -/
structure ClassValue where
  chars : Intervals
  strings : List (List Nat)

namespace ClassValue

def ofChars (chars : Intervals) : ClassValue := ⟨chars, []⟩

/-- The set of the strings, those of one character among the characters. -/
def ofStrings (ss : List (List Nat)) : ClassValue :=
  ⟨Intervals.ofList (ss.filterMap fun s => match s with | [c] => some c | _ => none),
   (ss.filter (·.length != 1)).eraseDups⟩

def union (a b : ClassValue) : ClassValue :=
  ⟨Intervals.union a.chars b.chars, (a.strings ++ b.strings).eraseDups⟩

def inter (a b : ClassValue) : ClassValue :=
  ⟨Intervals.inter a.chars b.chars, a.strings.filter b.strings.contains⟩

def diff (a b : ClassValue) : ClassValue :=
  ⟨Intervals.diff a.chars b.chars, a.strings.filter (!b.strings.contains ·)⟩

end ClassValue

/-- CompileToCharSet (§22.2.2.9) of a CharacterClassEscape. -/
def classEscapeSet (rer : Rer) : ClassEscape → Intervals
  | .digit => digits
  | .notDigit => characterComplement rer digits
  | .space => whiteSpaceOrLineTerminator
  | .notSpace => characterComplement rer whiteSpaceOrLineTerminator
  | .word => maybeSimpleCaseFolding rer (wordCharacters rer)
  | .notWord => characterComplement rer (maybeSimpleCaseFolding rer (wordCharacters rer))
  | .property p false => maybeSimpleCaseFolding rer p.set
  | .property p true => characterComplement rer (maybeSimpleCaseFolding rer p.set)

/-- CompileToCharSet of a ClassAtom. -/
def classAtomSet (rer : Rer) : ClassAtom → Intervals
  | .char c => Intervals.single c
  | .escape e => classEscapeSet rer e

/-- CompileToCharSet of the ClassContents of a class without the `v` flag; a range has
CharacterRangeOrUnion (B.1.2.8.1), which is CharacterRange (§22.2.2.9.1) for single characters. -/
def classRangesSet (rer : Rer) (ranges : List ClassRange) : Intervals :=
  Intervals.normalize (ranges.flatMap fun
    | .atom a => classAtomSet rer a
    | .range (.char a) (.char b) => [(a, b)]
    | .range a b => classAtomSet rer a ++ classAtomSet rer b ++ Intervals.single '-'.toNat)

/-- CompileToCharSet of a ClassSetExpression and its operands (§22.2.2.9), with
MaybeSimpleCaseFolding. -/
def classSetValue (rer : Rer) : ClassSet → ClassValue
  | .char c => .ofChars (maybeSimpleCaseFolding rer (Intervals.single c))
  | .range lo hi => .ofChars (maybeSimpleCaseFolding rer [(lo, hi)])
  | .escape e => .ofChars (classEscapeSet rer e)
  | .strings ss =>
    .ofStrings (if rer.unicodeSets && rer.ignoreCase then ss.map (·.map scf) else ss)
  | .nested negated contents =>
    let v := classSetValue rer contents
    if negated then .ofChars (characterComplement rer v.chars) else v
  | .union xs => xs.attach.foldl (fun acc ⟨x, _⟩ => acc.union (classSetValue rer x)) (.ofChars [])
  | .intersection xs => match xs.attach with
    | ⟨x, _⟩ :: rest => rest.foldl (fun acc ⟨y, _⟩ => acc.inter (classSetValue rer y)) (classSetValue rer x)
    | [] => .ofChars []
  | .subtraction xs => match xs.attach with
    | ⟨x, _⟩ :: rest => rest.foldl (fun acc ⟨y, _⟩ => acc.diff (classSetValue rer y)) (classSetValue rer x)
    | [] => .ofChars []

/-- The matcher of a class with the `v` flag (CompileAtom, §22.2.2.7): its strings longest first,
each as the sequence of its characters, then its single characters, then the empty string if it
has it. -/
def classValueMatcher (rer : Rer) (cv : ClassValue) (forward : Bool) : Matcher :=
  if cv.strings.isEmpty then charSetMatcher rer cv.chars false forward else
  let long := (cv.strings.filter (·.length > 1)).mergeSort fun s t => s.length ≥ t.length
  let stringMatcher (s : List Nat) : Matcher :=
    match s.reverse with
    | last :: init => init.foldl (fun m2 c1 =>
        matchSequence (charSetMatcher rer (Intervals.single c1) false forward) m2 forward)
        (charSetMatcher rer (Intervals.single last) false forward)
    | [] => emptyMatcher
  let matchers := long.map stringMatcher ++ [charSetMatcher rer cv.chars false forward] ++
    (if cv.strings.contains [] then [emptyMatcher] else [])
  match matchers.reverse with
  | last :: init => init.foldl (fun m2 m1 => matchTwoAlternatives m1 m2) last
  | [] => emptyMatcher

/-- UpdateModifiers (§22.2.2.7.4). -/
def Rer.update (rer : Rer) (add remove : Modifiers) : Rer :=
  { rer with
    ignoreCase := (rer.ignoreCase || add.ignoreCase) && !remove.ignoreCase
    multiline := (rer.multiline || add.multiline) && !remove.multiline
    dotAll := (rer.dotAll || add.dotAll) && !remove.dotAll }

mutual

/-- CompileSubpattern (§22.2.2.3), CompileAssertion (§22.2.2.4), CompileQuantifier and CompileAtom
(§22.2.2.5–7), in a direction (forward or backward); `names` are the GroupNames of the pattern's
groups, which `\k<name>` refers to. -/
def compileNode (rer : Rer) (names : List (Option JSString)) (forward : Bool) : Node → Matcher
  | .disjunction alternatives => compileAlternatives rer names forward alternatives
  | .alternative terms => compileTerms rer names forward terms
  | .lineStart => fun x c =>
    let e := x.endIndex
    if e == 0 || (rer.multiline && isLineTerminator x.input[e - 1]!) then c x else .failure
  | .lineEnd => fun x c =>
    let e := x.endIndex
    if e == x.input.size || (rer.multiline && isLineTerminator x.input[e]!) then c x else .failure
  | .wordBoundary negated =>
    let words := (wordCharacters rer).toArray
    fun x c =>
      let e := x.endIndex
      let a := isWordChar words x.input (if e == 0 then none else some (e - 1))
      let b := isWordChar words x.input (some e)
      if (a != b) != negated then c x else .failure
  | .lookaround ahead negated body =>
    let m := compileNode rer names ahead body
    if negated then fun x c =>
      match m x .success with
      | .failure => c x
      | .success _ => .failure
      | .exhausted => .exhausted
    else fun x c =>
      match m x .success with
      | .success y => c { x with captures := y.captures }
      | r => r
  | .quantified atom min max greedy parenIndex parenCount =>
    let m := compileNode rer names forward atom
    fun x c => repeatMatcher m greedy parenIndex parenCount c (min + x.input.size + 2) min max x
  | .char ch => charSetMatcher rer (Intervals.single ch) false forward
  | .dot =>
    let a := allCharacters rer
    charSetMatcher rer (if rer.dotAll then a else Intervals.diff a lineTerminators) false forward
  | .classRanges negated ranges => charSetMatcher rer (classRangesSet rer ranges) negated forward
  | .classSet negated contents =>
    let v := classSetValue rer contents
    if negated then charSetMatcher rer (characterComplement rer v.chars) false forward
    else classValueMatcher rer v forward
  | .classEscape e => charSetMatcher rer (classEscapeSet rer e) false forward
  | .backreference n => backreferenceMatcher rer [n] forward
  | .namedReference name =>
    backreferenceMatcher rer (names.zipIdx.filterMap fun (n, i) =>
      if n == some name then some (i + 1) else none) forward
  | .group none body => compileNode rer names forward body
  | .group (some index) body =>
    let m := compileNode rer names forward body
    fun x c => m x fun y =>
      let r := if forward then (x.endIndex, y.endIndex) else (y.endIndex, x.endIndex)
      c { y with captures := y.captures.set! index (some r) }
  | .modified add remove body => compileNode (rer.update add remove) names forward body

/-- A Disjunction: MatchTwoAlternatives of its first alternative and the rest. -/
def compileAlternatives (rer : Rer) (names : List (Option JSString)) (forward : Bool) :
    List Node → Matcher
  | [] => emptyMatcher
  | [a] => compileNode rer names forward a
  | a :: rest => matchTwoAlternatives (compileNode rer names forward a)
      (compileAlternatives rer names forward rest)

/-- An Alternative: MatchSequence of its terms. -/
def compileTerms (rer : Rer) (names : List (Option JSString)) (forward : Bool) :
    List Node → Matcher
  | [] => emptyMatcher
  | t :: rest => matchSequence (compileNode rer names forward t)
      (compileTerms rer names forward rest) forward

end

/-- CompilePattern (§22.2.2.2): the abstract closure that matches an input from an index. -/
def compilePattern (p : Pattern) (rer : Rer) : Array Nat → Nat → MatchResult :=
  let m := compileNode rer p.groupNames true p.body
  fun input index =>
    m { input, endIndex := index, captures := Array.replicate (p.groupCount + 1) none } .success

end JS.RegExp
