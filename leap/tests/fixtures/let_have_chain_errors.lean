/-! Errors and postponement in `let`/`have` chains a macro makes, which elaborate in one pass (binders.rs, `elab_let`):
the module fails with stock's messages (let_have_chain_errors.messages, stock Lean's with `printMessageEndPos`), each at
its macro's call. An error in a value, a type or a binder, or in the chain's body, leaves the rest of the chain to
elaborate; a type that is no type (`ensureType`'s error, outside the term's elaboration) makes the rest of its chain
`sorry`; a value whose type a later declaration fixes resumes once it does. -/

macro "valueError%" n:term : term => `(
  let a := $n + 1
  have b : Nat := a + "x"
  let c := b + a
  have d := c * 2
  d)
def valueError (n : Nat) : Nat := valueError% n

macro "typeError%" n:term : term => `(
  let a := $n + 1
  let c : Nat Nat := a
  have d := c
  d)
def typeError (n : Nat) : Nat := typeError% n

macro "unknownIdent%" n:term : term => `(
  let a := $n
  have b := a + missingName
  let c := b
  c)
def unknownIdent (n : Nat) : Nat := unknownIdent% n

macro "binderError%" n:term : term => `(
  let a := $n
  let f (x : NoSuchType) : Nat := a
  have g := f
  a)
def binderError (n : Nat) : Nat := binderError% n

macro "bodyError%" n:term : term => `(
  let a := $n
  have b := a
  let c := b
  c + "y")
def bodyError (n : Nat) : Nat := bodyError% n

macro "postponed%" : term => `(
  let p := ⟨1, 2⟩
  have q : Nat × Nat := p
  let r := q.1
  r)
def postponed : Nat := postponed%

macro "postponedBinder%" : term => `(
  let a := 1
  let f (x : _) := ⟨x, x⟩
  have g : Nat → Nat × Nat := f
  let b := (g a).2
  b)
def postponedBinder : Nat := postponedBinder%

macro "neverKnown%" : term => `(
  let a := 1
  let p := ⟨a, a⟩
  have b := a
  b)
def neverKnown : Nat := neverKnown%

macro "mismatchBody%" : term => `(
  let a := 1
  have b := a
  let c := b
  c)
def mismatchBody : String := mismatchBody%

macro "sorryChain%" : term => `(
  let a : Nat := sorry
  have b := a + 1
  let c := b
  c)
def sorryChain : Nat := sorryChain%

def implicitExpected : ∀ {α : Type}, α → α := by
  exact (
    let k := 0
    have _h : k = k := rfl
    fun x => x)

macro "notAType%" n:term : term => `(
  let a := $n
  have b := a + 1
  let c : 1 := 2
  have d := c
  b)
def notAType (n : Nat) : Nat := notAType% n

macro "binderNotAType%" n:term : term => `(
  let a := $n
  let f (x : 2) : Nat := a
  have g := a
  g)
def binderNotAType (n : Nat) : Nat := binderNotAType% n

macro "levelError%" : term => `(
  let a := 1
  have T : Type := Type
  let b := a
  b)
def levelError : Nat := levelError%

macro "ascribedNotAType%" n:term : term => `(
  let a := $n
  have b := a + 1
  let c : (1 : Nat) := 2
  have d := c
  b)
def ascribedNotAType (n : Nat) : Nat := ascribedNotAType% n

macro "ascribedBinder%" n:term : term => `(
  let a := $n
  let f (x : (2 : Nat)) : Nat := a
  have g := a
  g)
def ascribedBinder (n : Nat) : Nat := ascribedBinder% n
