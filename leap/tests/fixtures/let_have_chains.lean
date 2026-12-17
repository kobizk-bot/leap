/-! Consecutive `let` and `have` declarations whose syntax a macro made elaborate as one chain (binders.rs, `elab_let`):
their bodies, binder kinds, anonymous and inaccessible names, local functions and dependent types are stock's, and so
are the term where a chain stops (a pattern `have`, a configured `let`) and goes on, and a value whose type a later
declaration of the chain fixes. Chains written in the source, which the info trees see declaration by declaration,
elaborate one at a time and are here for comparison. -/

macro "chain%" n:term : term => `(
  let a := $n + 1
  have b : Nat := a * 2
  let _ := b
  have := a + b
  let f (x : Nat) (y : Nat := 1) : Nat := x + y + this
  have g : Nat → Nat := fun x => f x
  g (f b a))

macro "chainDependent%" n:term : term => `(
  let m := $n
  have h : m < $n + 1 := Nat.lt_succ_self $n
  let i : Fin ($n + 1) := ⟨m, h⟩
  have j := i
  j)

macro "chainStops%" p:term : term => `(
  let a := ($p).1
  have ⟨b, c⟩ := $p
  let d := a + b
  let e := d + c
  let (eq := he) k := e
  have _h : k = e := he
  k)

macro "chainProof%" n:term : term => `(
  let a := $n
  have c := a + 1
  let b := a
  have hb : b = $n := rfl
  hb ▸ Nat.add_zero b)

def chainMacro (n : Nat) : Nat := chain% n

def chainDependentMacro (n : Nat) : Fin (n + 1) := chainDependent% n

def chainStopsMacro (p : Nat × Nat) : Nat := chainStops% p

def chainUnderBindersMacro : List Nat → List Nat := List.map fun x => chain% (x + 1)

theorem chainProofMacro (n : Nat) : n + 0 = n := chainProof% n

instance chainInstanceMacro : Inhabited (Nat × Nat) := ⟨(chain% 1, chain% 2)⟩

def chainSource (n : Nat) : Nat :=
  let a := n + 1
  have b : Nat := a * 2
  let _ := b
  have := a + b
  let f (x : Nat) (y : Nat := 1) : Nat := x + y + this
  f b a

macro "chainPostponed%" : term => `(
  let p := ⟨1, 2⟩
  have q : Nat × Nat := p
  let r := q.1
  r)

macro "chainPostponedBinder%" : term => `(
  let a := 1
  let f (x : _) := ⟨x, x⟩
  have g : Nat → Nat × Nat := f
  let b := (g a).2
  b)

def chainPostponedMacro : Nat := chainPostponed%

def chainPostponedBinderMacro : Nat := chainPostponedBinder%
