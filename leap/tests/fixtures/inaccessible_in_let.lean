module

public meta import Qq

public meta section

open Lean Qq

/-! A pattern variable a match leaves inaccessible occurs in a later field's type inside a `let` (a `Q(…)` type binds
its antiquotation with one): the alternative's types are the pattern's with the annotations erased everywhere, so the
two occurrences of `$(qList l₀)` below are one term, as Qq needs to unquote them as one. -/

def qList {u : Level} {R : Q(Type u)} (l : List Q($R)) : Q(List $R) :=
  l.foldr (fun a acc => q($a :: $acc)) q([])

def sameList {u : Level} {R : Q(Type u)} (l : List Q($R)) : Σ l' : List Q($R), Q($(qList l') = $(qList l)) :=
  ⟨l, q(rfl)⟩

def chainLists (r : Σ u : Level, Σ R : Q(Type u), Σ l : List Q($R), Σ x : Q(List $R), Q($x = $(qList l))) :
    Expr :=
  let ⟨_, _, l₀, _, pf₀⟩ := r
  let ⟨_, pf⟩ := sameList l₀
  q(Eq.trans $pf₀ (Eq.symm $pf))
