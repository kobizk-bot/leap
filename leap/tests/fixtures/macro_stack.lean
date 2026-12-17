/-! `pp.macroStack`: an error thrown under macro expansions shows the innermost expansion's result and each
expanded syntax, innermost first, including the macros the binary operator elaborator expands in its leaves; an error
outside macros shows none. -/

set_option pp.macroStack true

/--
error: Unknown identifier `y`
with resulting expansion
  binrel% GT.gt✝ y 0
while expanding
  y > 0
while expanding
  (y > 0)
while expanding
  if h : (y > 0) then 1 else 0
-/
#guard_msgs in
def f2 :=
  if h:(y > 0) then 1 else 0

macro "foo!" x:term:max : term => `($x + zz)
macro "bla!" x:term:max : term => `(fun (x : Nat) => if foo! ($x + x) < 1 then true else false)

/--
error: Unknown identifier `zz✝`
with resulting expansion
  binop% HAdd.hAdd✝ (x + x✝) zz✝
while expanding
  (x + x✝) + zz✝
while expanding
  foo!(x + x✝)
while expanding
  foo!(x + x✝) < 1
while expanding
  if foo!(x + x✝) < 1 then true✝ else false✝
while expanding
  bla! x
-/
#guard_msgs in
def f (x : Nat) :=
  bla! x

/-- error: Unknown identifier `yy` -/
#guard_msgs in
#check yy
