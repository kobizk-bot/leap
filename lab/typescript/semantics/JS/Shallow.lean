import JS.Shallow.Model
import JS.Shallow.Rep
import JS.Shallow.Pure
import JS.Shallow.Heap
import JS.Shallow.Sim
import JS.Shallow.Expr
import JS.Shallow.Stmt
import JS.Shallow.Loop
import JS.Shallow.Call
import JS.Shallow.Math
import JS.Shallow.Swap
import JS.Shallow.Effects
import JS.Shallow.Alloc
import JS.Shallow.Str
import JS.Shallow.Destructure
import JS.Shallow.ForOf
import JS.Shallow.Pair
import JS.Shallow.ForOfPairs
import JS.Shallow.Hoare
import JS.Shallow.Class
import JS.Shallow.PairField
import JS.Shallow.ReadOnly
import JS.Shallow.Ctor
import JS.Shallow.CtorLink
import JS.Shallow.CtorInit
import JS.Shallow.InstVar
import JS.Shallow.InstParam
import JS.Shallow.Callback
import JS.Shallow.Closure
import JS.Shallow.Nested
import JS.Shallow.Construct
import JS.Shallow.Throw
import JS.Shallow.Map
import JS.Shallow.Contract
import JS.Shallow.Random

import JS.Shallow.NamedArrow
import JS.Shallow.StringMethods
import JS.Shallow.UnaryNumbers

/-!
# Shallow models over explicit state

A shallow model of a function is a Lean function over an explicit state `σ`, a structure with a
field per variable, in the monad `SM σ ρ` (`JS.Shallow.Model`), whose outcomes are the
completions of statements and `stuck` where the model leaves the modelled fragment. Loops are
recursive functions over the whole state that are stuck when an iteration does not decrease a
measure.

The link to the deep semantics is a fixed representation relation, `RepL Δ L Es scs s st`
(`JS.Shallow.Rep`): the scopes `scs` of slots describe the environment records of the chain `Es`,
each live variable's binding encodes its shallow value (`SVal`: a number, integer, Boolean, string,
array of these, record or array of records), objects live at distinct locations `L x` unless
neither is written, and the deep state keeps every cell of the caller's state except the objects
the call owns. The judgments `SimPure` (expressions without effects, through the pure evaluator
`evalP`), `SimObj` (expressions that allocate objects), `SimE` (expressions that call functions),
`SimEff` (expression statements), `Sim` and `Sims` (statements and lists) state that from a
represented state the deep evaluation completes as the shallow outcome says, in a represented
state. There is one lemma per construct: `JS.Shallow.Expr`, `JS.Shallow.Math`, `JS.Shallow.Str`,
`JS.Shallow.Alloc`, `JS.Shallow.Stmt`, `JS.Shallow.Loop`, `JS.Shallow.ForOf`, `JS.Shallow.Pair`,
`JS.Shallow.ForOfPairs`, `JS.Shallow.Swap`, `JS.Shallow.Destructure` and `JS.Shallow.Effects`. `link_call` and `link_run` (`JS.Shallow.Call`)
turn a simulation of a function body into a statement about calls of the function's closure:
`CallPost` gives the returned value and the final contents of the arrays the call writes.
`JS.Shallow.Hoare` gives the rules for loop invariants over the models. `JS.Shallow.Callback`
specifies function values by `Callback` hypotheses and links the methods of arrays that call them
to their built-ins; `JS.Shallow.Closure` creates and calls arrow functions and gives the judgments
of expressions with function values. `JS.Shallow.Class`, `JS.Shallow.Inst` and `JS.Shallow.PairField`
link the methods of classes over their instances (`link_method`), `JS.Shallow.CtorLink` and
`JS.Shallow.CtorInit` their constructors, with field initializers (`construct_inits`,
`construct_default`), and `JS.Shallow.InstVar` the variables holding instances
(`sim_declNew`).

`parse/verify.ts` generates, per function, the state, the model, a proof term of the body's
`Sims` judgment from these lemmas, the model as a function of the arguments, its link theorem,
and the obligations of its contract.
-/
