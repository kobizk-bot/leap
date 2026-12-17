import Lean

/-! Code whose compilation follows the hashes of the compiler's free variables: join points whose context the compiler
extends by several variables (`extendJoinPointContext`), and Lean's own `Simp.preDefault`/`postDefault`, whose closed
terms the compiler shares between the two. -/

@[noinline] def mixWith (a b : Nat) : Nat := a * 31 + b

def joinContext (xs : List Nat) (a b c d e : Nat) : Nat :=
  let p := mixWith a b
  let q := mixWith b c
  let r := mixWith c d
  let s := mixWith d e
  let t := mixWith e a
  let k := match xs with
    | [] => p + s
    | [x] => mixWith x q
    | x :: y :: _ => mixWith (mixWith x y) (r + t)
  mixWith k (p + q + r + s + t)

def nestedJoinContext (xs ys : List Nat) (a b c d : Nat) : Nat :=
  let p := mixWith a b
  let q := mixWith b c
  let r := mixWith c d
  let s := mixWith d a
  let k := match xs with
    | [] => p
    | x :: _ =>
      let j := match ys with
        | [] => mixWith x q
        | y :: _ => mixWith y (r + s)
      mixWith j (p + q + r + s)
  mixWith k (p + q + r + s)

open Lean Meta Simp in
def preDefaultCopy (s : SimprocsArray) : Simproc :=
  rewritePre >>
  simpMatch >>
  userPreSimprocs s >>
  simpUsingDecide

open Lean Meta Simp in
def postDefaultCopy (s : SimprocsArray) : Simproc :=
  rewritePost >>
  userPostSimprocs s >>
  simpGround >>
  simpArith >>
  simpUsingDecide
