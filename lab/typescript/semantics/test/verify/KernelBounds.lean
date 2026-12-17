import JS.Shallow

/-!
The kernel checks `simp`'s proofs about model steps whose bounds compare a key built from a
natural number with a literal. `simp` leaves defeq steps such as `Option.bind (some x) f = f x` to
the kernel, which unfolds the model's `read` or `fillA` beside them and decides their bound; with
`Int.decLt` it would compute `Nat.sub (n + 1) 4294967295`, a recursion on the literal, where the
models' instance `decLtLit` compares `n` with the literal's natural number.
-/

open JS JS.Shallow

-- A read at the key `↑v`, folded on one side and under `Option.bind` on the other.
example (a : Array Number) (v : Nat) (P : Option (Option Number) → Prop) (h : P (read a v)) :
    P (Option.bind (some (v : Int)) (fun x => read a x)) := h

-- An array of a length `↑n`, likewise.
example (n : Nat) (P : Option (Array Number) → Prop) (h : P (fillA (n : Int) (Number.ofInt (-1)))) :
    P (Option.bind (some (n : Int)) (fun x => fillA x (Number.ofInt (-1)))) := h

structure Q where
  keys : Array Number

structure St where
  this : Q
  ak : Int
  bk : Int

/-- The swap of two entries of a field, as a class method's model states it. -/
def swapBody : SM St Unit Unit :=
  SM.seq
    (SM.step fun (s : St) => (((some s.bk).bind fun x => read s.this.keys x).bind id).bind fun x =>
      (((some s.ak).bind fun y => read s.this.keys y).bind id).bind fun y =>
        (upd s.this.keys s.ak x).bind fun k => (upd k s.bk y).map fun k' => { s with this := { s.this with keys := k' } })
    SM.skip

-- `simp` evaluates the swap at keys `↑a` and `↑b`; it rewrites the bounds' instances to the
-- instance of `Int`'s `<`, which is `decLtLit`.
example (q : Q) (a b : Nat) (ha : a < q.keys.size) (hb : b < q.keys.size) (hn : q.keys.size ≤ 4294967295) :
    ∃ s', swapBody ⟨q, a, b⟩ = .ok () s' := by
  have : (a : Int) < 4294967295 := by omega
  have : (b : Int) < 4294967295 := by omega
  simp [swapBody, SM.seq, SM.bind, SM.step, SM.skip, Shallow.read, idx, upd, *]
