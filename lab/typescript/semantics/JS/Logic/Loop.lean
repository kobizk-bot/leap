import JS.Logic.Assign

namespace JS.Logic

section
variable {s : State} {env : EnvLoc} {Q : StmtPost}

theorem evalLabeled_break {labels : List String} {label : Option String} (h : Q.brk label s) :
    Total (evalLabeled · env labels (.break label)) Q.post s :=
  Total.of_succ (Total.of_forall (fun _ => rfl) h)

theorem evalLabeled_continue {labels : List String} {label : Option String} (h : Q.cont label s) :
    Total (evalLabeled · env labels (.continue label)) Q.post s :=
  Total.of_succ (Total.of_forall (fun _ => rfl) h)

/-- Entry to a counter loop with no loop-local declarations. -/
theorem evalLabeled_for {labels : List String} {test update : Expr} {body : Stmt}
    (h : Total (forBody · env labels [] (some test) (some update) body) Q.post s) :
    Total (evalLabeled · env labels (.for none (some test) (some update) body)) Q.post s := by
  apply Total.of_succ
  change Total (evalFor · env labels [] (some test) (some update) body) Q.post s
  apply Total.of_succ
  exact h.congr fun _ => by simp [evalFor, perIterationEnv]

end
end JS.Logic

namespace JS.Logic

/-- Closing on abrupt completion preserves a computation whose postcondition excludes throws. -/
theorem Total.closeIfAbrupt {α : Type} {s : State} {Q : Post α} {r : IteratorRecord}
    {c : Nat → M α} (h : Total c Q s) (ht : ∀ v s', ¬ Q.throw v s') :
    Total (fun k => closeIfAbrupt (callFunction k) r (c k)) Q s := by
  obtain ⟨k₀, ⟨o, s'⟩, hc, hq⟩ := h.converges
  cases o with
  | error e => cases e <;> first | cases hq | exact (ht _ _ hq).elim
  | ok v =>
    exact ⟨(.ok v, s'), ⟨k₀, fun k hk => by simp [JS.closeIfAbrupt, run_tryCatch, hc k hk]⟩, hq⟩

/-- An iterator invariant is preserved by computations that keep all existing objects. -/
theorem Iterating.extend {s₀ s s' : State} {r : IteratorRecord} {l : Loc} {vals : List Value} {i : Nat}
    (h : Iterating s₀ s r l vals i) (hw : World s') (hk : Kept s s') :
    Iterating s₀ s' r l vals i := by
  obtain ⟨nf, fo, hn, ho, hf⟩ := h.next
  exact ⟨h.base, h.kept.trans hk, hw.cells, h.fresh,
    (hk.obj _ (lt_of_obj? h.iter)).trans h.iter, h.array.kept hk,
    ⟨nf, fo, hn, (hk.obj _ (lt_of_obj? ho)).trans ho, hf⟩, h.le⟩

end JS.Logic

namespace JS.Logic

/-- A for-of head assigning an enclosing binding gets its iterator through the protocol. -/
theorem evalLabeled_forOf_assign {s : State} {env : EnvLoc} {Q : StmtPost}
    {target : Pattern} {iterable : Expr} {body : Stmt}
    (h : Total (evalExpr · env iterable) ⟨fun v s1 =>
      Total (fun k => getIterator (callFunction k) v) ⟨fun r s2 =>
        Total (evalForOf · env [] none target r body) Q.post s2, Q.throw⟩ s1, Q.throw⟩ s) :
    Total (evalLabeled · env [] (.forOf none target iterable body)) Q.post s := by
  apply Total.of_succ
  change Total (fun k => evalExpr k env iterable >>= fun v =>
    getIterator (callFunction k) v >>= fun r => evalForOf k env [] none target r body) Q.post s
  apply Total.bind
  exact Total.mono h (fun _ _ h => Total.bind h) (fun _ _ h => h)

end JS.Logic
