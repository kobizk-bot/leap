import JS.Interp
import JS.Number.Nat
import Std.Do

/-!
# Weakest preconditions and convergence

The program logic over the interpreter's monad `M`. A postcondition has a part for normal results
and a part for JavaScript exceptions; running out of fuel and reaching unsupported behavior
satisfy no postcondition, so every specification excludes them.

- `wp c Q s`: Std.Do's weakest precondition of a computation `c : M α`, for a postcondition
  `Q`; `wp_iff` characterizes it by the outcome of running `c` from `s`.
- `Converges c s o`: a fuel-indexed computation `c : Nat → M α` has outcome and final state `o`
  with every fuel above some bound.
- `Total c Q s`: `c` converges from `s` to an outcome satisfying `Q`, the total-correctness
  judgement of the interpreter's evaluation functions.

The rules for `Total` compose the fuel bounds of the parts, so they need no fuel monotonicity of
the interpreter.
-/

namespace JS.Logic

open Std.Do

/-- The outcome and final state of running a computation. -/
def run (c : M α) (s : State) : Except Abort α × State := (c.run s).run

/-- A postcondition: for a normal result, and for a thrown JavaScript value; both see the final
state. -/
structure Post (α : Type) where
  ok : α → State → Prop
  throw : Value → State → Prop

/-- Whether an outcome satisfies a postcondition. -/
def Post.holds (Q : Post α) : Except Abort α × State → Prop
  | (.ok a, s) => Q.ok a s
  | (.error (.throw v), s) => Q.throw v s
  | (.error _, _) => False

/-- A postcondition as a Std.Do postcondition for `M`. -/
def Post.toPostCond (Q : Post α) : PostCond α (.except Abort (.arg State .pure)) :=
  (fun a s => ⟨Q.ok a s⟩,
   fun e s => ⟨match e with | .throw v => Q.throw v s | _ => False⟩, ⟨⟩)

/-- The weakest precondition of `c` for `Q`: Std.Do's predicate transformer of `M`. -/
def wp (c : M α) (Q : Post α) (s : State) : Prop := (wp⟦c⟧ Q.toPostCond s).down

theorem wp_iff {c : M α} {Q : Post α} {s : State} : wp c Q s ↔ Q.holds (run c s) := by
  simp only [wp, WP.wp, ExceptT.run, StateT.run, PredTrans.apply, Post.toPostCond,
    PredTrans.pushExcept, PredTrans.pushArg, run]
  rcases h : c s with ⟨r, s'⟩
  rcases r with e | a
  · cases e <;> simp [Id.run, pure, PredTrans.pure, Post.holds]
  · simp [Id.run, pure, PredTrans.pure, Post.holds]

/-! ## Running -/

section run

variable {α β : Type} {s : State}

@[simp] theorem run_pure (a : α) : run (pure a : M α) s = (.ok a, s) := rfl

@[simp] theorem run_throw (e : Abort) : run (throw e : M α) s = (.error e, s) := rfl

@[simp] theorem run_get : run (get : M State) s = (.ok s, s) := rfl

@[simp] theorem run_set (s' : State) : run (set s' : M PUnit) s = (.ok ⟨⟩, s') := rfl

@[simp] theorem run_modify (f : State → State) : run (modify f : M PUnit) s = (.ok ⟨⟩, f s) := rfl

theorem run_bind (c : M α) (d : α → M β) :
    run (c >>= d) s = match run c s with
      | (.ok a, s') => run (d a) s'
      | (.error e, s') => (.error e, s') := by
  simp only [run, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  rcases c s with ⟨r, s'⟩
  cases r <;> rfl

theorem run_bind_ok {c : M α} {d : α → M β} {a : α} {s' : State} (h : run c s = (.ok a, s')) :
    run (c >>= d) s = run (d a) s' := by
  rw [run_bind, h]

theorem run_bind_error {c : M α} {d : α → M β} {e : Abort} {s' : State}
    (h : run c s = (.error e, s')) : run (c >>= d) s = (.error e, s') := by
  rw [run_bind, h]

theorem run_map (f : α → β) (c : M α) :
    run (f <$> c) s = match run c s with
      | (.ok a, s') => (.ok (f a), s')
      | (.error e, s') => (.error e, s') := by
  rw [← bind_pure_comp, run_bind]
  rcases run c s with ⟨r, s'⟩
  cases r <;> rfl

theorem run_tryCatch (c : M α) (h : Abort → M α) :
    run (tryCatch c h) s = match run c s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => run (h e) s' := by
  simp only [run, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.run,
    ExceptT.mk, bind, StateT.bind]
  rcases c s with ⟨r, s'⟩
  cases r <;> rfl

end run

/-! ## Weakest preconditions -/

section wp

variable {α β : Type} {s : State} {Q : Post α}

theorem wp_pure {a : α} (h : Q.ok a s) : wp (pure a) Q s := wp_iff.2 h

theorem wp_throw {v : Value} (h : Q.throw v s) : wp (throw (.throw v)) Q s := wp_iff.2 h

theorem wp_bind {c : M β} {d : β → M α}
    (h : wp c ⟨fun b s' => wp (d b) Q s', Q.throw⟩ s) : wp (c >>= d) Q s := by
  rw [wp_iff] at h ⊢
  rw [run_bind]
  rcases hr : run c s with ⟨r, s'⟩
  rw [hr] at h
  rcases r with e | b
  · cases e <;> exact h
  · exact wp_iff.1 h

theorem wp_of_run {c : M α} {o : Except Abort α × State} (hr : run c s = o) (h : Q.holds o) :
    wp c Q s := wp_iff.2 (hr ▸ h)

theorem wp_mono {c : M α} {Q' : Post α} (h : wp c Q s)
    (hok : ∀ a s', Q.ok a s' → Q'.ok a s') (hth : ∀ v s', Q.throw v s' → Q'.throw v s') :
    wp c Q' s := by
  rw [wp_iff] at h ⊢
  rcases hr : run c s with ⟨r, s'⟩
  rw [hr] at h
  rcases r with e | a
  · cases e <;> first | exact hth _ _ h | exact h
  · exact hok _ _ h

end wp

/-! ## Convergence and total correctness -/

/-- A fuel-indexed computation converges from `s` to the outcome and final state `o`: with every
fuel above some bound it ends there. -/
def Converges (c : Nat → M α) (s : State) (o : Except Abort α × State) : Prop :=
  ∃ k₀, ∀ k, k₀ ≤ k → run (c k) s = o

/-- Total correctness for all sufficiently large fuel: `c` converges from `s` to a normal result or
a JavaScript exception that satisfies `Q`. -/
def Total (c : Nat → M α) (Q : Post α) (s : State) : Prop :=
  ∃ o, Converges c s o ∧ Q.holds o

/-- The postcondition for the first part of `c >>= d`, which continues with `d`. -/
def Post.bind (Q : Post α) (d : Nat → β → M α) : Post β :=
  ⟨fun b s' => Total (fun k => d k b) Q s', Q.throw⟩

section total

variable {α β : Type} {s : State} {Q : Post α}

theorem Converges.const {c : M α} {o} (h : run c s = o) : Converges (fun _ => c) s o :=
  ⟨0, fun _ _ => h⟩

theorem Converges.of_succ {c : Nat → M α} {o} (h : Converges (fun k => c (k + 1)) s o) :
    Converges c s o := by
  obtain ⟨k₀, hk⟩ := h
  refine ⟨k₀ + 1, fun k hk' => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact hk j (by omega)

theorem Converges.succ {c : Nat → M α} {o} (h : Converges c s o) :
    Converges (fun k => c (k + 1)) s o := by
  obtain ⟨k₀, hk⟩ := h
  exact ⟨k₀, fun k hk' => hk (k + 1) (by omega)⟩

theorem Converges.congr {c c' : Nat → M α} {o} (hc : ∀ k, c k = c' k) (h : Converges c s o) :
    Converges c' s o := by
  obtain ⟨k₀, hk⟩ := h
  exact ⟨k₀, fun k hk' => hc k ▸ hk k hk'⟩

theorem Converges.unique {c : Nat → M α} {o o'} (h : Converges c s o) (h' : Converges c s o') :
    o = o' := by
  obtain ⟨k₀, hk⟩ := h
  obtain ⟨k₁, hk'⟩ := h'
  rw [← hk (max k₀ k₁) (by omega), hk' (max k₀ k₁) (by omega)]

theorem Converges.bind_ok {c : Nat → M β} {d : Nat → β → M α} {b s' o}
    (hc : Converges c s (.ok b, s')) (hd : Converges (fun k => d k b) s' o) :
    Converges (fun k => c k >>= d k) s o := by
  obtain ⟨k₀, hk⟩ := hc
  obtain ⟨k₁, hk'⟩ := hd
  exact ⟨max k₀ k₁, fun k hk'' => by
    rw [run_bind_ok (hk k (by omega))]; exact hk' k (by omega)⟩

theorem Converges.bind_error {c : Nat → M β} {d : Nat → β → M α} {e s'}
    (hc : Converges c s (.error e, s')) :
    Converges (fun k => c k >>= d k) s (.error e, s') := by
  obtain ⟨k₀, hk⟩ := hc
  exact ⟨k₀, fun k hk' => run_bind_error (hk k hk')⟩

theorem Total.of_converges {c : Nat → M α} {o} (h : Converges c s o) (hq : Q.holds o) :
    Total c Q s := ⟨o, h, hq⟩

theorem Total.of_wp {c : M α} (h : wp c Q s) : Total (fun _ => c) Q s :=
  ⟨_, Converges.const rfl, wp_iff.1 h⟩

theorem Total.pure {a : α} (h : Q.ok a s) : Total (fun _ => (pure a : M α)) Q s :=
  Total.of_wp (wp_pure h)

theorem Total.of_succ {c : Nat → M α} (h : Total (fun k => c (k + 1)) Q s) : Total c Q s := by
  obtain ⟨o, hc, hq⟩ := h
  exact ⟨o, hc.of_succ, hq⟩

theorem Total.congr {c c' : Nat → M α} (hc : ∀ k, c k = c' k) (h : Total c Q s) :
    Total c' Q s := by
  obtain ⟨o, h, hq⟩ := h
  exact ⟨o, h.congr hc, hq⟩

theorem Total.mono {c : Nat → M α} {Q' : Post α} (h : Total c Q s)
    (hok : ∀ a s', Q.ok a s' → Q'.ok a s') (hth : ∀ v s', Q.throw v s' → Q'.throw v s') :
    Total c Q' s := by
  obtain ⟨⟨r, s'⟩, hc, hq⟩ := h
  refine ⟨_, hc, ?_⟩
  rcases r with e | a
  · cases e <;> first | exact hth _ _ hq | exact hq
  · exact hok _ _ hq

theorem Total.state_eq {c : Nat → M α} {s' : State} (h : Total c Q s) (e : s = s') :
    Total c Q s' := e ▸ h

theorem Total.bind {c : Nat → M β} {d : Nat → β → M α} (h : Total c (Q.bind d) s) :
    Total (fun k => c k >>= d k) Q s := by
  obtain ⟨⟨r, s'⟩, hc, hq⟩ := h
  rcases r with e | b
  · refine ⟨_, hc.bind_error, ?_⟩
    cases e <;> exact hq
  · obtain ⟨o, hd, hq'⟩ := hq
    exact ⟨o, hc.bind_ok hd, hq'⟩

theorem Total.bind' {c : Nat → M β} {d : β → M α} (h : Total c (Q.bind fun _ => d) s) :
    Total (fun k => c k >>= d) Q s := Total.bind h

theorem Total.converges {c : Nat → M α} (h : Total c Q s) :
    ∃ k₀ o, (∀ k, k₀ ≤ k → run (c k) s = o) ∧ Q.holds o := by
  obtain ⟨o, ⟨k₀, hk⟩, hq⟩ := h
  exact ⟨k₀, o, hk, hq⟩

end total

end JS.Logic
