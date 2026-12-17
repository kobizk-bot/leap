import JS.Verify

/-!
# Stack and array queue

`verify_ts` generates the models of `Stack` and `ArrayQueue`, their links to the reference
semantics, the constructors' with the field initializers `stack = []` and `queue = []` included,
and the obligations of their contracts: pushing appends to the stack within its limit, popping
removes and returns the last element, `top` returns it or `null`; enqueueing appends to the queue,
dequeueing removes and returns the first element, `peek` returns it or `null`. The automation
proves every obligation except `dequeue`'s postcondition, whose proof runs the model with the facts
of `shift` on a nonempty array. The links carry the contracts to the deep semantics: pushing `a`
and `b` onto a new stack and popping twice returns `b`, then `a` (`push_push_pop_pop`), and
enqueueing them into a new queue and dequeueing twice returns `a`, then `b`
(`enqueue_enqueue_dequeue_dequeue`).
-/

namespace TheAlgorithms

verify_ts "../thealgorithms/data_structures/stack.ts"

verify_ts "../thealgorithms/data_structures/array_queue.ts"

theorem «ArrayQueue.dequeue».ensures_1 := by
  intro r hr
  have h0 : 0 < this.queue.size := by omega
  unfold «ArrayQueue.dequeue» at hr
  simp [ts_model, «ArrayQueue.dequeue».body, «ArrayQueue.isEmpty», «ArrayQueue.isEmpty».body,
    JS.Verify.Lib.shiftA_of_pos h0, show this.queue.size ≠ 0 by omega] at hr
  subst hr
  exact JS.Verify.Lib.first_append_shift h0

/-! ## The deep stack and queue -/

section deep

open JS JS.Logic JS.Shallow

theorem append_singleton_inj {α : Type} {a b : Array α} {x y : α} (h : a ++ #[x] = b ++ #[y]) : a = b ∧ x = y := by
  have := congrArg Array.toList h
  simp only [Array.toList_append] at this
  obtain ⟨h1, h2⟩ := List.append_inj' this rfl
  exact ⟨Array.ext' h1, by simpa using h2⟩

variable {realm : State} {cenv : EnvLoc} {F P I f₁ f₂ f₃ f₄ f₅ E : Loc}

/-- A call of the deep `push` of `x` onto a stack with room for it: the instance holds the model's
new contents. -/
theorem push_step {s : State} {l : Loc} {h : «Stack»} {x : JS.Number} {Q : Post Value}
    (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (henv : «Stack_Env» s cenv realm P f₁ f₂ f₃ f₄ f₅ E) (hcenv : cenv < s.envs.size)
    (hinst : InstAt s realm l P («Stack_inst» h)) (hn : h.stack.size < 4294967295)
    (hlim : JS.Number.lessThan h.limit (JS.Number.ofNat (h.stack.size + 1)) = some false)
    (hq : ∀ (st : State) (h' : «Stack»), World st → Extends realm st → «Stack_Env» st cenv realm P f₁ f₂ f₃ f₄ f₅ E →
      cenv < st.envs.size → InstAt st realm l P («Stack_inst» h') → h'.stack = h.stack ++ #[x] → h'.limit = h.limit →
      Q.ok .undefined st) :
    Total (callFunction · (.object f₁) (.object l) [.number x]) Q s := by
  obtain ⟨r, hr, hs, hl⟩ := «Stack.push_spec» h x (by omega) ⟨hn, hlim⟩
  refine Total.mono («Stack.push_link» hr s l hw hrw hx henv hinst) (fun v st hpost => ?_) (fun _ _ h => h.1.elim)
  obtain ⟨hinst', ⟨hv, -⟩, hw', hx', hk⟩ := hinst.ofCallPost hpost
  subst hv
  exact hq st r.2 hw' hx' (henv.keepsBut hk hcenv) (Nat.lt_of_lt_of_le hcenv hk.envs_size) hinst' hs hl

/-- A call of the deep `pop` from a stack holding `xs` and then `x`: it returns `x` and the
instance holds `xs`. -/
theorem pop_step {s : State} {l : Loc} {h : «Stack»} {xs : Array JS.Number} {x : JS.Number} {Q : Post Value}
    (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (henv : «Stack_Env» s cenv realm P f₁ f₂ f₃ f₄ f₅ E) (hcenv : cenv < s.envs.size)
    (hinst : InstAt s realm l P («Stack_inst» h)) (hh : h.stack = xs ++ #[x]) (hn : h.stack.size ≤ 4294967295)
    (hq : ∀ (st : State) (h' : «Stack»), World st → Extends realm st → «Stack_Env» st cenv realm P f₁ f₂ f₃ f₄ f₅ E →
      cenv < st.envs.size → InstAt st realm l P («Stack_inst» h') → h'.stack = xs → h'.limit = h.limit →
      Q.ok (.number x) st) :
    Total (callFunction · (.object f₂) (.object l) []) Q s := by
  obtain ⟨r, hr, hs, hl⟩ := «Stack.pop_spec» h hn (by rw [hh]; simp)
  obtain ⟨hxs, hrx⟩ := append_singleton_inj (hs.trans hh)
  refine Total.mono («Stack.pop_link» hr s l hw hrw hx henv hinst) (fun v st hpost => ?_) (fun _ _ h => h.1.elim)
  obtain ⟨hinst', ⟨hv, -⟩, hw', hx', hk⟩ := hinst.ofCallPost hpost
  rw [show v = .number x by rw [hv, hrx]; rfl]
  exact hq st r.2 hw' hx' (henv.keepsBut hk hcenv) (Nat.lt_of_lt_of_le hcenv hk.envs_size) hinst' hxs hl

/-- Pushing `a` and `b` onto a new deep `Stack` with a limit of at least 2 and popping twice
returns `b`, then `a`: from a world that extends the realm with the class's constructor and
environment, each call completes, the pops with these values. -/
theorem push_push_pop_pop {s : State} (a b lim : JS.Number) (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (hctor : CtorFieldsAt realm F P [("stack", I, «Stack.stack_initE», .arr ((#[] : Array JS.Number).toList.map Enc.enc))]
      [.string (JS.JSString.ofString "limit")] (.function «Stack.constructor».fn) cenv)
    (henv : «Stack_Env» s cenv realm P f₁ f₂ f₃ f₄ f₅ E) (hcenv : cenv < s.envs.size)
    (h1 : JS.Number.lessThan lim (JS.Number.ofNat 1) = some false)
    (h2 : JS.Number.lessThan lim (JS.Number.ofNat 2) = some false) :
    Total (construct · (.object F) [.number lim] (.object F)) ⟨fun v s₁ => ∃ l, v = .object l ∧
      Total (callFunction · (.object f₁) (.object l) [.number a]) ⟨fun _ s₂ =>
      Total (callFunction · (.object f₁) (.object l) [.number b]) ⟨fun _ s₃ =>
      Total (callFunction · (.object f₂) (.object l) []) ⟨fun v₁ s₄ => v₁ = .number b ∧
      Total (callFunction · (.object f₂) (.object l) []) ⟨fun v₂ _ => v₂ = .number a,
        fun _ _ => False⟩ s₄, fun _ _ => False⟩ s₃, fun _ _ => False⟩ s₂, fun _ _ => False⟩ s₁, fun _ _ => False⟩ s := by
  obtain ⟨r, hr, hsz, hlim⟩ := «Stack.constructor_spec» lim
  have hm0 : «Stack.constructor» lim = some ⟨#[], lim⟩ := by
    rw [hr]; congr 1; cases r; simp only at hsz hlim; subst hlim; simp [Array.eq_empty_of_size_eq_zero hsz]
  refine Total.mono («Stack.constructor_link» hm0 s hw hrw hx hctor henv) (fun v s₁ ⟨l, hv, _, hinst₁, _, _, hw₁, hx₁, _⟩ => ⟨l, hv, ?_⟩)
    (fun _ _ h => h)
  have henv₁ := henv.keepsBut (KeepsBut.of_extends (owned := []) hx₁) hcenv
  refine push_step hw₁ hrw (hx.trans hx₁) henv₁ (Nat.lt_of_lt_of_le hcenv hx₁.envs_size) hinst₁ (by simp) (by simpa using h1)
    fun s₂ h₂ hw₂ hx₂ henv₂ hcenv₂ hinst₂ hs₂ hl₂ => ?_
  refine push_step hw₂ hrw hx₂ henv₂ hcenv₂ hinst₂ (by rw [hs₂]; simp) (by rw [hs₂, hl₂]; simpa using h2)
    fun s₃ h₃ hw₃ hx₃ henv₃ hcenv₃ hinst₃ hs₃ hl₃ => ?_
  rw [hs₂] at hs₃
  refine pop_step hw₃ hrw hx₃ henv₃ hcenv₃ hinst₃ (xs := #[a]) hs₃ (by rw [hs₃]; simp)
    fun s₄ h₄ hw₄ hx₄ henv₄ hcenv₄ hinst₄ hs₄ hl₄ => ⟨rfl, ?_⟩
  exact pop_step hw₄ hrw hx₄ henv₄ hcenv₄ hinst₄ (xs := #[]) hs₄ (by rw [hs₄]; simp) fun _ _ _ _ _ _ _ _ _ => rfl

variable {g₁ g₂ g₃ g₄ g₅ : Loc}

/-- A call of the deep `enqueue` of `x` into a queue with room for it. -/
theorem enqueue_step {s : State} {l : Loc} {h : «ArrayQueue»} {x : JS.Number} {Q : Post Value}
    (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (henv : «ArrayQueue_Env» s cenv realm P g₁ g₂ g₃ g₄ g₅ E) (hcenv : cenv < s.envs.size)
    (hinst : InstAt s realm l P («ArrayQueue_inst» h)) (hn : h.queue.size < 4294967295)
    (hq : ∀ (st : State) (h' : «ArrayQueue»), World st → Extends realm st → «ArrayQueue_Env» st cenv realm P g₁ g₂ g₃ g₄ g₅ E →
      cenv < st.envs.size → InstAt st realm l P («ArrayQueue_inst» h') → h'.queue = h.queue ++ #[x] → Q.ok .undefined st) :
    Total (callFunction · (.object g₃) (.object l) [.number x]) Q s := by
  obtain ⟨r, hr, hs⟩ := «ArrayQueue.enqueue_spec» h x (by omega) hn
  refine Total.mono («ArrayQueue.enqueue_link» hr s l hw hrw hx henv hinst) (fun v st hpost => ?_) (fun _ _ h => h.1.elim)
  obtain ⟨hinst', ⟨hv, -⟩, hw', hx', hk⟩ := hinst.ofCallPost hpost
  subst hv
  exact hq st r.2 hw' hx' (henv.keepsBut hk hcenv) (Nat.lt_of_lt_of_le hcenv hk.envs_size) hinst' hs

/-- A call of the deep `dequeue` from a queue holding `x` and then `xs`: it returns `x` and the
instance holds `xs`. -/
theorem dequeue_step {s : State} {l : Loc} {h : «ArrayQueue»} {xs : Array JS.Number} {x : JS.Number} {Q : Post Value}
    (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (henv : «ArrayQueue_Env» s cenv realm P g₁ g₂ g₃ g₄ g₅ E) (hcenv : cenv < s.envs.size)
    (hinst : InstAt s realm l P («ArrayQueue_inst» h)) (hh : h.queue = #[x] ++ xs) (hn : h.queue.size ≤ 4294967295)
    (hq : ∀ (st : State) (h' : «ArrayQueue»), World st → Extends realm st → «ArrayQueue_Env» st cenv realm P g₁ g₂ g₃ g₄ g₅ E →
      cenv < st.envs.size → InstAt st realm l P («ArrayQueue_inst» h') → h'.queue = xs → Q.ok (.number x) st) :
    Total (callFunction · (.object g₄) (.object l) []) Q s := by
  obtain ⟨r, hr, hs⟩ := «ArrayQueue.dequeue_spec» h hn
    (by rw [hh, Array.size_append]; exact Nat.lt_of_lt_of_le (by simp) (Nat.le_add_right _ _))
  have := congrArg Array.toList (hs.trans hh)
  simp only [Array.toList_append, List.cons_append, List.nil_append, List.cons.injEq] at this
  obtain ⟨hrx, hxs⟩ := this
  refine Total.mono («ArrayQueue.dequeue_link» hr s l hw hrw hx henv hinst) (fun v st hpost => ?_) (fun _ _ h => h.1.elim)
  obtain ⟨hinst', ⟨hv, -⟩, hw', hx', hk⟩ := hinst.ofCallPost hpost
  rw [show v = .number x by rw [hv, hrx]; rfl]
  exact hq st r.2 hw' hx' (henv.keepsBut hk hcenv) (Nat.lt_of_lt_of_le hcenv hk.envs_size) hinst' (Array.ext' hxs)

/-- Enqueueing `a` and `b` into a new deep `ArrayQueue` and dequeueing twice returns `a`, then
`b`: from a world that extends the realm with the class's constructor and environment, each call
completes, the dequeues with these values. -/
theorem enqueue_enqueue_dequeue_dequeue {s : State} (a b : JS.Number) (hw : World s) (hrw : World realm)
    (hx : Extends realm s)
    (hctor : CtorFieldsAt realm F P [("queue", I, «ArrayQueue.queue_initE», .arr ((#[] : Array JS.Number).toList.map Enc.enc))]
      [] .defaultConstructor cenv)
    (henv : «ArrayQueue_Env» s cenv realm P g₁ g₂ g₃ g₄ g₅ E) (hcenv : cenv < s.envs.size) :
    Total (construct · (.object F) [] (.object F)) ⟨fun v s₁ => ∃ l, v = .object l ∧
      Total (callFunction · (.object g₃) (.object l) [.number a]) ⟨fun _ s₂ =>
      Total (callFunction · (.object g₃) (.object l) [.number b]) ⟨fun _ s₃ =>
      Total (callFunction · (.object g₄) (.object l) []) ⟨fun v₁ s₄ => v₁ = .number a ∧
      Total (callFunction · (.object g₄) (.object l) []) ⟨fun v₂ _ => v₂ = .number b,
        fun _ _ => False⟩ s₄, fun _ _ => False⟩ s₃, fun _ _ => False⟩ s₂, fun _ _ => False⟩ s₁, fun _ _ => False⟩ s := by
  have hm0 : «ArrayQueue.constructor» = some ⟨#[]⟩ := by unfold «ArrayQueue.constructor»; rfl
  refine Total.mono («ArrayQueue.constructor_link» hm0 s hw hrw hx hctor henv)
    (fun v s₁ ⟨l, hv, _, hinst₁, _, _, hw₁, hx₁, _⟩ => ⟨l, hv, ?_⟩) (fun _ _ h => h)
  have henv₁ := henv.keepsBut (KeepsBut.of_extends (owned := []) hx₁) hcenv
  refine enqueue_step hw₁ hrw (hx.trans hx₁) henv₁ (Nat.lt_of_lt_of_le hcenv hx₁.envs_size) hinst₁ (by simp)
    fun s₂ h₂ hw₂ hx₂ henv₂ hcenv₂ hinst₂ hs₂ => ?_
  refine enqueue_step hw₂ hrw hx₂ henv₂ hcenv₂ hinst₂ (by rw [hs₂]; simp)
    fun s₃ h₃ hw₃ hx₃ henv₃ hcenv₃ hinst₃ hs₃ => ?_
  rw [hs₂] at hs₃
  refine dequeue_step hw₃ hrw hx₃ henv₃ hcenv₃ hinst₃ (xs := #[b]) hs₃ (by rw [hs₃]; simp)
    fun s₄ h₄ hw₄ hx₄ henv₄ hcenv₄ hinst₄ hs₄ => ⟨rfl, ?_⟩
  exact dequeue_step hw₄ hrw hx₄ henv₄ hcenv₄ hinst₄ (xs := #[]) (by rw [hs₄]; rfl) (by rw [hs₄]; simp)
    fun _ _ _ _ _ _ _ _ => rfl

end deep

end TheAlgorithms
