import JS.Shallow.Expr
import JS.Shallow.Heap

/-!
# Statements

The simulation lemmas of statements: expression statements whose expression writes a variable
or an array element (`SimEff`), statement lists, `if`, blocks with declarations, declarations,
`return`, `break` and `continue`.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## Deep evaluation of assignments -/

section deep

variable {st : State} {E : EnvLoc}

theorem evalNamed_P {e : Expr} {name : JSString} {v : Value} (he : evalP st E e = some v)
    (hf : ∀ f, e ≠ .function f) (hc : ∀ n c, e ≠ .class n c) :
    Converges (evalNamed · E e name) st (.ok v, st) := by
  refine Total.converges_ok (evalNamed_expr hf hc ⟨_, evalP_converges e he, ⟨rfl, rfl⟩⟩)

/-- `x = e` with `e` without effects. -/
theorem total_assign_ident {x : String} {e : Expr} {v : Value} {st' : State} {Q : Post Value}
    (he : evalP st E e = some v) (hf : ∀ f, e ≠ .function f) (hc : ∀ n c, e ≠ .class n c)
    (hset : run (setBinding E x v) st = (.ok ⟨⟩, st')) (hq : Q.ok v st') :
    Total (evalExpr · E (.assign none (.ident x) e)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => evalNamed (k + 1) E e (JSString.ofString x) >>= fun w =>
    putRef (k + 1) E (.binding x) w >>= fun _ => pure w) Q st
  apply Total.bind
  refine ⟨_, (evalNamed_P he hf hc).succ, ?_⟩
  change Total (fun _ => setBinding E x v >>= fun _ => pure v) Q st
  exact Total.of_run (o := (.ok _, _)) (by rw [run_bind_ok hset]; rfl) hq

/-- `x op= e` with `e` without effects. -/
theorem total_compound_ident {x : String} {e : Expr} {op : BinaryOp} {old v r : Value} {st' : State}
    {Q : Post Value} (hx : lookupVar st E x = some old) (he : evalP st E e = some v)
    (hb : binaryQ op old v = some r) (hset : run (setBinding E x r) st = (.ok ⟨⟩, st'))
    (hq : Q.ok r st') :
    Total (evalExpr · E (.assign (some op) (.ident x) e)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr, evalRef]; simp only [pure_bind]; rw [getRef]; simp only [bind_assoc, pure_bind]; simp only [getRef, putRef, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_getBinding_of_lookupVar hx) ?_
  apply Total.bind
  refine ⟨_, (evalP_converges e he).succ, ?_⟩
  refine Total.bind_run (fun _ => run_binaryQ hb) ?_
  exact Total.of_run (o := (.ok _, _)) (by rw [run_bind_ok hset]; rfl) hq

/-- `x++`, `x--`, `++x`, `--x`. -/
theorem total_update_ident {x : String} {increment pre : Bool} {n : Number} {st' : State} {Q : Post Value}
    (hx : lookupVar st E x = some (.number n))
    (hset : run (setBinding E x (.number (if increment then Number.add n (.ofNat 1) else Number.sub n (.ofNat 1))))
      st = (.ok ⟨⟩, st'))
    (hq : Q.ok (.number (if pre then (if increment then Number.add n (.ofNat 1) else Number.sub n (.ofNat 1)) else n)) st') :
    Total (evalExpr · E (.update increment pre (.ident x))) Q st := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, putRef, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_getBinding_of_lookupVar hx) ?_
  conv => enter [1, k]; simp only [toNumber, pure_bind]
  exact Total.of_run (o := (.ok _, _)) (by rw [run_bind_ok hset]; rfl) hq

/-- `a[k] = e` with `a`, `k` and `e` without effects. -/
theorem total_assign_index {a key e : Expr} {l : Loc} {kv v : Value} {pk : PropertyKey} {st' : State}
    {Q : Post Value} (ha : evalP st E a = some (.object l)) (hk : evalP st E key = some kv)
    (he : evalP st E e = some v) (hpk : propertyKeyP kv = some pk)
    (hput : ∀ call, run (putV call (.object l) pk v (.object l)) st = (.ok ⟨⟩, st')) (hq : Q.ok v st') :
    Total (evalExpr · E (.assign none (.index a key) e)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => (evalExpr k E a >>= fun b => evalExpr k E key >>= fun kv' => pure (Ref.prop b kv' b)) >>=
    fun r => evalExpr (k + 1) E e >>= fun w => putRef (k + 1) E r w >>= fun _ => pure w) Q st
  apply Total.bind
  refine ⟨_, ((evalP_converges a ha).bind_ok (d := fun k b => evalExpr k E key >>= fun kv' => pure (Ref.prop b kv' b))
    ((evalP_converges key hk).bind_ok (d := fun k kv' => pure (Ref.prop (.object l) kv' (.object l)))
      (Converges.of_forall fun _ => rfl))), ?_⟩
  apply Total.bind
  refine ⟨_, (evalP_converges e he).succ, ?_⟩
  change Total (fun k => (do
      putV (callFunction k) (.object l) (← toPropertyKey (callFunction k) kv) v (.object l)) >>= fun _ => pure v) Q st
  refine Total.of_forall (o := (.ok v, st')) (fun k => ?_) hq
  simp only [bind_assoc, run_bind, run_toPropertyKey hpk, hput, run_pure]

end deep

/-! ## Effects of expressions -/

section effects

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

omit [Ret ρ] in
/-- An expression evaluated for its effect on the state simulates the shallow statement `m`, which
completes normally or is stuck. -/
def SimEff (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (m : SM σ ρ Unit) : Prop :=
  ∀ E es s st, Rep Δ (E :: es) scs s st → m s ≠ .stuck →
    Total (evalExpr · E e) ⟨fun _ st' => ∃ s', m s = .ok () s' ∧ Rep Δ (E :: es) scs s' st', fun _ _ => False⟩ st

omit [Ret ρ] in
theorem step_some {f : σ → Option σ} {s : σ} (h : (SM.step (ρ := ρ) f) s ≠ .stuck) : ∃ s', f s = some s' := by
  simp only [SM.step] at h
  split at h
  · exact ⟨_, by assumption⟩
  · exact absurd rfl h

omit [Ret ρ] in
/-- `x = e` for a scalar variable `x`. -/
theorem eff_assign {α : Type} [Slotted α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hmut : sl.mutable = true) {e : Expr} {f : σ → Option α} (he : SimPure Δ scs e f)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) :
    SimEff (ρ := ρ) Δ scs (.assign none (.ident (VarNames.name sl.var)) e)
      (SM.step fun s => (f s).map (upd s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  obtain ⟨ev, ok⟩ := he L E es s st a hr ha
  obtain ⟨st', hrun, hr', -⟩ := hr.assign hsl hinit hmut (hother s a) (hrand s a)
    (by rw [hval]; exact Slotted.scalar a) (by rw [hval]; exact (Slotted.ok_iff a).2 ok)
  rw [hval, Slotted.enc_toS] at hrun
  exact total_assign_ident ev hf hc hrun ⟨_, by simp [SM.step, ha], L, hr'⟩

omit [Ret ρ] in
/-- `x op= e` for a scalar variable `x`, with `x op e` without effects. -/
theorem eff_compound {α : Type} [Slotted α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hmut : sl.mutable = true) {op : BinaryOp} {e : Expr} {f : σ → Option α}
    (he : SimPure Δ scs (.binary op (.ident (VarNames.name sl.var)) e) f)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s) :
    SimEff (ρ := ρ) Δ scs (.assign (some op) (.ident (VarNames.name sl.var)) e)
      (SM.step fun s => (f s).map (upd s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  obtain ⟨ev, ok⟩ := he L E es s st a hr ha
  simp only [evalP] at ev
  split at ev
  · cases ev
  · simp only [Option.bind_eq_some_iff] at ev
    obtain ⟨old, hold, v, hv, hb⟩ := ev
    obtain ⟨st', hrun, hr', -⟩ := hr.assign hsl hinit hmut (hother s a) (hrand s a)
      (by rw [hval]; exact Slotted.scalar a) (by rw [hval]; exact (Slotted.ok_iff a).2 ok)
    rw [hval, Slotted.enc_toS] at hrun
    exact total_compound_ident hold hv hb hrun ⟨_, by simp [SM.step, ha], L, hr'⟩

omit [Ret ρ] in
/-- `x++`, `x--`, `++x`, `--x` for an integer variable `x`, evaluated for the effect. -/
theorem eff_update {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true) (hmut : sl.mutable = true)
    (increment pre : Bool) (get : σ → Int) (hget : ∀ s, Vars.val s sl.var = .int (get s))
    (upd : σ → Int → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = .int a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s) :
    SimEff (ρ := ρ) Δ scs (.update increment pre (.ident (VarNames.name sl.var)))
      (SM.step fun s => (if increment then iadd (get s) 1 else isub (get s) 1).map (upd s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  have hk : (get s).natAbs ≤ 2^53 := by
    have := hr.oks sl.var ⟨sl, hsl, rfl, hinit⟩; rw [hget] at this; exact this
  have hx := hr.read hsl hinit
  rw [hget] at hx
  have h1 : Number.ofNat 1 = Number.ofInt 1 := rfl
  have key : a.natAbs ≤ 2^53 ∧ (if increment then Number.add (.ofInt (get s)) (.ofNat 1)
      else Number.sub (.ofInt (get s)) (.ofNat 1)) = Number.ofInt a := by
    cases increment
    · simp only [Bool.false_eq_true, ↓reduceIte, isub, safe] at ha ⊢
      split at ha
      · rename_i hb; cases ha; exact ⟨hb, by rw [h1, Number.sub_ofInt _ _ hk (by decide) hb]⟩
      · cases ha
    · simp only [↓reduceIte, iadd, safe] at ha ⊢
      split at ha
      · rename_i hb; cases ha; exact ⟨hb, by rw [h1, Number.add_ofInt _ _ hk (by decide) hb]⟩
      · cases ha
  obtain ⟨hb, hn⟩ := key
  obtain ⟨st', hrun, hr', -⟩ := hr.assign hsl hinit hmut (hother s a) (hrand s a)
    (by rw [hval]; rfl) (by rw [hval]; exact hb)
  rw [hval] at hrun
  refine total_update_ident (n := .ofInt (get s)) hx (by rw [hn]; exact hrun) ⟨_, ?_, L, hr'⟩
  simp only [SM.step, ha, Option.map_some]

omit [Ret ρ] in
theorem map_enc_set {α : Type} [Enc α] (a : Array α) (k : Nat) (v : α) :
    (a.set! k v).toList.map Enc.enc = (a.toList.map Enc.enc).set k (Enc.enc v) := by
  simp [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]

omit [Ret ρ] in
/-- `a[k] = e` for an array variable `a`, inside the array. -/
theorem eff_index_assign {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hwr : sl.var ∈ Δ.writable)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    {key e : Expr} {fk : σ → Option Int} {fv : σ → Option α} (hk : SimPure Δ scs key fk)
    (he : SimPure Δ scs e fv) (set : σ → Array α → σ)
    (hval : ∀ s a, Vars.val (set s a) sl.var = .arr (a.toList.map Enc.enc))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    SimEff (ρ := ρ) Δ scs (.assign none (.index (.ident (VarNames.name sl.var)) key) e)
      (SM.step fun s => (fk s).bind fun k => (fv s).bind fun v => (upd (get s) k v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨k, hkv, v, hv, a', ha', rfl⟩ := hs'
  obtain ⟨ek, ok⟩ := hk L E es s st k hr hkv
  obtain ⟨ev, -⟩ := he L E es s st v hr hv
  simp only [upd] at ha'; split at ha' <;> cases ha'
  rename_i hb
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  have hr' := hr.writeArr ⟨sl, hsl, rfl, hinit⟩ hwr (hget s)
    (vs' := ((get s).set! k.toNat v).toList.map Enc.enc) (by simpa using hsize)
    (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x st)
    (hval s _) (hother s _) (hrand s _)
  refine total_assign_index (l := L sl.var) (pk := .ofNat k.toNat) (by simp [evalP, hl]) ek ev
    (by simp [Enc.enc, propertyKeyP, hkey, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]; rfl)
    (fun call => by
      rw [run_putV_index hd (by simpa using hsize) (by simpa using hb.2)]
      simp [RepL.arrayWrite])
    ⟨_, by simp [SM.step, upd, hb, hkv, hv], L, hr'⟩

end effects

/-! ## Statements -/

section stmts

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

theorem Sim.mono {st : Stmt} {m : SM σ ρ Unit} {scsN : List (Scope ν)} {A A' : List (Scope ν) → Prop}
    (h : Sim Δ scs st m scsN A) (hA : ∀ x, A x → A' x) : Sim Δ scs st m scsN A' := by
  intro E es s σ' hr hns
  refine Total.mono (h E es s σ' hr hns) (fun c st' hc => ?_) (fun v st' hv => ?_)
  rotate_left
  · cases hm : m s <;> rw [hm] at hv <;> simp only [outPost, StmtPost.post] at hv ⊢
    obtain ⟨ht, L, scs', h2, h3⟩ := hv
    exact ⟨ht, L, scs', hA _ h2, h3⟩
  cases hm : m s <;> rw [hm] at hc <;> cases c <;>
    simp only [outPost, StmtPost.post] at hc ⊢ <;> first
      | exact hc
      | (obtain ⟨h1, scs', h2, h3⟩ := hc; exact ⟨h1, scs', hA _ h2, h3⟩)
      | (obtain ⟨L, scs', h2, h3, h4⟩ := hc; exact ⟨L, scs', hA _ h2, h3, h4⟩)

/-- An expression statement evaluated for its effect. -/
theorem sim_expr {e : Expr} {m : SM σ ρ Unit} (h : SimEff Δ scs e m) (A : List (Scope ν) → Prop) :
    Sim Δ scs (.expr e) m scs A := by
  intro E es s σ' hr hns
  refine evalStmt_labeled (evalLabeled_expr (Total.mono (h E es s σ' hr hns) (fun _ st' hc => ?_)
    (fun _ _ h => h.elim)))
  obtain ⟨s', hm, hr'⟩ := hc
  simp only [hm, outPost]
  exact hr'

/-- The empty statement. -/
theorem sim_empty (A : List (Scope ν) → Prop) : Sim Δ scs .empty (SM.skip (σ := σ) (ρ := ρ)) scs A := by
  intro E es s σ' hr _
  exact evalStmt_labeled (Total.of_succ (Total.of_forall (o := (.ok .normal, σ')) (fun _ => rfl)
    (show Rep Δ (E :: es) scs s σ' from hr)))

theorem sim_break (l : Option String) : Sim Δ scs (.break l) (SM.brk (σ := σ) (ρ := ρ) l) scs (· = scs) := by
  intro E es s σ' hr _
  exact evalStmt_labeled (evalLabeled_break (Q := outPost Δ (E :: es) scs (· = scs) (.brk l s)) ⟨rfl, scs, rfl, hr⟩)

theorem sim_continue (l : Option String) :
    Sim Δ scs (.continue l) (SM.cont (σ := σ) (ρ := ρ) l) scs (· = scs) := by
  intro E es s σ' hr _
  exact evalStmt_labeled (evalLabeled_continue (Q := outPost Δ (E :: es) scs (· = scs) (.cont l s))
    ⟨rfl, scs, rfl, hr⟩)

/-- `return e` with a scalar `e`. -/
theorem sim_return {α : Type} [Enc α] {e : Expr} {f : σ → Option α} (he : SimPure Δ scs e f) (g : α → ρ)
    (hg : ∀ s₀ ps a st, Enc.ok a → Ret.rel s₀ ps (g a) (Enc.enc a) st) :
    Sim Δ scs (.return (some e)) (SM.ret fun s => (f s).map g) scs (· = scs) := by
  intro E es s σ' ⟨L, hr⟩ hns
  simp only [SM.ret] at hns
  split at hns
  · rename_i r hfr
    simp only [Option.map_eq_some_iff] at hfr
    obtain ⟨a, ha, rfl⟩ := hfr
    have hm : (SM.ret (ρ := ρ) fun s => (f s).map g) s = .ret (g a) s := by simp [SM.ret, ha]
    rw [hm]
    exact evalStmt_labeled (evalLabeled_return (Total.of_converges
      (evalP_converges e (he L E es s σ' a hr ha).1) ⟨L, scs, rfl, hr, hg _ _ _ _ (he L E es s σ' a hr ha).2⟩))
  · exact absurd rfl hns

/-- `return x` for an object variable `x`: the object itself. -/
theorem sim_return_obj {α : Type} [Shape α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → α) (hget : ∀ s, Vars.val s sl.var = Shape.toS (get s)) (hfv : sl.var ∉ Δ.frozenVars) :
    Sim Δ scs (.return (some (.ident (VarNames.name sl.var)))) (SM.ret (ρ := α) fun s => some (get s)) scs
      (· = scs) := by
  intro E es s σ' ⟨L, hr⟩ _
  have hl := hr.read_obj hsl hinit (hget s) (Shape.obj _)
  obtain ⟨hd, -, -, horig⟩ := hr.objs sl.var ⟨sl, hsl, rfl, hinit⟩ (by rw [hget]; exact Shape.obj _)
  rw [hget] at hd
  exact evalStmt_labeled (evalLabeled_return (Total.of_converges
    (evalP_converges (.ident _) (v := .object (L sl.var)) (by simpa [evalP] using hl))
    ⟨L, scs, rfl, hr, L sl.var, rfl, hd, horig hfv⟩))

/-- `return null` from a function returning `number | null`. -/
theorem sim_return_null :
    Sim Δ scs (.return (some .null)) (SM.ret (σ := σ) (ρ := Option Int) fun _ => some none) scs (· = scs) := by
  intro E es s σ' ⟨L, hr⟩ _
  exact evalStmt_labeled (evalLabeled_return (Total.of_converges
    (evalP_converges .null (v := .null) rfl) ⟨L, scs, rfl, hr, rfl, trivial⟩))

/-- A condition simulates `f`: from a represented state the deep expression evaluates to a value
whose truthiness is the shallow value, in a state that represents the same shallow state. -/
def SimC (Δ : Fn ν) (scs : List (Scope ν)) (c : Expr) (f : σ → Option Bool) : Prop :=
  ∀ L E es s st b, RepL Δ L (E :: es) scs s st → f s = some b →
    Total (evalExpr · E c) ⟨fun v st' => toBoolean v = b ∧ RepL Δ L (E :: es) scs s st', fun _ _ => False⟩ st

omit [Ret ρ] in
/-- A Boolean expression without effects is a condition. -/
theorem cond_pure {c : Expr} {f : σ → Option Bool} (h : SimPure Δ scs c f) : SimC Δ scs c f := by
  intro L E es s st b hr hf
  obtain ⟨ev, -⟩ := h L E es s st b hr hf
  exact Total.of_converges (evalP_converges c ev) ⟨by cases b <;> rfl, hr⟩

omit [Ret ρ] in
/-- A number tested by its truthiness. -/
theorem cond_truthyN {c : Expr} {f : σ → Option Number} (h : SimPure Δ scs c f) :
    SimC Δ scs c (fun s => (f s).map truthyN) := by
  intro L E es s st b hr hf
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨n, hn, rfl⟩ := hf
  obtain ⟨ev, -⟩ := h L E es s st n hr hn
  exact Total.of_converges (evalP_converges c ev) ⟨rfl, hr⟩

omit [Ret ρ] in
/-- `!a` tested as a condition. -/
theorem cond_not {a : Expr} {fa : σ → Option Bool} (ha : SimC Δ scs a fa) :
    SimC Δ scs (.unary .not a) (fun s => (fa s).map (!·)) := by
  intro L E es s st c hr hf
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨x, hx, rfl⟩ := hf
  refine Total.of_succ (Total.bind (Total.mono (ha L E es s st x hr hx) (fun v st₁ ⟨hv, hr₁⟩ => ?_) (fun _ _ h => h)))
  exact Total.of_forall (o := (.ok (.bool !(toBoolean v)), st₁)) (fun _ => by simp [unaryOp]) ⟨by rw [← hv]; rfl, hr₁⟩

/-- `if (c) t else e` with a condition that may call functions or test truthiness. -/
theorem sim_ifC {c : Expr} {f : σ → Option Bool} (hc : SimC Δ scs c f) {t e : Stmt} {mt me : SM σ ρ Unit}
    {scsN : List (Scope ν)} {A : List (Scope ν) → Prop} (ht : Sim Δ scs t mt scsN A) (he : Sim Δ scs e me scsN A) :
    Sim Δ scs (.if c t (some e)) (SM.ite (SM.lift f) mt me) scsN A := by
  intro E es s σ' hr hns
  obtain ⟨L, hrL⟩ := hr
  cases hf : f s with
  | none => simp [SM.ite, SM.bind, SM.lift, hf] at hns
  | some b =>
    have hm : SM.ite (SM.lift f) mt me s = if b then mt s else me s := by
      simp only [SM.ite, SM.bind, SM.lift, hf]; cases b <;> rfl
    rw [hm] at hns ⊢
    refine evalStmt_labeled (evalLabeled_if (Total.mono (hc L E es s σ' b hrL hf)
      (fun v σ' ⟨hv, hrL⟩ => ?_) (fun _ _ h => h.elim)))
    dsimp only
    rw [hv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hns ⊢
      exact he E es s σ' ⟨L, hrL⟩ hns
    · simp only [↓reduceIte] at hns ⊢
      exact ht E es s σ' ⟨L, hrL⟩ hns

/-- `if (c) t` with a condition that may call functions or test truthiness. -/
theorem sim_if_thenC {c : Expr} {f : σ → Option Bool} (hc : SimC Δ scs c f) {t : Stmt} {mt : SM σ ρ Unit}
    {A : List (Scope ν) → Prop} (ht : Sim Δ scs t mt scs A) :
    Sim Δ scs (.if c t none) (SM.ite (SM.lift f) mt SM.skip) scs A := by
  intro E es s σ' hr hns
  obtain ⟨L, hrL⟩ := hr
  cases hf : f s with
  | none => simp [SM.ite, SM.bind, SM.lift, hf] at hns
  | some b =>
    have hm : SM.ite (SM.lift f) mt SM.skip s = if b then mt s else .ok () s := by
      simp only [SM.ite, SM.bind, SM.lift, hf]; cases b <;> rfl
    rw [hm] at hns ⊢
    refine evalStmt_labeled (evalLabeled_if (Total.mono (hc L E es s σ' b hrL hf)
      (fun v σ' ⟨hv, hrL⟩ => ?_) (fun _ _ h => h.elim)))
    dsimp only
    rw [hv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, outPost]
      exact ⟨L, hrL⟩
    · simp only [↓reduceIte] at hns ⊢
      exact ht E es s σ' ⟨L, hrL⟩ hns

/-- `if (c) t else e`. -/
theorem sim_if {c : Expr} {f : σ → Option Bool} (hc : SimPure Δ scs c f) {t e : Stmt} {mt me : SM σ ρ Unit}
    {scsN : List (Scope ν)} {A : List (Scope ν) → Prop} (ht : Sim Δ scs t mt scsN A) (he : Sim Δ scs e me scsN A) :
    Sim Δ scs (.if c t (some e)) (SM.ite (SM.lift f) mt me) scsN A :=
  sim_ifC (cond_pure hc) ht he

/-- `if (c) t`. -/
theorem sim_if_then {c : Expr} {f : σ → Option Bool} (hc : SimPure Δ scs c f) {t : Stmt} {mt : SM σ ρ Unit}
    {A : List (Scope ν) → Prop} (ht : Sim Δ scs t mt scs A) :
    Sim Δ scs (.if c t none) (SM.ite (SM.lift f) mt SM.skip) scs A :=
  sim_if_thenC (cond_pure hc) ht

/-! ## Statement lists -/

theorem sims_nil (A : List (Scope ν) → Prop) : Sims Δ scs [] (SM.skip (σ := σ) (ρ := ρ)) scs A := by
  intro E es s σ' hr _
  exact evalStmts_nil hr

theorem sims_cons {st : Stmt} {rest : List Stmt} {m₁ m₂ : SM σ ρ Unit} {scs₁ scs₂ : List (Scope ν)}
    {A : List (Scope ν) → Prop} (h : Sim Δ scs st m₁ scs₁ A) (hr : Sims Δ scs₁ rest m₂ scs₂ A) :
    Sims Δ scs (st :: rest) (SM.seq m₁ m₂) scs₂ A := by
  intro E es s σ' hrep hns
  have hns₁ : m₁ s ≠ .stuck := by
    intro e; simp [SM.seq, SM.bind, e] at hns
  refine evalStmts_cons (Total.mono (h E es s σ' hrep hns₁) (fun c st' hc => ?_) (fun v st' hv => ?_))
  rotate_left
  · cases hm : m₁ s <;> rw [hm] at hv <;> simp only [outPost, StmtPost.post] at hv
    · rename_i r s'
      have hseq : SM.seq m₁ m₂ s = .ret r s' := by simp [SM.seq, SM.bind, hm]
      rw [hseq]; exact hv
    · exact absurd hm hns₁
  cases hm : m₁ s with
  | ok u s' =>
    rw [hm] at hc
    have hseq : SM.seq m₁ m₂ s = m₂ s' := by simp [SM.seq, SM.bind, hm]
    rw [hseq] at hns ⊢
    cases c <;> simp only [outPost, StmtPost.post] at hc ⊢
    exact hr E es s' st' hc hns
  | brk l s' =>
    rw [hm] at hc
    have hseq : SM.seq m₁ m₂ s = .brk l s' := by simp [SM.seq, SM.bind, hm]
    rw [hseq]; cases c <;> simp only [outPost, StmtPost.post] at hc ⊢ <;> exact hc
  | cont l s' =>
    rw [hm] at hc
    have hseq : SM.seq m₁ m₂ s = .cont l s' := by simp [SM.seq, SM.bind, hm]
    rw [hseq]; cases c <;> simp only [outPost, StmtPost.post] at hc ⊢ <;> exact hc
  | ret r s' =>
    rw [hm] at hc
    have hseq : SM.seq m₁ m₂ s = .ret r s' := by simp [SM.seq, SM.bind, hm]
    rw [hseq]; cases c <;> simp only [outPost, StmtPost.post] at hc ⊢ <;> exact hc
  | stuck => exact absurd hm hns₁

end stmts

/-! ## Blocks and declarations -/

section blocks

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [DecidableEq ν] [Ret ρ] {Δ : Fn ν}
  {scs : List (Scope ν)}

omit [DecidableEq ν] in
/-- Leaving a block: a completion of its body in the block's scope is one of the block in the
enclosing scopes. -/
theorem outPost_tail {E E' : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {r : Res σ ρ Unit} {c : Completion}
    {st : State} (h : (outPost Δ (E' :: E :: es) (sc :: scs) (fun x => ∃ sc', x = sc' :: scs) r).post.ok c st) :
    (outPost Δ (E :: es) scs (· = scs) r).post.ok c st := by
  cases r <;> cases c <;> simp only [outPost, StmtPost.post] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨L, hL⟩ := h; exact ⟨L, hL.tail⟩)
    | (obtain ⟨h1, x, ⟨sc', rfl⟩, L, hL⟩ := h; exact ⟨h1, scs, rfl, L, hL.tail⟩)
    | (obtain ⟨L, x, ⟨sc', rfl⟩, hL, hv⟩ := h; exact ⟨L, scs, rfl, hL.tail, hv⟩)

omit [DecidableEq ν] in
theorem blockRec_lexical {L : ν → Loc} {s : σ} {sc : Scope ν} (E : EnvLoc) (hun : ∀ sl ∈ sc, sl.init = false) :
    ({ (({ outer := some E } : EnvRec)) with
        vars := ([] : List (String × Binding)) ++ (sc.map fun sl => (VarNames.name sl.var, sl.mutable)).map
          fun p => (p.1, (⟨none, p.2⟩ : Binding)) } : EnvRec) =
      blockRec (sc.map (bindingOf L s)) E := by
  simp only [blockRec, List.nil_append, List.map_map, EnvRec.mk.injEq, and_true]
  exact List.map_congr_left fun sl hsl => by simp [bindingOf, hun sl hsl]

omit [DecidableEq ν] in
/-- A block whose declarations are the slots of `sc`. -/
theorem sim_block {body : List Stmt} (sc : Scope ν)
    (hlex : lexicalNames body = sc.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hfun : functionDecls body = []) (hun : ∀ sl ∈ sc, sl.init = false)
    (hnd : ("arguments" :: "this" :: names (sc :: scs)).Nodup) {m : SM σ ρ Unit} {scN : Scope ν}
    (h : Sims Δ (sc :: scs) body m (scN :: scs) (fun x => ∃ sc', x = sc' :: scs)) :
    Sim Δ scs (.block body) m scs (· = scs) := by
  intro E es s σ' ⟨L, hr⟩ hns
  have hpush := hr.push sc hun hnd
  have hnd' : ((lexicalNames body).map Prod.fst).Nodup := by
    rw [hlex, List.map_map]
    exact (nodup_cons_scope (nodup_drop_this hnd)).2.1
  apply evalStmt_labeled
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalLabeled, instantiateLexical, hfun, List.forIn_nil, bind_pure,
    bind_assoc, pure_bind]
  refine Total.bind_step (fun _ => run_allocEnv _) ?_
  refine Total.bind_step (fun _ => run_forIn_declare_lexical σ' (lexicalNames body) { outer := some E } hnd'
    (fun _ _ => rfl)) ?_
  rw [hlex, blockRec_lexical (L := L) (s := s) E hun]
  exact Total.mono (h _ _ s _ ⟨L, hpush⟩ hns) (fun c st' hc => outPost_tail hc) (fun v st' hv => by
    cases hm : m s <;> rw [hm] at hv <;> simp only [outPost, StmtPost.post] at hv ⊢
    obtain ⟨ht, L', x, ⟨sc', rfl⟩, hL⟩ := hv
    exact ⟨ht, L', scs, rfl, hL.tail⟩)

/-- `let x = e;` or `const x = e;` for a scalar variable of the innermost scope. -/
theorem sim_decl {α : Type} [Slotted α] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν} {sl : Slot ν}
    (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {f : σ → Option α} (he : SimPure Δ (sc :: scs) e f)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs) (.decl kind [(.ident (VarNames.name sl.var), some e)])
      (SM.step fun s => (f s).map (upd s)) (sc.initSlot sl.var :: scs) A := by
  intro E es s σ' ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  obtain ⟨ev, ok⟩ := he L E es s σ' a hr ha
  obtain ⟨r, hrE, hlk, hr'⟩ := hr.declare hsl hun (hother s a) (hrand s a) (by rw [hval]; exact Slotted.scalar a)
    (by rw [hval]; exact (Slotted.ok_iff a).2 ok)
  rw [hval, Slotted.enc_toS] at hr'
  have hm : (SM.step (ρ := ρ) fun s => (f s).map (upd s)) s = .ok () (upd s a) := by simp [SM.step, ha]
  rw [hm]
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk ?_))
  refine Total.of_converges (evalNamed_P ev hf hc) (bindPattern_ident hrE hlk (evalDecls_nil ⟨L, hr'⟩))

/-- A list of `let` or `const` declarations of scalar variables of the innermost scope, which
goes from `sc` to `sc'`, simulates `m`. -/
def SimDecls (Δ : Fn ν) (scs : List (Scope ν)) (kind : DeclKind) (sc : Scope ν)
    (decls : List (Pattern × Option Expr)) (m : σ → Option σ) (sc' : Scope ν) : Prop :=
  ∀ L E es s st s', RepL Δ L (E :: es) (sc :: scs) s st → m s = some s' →
    Total (evalDecls · E kind decls) ⟨fun _ st' => Rep Δ (E :: es) (sc' :: scs) s' st', fun _ _ => False⟩ st

omit [DecidableEq ν] in
theorem simDecls_nil {scs : List (Scope ν)} {kind : DeclKind} {sc : Scope ν} :
    SimDecls (σ := σ) Δ scs kind sc [] (fun s => some s) sc := by
  intro L E es s st s' hr hm
  cases hm
  exact evalDecls_nil ⟨L, hr⟩

theorem simDecls_cons {α : Type} [Slotted α] {scs : List (Scope ν)} {kind : DeclKind} (hk : kind ≠ .var)
    {sc : Scope ν} {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {f : σ → Option α}
    (he : SimPure Δ (sc :: scs) e f) (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c)
    {rest : List (Pattern × Option Expr)} {m : σ → Option σ} {sc' : Scope ν}
    (hrest : SimDecls Δ scs kind (sc.initSlot sl.var) rest m sc') :
    SimDecls Δ scs kind sc ((.ident (VarNames.name sl.var), some e) :: rest)
      (fun s => (f s).bind fun a => m (upd s a)) sc' := by
  intro L E es s st s' hr hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨a, ha, hm⟩ := hm
  obtain ⟨ev, ok⟩ := he L E es s st a hr ha
  obtain ⟨r, hrE, hlk, hr'⟩ := hr.declare hsl hun (hother s a) (hrand s a) (by rw [hval]; exact Slotted.scalar a)
    (by rw [hval]; exact (Slotted.ok_iff a).2 ok)
  rw [hval, Slotted.enc_toS] at hr'
  refine evalDecls_cons hk ?_
  exact Total.of_converges (evalNamed_P ev hf hc) (bindPattern_ident hrE hlk (hrest L E es _ _ s' hr' hm))

omit [DecidableEq ν] in
/-- A declaration list. -/
theorem sim_decls {scs : List (Scope ν)} {kind : DeclKind} {sc sc' : Scope ν}
    {decls : List (Pattern × Option Expr)} {m : σ → Option σ} (h : SimDecls Δ scs kind sc decls m sc')
    (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs) (.decl kind decls) (SM.step m) (sc' :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  have hm : (SM.step (ρ := ρ) m) s = .ok () s' := by simp [SM.step, hs']
  rw [hm]
  exact evalStmt_labeled (evalLabeled_decl (h L E es s st s' hr hs'))

end blocks

/-! ## Loops -/

section loops

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

/-- `while (c) b` with the measure `μ`. -/
theorem sim_whileC {c : Expr} {f : σ → Option Bool} (hc : SimC Δ scs c f) {body : Stmt}
    {mb : SM σ ρ Unit} (hb : Sim Δ scs body mb scs (· = scs)) (μ : σ → Nat) :
    Sim Δ scs (.while c body) (SM.whileLoop [] μ (SM.lift f) mb) scs (· = scs) := by
  intro E es s₀ σ₀ hr₀ hns₀
  let R := SM.whileLoop [] μ (SM.lift f) mb s₀
  let Q := outPost Δ (E :: es) scs (· = scs) R
  let I : Nat → State → Prop := fun n st => ∃ s, μ s = n ∧ Rep Δ (E :: es) scs s st ∧
    SM.whileLoop [] μ (SM.lift f) mb s = R
  refine evalStmt_labeled (evalLabeled_while (evalWhile_rule (Q := Q) I ?_ (μ s₀) σ₀ ⟨s₀, rfl, hr₀, rfl⟩))
  intro n st ⟨s, hn, ⟨L, hr⟩, hR⟩
  have hR' := hR
  rw [SM.whileLoop_eq] at hR'
  cases hf : f s with
  | none => simp [SM.lift, hf] at hR'; exact absurd hR'.symm hns₀
  | some b =>
    refine Total.mono (hc L E es s st b hr hf) (fun v st ⟨hv, hr⟩ => ?_) (fun _ _ h => h.elim)
    dsimp only
    rw [hv]
    simp only [SM.lift, hf] at hR'
    cases b
    · simp only at hR'
      show (outPost Δ (E :: es) scs (· = scs) R).normal st
      rw [← hR']; exact ⟨L, hr⟩
    · simp only at hR'
      have hnb : mb s ≠ .stuck := by
        intro e; rw [e] at hR'; exact hns₀ (by simp [SM.afterBody] at hR'; exact hR'.symm)
      refine Total.mono (hb E es s st ⟨L, hr⟩ hnb) (fun cpl st' hcpl => ?_) (fun v st' hv => ?_)
      · cases hm : mb s with
        | stuck => exact absurd hm hnb
        | ok u s₂ =>
          rw [hm] at hcpl hR'
          simp only [SM.afterBody] at hR'
          split at hR'
          · rename_i hlt
            cases cpl <;> simp only [outPost, StmtPost.post] at hcpl ⊢
            exact ⟨μ s₂, hn ▸ hlt, s₂, rfl, hcpl, hR'⟩
          · exact absurd hR'.symm hns₀
        | brk l s₂ =>
          rw [hm] at hcpl hR'
          cases l with
          | none =>
            cases cpl <;> simp only [outPost, StmtPost.post] at hcpl ⊢
            obtain ⟨hl, x, hx, hrep⟩ := hcpl
            rw [hx] at hrep
            subst hl
            simp only [SM.afterBody] at hR'
            show Q.normal st'
            simp only [Q, ← hR', outPost]; exact hrep
          | some l =>
            cases cpl <;> simp only [outPost, StmtPost.post] at hcpl ⊢
            obtain ⟨hl, x, hx, hrep⟩ := hcpl
            rw [hx] at hrep
            subst hl
            simp only [SM.afterBody] at hR'
            show Q.brk _ st'
            simp only [Q, ← hR', outPost]; exact ⟨trivial, scs, rfl, hrep⟩
        | cont l s₂ =>
          rw [hm] at hcpl hR'
          cases l with
          | none =>
            cases cpl <;> simp only [outPost, StmtPost.post] at hcpl ⊢
            obtain ⟨hl, x, hx, hrep⟩ := hcpl
            rw [hx] at hrep
            subst hl
            simp only [SM.afterBody, SM.continues, ↓reduceIte] at hR'
            simp only [StmtPost.loopBody, loopContinues, ↓reduceIte]
            split at hR'
            · rename_i hlt
              exact ⟨μ s₂, hn ▸ hlt, s₂, rfl, hrep, hR'⟩
            · exact absurd hR'.symm hns₀
          | some l =>
            cases cpl <;> simp only [outPost, StmtPost.post] at hcpl ⊢
            obtain ⟨hl, x, hx, hrep⟩ := hcpl
            rw [hx] at hrep
            subst hl
            simp only [SM.afterBody, SM.continues, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at hR'
            simp only [StmtPost.loopBody, loopContinues, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
            show Q.cont _ st'
            simp only [Q, ← hR', outPost]; exact ⟨trivial, scs, rfl, hrep⟩
        | ret r s₂ =>
          rw [hm] at hcpl hR'
          cases cpl <;> simp only [outPost, StmtPost.post] at hcpl ⊢
          simp only [SM.afterBody] at hR'
          show Q.ret _ st'
          simp only [Q, ← hR', outPost]; exact hcpl
      · cases hm : mb s <;> rw [hm] at hv <;> simp only [outPost, StmtPost.post] at hv
        · rw [hm] at hR'
          simp only [SM.afterBody] at hR'
          show Q.throw _ st'
          simp only [Q, ← hR', outPost]; exact hv
        · exact absurd hm hnb

/-- `while (c) b` with the measure `μ`. -/
theorem sim_while {c : Expr} {f : σ → Option Bool} (hc : SimPure Δ scs c f) {body : Stmt}
    {mb : SM σ ρ Unit} (hb : Sim Δ scs body mb scs (· = scs)) (μ : σ → Nat) :
    Sim Δ scs (.while c body) (SM.whileLoop [] μ (SM.lift f) mb) scs (· = scs) :=
  sim_whileC (cond_pure hc) hb μ

end loops

end JS.Shallow
