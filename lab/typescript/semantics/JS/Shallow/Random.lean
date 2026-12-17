import JS.Shallow.Alloc
import JS.Number.Random

/-!
# `Math.random`

A model of a function that calls `Math.random`, directly or through its callees, has a random
stream `Rand` in its state (`Vars.rand`): the host's oracle and the position of its next sample.
The representation relates it to the host of the deep state (`HostRep`): the host has the
stream's oracle, at the stream's cursor. `simE_random` simulates `Math.random()`, which draws the
next sample and advances both cursors; `simE_floor` simulates `Math.floor` of an expression with
effects, such as a draw. A call of a function with randomness continues the caller's stream: the
callee starts at the caller's cursor (`HostRep.init`) and the caller resumes at the callee's
(`HostRep.draw`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

set_option maxRecDepth 4000 in
theorem findBuiltin_random :
    findBuiltin "Math.random" = some { name := "Math.random", call := fun _ _ _ _ => Builtins.Math.random } := rfl

/-- The host is not a cell: changing it keeps every cell. -/
theorem Extends.withHost {s : State} (h : HostState) : Extends s { s with host := h } :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem _root_.JS.Logic.World.withHost {s : State} (hw : World s) (h : HostState) : World { s with host := h } :=
  hw.of_extends (Extends.withHost h)
    ⟨fun l o ho => ObjWF.mono (s := s) (Nat.le_refl _) (Nat.le_refl _) (hw.cells.objs l o ho),
     fun e r he => EnvWF.mono (s := s) (Nat.le_refl _) (hw.cells.envs e r he)⟩

/-- A function with randomness starts with the stream of its caller's host. -/
theorem HostRep.init {s : State} {r : Rand} (ho : s.host.randomOracle = r.oracle)
    (hc : s.host.randomCursor = r.cursor) : HostRep s (some r) s := by
  show s.host = { s.host with randomOracle := r.oracle, randomCursor := r.cursor }
  rw [← ho, ← hc]

theorem HostRep.oracle {s₀ st : State} {r : Rand} (h : HostRep s₀ (some r) st) :
    st.host.randomOracle = r.oracle := by
  unfold HostRep at h; rw [h]; rfl

theorem HostRep.cursor {s₀ st : State} {r : Rand} (h : HostRep s₀ (some r) st) :
    st.host.randomCursor = r.cursor := by
  unfold HostRep at h; rw [h]; rfl

/-- After a call with the stream `r'`, the caller's host has the stream `r'`. -/
theorem HostRep.draw {s₀ st : State} {r : Rand} (h : HostRep s₀ (some r) st) (r' : Rand) :
    r'.host st.host = hostOf s₀.host (some r') := by
  unfold HostRep at h
  rw [h]; rfl

section

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- A later world with a shallow state that has the same variables and another random stream. -/
theorem RepL.redraw {L : ν → Loc} {Es : List EnvLoc} {s s' : σ} {st st' : State}
    (h : RepL Δ L Es scs s st) (hv : ∀ y, Vars.val s' y = Vars.val s y) (hw : World st') (hx : Extends st st')
    (hh : HostRep Δ.s₀ (Vars.rand s') st') : RepL Δ L Es scs s' st' := by
  have hfun : Vars.val s' = Vars.val s := funext hv
  have hnest : NestOk Δ L scs s' st' := by
    unfold NestOk; rw [hfun]; exact h.nest.of_objs (h.inner_kept hx.kept)
  have hrecv : RecvOk Δ L scs s' st' := by
    unfold RecvOk; rw [hfun]; exact h.recvOk_kept fun _ _ hd => hd.kept hx.kept
  have hinner : InnerOk Δ L scs s' st' := by
    unfold InnerOk; rw [hfun]; exact h.innerOk_kept hx.obj hx.intrinsics
  have hprotos : ProtosOk Δ L scs s' st' := by
    unfold ProtosOk; rw [hfun]; exact h.protosOk_kept hx.obj
  have hfrozen : FrozenOk Δ L scs s' st' := by
    have := h.frozenOk_kept hx.obj hx.intrinsics
    unfold FrozenOk FrozenAt FrozenSafe at this ⊢; rw [hfun]; exact this
  refine ⟨h.realmWorld, hw, h.realm.trans hx, h.keeps.trans (KeepsBut.of_extends hx), h.realm_s₀, h.fresh,
    h.menv, (h.chain.congr fun sl _ => hv sl.var).extend hx.env, h.nodup, fun x hx' => ?_, fun x hx' ho => ?_,
    fun x y hx' hy ho1 ho2 => ?_, h.pins, fun p hp => ?_, hnest, hrecv, hinner, hprotos, hfrozen, hh⟩
  · rw [hv]; exact h.oks x hx'
  · rw [hv] at ho ⊢
    obtain ⟨hd, h1, h3⟩ := h.objs x hx' ho
    exact ⟨hd.kept hx.kept, h1, h3⟩
  · rw [hv] at ho1 ho2; exact h.distinct x y hx' hy ho1 ho2
  · obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨(hx.obj _ (lt_of_obj? h1)).trans h1, fun x hx' ho => by rw [hv] at ho; exact h3 x hx' ho⟩

/-- `Math.random()`: the next sample of the stream, which advances. -/
theorem simE_random {mo : Loc} (hM : MathEnv Δ.s₀ Δ.menv Δ.realm mo) (hn : "Math" ∉ names scs)
    (get : σ → Rand) (hget : ∀ s, Vars.rand s = some (get s)) (set : σ → Rand → σ)
    (hval : ∀ s r y, Vars.val (set s r) y = Vars.val s y) (hrand : ∀ s r, Vars.rand (set s r) = some r) :
    SimE Δ scs (.call (.member (.ident "Math") "random") [])
      (fun s => some ((get s).next.1, set s (get s).next.2)) := by
  obtain ⟨f, fo, hk, hall⟩ := hM.method (σ := σ) (scs := scs) (m := "random") (by decide)
  intro L E es s st a s' hr hm
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨hb, hfo⟩ := hall hr hn
  obtain ⟨hlm, hf, -⟩ := mathBuiltin_spec hb
  have hhost : st.host = (get s).host Δ.s₀.host := by
    have := hr.host; unfold HostRep at this; rw [hget] at this; exact this
  refine evalExpr_call_member (obj := .ident "Math") (by simpa [evalPure] using hlm) hf ?_
  refine evalArgs_total (evalElems_nil ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, ?_⟩)
  refine callFunction_builtin hfo hk findBuiltin_random
    (Total.of_forall (fun _ => Builtins.Math.random_run st) ⟨?_, trivial, ?_⟩)
  · simp [Enc.enc, Rand.next, hhost, Rand.host]
  · refine hr.redraw (hval s _) (hr.world.withHost _) (Extends.withHost _) ?_
    show _ = hostOf Δ.s₀.host (Vars.rand (set s (get s).next.2))
    rw [hrand]
    simp [hostOf, Rand.host, Rand.next, hhost]

/-- `Math.floor(e)` for an expression `e` with effects. -/
theorem simE_floor {mo : Loc} (hM : MathEnv Δ.s₀ Δ.menv Δ.realm mo) (hn : "Math" ∉ names scs)
    {e : Expr} {m : σ → Option (Number × σ)} (he : SimE Δ scs e m) :
    SimE Δ scs (.call (.member (.ident "Math") "floor") [.expr e])
      (fun s => (m s).map fun p => (p.1.floor, p.2)) := by
  obtain ⟨f, fo, hk, hall⟩ := hM.method (σ := σ) (scs := scs) (m := "floor") (by decide)
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨x, s₁⟩, hx, rfl, rfl⟩ := hm
  obtain ⟨hb, -⟩ := hall hr hn
  obtain ⟨hlm, hf, -⟩ := mathBuiltin_spec hb
  refine evalExpr_call_member (obj := .ident "Math") (by simpa [evalPure] using hlm) hf ?_
  refine evalArgs_total (evalElems_expr (Total.mono (he L E es s st x s₁ hr hx) (fun v st1 ⟨hv, _, hr1⟩ => ?_)
    (fun _ _ h => h.elim)))
  subst hv
  obtain ⟨-, hfo1⟩ := hall hr1 hn
  refine evalElems_nil ⟨⟨f, fo, rfl, hfo1, Or.inr ⟨_, hk⟩⟩, ?_⟩
  exact callFunction_builtin hfo1 hk findBuiltin_floor
    (Total.of_forall (fun _ => run_floor (thisV := .object mo)) ⟨rfl, trivial, hr1⟩)

end

end JS.Shallow
