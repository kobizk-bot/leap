import Layered.Nbe.Physical.InvBatchB
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.Twin.Bodies.L015_1

/-! Shared pure-member combinators for inlined `Engine.guarded` and `Engine.under` blocks. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement

namespace Layered.Nbe.Physical

/-- Pure-member analogue of `guarded_spec` for an inlined `Engine.guarded` `MBody` block. -/
theorem guarded_evalWith_spec {I : Type} {In Out : I → Type} {T : Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {r : core.result.Result T nbe.Fail}
    {call : U32 → MBody pureSignature I In Out (core.result.Result T nbe.Fail × nbe.Engine)}
    (hinv : Inv W G Δ en)
    (h : ((MBody.lift (lift (en.depth.wrapping_add 1#u32))).bind fun d1 =>
      if _ : d1 > en.depth_limit then
        MBody.lift (do
          let d2 ← lift (d1.wrapping_sub 1#u32)
          let (f1, self1) ← ({ en with depth := d2 } : nbe.Engine).fail_depth_limit
          ok (core.result.Result.Err (T := T) f1, self1))
      else
        (call d1).bind fun p =>
          MBody.lift (do
            let d2 ← lift (p.2.depth.wrapping_sub 1#u32)
            ok (p.1, { p.2 with depth := d2 }))).evalWith cc
      ((MBody.lift (lift (en.depth.wrapping_add 1#u32))).bind fun d1 =>
      if _ : d1 > en.depth_limit then
        MBody.lift (do
          let d2 ← lift (d1.wrapping_sub 1#u32)
          let (f1, self1) ← ({ en with depth := d2 } : nbe.Engine).fail_depth_limit
          ok (core.result.Result.Err (T := T) f1, self1))
      else
        (call d1).bind fun p =>
          MBody.lift (do
            let d2 ← lift (p.2.depth.wrapping_sub 1#u32)
            ok (p.1, { p.2 with depth := d2 }))).entry q = ok ((r, en'), rest)) :
    (∃ f, r = .Err f ∧ EnginePost W G Δ en en' G ∧ FailureIn W G Δ en' ()) ∨
    (∃ d1 d2 en2 mid,
      (call d1).evalWith cc (call d1).entry q = ok ((r, en2), mid) ∧
      en' = { en2 with depth := d2 } ∧
      Inv W G Δ { en with depth := d1 }) := by
  obtain ⟨d1, _, h⟩ := bind_lift_ok h
  by_cases hlim : d1 > en.depth_limit
  · replace h := (evalWith_dite_pos hlim).symm.trans h
    obtain ⟨htail, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
    obtain ⟨⟨f1, self1⟩, hfd, htail⟩ := bind_eq_ok htail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
    have hp0 : EnginePost W G Δ en { en with depth := d2 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    exact .inl ⟨f1, rfl, hp0.trans (EnginePost.of_fail_depth_limit hp0.inv hfd),
      FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
  · replace h := (evalWith_dite_neg hlim).symm.trans h
    obtain ⟨⟨r0, en2⟩, mid, hcall, h⟩ := MBody.evalWith_bind_ok h
    obtain ⟨htail, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
    have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    exact .inr ⟨d1, d2, en2, mid, hcall, rfl, hpA.inv⟩

private theorem engine_eq_of_with_d_eq {e₁ e₂ : nbe.Engine} {d₁ d₂ : U32}
    (hwith : ({ e₁ with d := d₁ } : nbe.Engine) = { e₂ with d := d₂ })
    (hd : e₁.d = e₂.d) : e₁ = e₂ ∧ d₁ = d₂ := by
  cases e₁; cases e₂
  simp only [nbe.Engine.mk.injEq] at hwith hd ⊢
  rcases hwith with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, hd, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, h22⟩

/-- Pure-member analogue of `under_spec` for an inlined `Engine.under` `MBody` block. -/
theorem under_evalWith_spec {I : Type} {In Out : I → Type} {T : Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {dom : nbe.V} {D : CVal}
    {r : core.result.Result T nbe.Fail}
    {call : nbe.Engine → U32 → nbe.V → MBody pureSignature I In Out (core.result.Result T nbe.Fail × nbe.Engine)}
    (hinv : Inv W G Δ en) (hD : ReadsVal (EngineRd en) dom D)
    (h : ((MBody.lift (en.fresh en.d dom)).bind fun p =>
      (MBody.lift (lift (p.2.d.wrapping_add 1#u32))).bind fun d1 =>
      (call p.2 d1 p.1).bind fun q0 =>
      MBody.lift (do
        let d2 ← lift (q0.2.d.wrapping_sub 1#u32)
        let b ← core.result.Result.is_err q0.1
        if b = true then do
          let (_, self3) ← nbe.diagnostic.Engine.binder_failure { q0.2 with d := d2 } dom
          ok (q0.1, self3)
        else ok (q0.1, { q0.2 with d := d2 }))).evalWith cc
      ((MBody.lift (en.fresh en.d dom)).bind fun p =>
      (MBody.lift (lift (p.2.d.wrapping_add 1#u32))).bind fun d1 =>
      (call p.2 d1 p.1).bind fun q0 =>
      MBody.lift (do
        let d2 ← lift (q0.2.d.wrapping_sub 1#u32)
        let b ← core.result.Result.is_err q0.1
        if b = true then do
          let (_, self3) ← nbe.diagnostic.Engine.binder_failure { q0.2 with d := d2 } dom
          ok (q0.1, self3)
        else ok (q0.1, { q0.2 with d := d2 }))).entry q = ok ((r, en'), rest)) :
    ∃ G1 en1 x d1 r0 en2 mid,
      EnginePost W G Δ en en1 G1 ∧
      ReadsVal (EngineRd en1) x (.rigidVar en.d.val D) ∧
      G1.handles.val x = G.handles.val dom ∧
      d1.val = en.d.val + 1 ∧
      Inv W G1 Δ { en1 with d := d1 } ∧
      (call en1 d1 x).evalWith cc (call en1 d1 x).entry q = ok ((r0, en2), mid) ∧
      (∀ G2, EnginePost W G1 Δ { en1 with d := d1 } en2 G2 →
        EnginePost W G Δ en en' G2 ∧
        EngineRd en' = EngineRd en2 ∧
        match r0 with
        | .Ok v => r = .Ok v
        | .Err _ => ∃ f, r = .Err f ∧ nbe.diagnostic.Engine.binder_failure { en2 with d := en.d } dom = ok (f, en')) := by
  classical
  obtain ⟨⟨x, en1⟩, hfr, h⟩ := bind_lift_ok h
  obtain ⟨d1, hd1, h⟩ := bind_lift_ok h
  obtain ⟨⟨r0, en2⟩, mid, hcall, h⟩ := MBody.evalWith_bind_ok h
  obtain ⟨htail, -⟩ := MBody.evalWith_lift_ok h
  let inst : core.ops.function.FnOnce Unit (nbe.Engine × nbe.V) ((core.result.Result T nbe.Fail) × nbe.Engine) :=
    ⟨fun _ p => if p = ({ en1 with d := d1 }, x) then ok (r0, en2) else .div⟩
  dsimp only at hd1
  have hunder : nbe.Engine.under inst en dom () = ok (r, en') := by
    unfold nbe.Engine.under
    rw [hfr, bind_ok]
    change Std.bind (lift (en1.d.wrapping_add 1#u32)) _ = _
    rw [hd1, bind_ok]
    change Std.bind (if ({ en1 with d := d1 }, x) = ({ en1 with d := d1 }, x) then ok (r0, en2) else .div) _ = _
    simp only [↓reduceIte, bind_ok]
    exact htail
  obtain ⟨G1, en1', x', d1', r0', en2', hpU, hxR, hGx, hd1Val, hinv1d, hcallEq, hfin⟩ :=
    under_spec hinv hD hunder
  change (if ({ en1' with d := d1' }, x') = ({ en1 with d := d1 }, x) then ok (r0, en2) else .div) = ok (r0', en2') at hcallEq
  split at hcallEq
  · rename_i heq
    obtain ⟨hwith, hxEq⟩ := Prod.mk.inj heq
    subst hxEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcallEq)
    obtain ⟨_, hp1_raw, _, _⟩ := Inv.of_fresh hinv hD hfr
    obtain ⟨hen1Eq, hd1Eq⟩ := engine_eq_of_with_d_eq hwith (hpU.sameD.trans hp1_raw.sameD.symm)
    subst hen1Eq; subst hd1Eq
    exact ⟨G1, en1', x', d1', r0, en2, mid, hpU, hxR, hGx, hd1Val, hinv1d, hcall, hfin⟩
  · exact absurd hcallEq (by simp)

end Layered.Nbe.Physical
