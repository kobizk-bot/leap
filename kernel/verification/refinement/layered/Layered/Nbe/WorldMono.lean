import Layered.Nbe.Judgments

/-!
# Judgments under World Extension

A world `W'` extends `W` when it keeps every node, source level, level, declaration, native
operation and authorization of `W` and has the same known constants. Every world predicate used by
`Derives` is monotone under extension, and so is `Derives`: a derivation over a term store and
environment stays valid once the store and environment grow.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-- `W'` keeps everything `W` knows. -/
structure WorldExtends (W W' : World) : Prop where
  node : ∀ e n, W.node e = some n → W'.node e = some n
  srcLevel : ∀ l u, W.srcLevel l = some u → W'.srcLevel l = some u
  level : ∀ l u, W.level l = some u → W'.level l = some u
  decl : ∀ n d, W.decl n = some d → W'.decl n = some d
  known : W'.known = W.known
  natOp : ∀ n op, W.natOp n = some op → W'.natOp n = some op
  authorized : ∀ n, W.authorized n → W'.authorized n

namespace WorldExtends

variable {W W' W'' : World}

theorem refl (W : World) : WorldExtends W W :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, fun _ _ h => h, fun _ h => h⟩

theorem trans (h₁ : WorldExtends W W') (h₂ : WorldExtends W' W'') : WorldExtends W W'' :=
  ⟨fun e n h => h₂.node e n (h₁.node e n h), fun l u h => h₂.srcLevel l u (h₁.srcLevel l u h),
    fun l u h => h₂.level l u (h₁.level l u h), fun n d h => h₂.decl n d (h₁.decl n d h),
    h₂.known.trans h₁.known, fun n op h => h₂.natOp n op (h₁.natOp n op h),
    fun n h => h₂.authorized n (h₁.authorized n h)⟩

/-- A non-opaque class names a declared row, which the extension keeps. -/
theorem cls (hX : WorldExtends W W') {n : Std.U32} {c : nbe.Class} (h : W.cls n = c)
    (hc : c ≠ .Opaque) : W'.cls n = c := by
  unfold World.cls at h ⊢
  cases hd : W.decl n with
  | none => rw [hd] at h; exact absurd h.symm hc
  | some d => rw [hX.decl _ _ hd, ← h, hd]

end WorldExtends

variable {W W' : World}

theorem mapM_option_mono {α β : Type} {f g : α → Option β} (hfg : ∀ x y, f x = some y → g x = some y) :
    ∀ (l : List α) (ls : List β), l.mapM f = some ls → l.mapM g = some ls
  | [], ls, h => by simpa using h
  | x :: xs, ls, h => by
    rw [List.mapM_cons] at h ⊢
    cases hfx : f x with
    | none => simp [hfx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hfx, hxs] at h
      | some ys =>
        simp only [hfx, hxs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp [hfg x y hfx, mapM_option_mono hfg xs ys hxs]

theorem World.args_mono (hX : WorldExtends W W') {us : expr_ast.universe_args.UniverseArgs}
    {ls : List Lvl} (h : W.args us = some ls) : W'.args us = some ls :=
  mapM_option_mono hX.level _ _ h

namespace World

theorem LevelUsesOnly.mono_world (hX : WorldExtends W W') {l : Std.U32} {ps : List Std.U32}
    (h : W.LevelUsesOnly l ps) : W'.LevelUsesOnly l ps := by
  induction h with
  | zero h1 => exact .zero (hX.srcLevel _ _ h1)
  | param h1 h2 => exact .param (hX.srcLevel _ _ h1) h2
  | succ h1 _ ih => exact .succ (hX.srcLevel _ _ h1) ih
  | max h1 _ _ iha ihb => exact .max (hX.srcLevel _ _ h1) iha ihb
  | imax h1 _ _ iha ihb => exact .imax (hX.srcLevel _ _ h1) iha ihb

theorem ClassIs.mono_world (hX : WorldExtends W W') {n : Std.U32} {c : nbe.Class}
    (h : W.ClassIs n c) : W'.ClassIs n c :=
  ⟨hX.cls h.1 h.2, h.2⟩

theorem ClassFits.mono_world (hX : WorldExtends W W') {n : Std.U32} {c : nbe.Class}
    (h : W.ClassFits n c) : W'.ClassFits n c := by
  rcases h with h | h
  · by_cases hc : c = .Opaque
    · exact .inr hc
    · exact .inl (hX.cls h.symm hc).symm
  · exact .inr h

theorem Known.mono_world (hX : WorldExtends W W') {k : Option Std.U32} {n : Std.U32}
    (h : W.Known k n) : W'.Known k n := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨h.1, by rw [hX.decl _ _ hd]; rfl⟩

theorem ReservedSafe.mono_world (hX : WorldExtends W W') {k : Option Std.U32} {n : Std.U32}
    (h : W.ReservedSafe k n) : W'.ReservedSafe k n := by
  obtain ⟨hk, d, hd, hs⟩ := h
  exact ⟨hk, d, hX.decl _ _ hd, hs⟩

theorem Named.mono_world (hX : WorldExtends W W') {n : Std.U32} {us : List Lvl} {v : CVal}
    (h : W.Named n us v) : W'.Named n us v := by
  obtain ⟨c, hc, hv⟩ := h
  exact ⟨c, hc.mono_world hX, hv⟩

theorem SchemaTypeOne.mono_world (hX : WorldExtends W W') {d : DeclInfo} (h : W.SchemaTypeOne d) :
    W'.SchemaTypeOne d := by
  obtain ⟨hp, l, hn, hl⟩ := h
  exact ⟨hp, l, hX.node _ _ hn, hX.level _ _ hl⟩

theorem SchemaDomain.mono_world (hX : WorldExtends W W') {e u : Std.U32} (h : W.SchemaDomain e u) :
    W'.SchemaDomain e u := by
  obtain ⟨l, hn, hl⟩ := h
  exact ⟨l, hX.node _ _ hn, hX.level _ _ hl⟩

theorem SchemaListType.mono_world (hX : WorldExtends W W') {c e u : Std.U32} {i : Nat}
    (h : W.SchemaListType c e u i) : W'.SchemaListType c e u i := by
  obtain ⟨f, a, us, l, bi, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨f, a, us, l, bi, hX.node _ _ h1, hX.node _ _ h2, World.args_mono hX h3, h4, hX.node _ _ h5, h6⟩

theorem StringTypeSchema.mono_world (hX : WorldExtends W W') {e : Std.U32} (h : W.StringTypeSchema e) :
    W'.StringTypeSchema e := by
  obtain ⟨⟨s, hs⟩, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    k1, d1, s1, k2, d2, s2, k3, d3, s3, k4, d4, s4, k5, d5, s5, k6, d6, s6, k7, d7, s7,
    k8, d8, s8, k9, d9, s9, k10, d10, s10, c1, c2, c3, c4, c5, c6, c7⟩ := h
  obtain ⟨p2, a, b, f, ch, usList, usCh, usStr, e1, e2, e3, e4, e5, e6, e7, e8⟩ := c2
  obtain ⟨p4, a', b', usNat, usCh', f1, f2, f3, f4, f5⟩ := c4
  obtain ⟨u, p5, a5, b5, g1, g2, g3⟩ := c5
  obtain ⟨u6, p6, a6, b6, g4, g5, g6⟩ := c6
  obtain ⟨u7, p7, a71, b71, a72, b72, a73, b73, g7, g8, g9, g10, g11, g12, g13⟩ := c7
  rw [← hX.known] at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  exact ⟨⟨s, hX.node _ _ hs⟩, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    k1, hX.decl _ _ d1, s1, k2, hX.decl _ _ d2, s2, k3, hX.decl _ _ d3, s3, k4, hX.decl _ _ d4, s4,
    k5, hX.decl _ _ d5, s5, k6, hX.decl _ _ d6, s6, k7, hX.decl _ _ d7, s7, k8, hX.decl _ _ d8, s8,
    k9, hX.decl _ _ d9, s9, k10, hX.decl _ _ d10, s10, c1.mono_world hX,
    ⟨p2, a, b, f, ch, usList, usCh, usStr, hX.node _ _ e1, hX.node _ _ e2, hX.node _ _ e3,
      World.args_mono hX e4, hX.node _ _ e5, World.args_mono hX e6, hX.node _ _ e7, World.args_mono hX e8⟩,
    c3.mono_world hX,
    ⟨p4, a', b', usNat, usCh', hX.node _ _ f1, hX.node _ _ f2, World.args_mono hX f3, hX.node _ _ f4,
      World.args_mono hX f5⟩,
    ⟨u, p5, a5, b5, hX.node _ _ g1, g2.mono_world hX, g3.mono_world hX⟩,
    ⟨u6, p6, a6, b6, hX.node _ _ g4, g5.mono_world hX, g6.mono_world hX⟩,
    ⟨u7, p7, a71, b71, a72, b72, a73, b73, hX.node _ _ g7, g8.mono_world hX, hX.node _ _ g9,
      hX.node _ _ g10, hX.node _ _ g11, g12.mono_world hX, g13.mono_world hX⟩⟩

theorem StringWrapper.mono_world (hX : WorldExtends W W') {ol : Std.U32} (h : W.StringWrapper ol) :
    W'.StringWrapper ol := by
  obtain ⟨hk, d, value, hints, dom, body, hd, hkind, hs, hn⟩ := h
  exact ⟨by rw [hX.known]; exact hk, d, value, hints, dom, body, hX.decl _ _ hd, hkind, hs, hX.node _ _ hn⟩

end World

theorem Avoids.mono_world (hX : WorldExtends W W') {e : Std.U32} {i : Nat} (h : Avoids W e i) :
    Avoids W' e i := by
  induction h with
  | bound h1 h2 => exact .bound (hX.node _ _ h1) h2
  | free h1 => exact .free (hX.node _ _ h1)
  | sort h1 => exact .sort (hX.node _ _ h1)
  | const h1 => exact .const (hX.node _ _ h1)
  | nat h1 => exact .nat (hX.node _ _ h1)
  | str h1 => exact .str (hX.node _ _ h1)
  | app h1 _ _ ihf iha => exact .app (hX.node _ _ h1) ihf iha
  | lam h1 _ _ ihd ihb => exact .lam (hX.node _ _ h1) ihd ihb
  | pi h1 _ _ ihd ihb => exact .pi (hX.node _ _ h1) ihd ihb
  | letE h1 _ _ _ iht ihv ihb => exact .letE (hX.node _ _ h1) iht ihv ihb
  | proj h1 _ ihs => exact .proj (hX.node _ _ h1) ihs

theorem PiAvoids.mono_world (hX : WorldExtends W W') {v : CVal} (h : PiAvoids W v) : PiAvoids W' v := by
  cases v <;> simp only [PiAvoids] at h ⊢ <;> exact h.mono_world hX

theorem LamsTo.mono_world (hX : WorldExtends W W') {e b : Std.U32} {k : Nat} (h : LamsTo W e k b) :
    LamsTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ (hX.node _ _ h1) ih

theorem PisTo.mono_world (hX : WorldExtends W W') {e b : Std.U32} {k : Nat} (h : PisTo W e k b) :
    PisTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ (hX.node _ _ h1) ih

theorem AbsentArg.mono_world (hX : WorldExtends W W') {n : Std.U32} {i : Nat} (h : AbsentArg W n i) :
    AbsentArg W' n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨d, value, hints, k, body, t, dom, rest, hX.decl _ _ h1, h2, h3, h4.mono_world hX, h5,
    h6.mono_world hX, h7.mono_world hX, hX.node _ _ h8, h9.mono_world hX⟩

theorem Agree.mono_world (hX : WorldExtends W W') {e : Std.U32} {σ σ' : CEnv} (h : Agree W e σ σ') :
    Agree W' e σ σ' :=
  ⟨h.1, fun i hi => h.2 i (fun ha => hi (ha.mono_world hX))⟩

theorem SameClosure.mono_world (hX : WorldExtends W W') {a b : CVal} (h : SameClosure W a b) :
    SameClosure W' a b := by
  cases a <;> cases b <;> simp only [SameClosure] at h ⊢
  all_goals
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, fun i hi => h3 i (fun ha => hi (ha.mono_world hX)),
      fun i hi => h4 i (fun ha => hi (ha.mono_world hX)), h5⟩

theorem SameHead.mono_world (hX : WorldExtends W W') {a b : CHead} (h : SameHead W a b) :
    SameHead W' a b := by
  cases a <;> cases b <;> simp only [SameHead] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨h1, h2, h3, h4⟩ := h
       exact ⟨h1, h2, h3.mono_world hX, h4.mono_world hX⟩)

theorem NonrecStructure.mono_world (hX : WorldExtends W W') {n : Std.U32} (h : NonrecStructure W n) :
    NonrecStructure W' n := by
  obtain ⟨d, params, ctors, refl, nst, all, res, idx, h1, h2, h3⟩ := h
  exact ⟨d, params, ctors, refl, nst, all, res, idx, hX.decl _ _ h1, h2, h3⟩

theorem NeverZeroOwner.mono_world (hX : WorldExtends W W') {n : Std.U32} (h : NeverZeroOwner W n) :
    NeverZeroOwner W' n := by
  obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, h1, h2, h3, h4⟩ := h
  exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hX.decl _ _ h1, h2, hX.level _ _ h3, h4⟩

theorem ProjectionOwnerSort.mono_world (hX : WorldExtends W W') {n : Std.U32} {b : Bool}
    (h : ProjectionOwnerSort W n b) : ProjectionOwnerSort W' n b := by
  obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, h1, h2, h3, h4⟩ := h
  exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hX.decl _ _ h1, h2, hX.level _ _ h3, h4⟩

theorem NatCtor.mono_world (hX : WorldExtends W W') {k : Nat} {c : CVal} (h : NatCtor W k c) :
    NatCtor W' k c := by
  cases k with
  | zero =>
    obtain ⟨z, h1, h2⟩ := h
    exact ⟨z, by rw [hX.known]; exact h1.mono_world hX, h2.mono_world hX⟩
  | succ k =>
    obtain ⟨s, h1, cls, h2, h3⟩ := h
    exact ⟨s, by rw [hX.known]; exact h1.mono_world hX, cls, h2.mono_world hX, h3⟩

theorem NatZeroV.mono_world (hX : WorldExtends W W') {v : CVal} (h : NatZeroV W v) : NatZeroV W' v := by
  unfold NatZeroV at h ⊢
  split at h <;> (try rw [hX.known]) <;> exact h

theorem NatPredV.mono_world (hX : WorldExtends W W') {v r : CVal} (h : NatPredV W v r) :
    NatPredV W' v r := by
  unfold NatPredV at h ⊢
  split at h <;> (try rw [hX.known]) <;> exact h

theorem NeutralApplication.mono_world (hX : WorldExtends W W') {h : CHead} {args : List CVal} {a : CVal}
    (hn : NeutralApplication W h args a) : NeutralApplication W' h args a :=
  fun n us k h1 h2 h3 => (hn n us k h1 h2 h3).mono_world hX

theorem ProjStuck.mono_world (hX : WorldExtends W W') {s : CVal} {n : Std.U32} {i : Nat}
    (h : ProjStuck W s n i) : ProjStuck W' s n i := by
  unfold ProjStuck at h ⊢
  split at h
  · obtain ⟨d, h1, h2⟩ := h
    exact ⟨d, hX.decl _ _ h1, h2⟩
  all_goals exact h

theorem NativeResult.mono_world (hX : WorldExtends W W') {op : native.Op} {x y : Nat} {r : CVal}
    (h : NativeResult W op x y r) : NativeResult W' op x y r := by
  cases op <;> simp only [NativeResult] at h ⊢ <;> try exact h
  all_goals
    split at h <;> simp only [*, ↓reduceIte] <;>
      (obtain ⟨b, h1, h2⟩ := h; exact ⟨b, by rw [hX.known]; exact h1.mono_world hX, h2.mono_world hX⟩)

theorem TagRel.mono {fits fits' : Std.U32 → nbe.Class → Prop} (hf : ∀ n c, fits n c → fits' n c)
    {k : TagKind} {a b : k.Code} (h : TagRel fits k a b) : TagRel fits' k a b := by
  induction h with
  | neutral _ _ ih1 ih2 => exact .neutral ih1 ih2
  | lam _ ih => exact .lam ih
  | pi _ ih => exact .pi ih
  | lamType _ _ ih1 ih2 => exact .lamType ih1 ih2
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused
  | rigid _ ih => exact .rigid ih
  | loc _ ih => exact .loc ih
  | const h1 h2 => exact .const (hf _ _ h1) (hf _ _ h2)
  | proj _ ih => exact .proj ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | env _ ih => exact .env ih
  | cellsNil => exact .cellsNil
  | none _ ih => exact .none ih
  | some _ _ ih1 ih2 => exact .some ih1 ih2

theorem TagRel.mono_world (hX : WorldExtends W W') {k : TagKind} {a b : k.Code}
    (h : TagRel W.ClassFits k a b) : TagRel W'.ClassFits k a b :=
  h.mono (fun _ _ hc => hc.mono_world hX)

open Lean Elab Tactic Meta in
/-- Transport a side condition of a derivation rule to an extended world: `wm hX h` reads the type of `h`
and applies the one extension lemma for it. -/
elab "wm " hX:term:max h:term:max : tactic => withMainContext do
  let ext ← whnfR (← inferType (← elabTerm hX none))
  let W := ext.getArg! 0
  let ty ← instantiateMVars (← inferType (← elabTerm h none))
  let mentions (e : Expr) : Bool := (e.find? (· == W)).isSome
  let field (e : Expr) : Option Name := e.getAppFn.constName?.filter fun c =>
    c ∈ [``World.node, ``World.srcLevel, ``World.level, ``World.decl, ``World.natOp, ``World.args] &&
      e.getAppNumArgs ≥ 1 && e.getArg! 0 == W
  let head := ty.getAppFn.constName?
  let known := ty.find? fun e => e.isAppOfArity ``World.known 1 && e.getArg! 0 == W
  let tac ← if !mentions ty then `(tactic| exact $h)
    else if let some c := ty.eq?.bind fun (_, lhs, _) => field lhs then
      match c with
      | ``World.node => `(tactic| exact WorldExtends.node $hX _ _ $h)
      | ``World.srcLevel => `(tactic| exact WorldExtends.srcLevel $hX _ _ $h)
      | ``World.level => `(tactic| exact WorldExtends.level $hX _ _ $h)
      | ``World.decl => `(tactic| exact WorldExtends.decl $hX _ _ $h)
      | ``World.natOp => `(tactic| exact WorldExtends.natOp $hX _ _ $h)
      | _ => `(tactic| exact World.args_mono $hX $h)
    else if head == some ``World.authorized then `(tactic| exact WorldExtends.authorized $hX _ $h)
    else if head == some ``TagRel then `(tactic| exact TagRel.mono_world $hX $h)
    else if let some k := known then
      if mentions (ty.replace fun e => if e == k then some (mkConst ``Unit) else none) then
        `(tactic| (rw [WorldExtends.known $hX]; exact ($h).mono_world $hX))
      else `(tactic| (rw [WorldExtends.known $hX]; exact $h))
    else `(tactic| exact ($h).mono_world $hX)
  evalTactic tac

/-- `Derives` is monotone in the world: a derivation stays valid in every extension. -/
theorem Derives.mono_world {W : World} {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    ∀ {W' : World}, WorldExtends W W' → Derives W' Δ f := by
  induction h with
  | bound h1 h2 => intro _ hX; exact .bound (by wm hX h1) (by wm hX h2)
  | free h1 h2 h3 => intro _ hX; exact .free (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | sort h1 h2 h3 => intro _ hX; exact .sort (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | const h1 h2 h3 h4 => intro _ hX; exact .const (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4)
  | nat h1 => intro _ hX; exact .nat (by wm hX h1)
  | str h1 => intro _ hX; exact .str (by wm hX h1)
  | lam h1 h2 h3 => intro _ hX; exact .lam (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | pi h1 h2 h3 => intro _ hX; exact .pi (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | app h1 _ _ _ ih1 ih2 ih3 => intro _ hX; exact .app (by wm hX h1) (ih1 hX) (ih2 hX) (ih3 hX)
  | letE h1 _ _ ih1 ih2 => intro _ hX; exact .letE (by wm hX h1) (ih1 hX) (ih2 hX)
  | proj h1 _ _ ih1 ih2 => intro _ hX; exact .proj (by wm hX h1) (ih1 hX) (ih2 hX)
  | beta _ ih => intro _ hX; exact .beta (ih hX)
  | succLit h1 => intro _ hX; exact .succLit (by wm hX h1)
  | neutralApp h1 => intro _ hX; exact .neutralApp (by wm hX h1)
  | applySpineNil => intro _ hX; exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => intro _ hX; exact .applySpineCons (ih1 hX) (ih2 hX)
  | ctorProjNever h1 h2 h3 h4 h5 => intro _ hX; exact .ctorProjNever (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (by wm hX h5)
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 => intro _ hX; exact .ctorProjChecked (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (ih1 hX) (ih2 hX)
  | neutralProj h1 => intro _ hX; exact .neutralProj (by wm hX h1)
  | strProj _ _ _ ih1 ih2 ih3 => intro _ hX; exact .strProj (ih1 hX) (ih2 hX) (ih3 hX)
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    intro _ hX; exact .strNil (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (by wm hX h5) (by wm hX h6) (by wm hX h7) (ih1 hX) (fun hc => ih2 hc hX)
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hX; exact .strCons (ih1 hX) (by wm hX h2) (by wm hX h3) (by wm hX h4) (by wm hX h5) (by wm hX h6) (by wm hX h7) (ih2 hX) (ih3 hX) (ih4 hX) (ih5 hX) (fun hc => ih6 hc hX)
  | strCtor h1 _ h3 h4 _ ih1 ih2 => intro _ hX; exact .strCtor (by wm hX h1) (ih1 hX) (by wm hX h3) (by wm hX h4) (ih2 hX)
  | stringIO h1 h2 h3 => intro _ hX; exact .stringIO (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | stringFullSchema h1 h2 h3 => intro _ hX; exact .stringFullSchema (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | asNatLit _ ih => intro _ hX; exact .asNatLit (ih hX)
  | asNatZero _ h2 ih => intro _ hX; exact .asNatZero (ih hX) (by wm hX h2)
  | asNatSucc _ h2 _ ih1 ih2 => intro _ hX; exact .asNatSucc (ih1 hX) (by wm hX h2) (ih2 hX)
  | whnfRefl => intro _ hX; exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => intro _ hX; exact .whnfStep (ih1 hX) (ih2 hX)
  | stepLocal _ _ h3 ih1 ih2 => intro _ hX; exact .stepLocal (ih1 hX) (ih2 hX) (by wm hX h3)
  | stepProj _ _ _ ih1 ih2 ih3 => intro _ hX; exact .stepProj (ih1 hX) (ih2 hX) (ih3 hX)
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 => intro _ hX; exact .stepNative (by wm hX h1) (by wm hX h2) (by wm hX h3) (ih1 hX) (ih2 hX) (by wm hX h6)
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 => intro _ hX; exact .stepDelta (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (by wm hX h5) (ih1 hX) (ih2 hX)
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hX; exact .stepIota (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (ih1 hX) (ih2 hX) (ih3 hX) (ih4 hX) (by wm hX h9) (by wm hX h10) (by wm hX h11) (by wm hX h12) (by wm hX h13) (ih5 hX) (by wm hX h15) (ih6 hX) (ih7 hX)
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro _ hX; exact .stepQuot (by wm hX h1) (by wm hX h2) (by wm hX h3) (ih1 hX) (ih2 hX) (by wm hX h6) (ih3 hX) (ih4 hX) (by wm hX h9)
  | iotaPlain => intro _ hX; exact .iotaPlain
  | iotaKLike _ ih => intro _ hX; exact .iotaKLike (ih hX)
  | etaSame => intro _ hX; exact .etaSame
  | etaExpand h1 _ ih => intro _ hX; exact .etaExpand (by wm hX h1) (ih hX)
  | litSame => intro _ hX; exact .litSame
  | litNat h1 => intro _ hX; exact .litNat (by wm hX h1)
  | litStr _ _ ih1 ih2 => intro _ hX; exact .litStr (ih1 hX) (ih2 hX)
  | checkK => intro _ hX; exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .checkPositive (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h4) (by wm hX h5) (by wm hX h6) (by wm hX h7) (ih4 hX) (by wm hX h9) (ih5 hX)
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .checkFamily (ih1 hX) (ih2 hX) (ih3 hX) (ih4 hX) (ih5 hX)
  | quotPositive h1 h2 h3 _ ih => intro _ hX; exact .quotPositive (by wm hX h1) (by wm hX h2) (by wm hX h3) (ih hX)
  | quotFamily _ _ _ ih1 ih2 ih3 => intro _ hX; exact .quotFamily (ih1 hX) (ih2 hX) (ih3 hX)
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hX; exact .kCtor (ih1 hX) (ih2 hX) (by wm hX h3) (by wm hX h4) (by wm hX h5) (by wm hX h6) (by wm hX h7) (by wm hX h8) (ih3 hX) (ih4 hX) (fun hd => ih5 hd hX) (fun hd => ih6 hd hX)
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .structEta (by wm hX h1) (by wm hX h2) (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h6) (by wm hX h7) (h8.imp id (fun ⟨lv, hl, hp⟩ => ⟨lv, hX.level _ _ hl, hp⟩)) (by wm hX h9) (by wm hX h10) (by wm hX h11) (by wm hX h12) (by wm hX h13) (ih4 hX) (ih5 hX)
  | etaNotProp _ ih => intro _ hX; exact .etaNotProp (ih hX)
  | etaProofOnly _ _ ih1 ih2 => intro _ hX; exact .etaProofOnly (ih1 hX) (ih2 hX)
  | etaFieldsDone => intro _ hX; exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => intro _ hX; exact .etaFieldsNext (by wm hX h1) (ih1 hX) (ih2 hX) (ih3 hX)
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 => intro _ hX; exact .proofOnly (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (ih1 hX) (ih2 hX) (ih3 hX)
  | fieldsEnd _ h2 ih => intro _ hX; exact .fieldsEnd (ih hX) h2
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .fieldsStep (ih1 hX) (by wm hX h2) (ih2 hX) (ih3 hX) (by wm hX h5) (by wm hX h6) (ih4 hX) (ih5 hX)
  | instManyNil => intro _ hX; exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 => intro _ hX; exact .instManyCons (ih1 hX) (by wm hX h2) (ih2 hX) (ih3 hX)
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 => intro _ hX; exact .majorPremise (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h4) (ih4 hX)
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => intro _ hX; exact .sameFamily (ih1 hX) (ih2 hX) (by wm hX h3) (ih3 hX)
  | convArgsNil => intro _ hX; exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro _ hX; exact .convArgsCons (fun hd => ih1 hd hX) (fun hd => ih2 hd hX) (ih3 hX)
  | convRefl => intro _ hX; exact .convRefl
  | convCong _ ih => intro _ hX; exact .convCong (ih hX)
  | convStepL _ _ _ ih1 ih2 ih3 => intro _ hX; exact .convStepL (ih1 hX) (fun hd => ih2 hd hX) (fun hd => ih3 hd hX)
  | convStepR _ _ _ ih1 ih2 ih3 => intro _ hX; exact .convStepR (ih1 hX) (fun hd => ih2 hd hX) (fun hd => ih3 hd hX)
  | convWhnfL _ _ _ ih1 ih2 ih3 => intro _ hX; exact .convWhnfL (ih1 hX) (fun hd => ih2 hd hX) (fun hd => ih3 hd hX)
  | convWhnfR _ _ _ ih1 ih2 ih3 => intro _ hX; exact .convWhnfR (ih1 hX) (fun hd => ih2 hd hX) (fun hd => ih3 hd hX)
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro _ hX; exact .convLam (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX) (by wm hX h5) (by wm hX h6) (by wm hX h7) (by wm hX h8)
      (ih5 hX) (ih6 hX) (ih7 hX) (fun hd => ih8 hd hX) (fun hd => ih9 hd hX)
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .convLamNested (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX) (by wm hX h5) (by wm hX h6) (by wm hX h7) (by wm hX h8)
      (ih5 hX) (ih6 hX) (by wm hX h11) (by wm hX h12) (fun hd => ih7 hd hX) (fun hd => ih8 hd hX)
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro _ hX; exact .bodiesTyped (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX)
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .convPi (by wm hX h1) (by wm hX h2) (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX) (by wm hX h7) (by wm hX h8) (by wm hX h9) (by wm hX h10)
      (ih5 hX) (ih6 hX) (fun hd => ih7 hd hX) (fun hd => ih8 hd hX)
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .convPiUnused (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX)
      (ih5 hX) (ih6 hX) (fun hd => ih7 hd hX) (fun hd => ih8 hd hX)
  | convNeutral h1 _ ih => intro _ hX; exact .convNeutral (by wm hX h1) (ih hX)
  | convProj _ _ _ ih1 ih2 ih3 =>
    intro _ hX; exact .convProj (fun hd => ih1 hd hX) (fun hd => ih2 hd hX) (ih3 hX)
  | convStrEq h1 h2 => intro _ hX; exact .convStrEq (by wm hX h1) (by wm hX h2)
  | convNatZero h1 h2 => intro _ hX; exact .convNatZero (by wm hX h1) (by wm hX h2)
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    intro _ hX; exact .convNatPred (by wm hX h1) (by wm hX h2) (fun hd => ih1 hd hX) (fun hd => ih2 hd hX)
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .convProof (by wm hX h1) (by wm hX h2) (ih1 hX) (ih2 hX) (ih3 hX) (fun hd => ih4 hd hX) (fun hd => ih5 hd hX)
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro _ hX; exact .convEta (ih1 hX) (ih2 hX) (by wm hX h3) (ih3 hX) (ih4 hX) (fun hd => ih5 hd hX) (fun hd => ih6 hd hX)
      (by wm hX h8) (by wm hX h9) (by wm hX h10) (by wm hX h11) (by wm hX h12) (ih7 hX) (ih8 hX) (ih9 hX) (ih10 hX)
      (fun hd => ih11 hd hX) (fun hd => ih12 hd hX) (fun hd => ih13 hd hX) (fun hd => ih14 hd hX)
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro _ hX; exact .convEtaR (ih1 hX) (ih2 hX) (by wm hX h3) (ih3 hX) (ih4 hX) (fun hd => ih5 hd hX) (fun hd => ih6 hd hX)
      (by wm hX h8) (by wm hX h9) (by wm hX h10) (by wm hX h11) (by wm hX h12) (ih7 hX) (ih8 hX) (ih9 hX) (ih10 hX)
      (fun hd => ih11 hd hX) (fun hd => ih12 hd hX) (fun hd => ih13 hd hX) (fun hd => ih14 hd hX)
  | convNatL h1 _ ih => intro _ hX; exact .convNatL (by wm hX h1) (ih hX)
  | convNatR h1 _ ih => intro _ hX; exact .convNatR (by wm hX h1) (ih hX)
  | convStrL _ _ _ ih1 ih2 ih3 => intro _ hX; exact .convStrL (ih1 hX) (ih2 hX) (ih3 hX)
  | convStrR _ _ _ ih1 ih2 ih3 => intro _ hX; exact .convStrR (ih1 hX) (ih2 hX) (ih3 hX)
  | convStructEta _ ih => intro _ hX; exact .convStructEta (ih hX)
  | convStructEtaR _ ih => intro _ hX; exact .convStructEtaR (ih hX)
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .convUnit (by wm hX h1) (by wm hX h2) (ih1 hX) (ih2 hX) (by wm hX h5) (by wm hX h6) (by wm hX h7) (by wm hX h8) (by wm hX h9) (by wm hX h10) (by wm hX h11) (ih3 hX) (fun hd => ih4 hd hX) (fun hd => ih5 hd hX)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .etaConv (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (by wm hX h5) (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX) (ih5 hX)
  | etaConvFieldsNil => intro _ hX; exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro _ hX; exact .etaConvFieldsCons (ih1 hX) (fun hd => ih2 hd hX) (fun hd => ih3 hd hX) (ih4 hX)
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .etaConvPartial (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (by wm hX h5) (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX) (ih5 hX)
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hX; exact .etaConvUnderStep (ih1 hX) (by wm hX h2) (ih2 hX) (by wm hX h4) (by wm hX h5) (by wm hX h6) (by wm hX h7) (by wm hX h8) (ih3 hX) (ih4 hX) (ih5 hX) (ih6 hX)
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    intro _ hX; exact .etaConvUnderDone (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (ih1 hX)
  | spinesNil => intro _ hX; exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 => intro _ hX; exact .spinesApp (ih1 hX) (fun hd => ih2 hd hX) (fun hd => ih3 hd hX)
  | spinesProof _ h2 _ ih1 ih2 => intro _ hX; exact .spinesProof (ih1 hX) (by wm hX h2) (ih2 hX)
  | spinesAbsent _ h2 h3 ih => intro _ hX; exact .spinesAbsent (ih hX) (by wm hX h2) (by wm hX h3)
  | sigArg h1 _ _ ih1 ih2 => intro _ hX; exact .sigArg (by wm hX h1) (ih1 hX) (ih2 hX)
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 => intro _ hX; exact .teleHere (ih1 hX) (by wm hX h2) (ih2 hX) (ih3 hX) (by wm hX h5)
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro _ hX; exact .teleNext (by wm hX h1) (ih1 hX) (by wm hX h3) (ih2 hX) (by wm hX h5) (by wm hX h6) (ih3 hX) (ih4 hX)
  | congRefl => intro _ hX; exact .congRefl
  | congClosure h1 => intro _ hX; exact .congClosure (by wm hX h1)
  | congConv _ _ ih1 ih2 => intro _ hX; exact .congConv (fun hd => ih1 hd hX) (fun hd => ih2 hd hX)
  | congOfBody _ ih => intro _ hX; exact .congOfBody (ih hX)
  | congNeutral h1 _ ih => intro _ hX; exact .congNeutral (by wm hX h1) (ih hX)
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .congPi (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX) (by wm hX h5) (by wm hX h6) (by wm hX h7) (by wm hX h8)
      (ih5 hX) (ih6 hX) (fun hd => ih7 hd hX) (fun hd => ih8 hd hX)
  | congArgsNil => intro _ hX; exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => intro _ hX; exact .congArgsCons (fun hd => ih1 hd hX) (fun hd => ih2 hd hX) (ih3 hX)
  | congBodyRefl => intro _ hX; exact .congBodyRefl
  | congBodyClosure h1 => intro _ hX; exact .congBodyClosure (by wm hX h1)
  | congBodyNeutral h1 _ ih => intro _ hX; exact .congBodyNeutral (by wm hX h1) (ih hX)
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    intro _ hX; exact .congBodyProj (fun hd => ih1 hd hX) (fun hd => ih2 hd hX) (ih3 hX)
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .congBodyLam (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX) (by wm hX h5) (by wm hX h6) (by wm hX h7) (by wm hX h8)
      (ih5 hX) (ih6 hX) (fun hd => ih7 hd hX) (fun hd => ih8 hd hX)
  | congBodyPi _ ih => intro _ hX; exact .congBodyPi (ih hX)
  | domLam _ ih => intro _ hX; exact .domLam (ih hX)
  | domPi _ ih => intro _ hX; exact .domPi (ih hX)
  | domLamType => intro _ hX; exact .domLamType
  | constType h1 h2 h3 _ ih => intro _ hX; exact .constType (by wm hX h1) (by wm hX h2) (by wm hX h3) (ih hX)
  | headRigid => intro _ hX; exact .headRigid
  | headLoc => intro _ hX; exact .headLoc
  | headConst h1 h2 h3 _ ih => intro _ hX; exact .headConst (by wm hX h1) (by wm hX h2) (by wm hX h3) (ih hX)
  | headProj _ _ ih1 ih2 => intro _ hX; exact .headProj (ih1 hX) (ih2 hX)
  | inferBound h1 h2 _ ih => intro _ hX; exact .inferBound (by wm hX h1) (by wm hX h2) (ih hX)
  | inferFree h1 h2 h3 => intro _ hX; exact .inferFree (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | inferSort h1 h2 h3 => intro _ hX; exact .inferSort (by wm hX h1) (by wm hX h2) (fun hg => ⟨(h3 hg).1, fun hs => ((h3 hg).2 hs).mono_world hX⟩)
  | inferConst h1 h2 h3 h4 h5 _ ih => intro _ hX; exact .inferConst (by wm hX h1) (by wm hX h2) (by wm hX h3) (by wm hX h4) (fun hg => ⟨(h5 hg).1, (h5 hg).2.1, fun hs j hj => ((h5 hg).2.2 hs j hj).mono_world hX⟩) (ih hX)
  | inferNat h1 h2 h3 => intro _ hX; exact .inferNat (by wm hX h1) (by wm hX h2) (by wm hX h3)
  | inferStr h1 _ ih => intro _ hX; exact .inferStr (by wm hX h1) (ih hX)
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 => intro _ hX; exact .appIOUses (by wm hX h1) (ih1 hX) (ih2 hX) (by wm hX h4) (ih3 hX) (ih4 hX)
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 => intro _ hX; exact .appIOAvoids (by wm hX h1) (ih1 hX) (ih2 hX) (by wm hX h4) (by wm hX h5) (ih3 hX)
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .appFullUses (by wm hX h1) (ih1 hX) (ih2 hX) (by wm hX h4) (ih3 hX) (ih4 hX) (fun hd => ih5 hd hX) (fun hd => ih6 hd hX) (ih7 hX) (ih8 hX)
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hX; exact .appFullAvoids (by wm hX h1) (ih1 hX) (ih2 hX) (by wm hX h4) (ih3 hX) (ih4 hX) (fun hd => ih5 hd hX) (fun hd => ih6 hd hX) (by wm hX h9) (ih7 hX)
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hX; exact .appFullLamClosed (by wm hX h1) (by wm hX h2) (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h6) (by wm hX h7) (ih4 hX) (ih5 hX) (fun hd => ih6 hd hX) (fun hd => ih7 hd hX) (by wm hX h12)
  | inferAgree h1 h2 _ ih => intro _ hX; exact .inferAgree (by wm hX h1) (by wm hX h2) (ih hX)
  | lamIO h1 _ h3 h4 ih => intro _ hX; exact .lamIO (by wm hX h1) (ih hX) (by wm hX h3) (by wm hX h4)
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    intro _ hX; exact .lamFull (by wm hX h1) (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h5) (by wm hX h6) (ih4 hX) (by wm hX h8) (by wm hX h9)
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .inferPi (by wm hX h1) (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h5) (by wm hX h6) (ih4 hX) (ih5 hX)
  | letIO h1 _ _ ih1 ih2 => intro _ hX; exact .letIO (by wm hX h1) (ih1 hX) (ih2 hX)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .letFull (by wm hX h1) (ih1 hX) (ih2 hX) (ih3 hX) (ih4 hX) (fun hd => ih5 hd hX) (fun hd => ih6 hd hX) (ih7 hX) (ih8 hX)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => intro _ hX; exact .inferProj (by wm hX h1) (ih1 hX) (ih2 hX) (ih3 hX)
  | ioOfFull _ ih => intro _ hX; exact .ioOfFull (ih hX)
  | vSortIO => intro _ hX; exact .vSortIO
  | vSortFull h1 => intro _ hX; exact .vSortFull (by wm hX h1)
  | vNat h1 h2 => intro _ hX; exact .vNat (by wm hX h1) (by wm hX h2)
  | vStr _ ih => intro _ hX; exact .vStr (ih hX)
  | vLamIO _ ih => intro _ hX; exact .vLamIO (ih hX)
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 => intro _ hX; exact .vLamFull (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h4) (by wm hX h5) (ih4 hX)
  | vPiIO h1 _ ih => intro _ hX; exact .vPiIO (by wm hX h1) (ih hX)
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 => intro _ hX; exact .vPiFull (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h4) (by wm hX h5) (ih4 hX) (ih5 hX)
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 => intro _ hX; exact .vLamTypeFull (ih1 hX) (ih2 hX) (by wm hX h3) (by wm hX h4) (ih3 hX) (ih4 hX) (ih5 hX)
  | vNeutral _ _ ih1 ih2 => intro _ hX; exact .vNeutral (ih1 hX) (ih2 hX)
  | vtypeVariant h1 _ ih => intro _ hX; exact .vtypeVariant (by wm hX h1) (ih hX)
  | vtypeIOOfFull _ ih => intro _ hX; exact .vtypeIOOfFull (ih hX)
  | spineNil => intro _ hX; exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 => intro _ hX; exact .spineAppIO (ih1 hX) (by wm hX h2) (ih2 hX) (ih3 hX)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hX; exact .spineAppFull (ih1 hX) (by wm hX h2) (ih2 hX) (ih3 hX) (fun hd => ih4 hd hX) (fun hd => ih5 hd hX) (ih6 hX) (ih7 hX)
  | instPi _ ih => intro _ hX; exact .instPi (ih hX)
  | instLamType _ ih => intro _ hX; exact .instLamType (ih hX)
  | levelSort _ ih => intro _ hX; exact .levelSort (ih hX)
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hX; exact .levelPi (ih1 hX) (by wm hX h2) (ih2 hX) (ih3 hX) (by wm hX h5) (by wm hX h6) (ih4 hX) (ih5 hX)
  | levelNeutral _ _ _ ih1 ih2 ih3 => intro _ hX; exact .levelNeutral (ih1 hX) (ih2 hX) (ih3 hX)
  | propSort _ ih => intro _ hX; exact .propSort (ih hX)
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 => intro _ hX; exact .propPi (ih1 hX) (by wm hX h2) (ih2 hX) (by wm hX h4) (by wm hX h5) (ih3 hX) (ih4 hX)
  | propYes _ _ _ h4 ih1 ih2 ih3 => intro _ hX; exact .propYes (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h4)
  | propNo _ _ _ h4 ih1 ih2 ih3 => intro _ hX; exact .propNo (ih1 hX) (ih2 hX) (ih3 hX) (by wm hX h4)
  | propGuardSkip => intro _ hX; exact .propGuardSkip
  | propGuardCheck _ ih => intro _ hX; exact .propGuardCheck (ih hX)
  | projPropIO => intro _ hX; exact .projPropIO
  | projPropDeclared h1 => intro _ hX; exact .projPropDeclared (by wm hX h1)
  | projPropCheck h1 _ ih => intro _ hX; exact .projPropCheck (by wm hX h1) (ih hX)
  | projType _ h2 hs h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hX; exact .projType (ih1 hX) (by wm hX h2) hs (by wm hX h3) (by wm hX h4) (by wm hX h5) (ih2 hX) (ih3 hX) (ih4 hX) (ih5 hX) (ih6 hX) (by wm hX h11) (ih7 hX) (ih8 hX)
  | projFieldsDone => intro _ hX; exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hX; exact .projFieldsUses (by wm hX h1) (ih1 hX) (by wm hX h3) (fun hp => ih2 hp hX) (fun hp => ih3 hp hX) (ih4 hX) (ih5 hX) (ih6 hX)
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 => intro _ hX; exact .projFieldsAvoids (by wm hX h1) (ih1 hX) (by wm hX h3) (by wm hX h4) (ih2 hX) (ih3 hX)
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro _ hX; exact .checkValueBase (ih1 hX) (ih2 hX) (fun hd => ih3 hd hX) (fun hd => ih4 hd hX)
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 => intro _ hX; exact .checkValueLamSame (by wm hX h1) (by wm hX h2) (ih1 hX) (by wm hX h4) (by wm hX h5) (ih2 hX)
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hX; exact .checkValueLamDiff (by wm hX h1) (by wm hX h2) (by wm hX h3) (ih1 hX) (ih2 hX) (ih3 hX) (ih4 hX) (fun hd => ih5 hd hX) (fun hd => ih6 hd hX) (by wm hX h10) (by wm hX h11) (ih7 hX)


end Layered.Nbe
