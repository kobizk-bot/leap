import Layered.Check.CtorFieldsWF

/-!
# Constructor Target Indices Read Before Admission

A constructor's target `I_s params indices` is checked only inside the inference of the constructor's whole
type, under rigid binders. This module walks that inference (`ctorRigid_walk`), reads the target's spine
through the former's type (`rigidSpine_read`) and concludes the target indices' well-formedness for the
logical inductive that the constructor's rigid readings correspond to (`CtorRigidMatch`).

Coverage. The reading covers constructors satisfying two syntactic conditions that the kernel does not
check in this form:
- `CtorRigidMatch` reads each parameter binder's domain as the inductive's parameter type itself; the kernel
  only requires the two to be definitionally equal.
- `CtorRecUnused` asks that the binders after a recursive field and the target do not mention that field;
  the kernel checks the independence of later fields after exposing their heads.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv SubstEquiv)

namespace Layered.Check

/-- The substitution a rigid constructor walk reads its binders through: a kept binder (`true`) becomes the
next variable of the context, a skipped one (`false`) a placeholder. -/
inductive FrameSub {ζ : Sigs} {ℓ : Nat} : List Bool → {len n : Nat} → Subst ζ ℓ len n → Prop
  | nil : FrameSub List.nil (Fin.elim0 : Subst ζ ℓ 0 0)
  | keep {bs : List Bool} {len n : Nat} {sub : Subst ζ ℓ len n} :
      FrameSub bs sub → FrameSub (bs ++ [true]) sub.lift
  | skip {bs : List Bool} {len n : Nat} {sub : Subst ζ ℓ len n} :
      FrameSub bs sub → FrameSub (bs ++ [false]) (sub.extend (.sort .zero))

/-- The binders a constructor walk keeps among its first `p`: the `np` parameters and the ordinary fields
(shape `none`) among the field shapes `sh`. -/
def keepBits (np : Nat) (sh : List (Option (U32 × Usize))) (p : Nat) : List Bool :=
  List.replicate (min p np) true ++ (sh.take (p - np)).map (·.isNone)

theorem keepBits_param {np p : Nat} (sh : List (Option (U32 × Usize))) (hp : p < np) :
    keepBits np sh (p + 1) = keepBits np sh p ++ [true] := by
  have h1 : min (p + 1) np = min p np + 1 := by omega
  have h2 : p + 1 - np = 0 := by omega
  have h3 : p - np = 0 := by omega
  simp [keepBits, h1, h2, h3, List.replicate_succ']

theorem keepBits_field {np p : Nat} {sh : List (Option (U32 × Usize))} {o : Option (U32 × Usize)}
    (hp : np ≤ p) (ho : sh[p - np]? = some o) :
    keepBits np sh (p + 1) = keepBits np sh p ++ [o.isNone] := by
  have h1 : min (p + 1) np = min p np := by omega
  have h2 : p + 1 - np = (p - np) + 1 := by omega
  simp [keepBits, h1, h2, List.take_add_one, ho]

theorem frameSub_exists {ζ : Sigs} {ℓ : Nat} (bs : List Bool) :
    ∃ (len n : Nat) (sub : Subst ζ ℓ len n), FrameSub bs sub := by
  induction bs using List.reverseRecOn with
  | nil => exact ⟨0, 0, Fin.elim0, .nil⟩
  | append_singleton bs b ih =>
    obtain ⟨len, n, sub, h⟩ := ih
    cases b
    · exact ⟨len + 1, n, _, .skip h⟩
    · exact ⟨len + 1, n + 1, _, .keep h⟩

theorem frameSub_len {ζ : Sigs} {ℓ : Nat} {bs : List Bool} {len n : Nat} {sub : Subst ζ ℓ len n}
    (h : FrameSub bs sub) : bs.length = len := by
  induction h with
  | nil => rfl
  | keep _ ih => simp [ih]
  | skip _ ih => simp [ih]

theorem localTele_exists {ζ : Sigs} {ℓ : Nat} : ∀ len : Nat, ∃ m, Nonempty (Leap.EndStatement.LocalContext ζ ℓ len m)
  | 0 => ⟨0, ⟨.nil⟩⟩
  | len + 1 => by
    obtain ⟨m, ⟨Ξ⟩⟩ := localTele_exists (ζ := ζ) (ℓ := ℓ) len
    exact ⟨m + 1, ⟨Ξ.snocVar (.sort .zero)⟩⟩

/-- The rigid readings of a physical constructor `ct` with field shapes `sh` correspond to the logical
constructor `(s, c)` of `I`: under any frame the walk over `ct`'s type reads its binders through
(`FrameSub` of the kept binders), whose context is equivalent to the logical one up to that binder, the domain of the `p`-th parameter binder reads as `I`'s `p`-th parameter
type, the domain of the binder holding the `k`-th ordinary field reads as that field's type, and the target's
arguments read as the parameter variables followed by `I`'s target indices. -/
def CtorRigidMatch {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ) (ps : List U32)
    (hnd : ps.Nodup) {ι : IndSig} (I : Inductive ζ₀ ι) (hnl : ι.nlevels = ps.length) (np : Nat)
    (hnp : ι.nparams = np) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ct : inductive.Ctor)
    (sh : List (Option (U32 × Usize))) : Prop :=
  ∀ (rc : RawTerm), RawTermDenotes nodes ct.d.ty rc →
  (∀ (p : Nat) (hp : p < np) (ra rb : RawTerm), rawPiPeel rc p = some (.pi ra rb) →
    ∀ (x : U32), RawTermDenotes nodes x ra →
    ∀ {len n : Nat} (Ξ : Leap.EndStatement.LocalContext ζ₀ ps.length len n) (sub : Subst ζ₀ ps.length len n),
      FrameSub (keepBits np sh p) sub → ∀ (hn : p = n) (Γ : Metalean.Ctx ζ₀ ps.length 0 n),
      CtxEquiv E₀ Ξ.toCtx Γ → SubstEquiv E₀ Γ sub Ξ.letSubst →
      CtxEquiv E₀ Γ (splitTele0 (p := n) (q := np - n) ((ctxRecast hnl hnp I.params).castEnd (by omega))).1 →
      ∃ e' : Expr ζ₀ ps.length len, ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (fun _ => none) x e' ∧
        e'.subst sub = exprRecast rfl hn (Metalean.Ctx.entry (ctxRecast hnl hnp I.params) (Nat.zero_le p) hp)) ∧
  (∀ (p : Nat) (ra rb : RawTerm) (k : Fin (ι.ctors s c).nfields), rawPiPeel rc p = some (.pi ra rb) →
    np ≤ p → sh[p - np]? = some none → (sh.take (p - np)).countP (·.isNone) = k.val →
    ∀ (x : U32), RawTermDenotes nodes x ra →
    ∀ {len n : Nat} (Ξ : Leap.EndStatement.LocalContext ζ₀ ps.length len n) (sub : Subst ζ₀ ps.length len n),
      FrameSub (keepBits np sh p) sub → ∀ (hkf : ι.nparams + k.val = n) (Γ : Metalean.Ctx ζ₀ ps.length 0 n),
      CtxEquiv E₀ Ξ.toCtx Γ → SubstEquiv E₀ Γ sub Ξ.letSubst →
      CtxEquiv E₀ Γ (ctxRecast hnl hkf (I.params ++ (I.ctors s c).ordinaryTeleAux k.val k.isLt.le)) →
      ∃ e' : Expr ζ₀ ps.length len, ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (fun _ => none) x e' ∧
        e'.subst sub = exprRecast hnl hkf ((I.ctors s c).ordinary k).type) ∧
  (∀ (rbody : RawTerm), rawPiPeel rc (np + sh.length) = some rbody →
    (RawTerm.spine rbody).2.length = ι.nparams + ι.nindices s ∧
    ∀ (j : Nat) (hj : j < (RawTerm.spine rbody).2.length) (x : U32),
      RawTermDenotes nodes x ((RawTerm.spine rbody).2[j]) →
    ∀ {len n : Nat} (Ξ : Leap.EndStatement.LocalContext ζ₀ ps.length len n) (sub : Subst ζ₀ ps.length len n),
      FrameSub (keepBits np sh (np + sh.length)) sub → ∀ (hn : ι.nparams + (ι.ctors s c).nfields = n)
      (Γ : Metalean.Ctx ζ₀ ps.length 0 n),
      CtxEquiv E₀ Ξ.toCtx Γ → SubstEquiv E₀ Γ sub Ξ.letSubst →
      CtxEquiv E₀ Γ (ctxRecast hnl hn (I.params ++ (I.ctors s c).ordinaryTele)) →
      ∃ e' : Expr ζ₀ ps.length len, ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (fun _ => none) x e' ∧
        (∀ hjn : j < n, j < np → e'.subst sub = .var ⟨j, hjn⟩) ∧
        (∀ i : Fin (ι.nindices s), j = np + i.val →
          e'.subst sub = exprRecast hnl hn ((I.ctors s c).targetIndices i)))

/-- The binders after a recursive field of a physical constructor `ct` with field shapes `sh` and the
constructor's target do not mention that field. -/
def CtorRecUnused (nodes : Nat → Option expr_ast.Node) (np : Nat) (ct : inductive.Ctor)
    (sh : List (Option (U32 × Usize))) : Prop :=
  ∀ (rc : RawTerm), RawTermDenotes nodes ct.d.ty rc →
  ∀ (p : Nat) (ra rb : RawTerm), rawPiPeel rc p = some (.pi ra rb) → np ≤ p →
    (∃ y, sh[p - np]? = some (some y)) → ¬ rb.Occurs 0

/-- The universe arguments of a constant whose level handles evaluate to a declaration's parameter levels
read as that declaration's level parameters. -/
theorem args_paramLevels {en : nbe.Engine} {ps : List U32} {lvls : List U32}
    (hlv : List.Forall₂ (LvlEval (arenaCell en.t.u.levels)) lvls (paramLevels ps))
    (us : expr_ast.universe_args.UniverseArgs) (lsC : List Lvl)
    (hus : Leap.EndStatement.UniverseArgs.toList us = lvls) (hargs : (engineWorld en).args us = some lsC) :
    List.Forall₂ (LvlDenotes ps) lsC (List.ofFn (Level.param (ℓ := ps.length))) := by
  have hmap : ∀ (xs : List U32) (ys zs : List Lvl), xs.mapM (engineWorld en).level = some ys →
      List.Forall₂ (LvlEval (arenaCell en.t.u.levels)) xs zs → ys = zs := by
    intro xs
    induction xs with
    | nil => intro ys zs h hz; cases hz; simpa using h.symm
    | cons x xs ih =>
      intro ys zs h hz
      cases hz with
      | cons hx hxs =>
        rw [List.mapM_cons] at h
        cases hu : (engineWorld en).level x with
        | none => simp [hu] at h
        | some u =>
          cases hr : xs.mapM (engineWorld en).level with
          | none => simp [hu, hr] at h
          | some ys' =>
            simp [hu, hr] at h
            subst h
            rw [LvlEval.functional (engineWorld_level.mp hu) hx, ih ys' _ hr hxs]
  unfold World.args at hargs
  rw [hus] at hargs
  rw [hmap lvls lsC _ hargs hlv]
  rw [List.forall₂_iff_get]
  refine ⟨by simp [paramLevels], fun i hi _ => ?_⟩
  simp only [paramLevels, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  intro ν φ hφ
  have hi' : i < ps.length := by simp [paramLevels] at hi; exact hi
  exact hφ ⟨i, hi'⟩

/-- Opening a term by free variables keeps the constant at the head of its spine. -/
theorem spine_head_const_of_substBlock {nm : U32} {us : List U32} {args : List RawTerm}
    (hargs : ∀ a ∈ args, ∃ q, a = .free q) :
    ∀ (r : RawTerm) (d : Nat), (RawTerm.spine (r.substBlock args d)).1 = .const nm us →
      (RawTerm.spine r).1 = .const nm us
  | .app f a, d, h => by
    simp only [RawTerm.substBlock, RawTerm.spine] at h ⊢
    exact spine_head_const_of_substBlock hargs f d h
  | .bound i, d, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [RawTerm.spine] at h
    · split at h
      · obtain ⟨q, hq⟩ := hargs _ (List.getElem_mem _)
        rw [hq] at h
        simp [RawTerm.shift, RawTerm.spine] at h
      · simp [RawTerm.spine] at h
  | .const _ _, _, h => by simpa [RawTerm.substBlock, RawTerm.spine] using h
  | .free _, _, h | .sort _, _, h | .lam _ _, _, h | .pi _ _, _, h
  | .letE _ _ _, _, h | .proj _ _ _, _, h | .natLit _, _, h | .strLit _, _, h => by
    simp [RawTerm.substBlock, RawTerm.spine] at h

/-- A field step of a constructor walk appends exactly one shape. -/
theorem ctorStep_field_shape {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {s : CtorWalkState} {a x : U32} {s' : CtorWalkState}
    (h : CtorStep rows W T Δ ckF np ps ul .Positive inds lvls s a x s') (hnp : np.val ≤ s.1.length) :
    ∃ o, s'.2.2.val = s.2.2.val ++ [o] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, harg⟩ := h
  obtain ⟨-, -, -, -, -, hpos⟩ := harg.2 hnp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcase⟩ := hpos rfl
  rcases hcase with ⟨-, hsh, -⟩ | ⟨_, _, _, _, _, -, hsh, -, -, -, -⟩
  · exact ⟨_, hsh⟩
  · exact ⟨_, hsh⟩

/-- A parameter step of a constructor walk keeps the shapes. -/
theorem ctorStep_param_shape {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {s : CtorWalkState} {a x : U32} {s' : CtorWalkState}
    (h : CtorStep rows W T Δ ckF np ps ul .Positive inds lvls s a x s') (hnp : s.1.length < np.val) :
    s'.2.2 = s.2.2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, harg⟩ := h
  exact (harg.1 hnp).2.2.1

theorem ctorStep_locals {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {s : CtorWalkState} {a x : U32} {s' : CtorWalkState}
    (h : CtorStep rows W T Δ ckF np ps ul .Positive inds lvls s a x s') :
    s'.1.length = s.1.length + 1 := by
  obtain ⟨_, q, _, _, h1, _⟩ := h
  rw [h1]; simp

/-- The parameters of a constructor walk end at the recast parameter telescope of `I`. -/
theorem params_end_ctxEquiv {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ np m : Nat} (hnl : ι.nlevels = ℓ)
    (hnp : ι.nparams = np) (P : Metalean.Ctx ζ ι.nlevels 0 ι.nparams) (hm : m = np)
    (Γ : Metalean.Ctx ζ ℓ 0 m) (hk : ι.nparams + 0 = m)
    (h : CtxEquiv E Γ (splitTele0 (p := m) (q := np - m) ((ctxRecast hnl hnp P).castEnd (by omega))).1) :
    CtxEquiv E Γ (ctxRecast hnl hk P) := by
  subst hm
  rw [splitTele0_self] at h
  subst hnl hnp
  exact h

/-- **Target indices from the constructor type's inference.** The rigid walk over the constructor type's
inference reaches its target `I_s params indices` in a frame equivalent to `I`'s constructor context; the
target's spine read through the former's type, which reads as `I`'s parameter and index telescope, types the
target indices that the arguments correspond to. -/
theorem ctorTarget_idxWF {rows : U32 → Option env.Decl} {W : World} {g : GenContextC} {T : LocalTable}
    {Δ Δc : Ctx} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S) (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hnd : ∀ u : U32, W.node u = termCell ckF.en.t.scope u.val)
    (hLnd : L.nodes = termCell ckF.en.t.scope)
    {ct : inductive.Ctor} {xs : List U32} {sF : CtorWalkState} {ef : U32}
    (hct : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δc ckF np ps ul .Positive inds lvls)
      ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) ct.d.ty xs sF ef)
    (hnpF : np.val ≤ sF.1.length)
    {τ : CVal} (hInf : Derives W Δ (.infer .full CEnv.empty ct.d.ty τ))
    {rc : RawTerm} (hrc : RawTermDenotes (termCell ckF.en.t.scope) ct.d.ty rc)
    {ι : IndSig} (I : Inductive L.ζ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hnl : ι.nlevels = L.ps.length) (hnp : ι.nparams = np.val)
    (hM : CtorRigidMatch L.B L.nodes L.srcLevels L.ps L.hnodup I hnl np.val hnp s c ct sF.2.2.val)
    (hNF : sF.2.2.val.countP (·.isNone) = (ι.ctors s c).nfields)
    (hRecU : CtorRecUnused L.nodes np.val ct sF.2.2.val)
    {nI : U32} {usL : List U32}
    (hhead : ∀ rbody, RawTermDenotes L.nodes ef rbody → (RawTerm.spine rbody).1 = .const nI usL)
    {dI : DeclInfo} (hdI : W.decl nI = some dI) (hdIp : dI.params = L.ps)
    (hdIC : CleanTerm (maskWorld W S) S (fun _ => False) dI.ty)
    (hHeadLv : ∀ (us : expr_ast.universe_args.UniverseArgs) (lsC : List Lvl),
      Leap.EndStatement.UniverseArgs.toList us = usL → W.args us = some lsC →
      List.Forall₂ (LvlDenotes L.ps) lsC (List.ofFn (Level.param (ℓ := L.ps.length))))
    (ty' : Expr L.ζ L.ps.length 0)
    (hty'D : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) dI.ty ty')
    (hty'P : ExprProjTeleOK L.E L.B L.nodes dI.ty ty')
    {lv₀ : Level L.ps.length}
    (hty'Eq : L.E[.nil] ⊢ ty' ≡ Metalean.Ctx.pi (.sort lv₀) (ctxRecast hnl rfl (I.params ++ I.indices s)) typ)
    (hPI : TeleWF L.E (fun _ => True) .nil I.params) (hXI : TeleWF L.E (fun _ => True) I.params (I.indices s)) :
    I.IdxWF L.E (I.params ++ (I.ctors s c).ordinaryTele) s Level.param (fun p => .var ⟨p.val, by omega⟩)
      (I.ctors s c).targetIndices := by
  let W₀ := maskWorld W S
  let F : Nat → Prop := fun _ => False
  let Δ₀ : Ctx := { Δ with locals := fun _ => none }
  have hLocSub : LocalsSubClosed W₀ S F Δ₀ Δ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
  have hCtx : ∀ c, CCtxNames W₀.node Δ₀ c → S c = false := fun c ⟨_, _, h, _⟩ => by simp [Δ₀] at h
  have hkm₀ : GenKnownMatch W₀ g := GenKnownMatch.maskWorld S hkm
  have hnd₀ : ∀ u : U32, W₀.node u = L.nodes u.val := fun u => by rw [hSubW.node_eq, hnd, hLnd]
  have hrcL : RawTermDenotes L.nodes ct.d.ty rc := by rw [hLnd]; exact hrc
  obtain ⟨hPar, hOrd, hTgt⟩ := hM rc hrcL
  let P' : Metalean.Ctx L.ζ L.ps.length 0 np.val := ctxRecast hnl hnp I.params
  let Q : CtorWalkState → U32 → (n len : Nat) → Metalean.Ctx L.ζ L.ps.length 0 n →
      Leap.EndStatement.LocalContext L.ζ L.ps.length len n → (U32 → Option (Var len)) → Subst L.ζ L.ps.length len n → Prop :=
    fun st e n len Γ _ φ sub =>
      φ = (fun _ => none) ∧ st.2.2.val.length = st.1.length - np.val ∧
      FrameSub (keepBits np.val sF.2.2.val st.1.length) sub ∧
      (∃ r, RawTermDenotes L.nodes e r ∧ rawPiPeel rc st.1.length = some r) ∧
      (∀ hle : st.1.length ≤ np.val, ∃ hn : n = st.1.length,
        CtxEquiv L.E Γ (splitTele0 (p := n) (q := np.val - n) (P'.castEnd (by omega))).1) ∧
      (np.val ≤ st.1.length → ∃ (hr : st.2.2.val.countP (·.isNone) ≤ (ι.ctors s c).nfields)
          (hk : ι.nparams + st.2.2.val.countP (·.isNone) = n),
        CtxEquiv L.E Γ (ctxRecast hnl hk (I.params ++ (I.ctors s c).ordinaryTeleAux _ hr)))
  have hW : ∀ (e : U32) x, L.nodes e.val = some x → W.node e = some x := fun e x h => by
    rw [hnd, ← hLnd]; exact h
  -- the shape of the final state at a field step
  have hShapeAt : ∀ (st st' : CtorWalkState) (b : U32) (xs' : List U32) (o : Option (U32 × Usize)),
      CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δc ckF np ps ul .Positive inds lvls) st' b xs' sF ef →
      st'.2.2.val = st.2.2.val ++ [o] → st.2.2.val.length = st.1.length - np.val → np.val ≤ st.1.length →
      ∃ t, sF.2.2.val = st.2.2.val ++ o :: t ∧ sF.2.2.val[st.1.length - np.val]? = some o := by
    intro st st' b xs' o hrest ho hlen hnpst
    obtain ⟨t, ht⟩ := ctorTele_proj_append (fun st : CtorWalkState => st.2.2.val)
      (fun s a x s' h => ctorStep_shapes_append s a x s' h) hrest
    have hsF : sF.2.2.val = st.2.2.val ++ o :: t := by rw [ht, ho]; simp
    refine ⟨t, hsF, ?_⟩
    rw [hsF, List.getElem?_append_right (by omega)]
    simp [hlen]
  have hwalk := ctorRigid_walk (Q := Q) hSubW hKn hLocSub hkm₀ huns L hL hLps hLu hCtx hnd
    (hKeepClean := by
      intro st st' e' a b x xs' n len Γ Ξ φ sub hc hstep hrest hkeep hQ hctx hsubEq
      obtain ⟨_, hlen, hfs, ⟨r, hr, hpeel⟩, hpre, hpost⟩ := hQ
      obtain ⟨ra, rb, rfl, hra, _⟩ := rawTermDenotes_pi_inv hr (by rw [hLnd]; exact hc)
      have hden : ∃ e', ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) a e' := by
        by_cases hp : st.1.length < np.val
        · obtain ⟨hn, hEqΓ⟩ := hpre hp.le
          obtain ⟨e', he', _⟩ := hPar st.1.length hp ra rb hpeel a hra Ξ sub hfs hn.symm Γ hctx hsubEq hEqΓ
          exact ⟨e', he'⟩
        · have hnpst : np.val ≤ st.1.length := Nat.le_of_not_lt hp
          have hshO : st'.2.2.val = st.2.2.val ++ [none] := hkeep.resolve_left hp
          obtain ⟨hr', hk, hEqΓ⟩ := hpost hnpst
          obtain ⟨t, hsF, hshAt⟩ := hShapeAt st st' b xs' none hrest hshO hlen hnpst
          have hrlt : st.2.2.val.countP (·.isNone) < (ι.ctors s c).nfields := by
            rw [← hNF, hsF, List.countP_append, List.countP_cons]; simp
          have htake : (sF.2.2.val.take (st.1.length - np.val)).countP (·.isNone) =
              st.2.2.val.countP (·.isNone) := by
            rw [hsF, ← hlen]; simp
          obtain ⟨e', he', _⟩ := hOrd st.1.length ra rb ⟨_, hrlt⟩ hpeel hnpst hshAt htake a hra Ξ sub hfs hk
            Γ hctx hsubEq hEqΓ
          exact ⟨e', he'⟩
      obtain ⟨e', he'⟩ := hden
      exact cleanTerm_of_exprDenotes hnd₀ he' (fun _ _ h => by simp at h) hRes (fun _ => hStr))
    (hKeep := by
      intro st st' e' a b x xs' n len Γ Ξ φ sub d' D' lv hc hstep hrest hkeep hQ hctx hsubEq _ hdDen _ hDEq hdAlt
      obtain ⟨hφ, hlen, hfs, ⟨r, hr, hpeel⟩, hpre, hpost⟩ := hQ
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := rawTermDenotes_pi_inv hr (by rw [hLnd]; exact hc)
      have hlen' := ctorStep_locals hstep
      subst hφ
      have hφ' : liftFree (fun _ : U32 => (none : Option (Var len))) = fun _ => none := by
        funext fv; simp [liftFree]
      by_cases hp : st.1.length < np.val
      · have hsh := ctorStep_param_shape hstep hp
        obtain ⟨hn, hEqΓ⟩ := hpre hp.le
        subst hn
        obtain ⟨e₂, he₂, hsub⟩ := hPar st.1.length hp ra rb hpeel a hra Ξ sub hfs rfl Γ hctx hsubEq hEqΓ
        have h1 := hdAlt e₂ he₂
        rw [hsub] at h1
        have hD : L.E[Γ] ⊢ D' ≡ Metalean.Ctx.entry P' (Nat.zero_le _) hp typ :=
          (TypeEq.ofDefEq hDEq).symm.trans (TypeEq.ofDefEq h1)
        have hsnoc : CtxEquiv L.E (Γ.snoc D')
            (splitTele0 (p := st.1.length + 1) (q := np.val - (st.1.length + 1)) (P'.castEnd (by omega))).1 := by
          rw [splitTele0_succ P' st.1.length hp]
          exact .snoc hEqΓ hD
        refine ⟨hφ', by rw [hsh, hlen']; omega, by rw [hlen', keepBits_param _ hp]; exact .keep hfs,
          ⟨rb, hrb, by rw [hlen']; exact rawPiPeel_succ hpeel⟩, fun _ => ⟨hlen'.symm, hsnoc⟩, fun hge => ?_⟩
        have hnil : st.2.2.val = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hsh, hnil]
        exact ⟨Nat.zero_le _, by simp; omega,
          params_end_ctxEquiv hnl hnp I.params (by omega) (Γ.snoc D') _ hsnoc⟩
      · have hnpst : np.val ≤ st.1.length := Nat.le_of_not_lt hp
        have hshO : st'.2.2.val = st.2.2.val ++ [none] := hkeep.resolve_left hp
        obtain ⟨hr', hk, hEqΓ⟩ := hpost hnpst
        obtain ⟨t, hsF, hshAt⟩ := hShapeAt st st' b xs' none hrest hshO hlen hnpst
        have hrlt : st.2.2.val.countP (·.isNone) < (ι.ctors s c).nfields := by
          rw [← hNF, hsF, List.countP_append, List.countP_cons]; simp
        let k : Fin (ι.ctors s c).nfields := ⟨_, hrlt⟩
        have htake : (sF.2.2.val.take (st.1.length - np.val)).countP (·.isNone) = k.val := by
          rw [hsF, ← hlen]; simp [k]
        obtain ⟨e₂, he₂, hsub⟩ := hOrd st.1.length ra rb k hpeel hnpst hshAt htake a hra Ξ sub hfs hk
          Γ hctx hsubEq hEqΓ
        have h1 := hdAlt e₂ he₂
        rw [hsub] at h1
        have hD : L.E[Γ] ⊢ D' ≡ exprRecast hnl hk ((I.ctors s c).ordinary k).type typ :=
          (TypeEq.ofDefEq hDEq).symm.trans (TypeEq.ofDefEq h1)
        have hrank : st'.2.2.val.countP (·.isNone) = st.2.2.val.countP (·.isNone) + 1 := by
          rw [hshO]; simp
        refine ⟨hφ', by rw [hshO, hlen']; simp; omega,
          by rw [hlen', keepBits_field hnpst hshAt]; exact .keep hfs,
          ⟨rb, hrb, by rw [hlen']; exact rawPiPeel_succ hpeel⟩, fun hle => absurd hle (by omega), fun _ => ?_⟩
        rw [hrank]
        refine ⟨hrlt, by omega, ?_⟩
        refine (?_ : CtxEquiv L.E (Γ.snoc D')
          (ctxRecast hnl (by omega) ((I.params ++ (I.ctors s c).ordinaryTeleAux _ hr').snoc
            ((I.ctors s c).ordinary k).type)))
        rw [ctxRecast_snoc hnl hk]
        exact .snoc hEqΓ hD)
    (hSkipAv := by
      intro st st' e' a b x xs' n len Γ Ξ φ sub hc hstep hrest hnp' hrec hQ
      obtain ⟨_, hlen, _, ⟨r, hr, hpeel⟩, _, _⟩ := hQ
      obtain ⟨ra, rb, rfl, _, hrb⟩ := rawTermDenotes_pi_inv hr (by rw [hLnd]; exact hc)
      obtain ⟨o, ho⟩ := ctorStep_field_shape hstep hnp'
      obtain ⟨y, rfl⟩ : ∃ y, o = some y := by
        cases o with
        | none => exact (hrec ho).elim
        | some y => exact ⟨y, rfl⟩
      obtain ⟨_, _, hshAt⟩ := hShapeAt st st' b xs' _ hrest ho hlen hnp'
      exact avoids_of_raw hW hrb 0 (hRecU rc hrcL st.1.length ra rb hpeel hnp' ⟨y, hshAt⟩))
    (hSkip := by
      intro st st' e' a b x xs' n len Γ Ξ φ sub hc hstep hrest hnp' hrec hQ
      obtain ⟨hφ, hlen, hfs, ⟨r, hr, hpeel⟩, _, hpost⟩ := hQ
      obtain ⟨ra, rb, rfl, _, hrb⟩ := rawTermDenotes_pi_inv hr (by rw [hLnd]; exact hc)
      have hlen' := ctorStep_locals hstep
      obtain ⟨o, ho⟩ := ctorStep_field_shape hstep hnp'
      obtain ⟨y, rfl⟩ : ∃ y, o = some y := by
        cases o with
        | none => exact (hrec ho).elim
        | some y => exact ⟨y, rfl⟩
      obtain ⟨_, _, hshAt⟩ := hShapeAt st st' b xs' _ hrest ho hlen hnp'
      subst hφ
      refine ⟨by funext fv; simp [liftFree], by rw [ho, hlen']; simp; omega,
        by rw [hlen', keepBits_field hnp' hshAt]; exact .skip hfs,
        ⟨rb, hrb, by rw [hlen']; exact rawPiPeel_succ hpeel⟩, fun hle => absurd hle (by omega), fun _ => ?_⟩
      obtain ⟨hr', hk, hEqΓ⟩ := hpost hnp'
      have hcnt : st'.2.2.val.countP (·.isNone) = st.2.2.val.countP (·.isNone) := by rw [ho]; simp
      rw [hcnt]
      exact ⟨hr', hk, hEqΓ⟩)
    hct CEnv.empty τ .nil VarMap.empty .nil (fun _ => none) Fin.elim0
    (by
      refine ⟨rfl, by simp [alloc.vec.Vec.new], by simpa [keepBits] using (FrameSub.nil (ζ := L.ζ) (ℓ := L.ps.length)),
        ⟨rc, hrcL, by cases rc <;> rfl⟩, fun _ => ⟨rfl, ?_⟩, fun h0 => ?_⟩
      · rw [ctx_zero_eq_nil (splitTele0 (p := 0) (q := np.val - 0) (P'.castEnd (by omega))).1]
        exact .nil
      · have h0' : np.val = 0 := by simpa using h0
        refine ⟨Nat.zero_le _, by rw [hnp, h0']; rfl, ?_⟩
        rw [ctx_zero_eq_nil (ctxRecast hnl _ _)]
        exact .nil)
    hInf ⟨0, .mk fun _ h => by simp at h⟩ (cleanEnvFor_empty W₀ S F ct.d.ty) .nil .nil
    (fun v => v.elim0) ⟨fun _ _ h => by simp [Δ₀] at h, fun _ _ _ h => by simp [Δ₀] at h⟩ rfl
    ⟨fun _ _ h => by simp at h, fun _ _ h => by simp [VarMap.empty] at h⟩
    (cenvRepOn_empty_of_avoids (fun v => v.elim0) fun i hi => absurd hi (Nat.not_lt_zero _))
  obtain ⟨σF, τF, nF, lenF, ΓF, ρF, ΞF, φF, subF, hQF, hInfF, ⟨kF, hσFB⟩, hσFC, hΓF, hctxF, hsubEqF, hlocF,
    hσFid, hfmF, hσFRep⟩ := hwalk
  obtain ⟨hφF, hlenF, hfsF, ⟨rbody, hrbody, hpeelF⟩, _, hpostF⟩ := hQF
  subst hφF
  have hN : sF.1.length = np.val + sF.2.2.val.length := by omega
  rw [hN] at hpeelF hfsF
  obtain ⟨hargLen, hTgtArgs⟩ := hTgt rbody hpeelF
  obtain ⟨h, args, hsp, hhR, hargsR⟩ := nodeSpine_of_raw hrbody
  rw [hhead rbody hrbody] at hhR
  obtain ⟨us, hhC, hus⟩ : ∃ us, L.nodes h.val = some (.Const nI us) ∧
      Leap.EndStatement.UniverseArgs.toList us = usL := by
    cases hhR with
    | const hc => exact ⟨_, hc, rfl⟩
  have hhW : W.node h = some (.Const nI us) := hW h _ hhC
  have hWn : W.node = fun u : U32 => L.nodes u.val := funext fun u => by rw [hnd, hLnd]
  have hhL : ∀ d b, W.node h ≠ some (.Lam d b) := by intro d b hl; rw [hhW] at hl; cases hl
  obtain ⟨hr', hk', hEqF⟩ := hpostF (by omega)
  have hnF : ι.nparams + (ι.ctors s c).nfields = nF := by rw [← hNF]; exact hk'
  have hΓI := ctxEquiv_ordinaryTele_full I c hnl hNF hr' hk' hnF hEqF
  -- the reading frame restricted to the final environment's rigid levels
  let ρr := ρF.restrictRigid kF
  have hρr : RigidDomBelow ρr.rigid kF := RigidDomBelow.restrict
  have hlocr : LocalsOK W₀ L ΓF ρr Δ₀.locals := hlocF.restrictRigid
  have hσr : CEnvRepOn W₀ L ΓF ρr (maskEnv W₀ S F σF) L.ps L.hnodup lenF Level.param subF
      (fun i => ¬ Avoids W₀ ef i) :=
    cEnvRepOn_frame (ρ₁ := ρF) (ρ₂ := ρr) ((mask_below).2.2 hσFB) rfl (restrictRigid_agree ρF.rigid kF) hσFRep
  -- the target's arguments are clean
  have hargsC : ∀ a ∈ args, CleanTerm W₀ S F a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hj' : j < (RawTerm.spine rbody).2.length := by rw [← hargsR.length_eq]; exact hj
    obtain ⟨e₂, he₂, _⟩ := hTgtArgs j hj' _ (hargsR.get hj hj') ΞF subF hfsF hnF ΓF hctxF hsubEqF hΓI
    exact cleanTerm_of_exprDenotes hnd₀ he₂ (fun _ _ h => by simp at h) hRes (fun _ => hStr)
  -- the head's type reads as the former's type, the Π over `I`'s parameters and indices
  let Xs := ctxRecast hnl rfl (I.params ++ I.indices s)
  let Ph : Expr L.ζ L.ps.length nF → Prop := fun H =>
    L.E[ΓF] ⊢ H ≡ (Metalean.Ctx.pi (.sort lv₀) Xs).subst Fin.elim0 typ
  obtain ⟨u₀, hu₀⟩ := hty'Eq.left
  have hty'Γ : L.E[ΓF] ⊢ ty'.subst Fin.elim0 : .sort u₀ := by
    simpa using hu₀.substitution (SubstEq.nil (Γ := ΓF) (σ₁ := Fin.elim0) (σ₂ := Fin.elim0))
  have hHead : ∀ (σ' : CEnv) (τ₀ : CVal), Derives W Δ (.infer .full σ' h τ₀) → σ'.Below kF → σ'.noSubst = true →
      CleanVal W₀ S F τ₀ ∧ (maskVal W₀ S F τ₀).Below kF ∧ ∃ H, RepC W₀ L ΓF ρr (maskVal W₀ S F τ₀) H ∧
        (∃ u, L.E[ΓF] ⊢ H : .sort u) ∧ Ph H := by
    intro σ' τ₀ hI _ hσ'id
    obtain ⟨σ'', lsC, d, _, hres'', hargs', hd, _, _, _, _, hCT⟩ := derives_inferFull_const_inv hI hhW
    obtain ⟨d', σ₀, hd', _, hRoot, hEv⟩ := derives_constType_inv hCT
    rw [hdI] at hd hd'
    cases hd
    cases hd'
    have hσ''id : σ''.noSubst = true := by rw [hres''.noSubst_eq]; exact hσ'id
    have hsubId := CEnv.subst_of_noSubst hσ''id
    have hunder : lsC.map (·.under σ'') = lsC := by
      have hid : (fun u : Lvl => u.under σ'') = id := funext fun u => funext fun φ => by
        simp [Lvl.under, hsubId]
      rw [hid, List.map_id]
    rw [hunder, hdIp] at hRoot
    obtain ⟨cτ₀, hEv₀⟩ := derives_strengthen_stage1 hSubW hKn hEv hLocSub ⟨cleanEnvFor_of_isRoot hRoot, hdIC⟩
    have ihE : MotiveEval W₀ g Δ₀ (maskEnv W₀ S F σ₀) dI.ty (maskVal W₀ S F τ₀) := derives_sound hkm₀ hEv₀
    have hLE : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.eval (maskEnv W₀ S F σ₀) dI.ty (maskVal W₀ S F τ₀))) L :=
      hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => h.elim cEnvNames_maskEnv_clean (hdIC.1 c))
    have hσ₀Rep := CEnvRepOn.of_isRoot (W := W₀) (Γ := ΓF) (ρ := ρr) L.hnodup
      (maskEnv_isRoot (W₀ := W₀) (S_new := S) (F_ok := F) hRoot)
      (by simp) (hHeadLv us lsC hus hargs') (fun i => ¬ Avoids W₀ dI.ty i)
    have hlsEq : (fun i : Param L.ps.length => (List.ofFn (Level.param (ℓ := L.ps.length)))[i.val]'(by simp)) =
        Level.param := funext fun i => by simp
    have hinst : ty'{fun i : Param L.ps.length => (List.ofFn (Level.param (ℓ := L.ps.length)))[i.val]'(by simp)} =
        ty' := by rw [hlsEq, Expr.instL_param]
    have htyped : L.E[ΓF] ⊢ (ty'{fun i : Param L.ps.length =>
        (List.ofFn (Level.param (ℓ := L.ps.length)))[i.val]'(by simp)}).subst Fin.elim0 : .sort u₀ := by
      rw [hinst]; exact hty'Γ
    obtain ⟨hτB, r, hRep, hEq⟩ := ihE.2 L hLE kF ΓF ρr L.ps L.hnodup 0 .nil (fun _ => none) _ Fin.elim0 ty' hΓF hρr
      hlocr.2 ((mask_below).2.2 (CEnv.Below.of_isRoot hRoot)) (fun _ _ h => by simp at h) hσ₀Rep hty'D hty'P
      ⟨_, htyped⟩
    have hEq' := hEq _ htyped
    rw [hinst] at hEq'
    refine ⟨cτ₀, hτB, r, hRep, ⟨u₀, hEq'.right⟩, ?_⟩
    exact (TypeEq.ofDefEq hEq').symm.trans
      (TypeEq.substitution (SubstEq.nil (Γ := ΓF) (σ₁ := Fin.elim0) (σ₂ := Fin.elim0)) hty'Eq)
  obtain ⟨H, xs', R, hPh, hden, hPA, -⟩ := rigidSpine_read hSubW hKn hLocSub hkm₀ huns L hL hLps hLu hCtx ΓF ρr ΞF
    (fun _ => none) subF hΓF hctxF hsubEqF hρr hlocr hfmF hhL Ph hHead (by rw [hWn]; exact hsp) hInfF hσFB hσFid hσFC hargsC hσr
  have hxsLen : xs'.length = ι.nparams + ι.nindices s := by
    rw [← hden.length_eq, hargsR.length_eq, hargLen]
  let ys := xs'.map (·.subst subF)
  have hpa : PiApps L.E ΓF H (ys.take ι.nparams ++ ys.drop ι.nparams) R := by
    rw [List.take_append_drop]; exact hPA
  have hysLen : ys.length = ι.nparams + ι.nindices s := by simp [ys, hxsLen]
  have hArg : ∀ (j : Nat) (hj : j < xs'.length), ∃ e₂ : Expr L.ζ L.ps.length lenF,
      (∃ T, L.E[ΓF] ⊢ (xs'[j]).subst subF ≡ e₂.subst subF : T) ∧
      (∀ hjn : j < nF, j < np.val → e₂.subst subF = .var ⟨j, hjn⟩) ∧
      (∀ i : Fin (ι.nindices s), j = np.val + i.val →
        e₂.subst subF = exprRecast hnl hnF ((I.ctors s c).targetIndices i)) := by
    intro j hj
    have hja : j < args.length := by rw [hden.length_eq]; exact hj
    have hjr : j < (RawTerm.spine rbody).2.length := by rw [← hargsR.length_eq]; exact hja
    obtain ⟨_, halt⟩ := hden.get hja hj
    obtain ⟨e₂, he₂, hv, hi⟩ := hTgtArgs j hjr _ (hargsR.get hja hjr) ΞF subF hfsF hnF ΓF hctxF hsubEqF hΓI
    exact ⟨e₂, halt e₂ he₂, hv, hi⟩
  refine idxWF_of_piApps L.hE I s (by omega) (I.params ++ (I.ctors s c).ordinaryTele) (I.ctors s c).targetIndices hPI hXI hnl hnF ΓF hΓF
    hΓI hPh hpa (by simp [hysLen]) (by simp [hysLen]) ?_ ?_
  · intro j hj hjn
    have hj' : j < xs'.length := by simp [ys] at hj; omega
    obtain ⟨e₂, ⟨T, hT⟩, hv, _⟩ := hArg j hj'
    refine ⟨T, ?_⟩
    simp only [ys, List.getElem_take, List.getElem_map]
    rw [← hv hjn (by simp [ys] at hj; omega)]
    exact hT
  · intro i hi
    have hj' : ι.nparams + i.val < xs'.length := by omega
    obtain ⟨e₂, ⟨T, hT⟩, _, hti⟩ := hArg (ι.nparams + i.val) hj'
    refine ⟨T, ?_⟩
    simp only [ys, List.getElem_drop, List.getElem_map]
    rw [← hti i (by omega)]
    exact hT


end Layered.Check
