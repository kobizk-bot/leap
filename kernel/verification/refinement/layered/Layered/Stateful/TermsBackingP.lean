import Layered.Stateful.KeyDispatch
import LeapRefinement.Fixpoint
import Layered.Check.HintUnpacked
import Layered.Check.VerifierLevelP
import Layered.Stateful.CallFrames
import Layered.Check.MapFlat
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun

/-! # Term-store backing and level-map flat preservation on Twin runs

Every returning generated evaluator, term-store, or verifier step on a legal cursor preserves
`TermsBackingFit`: all seven expression arena lease counts and `base.flat.isNone` flags, both hint
interner lease counts, `hints.packed`, monotonicity of `HintBasesUnpacked`, `base_len`, level arena
leases and `base.flat.isNone`, level interner leases, and exact `u.map.base.flat`. Together these
imply `Layered.Stateful.TermsBackingKept t t' ∧ Layered.Session.MapKeep t t'` without any
zero-lease, well-formedness, or unpacked-base premise.
-/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Host Leap.Host.Accessors Leap.Statement Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
open Layered.Check Layered.Stateful Layered.Session
open Lean Elab Tactic Meta Command
open Layered.Stateful.KeyDispatch

set_option autoImplicit false

noncomputable section

namespace Layered.Stateful.BackingKey

abbrev ArenasBackingKey :=
  (Usize × Bool) × (Usize × Bool) × (Usize × Bool) × (Usize × Bool) ×
    (Usize × Bool) × (Usize × Bool) × (Usize × Bool)

def arenasBackingKey (s : scope_backend.Storage) : ArenasBackingKey :=
  ((s.packed.leases, s.packed.base.flat.isNone),
    (s.extra.leases, s.extra.base.flat.isNone),
    (s.level_args.leases, s.level_args.base.flat.isNone),
    (s.wide_masks.leases, s.wide_masks.base.flat.isNone),
    (s.nats.leases, s.nats.base.flat.isNone),
    (s.strs.leases, s.strs.base.flat.isNone),
    (s.free_bounds.leases, s.free_bounds.base.flat.isNone))

abbrev HintsBackingKey := Usize × Usize × Option (alloc.sync.Arc hint_index.HintIndex) × Bool

def hintsBackingKey (h : scope_backend.TermHints) : HintsBackingKey :=
  (h.heads.leases, h.previous.leases, h.packed,
    h.heads.base.flat.isNone && h.previous.base.flat.isNone)

def HintsFit (k : HintsBackingKey) (h : scope_backend.TermHints) : Prop :=
  h.heads.leases = k.1 ∧ h.previous.leases = k.2.1 ∧ h.packed = k.2.2.1 ∧
    (k.2.2.2 = true → HintBasesUnpacked h)

theorem HintsFit.self (h : scope_backend.TermHints) : HintsFit (hintsBackingKey h) h := by
  refine ⟨rfl, rfl, rfl, fun hb => ?_⟩
  simp only [hintsBackingKey, Bool.and_eq_true] at hb
  exact ⟨Option.isNone_iff_eq_none.mp hb.1, Option.isNone_iff_eq_none.mp hb.2⟩

abbrev ScopeBackingKey := ArenasBackingKey × HintsBackingKey × Usize

def scopeBackingKey (s : scope_backend.Storage) : ScopeBackingKey :=
  (arenasBackingKey s, hintsBackingKey s.hints, s.base_len)

def ScopeFit (k : ScopeBackingKey) (s : scope_backend.Storage) : Prop :=
  arenasBackingKey s = k.1 ∧ HintsFit k.2.1 s.hints ∧ s.base_len = k.2.2

theorem ScopeFit.self (s : scope_backend.Storage) : ScopeFit (scopeBackingKey s) s :=
  ⟨rfl, HintsFit.self s.hints, rfl⟩

theorem ScopeFit.of_scopeKey {k : ScopeBackingKey} {s s' : scope_backend.Storage}
    (hk : Layered.Check.HintUnpacked.scopeKey s' = Layered.Check.HintUnpacked.scopeKey s)
    (hs : ScopeFit k s) : ScopeFit k s' := by
  simp only [Layered.Check.HintUnpacked.scopeKey, Prod.mk.injEq] at hk
  obtain ⟨⟨l0, b0⟩, ⟨l1, b1⟩, ⟨l2, b2⟩, ⟨l3, b3⟩, ⟨l4, b4⟩, ⟨l5, b5⟩, ⟨l6, b6⟩,
    ⟨hhL, hhF⟩, ⟨hpL, hpF⟩, hpk, hbl⟩ := hk
  obtain ⟨ha, ⟨h1, h2, h3, h4⟩, hbl0⟩ := hs
  refine ⟨?_, ⟨hhL.trans h1, hpL.trans h2, hpk.trans h3, fun hb =>
    HintBasesUnpacked.of_isNone hhF hpF (h4 hb)⟩, hbl.trans hbl0⟩
  rw [← ha]
  simp only [arenasBackingKey, l0, b0, l1, b1, l2, b2, l3, b3, l4, b4, l5, b5, l6, b6]

abbrev UnivBackingKey :=
  (Usize × Bool) × (Usize × Option (alloc.sync.Arc (storage.FlatMap level_ast.Univ U32)))

def univBackingKey (u : term.Universes) : UnivBackingKey :=
  ((u.levels.leases, u.levels.base.flat.isNone), (u.map.leases, u.map.base.flat))

abbrev TermsBackingKey := ScopeBackingKey × UnivBackingKey

def termsBackingKey (t : term.Terms) : TermsBackingKey :=
  (scopeBackingKey t.scope, univBackingKey t.u)

def TermsFit (k : TermsBackingKey) (t : term.Terms) : Prop :=
  ScopeFit k.1 t.scope ∧ univBackingKey t.u = k.2

theorem TermsFit.self (t : term.Terms) : TermsFit (termsBackingKey t) t :=
  ⟨ScopeFit.self t.scope, rfl⟩

theorem TermsFit.to_kept_map {t t' : term.Terms} (h : TermsFit (termsBackingKey t) t') :
    Layered.Stateful.TermsBackingKept t t' ∧ Layered.Session.MapKeep t t' := by
  obtain ⟨⟨ha, ⟨hdL, pvL, pk, hunp⟩, bl⟩, hu⟩ := h
  simp only [termsBackingKey, scopeBackingKey, arenasBackingKey, hintsBackingKey,
    univBackingKey, Prod.mk.injEq] at ha hdL pvL pk hunp bl hu
  obtain ⟨⟨pL, pF⟩, ⟨eL, eF⟩, ⟨aL, aF⟩, ⟨wL, wF⟩, ⟨nL, nF⟩, ⟨sL, sF⟩, ⟨fL, fF⟩⟩ := ha
  obtain ⟨⟨lL, lF⟩, ⟨mL, mF⟩⟩ := hu
  refine ⟨⟨pL, eL, aL, wL, nL, sL, fL, pF, eF, aF, wF, nF, sF, fF, hdL, pvL, pk, bl, lL, lF, mL,
    congrArg Option.isNone mF, fun hb => hunp ?_⟩, mF⟩
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
  exact hb

/-! ### Prefix helper for `MBody.evalWith` -/

theorem mbody_evalWith_prefix {I α : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    (hcalls : ∀ i x q out rest, calls i x q = .ok (out, rest) → ∃ u, q = u ++ rest)
    (m : MBody pureSignature I In Out α) (f : m.Frame) {q rest : Cursor pureSignature} {a : α}
    (h : m.evalWith calls f q = .ok (a, rest)) : ∃ u, q = u ++ rest := by
  refine repeat_prefix (m.stepWith calls) (fun f q x mid hs => ?_) f q a rest h
  unfold MBody.stepWith at hs
  cases hn : m.next f <;> rw [hn] at hs
  all_goals first
    | exact ⟨[], by rw [pureCore_ok hs]; rfl⟩
    | (obtain ⟨⟨v, mid'⟩, hv, e⟩ := bind_eq_ok hs
       obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 hv
       exact ⟨[_], by rw [(Prod.mk.inj (Result.ok_injective e)).2.symm]; rfl⟩)
    | (obtain ⟨⟨v, mid'⟩, hv, e⟩ := bind_eq_ok hs
       obtain ⟨u, hu⟩ := hcalls _ _ _ _ _ hv
       exact ⟨u, by rw [hu, (Prod.mk.inj (Result.ok_injective e)).2]⟩)
    | simp at hs

/-! ### Key-carrying `Fits` typeclass and proof automation -/

class Fits (α : Type) where
  fits : TermsBackingKey → α → Prop

instance (priority := low) {α : Type} : Fits α := ⟨fun _ _ => True⟩
instance : Fits scope_backend.Storage := ⟨fun k s => ScopeFit k.1 s⟩
instance : Fits term.Terms := ⟨fun k t => TermsFit k t⟩
instance : Fits nbe.Engine := ⟨fun k e => TermsFit k e.t⟩
instance : Fits native.Verifier := ⟨fun k v => TermsFit k v.en.t⟩
instance : Fits check.Checker := ⟨fun k ck => TermsFit k ck.en.t⟩
instance {α β : Type} [Fits α] [Fits β] : Fits (α × β) :=
  ⟨fun k p => Fits.fits k p.1 ∧ Fits.fits k p.2⟩
instance {α β : Type} [Fits α] [Fits β] : Fits (α ⊕ β) :=
  ⟨fun k => Sum.elim (Fits.fits k) (Fits.fits k)⟩
instance {α β : Type} [Fits α] [Fits β] : Fits (α → β) :=
  ⟨fun k f => ∀ x, Fits.fits k x → Fits.fits k (f x)⟩

instance : Fits nbe.Engine.conv_lambdas.closure :=
  ⟨fun k c => Fits.fits k c.2.2.1⟩
instance : Fits nbe.Engine.conv_pis.closure :=
  ⟨fun k c => Fits.fits k c.2.2.1⟩
instance : Fits nbe.Engine.conv_structure_eta.closure :=
  ⟨fun k c => Fits.fits k c.2.2.2.2.2.1⟩

private abbrev RewindArenasTail :=
  verified_arena.Arena (Array U32 2#usize) × verified_arena.Arena U32 × verified_arena.Arena U64 ×
  verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint) ×
  verified_arena.Arena (alloc.sync.Arc String) × verified_arena.Arena (Array U32 2#usize) × Bool

namespace TermsBackingInternal

scoped instance : Fits scope_backend.TermHints := ⟨fun k h => HintsFit k.1.2.1 h⟩
scoped instance : Fits (verified_arena.Arena level_ast.Univ) :=
  ⟨fun k a => (a.leases, a.base.flat.isNone) = k.2.1⟩
scoped instance : Fits (verified_interner.Interner level_ast.Univ U32) :=
  ⟨fun k m => (m.leases, m.base.flat) = k.2.2⟩
scoped instance : Fits term.Universes := ⟨fun k u => univBackingKey u = k.2⟩
scoped instance : Fits RewindArenasTail :=
  ⟨fun k r =>
    ((r.1.leases, r.1.base.flat.isNone),
     (r.2.1.leases, r.2.1.base.flat.isNone),
     (r.2.2.1.leases, r.2.2.1.base.flat.isNone),
     (r.2.2.2.1.leases, r.2.2.2.1.base.flat.isNone),
     (r.2.2.2.2.1.leases, r.2.2.2.2.1.base.flat.isNone),
     (r.2.2.2.2.2.1.leases, r.2.2.2.2.2.1.base.flat.isNone)) = k.1.1.2⟩

private theorem tailOfStorage (k : TermsBackingKey) (s : scope_backend.Storage) (p : RewindArenasTail)
    (held : ScopeFit k.1 s)
    (h0 : p.1.leases = s.extra.leases ∧ p.1.base.flat.isNone = s.extra.base.flat.isNone)
    (h1 : p.2.1.leases = s.level_args.leases ∧ p.2.1.base.flat.isNone = s.level_args.base.flat.isNone)
    (h2 : p.2.2.1.leases = s.wide_masks.leases ∧ p.2.2.1.base.flat.isNone = s.wide_masks.base.flat.isNone)
    (h3 : p.2.2.2.1.leases = s.nats.leases ∧ p.2.2.2.1.base.flat.isNone = s.nats.base.flat.isNone)
    (h4 : p.2.2.2.2.1.leases = s.strs.leases ∧ p.2.2.2.2.1.base.flat.isNone = s.strs.base.flat.isNone)
    (h5 : p.2.2.2.2.2.1.leases = s.free_bounds.leases ∧ p.2.2.2.2.2.1.base.flat.isNone = s.free_bounds.base.flat.isNone)
    : Fits.fits k p := by
  change ((p.1.leases, p.1.base.flat.isNone),
    (p.2.1.leases, p.2.1.base.flat.isNone),
    (p.2.2.1.leases, p.2.2.1.base.flat.isNone),
    (p.2.2.2.1.leases, p.2.2.2.1.base.flat.isNone),
    (p.2.2.2.2.1.leases, p.2.2.2.2.1.base.flat.isNone),
    (p.2.2.2.2.2.1.leases, p.2.2.2.2.2.1.base.flat.isNone)) = k.1.1.2
  have eq := congrArg Prod.snd held.1
  simp only [arenasBackingKey] at eq
  simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  exact eq

end TermsBackingInternal

elab "expose_backing_carrier" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← g.getType
  let ct ← whnf ty.appArg!
  replaceMainGoal [← g.change (mkApp ty.appFn! ct)]

theorem keyBind {I α β : Type} {In Out : I → Type} {o : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {k : TermsBackingKey}
    {fitA : Fits α} {fitB : Fits β}
    {first : MBody pureSignature I In Out α} {next : α → MBody pureSignature I In Out β}
    {q rest : Cursor pureSignature} {out : β}
    (hcalls : ∀ i x q' o' r', calls i x q' = .ok (o', r') → ∃ u, q' = u ++ r')
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (first.bind next).evalWith calls (first.bind next).entry q = .ok (out, rest))
    (head : ∀ x mid, first.evalWith calls first.entry q = .ok (x, mid) → @Fits.fits α fitA k x)
    (tail : ∀ x mid, AllReplies (LegalReply pureClosures o) mid → @Fits.fits α fitA k x →
      (next x).evalWith calls (next x).entry mid = .ok (out, rest) → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨x, mid, front, back⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre⟩ := mbody_evalWith_prefix hcalls first first.entry front
  exact tail x mid (allReplies_suffix (pre ▸ legal)) (head x mid front) back

theorem localHold {I α : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {k : TermsBackingKey} {fitA : Fits α}
    {src : Result α} {q rest : Cursor pureSignature} {out : α}
    (run : (MBody.lift src).evalWith calls (MBody.lift src).entry q = .ok (out, rest))
    (hold : src = .ok out → @Fits.fits α fitA k out) : @Fits.fits α fitA k out :=
  hold (MBody.evalWith_lift_ok run).1

theorem sourceBind {α β : Type} {fitA : Fits α} {fitB : Fits β}
    {k : TermsBackingKey} {src : Result α} {next : α → Result β} {out : β}
    (run : Aeneas.Std.bind src next = .ok out)
    (head : ∀ x, src = .ok x → @Fits.fits α fitA k x)
    (tail : ∀ x, @Fits.fits α fitA k x → next x = .ok out → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨x, hx, ht⟩ := bind_eq_ok run
  exact tail x (head x hx) ht

theorem keyBodyBind {α β : Type} {o : Option InputId} {k : TermsBackingKey}
    {fitA : Fits α} {fitB : Fits β}
    {first : Body pureSignature α} {next : α → Body pureSignature β}
    {q rest : Cursor pureSignature} {out : β}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (first.bind next).eval (first.bind next).entry q = .ok (out, rest))
    (head : ∀ x mid, first.eval first.entry q = .ok (x, mid) → @Fits.fits α fitA k x)
    (tail : ∀ x mid, AllReplies (LegalReply pureClosures o) mid → @Fits.fits α fitA k x →
      (next x).eval (next x).entry mid = .ok (out, rest) → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨x, mid, front, back⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ front
  exact tail x mid (allReplies_suffix (pre ▸ legal)) (head x mid front) back

theorem keyBodyLift {α : Type} {k : TermsBackingKey} {fitA : Fits α}
    {src : Result α} {q rest : Cursor pureSignature} {out : α}
    (run : (Body.lift src).eval (Body.lift src).entry q = .ok (out, rest))
    (hold : src = .ok out → @Fits.fits α fitA k out) : @Fits.fits α fitA k out :=
  hold (body_lift_ok run).1

theorem keyOfBody {I α : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {k : TermsBackingKey} {fitA : Fits α}
    {body : Body pureSignature α} {q rest : Cursor pureSignature} {out : α}
    (run : (MBody.ofBody body).evalWith calls (MBody.ofBody body).entry q = .ok (out, rest))
    (hold : body.eval body.entry q = .ok (out, rest) → @Fits.fits α fitA k out) :
    @Fits.fits α fitA k out :=
  hold (MBody.evalWith_ofBody_ok run)

def UnitBackingSpec {A B : Type} (fitA : Fits A) (fitB : Fits B) (o : Option InputId)
    (_ : Unit) (p : A) (q : Cursor pureSignature) (out : B) (rest : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ rest) ∧
  (AllReplies (LegalReply pureClosures o) q → ∀ k, @Fits.fits A fitA k p → @Fits.fits B fitB k out)

theorem keyUnitBody {A B : Type} {fitA : Fits A} {fitB : Fits B} {o : Option InputId}
    {k : TermsBackingKey}
    {body : Unit → A → MBody pureSignature Unit (fun _ => A) (fun _ => B) B}
    {i : Unit} {args : A} {q rest : Cursor pureSignature} {out : B}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Body.mutual body i args).eval (Body.mutual body i args).entry q = .ok (out, rest))
    (loop : ∀ j p, Leap.Host.Occurrence.MBodySpec (UnitBackingSpec fitA fitB o)
      (UnitBackingSpec fitA fitB o j p) (body j p))
    (held : @Fits.fits A fitA k args) : @Fits.fits B fitB k out :=
  (Body.mutual_spec (spec := UnitBackingSpec fitA fitB o) body loop i args q out rest run).2 legal k held

private partial def hasStructCtor (e : Expr) : Bool :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  if let some n := fn.constName? then
    if n == ``Kernel.scope_backend.Storage.mk || n == ``Kernel.scope_backend.TermHints.mk
        || n == ``Kernel.term.Universes.mk || n == ``Kernel.term.Terms.mk
        || n == ``Prod.mk then true
    else e.getAppArgs.any hasStructCtor
  else
    match e with
    | .app f a => hasStructCtor f || hasStructCtor a
    | _ => false

private partial def shouldTryDeep (e : Expr) : MetaM Bool := do
  if hasStructCtor e then return true
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    return (← shouldTryDeep e.appFn!.appArg!) || (← shouldTryDeep e.appArg!)
  if e.isAppOfArity ``Fits.fits 4 then
    let α ← whnf (e.getArg! 0)
    if α.isAppOfArity ``Sum 2 then
      let val := (e.getArg! 3).consumeMData
      let nm0 := (← whnf (α.getArg! 0)).getAppFn.constName?.getD .anonymous
      let nm1 := (← whnf (α.getArg! 1)).getAppFn.constName?.getD .anonymous
      let isSub (nm : Name) := nm == ``Kernel.scope_backend.Storage || nm == ``Kernel.scope_backend.TermHints
        || nm == ``Kernel.term.Universes || nm == ``Kernel.verified_arena.Arena
        || nm == ``Kernel.verified_interner.Interner || nm == ``RewindArenasTail
      return isSub nm0 || isSub nm1 || hasStructCtor val
    let nm := α.getAppFn.constName?.getD .anonymous
    return nm == ``Kernel.scope_backend.Storage || nm == ``Kernel.scope_backend.TermHints
      || nm == ``Kernel.term.Universes || nm == ``Kernel.verified_arena.Arena
      || nm == ``Kernel.verified_interner.Interner || nm == ``RewindArenasTail
  return false

private partial def collectKeyFactsShallow (e : Expr) (type : Expr) : MetaM (List (Expr × Expr)) := do
  let type := type.consumeMData
  if type.isAppOfArity ``And 2 then
    let l ← collectKeyFactsShallow (mkProj ``And 0 e) type.appFn!.appArg!
    let r ← collectKeyFactsShallow (mkProj ``And 1 e) type.appArg!
    return l ++ r
  if type.isAppOfArity ``Fits.fits 4 then
    let α ← whnf (type.getArg! 0)
    if α.isAppOfArity ``Prod 2 then
      let tyW ← whnf type
      if tyW.isAppOfArity ``And 2 then
        let l ← collectKeyFactsShallow (mkProj ``And 0 e) tyW.appFn!.appArg!
        let r ← collectKeyFactsShallow (mkProj ``And 1 e) tyW.appArg!
        return (e, type) :: (l ++ r)
    else if α.isAppOfArity ``Sum 2 then
      let val := (type.getArg! 3).consumeMData
      if val.isAppOfArity ``Sum.inl 3 then
        let subTy ← mkAppM ``Fits.fits #[type.getArg! 2, val.getArg! 2]
        return (e, type) :: (← collectKeyFactsShallow e subTy)
      else if val.isAppOfArity ``Sum.inr 3 then
        let subTy ← mkAppM ``Fits.fits #[type.getArg! 2, val.getArg! 2]
        return (e, type) :: (← collectKeyFactsShallow e subTy)
  if (← whnf type).isConstOf ``True then return []
  return [(e, type)]

private theorem prodFstEq {α β : Type} {a : α} {b : β} {p : α × β} (h : (a,b) = p) :
    a = p.1 := congrArg Prod.fst h

private theorem prodSndEq {α β : Type} {a : α} {b : β} {p : α × β} (h : (a,b) = p) :
    b = p.2 := congrArg Prod.snd h

private partial def collectKeyFactsDeep (e : Expr) (type : Expr) : MetaM (List (Expr × Expr)) := do
  let type ← whnf type
  if type.isAppOfArity ``And 2 then
    let l ← collectKeyFactsDeep (mkProj ``And 0 e) type.appFn!.appArg!
    let r ← collectKeyFactsDeep (mkProj ``And 1 e) type.appArg!
    return l ++ r
  if let some (_, lhs, rhs) := type.eq? then
    let lhsW ← whnf lhs
    if lhsW.isAppOfArity ``Prod.mk 4 then
      let args := lhsW.getAppArgs ++ #[rhs, e]
      let p1 := mkAppN (mkConst ``prodFstEq) args
      let p2 := mkAppN (mkConst ``prodSndEq) args
      let t1 ← inferType p1
      let t2 ← inferType p2
      let l ← collectKeyFactsDeep p1 t1
      let r ← collectKeyFactsDeep p2 t2
      return (e, type) :: (l ++ r)
  if (← whnf type).isConstOf ``True then return []
  return [(e, type)]

private theorem prodMk_eq {α β : Type} {a : α} {b : β} {p : α × β}
    (h1 : a = p.1) (h2 : b = p.2) : (a, b) = p := Prod.ext h1 h2

private partial def keyProofShallow (facts : List (Expr × Expr)) (prop : Expr) (depth : Nat := 8) :
    MetaM Expr := do
  let prop := prop.consumeMData
  if (← whnf prop).isConstOf ``True then return mkConst ``True.intro
  for (proof, ty) in facts do
    if ← isDefEq ty prop then return proof
  if prop.isAppOfArity ``And 2 then
    let l ← keyProofShallow facts prop.appFn!.appArg! depth
    let r ← keyProofShallow facts prop.appArg! depth
    return mkApp4 (mkConst ``And.intro) prop.appFn!.appArg! prop.appArg! l r
  if prop.isAppOfArity ``Fits.fits 4 then
    let α ← whnf (prop.getArg! 0)
    if α.isAppOfArity ``Prod 2 then
      let propW ← whnf prop
      if propW.isAppOfArity ``And 2 then
        let l ← keyProofShallow facts propW.appFn!.appArg! depth
        let r ← keyProofShallow facts propW.appArg! depth
        return mkApp4 (mkConst ``And.intro) propW.appFn!.appArg! propW.appArg! l r
    else if α.isAppOfArity ``Sum 2 then
      let propW ← whnf prop
      return ← keyProofShallow facts propW depth
  let propW ← whnf prop
  if propW.isConstOf ``True then
    return mkConst ``True.intro
  if let some (_, lhs, rhs) := propW.eq? then
    if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  for (proof, ty) in facts do
    if ← isDefEq ty propW then return proof
  if depth > 0 then
    if propW.isForall then
      return ← withLocalDecl propW.bindingName! propW.binderInfo propW.bindingDomain! fun arg => do
        let hyps ← if ← isProp propW.bindingDomain! then collectKeyFactsShallow arg propW.bindingDomain! else pure []
        let sub ← keyProofShallow (hyps ++ facts) (propW.bindingBody!.instantiate1 arg) (depth - 1)
        mkLambdaFVars #[arg] sub
    for (proof, ty) in facts do
      let tyW ← whnf ty
      unless tyW.isForall do continue
      let saved ← saveState
      try
        let (args, _, output) ← forallMetaTelescopeReducing tyW
        let leaves ← collectKeyFactsShallow (mkAppN proof args) output
        for (candidate, claim) in leaves do
          unless ← isDefEq claim propW do continue
          for arg in args do
            let arg ← instantiateMVars arg
            if arg.isMVar then
              let premise ← instantiateMVars (← inferType arg)
              unless ← isProp premise do throwError "could not infer callback argument"
              arg.mvarId!.assign (← keyProofShallow facts premise (depth - 1))
          let result ← instantiateMVars candidate
          unless result.hasExprMVar do return result
      catch _ => pure ()
      saved.restore
  throwError "could not derive backing key (shallow) in {prop}"

private partial def keyProofDeep (facts : List (Expr × Expr)) (prop : Expr) (depth : Nat := 8) :
    MetaM Expr := do
  let prop ← whnf prop
  if prop.isConstOf ``True then
    return mkConst ``True.intro
  if prop.isAppOfArity ``And 2 then
    let l ← keyProofDeep facts prop.appFn!.appArg! depth
    let r ← keyProofDeep facts prop.appArg! depth
    return mkApp4 (mkConst ``And.intro) prop.appFn!.appArg! prop.appArg! l r
  if let some (_, lhs, rhs) := prop.eq? then
    if ← isDefEq lhs rhs then return ← mkEqRefl lhs
    for (proof, ty) in facts do
      if ← isDefEq ty prop then return proof
    let lhsW ← whnf lhs
    if lhsW.isAppOfArity ``Prod.mk 4 then
      let args := lhsW.getAppArgs
      let fst := mkProj ``Prod 0 rhs
      let snd := mkProj ``Prod 1 rhs
      let p1 ← keyProofDeep facts (← mkEq args[2]! fst) depth
      let p2 ← keyProofDeep facts (← mkEq args[3]! snd) depth
      return mkAppN (mkConst ``prodMk_eq) (args ++ #[rhs, p1, p2])
    for (proof, ty) in facts do
      let some (_, fl, fr) := ty.eq? | continue
      unless ← isDefEq fl lhs do continue
      for (proof2, ty2) in facts do
        let some (_, fl2, fr2) := ty2.eq? | continue
        if (← isDefEq fl2 fr) && (← isDefEq fr2 rhs) then
          return ← mkEqTrans proof proof2
  else
    for (proof, ty) in facts do
      if ← isDefEq ty prop then return proof
  if depth > 0 then
    if prop.isForall then
      return ← withLocalDecl prop.bindingName! prop.binderInfo prop.bindingDomain! fun arg => do
        let mut hyps ← if ← isProp prop.bindingDomain! then collectKeyFactsDeep arg prop.bindingDomain! else pure []
        for (fproof, fty) in facts do
          let ftyW ← whnf fty
          if ftyW.isForall then
            if ← isDefEq ftyW.bindingDomain! prop.bindingDomain! then
              let app := mkApp fproof arg
              hyps := (← collectKeyFactsDeep app (ftyW.bindingBody!.instantiate1 arg)) ++ hyps
        let sub ← keyProofDeep (hyps ++ facts) (prop.bindingBody!.instantiate1 arg) (depth - 1)
        mkLambdaFVars #[arg] sub
    for (proof, ty) in facts do
      unless ty.isForall do continue
      let saved ← saveState
      try
        let (args, _, output) ← forallMetaTelescopeReducing ty
        let leaves ← collectKeyFactsDeep (mkAppN proof args) output
        for (candidate, claim) in leaves do
          unless ← isDefEq claim prop do continue
          for arg in args do
            let arg ← instantiateMVars arg
            if arg.isMVar then
              let premise ← instantiateMVars (← inferType arg)
              unless ← isProp premise do throwError "could not infer callback argument"
              arg.mvarId!.assign (← keyProofDeep facts premise (depth - 1))
          let result ← instantiateMVars candidate
          unless result.hasExprMVar do return result
      catch _ => pure ()
      saved.restore
  throwError "could not derive backing key in {prop}"

theorem keyAfterDispatch {α : Type} [Fits α] {k : TermsBackingKey} {x y : α}
    (shape : x = y) (held : Fits.fits k x) : Fits.fits k y :=
  shape ▸ held

elab "keep_backing_assuming" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if (← whnf target).isConstOf ``True then
    goal.assign (mkConst ``True.intro)
    replaceMainGoal []
    return
  let mut shallowFacts := []
  for ld in ← getLCtx do
    let nm := ld.userName.eraseMacroScopes
    if nm == `held || nm == `kept || nm == `discharged then
      shallowFacts := (← collectKeyFactsShallow ld.toExpr (← instantiateMVars ld.type)) ++ shallowFacts
  let target := target.consumeMData.headBeta
  if target.isAppOfArity ``Fits.fits 4 && target.appArg!.isAppOf ``Prod.mk &&
      (← isDefEq (target.getArg! 0) (mkConst ``RewindArenasTail)) then
    for (proof, ty) in shallowFacts do
      unless ty.isAppOfArity ``Fits.fits 4 && (ty.getArg! 0).isConstOf ``scope_backend.Storage do continue
      let mut term := mkApp4 (mkConst ``TermsBackingInternal.tailOfStorage)
        (target.getArg! 2) ty.appArg! target.appArg! proof
      for _ in [:6] do
        let type ← inferType term
        term := mkApp term (← keyProofShallow shallowFacts type.bindingDomain!)
      goal.assign term
      replaceMainGoal []
      return
  let saved ← saveState
  try
    goal.assign (← keyProofShallow shallowFacts target)
    replaceMainGoal []
    return
  catch _ => saved.restore
  -- Try callback dispatch transport on shallow facts.
  if target.consumeMData.isAppOfArity ``Fits.fits 4 then
    let k := target.consumeMData.getArg! 2
    let mut extra := shallowFacts
    let mut added := false
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      unless rhs.isAppOf ``Prod.mk && lhs.isApp do continue
      let saved' ← saveState
      try
        let before ← keyProofShallow shallowFacts (← mkAppM ``Fits.fits #[k, lhs])
        let after ← mkAppM ``keyAfterDispatch #[ld.toExpr, before]
        extra := (← collectKeyFactsShallow after (← inferType after)) ++ extra
        added := true
      catch _ => saved'.restore
    if added then
      let saved2 ← saveState
      try
        goal.assign (← keyProofShallow extra target)
        replaceMainGoal []
        return
      catch _ => saved2.restore
  -- Deep structural decomposition ONLY when target constructs a Storage/TermHints/Universes/Terms/Prod.
  unless ← shouldTryDeep target do
    throwError "could not derive backing key in {target}"
  let mut deepFacts := []
  for ld in ← getLCtx do
    let nm := ld.userName.eraseMacroScopes
    if nm == `held || nm == `kept || nm == `discharged then
      deepFacts := (← collectKeyFactsDeep ld.toExpr ld.type) ++ deepFacts
  goal.assign (← keyProofDeep deepFacts target)
  replaceMainGoal []

theorem keyMBody_pos {I α : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q : Cursor pureSignature}
    {p : Prop} [Decidable p] {yes : p → MBody pureSignature I In Out α}
    {no : ¬p → MBody pureSignature I In Out α} (hp : p) :
    (dite p yes no).evalWith calls (dite p yes no).entry q =
      (yes hp).evalWith calls (yes hp).entry q := by
  rw [dite_eq_left hp]

theorem keyMBody_neg {I α : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q : Cursor pureSignature}
    {p : Prop} [Decidable p] {yes : p → MBody pureSignature I In Out α}
    {no : ¬p → MBody pureSignature I In Out α} (hp : ¬p) :
    (dite p yes no).evalWith calls (dite p yes no).entry q =
      (no hp).evalWith calls (no hp).entry q := by
  rw [dite_eq_right hp]

private def getRunLhs (run : Ident) : TacticM Expr := withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, _) := (← instantiateMVars decl.type).eq?
    | throwError "expected a returning equation"
  return lhs.consumeMData

private theorem keyReturn {α : Type} {fit : Fits α} {k : TermsBackingKey} {actual out : α}
    (run : Result.ok actual = .ok out) (held : @Fits.fits α fit k actual) :
    @Fits.fits α fit k out :=
  Result.ok_injective run ▸ held

theorem constantNdrec {α β : Type} {a b : α} {h : b = a} {x : β} :
    (@Eq.ndrec_symm α a (fun _ => β) x b h) = x := by cases h; rfl

theorem constantNdrecForward {α β : Type} {a b : α} {h : a = b} {x : β} :
    (@Eq.ndrec α a (fun _ => β) x b h) = x := by cases h; rfl

theorem constantEqRec {α β : Type} {a b : α} {h : a = b} {x : β} :
    (@Eq.rec α a (fun _ _ => β) x b h) = x := by cases h; rfl

private structure KeyBranch where
  runId : FVarId
  runType : Expr
  target : Expr
  proof : Expr

elab "keep_backing_branches " run:ident " => " replay:tacticSeq : tactic => do
  let branches ← getGoals
  let mut checked : Array KeyBranch := #[]
  for branch in branches do
    setGoals [branch]
    reduceKeyBranch run
    let goal ← getMainGoal
    let decl ← goal.withContext (getLocalDeclFromUserName run.getId)
    let target ← goal.getType
    let lctx ← goal.getDecl
    let reuse := checked.findSome? fun proof =>
      if proof.runType == decl.type && proof.target == target then
        let transported := proof.proof.replaceFVarId proof.runId decl.toExpr
        if (collectFVars {} transported).fvarIds.all lctx.lctx.contains then
          some transported
        else none
      else none
    if let some proof := reuse then
      goal.assign proof
    else
      evalTactic (← `(tactic| ($replay:tacticSeq)))
      unless (← getGoals).isEmpty do throwError "could not close a backing-key branch"
      let proof ← instantiateMVars (mkMVar goal)
      unless proof.hasExprMVar do
        checked := checked.push ⟨decl.fvarId, decl.type, target, proof⟩
  setGoals []

private def sourceFrameParameters (callee : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels callee
  let inputs ← forallTelescope (← inferType fn) fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) callee
    | return Array.replicate inputs.size false
  unless info.declNames.size == 1 do throwError "expected a single source fixed point"
  let induct := callee ++ `fixpoint_induct
  executeReservedNameAction induct
  let info ← mkConstWithFreshMVarLevels induct
  let fixed ← forallTelescope (← inferType info) fun xs _ =>
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return inputs.map (fun x => fixed.contains x)

private def sourceFrameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

def sourceFrameName (callee : Name) : Name :=
  `Layered.Stateful.BackingKey ++ callee ++ `backing_src_frame

def bodyFrameName (callee : Name) : Name :=
  let base := if callee.components.contains `LeapRefinement then
      callee.replacePrefix `Leap.Host.Twin.Body `Specialized
    else callee
  `Layered.Stateful.BackingKey ++ base ++ `backing_body_frame

private def fitsConj (key : Expr) (xs : Array Expr) : MetaM Expr := do
  let mut props : Array Expr := #[]
  for x in xs do
    let f ← mkAppM ``Fits.fits #[key, x]
    unless (← whnf f).isConstOf ``True do
      props := props.push f
  if props.isEmpty then
    return mkConst ``True
  let mut acc := props.back!
  for i in [0:props.size - 1] do
    let p := props[props.size - 2 - i]!
    acc ← mkAppM ``And #[p, acc]
  return acc

elab "source_backing_spec " fn:ident : term => do
  let callee ← realizeGlobalConstNoOverloadWithInfo fn
  let fn ← mkConstWithFreshMVarLevels callee
  let parameters ← sourceFrameParameters callee
  forallTelescopeReducing (← inferType fn) fun xs result => do
    unless result.isAppOfArity ``Result 1 do throwError "expected a source result"
    withLocalDeclD `key (mkConst ``TermsBackingKey) fun key =>
      withLocalDeclD `out result.appArg! fun out => do
        let run ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
        let held ← fitsConj key xs
        let post ← mkAppM ``Fits.fits #[key, out]
        let body ← mkArrow run (← mkArrow held post)
        mkForallFVars (#[key] ++ sourceFrameArgs xs parameters ++ #[out]) body

elab "body_backing_spec " fn:ident : term => do
  let callee ← realizeGlobalConstNoOverloadWithInfo fn
  let fn ← mkConstWithFreshMVarLevels callee
  forallTelescopeReducing (← inferType fn) fun xs result => do
    unless result.isAppOfArity ``Body 2 do throwError "expected a Body result"
    let outTy := result.appArg!
    withLocalDeclD `o (mkApp (mkConst ``Option (List.singleton Level.zero)) (mkConst ``InputId)) fun o =>
      withLocalDeclD `key (mkConst ``TermsBackingKey) fun key =>
        withLocalDeclD `q (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun q =>
          withLocalDeclD `rest (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun rest =>
            withLocalDeclD `out outTy fun out => do
              let legal ← mkAppM ``AllReplies #[← mkAppM ``LegalReply #[mkConst ``pureClosures, o], q]
              let bodyExpr := mkAppN fn xs
              let entry ← mkAppM ``Body.entry #[bodyExpr]
              let evalExpr ← mkAppM ``Body.eval #[bodyExpr, entry, q]
              let run ← mkEq evalExpr (← mkAppM ``Result.ok #[← mkAppM ``Prod.mk #[out, rest]])
              let held ← fitsConj key xs
              let post ← mkAppM ``Fits.fits #[key, out]
              let tail ← mkArrow legal (← mkArrow run (← mkArrow held post))
              mkForallFVars (#[o, key] ++ xs ++ #[q, rest, out]) tail

private def addBackingFact (proof : Expr) : TacticM Unit := withMainContext do
  let g ← (← getMainGoal).assert `discharged (← inferType proof) proof
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  evalTactic (← `(tactic| keep_backing_assuming))

/-! ### Leaf pure-source backing lemmas -/

section TermsInternal
open TermsBackingInternal

private theorem arena_push_backing_raw {α : Type} {a a' : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = .ok a') :
    a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

theorem sourceBindArenaPush {α β : Type} {fitB : Fits β} {k : TermsBackingKey}
    {a : verified_arena.Arena α} {x : α} {next : verified_arena.Arena α → Result β} {out : β}
    (run : Aeneas.Std.bind (verified_arena.Arena.push a x) next = .ok out)
    (tail : ∀ a', a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone →
      next a' = .ok out → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨a', ha', ht⟩ := bind_eq_ok run
  exact tail a' (arena_push_backing_raw ha') ht

theorem keyBodyBindArenaPush {α β : Type} {o : Option InputId} {k : TermsBackingKey}
    {fitB : Fits β} {a : verified_arena.Arena α} {x : α}
    {next : verified_arena.Arena α → Body pureSignature β}
    {q rest : Cursor pureSignature} {out : β}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : ((Body.lift (verified_arena.Arena.push a x)).bind next).eval
      ((Body.lift (verified_arena.Arena.push a x)).bind next).entry q = .ok (out, rest))
    (tail : ∀ a' mid, AllReplies (LegalReply pureClosures o) mid →
      a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone →
      (next a').eval (next a').entry mid = .ok (out, rest) → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨a', mid, front, back⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ front
  exact tail a' mid (allReplies_suffix (pre ▸ legal)) (arena_push_backing_raw (body_lift_ok front).1) back

theorem keyBindArenaPush {I α β : Type} {In Out : I → Type} {o : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {k : TermsBackingKey}
    {fitB : Fits β} {a : verified_arena.Arena α} {x : α}
    {next : verified_arena.Arena α → MBody pureSignature I In Out β}
    {q rest : Cursor pureSignature} {out : β}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : ((MBody.lift (verified_arena.Arena.push a x)).bind next).evalWith calls
      ((MBody.lift (verified_arena.Arena.push a x)).bind next).entry q = .ok (out, rest))
    (tail : ∀ a', a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone →
      (next a').evalWith calls (next a').entry q = .ok (out, rest) → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨a', mid, front, back⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ha', hmid⟩ := MBody.evalWith_lift_ok front
  subst hmid
  exact tail a' (arena_push_backing_raw ha') back

theorem keyBodyBindArenaTruncate {α β : Type} {o : Option InputId} {k : TermsBackingKey}
    {fitB : Fits β} {first : Body pureSignature (Bool × verified_arena.Arena α)}
    {next : (Bool × verified_arena.Arena α) → Body pureSignature β}
    {a : verified_arena.Arena α} {q rest : Cursor pureSignature} {out : β}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (first.bind next).eval (first.bind next).entry q = .ok (out, rest))
    (head : ∀ b a' mid, AllReplies (LegalReply pureClosures o) q →
      first.eval first.entry q = .ok ((b, a'), mid) →
      a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone)
    (tail : ∀ b a' mid, AllReplies (LegalReply pureClosures o) mid →
      a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone →
      (next (b, a')).eval (next (b, a')).entry mid = .ok (out, rest) → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨⟨b, a'⟩, mid, front, back⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ front
  exact tail b a' mid (allReplies_suffix (pre ▸ legal)) (head b a' mid legal front) back

theorem keyBodyBindHintClear {β : Type} {o : Option InputId} {k : TermsBackingKey}
    {fitB : Fits β} {s : verified_interner.Interner U32 U32}
    {next : verified_interner.Interner U32 U32 → Body pureSignature β}
    {q rest : Cursor pureSignature} {out : β}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : ((Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7 s).bind next).eval
      ((Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7 s).bind next).entry q = .ok (out, rest))
    (tail : ∀ s' mid, AllReplies (LegalReply pureClosures o) mid →
      s'.leases = s.leases ∧ s'.base.flat = s.base.flat →
      (next s').eval (next s').entry mid = .ok (out, rest) → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨s', mid, front, back⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ front
  rw [Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at front
  obtain ⟨_, _, _, front⟩ := body_bind_ok front
  have src := (body_lift_ok front).1
  unfold std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default at src
  simp only [bind_ok] at src
  have hkeep : s'.leases = s.leases ∧ s'.base = s.base := by
    split at src <;> (cases Result.ok_injective src; exact ⟨rfl, rfl⟩)
  exact tail s' mid (allReplies_suffix (pre ▸ legal))
    ⟨hkeep.1, congrArg (fun b : alloc.sync.Arc _ => b.flat) hkeep.2⟩ back

theorem Kernel.verified_arena.Arena.push.backing_src_frame :
    ∀ (key : TermsBackingKey) (a : verified_arena.Arena level_ast.Univ) (x : level_ast.Univ)
      (out : verified_arena.Arena level_ast.Univ),
      verified_arena.Arena.push a x = .ok out → Fits.fits key a → Fits.fits key out := by
  intro key a x out run held
  unfold verified_arena.Arena.push at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact held

theorem Kernel.scope_backend.Storage.pack_and_push.backing_src_frame :
    source_backing_spec Kernel.scope_backend.Storage.pack_and_push := by
  intro key s node mt out run held
  exact ⟨trivial, ScopeFit.of_scopeKey (Layered.Check.HintUnpacked.pack_and_push_key run) held⟩

theorem Kernel.scope_backend.Storage.record_free_bound.backing_src_frame :
    source_backing_spec Kernel.scope_backend.Storage.record_free_bound := by
  intro key s idx free out run held
  exact ScopeFit.of_scopeKey (Layered.Check.HintUnpacked.record_free_bound_key run) held

theorem Kernel.scope_backend.Storage.free_variable.backing_src_frame :
    source_backing_spec Kernel.scope_backend.Storage.free_variable := by
  intro key s var out run held
  obtain ⟨o, s'⟩ := out
  exact ⟨trivial, ScopeFit.of_scopeKey (Layered.Check.HintUnpacked.storage_free_variable_key run) held⟩

theorem Kernel.scope_backend.TermHints.clear_all_if_above.backing_src_frame :
    source_backing_spec Kernel.scope_backend.TermHints.clear_all_if_above := by
  intro key th n out run held
  obtain ⟨b, th'⟩ := out
  obtain ⟨hpk, hl1, hl2, hunp⟩ := Layered.Stateful.termHints_clear_backing run
  obtain ⟨k1, k2, k3, k4⟩ := held
  exact ⟨trivial, hl1.trans k1, hl2.trans k2, hpk.trans k3, fun hb => hunp (k4 hb)⟩

private def keyContinuations (goal : MVarId) (decl : LocalDecl) (run : Ident)
    (ty proof : Expr) (n : Nat) : TacticM Unit := do
  let front ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let back ← mkFreshExprSyntheticOpaqueMVar ty.bindingBody!.bindingDomain!
  goal.assign (mkApp2 proof front back)
  let mut goals := #[]
  for arg in #[front, back] do
    let (_, g) ← arg.mvarId!.introN n
    let g ← g.clear decl.fvarId
    let g ← if arg == back then do pure (← g.intro `kept).2 else pure g
    let (_, g) ← g.intro run.getId
    goals := goals.push g
  replaceMainGoal goals.toList

private def sourceKeyBind (run : Ident) (lhs : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let alpha := lhs.getArg! (lhs.getAppNumArgs - 4)
  let fit ← synthInstance (mkApp (mkConst ``Fits) (← whnf alpha))
  let proof := mkAppN (mkConst ``sourceBind) #[alpha, target.getArg! 0, fit, target.getArg! 1,
    target.getArg! 2, lhs.appFn!.appArg!, lhs.appArg!, target.appArg!, decl.toExpr]
  keyContinuations goal decl run (← inferType proof) proof 1

private theorem keyUncurry {α β γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p
  rfl

private def keyReturnGoal (run : Ident) (lhs : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let rule := mkAppN (mkConst ``keyReturn) (target.getAppArgs.extract 0 3 ++
    #[lhs.appArg!, target.appArg!, decl.toExpr])
  let sub ← mkFreshExprSyntheticOpaqueMVar (← inferType rule).bindingDomain!
  goal.assign (mkApp rule sub)
  replaceMainGoal [sub.mvarId!]
  evalTactic (← `(tactic| keep_backing_assuming))

syntax "keep_backing_source" ident : tactic

elab_rules : tactic
  | `(tactic| keep_backing_source $run:ident) => do
    if ← closeTrivialKey then return
    let lhs := (← getRunLhs run).headBeta.consumeMData
    let head := lhs.getAppFn.constName?.getD .anonymous
    let suffix := match head with | .str _ last => last | _ => ""
    if head == ``Result.ok then
      keyReturnGoal run lhs
    else if head == ``Aeneas.Std.uncurry then
      withMainContext do
        let decl ← getLocalDeclFromUserName run.getId
        let e ← mkAppM ``keyUncurry #[lhs.appFn!.appArg!, lhs.appArg!]
        let proof ← mkEqTrans (← mkEqSymm e) decl.toExpr
        let goal ← (← getMainGoal).assert run.getId (← inferType proof) proof
        let goal ← goal.clear decl.fvarId
        let (_, goal) ← goal.intro run.getId
        replaceMainGoal [goal]
        reduceKeyBranch run
      evalTactic (← `(tactic| keep_backing_source $run))
    else if head == ``Result.fail then
      evalTactic (← `(tactic| exact (vis_not_ok $run).elim))
    else if head == ``Result.div then
      evalTactic (← `(tactic| exact (div_not_ok $run).elim))
    else if head == ``Aeneas.Std.lift then
      evalTactic (← `(tactic| (unfold Aeneas.Std.lift at $run:ident; apply keyReturn $run; keep_backing_assuming)))
    else if head == ``Aeneas.Std.bind || head == ``Bind.bind then
      let fst := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
      if fst.isAppOf ``Kernel.verified_arena.Arena.push then
        evalTactic (← `(tactic| (refine sourceBindArenaPush $run ?_; (try clear $run:ident); intro a kept stepRun; keep_backing_source stepRun)))
      else
        sourceKeyBind run lhs
        let branches ← getGoals
        for branch in branches do
          setGoals [branch]
          evalTactic (← `(tactic| keep_backing_source $run))
          unless (← getGoals).isEmpty do throwError "unproved backing branch"
    else if head == ``Eq.ndrec_symm || head == ``Eq.ndrec || head == ``Eq.rec then
      evalTactic (← `(tactic| (simp only [constantNdrec, constantNdrecForward, constantEqRec] at $run:ident; keep_backing_source $run)))
    else if head == ``dite || head == ``ite || suffix == "rec" || suffix == "casesOn"
        || (← withMainContext (isMatcherApp lhs)) then
      withMainContext do splitKeyRun run lhs
      evalTactic (← `(tactic| (keep_backing_branches $run => keep_backing_source $run)))
    else if lhs.getAppFn.isFVar then
      withMainContext do
        let decls : Array LocalDecl ← (← getLCtx).getFVarIds.mapM fun id => do return ← id.getDecl
        let some ih := decls.findRev? (fun d => d.userName.eraseMacroScopes == `sourceIH)
          | throwError "expected an induction hypothesis for the recursive source call"
        let call ← getLocalDeclFromUserName run.getId
        let some (_, _, rhs) := call.type.eq? | throwError "expected returning recursive call"
        let proof := mkAppN ih.toExpr (lhs.getAppArgs ++ #[rhs.appArg!, call.toExpr])
        let some (dom, _) := (← inferType proof).arrow? | throwError "unexpected sourceIH type"
        let heldGoal ← mkFreshExprMVar dom
        let savedGoals ← getGoals
        setGoals [heldGoal.mvarId!]
        evalTactic (← `(tactic| keep_backing_assuming))
        setGoals savedGoals
        addBackingFact (mkApp proof (← instantiateMVars heldGoal))
    else if head == ``Kernel.verified_arena.Arena.push then
      withMainContext do
        let args := lhs.getAppArgs
        if args.size == 3 && (← isDefEq args[0]! (mkConst ``Kernel.level_ast.Univ)) then
          let key := (← getMainTarget).getArg! 2
          let call ← getLocalDeclFromUserName run.getId
          let some (_, _, rhs) := call.type.eq? | throwError "expected returning Arena.push call"
          let heldTy ← mkAppM ``Fits.fits #[key, args[1]!]
          let heldMVar ← mkFreshExprMVar heldTy
          let savedGoals ← getGoals
          setGoals [heldMVar.mvarId!]
          evalTactic (← `(tactic| keep_backing_assuming))
          setGoals savedGoals
          let proof := mkAppN (mkConst ``Kernel.verified_arena.Arena.push.backing_src_frame)
            #[key, args[1]!, args[2]!, rhs.appArg!, call.toExpr, ← instantiateMVars heldMVar]
          addBackingFact proof
        else
          evalTactic (← `(tactic| (unfold Kernel.verified_arena.Arena.push at $run:ident; keep_backing_source $run)))
    else if head != .anonymous && (← getEnv).contains (sourceFrameName head) then
      withMainContext do
        let key := (← getMainTarget).getArg! 2
        let params ← sourceFrameParameters head
        let call ← getLocalDeclFromUserName run.getId
        let some (_, _, rhs) := call.type.eq? | throwError "expected returning source call"
        let rule := mkConst (sourceFrameName head) lhs.getAppFn.constLevels!
        let partialProof := mkAppN rule (#[key] ++ sourceFrameArgs lhs.getAppArgs params ++
          #[rhs.appArg!, call.toExpr])
        let pTy ← inferType partialProof
        let heldMVar ← mkFreshExprMVar pTy.bindingDomain!
        let savedGoals ← getGoals
        setGoals [heldMVar.mvarId!]
        evalTactic (← `(tactic| keep_backing_assuming))
        setGoals savedGoals
        addBackingFact (mkApp partialProof (← instantiateMVars heldMVar))
    else if (← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) head).isSome then
      throwError "missing backing-key frame for source fixed point {head}"
    else if head != .anonymous then
      let callee := mkIdent head
      evalTactic (← `(tactic| (unfold $callee:ident at $run:ident; (try dsimp only at $run:ident); keep_backing_source $run)))
    else
      evalTactic (← `(tactic| first | keep_backing_assuming | (dsimp only at $run:ident; keep_backing_source $run)))

elab "derive_source_backing " fn:ident : command => do
  let callee ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let params ← liftTermElabM (sourceFrameParameters callee)
  let fixed := params.count true
  let introFixed := (List.range fixed).toArray.map (fun i => mkIdent (Name.mkSimple s!"parameter{i}"))
  let introRest := (List.range (params.size - fixed)).toArray.map (fun i => mkIdent (Name.mkSimple s!"argument{i}"))
  let theoremName := mkIdent (`_root_ ++ sourceFrameName callee)
  if ← Leap.Refinement.Fixpoint.singletonFixpoint (← getEnv) callee then
    elabCommand (← `(command|
      theorem $theoremName : source_backing_spec $fn := by
        intro key $introFixed:ident*
        partial_induct $fn
        intro sourceRec sourceIH $introRest:ident* out run held
        try dsimp only at run
        keep_backing_source run))
  else
    elabCommand (← `(command|
      theorem $theoremName : source_backing_spec $fn := by
        intro key $introFixed:ident* $introRest:ident* out run held
        unfold $fn at run
        keep_backing_source run))

/-! ### Leaf generated-body backing lemmas (legal cursor only, no WF/unpacked/zero-lease premises) -/

private abbrev HintMap := storage.Map U32 U32
private abbrev HintInterner := verified_interner.Interner U32 U32

private theorem hintMap_insert_flatP {m m' : HintMap} {key value : U32}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32 m key value).eval
      (Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32 m key value).entry q =
        .ok (m', rest)) :
    m'.flat = m.flat := by
  rw [Twin.Body.Kernel.storage.Map.insert.U32_EqU32_CloneU32_PairU32U32.eq_body] at run
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  cases s with
  | inl _ =>
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨fin, _⟩ := body_lift_ok run
    dsimp only at fin
    obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
    split at fin
    · obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin; rfl
    · obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin; rfl
  | inr m2 =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    dsimp only at hs
    split at hs
    · split at hs
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Sum.inr.inj (Result.ok_injective hs); rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs

private theorem hintMap_remove_flatP {m m' : HintMap} {key : U32} {removed : Bool}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11
        m key).eval
      (Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11
        m key).entry q = .ok ((removed, m'), rest)) :
    m'.flat = m.flat := by
  rw [Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body] at run
  obtain ⟨step, choose, run⟩ := body_bind_lift_ok run
  cases step with
  | inr out =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    dsimp only at choose
    split at choose
    · split at choose
      · obtain ⟨⟨_, _⟩, _, choose⟩ := bind_eq_ok choose
        cases Sum.inr.inj (Result.ok_injective choose); rfl
      · cases Result.ok_injective choose
    · cases Result.ok_injective choose
  | inl _ =>
    obtain ⟨hit, _, _, run⟩ := body_bind_ok run
    by_cases found : hit = true
    · replace run := (body_dite_pos found).symm.trans run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨fin, _⟩ := body_lift_ok run
      dsimp only at fin
      obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      split at fin
      · cases Result.ok_injective fin; rfl
      · obtain ⟨_, _, fin⟩ := bind_eq_ok fin
        obtain ⟨_, _, fin⟩ := bind_eq_ok fin
        cases Result.ok_injective fin; rfl
    · replace run := (body_dite_neg found).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      cases Result.ok_injective fin
      rfl

private theorem arc_exclusive_mut_base_eq {T : Type} {a : alloc.sync.Arc T} {v : T}
    {back : T → alloc.sync.Arc T}
    (call : verified_exclusive.arc_exclusive_mut a = .ok (v, back)) :
    v = a ∧ ∀ y, back y = y := by
  unfold verified_exclusive.arc_exclusive_mut at call
  rw [alloc.sync.Arc.get_mut.eq_source] at call
  simp only [alloc.sync.Arc.get_mut.source, bind_ok, core.option.Option.expect0Mut1T0,
    core.option.Option.unwrapMut0T0, Aeneas.Std.uncurry_apply_pair, Result.ok.injEq,
    Prod.mk.injEq] at call
  obtain ⟨rfl, rfl⟩ := call
  exact ⟨rfl, fun _ => rfl⟩

private theorem hintInterner_insert_backingP {self out : HintInterner} {key value : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).eval
      (Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).entry q = .ok (out, rest)) :
    out.base.flat = self.base.flat ∧ out.leases = self.leases := by
  unfold Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_11 at run
  by_cases hp : self.private = true
  · replace run := (body_dite_pos hp).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    cases Result.ok_injective fin
    exact ⟨rfl, rfl⟩
  · replace run := (body_dite_neg hp).symm.trans run
    obtain ⟨e, _, run⟩ := body_bind_lift_ok run
    by_cases hb : e = true
    · replace run := (body_dite_pos hb).symm.trans run
      by_cases hl : self.leases > 0#usize
      · replace run := (body_dite_pos hl).symm.trans run
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨_, _, fin⟩ := bind_eq_ok fin
        cases Result.ok_injective fin
        exact ⟨rfl, rfl⟩
      · replace run := (body_dite_neg hl).symm.trans run
        obtain ⟨⟨m, back⟩, _, hex, run⟩ := body_bind_ok run
        have hexSrc := arc_exclusive_mut_transfer .hintMap legal hex
        obtain ⟨hm, hback⟩ := arc_exclusive_mut_base_eq hexSrc
        obtain ⟨m', _, hins, run⟩ := body_bind_ok run
        have hflat := hintMap_insert_flatP hins
        obtain ⟨fin, _⟩ := body_lift_ok run
        cases Result.ok_injective fin
        refine ⟨?_, rfl⟩
        change (back m').flat = self.base.flat
        rw [hback m', hflat, hm]
    · replace run := (body_dite_neg hb).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin
      exact ⟨rfl, rfl⟩

private theorem hintInterner_remove_exact_backingP {self out : HintInterner} {key : U32}
    {removed : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).eval
      (Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).entry q = .ok ((removed, out), rest)) :
    out.base.flat = self.base.flat ∧ out.leases = self.leases := by
  rw [Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body] at run
  obtain ⟨step, _, choose, run⟩ := body_bind_ok run
  have hstep : ∀ b' m', step = Sum.inr (b', m') → m'.base.flat = self.base.flat ∧ m'.leases = self.leases := by
    intro b' m' hEq
    by_cases hp : self.private = true
    · replace choose := (body_dite_pos hp).symm.trans choose
      obtain ⟨fin, _⟩ := body_lift_ok choose
      rw [hEq] at fin
      cases Result.ok_injective fin
    · replace choose := (body_dite_neg hp).symm.trans choose
      by_cases hl : self.leases = 0#usize
      · replace choose := (body_dite_pos hl).symm.trans choose
        obtain ⟨⟨_, _⟩, _, choose⟩ := body_bind_lift_ok choose
        dsimp only at choose
        obtain ⟨⟨m, back⟩, _, hex, choose⟩ := body_bind_ok choose
        have hexSrc := arc_exclusive_mut_transfer .hintMap legal hex
        obtain ⟨hm, hback⟩ := arc_exclusive_mut_base_eq hexSrc
        obtain ⟨⟨_, m1⟩, _, hrem, choose⟩ := body_bind_ok choose
        have hflat := hintMap_remove_flatP hrem
        obtain ⟨fin, _⟩ := body_lift_ok choose
        rw [hEq] at fin
        cases Sum.inr.inj (Result.ok_injective fin)
        refine ⟨?_, rfl⟩
        change (back m1).flat = self.base.flat
        rw [hback m1, hflat, hm]
      · replace choose := (body_dite_neg hl).symm.trans choose
        obtain ⟨fin, _⟩ := body_lift_ok choose
        rw [hEq] at fin
        cases Result.ok_injective fin
  cases step with
  | inr res =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    exact hstep _ _ rfl
  | inl _ =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨fin, _⟩ := body_lift_ok run
    dsimp only at fin
    split at fin
    · cases Result.ok_injective fin
      exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin
      exact ⟨rfl, rfl⟩

theorem Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert := by
  intro o key self tag id q rest out legal run held
  rw [Twin.Body.Kernel.scope_backend.TermHints.insert.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨prev, mid1, hget, run⟩ := body_bind_ok run
  obtain ⟨_, cut1⟩ := body_prefix _ _ hget
  have legal1 := allReplies_suffix (cut1 ▸ legal)
  obtain ⟨k1, k2, k3, k4⟩ := held
  cases prev with
  | none =>
    dsimp only at run
    obtain ⟨hd, _, hi, run⟩ := body_bind_ok run
    obtain ⟨hf, hl⟩ := hintInterner_insert_backingP legal1 hi
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    exact ⟨hl.trans k1, k2, k3, fun hb => HintBasesUnpacked.of_isNone (congrArg Option.isNone hf) rfl (k4 hb)⟩
  | some val =>
    dsimp only at run
    obtain ⟨pv, mid2, hp, run⟩ := body_bind_ok run
    obtain ⟨hf1, hl1⟩ := hintInterner_insert_backingP legal1 hp
    obtain ⟨_, cut2⟩ := body_prefix _ _ hp
    have legal2 := allReplies_suffix (cut2 ▸ legal1)
    obtain ⟨hd, _, hi, run⟩ := body_bind_ok run
    obtain ⟨hf2, hl2⟩ := hintInterner_insert_backingP legal2 hi
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    exact ⟨hl2.trans k1, hl1.trans k2, k3,
      fun hb => HintBasesUnpacked.of_isNone (congrArg Option.isNone hf2) (congrArg Option.isNone hf1) (k4 hb)⟩

theorem Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.pop.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.pop := by
  intro o key hints tag id q rest out legal run held
  rw [Twin.Body.Kernel.scope_backend.TermHints.pop.eq_body] at run
  obtain ⟨_, mid1, hget1, run⟩ := body_bind_ok run
  obtain ⟨same, _, run⟩ := body_bind_lift_ok run
  obtain ⟨k1, k2, k3, k4⟩ := held
  by_cases hs : same = true
  · replace run := (body_dite_pos hs).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    exact ⟨trivial, k1, k2, k3, k4⟩
  · replace run := (body_dite_neg hs).symm.trans run
    obtain ⟨_, cut1⟩ := body_prefix _ _ hget1
    have legal1 := allReplies_suffix (cut1 ▸ legal)
    obtain ⟨older, mid2, hget2, run⟩ := body_bind_ok run
    obtain ⟨_, cut2⟩ := body_prefix _ _ hget2
    have legal2 := allReplies_suffix (cut2 ▸ legal1)
    cases older with
    | none =>
      dsimp only at run
      obtain ⟨⟨_, hd⟩, _, hrem, run⟩ := body_bind_ok run
      obtain ⟨hf, hl⟩ := hintInterner_remove_exact_backingP legal2 hrem
      obtain ⟨fin, _⟩ := body_lift_ok run
      cases Result.ok_injective fin
      exact ⟨trivial, hl.trans k1, k2, k3,
        fun hb => HintBasesUnpacked.of_isNone (congrArg Option.isNone hf) rfl (k4 hb)⟩
    | some prev =>
      dsimp only at run
      obtain ⟨hd, mid3, hins, run⟩ := body_bind_ok run
      obtain ⟨hf1, hl1⟩ := hintInterner_insert_backingP legal2 hins
      obtain ⟨_, cut3⟩ := body_prefix _ _ hins
      have legal3 := allReplies_suffix (cut3 ▸ legal2)
      obtain ⟨⟨_, pv⟩, _, hrem, run⟩ := body_bind_ok run
      obtain ⟨hf2, hl2⟩ := hintInterner_remove_exact_backingP legal3 hrem
      obtain ⟨fin, _⟩ := body_lift_ok run
      cases Result.ok_injective fin
      exact ⟨trivial, hl1.trans k1, hl2.trans k2, k3,
        fun hb => HintBasesUnpacked.of_isNone (congrArg Option.isNone hf1) (congrArg Option.isNone hf2) (k4 hb)⟩

theorem Specialized.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_12.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_12 := by
  intro o key self k v q rest out legal run held
  obtain ⟨hf, hl, _⟩ := Layered.Check.levelInterner_insert_frameP legal run
  change (out.leases, out.base.flat) = key.2.2
  rw [hl, hf]
  exact held

theorem Specialized.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_12.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_12 := by
  intro o key self k q rest out legal run held
  obtain ⟨removed, out'⟩ := out
  obtain ⟨hf, hl, _⟩ := Layered.Check.levelInterner_remove_frameP legal run
  refine ⟨trivial, ?_⟩
  change (out'.leases, out'.base.flat) = key.2.2
  rw [hl, hf]
  exact held

set_option hygiene false in
local macro "replayArenaRewind " excl:term : tactic => `(tactic| (
  obtain ⟨_, base, run⟩ := body_bind_lift_ok run
  rw [base, bind_ok]
  obtain ⟨length, len, run⟩ := body_bind_lift_ok run
  rw [len, bind_ok]
  by_cases tailOnly : n ≥ length
  · rw [ite_eq_left tailOnly]
    simpa only [base, len, bind_ok] using (body_lift_ok ((body_dite_pos tailOnly).symm.trans run)).1
  rw [ite_eq_right tailOnly]
  replace run := (body_dite_neg tailOnly).symm.trans run
  by_cases isPrivate : s.private = true
  · rw [ite_eq_left isPrivate]
    exact (body_lift_ok ((body_dite_pos isPrivate).symm.trans run)).1
  rw [ite_eq_right isPrivate]
  replace run := (body_dite_neg isPrivate).symm.trans run
  obtain ⟨empty, test, run⟩ := body_bind_lift_ok run
  rw [test, bind_ok]
  by_cases isEmpty : empty = true
  · rw [ite_eq_left isEmpty]
    replace run := (body_dite_pos isEmpty).symm.trans run
    by_cases leased : s.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨_, _, borrow, run⟩ := body_bind_ok run
    rw [arc_exclusive_mut_transfer $excl legal borrow, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right isEmpty]
    exact (body_lift_ok ((body_dite_neg isEmpty).symm.trans run)).1
))

theorem Specialized.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8 := by
  intro o key s n q rest out legal run held
  obtain ⟨rem, s'⟩ := out
  have src : s.drain_from n = .ok (rem, s') := by
    rw [Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8.eq_body] at run
    rw [verified_arena.Arena.drain_from.eq_def]
    replayArenaRewind .levelBase
  obtain ⟨hl, hf⟩ := Layered.Stateful.arena_drain_from_backing src
  refine ⟨trivial, ?_⟩
  change (s'.leases, s'.base.flat.isNone) = key.2.1
  rw [hl, hf]
  exact held

private theorem truncatePacked_backingP {s : verified_arena.Arena scope_backend.PackedNode} {n : Usize}
    {b : Bool} {s' : verified_arena.Arena scope_backend.PackedNode} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q =
        .ok ((b, s'), rest)) :
    s'.leases = s.leases ∧ s'.base.flat.isNone = s.base.flat.isNone := by
  have src : s.truncate n = .ok (b, s') := by
    rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
    rw [verified_arena.Arena.truncate.eq_def]
    replayArenaRewind .packedBase
  exact arena_truncate_backing src

private theorem truncatePairs_backingP {s : verified_arena.Arena (Array U32 2#usize)} {n : Usize}
    {b : Bool} {s' : verified_arena.Arena (Array U32 2#usize)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q =
        .ok ((b, s'), rest)) :
    s'.leases = s.leases ∧ s'.base.flat.isNone = s.base.flat.isNone := by
  have src : s.truncate n = .ok (b, s') := by
    rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
    rw [verified_arena.Arena.truncate.eq_def]
    replayArenaRewind .pairBase
  exact arena_truncate_backing src

private theorem truncateLevelArgs_backingP {s : verified_arena.Arena U32} {n : Usize}
    {b : Bool} {s' : verified_arena.Arena U32} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q =
        .ok ((b, s'), rest)) :
    s'.leases = s.leases ∧ s'.base.flat.isNone = s.base.flat.isNone := by
  have src : s.truncate n = .ok (b, s') := by
    rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
    rw [verified_arena.Arena.truncate.eq_def]
    replayArenaRewind .levelArgsBase
  exact arena_truncate_backing src

private theorem truncateWideMasks_backingP {s : verified_arena.Arena U64} {n : Usize}
    {b : Bool} {s' : verified_arena.Arena U64} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q =
        .ok ((b, s'), rest)) :
    s'.leases = s.leases ∧ s'.base.flat.isNone = s.base.flat.isNone := by
  have src : s.truncate n = .ok (b, s') := by
    rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
    rw [verified_arena.Arena.truncate.eq_def]
    replayArenaRewind .wideMasksBase
  exact arena_truncate_backing src

private theorem truncateNats_backingP {s : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {n : Usize} {b : Bool} {s' : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q =
        .ok ((b, s'), rest)) :
    s'.leases = s.leases ∧ s'.base.flat.isNone = s.base.flat.isNone := by
  have src : s.truncate n = .ok (b, s') := by
    rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
    rw [verified_arena.Arena.truncate.eq_def]
    replayArenaRewind .natsBase
  exact arena_truncate_backing src

private theorem truncateStrs_backingP {s : verified_arena.Arena (alloc.sync.Arc String)} {n : Usize}
    {b : Bool} {s' : verified_arena.Arena (alloc.sync.Arc String)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q =
        .ok ((b, s'), rest)) :
    s'.leases = s.leases ∧ s'.base.flat.isNone = s.base.flat.isNone := by
  have src : s.truncate n = .ok (b, s') := by
    rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
    rw [verified_arena.Arena.truncate.eq_def]
    replayArenaRewind .strsBase
  exact arena_truncate_backing src

private theorem hint_clear_local_backingP {s out : HintInterner} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7 s).eval
      (Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7 s).entry q =
        .ok (out, rest)) :
    out.leases = s.leases ∧ out.base = s.base := by
  rw [Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have src := (body_lift_ok run).1
  unfold std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default at src
  simp only [bind_ok] at src
  split at src <;> (cases Result.ok_injective src; exact ⟨rfl, rfl⟩)

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat := by
  intro o key en q rest out legal run held
  obtain ⟨result, outEn⟩ := out
  rw [Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at run
  obtain ⟨⟨r, b⟩, _, _, run⟩ := body_bind_ok run
  obtain ⟨done, _⟩ := body_lift_ok run
  cases r with
  | Ok _ =>
    cases Result.ok_injective done
    exact ⟨trivial, held⟩
  | Err _ =>
    obtain ⟨⟨_, _⟩, failRun, done⟩ := bind_eq_ok done
    unfold nbe.Engine.fail at failRun
    obtain ⟨_, _, failRun⟩ := bind_eq_ok failRun
    cases Result.ok_injective failRun
    cases Result.ok_injective done
    exact ⟨trivial, held⟩

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq := by
  intro o key en a b q rest out legal run held
  obtain ⟨answer, outEn⟩ := out
  rw [Twin.Body.Kernel.nbe.Engine.level_eq.eq_body] at run
  by_cases same : a = b
  · replace run := (body_dite_pos same).symm.trans run
    have done := (body_lift_ok run).1
    cases Result.ok_injective done
    exact ⟨trivial, held⟩
  · replace run := (body_dite_neg same).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨cached, _, run⟩ := body_bind_lift_ok run
    cases cached with
    | some _ =>
      have done := (body_lift_ok run).1
      cases Result.ok_injective done
      exact ⟨trivial, held⟩
    | none =>
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      have done := (body_lift_ok run).1
      obtain ⟨⟨_, _⟩, _, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      exact ⟨trivial, held⟩

/-! ### `keep_backing_body` and `keep_backing_member` -/

private def getArgOrErr (tag : String) (e : Expr) (i : Nat) : MetaM Expr := do
  let n := e.getAppNumArgs
  if i < n then
    return e.getArg! i
  throwError "getArgOrErr [{tag}]: index {i} out of bounds for {n} args in {e}"

private def keyBodyNode (run : Ident) : TacticM Expr := withMainContext do
  let lhs ← getRunLhs run
  unless lhs.isAppOf ``Body.eval do throwError "expected a body"
  return (← getArgOrErr "keyBodyNode" lhs (lhs.getAppNumArgs - 3)).consumeMData

private def selectKeyRun (run : Ident) : TacticM Name := withMainContext do
  let lhs ← getRunLhs run
  unless lhs.isAppOf ``MBody.evalWith do throwError "expected a local body"
  let body := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData
  return body.getAppFn.constName?.getD .anonymous

syntax "keep_backing_member" ident ident ident ident : tactic
syntax "keep_backing_body" ident ident : tactic

elab "split_backing_mbody" run:ident : tactic => withMainContext do
  let lhs ← getRunLhs run
  unless lhs.isAppOf ``MBody.evalWith do throwError "expected a local body"
  splitKeyRun run (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData

private def truncateFrame? (head : Name) : Option Name :=
  if head == ``Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L003_7 then some ``truncatePacked_backingP else
  if head == ``Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L003_7 then some ``truncatePairs_backingP else
  if head == ``Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L003_7 then some ``truncateLevelArgs_backingP else
  if head == ``Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L003_7 then some ``truncateWideMasks_backingP else
  if head == ``Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L003_7 then some ``truncateNats_backingP else
  if head == ``Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L003_7 then some ``truncateStrs_backingP else
  none

private def bindBackingGoals (run legal : Ident) (prefixProof : Array Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let legalDecl ← getLocalDeclFromUserName legal.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected returning bind"
  let lhs := lhs.consumeMData
  let node := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData
  let alpha := node.getArg! (node.getAppNumArgs - 4)
  let beta := node.getArg! (node.getAppNumArgs - 3)
  let result := rhs.appArg!
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let fit ← synthInstance (mkApp (mkConst ``Fits) (← whnf alpha))
  let o := (← instantiateMVars legalDecl.type).consumeMData.appFn!.appArg!.appArg!
  let common := #[target.getArg! 2, fit, target.getArg! 1, node.appFn!.appArg!, node.appArg!,
    lhs.appArg!, result.appArg!, result.appFn!.appArg!] ++ prefixProof ++ #[legalDecl.toExpr, decl.toExpr]
  let proof := if lhs.isAppOf ``MBody.evalWith then
      mkAppN (mkConst ``keyBind) (#[lhs.getArg! 1, alpha, beta, lhs.getArg! 2, lhs.getArg! 3,
        o, lhs.getArg! 5] ++ common)
    else mkAppN (mkConst ``keyBodyBind) (#[alpha, beta, o] ++ common)
  let ty ← inferType proof
  let front ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let back ← mkFreshExprSyntheticOpaqueMVar ty.bindingBody!.bindingDomain!
  goal.assign (mkApp2 proof front back)
  replaceMainGoal [← front.mvarId!.clear decl.fvarId, ← back.mvarId!.clear decl.fvarId]

private def backingCall (run ih legal key : Ident) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected call equation"
  let lhs := lhs.consumeMData
  let node := (lhs.getArg! 6).consumeMData.headBeta.consumeMData
  let result := rhs.appArg!
  let args := #[node.appFn!.appArg!, node.appArg!, lhs.appArg!, result.appFn!.appArg!, result.appArg!]
  let call := mkAppN (mkConst ``MBody.evalWith_call_ok)
    (lhs.getAppArgs.extract 0 4 ++ #[lhs.getArg! 5] ++ args.extract 0 3 ++ #[result.appArg!, result.appFn!.appArg!, decl.toExpr])
  let spec := mkAppN (← getLocalDeclFromUserName ih.getId).toExpr (args.push call)
  let frame := mkApp2 (mkProj ``And 1 spec) (← getLocalDeclFromUserName legal.getId).toExpr
    (← getLocalDeclFromUserName key.getId).toExpr
  let ty ← inferType frame
  let premise ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let goal ← getMainGoal
  goal.assign (mkApp frame premise)
  replaceMainGoal [premise.mvarId!]
  evalTactic (← `(tactic| keep_backing_assuming))

private def callPrefix (ih : Ident) : TacticM Expr := withMainContext do
  let h ← getLocalDeclFromUserName ih.getId
  forallBoundedTelescope h.type (some 6) fun args _ => do
    mkLambdaFVars args (mkProj ``And 0 (mkAppN h.toExpr args))

private theorem bodyEvalEq {α : Type} {a b : Body pureSignature α}
    {q rest : Cursor pureSignature} {out : α} (e : a = b)
    (run : a.eval a.entry q = .ok (out, rest)) : b.eval b.entry q = .ok (out, rest) := e ▸ run

private def exposeBackingBody (run : Ident) (node : Expr) (rule : Name) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let eq := mkAppN (mkConst rule node.getAppFn.constLevels!) node.getAppArgs
  let proof ← mkAppM ``bodyEvalEq #[eq, decl.toExpr]
  let g ← (← getMainGoal).assert run.getId (← inferType proof) proof
  let g ← g.clear decl.fvarId
  replaceMainGoal [(← g.intro run.getId).2]
  reduceKeyBranch run

private def backingBodyBind (run legal : Ident) (body : Expr) : TacticM Unit := do
  let fst := (body.getArg! (body.getAppNumArgs - 2)).consumeMData
  let fstHead := fst.getAppFn.constName?.getD .anonymous
  if fstHead == ``Body.lift && (fst.appArg!.consumeMData.isAppOf ``Kernel.verified_arena.Arena.push) then
    evalTactic (← `(tactic| (refine keyBodyBindArenaPush $legal $run ?_; (try clear $run:ident); intro a mid legalNext kept stepRun; keep_backing_body stepRun legalNext)))
  else if fstHead == ``Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7 then
    evalTactic (← `(tactic| (refine keyBodyBindHintClear $legal $run ?_; (try clear $run:ident); intro s' mid legalNext kept stepRun; keep_backing_body stepRun legalNext)))
  else if let some lemmaName := truncateFrame? fstHead then
    let lemmaId := mkIdent lemmaName
    evalTactic (← `(tactic| (refine keyBodyBindArenaTruncate $legal $run (fun _ _ _ l h => $lemmaId:ident l h) ?_; (try clear $run:ident); intro b a' mid legalNext kept stepRun; keep_backing_body stepRun legalNext)))
  else
    bindBackingGoals run legal #[]
    let [first, next] ← getGoals | throwError "expected two body bind goals"
    setGoals [first]
    evalTactic (← `(tactic| (intro a mid stepRun; keep_backing_body stepRun $legal)))
    let firstGoals ← getGoals
    setGoals [next]
    evalTactic (← `(tactic| (intro a mid legalNext kept stepRun; keep_backing_body stepRun legalNext)))
    setGoals (firstGoals ++ (← getGoals))

elab_rules : tactic
  | `(tactic| keep_backing_body $run:ident $legal:ident) => do
    if ← closeTrivialKey then return
    let body ← keyBodyNode run
    let head := body.getAppFn.constName?.getD .anonymous
    if head == ``Body.lift then
      keyLift run ``keyBodyLift
      evalTactic (← `(tactic| keep_backing_source $run))
    else if head == ``Body.bind then
      backingBodyBind run legal body
    else if head != .anonymous && (← getEnv).contains (bodyFrameName head) then
      withMainContext do
        let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
        let k ← getArgOrErr "bodyFrameName.tgt" tgt 2
        let call ← getLocalDeclFromUserName run.getId
        let legalDecl ← getLocalDeclFromUserName legal.getId
        let rule ← mkConstWithFreshMVarLevels (bodyFrameName head)
        let (mvars, _, _) ← forallMetaTelescopeReducing (← inferType rule)
        let n := mvars.size
        unless ← isDefEq mvars[1]! k do throwError "failed to match key for {head}"
        unless ← isDefEq mvars[n - 3]! legalDecl.toExpr do throwError "failed to match legal for {head}"
        unless ← isDefEq mvars[n - 2]! call.toExpr do throwError "failed to match run for {head}"
        let heldMVar := mvars[n - 1]!
        let savedGoals ← getGoals
        setGoals [heldMVar.mvarId!]
        evalTactic (← `(tactic| keep_backing_assuming))
        setGoals savedGoals
        let proof ← instantiateMVars (mkAppN rule mvars)
        addBackingFact proof
    else if head == ``Body.mutual then
      let group := (← getArgOrErr "mutual.group" body 4).getAppFn.constName?.getD .anonymous
      if group == ``Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
          || group == ``Twin.Body.Kernel.nbe.Engine.quote.members then
        withMainContext do
          let k ← Term.exprToSyntax ((← instantiateMVars (← getMainTarget)).consumeMData.getArg! 2)
          let lemmaName :=
            if group == ``Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
            then `scopeBacking else `quoteBacking
          let frame := mkIdent lemmaName
          evalTactic (← `(tactic|
            (have discharged := ($frame $run).2 $legal $k:term (by keep_backing_assuming)
             keep_backing_assuming)))
        return
      evalTactic (← `(tactic| refine keyUnitBody (fitA := by expose_backing_carrier; infer_instance) $legal $run ?_ ?_))
      let [loop, initial] ← getGoals | throwError "expected a loop frame and initial key"
      setGoals [initial]
      evalTactic (← `(tactic| keep_backing_assuming))
      setGoals [loop]
      evalTactic (← `(tactic|
        (intro j args oracle ih qc results tail run'
         refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run', fun legal' key held => ?_⟩
         (try dsimp only at run')
         keep_backing_member run' ih legal' key)))
    else if head != .anonymous && (← getEnv).contains (head ++ `eq_body) then
      exposeBackingBody run body (head ++ `eq_body)
      evalTactic (← `(tactic| keep_backing_body $run $legal))
    else if body.isLet || body.getAppFn.isLambda then
      evalTactic (← `(tactic| (dsimp only at $run:ident; keep_backing_body $run $legal)))
    else if head != .anonymous && head != ``dite && head != ``ite && !(← withMainContext (isMatcherApp body))
        && (match head with | .str _ s => s != "rec" && s != "casesOn" | _ => true) then
      let callee := mkIdent head
      evalTactic (← `(tactic| (unfold $callee:ident at $run:ident; (try dsimp only at $run:ident); keep_backing_body $run $legal)))
    else
      withMainContext do splitKeyRun run body
      evalTactic (← `(tactic| (keep_backing_branches $run => keep_backing_body $run $legal)))

elab_rules : tactic
  | `(tactic| keep_backing_member $run:ident $ih:ident $legal:ident $k:ident) => do
    if ← closeTrivialKey then return
    let head ← selectKeyRun run
    if head == ``MBody.lift then
      keyLift run ``localHold
      evalTactic (← `(tactic| keep_backing_source $run))
    else if head == ``MBody.bind then
      let lhs ← getRunLhs run
      let mbody := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData
      let fst := (mbody.getArg! (mbody.getAppNumArgs - 2)).consumeMData
      let fstHead := fst.getAppFn.constName?.getD .anonymous
      if fstHead == ``MBody.lift && (fst.appArg!.consumeMData.isAppOf ``Kernel.verified_arena.Arena.push) then
        evalTactic (← `(tactic| (refine keyBindArenaPush $legal $run ?_; (try clear $run:ident); intro a kept stepRun; keep_backing_member stepRun $ih $legal $k)))
      else
        bindBackingGoals run legal #[← callPrefix ih]
        let [first, next] ← getGoals | throwError "expected two bind goals"
        setGoals [first]
        evalTactic (← `(tactic| (intro a mid stepRun; keep_backing_member stepRun $ih $legal $k)))
        let firstGoals ← getGoals
        setGoals [next]
        evalTactic (← `(tactic| (intro a mid legalNext kept stepRun; keep_backing_member stepRun $ih legalNext $k)))
        setGoals (firstGoals ++ (← getGoals))
    else if head == ``MBody.ofBody then
      keyLift run ``keyOfBody
      evalTactic (← `(tactic| keep_backing_body $run $legal))
    else if head == ``MBody.call then
      backingCall run ih legal k
    else
      evalTactic (← `(tactic|
        (split_backing_mbody $run:ident; keep_backing_branches $run => keep_backing_member $run $ih $legal $k)))

elab "derive_body_backing " fn:ident : command => do
  let callee ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let arity ← liftTermElabM do
    let fn ← mkConstWithFreshMVarLevels callee
    forallTelescopeReducing (← inferType fn) fun xs _ => pure xs.size
  let introArgs := (List.range arity).toArray.map (fun i => mkIdent (Name.mkSimple s!"arg{i}"))
  let theoremName := mkIdent (`_root_ ++ bodyFrameName callee)
  elabCommand (← `(command|
    theorem $theoremName : body_backing_spec $fn := by
      intro o key $introArgs:ident* q rest out legal run held
      keep_backing_body run legal))

/-! ### Storage push/rewind backing lemmas -/

private theorem arena_push_storage_backing {α : Type} {a a' : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = .ok a') :
    a'.leases = a.leases ∧ a'.base.flat.isNone = a.base.flat.isNone := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

private theorem storage_record_free_bound_backing {k : ScopeBackingKey}
    {s s' : scope_backend.Storage} {idx free : U32}
    (h : scope_backend.Storage.record_free_bound s idx free = .ok s') (hs : ScopeFit k s) :
    ScopeFit k s' :=
  ScopeFit.of_scopeKey (Layered.Check.HintUnpacked.record_free_bound_key h) hs

local macro "close_storage_lift " h:ident : tactic => `(tactic| (
  unwind $h using [arena_push_storage_backing, Layered.Check.HintUnpacked.record_free_bound_key]
  all_goals
    first
    | (cases Result.ok_injective $h:ident
       obtain ⟨ha, hh, hb⟩ := held
       refine ⟨trivial, ?_, hh, hb⟩
       rw [← ha]
       simp_all only [arenasBackingKey, Prod.mk.injEq, and_self])
    | (cases Result.ok_injective $h:ident; exact ⟨trivial, held⟩)
    | (cases Result.ok_injective $h:ident
       exact ⟨trivial, ScopeFit.of_scopeKey (by assumption) held⟩)
))

theorem Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow := by
  intro o key s node leaf q rest out legal run held
  rw [Twin.Body.Kernel.scope_backend.Storage.push_node_slow.eq_body] at run
  obtain ⟨opt, _, _, run⟩ := body_bind_ok run
  cases opt with
  | none =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    exact ⟨trivial, held⟩
  | some mt =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    exact ⟨trivial, ScopeFit.of_scopeKey (Layered.Check.HintUnpacked.pack_and_push_key fin) held⟩

/-! ### Level-store and Universes backing lemmas -/

derive_body_backing Leap.Host.Twin.Body.Kernel.verified_level_store.intern
derive_body_backing Leap.Host.Twin.Body.Kernel.verified_level_store.make_max
derive_body_backing Leap.Host.Twin.Body.Kernel.verified_level_store.make_imax
derive_body_backing Leap.Host.Twin.Body.Kernel.verified_level_subst.substitute
derive_body_backing Leap.Host.Twin.Body.Kernel.verified_level_store.rewind_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.verified_level_store.rewind
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.level
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.succ
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.max
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.imax
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.subst_level
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.param_levels_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.param_levels
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Universes.rewind
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.level
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.succ
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.max
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.subst_level
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.param_levels
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.new
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.without_native

/-! ### Expression storage and Terms backing lemmas -/

derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_binary_inline
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_push_inline
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_variable
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.intern_bound
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.intern_binary_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.intern_binary
-- Unfolding `Storage.node` across its hint, inline, and slow push branches.
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.node
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.construct
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.close
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.single
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.many
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.rewind_loop
-- Unfolding `Storage.rewind` across its seven arena truncations and hint cleanup branches.
derive_body_backing Leap.Host.Twin.Body.Kernel.scope_backend.Storage.rewind
derive_body_backing Leap.Host.Twin.Body.Kernel.term.scope_adapter.close
derive_body_backing Leap.Host.Twin.Body.Kernel.term.scope_adapter.single
derive_body_backing Leap.Host.Twin.Body.Kernel.term.scope_adapter.many
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.node
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.constant
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.app
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.apps_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.apps
-- Unfolding `Terms.abstract_range.go` across all expression node constructors.
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.abstract_range.go
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.abstract_range
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.abstract_free
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.subst_at
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.subst
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.subst_many
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels
-- Unfolding `Terms.instantiate_levels.go` across all expression node constructors.
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.instantiate_levels.go
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.instantiate_levels
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.rewind_nodes
derive_body_backing Leap.Host.Twin.Body.Kernel.term.Terms.rewind

end TermsInternal

end Layered.Stateful.BackingKey
