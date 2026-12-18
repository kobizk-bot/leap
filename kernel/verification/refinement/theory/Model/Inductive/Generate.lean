module

public import Model.Inductive.Syntax

/-!
# Recursor generation and restoration

`ExposeStepT`, `OpenTermH.Simple`, `OpenTermH.isWhnfShape`, `FormerOpensT`, `memberHeadT`,
`totalCtorsT`, `GenerateViewsT`, `ScopedG`, `BinderScopeG`, `genBinderIdsG`, `GenInputWFT`,
`instLamsT`, `restoreExprT`, `openBindersT`, `restoreBindersT`, `RestoreViewsT`, `auxTemplate`,
`RestoreMaps`, `restoreMaps`, `GenSortOfT`, `recShapeT`, `GenCtorOfT`, `Term.HasConst`, `GenTerm.HasConst`,
`InstalledPackageT`, `famHead`, `recHead`, `ctorHead`, and `GenRestoreOK`.
-/

@[expose] public section

namespace Model

open Leap.SessionTheory (SessionHead AuxKeyAt)

/-! ### Head exposure, telescope opening, and member helpers -/

/-- One head-exposure step (β, ζ, or strictly positive δ at a safe total definition in `rows₀`,
up to semantic level equality `LvlMapEq`). -/
def ExposeStepT (rows₀ : List Row) (x y : OpenTerm) : Prop :=
  (∃ A b v rest, x.spine = (.lam A b, v :: rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ A v b rest, x.spine = (.letE A v b, rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ n us rest r v h V', x.spine = (.const (.name n) us, rest) ∧
    r ∈ rows₀ ∧ r.name = n ∧ r.kind = .definition v h ∧
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ us.length = r.params.length ∧
    OpenTermH.LvlMapEq (v.toOpen.substLevels r.params us) V' ∧
    y = V'.apps rest)

/-- Purely variable/sort/product syntactic terms (no constants, apps, lets, projections, or literals). -/
def OpenTermH.Simple {Hd : Type} : OpenTermH Hd → Prop
  | .bound _ | .free _ | .sort _ => True
  | .pi d b => d.Simple ∧ b.Simple
  | _ => False

/-- `OpenTermH.mapVars` distributes over iterated applications `OpenTermH.apps`. -/
theorem OpenTermH.mapVars_apps {Hd : Type} (onB onF : Nat → Nat → OpenTermH Hd) (d : Nat) :
    ∀ (f : OpenTermH Hd) (xs : List (OpenTermH Hd)),
      (f.apps xs).mapVars onB onF d =
        (f.mapVars onB onF d).apps (xs.map (OpenTermH.mapVars onB onF d))
  | _, [] => rfl
  | f, x :: xs => OpenTermH.mapVars_apps onB onF d (.app f x) xs

theorem OpenTermH.simple_mapVars {Hd : Type} (onB onF : Nat → Nat → OpenTermH Hd)
    (hB : ∀ d i, (onB d i).Simple) (hF : ∀ d x, (onF d x).Simple) :
    ∀ (d : Nat) {e : OpenTermH Hd}, e.Simple → (e.mapVars onB onF d).Simple
  | d, .bound i, _ => hB d i
  | d, .free x, _ => hF d x
  | _, .sort _, _ => trivial
  | d, .pi _ _, ⟨ha, hb⟩ => ⟨simple_mapVars onB onF hB hF d ha, simple_mapVars onB onF hB hF (d + 1) hb⟩

/-- Syntactic shapes that `Checker::is_whnf` (`check.rs:431-455`) recognizes without looking up a row. -/
def OpenTermH.isWhnfShape {Hd : Type} : OpenTermH Hd → Bool
  | .pi _ _ | .sort _ | .free _ | .bound _ | .lam _ _ | .natLit _ | .strLit _ => true
  | _ => false

/-- Syntactic opening of a former type's telescope: a `Π` is peeled keeping any `Simple` domain
unchanged (non-simple domains may have gadgets stripped by `unannotated` or convert up to `defeq`,
certified by `FormerReadsT`); any non-WHNF-shape term may be replaced by its `Checker::whnf` reduct. -/
inductive FormerOpensT : OpenTerm → List OpenBinderT → OpenTerm → Prop where
  | done {x} : FormerOpensT x List.nil x
  | reduce {x y bs z} : x.isWhnfShape = false → FormerOpensT y bs z → FormerOpensT x bs z
  | peel {A A' B i bs z} : (A.Simple → A' = A) →
      FormerOpensT (B.substOne (.free i) 0) bs z →
      FormerOpensT (.pi A B) ((i, A') :: bs) z

def memberHeadT (b : BlockDecl) (reg : Registry) (t : Nat) : Option SessionHead :=
  if ht : t < b.types.length then some (.name (b.types[t]).sig.name)
  else if t - b.types.length < reg.length then some (.priv (t - b.types.length))
  else none

def totalCtorsT (b : BlockDecl) : Nat :=
  b.types.foldl (fun acc t => acc + t.ctors.length) 0

/-! ### Generation (`GenerateViewsT`, `GenInputWFT`) -/

/-- The recursor package built from the opened binders (ported from `SessionTheory.GenerateViews`). -/
def GenerateViewsT {k : Nat} (P : List (OpenBinderH GenHead)) (sorts : Fin k → GenSortT k)
    (blockLevels recLevels : List ULevel) (recNames : List Name) (elim : ULevel) (kFlag : Bool) :
    List GeneratedMemberG :=
  let ids := List.ofFn (fun j : Fin k => j)
  let major := fun j =>
    ((sorts j).majorId,
      OpenTermH.apps (.const (sorts j).family blockLevels)
        (OpenTermH.vars P ++ OpenTermH.vars (sorts j).indices))
  let M := ids.map fun j =>
    ((sorts j).motiveId, OpenTermH.bindRaw false ((sorts j).indices ++ [major j]) (.sort elim))
  let fx := fun (c : GenCtorT k) (h : GenIHT k c.fields.length) =>
    OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)
  let minor := fun j (c : GenCtorT k) =>
    let cv := OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars P ++ OpenTermH.vars c.fields)
    let target := OpenTermH.apps (.free (sorts j).motiveId) (c.resultIndices ++ [cv])
    let hs := c.ihs.map fun h =>
      (h.ihId, OpenTermH.bindRaw false h.args
        (OpenTermH.apps (.free (sorts h.target).motiveId) (h.indices ++ [fx c h])))
    (c.minorId, OpenTermH.bindRaw false (c.fields ++ hs) target)
  let m := ids.flatMap fun j => (sorts j).ctors.map (minor j)
  let pre := P ++ M ++ m
  let rule := fun (c : GenCtorT k) =>
    let hs := c.ihs.map fun h =>
      OpenTermH.bindRaw true h.args
        (OpenTermH.apps (.const (sorts h.target).recName recLevels)
          (OpenTermH.vars pre ++ h.indices ++ [fx c h]))
    (c.name, c.fields.length,
      OpenTermH.bindRaw true (pre ++ c.fields)
        (OpenTermH.apps (.free c.minorId) (OpenTermH.vars c.fields ++ hs)))
  ids.map fun j =>
    let s := sorts j
    { name := s.recName, universes := recNames, owner := s.family, nparams := P.length,
      nindices := s.indices.length, nmotives := k, nminors := m.length, k := kFlag,
      type := OpenTermH.bindRaw false (pre ++ s.indices ++ [major j])
        (OpenTermH.apps (.free s.motiveId) (OpenTermH.vars s.indices ++ [.free s.majorId])),
      rules := s.ctors.map rule }

/-- A `GenTerm` whose free locals are among `xs` and whose bound indices are below `d`. -/
def ScopedG (xs : List Nat) (d : Nat) : GenTerm → Prop
  | .bound i => i < d
  | .free x => x ∈ xs
  | .app f a => ScopedG xs d f ∧ ScopedG xs d a
  | .pi a b | .lam a b => ScopedG xs d a ∧ ScopedG xs (d + 1) b
  | .letE t v b => ScopedG xs d t ∧ ScopedG xs d v ∧ ScopedG xs (d + 1) b
  | .proj _ _ b => ScopedG xs d b
  | .sort _ | .const _ _ | .natLit _ | .strLit _ => True

/-- Each binder's domain is scoped by `xs` and the earlier binders. -/
def BinderScopeG (xs : List Nat) : List (OpenBinderH GenHead) → Prop
  | List.nil => True
  | (x, t) :: bs => ScopedG xs 0 t ∧ BinderScopeG (x :: xs) bs

/-- Every local id bound by the generator. -/
def genBinderIdsG {k : Nat} (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k) : List Nat :=
  P.map Prod.fst ++ (List.finRange k).flatMap fun j =>
    (s j).indices.map Prod.fst ++ [(s j).majorId, (s j).motiveId] ++
    (s j).ctors.flatMap fun c => c.fields.map Prod.fst ++
      (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]

/-- Well-formedness of the generator's input binder lists. -/
def GenInputWFT {k : Nat} (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k)
    (arity : Fin k → Nat)
    (shape : (j : Fin k) → (c : Fin (s j).ctors.length) →
      Fin ((s j).ctors[c].fields.length) → Option Nat) : Prop :=
  let ps := P.map Prod.fst
  (genBinderIdsG P s).Nodup ∧ BinderScopeG List.nil P ∧ ∀ j,
    (s j).indices.length = arity j ∧ BinderScopeG ps (s j).indices ∧
    ∀ ci : Fin (s j).ctors.length,
      let c := (s j).ctors[ci]
      let fs := c.fields.map Prod.fst
      BinderScopeG ps c.fields ∧ c.resultIndices.length = arity j ∧
      (∀ e ∈ c.resultIndices, ScopedG (ps ++ fs) 0 e) ∧
      c.ihs.map GenIHT.field = (List.finRange c.fields.length).filter
        (fun f => (shape j ci f).isSome) ∧
      ∀ h ∈ c.ihs,
        let pfx := ps ++ fs.take h.field.val
        shape j ci h.field = some h.args.length ∧ BinderScopeG pfx h.args ∧
        h.indices.length = arity h.target ∧
        ∀ e ∈ h.indices, ScopedG (pfx ++ h.args.map Prod.fst) 0 e

/-! ### Restoration (`restoreExprT`, `restoreBindersT`, `RestoreViewsT`, `restoreMaps`) -/

theorem OpenTermH.spine_args_lt {Hd : Type} [SizeOf Hd] :
    ∀ (e : OpenTermH Hd), ∀ x ∈ e.spine.2, sizeOf x < sizeOf e
  | .app f a, x, hx => by
    simp only [OpenTermH.spine] at hx
    rcases List.mem_append.mp hx with h | h
    · have := spine_args_lt f x h
      simp only [OpenTermH.app.sizeOf_spec]; omega
    · simp only [List.mem_singleton] at h
      subst h; simp only [OpenTermH.app.sizeOf_spec]; omega
  | .bound _, _, hx | .free _, _, hx | .sort _, _, hx | .const _ _, _, hx | .lam _ _, _, hx
  | .pi _ _, _, hx | .letE _ _ _, _, hx | .proj _ _ _, _, hx | .natLit _, _, hx | .strLit _, _, hx => by
    simp [OpenTermH.spine] at hx

/-- Substitute `vs` successively into the leading λ binders of `t`. -/
def instLamsT : GenTerm → List GenTerm → Option GenTerm
  | t, List.nil => some t
  | .lam _ body, v :: vs => instLamsT (body.substOne v 0) vs
  | _, _ :: _ => none

/-- Restore private heads to their public forms on a maximal constant spine. -/
def restoreExprT (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (e : GenTerm) : Option GenTerm :=
  let rebuild : Option GenTerm :=
    match _he : e with
    | .app f a =>
      (restoreExprT P template recName f).bind fun f' =>
        (restoreExprT P template recName a).map (.app f')
    | .lam A b =>
      (restoreExprT P template recName A).bind fun A' =>
        (restoreExprT P template recName b).map (.lam A')
    | .pi A b =>
      (restoreExprT P template recName A).bind fun A' =>
        (restoreExprT P template recName b).map (.pi A')
    | .letE A v b =>
      (restoreExprT P template recName A).bind fun A' =>
        (restoreExprT P template recName v).bind fun v' =>
          (restoreExprT P template recName b).map (.letE A' v')
    | .proj n i x => (restoreExprT P template recName x).map (.proj n i)
    | x => some x
  match hs : e.spine with
  | (.const n us, args) =>
    let rargs := args.attach.mapM fun a =>
      have := OpenTermH.spine_args_lt e a.1 (hs ▸ a.2)
      restoreExprT P template recName a.1
    match recName n, template n with
    | some n', _ => rargs.map (OpenTermH.apps (.const n' us))
    | none, some t =>
      if P.length ≤ args.length then
        rargs.bind fun rs =>
          (instLamsT (OpenTermH.bindRaw true P t) (rs.take P.length)).map
            (OpenTermH.apps · (rs.drop P.length))
      else none
    | none, none => rebuild
  | _ => rebuild
termination_by sizeOf e
decreasing_by
  all_goals first | assumption | (subst _he; simp_wf)
  all_goals omega

/-- Open successive Π or λ bodies at the given locals. -/
def openBindersT : GenTerm → List GenTerm → Option GenTerm
  | t, List.nil => some t
  | .pi _ body, v :: vs => openBindersT (body.substOne v 0) vs
  | .lam _ body, v :: vs => openBindersT (body.substOne v 0) vs
  | _, _ :: _ => none

/-- Restore a type or right-hand side below its parameter binders, closing them again with the
initial binder kind. -/
def restoreBindersT (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (e : GenTerm) : Option GenTerm :=
  let lambda := match e with
    | .lam _ _ => true
    | _ => false
  (openBindersT e (OpenTermH.vars P)).bind fun body =>
    (restoreExprT P template recName body).map (OpenTermH.bindRaw lambda P)

/-- Restoration of the generated package; the identity when `registryEmpty = true`. -/
def RestoreViewsT (registryEmpty : Bool) (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName ownerName ctorLabel : GenHead → Option GenHead)
    (G : List GeneratedMemberG) : Option (List GeneratedMemberG) :=
  if registryEmpty then some G else
  G.mapM fun m =>
    (restoreBindersT P template recName m.type).bind fun ty =>
      (m.rules.mapM fun r =>
        (restoreBindersT P template recName r.2.2).map fun rhs =>
          ((ctorLabel r.1).getD r.1, r.2.1, rhs)).map fun rules =>
        { m with
          name := (recName m.name).getD m.name
          owner := (ownerName m.owner).getD m.owner
          type := ty
          rules := rules }

/-- The saved application of the entry with key `key`, headed by `n` (its container, or one of that
container's constructors), over the parameter locals of `P`. -/
def auxTemplate (P : List (OpenBinderH GenHead)) (key : AuxKeyAt SessionHead Name) (n : Name) :
    GenTerm :=
  (OpenTerm.toGen ((key.abstractedParams.map OpenTerm.ofDExpr).foldl OpenTermH.app
      (OpenTermH.const (.name n) (key.rawLevels.map ULevel.ofRaw)))).openAt (P.map Prod.fst)

structure RestoreMaps where
  template : GenHead → Option GenTerm
  recName : GenHead → Option GenHead
  ownerName : GenHead → Option GenHead
  ctorLabel : GenHead → Option GenHead

def restoreMaps (b : BlockDecl) (syn : BlockSyn b)
    (ctorNames : Fin syn.registry.length → List Name) : RestoreMaps where
  template
    | .privFam a => if h : a < syn.registry.length then
        some (auxTemplate syn.genP syn.registry[a].key syn.registry[a].key.containerOcc) else none
    | .privCtor a c => if h : a < syn.registry.length then
        ((ctorNames ⟨a, h⟩)[c]?).map (auxTemplate syn.genP syn.registry[a].key) else none
    | _ => none
  recName
    | .privRec a => (b.types[0]?).map fun t => .name (.str t.sig.name s!"rec_{a + 1}")
    | _ => none
  ownerName
    | .privFam a => (syn.registry[a]?).map fun e => .name e.key.containerOcc
    | _ => none
  ctorLabel
    | .privCtor a c => if h : a < syn.registry.length then
        ((ctorNames ⟨a, h⟩)[c]?).map .name else none
    | _ => none

/-! ### Generator input, installed package, and `GenRestoreOK` -/

def GenSortOfT {k : Nat} (isFirst : Bool) (genP : List (OpenBinderH GenHead))
    (former : OpenTerm) (s : GenSortT k) : Prop :=
  ∃ (P' idx : List OpenBinderT) (l : ULevel),
    P'.map Prod.fst = genP.map Prod.fst ∧
    (isFirst = true → P'.map OpenBinderT.toGen = genP) ∧
    idx.map OpenBinderT.toGen = s.indices ∧
    FormerOpensT former (P' ++ idx) (.sort l)

def recShapeT (P earlier args : List (OpenBinderH GenHead)) (head : GenTerm)
    (indices : List GenTerm) : GenTerm :=
  OpenTermH.bindRaw false (P ++ earlier ++ args) (head.apps (OpenTermH.vars P ++ indices))

def GenCtorOfT (unary binary : List Name) (genP : List (OpenBinderH GenHead)) (root : OpenTerm)
    (memberHead : Nat → Option GenTerm) {p r k : Nat} (exits : List (FieldExitT p r))
    (shapes : List (Option GenTerm)) (j : Nat) (gc : GenCtorT k) : Prop :=
  (∃ (own written stripped : List OpenBinderT) (ret : OpenTerm),
    own.map Prod.fst = genP.map Prod.fst ∧
    root = OpenTermH.bindRaw false own (OpenTermH.bindRaw false written ret) ∧
    List.Forall₂ (fun w f => w.1 = f.1 ∧ UnannotatesT unary binary w.2 f.2) written stripped ∧
    stripped.map OpenBinderT.toGen = gc.fields ∧
    ∃ hd, memberHead j = some hd ∧
      ret.toGen.spine = (hd, OpenTermH.vars genP ++ gc.resultIndices)) ∧
  exits.length = gc.fields.length ∧ shapes.length = gc.fields.length ∧
  gc.ihs.map (fun ih => ih.field.val) = (List.range gc.fields.length).filter (fun g =>
    match exits[g]? with
    | some (.recursive _ _) => true
    | _ => false) ∧
  ∀ ih ∈ gc.ihs, ∃ t indices shape, exits[ih.field.val]? = some (.recursive t indices) ∧
    ih.target.val = (match t with | .inl s => s.val | .inr a => p + a.val) ∧
    shapes[ih.field.val]? = some (some shape) ∧
    ∃ hd, memberHead ih.target.val = some hd ∧
      OpenTermH.openPis shape
          (OpenTermH.vars genP ++ OpenTermH.vars (gc.fields.take ih.field.val)) =
        some (OpenTermH.bindRaw false ih.args (hd.apps (OpenTermH.vars genP ++ ih.indices)))

/-- Every universe parameter occurring in `l` belongs to `ps`. -/
def ULevel.ParamsIn (ps : List Name) : ULevel → Prop
  | .zero => True
  | .succ l => l.ParamsIn ps
  | .max a b => a.ParamsIn ps ∧ b.ParamsIn ps
  | .imax a b => a.ParamsIn ps ∧ b.ParamsIn ps
  | .param n => n ∈ ps

/-- Every universe parameter occurring anywhere in `t` belongs to `ps`. -/
def Term.LevelsIn (ps : List Name) : Term → Prop
  | .bound _ | .free _ | .natLit _ | .strLit _ => True
  | .sort l => l.ParamsIn ps
  | .const _ ls => ∀ l ∈ ls, l.ParamsIn ps
  | .app f a => f.LevelsIn ps ∧ a.LevelsIn ps
  | .lam t b | .pi t b => t.LevelsIn ps ∧ b.LevelsIn ps
  | .letE t v b => t.LevelsIn ps ∧ v.LevelsIn ps ∧ b.LevelsIn ps
  | .proj _ _ s => s.LevelsIn ps

/-- Every universe parameter occurring anywhere in an open term belongs to `ps`, independent of heads. -/
def OpenTermH.LevelsIn {Hd : Type} (ps : List Name) : OpenTermH Hd → Prop
  | .bound _ | .free _ | .natLit _ | .strLit _ => True
  | .sort l => l.ParamsIn ps
  | .const _ ls => ∀ l ∈ ls, l.ParamsIn ps
  | .app f a => f.LevelsIn ps ∧ a.LevelsIn ps
  | .lam t b | .pi t b => t.LevelsIn ps ∧ b.LevelsIn ps
  | .letE t v b => t.LevelsIn ps ∧ v.LevelsIn ps ∧ b.LevelsIn ps
  | .proj _ _ s => s.LevelsIn ps

/-- Mapping heads preserves universe parameter membership in `ps`. -/
theorem OpenTermH.levelsIn_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) {ps : List Name} :
    ∀ {t : OpenTermH Hd₁}, (t.mapHead f).LevelsIn ps ↔ t.LevelsIn ps
  | .bound _ | .free _ | .natLit _ | .strLit _ | .sort _ | .const _ _ => Iff.rfl
  | .app a b | .lam a b | .pi a b =>
    and_congr (OpenTermH.levelsIn_mapHead f (t := a)) (OpenTermH.levelsIn_mapHead f (t := b))
  | .letE t v b =>
    and_congr (OpenTermH.levelsIn_mapHead f (t := t))
      (and_congr (OpenTermH.levelsIn_mapHead f (t := v)) (OpenTermH.levelsIn_mapHead f (t := b)))
  | .proj _ _ s => OpenTermH.levelsIn_mapHead f (t := s)

/-- Variable substitution preserves `LevelsIn ps` when all replacements lie in `ps`. -/
theorem OpenTermH.levelsIn_mapVars {Hd : Type} {ps : List Name}
    {fb ff : Nat → Nat → OpenTermH Hd}
    (hfb : ∀ d i, (fb d i).LevelsIn ps) (hff : ∀ d x, (ff d x).LevelsIn ps) :
    ∀ {t : OpenTermH Hd} (d : Nat), t.LevelsIn ps → (t.mapVars fb ff d).LevelsIn ps
  | .bound i, d, _ => hfb d i
  | .free x, d, _ => hff d x
  | .sort _, _, h | .const _ _, _, h => h
  | .app f a, d, ⟨h1, h2⟩ =>
    ⟨OpenTermH.levelsIn_mapVars hfb hff (t := f) d h1,
     OpenTermH.levelsIn_mapVars hfb hff (t := a) d h2⟩
  | .lam t b, d, ⟨h1, h2⟩ =>
    ⟨OpenTermH.levelsIn_mapVars hfb hff (t := t) d h1,
     OpenTermH.levelsIn_mapVars hfb hff (t := b) (d + 1) h2⟩
  | .pi t b, d, ⟨h1, h2⟩ =>
    ⟨OpenTermH.levelsIn_mapVars hfb hff (t := t) d h1,
     OpenTermH.levelsIn_mapVars hfb hff (t := b) (d + 1) h2⟩
  | .letE t v b, d, ⟨h1, h2, h3⟩ =>
    ⟨OpenTermH.levelsIn_mapVars hfb hff (t := t) d h1,
     OpenTermH.levelsIn_mapVars hfb hff (t := v) d h2,
     OpenTermH.levelsIn_mapVars hfb hff (t := b) (d + 1) h3⟩
  | .proj _ _ s, d, h => OpenTermH.levelsIn_mapVars hfb hff (t := s) d h
  | .natLit _, _, _ | .strLit _, _, _ => trivial

/-- Shifting bound indices preserves `LevelsIn ps`. -/
theorem OpenTermH.levelsIn_shift {Hd : Type} {ps : List Name}
    {t : OpenTermH Hd} (k : Nat) (ht : t.LevelsIn ps) : (t.shift k).LevelsIn ps :=
  OpenTermH.levelsIn_mapVars (fun _ _ => by dsimp [OpenTermH.LevelsIn])
    (fun _ _ => by dsimp [OpenTermH.LevelsIn]) 0 ht

/-- Substituting a term in `LevelsIn ps` for a bound variable preserves `LevelsIn ps`. -/
theorem OpenTermH.levelsIn_substOne {Hd : Type} {ps : List Name} {v : OpenTermH Hd}
    (hv : v.LevelsIn ps) {t : OpenTermH Hd} (d : Nat) (ht : t.LevelsIn ps) :
    (t.substOne v d).LevelsIn ps :=
  OpenTermH.levelsIn_mapVars
    (fun d' i => by
      by_cases h1 : i < d'
      · simp [h1, OpenTermH.LevelsIn]
      · by_cases h2 : i = d'
        · simp [h2]; exact OpenTermH.levelsIn_shift d' hv
        · simp [h1, h2, OpenTermH.LevelsIn])
    (fun _ _ => by dsimp [OpenTermH.LevelsIn]) d ht

private theorem OpenTermH.levelsIn_abstractOne {Hd : Type} {ps : List Name}
    (x : Nat) {t : OpenTermH Hd} (ht : t.LevelsIn ps) : (t.abstractOne x).LevelsIn ps :=
  OpenTermH.levelsIn_mapVars (fun _ _ => by dsimp [OpenTermH.LevelsIn])
    (fun _ _ => by split <;> dsimp [OpenTermH.LevelsIn]) 0 ht

/-- Opening bound variables to free variables preserves `LevelsIn ps`. -/
theorem OpenTermH.levelsIn_openAt {Hd : Type} {ps : List Name}
    (xs : List Nat) {t : OpenTermH Hd} (ht : t.LevelsIn ps) : (t.openAt xs).LevelsIn ps :=
  OpenTermH.levelsIn_mapVars (fun _ _ => by split <;> dsimp [OpenTermH.LevelsIn])
    (fun _ _ => by dsimp [OpenTermH.LevelsIn]) 0 ht

/-- An iterated application lies in `LevelsIn ps` iff its head and every argument do. -/
theorem OpenTermH.levelsIn_apps_iff {Hd : Type} {ps : List Name} :
    ∀ {f : OpenTermH Hd} {xs : List (OpenTermH Hd)},
      (f.apps xs).LevelsIn ps ↔ f.LevelsIn ps ∧ ∀ x ∈ xs, x.LevelsIn ps
  | _, [] => by simp [OpenTermH.apps]
  | f, x :: xs => by
    constructor
    · intro h
      have ⟨hfx, hxs⟩ := (OpenTermH.levelsIn_apps_iff (f := .app f x) (xs := xs)).mp h
      exact ⟨hfx.1, fun z hz => (List.mem_cons.mp hz).elim (fun hEq => hEq ▸ hfx.2) (hxs z)⟩
    · intro ⟨hf, hxs⟩
      exact (OpenTermH.levelsIn_apps_iff (f := .app f x) (xs := xs)).mpr
        ⟨⟨hf, hxs x (List.mem_cons_self ..)⟩, fun z hz => hxs z (List.mem_cons_of_mem _ hz)⟩

/-- Splitting a term in `LevelsIn ps` into its spine preserves `LevelsIn ps` on head and arguments. -/
theorem OpenTermH.levelsIn_spine {Hd : Type} {ps : List Name} :
    ∀ {e : OpenTermH Hd}, e.LevelsIn ps →
      e.spine.1.LevelsIn ps ∧ ∀ x ∈ e.spine.2, x.LevelsIn ps
  | .app f a, ⟨hf, ha⟩ => by
    have ⟨h1, h2⟩ := OpenTermH.levelsIn_spine (e := f) hf
    simp only [OpenTermH.spine]
    exact ⟨h1, fun x hx => (List.mem_append.mp hx).elim (h2 x) (fun h => by simp at h; exact h ▸ ha)⟩
  | .bound _, h | .free _, h | .sort _, h | .const _ _, h | .lam _ _, h
  | .pi _ _, h | .letE _ _ _, h | .proj _ _ _, h | .natLit _, h | .strLit _, h =>
    ⟨h, fun _ hx => nomatch hx⟩

/-- Binding raw open binders over a body in `LevelsIn ps` preserves `LevelsIn ps`. -/
theorem OpenTermH.levelsIn_bindRaw {Hd : Type} {ps : List Name} {isLam : Bool} :
    ∀ {bs : List (OpenBinderH Hd)} {body : OpenTermH Hd},
      (∀ b ∈ bs, b.2.LevelsIn ps) → body.LevelsIn ps →
      (OpenTermH.bindRaw isLam bs body).LevelsIn ps
  | [], _, _, hbody => hbody
  | b :: bs, body, hbs, hbody => by
    have hrest := OpenTermH.levelsIn_bindRaw (isLam := isLam)
      (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hbody
    have habs := OpenTermH.levelsIn_abstractOne b.1 hrest
    cases isLam <;> exact ⟨hbs b (List.mem_cons_self ..), habs⟩

/-- `t` contains a `.const n ls` node at some position. -/
def Term.HasConst (n : Name) (ls : List ULevel) : Term → Prop
  | .const n' ls' => n' = n ∧ ls' = ls
  | .app f a => f.HasConst n ls ∨ a.HasConst n ls
  | .lam t b | .pi t b => t.HasConst n ls ∨ b.HasConst n ls
  | .letE t v b => t.HasConst n ls ∨ v.HasConst n ls ∨ b.HasConst n ls
  | .proj _ _ s => s.HasConst n ls
  | .bound _ | .free _ | .natLit _ | .strLit _ | .sort _ => False

/-- A constant occurrence retains its generated head until restoration assigns names. -/
def GenTerm.HasConst (h : GenHead) (ls : List ULevel) : GenTerm → Prop
  | .const h' ls' => h' = h ∧ ls' = ls
  | .app f a => GenTerm.HasConst h ls f ∨ GenTerm.HasConst h ls a
  | .lam t b | .pi t b => GenTerm.HasConst h ls t ∨ GenTerm.HasConst h ls b
  | .letE t v b => GenTerm.HasConst h ls t ∨ GenTerm.HasConst h ls v ∨ GenTerm.HasConst h ls b
  | .proj _ _ s => GenTerm.HasConst h ls s
  | .bound _ | .free _ | .natLit _ | .strLit _ | .sort _ => False

/-- Conversion to a term preserves each named constant occurrence and its universe arguments. -/
theorem GenTerm.hasConst_of_toTerm? {g : GenTerm} {t : Term} (hconv : g.toTerm? = some t)
    (n : Name) (ls : List ULevel) : t.HasConst n ls → g.HasConst (.name n) ls := by
  induction g generalizing t with
  | const h us =>
    cases h <;> simp [GenTerm.toTerm?] at hconv
    subst t
    simp [Term.HasConst, GenTerm.HasConst]
  | proj h i s ih =>
    cases h <;> simp [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at hconv
    obtain ⟨a, read, rfl⟩ := hconv
    simpa only [Term.HasConst, GenTerm.HasConst] using ih read
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ =>
    simp [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at hconv
    obtain ⟨a, ha, b, hb, rfl⟩ := hconv
    exact Or.imp (ih₁ ha) (ih₂ hb)
  | letE _ _ _ ih₁ ih₂ ih₃ =>
    simp [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at hconv
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hconv
    exact Or.imp (ih₁ ha) (Or.imp (ih₂ hb) (ih₃ hc))
  | _ => simp [GenTerm.toTerm?] at hconv; subst t; simp [Term.HasConst]

def InstalledPackageT (rs : List Row) (p totalCtors : Nat) (G : GeneratedPackageT) : Prop :=
  rs.length = p + totalCtors + G.length ∧
  ∀ j : Fin G.length, ∃ r, rs[p + totalCtors + j.val]? = some r ∧
    r.name = G[j].name ∧ r.params = G[j].universes ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
    OpenTermH.LvlMapEq G[j].type.toOpen r.type.toOpen ∧ r.type.LevelsIn r.params ∧
    ∃ rules, r.kind = .recursor G[j].nparams G[j].nindices G[j].nmotives G[j].nminors rules
        G[j].k G[j].owner ∧
      List.Forall₂ (fun (ri gi : Rule) => ri.ctor = gi.ctor ∧ ri.nfields = gi.nfields ∧
        OpenTermH.LvlMapEq gi.rhs.toOpen ri.rhs.toOpen ∧ ri.rhs.LevelsIn r.params ∧
        ∀ n ls, ri.rhs.HasConst n ls → n ∈ G.map (·.name) → ls = r.params.map ULevel.param)
        rules G[j].rules

def famHead (b : BlockDecl) (syn : BlockSyn b) (j : Nat) : Option GenHead :=
  (memberHeadT b syn.registry j).map SessionHead.toGen

def recHead (b : BlockDecl) (syn : BlockSyn b) (j : Nat) : Option GenHead :=
  if h : j < b.types.length then some (.name (.str (b.types[j]).sig.name "rec"))
  else if j - b.types.length < syn.registry.length then some (.privRec (j - b.types.length)) else none

def ctorHead (b : BlockDecl) (syn : BlockSyn b) (j c : Nat) : Option GenHead :=
  if h : j < b.types.length then ((b.types[j]).ctors[c]?).map fun x => .name x.sig.name
  else if j - b.types.length < syn.registry.length then some (.privCtor (j - b.types.length) c) else none

def GenRestoreOK (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) (rs : List Row) : Prop :=
  let blockLevels := syn.universes.map ULevel.param
  let recLevels := syn.recUniverses.map ULevel.param
  let memberHead : Nat → Option GenTerm := fun t => (famHead b syn t).map (.const · blockLevels)
  ∃ ctorNames : Fin syn.registry.length → List Name,
    (∀ a, ∃ row ∈ rows₀, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx) ∧
    (∀ j : Fin (memberCountT b syn.registry),
      some (syn.genSorts j).family = famHead b syn j.val ∧
      some (syn.genSorts j).recName = recHead b syn j.val ∧
      GenSortOfT (j.val == 0) syn.genP (syn.former j) (syn.genSorts j) ∧
      (syn.genSorts j).ctors.length = ctorsOfT syn.outss j.val ∧
      ∀ (c : Fin (ctorsOfT syn.outss j.val)) (gc : GenCtorT (memberCountT b syn.registry)),
        (syn.genSorts j).ctors[c.val]? = some gc →
        some gc.name = ctorHead b syn j.val c.val ∧
        GenCtorOfT syn.unaryGadgets syn.binaryGadgets syn.genP (syn.expandedRoot j c) memberHead
          (List.ofFn (syn.exits j c))
          (List.ofFn fun g => match syn.exits j c g with
            | .recursive t indices =>
                (memberHead (match t with | .inl s => s.val | .inr a => b.types.length + a.val)).map
                  fun hd =>
                    recShapeT (syn.P.map OpenBinderT.toGen)
                      (((syn.fields j c).take g.val).map OpenBinderT.toGen)
                      ((syn.args j c g).map OpenBinderT.toGen) hd (indices.map OpenTerm.toGen)
            | .ordinary => none)
          j.val gc) ∧
    GenInputWFT syn.genP syn.genSorts (fun j => syn.arity j.val) (fun j c g =>
      if hc : c.val < ctorsOfT syn.outss j.val then
        if hg : g.val < (syn.fields j ⟨c.val, hc⟩).length then
          match syn.exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
          | .recursive _ _ => some (syn.args j ⟨c.val, hc⟩ ⟨g.val, hg⟩).length
          | .ordinary => none
        else none
      else none) ∧
    let M := restoreMaps b syn ctorNames
    ∃ pkg : List GeneratedMemberG,
      RestoreViewsT syn.registry.isEmpty syn.genP M.template M.recName M.ownerName M.ctorLabel
        (GenerateViewsT syn.genP syn.genSorts blockLevels recLevels syn.recUniverses syn.elim syn.kFlag) =
          some pkg ∧
      pkg.mapM GeneratedMemberG.toMemberT? = some syn.restored ∧
      InstalledPackageT rs b.types.length (totalCtorsT b) syn.restored

end Model
