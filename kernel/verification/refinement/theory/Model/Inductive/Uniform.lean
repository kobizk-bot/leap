module

public import Model.Inductive.BlockWF
public import Model.Inductive.FieldExchange
public import Model.Inductive.ReplaceTheory

/-!
# Uniform auxiliary parameters for nested inductives (`Model.Inductive.Uniform`, N2)

1. `prim_aux_params_uniformOccs`: every auxiliary parameter tree targeted by a primary recursive
   field satisfies `Term.UniformOccs`.
2. `uniformOccs_primMap_selfUniformNoRec`: any `Term.UniformOccs` tree read in `bev.fe.pubEnv`
   maps under `primMap ∘ subst Ξ.letSubst` to `Expr.SelfUniformNoRec` in `P.E.snoc (.inductive I)`.
3. `blockOf_primAuxParamsUniform`: discharges `Inductive.NestedSupported₀.primAuxParamsUniform`
   for `blockOf P b syn bev`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Leap.SessionTheory (DExpr SessionHead AuxEntryAt AuxKeyAt ContainerAt ReplaceBodyAt
  ReplaceCtorsAt ReplaceQueueAt ContainerHit SiblingsAt privApp sessionLitSupport
  natLiteralNames stringLiteralNames famAxSigs famAxPrefix famAxHeadOf axEnvPrefix axEnvPrefix_sigs)
open Leap.SessionTheory (canonicalProjTerm_typing_inv)

/-! ### 1. `prim_aux_params_uniformOccs` -/

/-- A `DExpr SessionHead` whose preimage under `OpenTerm.toClosedDExpr ∘ Term.toOpen` satisfies
`Term.UniformOccs primaryNames ps np d`. -/
def DExprUniformOccs (primaryNames ps : List Name) (np d : Nat) (e : DExpr SessionHead) : Prop :=
  ∃ t : Term, OpenTerm.toClosedDExpr t.toOpen = some e ∧ t.UniformOccs primaryNames ps np d

private theorem ulevel_ofRaw_toRaw : ∀ l : ULevel, ULevel.ofRaw l.toRaw = l
  | .zero => rfl
  | .succ l => congrArg ULevel.succ (ulevel_ofRaw_toRaw l)
  | .max a b => congrArg₂ ULevel.max (ulevel_ofRaw_toRaw a) (ulevel_ofRaw_toRaw b)
  | .imax a b => congrArg₂ ULevel.imax (ulevel_ofRaw_toRaw a) (ulevel_ofRaw_toRaw b)
  | .param _ => rfl

private theorem ulevel_toRaw_ofRaw : ∀ r : RawUniv, (ULevel.ofRaw r).toRaw = r
  | .zero => rfl
  | .succ r => congrArg RawUniv.succ (ulevel_toRaw_ofRaw r)
  | .max a b => congrArg₂ RawUniv.max (ulevel_toRaw_ofRaw a) (ulevel_toRaw_ofRaw b)
  | .imax a b => congrArg₂ RawUniv.imax (ulevel_toRaw_ofRaw a) (ulevel_toRaw_ofRaw b)
  | .param _ => rfl

private theorem openTerm_toClosedDExpr_ofDExpr :
    ∀ d : DExpr SessionHead, OpenTerm.toClosedDExpr (OpenTerm.ofDExpr d) = some d
  | .bound _ => rfl
  | .sort u => by simp [OpenTerm.ofDExpr, OpenTerm.toClosedDExpr, ulevel_toRaw_ofRaw]
  | .const hd us => by
      simp only [OpenTerm.ofDExpr, OpenTerm.toClosedDExpr, List.map_map, Function.comp_def,
        ulevel_toRaw_ofRaw, List.map_id']
  | .app f a => by
      simp only [OpenTerm.ofDExpr, OpenTerm.toClosedDExpr,
        openTerm_toClosedDExpr_ofDExpr f, openTerm_toClosedDExpr_ofDExpr a]; rfl
  | .lam t b => by
      simp only [OpenTerm.ofDExpr, OpenTerm.toClosedDExpr,
        openTerm_toClosedDExpr_ofDExpr t, openTerm_toClosedDExpr_ofDExpr b]; rfl
  | .pi t b => by
      simp only [OpenTerm.ofDExpr, OpenTerm.toClosedDExpr,
        openTerm_toClosedDExpr_ofDExpr t, openTerm_toClosedDExpr_ofDExpr b]; rfl
  | .letE t v b => by
      simp only [OpenTerm.ofDExpr, OpenTerm.toClosedDExpr,
        openTerm_toClosedDExpr_ofDExpr t, openTerm_toClosedDExpr_ofDExpr v,
        openTerm_toClosedDExpr_ofDExpr b]; rfl
  | .proj o i s => by
      simp only [OpenTerm.ofDExpr, OpenTerm.toClosedDExpr, openTerm_toClosedDExpr_ofDExpr s]; rfl
  | .natLit _ => rfl
  | .strLit _ => rfl

private theorem openTerm_ofDExpr_toClosedDExpr_toOpen (priv : Nat → Name) :
    ∀ {t : Term} {d : DExpr SessionHead},
      OpenTerm.toClosedDExpr t.toOpen = some d → OpenTerm.close priv (OpenTerm.ofDExpr d) = t
  | .bound _, _, h => by cases h; rfl
  | .free _, _, h => by cases h
  | .sort l, _, h => by
      cases h; simp only [OpenTerm.ofDExpr, OpenTerm.close, ulevel_ofRaw_toRaw]
  | .const n us, _, h => by
      cases h
      simp only [OpenTerm.ofDExpr, OpenTerm.close, SessionHead.close, List.map_map,
        Function.comp_def, ulevel_ofRaw_toRaw, List.map_id']
  | .app f a, _, h => by
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at h
      obtain ⟨df, hdf, da, hda, rfl⟩ := h
      exact congrArg₂ Term.app (openTerm_ofDExpr_toClosedDExpr_toOpen priv hdf)
        (openTerm_ofDExpr_toClosedDExpr_toOpen priv hda)
  | .lam A b, _, h => by
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at h
      obtain ⟨dA, hdA, db, hdb, rfl⟩ := h
      exact congrArg₂ Term.lam (openTerm_ofDExpr_toClosedDExpr_toOpen priv hdA)
        (openTerm_ofDExpr_toClosedDExpr_toOpen priv hdb)
  | .pi A b, _, h => by
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at h
      obtain ⟨dA, hdA, db, hdb, rfl⟩ := h
      exact congrArg₂ Term.pi (openTerm_ofDExpr_toClosedDExpr_toOpen priv hdA)
        (openTerm_ofDExpr_toClosedDExpr_toOpen priv hdb)
  | .letE A v b, _, h => by
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at h
      obtain ⟨dA, hdA, dv, hdv, db, hdb, rfl⟩ := h
      simp only [OpenTerm.ofDExpr, OpenTerm.close,
        openTerm_ofDExpr_toClosedDExpr_toOpen priv hdA,
        openTerm_ofDExpr_toClosedDExpr_toOpen priv hdv,
        openTerm_ofDExpr_toClosedDExpr_toOpen priv hdb]
  | .proj o i s, _, h => by
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at h
      obtain ⟨ds, hds, rfl⟩ := h
      exact congrArg (Term.proj o i) (openTerm_ofDExpr_toClosedDExpr_toOpen priv hds)
  | .natLit _, _, h => by cases h; rfl
  | .strLit _, _, h => by cases h; rfl

private theorem toClosedDExpr_toOpen_apps {f : Term} {xs : List Term} {df : DExpr SessionHead}
    {dxs : List (DExpr SessionHead)}
    (hf : OpenTerm.toClosedDExpr f.toOpen = some df)
    (hxs : List.Forall₂ (fun x dx => OpenTerm.toClosedDExpr x.toOpen = some dx) xs dxs) :
    OpenTerm.toClosedDExpr (Term.apps f xs).toOpen = some (dxs.foldl DExpr.app df) := by
  induction hxs generalizing f df with
  | nil => exact hf
  | cons hx _ ih =>
    exact ih (by simp only [Term.toOpen, OpenTerm.toClosedDExpr, hf, hx]; rfl)

private theorem dexpr_spine_foldl_app {Hd : Type} (f : DExpr Hd) (xs : List (DExpr Hd)) :
    (xs.foldl DExpr.app f).spine = (f.spine.1, f.spine.2 ++ xs) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, DExpr.spine, List.append_assoc, List.cons_append, List.nil_append]

private theorem toClosedDExpr_toOpen_noPriv {t : Term} {e : DExpr SessionHead}
    (h : OpenTerm.toClosedDExpr t.toOpen = some e) (a : Nat) :
    ¬ e.Mentions (fun hd => hd = .priv a) (fun _ _ => False) := by
  induction t generalizing e with
  | bound _ | sort _ => cases h; intro hm; exact hm
  | natLit _ | strLit _ => cases h; intro ⟨_, hm, _⟩; exact hm
  | free _ => cases h
  | const n us => cases h; intro hm; cases hm
  | app f x ihf ihx =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at h
    obtain ⟨df, hdf, dx, hdx, rfl⟩ := h
    rintro (h1 | h2)
    · exact ihf hdf h1
    · exact ihx hdx h2
  | lam A b ihA ihb | pi A b ihA ihb =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at h
    obtain ⟨dA, hdA, db, hdb, rfl⟩ := h
    rintro (h1 | h2)
    · exact ihA hdA h1
    · exact ihb hdb h2
  | letE A v b ihA ihv ihb =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at h
    obtain ⟨dA, hdA, dv, hdv, db, hdb, rfl⟩ := h
    rintro (h1 | h2 | h3)
    · exact ihA hdA h1
    · exact ihv hdv h2
    · exact ihb hdb h3
  | proj o i s ihs =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at h
    obtain ⟨ds, hds, rfl⟩ := h
    rintro (h1 | h2)
    · cases h1
    · exact ihs hds h2

private theorem uniformOccs_spine_args {primaryNames ps : List Name} {np d : Nat}
    {t : Term} {e : DExpr SessionHead} {n : Name} {ls : List RawUniv} {args : List (DExpr SessionHead)}
    (hu : t.UniformOccs primaryNames ps np d)
    (he : OpenTerm.toClosedDExpr t.toOpen = some e)
    (hsp : e.spine = (.const (.name n) ls, args))
    (hn : n ∉ primaryNames) :
    ∀ arg ∈ args, DExprUniformOccs primaryNames ps np d arg := by
  induction hu generalizing e args with
  | @occ d' m hm =>
    have hocc : OpenTerm.toClosedDExpr
        (Term.apps (.const m (ps.map ULevel.param))
          (List.ofFn fun q : Fin np => Term.bound (d' + (np - 1 - q.val)))).toOpen =
        some ((List.ofFn fun q : Fin np => DExpr.bound (d' + (np - 1 - q.val))).foldl DExpr.app
          (.const (.name m) (ps.map RawUniv.param))) := by
      refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
      rw [List.forall₂_iff_get]
      exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
    rw [hocc] at he
    cases he
    rw [dexpr_spine_foldl_app] at hsp
    simp only [DExpr.spine, Prod.mk.injEq, DExpr.const.injEq, SessionHead.name.injEq] at hsp
    exact absurd (hsp.1.1 ▸ hm) hn
  | const _ =>
    cases he; simp only [DExpr.spine, Prod.mk.injEq] at hsp
    rw [← hsp.2]; intro _ ha; cases ha
  | @app d' f a hf ha ihf _ =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨df, hdf, da, hda, rfl⟩ := he
    simp only [DExpr.spine, Prod.mk.injEq] at hsp
    obtain ⟨h1, h2⟩ := hsp
    intro arg harg
    rw [← h2] at harg
    rcases List.mem_append.mp harg with hmem | hmem
    · exact ihf hdf (Prod.ext h1 rfl) arg hmem
    · rw [List.mem_singleton.mp hmem]; exact ⟨a, hda, ha⟩
  | lam _ _ _ _ | pi _ _ _ _ =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨_, _, _, _, rfl⟩ := he; simp [DExpr.spine] at hsp
  | letE _ _ _ _ _ _ =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨_, _, _, _, _, _, rfl⟩ := he; simp [DExpr.spine] at hsp
  | proj _ _ _ =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨_, _, rfl⟩ := he; simp [DExpr.spine] at hsp
  | bound | sort | natLit _ | strLit _ =>
    cases he; simp [DExpr.spine] at hsp
  | free => cases he

private theorem dexpr_abstractParam_foldl_app {Hd : Type} {np cb inner : Nat}
    {f : DExpr Hd} {xs : List (DExpr Hd)} {f' : DExpr Hd} {xs' : List (DExpr Hd)}
    (hf : DExpr.abstractParam np cb inner f = some f')
    (hxs : xs.mapM (DExpr.abstractParam np cb inner) = some xs') :
    DExpr.abstractParam np cb inner (xs.foldl DExpr.app f) = some (xs'.foldl DExpr.app f') := by
  induction xs generalizing f f' xs' with
  | nil => cases hxs; exact hf
  | cons x xs ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hxs
    obtain ⟨x', hx', tl', htl', rfl⟩ := hxs
    exact ih (f' := f'.app x') (by simp only [DExpr.abstractParam, Bind.bind, hf, hx', Option.bind_some]) htl'

private theorem uniformOccs_abstractParam {primaryNames ps : List Name} {np cb : Nat} :
    ∀ {inner : Nat} {t : Term} {e e' : DExpr SessionHead},
      t.UniformOccs primaryNames ps np (cb + inner) →
      OpenTerm.toClosedDExpr t.toOpen = some e →
      DExpr.abstractParam np cb inner e = some e' →
      DExprUniformOccs primaryNames ps np inner e' := by
  intro inner t e e' hu
  generalize hd : cb + inner = depth at hu
  induction hu generalizing inner e e' with
  | @occ d' n hn =>
    subst hd
    intro he habs
    have hocc : OpenTerm.toClosedDExpr
        (Term.apps (.const n (ps.map ULevel.param))
          (List.ofFn fun q : Fin np => Term.bound (cb + inner + (np - 1 - q.val)))).toOpen =
        some ((List.ofFn fun q : Fin np => DExpr.bound (cb + inner + (np - 1 - q.val))).foldl DExpr.app
          (.const (.name n) (ps.map RawUniv.param))) := by
      refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
      rw [List.forall₂_iff_get]
      exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
    rw [hocc] at he; cases he
    have hmap : (List.ofFn fun q : Fin np => (DExpr.bound (cb + inner + (np - 1 - q.val)) : DExpr SessionHead)).mapM
        (DExpr.abstractParam np cb inner) =
        some (List.ofFn fun q : Fin np => (DExpr.bound (inner + (np - 1 - q.val)) : DExpr SessionHead)) := by
      have hlist : ∀ (l : List Nat), (∀ idx ∈ l, inner + cb ≤ idx ∧ idx < inner + cb + np) →
          (l.map (DExpr.bound : Nat → DExpr SessionHead)).mapM (DExpr.abstractParam np cb inner) =
          some (l.map fun idx => (DExpr.bound (idx - cb) : DExpr SessionHead)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons idx l ihl =>
          intro hl
          have hidx := hl idx (List.mem_cons_self ..)
          have h1 : ¬ idx < inner := by omega
          have h2 : ¬ idx < inner + cb := by omega
          have h3 : idx < inner + cb + np := hidx.2
          simp only [List.map_cons, List.mapM_cons, DExpr.abstractParam, h1, h2, h3, ↓reduceIte]
          rw [ihl (fun y hy => hl y (List.mem_cons_of_mem _ hy))]; rfl
      have h1 := hlist (List.ofFn fun q : Fin np => cb + inner + (np - 1 - q.val)) (by
        intro idx hidx
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hidx
        have := q.isLt; omega)
      simp only [List.map_ofFn, Function.comp_def] at h1
      rw [h1]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_ofFn, DExpr.bound.injEq]
      omega
    have hres := dexpr_abstractParam_foldl_app (f := .const (.name n) (ps.map RawUniv.param)) rfl hmap
    rw [hres] at habs; cases habs
    refine ⟨Term.apps (.const n (ps.map ULevel.param))
        (List.ofFn fun q : Fin np => Term.bound (inner + (np - 1 - q.val))), ?_, .occ hn⟩
    refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
    rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
  | const hn =>
    intro he habs; cases he; cases habs; exact ⟨_, rfl, .const hn⟩
  | app _ _ ihf iha =>
    intro he habs
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨df, hdf, da, hda, rfl⟩ := he
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨df', hdf', da', hda', rfl⟩ := habs
    obtain ⟨tf, htf, huf⟩ := ihf hd hdf hdf'
    obtain ⟨ta, hta, hua⟩ := iha hd hda hda'
    exact ⟨.app tf ta, by simp only [Term.toOpen, OpenTerm.toClosedDExpr, htf, hta]; rfl, .app huf hua⟩
  | lam _ _ iht ihb =>
    intro he habs
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := he
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨dt', hdt', db', hdb', rfl⟩ := habs
    obtain ⟨tt, htt, hut⟩ := iht hd hdt hdt'
    obtain ⟨tb, htb, hub⟩ := ihb (by omega) hdb hdb'
    exact ⟨.lam tt tb, by simp only [Term.toOpen, OpenTerm.toClosedDExpr, htt, htb]; rfl, .lam hut hub⟩
  | pi _ _ iht ihb =>
    intro he habs
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := he
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨dt', hdt', db', hdb', rfl⟩ := habs
    obtain ⟨tt, htt, hut⟩ := iht hd hdt hdt'
    obtain ⟨tb, htb, hub⟩ := ihb (by omega) hdb hdb'
    exact ⟨.pi tt tb, by simp only [Term.toOpen, OpenTerm.toClosedDExpr, htt, htb]; rfl, .pi hut hub⟩
  | letE _ _ _ iht ihv ihb =>
    intro he habs
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨dt, hdt, dv, hdv, db, hdb, rfl⟩ := he
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨dt', hdt', dv', hdv', db', hdb', rfl⟩ := habs
    obtain ⟨tt, htt, hut⟩ := iht hd hdt hdt'
    obtain ⟨tv, htv, huv⟩ := ihv hd hdv hdv'
    obtain ⟨tb, htb, hub⟩ := ihb (by omega) hdb hdb'
    exact ⟨.letE tt tv tb, by simp only [Term.toOpen, OpenTerm.toClosedDExpr, htt, htv, htb]; rfl,
      .letE hut huv hub⟩
  | proj ho _ ihs =>
    intro he habs
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
      Pure.pure, Option.some.injEq] at he
    obtain ⟨ds, hds, rfl⟩ := he
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨ds', hds', rfl⟩ := habs
    obtain ⟨ts, hts, hus⟩ := ihs hd hds hds'
    exact ⟨.proj _ _ ts, by simp only [Term.toOpen, OpenTerm.toClosedDExpr, hts]; rfl, .proj ho hus⟩
  | bound =>
    intro he habs; cases he
    unfold DExpr.abstractParam at habs
    split at habs
    · cases habs; exact ⟨.bound _, rfl, .bound⟩
    · split at habs
      · cases habs
      · split at habs
        · cases habs; exact ⟨.bound _, rfl, .bound⟩
        · cases habs
  | free => intro he; cases he
  | sort => intro he habs; cases he; cases habs; exact ⟨.sort _, rfl, .sort⟩
  | natLit h => intro he habs; cases he; cases habs; exact ⟨.natLit _, rfl, .natLit h⟩
  | strLit h => intro he habs; cases he; cases habs; exact ⟨.strLit _, rfl, .strLit h⟩

private theorem replaceBodyAt_const_bounds {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {np : Nat} {lsB : List RawUniv}
    {n : Name} (hnoC : containers (.name n) = none) (us : List RawUniv) :
    ∀ (bs : List Nat) {cb : Nat} {σ τ : List (AuxEntryAt SessionHead Name) × List (List (DExpr SessionHead))}
      {out : DExpr SessionHead},
      ReplaceBodyAt containers primary SessionHead.priv sessionLitSupport np lsB
        cb ((bs.map DExpr.bound).foldl DExpr.app (.const (.name n) us)) σ out τ →
      τ = σ ∧ out = (bs.map DExpr.bound).foldl DExpr.app (.const (.name n) us) := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro cb σ τ out hr
    cases hr with
    | existing hit =>
      obtain ⟨hsp, hci, _⟩ := hit
      injection hsp with h1 _; injection h1 with hn _; subst hn
      rw [hnoC] at hci; cases hci
    | allocate hit =>
      obtain ⟨hsp, hci, _⟩ := hit
      injection hsp with h1 _; injection h1 with hn _; subst hn
      rw [hnoC] at hci; cases hci
    | leaf => exact ⟨rfl, rfl⟩
  | append_singleton bs x ih =>
    intro cb σ τ out hr
    simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at hr ⊢
    cases hr with
    | existing hit =>
      obtain ⟨hsp, hci, _⟩ := hit
      simp only [DExpr.spine, dexpr_spine_foldl_app, Prod.mk.injEq, DExpr.const.injEq] at hsp
      rw [← hsp.1.1, hnoC] at hci; cases hci
    | allocate hit =>
      obtain ⟨hsp, hci, _⟩ := hit
      simp only [DExpr.spine, dexpr_spine_foldl_app, Prod.mk.injEq, DExpr.const.injEq] at hsp
      rw [← hsp.1.1, hnoC] at hci; cases hci
    | app _ hr1 hr2 =>
      obtain ⟨rfl, rfl⟩ := ih hr1
      cases hr2 with
      | existing hit =>
        obtain ⟨hsp, _⟩ := hit; simp [DExpr.spine] at hsp
      | allocate hit =>
        obtain ⟨hsp, _⟩ := hit; simp [DExpr.spine] at hsp
      | leaf => exact ⟨rfl, rfl⟩
    | leaf hleaf => cases hleaf

private theorem dexpr_mentions_foldl_app {Hd : Type} (P : Hd → Prop) (L : Bool → Hd → Prop) :
    ∀ (xs : List (DExpr Hd)) (f : DExpr Hd),
      (xs.foldl DExpr.app f).Mentions P L ↔ f.Mentions P L ∨ ∃ x ∈ xs, x.Mentions P L
  | [], f => by simp
  | x :: xs, f => by
    simp only [List.foldl_cons, dexpr_mentions_foldl_app P L xs (.app f x), DExpr.Mentions,
      List.mem_cons, exists_eq_or_imp, or_assoc]

private theorem dexpr_mentions_privApp {np cb a : Nat} {lsB : List RawUniv}
    {tail : List (DExpr SessionHead)} {a' : Nat}
    (hm : (privApp SessionHead.priv np lsB cb a tail).Mentions (fun hd => hd = .priv a') (fun _ _ => False))
    (htail : ∀ x ∈ tail, ¬ x.Mentions (fun hd => hd = .priv a') (fun _ _ => False)) :
    a' = a := by
  unfold privApp at hm
  rw [dexpr_mentions_foldl_app] at hm
  rcases hm with hhd | ⟨x, hx, hxm⟩
  · cases hhd; rfl
  · rcases List.mem_append.mp hx with hof | htl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hof; cases hxm
    · exact absurd hxm (htail x htl)

private theorem replaceBodyAt_uniformOccs
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primaryNames ps : List Name} {np : Nat} {lsB : List RawUniv}
    (hnoPrim : ∀ n ∈ primaryNames, containers (.name n) = none)
    (hcontName : ∀ hd ci, containers hd = some ci → ∃ n, hd = .name n ∧ n ∉ primaryNames) :
    ∀ {cb : Nat} {e out : DExpr SessionHead}
      {σ τ : List (AuxEntryAt SessionHead Name) × List (List (DExpr SessionHead))},
      DExprUniformOccs primaryNames ps np cb e →
      (∀ ent ∈ σ.1, ∀ p ∈ ent.key.abstractedParams, DExprUniformOccs primaryNames ps np 0 p) →
      ReplaceBodyAt containers (primaryNames.map .name) SessionHead.priv sessionLitSupport np lsB cb e σ out τ →
      (∀ ent ∈ τ.1, ∀ p ∈ ent.key.abstractedParams, DExprUniformOccs primaryNames ps np 0 p) ∧
      (∀ a, out.Mentions (fun hd => hd = .priv a) (fun _ _ => False) → a < τ.1.length) := by
  intro cb e out σ τ ⟨t, ht, hu⟩ hreg hr
  induction hr generalizing t with
  | @existing cb' e' hd ls args ci absDs σ' hit habs a hkey =>
    obtain ⟨hsp, hci, _, _, _⟩ := hit
    obtain ⟨n, rfl, hn⟩ := hcontName hd ci hci
    have hargsU := uniformOccs_spine_args hu ht hsp hn
    refine ⟨hreg, fun a' hm => ?_⟩
    have htailNo : ∀ x ∈ args.drop ci.nparams, ¬ x.Mentions (fun hd => hd = .priv a') (fun _ _ => False) := by
      intro x hx
      obtain ⟨tx, htx, _⟩ := hargsU x (List.mem_of_mem_drop hx)
      exact toClosedDExpr_toOpen_noPriv htx a'
    rw [dexpr_mentions_privApp hm htailNo]
    exact a.isLt
  | @allocate cb' e' hd ls args ci absDs σ' entries hit habs _ hsib hsortLt =>
    obtain ⟨hsp, hci, _, _, _⟩ := hit
    obtain ⟨n, rfl, hn⟩ := hcontName hd ci hci
    have hargsU := uniformOccs_spine_args hu ht hsp hn
    have habsU : ∀ p ∈ absDs, DExprUniformOccs primaryNames ps np 0 p := by
      intro p hp
      have hmap : ∀ {l₁ l₂ : List (DExpr SessionHead)},
          (∀ x ∈ l₁, DExprUniformOccs primaryNames ps np cb' x) →
          l₁.mapM (DExpr.abstractParam np cb' 0) = some l₂ →
          ∀ y ∈ l₂, DExprUniformOccs primaryNames ps np 0 y := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ _ h; cases h; intro _ hy; cases hy
        | cons x xs ihl =>
          intro l₂ hx h
          simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨y, hy, tl, htl, rfl⟩ := h
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hztl
          · obtain ⟨tx, htx, hux⟩ := hx x (List.mem_cons_self ..)
            exact uniformOccs_abstractParam (cb := cb') (inner := 0) (by simpa using hux) htx hy
          · exact ihl (fun w hw => hx w (List.mem_cons_of_mem _ hw)) htl z hztl
      exact hmap (fun x hx => hargsU x (List.mem_of_mem_take hx)) habs p hp
    refine ⟨fun ent hent p hp => ?_, fun a' hm => ?_⟩
    · rcases List.mem_append.mp hent with h1 | h2
      · exact hreg ent h1 p hp
      · obtain ⟨_, _, hne, hfib⟩ := hsib
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h2
        have hkey := (hfib ⟨k, hne ▸ hk⟩).1
        rw [hkey] at hp
        exact habsU p hp
    · have htailNo : ∀ x ∈ args.drop ci.nparams, ¬ x.Mentions (fun hd => hd = .priv a') (fun _ _ => False) := by
        intro x hx
        obtain ⟨tx, htx, _⟩ := hargsU x (List.mem_of_mem_drop hx)
        exact toClosedDExpr_toOpen_noPriv htx a'
      rw [dexpr_mentions_privApp hm htailNo]
      simp only [List.length_append]; omega
  | @app cb' f a f' a' σ' τ' υ' hno hr1 hr2 ih1 ih2 =>
    cases hu with
    | @occ _ m hm =>
      have hocc : OpenTerm.toClosedDExpr
          (Term.apps (.const m (ps.map ULevel.param))
            (List.ofFn fun q : Fin np => Term.bound (cb' + (np - 1 - q.val)))).toOpen =
          some (((List.ofFn fun q : Fin np => cb' + (np - 1 - q.val)).map DExpr.bound).foldl DExpr.app
            (.const (.name m) (ps.map RawUniv.param))) := by
        refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
        rw [List.forall₂_iff_get]
        exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
      rw [hocc] at ht
      have hfull : ReplaceBodyAt containers (primaryNames.map .name) SessionHead.priv sessionLitSupport np lsB
          cb' (.app f a) σ' (.app f' a') υ' := .app hno hr1 hr2
      rw [← Option.some.inj ht] at hfull
      obtain ⟨rfl, heq⟩ := replaceBodyAt_const_bounds (hnoPrim m hm) _ _ hfull
      refine ⟨hreg, fun a₀ hment => ?_⟩
      rw [heq, Option.some.inj ht] at hment
      exact absurd hment (toClosedDExpr_toOpen_noPriv (by rw [hocc, Option.some.inj ht]) a₀)
    | app hf ha =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨df, hdf, da, hda, hEq⟩ := ht
      injection hEq with hfEq haEq; subst hfEq; subst haEq
      obtain ⟨hreg1, hpriv1⟩ := ih1 _ hdf hf hreg
      obtain ⟨hreg2, hpriv2⟩ := ih2 _ hda ha hreg1
      refine ⟨hreg2, fun a₀ hm => ?_⟩
      rcases hm with hm1 | hm2
      · exact Nat.lt_of_lt_of_le (hpriv1 a₀ hm1) hr2.reg_le
      · exact hpriv2 a₀ hm2
    | lam _ _ | pi _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, h⟩ := ht; cases h
    | letE _ _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, _, _, h⟩ := ht; cases h
    | proj _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, h⟩ := ht; cases h
    | const _ | bound | sort | natLit _ | strLit _ | free => cases ht
  | @pi cb' _ _ _ _ _ _ _ hr1 hr2 ih1 ih2 =>
    cases hu with
    | @occ _ m _ =>
      exfalso
      have hocc : OpenTerm.toClosedDExpr
          (Term.apps (.const m (ps.map ULevel.param))
            (List.ofFn fun q : Fin np => Term.bound (cb' + (np - 1 - q.val)))).toOpen =
          some ((List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val))).foldl DExpr.app
            (.const (.name m) (ps.map RawUniv.param))) := by
        refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
        rw [List.forall₂_iff_get]
        exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
      rw [hocc] at ht
      have hsp := dexpr_spine_foldl_app (.const (SessionHead.name m) (ps.map RawUniv.param))
        (List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val)))
      rw [Option.some.inj ht] at hsp; simp [DExpr.spine] at hsp
    | pi hA hB =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨dA, hdA, dB, hdB, hEq⟩ := ht
      injection hEq with hAEq hBEq; subst hAEq; subst hBEq
      obtain ⟨hreg1, hpriv1⟩ := ih1 _ hdA hA hreg
      obtain ⟨hreg2, hpriv2⟩ := ih2 _ hdB hB hreg1
      refine ⟨hreg2, fun a₀ hm => ?_⟩
      rcases hm with hm1 | hm2
      · exact Nat.lt_of_lt_of_le (hpriv1 a₀ hm1) hr2.reg_le
      · exact hpriv2 a₀ hm2
    | app _ _ | lam _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, h⟩ := ht; cases h
    | letE _ _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, _, _, h⟩ := ht; cases h
    | proj _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, h⟩ := ht; cases h
    | const _ | bound | sort | natLit _ | strLit _ | free => cases ht
  | @lam cb' _ _ _ _ _ _ _ hr1 hr2 ih1 ih2 =>
    cases hu with
    | @occ _ m _ =>
      exfalso
      have hocc : OpenTerm.toClosedDExpr
          (Term.apps (.const m (ps.map ULevel.param))
            (List.ofFn fun q : Fin np => Term.bound (cb' + (np - 1 - q.val)))).toOpen =
          some ((List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val))).foldl DExpr.app
            (.const (.name m) (ps.map RawUniv.param))) := by
        refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
        rw [List.forall₂_iff_get]
        exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
      rw [hocc] at ht
      have hsp := dexpr_spine_foldl_app (.const (SessionHead.name m) (ps.map RawUniv.param))
        (List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val)))
      rw [Option.some.inj ht] at hsp; simp [DExpr.spine] at hsp
    | lam hA hB =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨dA, hdA, dB, hdB, hEq⟩ := ht
      injection hEq with hAEq hBEq; subst hAEq; subst hBEq
      obtain ⟨hreg1, hpriv1⟩ := ih1 _ hdA hA hreg
      obtain ⟨hreg2, hpriv2⟩ := ih2 _ hdB hB hreg1
      refine ⟨hreg2, fun a₀ hm => ?_⟩
      rcases hm with hm1 | hm2
      · exact Nat.lt_of_lt_of_le (hpriv1 a₀ hm1) hr2.reg_le
      · exact hpriv2 a₀ hm2
    | app _ _ | pi _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, h⟩ := ht; cases h
    | letE _ _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, _, _, h⟩ := ht; cases h
    | proj _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, h⟩ := ht; cases h
    | const _ | bound | sort | natLit _ | strLit _ | free => cases ht
  | @letE cb' _ _ _ _ _ _ _ _ _ _ hr1 hr2 hr3 ih1 ih2 ih3 =>
    cases hu with
    | @occ _ m _ =>
      exfalso
      have hocc : OpenTerm.toClosedDExpr
          (Term.apps (.const m (ps.map ULevel.param))
            (List.ofFn fun q : Fin np => Term.bound (cb' + (np - 1 - q.val)))).toOpen =
          some ((List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val))).foldl DExpr.app
            (.const (.name m) (ps.map RawUniv.param))) := by
        refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
        rw [List.forall₂_iff_get]
        exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
      rw [hocc] at ht
      have hsp := dexpr_spine_foldl_app (.const (SessionHead.name m) (ps.map RawUniv.param))
        (List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val)))
      rw [Option.some.inj ht] at hsp; simp [DExpr.spine] at hsp
    | letE hA hv hB =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨dA, hdA, dv, hdv, dB, hdB, hEq⟩ := ht
      injection hEq with hAEq hvEq hBEq; subst hAEq; subst hvEq; subst hBEq
      obtain ⟨hreg1, hpriv1⟩ := ih1 _ hdA hA hreg
      obtain ⟨hreg2, hpriv2⟩ := ih2 _ hdv hv hreg1
      obtain ⟨hreg3, hpriv3⟩ := ih3 _ hdB hB hreg2
      refine ⟨hreg3, fun a₀ hm => ?_⟩
      rcases hm with hm1 | hm2 | hm3
      · exact Nat.lt_of_lt_of_le (hpriv1 a₀ hm1) (Nat.le_trans hr2.reg_le hr3.reg_le)
      · exact Nat.lt_of_lt_of_le (hpriv2 a₀ hm2) hr3.reg_le
      · exact hpriv3 a₀ hm3
    | app _ _ | lam _ _ | pi _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, h⟩ := ht; cases h
    | proj _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, h⟩ := ht; cases h
    | const _ | bound | sort | natLit _ | strLit _ | free => cases ht
  | @proj cb' _ _ _ _ _ _ hr1 ih1 =>
    cases hu with
    | @occ _ m _ =>
      exfalso
      have hocc : OpenTerm.toClosedDExpr
          (Term.apps (.const m (ps.map ULevel.param))
            (List.ofFn fun q : Fin np => Term.bound (cb' + (np - 1 - q.val)))).toOpen =
          some ((List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val))).foldl DExpr.app
            (.const (.name m) (ps.map RawUniv.param))) := by
        refine toClosedDExpr_toOpen_apps (by simp [Term.toOpen, OpenTerm.toClosedDExpr, ULevel.toRaw]) ?_
        rw [List.forall₂_iff_get]
        exact ⟨by simp, fun i hi₁ hi₂ => by simp [Term.toOpen, OpenTerm.toClosedDExpr]⟩
      rw [hocc] at ht
      have hsp := dexpr_spine_foldl_app (.const (SessionHead.name m) (ps.map RawUniv.param))
        (List.ofFn fun q : Fin np => DExpr.bound (cb' + (np - 1 - q.val)))
      rw [Option.some.inj ht] at hsp; simp [DExpr.spine] at hsp
    | proj _ hs =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨ds, hds, hEq⟩ := ht
      injection hEq with hoEq _ hsEq; subst hoEq; subst hsEq
      obtain ⟨hreg1, hpriv1⟩ := ih1 _ hds hs hreg
      refine ⟨hreg1, fun a₀ hm => ?_⟩
      rcases hm with h1 | h2
      · cases h1
      · exact hpriv1 a₀ h2
    | app _ _ | lam _ _ | pi _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, h⟩ := ht; cases h
    | letE _ _ _ =>
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff,
        Pure.pure, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, _, _, h⟩ := ht; cases h
    | const _ | bound | sort | natLit _ | strLit _ | free => cases ht
  | leaf =>
    exact ⟨hreg, fun a₀ hm => absurd hm (toClosedDExpr_toOpen_noPriv ht a₀)⟩

private theorem replaceCtorsAt_uniformOccs
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primaryNames ps : List Name} {np : Nat} {lsB : List RawUniv}
    (hnoPrim : ∀ n ∈ primaryNames, containers (.name n) = none)
    (hcontName : ∀ hd ci, containers hd = some ci → ∃ n, hd = .name n ∧ n ∉ primaryNames)
    {cs outs : List (DExpr SessionHead)}
    {σ τ : List (AuxEntryAt SessionHead Name) × List (List (DExpr SessionHead))}
    (hcs : ∀ c ∈ cs, DExprUniformOccs primaryNames ps np 0 c)
    (hreg : ∀ ent ∈ σ.1, ∀ p ∈ ent.key.abstractedParams, DExprUniformOccs primaryNames ps np 0 p)
    (hr : ReplaceCtorsAt containers (primaryNames.map .name) SessionHead.priv sessionLitSupport np lsB cs σ outs τ) :
    (∀ ent ∈ τ.1, ∀ p ∈ ent.key.abstractedParams, DExprUniformOccs primaryNames ps np 0 p) ∧
    (∀ o ∈ outs, ∀ a, o.Mentions (fun hd => hd = .priv a) (fun _ _ => False) → a < τ.1.length) := by
  induction hr with
  | nil => exact ⟨hreg, fun _ ho => nomatch ho⟩
  | cons hb hrest ih =>
    obtain ⟨hreg1, hpriv1⟩ := replaceBodyAt_uniformOccs hnoPrim hcontName (hcs _ (List.mem_cons_self ..)) hreg hb
    obtain ⟨hreg2, hpriv2⟩ := ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) hreg1
    refine ⟨hreg2, fun o ho a hm => ?_⟩
    rcases List.mem_cons.mp ho with rfl | ho'
    · exact Nat.lt_of_lt_of_le (hpriv1 a hm) hrest.reg_le
    · exact hpriv2 o ho' a hm

private theorem replaceBodyAt_reg_prefix
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {np : Nat} {lsB : List RawUniv}
    {cb : Nat} {e out : DExpr SessionHead}
    {σ τ : List (AuxEntryAt SessionHead Name) × List (List (DExpr SessionHead))}
    (hb : ReplaceBodyAt containers primary SessionHead.priv sessionLitSupport np lsB cb e σ out τ) :
    σ.1 <+: τ.1 := by
  induction hb with
  | existing | leaf => exact List.prefix_refl _
  | allocate => exact List.prefix_append _ _
  | app _ _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 => exact ih1.trans ih2
  | letE _ _ _ ih1 ih2 ih3 => exact (ih1.trans ih2).trans ih3
  | proj _ ih1 => exact ih1

private theorem replaceCtorsAt_reg_prefix
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {np : Nat} {lsB : List RawUniv}
    {cs outs : List (DExpr SessionHead)}
    {σ τ : List (AuxEntryAt SessionHead Name) × List (List (DExpr SessionHead))}
    (hc : ReplaceCtorsAt containers primary SessionHead.priv sessionLitSupport np lsB cs σ outs τ) :
    σ.1 <+: τ.1 := by
  induction hc with
  | nil => exact List.prefix_refl _
  | cons hb _ ihc => exact (replaceBodyAt_reg_prefix hb).trans ihc

private theorem replaceQueueAt_reg_prefix
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {np : Nat} {lsB : List RawUniv}
    {reg₀ regF : List (AuxEntryAt SessionHead Name)} {q outss : List (List (DExpr SessionHead))}
    (hr : ReplaceQueueAt containers primary SessionHead.priv sessionLitSupport np lsB reg₀ q outss regF) :
    reg₀ <+: regF := by
  induction hr with
  | done => exact List.prefix_refl _
  | step hc _ ih => exact (replaceCtorsAt_reg_prefix hc).trans ih

private theorem replaceQueueAt_seeds_uniformOccs
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primaryNames ps : List Name} {np : Nat} {lsB : List RawUniv}
    (hnoPrim : ∀ n ∈ primaryNames, containers (.name n) = none)
    (hcontName : ∀ hd ci, containers hd = some ci → ∃ n, hd = .name n ∧ n ∉ primaryNames) :
    ∀ {k : Nat} {reg₀ regF : List (AuxEntryAt SessionHead Name)}
      {q outss : List (List (DExpr SessionHead))},
      (hk : k ≤ q.length) →
      (∀ i (hi : i < k), ∀ c ∈ q[i]'(by omega), DExprUniformOccs primaryNames ps np 0 c) →
      (∀ ent ∈ reg₀, ∀ p ∈ ent.key.abstractedParams, DExprUniformOccs primaryNames ps np 0 p) →
      ReplaceQueueAt containers (primaryNames.map .name) SessionHead.priv sessionLitSupport np lsB reg₀ q outss regF →
      ∃ reg₁, reg₀ <+: reg₁ ∧ reg₁ <+: regF ∧
        (∀ ent ∈ reg₁, ∀ p ∈ ent.key.abstractedParams, DExprUniformOccs primaryNames ps np 0 p) ∧
        (∀ i (_hi : i < k), ∀ o ∈ outss[i]?.getD [], ∀ a,
          o.Mentions (fun hd => hd = .priv a) (fun _ _ => False) → a < reg₁.length) := by
  intro k
  induction k with
  | zero =>
    intro reg₀ regF q outss _ _ hreg hrq
    exact ⟨reg₀, List.prefix_refl _, replaceQueueAt_reg_prefix hrq, hreg, fun i hi => nomatch hi⟩
  | succ k ih =>
    intro reg₀ regF q outss hk hseeds hreg hrq
    cases hrq with
    | done => simp at hk
    | @step item rest outs outss' reg₀ reg₁ q₁ regF hc hrest =>
      obtain ⟨hreg1, hpriv1⟩ := replaceCtorsAt_uniformOccs hnoPrim hcontName
        (hseeds 0 (Nat.zero_lt_succ k)) hreg hc
      obtain ⟨_, hqPre⟩ := hc.length_prefix
      obtain ⟨tl, htl⟩ := hqPre
      have hk1 : k ≤ q₁.length := by
        simp only at htl; rw [← htl, List.length_append]; simp only [List.length_cons] at hk; omega
      have hseeds1 : ∀ i (hi : i < k), ∀ c ∈ q₁[i]'(by omega), DExprUniformOccs primaryNames ps np 0 c := by
        intro i hi c hcm
        have hltR : i < rest.length := by simp only [List.length_cons] at hk; omega
        have heq : q₁[i]'(by omega) = rest[i]'hltR := by
          simp only at htl; simp [← htl, List.getElem_append_left hltR]
        rw [heq] at hcm
        exact hseeds (i + 1) (Nat.succ_lt_succ hi) c hcm
      obtain ⟨reg₂, hreg12, hpre2, hreg2, hpriv2⟩ := ih hk1 hseeds1 hreg1 hrest
      have hreg01 : reg₀ <+: reg₁ := replaceCtorsAt_reg_prefix hc
      exact ⟨reg₂, hreg01.trans hreg12, hpre2, hreg2, fun i hi => by
        cases i with
        | zero =>
          intro o ho a hm
          exact Nat.lt_of_lt_of_le (hpriv1 o ho a hm) hreg12.length_le
        | succ i =>
          exact hpriv2 i (Nat.lt_of_succ_lt_succ hi)⟩

/-- Syntactic occurrence of `.priv a` anywhere inside an `OpenTerm`. -/
private def OpenTermH.HasPriv (a : Nat) : OpenTerm → Prop
  | .const (.priv a') _ => a' = a
  | .app f x => f.HasPriv a ∨ x.HasPriv a
  | .lam t b => t.HasPriv a ∨ b.HasPriv a
  | .pi t b => t.HasPriv a ∨ b.HasPriv a
  | .letE t v b => t.HasPriv a ∨ v.HasPriv a ∨ b.HasPriv a
  | .proj _ _ s => s.HasPriv a
  | _ => False

private theorem hasPriv_mapVars (a : Nat)
    (fb : Nat → Nat → OpenTerm) (ff : Nat → Nat → OpenTerm)
    (hfb : ∀ d i, ¬ (fb d i).HasPriv a) (hff : ∀ d x, ¬ (ff d x).HasPriv a) :
    ∀ (d : Nat) (t : OpenTerm), (t.mapVars fb ff d).HasPriv a ↔ t.HasPriv a
  | d, .bound i => ⟨fun h => absurd h (hfb d i), False.elim⟩
  | d, .free x => ⟨fun h => absurd h (hff d x), False.elim⟩
  | _, .sort _ | _, .natLit _ | _, .strLit _ => Iff.rfl
  | _, .const (.name _) _ | _, .const (.priv _) _ => Iff.rfl
  | d, .app f x => by
      simp only [OpenTermH.mapVars, OpenTermH.HasPriv, hasPriv_mapVars a fb ff hfb hff]
  | d, .lam t b | d, .pi t b => by
      simp only [OpenTermH.mapVars, OpenTermH.HasPriv, hasPriv_mapVars a fb ff hfb hff]
  | d, .letE t v b => by
      simp only [OpenTermH.mapVars, OpenTermH.HasPriv, hasPriv_mapVars a fb ff hfb hff]
  | d, .proj _ _ s => hasPriv_mapVars a fb ff hfb hff d s

private theorem hasPriv_shift (a n : Nat) (t : OpenTerm) : (t.shift n).HasPriv a ↔ t.HasPriv a :=
  hasPriv_mapVars a (fun d i => .bound (if i < d then i else i + n)) (fun _ x => .free x)
    (fun _ _ h => h) (fun _ _ h => h) 0 t

private theorem hasPriv_substOne (a : Nat) {v : OpenTerm} :
    ∀ (d : Nat) (b : OpenTerm), (b.substOne v d).HasPriv a → b.HasPriv a ∨ v.HasPriv a
  | d, .bound i, h => by
    simp only [OpenTermH.substOne, OpenTermH.mapVars] at h
    split at h
    · cases h
    · split at h
      · exact Or.inr ((hasPriv_shift a d v).mp h)
      · cases h
  | _, .free _, h | _, .sort _, h | _, .const (.name _) _, h | _, .natLit _, h | _, .strLit _, h => nomatch h
  | _, .const (.priv _) _, h => Or.inl h
  | d, .app f x, h => by
    rcases h with hf | hx
    · rcases hasPriv_substOne a d f hf with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases hasPriv_substOne a d x hx with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | d, .lam t b, h => by
    rcases h with ht | hb
    · rcases hasPriv_substOne a d t ht with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases hasPriv_substOne a (d + 1) b hb with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | d, .pi t b, h => by
    rcases h with ht | hb
    · rcases hasPriv_substOne a d t ht with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases hasPriv_substOne a (d + 1) b hb with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | d, .letE t val b, h => by
    rcases h with ht | hv | hb
    · rcases hasPriv_substOne a d t ht with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases hasPriv_substOne a d val hv with h1 | h2
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr h2
    · rcases hasPriv_substOne a (d + 1) b hb with h1 | h2
      · exact Or.inl (Or.inr (Or.inr h1))
      · exact Or.inr h2
  | d, .proj _ _ s, h => hasPriv_substOne a d s h

private theorem hasPriv_abstractOne (a x : Nat) (e : OpenTerm) :
    (OpenTermH.abstractOne x e).HasPriv a ↔ e.HasPriv a :=
  hasPriv_mapVars a (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j)
    (fun _ _ h => h) (fun d j h => by split at h <;> exact h) 0 e

private theorem hasPriv_substLevels (a : Nat) (ps : List Name) (us : List ULevel) :
    ∀ (e : OpenTerm), (e.substLevels ps us).HasPriv a ↔ e.HasPriv a
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => Iff.rfl
  | .const (.name _) _ | .const (.priv _) _ => Iff.rfl
  | .app f x => by simp only [OpenTermH.substLevels, OpenTermH.HasPriv, hasPriv_substLevels]
  | .lam t b | .pi t b => by simp only [OpenTermH.substLevels, OpenTermH.HasPriv, hasPriv_substLevels]
  | .letE t v b => by simp only [OpenTermH.substLevels, OpenTermH.HasPriv, hasPriv_substLevels]
  | .proj _ _ s => hasPriv_substLevels a ps us s

private theorem hasPriv_lvlMapEq (a : Nat) {e₁ e₂ : OpenTerm} (h : e₁.LvlMapEq e₂) :
    e₁.HasPriv a ↔ e₂.HasPriv a := by
  induction h with
  | bound | free | sort | natLit | strLit => exact Iff.rfl
  | @const hd _ _ _ => cases hd <;> exact Iff.rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact or_congr ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact or_congr ih1 (or_congr ih2 ih3)
  | proj _ ih => exact ih

private theorem hasPriv_toOpen (a : Nat) : ∀ (t : Term), ¬ t.toOpen.HasPriv a
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => fun h => h
  | .app f x => by rintro (h | h); exact hasPriv_toOpen a f h; exact hasPriv_toOpen a x h
  | .lam t b | .pi t b => by rintro (h | h); exact hasPriv_toOpen a t h; exact hasPriv_toOpen a b h
  | .letE t v b => by
    rintro (h | h | h)
    · exact hasPriv_toOpen a t h
    · exact hasPriv_toOpen a v h
    · exact hasPriv_toOpen a b h
  | .proj _ _ s => hasPriv_toOpen a s

private theorem hasPriv_apps (a : Nat) (f : OpenTerm) (xs : List OpenTerm) :
    (f.apps xs).HasPriv a ↔ f.HasPriv a ∨ ∃ x ∈ xs, x.HasPriv a := by
  induction xs generalizing f with
  | nil => simp [OpenTermH.apps]
  | cons x xs ih =>
    rw [OpenTermH.apps, List.foldl_cons, ← OpenTermH.apps, ih]
    simp only [OpenTermH.HasPriv, List.mem_cons, exists_eq_or_imp, or_assoc]

private theorem hasPriv_spine (a : Nat) (e : OpenTerm) :
    e.HasPriv a ↔ e.spine.1.HasPriv a ∨ ∃ x ∈ e.spine.2, x.HasPriv a := by
  induction e with
  | app f x ihf _ =>
    simp only [OpenTermH.spine, OpenTermH.HasPriv, ihf, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h1 | ⟨y, hy, hp⟩) | hx)
      · exact Or.inl h1
      · exact Or.inr ⟨y, Or.inl hy, hp⟩
      · exact Or.inr ⟨x, Or.inr rfl, hx⟩
    · rintro (h1 | ⟨y, hy | rfl, hp⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨y, hy, hp⟩)
      · exact Or.inr hp
  | _ => simp [OpenTermH.spine]

private theorem hasPriv_exposeStepT {rows₀ : List Row} {a : Nat} {x y : OpenTerm}
    (hstep : ExposeStepT rows₀ x y) (hy : y.HasPriv a) : x.HasPriv a := by
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨nm, us, rest, r, v, h, V', hsp, _, _, _, _, _, _, hEq, rfl⟩
  · rw [hasPriv_apps] at hy
    rw [hasPriv_spine, hsp]
    rcases hy with hbv | ⟨z, hz, hzp⟩
    · rcases hasPriv_substOne a 0 b hbv with hb | hv
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨v, List.mem_cons_self .., hv⟩
    · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hzp⟩
  · rw [hasPriv_apps] at hy
    rw [hasPriv_spine, hsp]
    rcases hy with hbv | ⟨z, hz, hzp⟩
    · rcases hasPriv_substOne a 0 b hbv with hb | hv
      · exact Or.inl (Or.inr (Or.inr hb))
      · exact Or.inl (Or.inr (Or.inl hv))
    · exact Or.inr ⟨z, hz, hzp⟩
  · rw [hasPriv_apps] at hy
    rw [hasPriv_spine, hsp]
    rcases hy with hv | ⟨z, hz, hzp⟩
    · rw [← hasPriv_lvlMapEq a hEq, hasPriv_substLevels] at hv
      exact absurd hv (hasPriv_toOpen a v)
    · exact Or.inr ⟨z, hz, hzp⟩

private theorem hasPriv_fieldWalkT {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {a : Nat} {x z : OpenTerm} {bs : List OpenBinderT}
    (hw : FieldWalkT rows₀ Avoid Indep unary binary x bs z) (hz : z.HasPriv a) : x.HasPriv a := by
  induction hw with
  | done => exact hz
  | expose hstep _ ih => exact hasPriv_exposeStepT hstep (ih hz)
  | peel _ _ _ _ ih =>
    rcases hasPriv_substOne a 0 _ (ih hz) with hb | hf
    · exact Or.inr hb
    · cases hf

private def peelNPis : Nat → OpenTerm → Option OpenTerm
  | 0, e => some e
  | k + 1, .pi _ b => peelNPis k b
  | _ + 1, _ => none

private theorem peelNPis_mapVars {fb : Nat → Nat → OpenTerm} {ff : Nat → Nat → OpenTerm}
    (hfb : ∀ d i, ∀ A B, fb d i ≠ .pi A B) (hff : ∀ d x, ∀ A B, ff d x ≠ .pi A B) :
    ∀ (k d : Nat) (e : OpenTerm),
      peelNPis k (e.mapVars fb ff d) = (peelNPis k e).map (OpenTermH.mapVars fb ff (d + k))
  | 0, d, e => by simp [peelNPis]
  | k + 1, d, .pi A B => by
    simp only [OpenTermH.mapVars, peelNPis, peelNPis_mapVars hfb hff k (d + 1) B,
      Nat.add_assoc, Nat.add_comm 1 k]
  | _ + 1, d, .bound i => by
    simp only [OpenTermH.mapVars, peelNPis, Option.map_none]
    cases h : fb d i with
    | pi A B => exact absurd h (hfb d i A B)
    | _ => rfl
  | _ + 1, d, .free y => by
    simp only [OpenTermH.mapVars, peelNPis, Option.map_none]
    cases h : ff d y with
    | pi A B => exact absurd h (hff d y A B)
    | _ => rfl
  | _ + 1, _, .sort _ | _ + 1, _, .const _ _ | _ + 1, _, .app _ _
  | _ + 1, _, .lam _ _ | _ + 1, _, .letE _ _ _ | _ + 1, _, .proj _ _ _
  | _ + 1, _, .natLit _ | _ + 1, _, .strLit _ => rfl

private theorem peelNPis_bindRaw (a : Nat) :
    ∀ (bs : List OpenBinderT) (e : OpenTerm),
      ∃ e', peelNPis bs.length (OpenTermH.bindRaw false bs e) = some e' ∧ (e.HasPriv a → e'.HasPriv a)
  | [], e => ⟨e, rfl, id⟩
  | (x, A) :: bs, e => by
    obtain ⟨e', hpeel, hp⟩ := peelNPis_bindRaw a bs e
    let fb : Nat → Nat → OpenTerm := fun _ i => .bound i
    let ff : Nat → Nat → OpenTerm := fun d j => if j = x then .bound d else .free j
    have hfb : ∀ d i A B, fb d i ≠ .pi A B := fun _ _ _ _ h => by cases h
    have hff : ∀ d j A B, ff d j ≠ .pi A B := fun _ _ _ _ h => by dsimp [ff] at h; split at h <;> cases h
    refine ⟨e'.mapVars fb ff bs.length, ?_, fun he =>
      (hasPriv_mapVars a fb ff (fun _ _ h => h) (fun d j h => by dsimp [ff] at h; split at h <;> exact h) bs.length e').mpr (hp he)⟩
    have hbr : OpenTermH.bindRaw false ((x, A) :: bs) e =
        .pi A ((OpenTermH.bindRaw false bs e).mapVars fb ff 0) := rfl
    rw [hbr, List.length_cons, peelNPis, peelNPis_mapVars hfb hff bs.length 0 (OpenTermH.bindRaw false bs e), hpeel]
    simp only [Option.map_some, Nat.zero_add]

private theorem peelNPis_toClosedDExpr :
    ∀ (k : Nat) {e e' : OpenTerm} {r : DExpr SessionHead},
      OpenTerm.toClosedDExpr e = some r → peelNPis k e = some e' →
      ∃ body, DExpr.peelPis k r = some body ∧ OpenTerm.toClosedDExpr e' = some body
  | 0, e, e', r, hr, hp => by cases hp; exact ⟨r, rfl, hr⟩
  | k + 1, .pi A B, e', r, hr, hp => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨dA, _, dB, hdB, rfl⟩ := hr
    exact peelNPis_toClosedDExpr k hdB hp
  | _ + 1, .bound _, _, _, _, hp | _ + 1, .free _, _, _, _, hp | _ + 1, .sort _, _, _, _, hp
  | _ + 1, .const _ _, _, _, _, hp | _ + 1, .app _ _, _, _, _, hp | _ + 1, .lam _ _, _, _, _, hp
  | _ + 1, .letE _ _ _, _, _, _, hp | _ + 1, .proj _ _ _, _, _, _, hp | _ + 1, .natLit _, _, _, _, hp
  | _ + 1, .strLit _, _, _, _, hp => nomatch hp

private theorem hasPriv_toClosedDExpr_mentions {a : Nat} :
    ∀ {e : OpenTerm} {d : DExpr SessionHead},
      OpenTerm.toClosedDExpr e = some d → e.HasPriv a →
      d.Mentions (fun hd => hd = .priv a) (fun _ _ => False)
  | .const (.priv a') _, _, hd, h => by cases hd; exact congrArg SessionHead.priv h
  | .app f x, _, hd, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨df, hdf, dx, hdx, rfl⟩ := hd
    rcases h with hf | hx
    · exact Or.inl (hasPriv_toClosedDExpr_mentions hdf hf)
    · exact Or.inr (hasPriv_toClosedDExpr_mentions hdx hx)
  | .lam t b, _, hd, h | .pi t b, _, hd, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := hd
    rcases h with ht | hb
    · exact Or.inl (hasPriv_toClosedDExpr_mentions hdt ht)
    · exact Or.inr (hasPriv_toClosedDExpr_mentions hdb hb)
  | .letE t v b, _, hd, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨dt, hdt, dv, hdv, db, hdb, rfl⟩ := hd
    rcases h with ht | hv | hb
    · exact Or.inl (hasPriv_toClosedDExpr_mentions hdt ht)
    · exact Or.inr (Or.inl (hasPriv_toClosedDExpr_mentions hdv hv))
    · exact Or.inr (Or.inr (hasPriv_toClosedDExpr_mentions hdb hb))
  | .proj _ _ s, _, hd, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨ds, hds, rfl⟩ := hd
    exact Or.inr (hasPriv_toClosedDExpr_mentions hds h)
  | .bound _, _, _, h | .free _, _, _, h | .sort _, _, _, h
  | .const (.name _) _, _, _, h | .natLit _, _, _, h | .strLit _, _, _, h => nomatch h

private theorem hasPriv_bindRaw_fields {a : Nat} :
    ∀ (fields : List OpenBinderT) (ret : OpenTerm) (g : Fin fields.length),
      (fields[g]).2.HasPriv a → (OpenTermH.bindRaw false fields ret).HasPriv a
  | (_, _) :: _, _, ⟨0, _⟩, h => Or.inl h
  | (x, _) :: fs, ret, ⟨g + 1, hg⟩, h =>
    Or.inr ((hasPriv_abstractOne a x _).mpr (hasPriv_bindRaw_fields fs ret ⟨g, Nat.lt_of_succ_lt_succ hg⟩ h))

private theorem prim_aux_params_reg {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∃ reg₁,
      (∃ suf, reg₁ ++ suf = syn.registry) ∧
      (∀ ent ∈ reg₁, ∀ arg ∈ ent.key.abstractedParams,
        DExprUniformOccs (b.types.map (·.sig.name)) syn.universes b.params 0 arg) ∧
      (∀ i (_ : i < b.types.length), ∀ bodyD ∈ (syn.outss[i]?).getD [],
        ∀ k, bodyD.Mentions (fun hd => hd = .priv k) (fun _ _ => False) → k < reg₁.length) := by
  let hcat := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hseedsF := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hrq := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hunif := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnoPrim : ∀ n ∈ b.types.map (·.sig.name), syn.containerFn (.name n) = none := by
    intro n hn
    simp only [BlockSyn.containerFn]
    cases hfind : syn.containers.find? (fun nc => nc.1 == n) with
    | none => rfl
    | some nc =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (nc.1 == n) = true := List.find?_some (p := fun nc : Name × _ => nc.1 == n) hfind
      have heq : nc.1 = n := beq_iff_eq.mp hbeq
      exact absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst) hmem) (hcat.2.1 n hn)
  have hcontName : ∀ hd ci, syn.containerFn hd = some ci →
      ∃ n, hd = .name n ∧ n ∉ b.types.map (·.sig.name) := by
    intro hd ci hci
    cases hd with
    | priv _ => cases hci
    | name n =>
      refine ⟨n, rfl, fun hn => ?_⟩
      rw [hnoPrim n hn] at hci; cases hci
  have hseedsLen : syn.seeds.length = b.types.length := hseedsF.length_eq.symm
  have hseedsU : ∀ i (hi : i < b.types.length), ∀ seed ∈ syn.seeds[i]'(by omega),
      DExprUniformOccs (b.types.map (·.sig.name)) syn.universes b.params 0 seed := by
    intro i hi seed hmem
    have hFi := (List.forall₂_iff_get.mp hseedsF).2 i hi (by omega)
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hciLt : ci < (b.types[i]'hi).ctors.length := by
      have hlen := hFi.length_eq
      simp only [List.get_eq_getElem] at hlen
      omega
    have hpeel := (List.forall₂_iff_get.mp hFi).2 ci hciLt hci
    simp only [List.get_eq_getElem] at hpeel
    obtain ⟨body, hbody, hub⟩ := hunif ⟨i, hi⟩ ⟨ci, hciLt⟩
    simp only [Fin.getElem_fin] at hbody
    rw [hpeel] at hbody
    exact ⟨body, hbody.symm, hub⟩
  obtain ⟨reg₁, _, hpre, hregU, hprivLt⟩ := replaceQueueAt_seeds_uniformOccs hnoPrim hcontName
    (k := b.types.length) (by omega) hseedsU (fun _ h => (List.not_mem_nil h).elim) hrq
  exact ⟨reg₁, hpre, hregU, hprivLt⟩

private theorem prim_aux_params_mentions {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {s : Fin b.types.length} {c : Fin (b.types[s]).ctors.length}
    {hc : c.val < ctorsOfT syn.outss s.val}
    {g : Fin (syn.fields (Fin.castAdd syn.registry.length s) ⟨c.val, hc⟩).length}
    {a : Fin syn.registry.length} {idx : List OpenTerm}
    (hex : syn.exits (Fin.castAdd syn.registry.length s) ⟨c.val, hc⟩ g = .recursive (.inr a) idx) :
    ∃ bodyD ∈ (syn.outss[s.val]?).getD [],
      bodyD.Mentions (fun hd => hd = .priv a.val) (fun _ _ => False) := by
  have hexpR := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPLen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hopenC := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let j := Fin.castAdd syn.registry.length s
  let c' : Fin (ctorsOfT syn.outss j.val) := ⟨c.val, hc⟩
  obtain ⟨hfw, hexit, _, _⟩ := hwalk j c' g
  rw [hex] at hexit
  obtain ⟨hd, hhd, hsp, _, _⟩ := hexit
  have hhdEq : hd = .priv a.val := by
    simp only [memberHeadT, show ¬ (b.types.length + a.val < b.types.length) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, a.isLt, ↓reduceIte, Option.some.injEq] at hhd
    exact hhd.symm
  have hzPriv : (syn.tails j c' g).HasPriv a.val := by
    rw [hasPriv_spine, hsp, hhdEq]; exact Or.inl rfl
  have hfPriv : ((syn.fields j c')[g]).2.HasPriv a.val := hasPriv_fieldWalkT hfw hzPriv
  obtain ⟨hcpMap, hrootEq, _, _, _, _, _, _⟩ := hopenC j c'
  have hregNe : syn.registry ≠ [] := by intro h; have := a.isLt; simp [h] at this
  obtain ⟨rD, bodyD, hrD, hpeelD, houtD⟩ := (hexpR j c').2 hregNe
  have hbodyPriv : (OpenTermH.bindRaw false (syn.fields j c') (syn.ret j c')).HasPriv a.val :=
    hasPriv_bindRaw_fields (syn.fields j c') (syn.ret j c') g hfPriv
  obtain ⟨e', hpeelE, he'Priv⟩ := peelNPis_bindRaw a.val (syn.ctorParams j c')
    (OpenTermH.bindRaw false (syn.fields j c') (syn.ret j c'))
  have hcpLen : (syn.ctorParams j c').length = b.params := by
    have := congrArg List.length hcpMap; simp only [List.length_map] at this; omega
  rw [hcpLen, ← hrootEq] at hpeelE
  obtain ⟨bodyD', hpeelD', he'D⟩ := peelNPis_toClosedDExpr b.params hrD hpeelE
  rw [hpeelD] at hpeelD'; injection hpeelD' with hEq; subst hEq
  have hment : bodyD.Mentions (fun hd => hd = .priv a.val) (fun _ _ => False) :=
    hasPriv_toClosedDExpr_mentions he'D (he'Priv hbodyPriv)
  have houtMem : bodyD ∈ (syn.outss[s.val]?).getD [] := by
    cases h1 : syn.outss[s.val]? with
    | none => simp [j, h1] at houtD
    | some cs =>
      simp only [j, Fin.val_castAdd, h1, Option.bind_some] at houtD
      simp only [Option.getD_some]
      exact List.mem_of_getElem? houtD
  exact ⟨bodyD, houtMem, hment⟩

/-- Every auxiliary parameter tree targeted by a primary recursive field satisfies
`Term.UniformOccs` (`Layout.lean:205-227`). -/
theorem prim_aux_params_uniformOccs {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {s : Fin b.types.length} {c : Fin (b.types[s]).ctors.length}
    {hc : c.val < ctorsOfT syn.outss s.val}
    {g : Fin (syn.fields (Fin.castAdd syn.registry.length s) ⟨c.val, hc⟩).length}
    {a : Fin syn.registry.length} {idx : List OpenTerm}
    (hex : syn.exits (Fin.castAdd syn.registry.length s) ⟨c.val, hc⟩ g = .recursive (.inr a) idx)
    (q : Fin (syn.registry[a]).key.abstractedParams.length) :
    ∃ t_q : Term,
      OpenTerm.toClosedDExpr t_q.toOpen = some ((syn.registry[a]).key.abstractedParams[q.val]) ∧
      t_q.UniformOccs (b.types.map (·.sig.name)) syn.universes b.params 0 := by
  obtain ⟨reg₁, hpre, hregU, hprivLt⟩ := prim_aux_params_reg hlay
  obtain ⟨bodyD, houtMem, hment⟩ := prim_aux_params_mentions hlay hex
  have haLt : a.val < reg₁.length := hprivLt s.val s.isLt bodyD houtMem a.val hment
  obtain ⟨suf, hsuf⟩ := hpre
  have hentEq : syn.registry[a] = reg₁[a.val]'haLt := by
    have hget : ∀ (l : List _) (_ : reg₁ ++ suf = l) (hi : a.val < l.length),
        l[a.val]'hi = reg₁[a.val]'haLt := by
      rintro _ rfl _; exact List.getElem_append_left haLt
    exact hget syn.registry hsuf a.isLt
  have hmemP : (syn.registry[a]).key.abstractedParams[q.val] ∈ (reg₁[a.val]'haLt).key.abstractedParams := by
    rw [← hentEq]; exact List.getElem_mem q.isLt
  exact hregU (reg₁[a.val]'haLt) (List.getElem_mem haLt) _ hmemP

/-! ### 2. `uniformOccs_primMap_selfUniformNoRec` -/

private theorem selfUniform_of_map_step {ζ₀ : Sigs} {ι : IndSig} {n : Nat}
    (hn : ι.nparams ≤ n) (e₀ : Expr ζ₀ ι.nlevels n) :
    (e₀.map (.step .refl)).SelfUniform hn := by
  induction e₀ with
  | var _ | sort _ | const _ _ => trivial
  | ind _ _ _ _ _ ihp ihi => exact ⟨fun p => ihp p hn, fun i => ihi i hn⟩
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    exact ⟨trivial, fun p => ihp p hn, fun f => ihf f hn, fun r => ihr r hn⟩
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    exact ⟨trivial, fun p => ihp p hn, fun t => ihm t hn, fun t c => ihmin t c hn,
      fun i => ihi i hn, ihmaj hn⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα hn, ihr hn⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα hn, ihr hn, iha hn⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα hn, ihr hn, ihβ hn, ihf hn, ihh hn, iha hn⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα hn, ihr hn, ihβ hn, ihf hn, iha hn⟩
  | app _ _ ihf iha => exact ⟨ihf hn, iha hn⟩
  | lam _ _ iht ihb => exact ⟨iht hn, ihb (by omega)⟩
  | forallE _ _ iht ihb => exact ⟨iht hn, ihb (by omega)⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht hn, ihv hn, ihb (by omega)⟩

private theorem ctx_substN_selfUniform {ζ₀ : Sigs} {ι : IndSig} {n₀ m : Nat}
    (hn : ι.nparams ≤ n₀) {xs : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels m n₀}
    (hxs : ∀ v : Var m, ∃ w : Var n₀, xs v = .var w) :
    ∀ {k : Nat} (Δ : Ctx ζ₀ ι.nlevels m (m + k))
      (body : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (n₀ + k)),
      body.SelfUniform (by omega) →
      ((Ctx.substN xs k (Δ.map (.step .refl))).lam body).SelfUniform hn := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro body hb; exact hb
  | snoc k' Δ' A ih =>
    intro body hb
    simp only [Ctx.map, Ctx.lam]
    refine ih (.lam ((A.map (.step .refl)).subst (xs.liftN k')) body) ⟨?_, hb⟩
    have hsub : ∀ {p : Nat} (e₀ : Expr ζ₀ ι.nlevels (m + p))
        (σ : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (m + p) (n₀ + p)),
        (∀ v, ∃ w, σ v = .var w) →
        ((e₀.map (.step .refl)).subst σ).SelfUniform (by omega) := by
      intro p e₀ σ hσ
      have hren : ∃ r : Ren (m + p) (n₀ + p), σ = fun v => .var (r v) := by
        choose r hr using hσ; exact ⟨r, funext hr⟩
      obtain ⟨r, rfl⟩ := hren
      rw [Expr.subst_vars, ← Expr.map_rename]
      exact selfUniform_of_map_step (by omega) (e₀.rename r)
    refine hsub A (xs.liftN k') (fun v => ?_)
    have hliftN : ∀ (j : Nat) (v : Var (m + j)), ∃ w : Var (n₀ + j), (xs.liftN j) v = .var w := by
      intro j
      induction j with
      | zero => exact hxs
      | succ j ihj =>
        intro v
        cases v using Fin.lastCases with
        | last => exact ⟨Fin.last _, Subst.lift_last _⟩
        | cast u =>
          obtain ⟨w, hw⟩ := ihj u
          exact ⟨w.castSucc, by rw [Subst.liftN, Subst.lift_castSucc, hw]; simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w.isLt]⟩
    exact hliftN k' v

private theorem famAxHead_ind_reflect {ζ₀ : Sigs} {ℓ₀ : Nat} {ι : IndSig} :
    ∀ (k : Nat) (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι)),
      ∃ η₀ : Head ζ₀ (.inductive ι), η = η₀.map (famAxPrefix ζ₀ ℓ₀ k)
  | 0, η => ⟨η, rfl⟩
  | k + 1, .there η => by
    obtain ⟨η₀, rfl⟩ := famAxHead_ind_reflect k η
    exact ⟨η₀, rfl⟩

private theorem pubAxRoles_litN_reflect {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} (hguard : ∀ n ∈ natLiteralNames, n ∉ b.types.map (·.sig.name)) :
    ∀ {k : Nat} {e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0},
      (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litN k = some e →
      ∃ e₀ : Expr P.ζ syn.universes.length 0, e = e₀.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
  have hne : ∀ nm ∈ natLiteralNames, ∀ s : Fin b.types.length, nm ≠ primNamesFn b s := by
    intro nm hnm s heq
    exact hguard nm hnm (heq ▸ List.mem_map.mpr ⟨b.types[s], List.getElem_mem s.isLt, rfl⟩)
  intro k
  induction k with
  | zero =>
    intro e h
    obtain ⟨e₀, _, rfl⟩ := axRoles_head_reflect (hne `Nat.zero (by simp [natLiteralNames])) h
    exact ⟨e₀, rfl⟩
  | succ k ih =>
    intro e h
    simp only [Roles.litN, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    obtain ⟨s₀, _, rfl⟩ := axRoles_head_reflect (hne `Nat.succ (by simp [natLiteralNames])) hs
    obtain ⟨n₀, rfl⟩ := ih hn
    exact ⟨.app s₀ n₀, rfl⟩

private theorem pubAxRoles_litS_reflect {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} (hguard : ∀ n ∈ stringLiteralNames, n ∉ b.types.map (·.sig.name))
    {text : String} {e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0}
    (h : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litS text = some e) :
    ∃ e₀ : Expr P.ζ syn.universes.length 0, e = e₀.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
  have hne : ∀ nm ∈ stringLiteralNames, ∀ s : Fin b.types.length, nm ≠ primNamesFn b s := by
    intro nm hnm s heq
    exact hguard nm hnm (heq ▸ List.mem_map.mpr ⟨b.types[s], List.getElem_mem s.isLt, rfl⟩)
  have hnatGuard : ∀ n ∈ natLiteralNames, n ∉ b.types.map (·.sig.name) := fun n hn =>
    hguard n (by simp only [natLiteralNames, stringLiteralNames, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; tauto)
  have hlitL : ∀ (cs : List Char) {e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0},
      (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litL cs = some e →
      ∃ e₀ : Expr P.ζ syn.universes.length 0, e = e₀.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
    intro cs
    induction cs with
    | nil =>
      intro e hl
      simp only [Roles.litL, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hl
      obtain ⟨nil_, hnil, ch, hch, rfl⟩ := hl
      obtain ⟨nil₀, _, rfl⟩ := axRoles_head_reflect (hne `List.nil (by simp [stringLiteralNames])) hnil
      obtain ⟨ch₀, _, rfl⟩ := axRoles_head_reflect (hne `Char (by simp [stringLiteralNames])) hch
      exact ⟨.app nil₀ ch₀, rfl⟩
    | cons c cs ih =>
      intro e hl
      simp only [Roles.litL, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hl
      obtain ⟨cons_, hcons, ch, hch, ofNat, hof, n, hn, tl, htl, rfl⟩ := hl
      obtain ⟨cons₀, _, rfl⟩ := axRoles_head_reflect (hne `List.cons (by simp [stringLiteralNames])) hcons
      obtain ⟨ch₀, _, rfl⟩ := axRoles_head_reflect (hne `Char (by simp [stringLiteralNames])) hch
      obtain ⟨of₀, _, rfl⟩ := axRoles_head_reflect (hne `Char.ofNat (by simp [stringLiteralNames])) hof
      obtain ⟨n₀, rfl⟩ := pubAxRoles_litN_reflect hnatGuard hn
      obtain ⟨tl₀, rfl⟩ := ih htl
      exact ⟨.app (.app (.app cons₀ ch₀) (.app of₀ n₀)) tl₀, rfl⟩
  simp only [Roles.litS, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  obtain ⟨ofL₀, _, rfl⟩ := axRoles_head_reflect (hne `String.ofList (by simp [stringLiteralNames])) hofL
  obtain ⟨l₀, rfl⟩ := hlitL text.toList hl
  exact ⟨.app ofL₀ l₀, rfl⟩

private theorem genericProjOK_level_zero_or_ne {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (hE : EnvWF E) (hgp : GenericProjOK E η ηU s c hi ls v fieldIdx) :
    ∀ ν : Param ℓ → Nat, v.eval ν = 0 ∨ ((E.get η).block.level{ls}).eval ν ≠ 0 := by
  intro ν
  rcases hgp.recAllowed with hsub | hle
  · left
    have hB := hE.inductiveWF η
    have hparams := hB.params.instLevel (Q := fun _ => True) ls (fun _ => trivial)
    have hΓ₀ : E[(E.get η).block.params{ls}] ⊢ ok := by simpa using hparams.appendCtxWF (Γ := .nil) .nil
    have hps : ∀ p : Fin ι.nparams,
        E[(E.get η).block.params{ls}] ⊢ (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p :
          (E.get η).block.paramType ls Subst.id p := by
      intro p
      have hvar := hΓ₀.var p
      rw [← Ctx.get_instL] at hvar
      rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
      exact hvar
    have hU : (E.get ηU).block = PUnit.block := hgp.punitBlock
    have hms := derivedProjMotives_typed E η ηU s hB hU hi v hΓ₀ hps hgp.motiveTyped
    have hΓcase : E[(E.get η).block.params{ls} ++
        (E.get η).block.caseTele η ls Subst.id
          (derivedProjMotives E η ηU s hi ls v Subst.id
            (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c] ⊢ ok :=
      (hB.allCaseTele (.inl s) c hΓ₀ hps hms).appendCtxWF hΓ₀
    have hfieldTy0 : E[(E.get η).block.params{ls} ++
        (E.get η).block.caseTele η ls Subst.id
          (derivedProjMotives E η ηU s hi ls v Subst.id
            (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c] ⊢
        projCaseFieldType E η s c ls Subst.id fieldIdx : .sort .zero := by
      cases fieldIdx with
      | inl f =>
        rcases (hsub.eligible s c).ordinary f with hlev | ⟨i, _⟩
        · have hord0 : (((E.get η).block.ctors s c).ordinary f).level{ls} = .zero := by
            rw [hlev]; rfl
          have hwfOrd : E[(E.get η).block.params{ls} ++
              (E.get η).block.caseTele η ls Subst.id
                (derivedProjMotives E η ηU s hi ls v Subst.id
                  (canonicalProjMotive E η ηU s c hi ls Subst.id (.inl f))) s c] ⊢
              projCaseFieldType E η s c ls Subst.id (.inl f) :
              .sort (((E.get η).block.ctors s c).ordinary f).level{ls} :=
            hB.ordinaryFieldExpr s c f
              (fun p => InductiveWF.caseParams_congr s c p hps)
              (fun f' => hB.caseOrdinary_typed s c f' hps)
          rwa [hord0] at hwfOrd
        · exact hi.elim i
      | inr r =>
        have hlev := (hsub.eligible s c).recursive r
        have hlv0 : (E.get η).block.level{ls} = .zero := by rw [hlev]; rfl
        let msR := derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id (.inr r))
        have hpsCase := fun p => InductiveWF.caseParams_congr (ms := msR) s c p hps
        have hordCase := fun f' => hB.caseOrdinary_typed (ms := msR) s c f' hps
        have hσ := Ctor.forall_ordinarySubst (Nat.le_refl _) hpsCase hordCase
        have htele' := ((hB.recField_tele s c r).instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσ
        have hΓtele := htele'.appendCtxWF hΓcase
        have hσparams : ∀ p, Fin.append ((ι.ctors s c).caseParams (ζ₁ := ζ) (ℓ := ℓ) Subst.id)
              ((ι.ctors s c).caseOrdinary (ζ₁ := ζ) (ℓ := ℓ))
            (p.castAdd (ι.ctors s c).nfields) = (ι.ctors s c).caseParams (ζ₁ := ζ) (ℓ := ℓ) Subst.id p :=
          fun p => Fin.append_left _ _ p
        have his := fun i => hB.recField_instantiatedIndices s c r hσparams i hσ
        have hpsWk : ∀ p,
            E[((E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
                (derivedProjMotives E η ηU s hi ls v Subst.id
                  (canonicalProjMotive E η ηU s c hi ls Subst.id (.inr r))) s c) ++
              (((E.get η).block.ctors s c).recursive r).instantiatedTelescope ls
                (Fin.append ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary)] ⊢
              ((ι.ctors s c).caseParams Subst.id p).wkN ((ι.ctors s c).recursiveArity r) :
              (E.get η).block.paramType ls (fun p => ((ι.ctors s c).caseParams Subst.id p).wkN ((ι.ctors s c).recursiveArity r)) p :=
          fun p => by simpa using (hpsCase p).wkN
        have hbody0 := hB.sortType_congr _ hpsWk his
        have hvl0 : E.viewLevel η ls ((ι.ctors s c).recursiveTarget r) = .zero := by
          cases ht : (ι.ctors s c).recursiveTarget r with
          | inl s' => exact hlv0
          | inr a => have hnn := hsub.no_nested; exact absurd a.isLt (by omega)
        rw [hvl0] at hbody0
        have hpiProp : ∀ {a k : Nat} {Γ₁ : Ctx ζ ℓ 0 a} (Δ : Ctx ζ ℓ a k) (body : Expr ζ ℓ k),
            TeleWF E (fun _ => True) Γ₁ Δ → (E[Γ₁ ++ Δ] ⊢ body : .sort .zero) →
            E[Γ₁] ⊢ Δ.pi body : .sort .zero := by
          intro a k Γ₁ Δ
          induction Δ with
          | nil => intro body _ hb; exact hb
          | snoc Δ' A ih =>
            intro body hΔ hb
            cases hΔ with
            | snoc hΔ' hA =>
              obtain ⟨uA, _, hATy⟩ := hA
              have himax : Level.imax uA .zero = .zero := Level.ext fun μ => by simp [Level.eval_imax, Nat.imax]
              exact ih (.forallE A body) hΔ' (himax ▸ Defeq.forallEDF hATy hb hb)
        exact hpiProp _ _ htele' hbody0
    have hv0 : v = .zero :=
      TypeEq.sort_inj hE hΓcase (Defeq.uniqTy hE hΓcase hgp.caseEq.right hfieldTy0)
    rw [hv0]; rfl
  · by_cases h0 : ((E.get η).block.level{ls}).eval ν = 0
    · left
      have hle' := hle ν
      simp only [Level.eval_imax, h0, Nat.imax, ↓reduceIte] at hle'
      omega
    · exact Or.inr h0

private theorem ulevel_denotes_param_eq {ps : List Name} (hnd : ps.Nodup) :
    ∀ {i : Fin ps.length} {u : Level ps.length},
      ULevel.Denotes ps (.param ps[i]) u → u = .param i := by
  intro i u h
  generalize hnm : ps[i] = nm at h
  cases h with
  | param j =>
    have hji : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by simpa using hnm.symm))
    subst hji; rfl

private theorem reads_term_apps_inv {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {f : Term} {xs : List Term} {e : Expr ζ ps.length n}
    (hr : Reads E R ρ ps hnd Ξ φ (Term.apps f xs) e) :
    ∃ f' xs', e = xs'.foldl Expr.app f' ∧
      Reads E R ρ ps hnd Ξ φ f f' ∧
      List.Forall₂ (fun x x' => Reads E R ρ ps hnd Ξ φ x x') xs xs' := by
  induction xs generalizing f e with
  | nil => exact ⟨e, [], rfl, hr, .nil⟩
  | cons x xs ih =>
    obtain ⟨fx', xs', rfl, hfx, hxs⟩ := ih hr
    cases hfx with
    | app hf hx =>
      exact ⟨_, _ :: xs', rfl, hf, .cons hx hxs⟩

private theorem foldl_app_eq_apps {ζ : Sigs} {ℓ n : Nat} (f : Expr ζ ℓ n) :
    ∀ {k : Nat} (xs : Subst ζ ℓ k n),
      (List.ofFn xs).foldl Expr.app f = f.apps xs
  | 0, xs => by simp [Expr.apps_zero]
  | k + 1, xs => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_app_eq_apps f (fun i => xs i.castSucc), Expr.apps_last]

private theorem uniformOccs_primMap_occ_constTy
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {m : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0 (bev.fe.np + m)}
    (s : Fin b.types.length) :
    bev.fe.pubEnv[Γ] ⊢
      (Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) Level.param).wkClosed :
      ((bev.fe.paramsUp b.types.length).pi
        (((bev.fe.indices (Fin.castAdd syn.registry.length s)).map (famAxPrefix P.ζ syn.universes.length b.types.length)).pi
          (.sort bev.fe.level))).wkClosed := by
  have hconv := bev.fe.A_conv (Fin.castAdd syn.registry.length s)
  have hget : (bev.fe.pubEnv.get (famAxHeadOf P.ζ syn.universes.length b.types.length s)).constType =
      (bev.fe.A (Fin.castAdd syn.registry.length s)).map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
    have h := Leap.SessionTheory.axEnvAux_get_fam P.E (fun s' : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s'))
      b.types.length (Nat.le_refl _) s
    simpa using h
  have hty0 : bev.fe.pubEnv[.nil] ⊢
      Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) Level.param :
      ((bev.fe.A (Fin.castAdd syn.registry.length s)).map (famAxPrefix P.ζ syn.universes.length b.types.length)) := by
    have hwk0 : ∀ e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0,
        e.wkClosed (n := 0) = e := fun e => by
      rw [Expr.wkClosed_eq_rename, show (Fin.elim0 : Ren 0 0) = Ren.id from funext fun x => x.elim0, Expr.rename_id]
    have h1 := Defeq.constDF (E := bev.fe.pubEnv) (Γ := .nil)
      (η := famAxHeadOf P.ζ syn.universes.length b.types.length s) (ls := Level.param)
      (l := bev.fe.uA (Fin.castAdd syn.registry.length s))
    simp only [hget, Expr.instL_param, hwk0] at h1
    let hpre := axEnvPrefix P.E (fun s' => bev.fe.A (Fin.castAdd syn.registry.length s')) b.types.length (Nat.le_refl _)
    have hsigs := axEnvPrefix_sigs P.E (fun s' => bev.fe.A (Fin.castAdd syn.registry.length s')) b.types.length (Nat.le_refl _)
    have hAt := (bev.fe.A_typed (Fin.castAdd syn.registry.length s)).map hpre
    rw [hsigs] at hAt
    exact h1 hAt
  have hconvPub : bev.fe.pubEnv[.nil] ⊢
      (bev.fe.A (Fin.castAdd syn.registry.length s)).map (famAxPrefix P.ζ syn.universes.length b.types.length) ≡
      ((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)).pi (.sort bev.fe.level)).map
        (famAxPrefix P.ζ syn.universes.length b.types.length) typ := by
    let hpre := axEnvPrefix P.E (fun s' => bev.fe.A (Fin.castAdd syn.registry.length s')) b.types.length (Nat.le_refl _)
    have hsigs := axEnvPrefix_sigs P.E (fun s' => bev.fe.A (Fin.castAdd syn.registry.length s')) b.types.length (Nat.le_refl _)
    have hm := hconv.map hpre
    rw [hsigs] at hm
    exact Relation.TransGen.single ⟨_, hm⟩
  have hty1 : bev.fe.pubEnv[.nil] ⊢
      Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) Level.param :
      (bev.fe.paramsUp b.types.length).pi
        (((bev.fe.indices (Fin.castAdd syn.registry.length s)).map (famAxPrefix P.ζ syn.universes.length b.types.length)).pi
          (.sort bev.fe.level)) := by
    have h2 := hconvPub.conv hty0
    simpa only [Leap.SessionTheory.FormerEv.paramsUp, Ctx.map_pi, Ctx.map_append, tele_append_pi, Expr.map.sort] using h2
  exact hty1.wkClosed

private theorem uniformOccs_primMap_occ_body
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    (s : Fin b.types.length)
    (hΓall : (P.E.snoc (.inductive (blockOf P b syn bev)))[
      (blockOf P b syn bev).params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev))) ++
      ((blockOf P b syn bev).indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)))] ⊢[.noRec] ok) :
    let I := blockOf P b syn bev
    let ι := blockSig P b syn bev
    (P.E.snoc (.inductive I))[(I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))) ++
          ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))] ⊢[.noRec]
        .ind .here s Level.param
          (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q))
          (fun i : Fin (ι.nindices s) => .var (Fin.natAdd ι.nparams i)) :
        .sort I.level := by
  intro I ι
  have hblk : ((P.E.snoc (.inductive I)).get .here).block = I.map (.step .refl) :=
    Entry.block_map (.inductive I) (.step .refl)
  have hpsV : ∀ q : Fin ι.nparams,
      (P.E.snoc (.inductive I))[(I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))) ++
          ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))] ⊢[.noRec]
        Expr.var (Fin.castAdd (ι.nindices s) q) :
        ((P.E.snoc (.inductive I)).get .here).block.paramType Level.param
          (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q)) q := by
    intro q
    have hv := hΓall.var (Fin.castAdd (ι.nindices s) q)
    have hty : ((I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)) ++
          ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))).get
          (Fin.castAdd (ι.nindices s) q)) =
        ((P.E.snoc (.inductive I)).get .here).block.paramType Level.param
          (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q)) q := by
      rw [hblk, ← Inductive.paramType_eq_get_subst, Ctx.get_append]
      simp only [Inductive.map, Expr.instL_param, Expr.wkN_eq_rename]
      exact (Expr.subst_vars (ρ := Fin.castAdd (ι.nindices s)) _).symm
    exact hty ▸ hv
  have hisV : ∀ i : Fin (ι.nindices s),
      (P.E.snoc (.inductive I))[(I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))) ++
          ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))] ⊢[.noRec]
        Expr.var (Fin.natAdd ι.nparams i) :
        ((P.E.snoc (.inductive I)).get .here).block.indexType Level.param s
          (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q))
          (fun i : Fin (ι.nindices s) => .var (Fin.natAdd ι.nparams i)) i := by
    intro i
    have hv := hΓall.var (Fin.natAdd ι.nparams i)
    have hsubId : Fin.append (fun q : Fin ι.nparams => Expr.var (Fin.castAdd (ι.nindices s) q))
        (fun i : Fin (ι.nindices s) => Expr.var (Fin.natAdd ι.nparams i)) =
        (Subst.id : Subst (P.ζ.snoc (.inductive ι)) syn.universes.length
          (ι.nparams + ι.nindices s) (ι.nparams + ι.nindices s)) := by
      funext v
      cases v using Fin.addCases with
      | left q => simp [Subst.id]
      | right i => simp [Subst.id]
    have hty : ((I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)) ++
          ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))).get
          (Fin.natAdd ι.nparams i)) =
        ((P.E.snoc (.inductive I)).get .here).block.indexType Level.param s
          (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q))
          (fun i : Fin (ι.nindices s) => .var (Fin.natAdd ι.nparams i)) i := by
      rw [hblk, ← Inductive.indexType_eq_get_subst, hsubId, Expr.subst_id]
      simp only [Inductive.map, Expr.instL_param]
      rfl
    exact hty ▸ hv
  have hind := DefeqR.indDF (E := P.E.snoc (.inductive I)) (K := .noRec) (η := .here)
    (s := s) (ls := Level.param) hpsV hisV
  simpa [hblk, Inductive.map, Level.inst_param_tuple] using hind

private theorem uniformOccs_primMap_occ
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {d' m : Nat} {nm : Name} (hnm : nm ∈ b.types.map (·.sig.name))
    {Ξ : LocalContext (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d') (bev.fe.np + m)}
    {e_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d')}
    {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + m)}
    (hΓ : bev.fe.pubEnv[Ξ.toCtx] ⊢ ok)
    (hP_let : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hrd : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup Ξ (fun _ => none)
      (Term.apps (.const nm (syn.universes.map ULevel.param))
        (List.ofFn fun i : Fin b.params => Term.bound (d' + (b.params - 1 - i.val)))) e_pub)
    (hty : bev.fe.pubEnv[Ξ.toCtx] ⊢ e_pub.subst Ξ.letSubst : T_pub) :
    (primMap P b syn bev (e_pub.subst Ξ.letSubst)).SelfUniformNoRec P.E (blockOf P b syn bev)
      (by dsimp [blockSig]; omega)
      (primMapCtx P b syn bev Ξ.toCtx) := by
  let I := blockOf P b syn bev
  let ι := blockSig P b syn bev
  have hpubWF : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  obtain ⟨s, hsNm⟩ : ∃ s : Fin b.types.length, (b.types[s]).sig.name = nm := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hnm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    exact ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨f', xs', rfl, hf', hxs'⟩ := reads_term_apps_inv hrd
  cases hf' with
  | const hls hhd =>
    have hcoord : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord nm =
        some (.const .axiom syn.universes.length
          (famAxHeadOf P.ζ syn.universes.length b.types.length s)) := by
      rw [← hsNm]
      exact axRoles_coord_fam P.ρ _ (primNamesFn b) (primNamesFn_inj bev.primNames_nodup) _
        b.types.length (Nat.le_refl _) s s.isLt
    simp only [Roles.head, hcoord, Bind.bind, Option.bind_some, Roles.denote,
      Option.map_eq_some_iff] at hhd
    obtain ⟨lsFun, hlsFun, rfl⟩ := hhd
    have hlsParam : lsFun = Level.param := by
      unfold listToFinFun at hlsFun
      split at hlsFun
      · rename_i hlenLs
        injection hlsFun with hFunEq; subst hFunEq
        funext i
        have hi := (List.forall₂_iff_get.mp hls).2 i.val (by simp) (by omega)
        simp only [List.get_eq_getElem, List.getElem_map] at hi
        exact ulevel_denotes_param_eq bev.universes_nodup hi
      · cases hlsFun
    subst hlsParam
    have hlenXs : xs'.length = bev.fe.np := by
      have hlen := hxs'.length_eq
      simp only [List.length_ofFn] at hlen
      exact hlen.symm.trans bev.np_eq.symm
    have hxsEq : xs'.map (Expr.subst Ξ.letSubst) =
        List.ofFn (fun q : Fin bev.fe.np => (Expr.var ⟨q.val, by omega⟩ : Expr _ _ (bev.fe.np + m))) := by
      apply List.ext_getElem (by simp [hlenXs])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn]
      have hltBp : i < b.params := by rw [← bev.np_eq]; simpa [hlenXs] using hi1
      have hri := (List.forall₂_iff_get.mp hxs').2 i (by simp [hltBp]) (by simpa using hi1)
      simp only [List.get_eq_getElem, List.getElem_ofFn] at hri
      generalize hxe : xs'[i]'(by simpa using hi1) = x at hri ⊢
      cases hri with
      | bound hlt =>
        have hnp : bev.fe.np = b.params := bev.np_eq
        have hidx : (⟨bev.fe.np + d' - 1 - (d' + (b.params - 1 - i)), by omega⟩ : Var (bev.fe.np + d')) =
            ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        change Ξ.letSubst ⟨bev.fe.np + d' - 1 - (d' + (b.params - 1 - i)), _⟩ = _
        rw [hidx]
        exact hP_let ⟨i, by omega⟩
    have hfoldSub : (xs'.foldl Expr.app (Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) Level.param).wkClosed).subst Ξ.letSubst =
        ((Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) Level.param).wkClosed).apps
          (fun q : Fin bev.fe.np => Expr.var ⟨q.val, by omega⟩) := by
      have h1 : ∀ (l : List (Expr _ _ (bev.fe.np + d'))) (g : Expr _ _ (bev.fe.np + d')),
          (l.foldl Expr.app g).subst Ξ.letSubst = (l.map (Expr.subst Ξ.letSubst)).foldl Expr.app (g.subst Ξ.letSubst) := by
        intro l; induction l with | nil => intro _; rfl | cons x xs ih => intro g; exact ih (.app g x)
      rw [h1, Expr.wkClosed_subst, hxsEq, foldl_app_eq_apps]
    rw [hfoldSub] at hty ⊢
    let xsPub : Subst (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np (bev.fe.np + m) :=
      fun q => .var ⟨q.val, by omega⟩
    have hconstTy := uniformOccs_primMap_occ_constTy (P := P) (b := b) (syn := syn) (bev := bev) (Γ := Ξ.toCtx) s
    have hxsPub : SubstWF bev.fe.pubEnv (bev.fe.paramsUp b.types.length) Ξ.toCtx xsPub :=
      (apps_substWF hpubWF hΓ (bev.fe.paramsUp b.types.length) _ xsPub hconstTy hty).1
    let xsI : Subst (P.ζ.snoc (.inductive ι)) syn.universes.length ι.nparams (bev.fe.np + m) :=
      fun q => .var ⟨q.val, by dsimp [ι, blockSig]; omega⟩
    have hxsI : SubstWFR (P.E.snoc (.inductive I)) .noRec
        (I.params.map (.step .refl)) (primMapCtx P b syn bev Ξ.toCtx) xsI := fun v => by
      have hv := primMap_defeq P b syn bev (hxsPub v)
      dsimp only [primMap] at hv
      rw [← axMap_subst, Ctx.get_map, axMap_of_prefix] at hv
      have hfn : (fun w => axMap (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))
          (primTerm P b syn bev) (xsPub w)) = xsI := funext fun _ => rfl
      rw [hfn, ← Ctx.get_map] at hv
      exact hv
    have hprimApps : primMap P b syn bev
        (((Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) Level.param).wkClosed).apps xsPub) =
        ((Ctx.lam
          (.ind .here s Level.param
            (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q))
            (fun i : Fin (ι.nindices s) => .var (Fin.natAdd ι.nparams i)))
          ((I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))) ++
            ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))))).wkClosed).apps xsI := by
      have hwkCl : ∀ e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0,
          primMap P b syn bev (e.wkClosed (n := bev.fe.np + m)) = (primMap P b syn bev e).wkClosed := fun e => by
        rw [Expr.wkClosed_eq_rename, Expr.wkClosed_eq_rename, primMap, ← axMap_rename]; rfl
      rw [primMap, axMap_apps]
      change (primMap P b syn bev _).apps _ = _
      rw [hwkCl, primMap, axMap_const_fam]
      have hptEq : primTerm P b syn bev s Level.param =
          Ctx.lam
            (.ind .here s Level.param
              (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q))
              (fun i : Fin (ι.nindices s) => .var (Fin.natAdd ι.nparams i)))
            ((I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))) ++
              ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))) := by
        unfold primTerm
        simp only [I, blockOf, Ctx.instL_param, Ctx.map_append]
        rfl
      rw [hptEq]
      rfl
    rw [hprimApps]
    have hIwf := blockOf_wf P b syn bev hlay
    have hΔ₁ : TeleWFR (P.E.snoc (.inductive I)) .noRec (fun _ => True) .nil (I.params.map (.step .refl)) :=
      TeleWFR.map (Env.Prefix.step .refl) (fun _ _ _ => trivial) hIwf.params
    have hΔ₂ : TeleWFR (P.E.snoc (.inductive I)) .noRec (fun _ => True)
        (I.params.map (.step .refl)) ((I.indices s).map (.step .refl)) :=
      TeleWFR.map (Env.Prefix.step .refl) (fun _ _ _ => trivial) (hIwf.indices s)
    have hBody := uniformOccs_primMap_occ_body (bev := bev) s
      (hΔ₂.appendCtxWF (by simpa using hΔ₁.appendCtxWF .nil))
    have hRet : (P.E.snoc (.inductive I))[(I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι))) ++
          ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))] ⊢[.noRec]
        .sort I.level : .sort I.level.succ := DefeqR.sortDF
    have hbeta := ctx_lam_wkClosed_apps_beta_partial
      (I.params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))
      ((I.indices s).map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive ι)))
      (.ind .here s Level.param
        (fun q : Fin ι.nparams => .var (Fin.castAdd (ι.nindices s) q))
        (fun i : Fin (ι.nindices s) => .var (Fin.natAdd ι.nparams i)))
      (.sort I.level) xsI hΔ₁ hΔ₂ hRet hBody hxsI
    refine .defeq hbeta (.of_selfUniform ?_)
    refine ctx_substN_selfUniform (by dsimp [ι, blockSig]; omega) (fun q => ⟨⟨q.val, by dsimp [ι, blockSig]; omega⟩, rfl⟩)
      (I.indices s) _ ?_
    rw [Expr.subst_ind]
    refine ⟨⟨rfl, fun q => ?_⟩, fun i => ?_⟩
    · dsimp only
      rw [Expr.subst_var, Subst.liftN_castAdd]
      dsimp only [xsI]
      rw [Expr.wkN_eq_rename, Expr.rename.var]
      simp [Ren.wkN]
    · dsimp only
      rw [Expr.subst_var, Subst.liftN_var]; trivial

private theorem uniformOccs_primMap_proj
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {d' m : Nat} {owner : Name} {idx : Nat} {s : Term}
    {Ξ : LocalContext (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d') (bev.fe.np + m)}
    {e_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d')}
    {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + m)}
    (ihs : ∀ {s' : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
        syn.universes.length (bev.fe.np + d')}
      {Ts : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
        syn.universes.length (bev.fe.np + m)},
      Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
        syn.universes bev.universes_nodup Ξ (fun _ => none) s s' →
      (bev.fe.pubEnv[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst : Ts) →
      (primMap P b syn bev (s'.subst Ξ.letSubst)).SelfUniformNoRec P.E (blockOf P b syn bev)
        (by dsimp [blockSig]; omega) (primMapCtx P b syn bev Ξ.toCtx))
    (hrd : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup Ξ (fun _ => none) (.proj owner idx s) e_pub)
    (hty : bev.fe.pubEnv[Ξ.toCtx] ⊢ e_pub.subst Ξ.letSubst : T_pub) :
    (primMap P b syn bev (e_pub.subst Ξ.letSubst)).SelfUniformNoRec P.E (blockOf P b syn bev)
      (by dsimp [blockSig]; omega) (primMapCtx P b syn bev Ξ.toCtx) := by
  let I := blockOf P b syn bev
  let ι := blockSig P b syn bev
  have hpubWF : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  cases hrd with
  | @proj ι₀ η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
    obtain ⟨η₀, rfl⟩ := famAxHead_ind_reflect b.types.length η
    have hpreEq : (axEnvPrefix P.E (fun s => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)).sigs = famAxPrefix P.ζ syn.universes.length b.types.length :=
      axEnvPrefix_sigs P.E _ b.types.length (Nat.le_refl _)
    have hηU : Head.here.map (axPre P.pre (fun s => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)).sigs =
        (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
      have hgo : ∀ (i : Nat) (hi : i ≤ b.types.length),
          Head.here.map (axPre P.pre (fun s => bev.fe.A (Fin.castAdd syn.registry.length s)) i hi).sigs =
          (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length i) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          exact congrArg Head.there (ih (Nat.le_of_succ_le hi))
      exact hgo b.types.length (Nat.le_refl _)
    rw [canonicalProjTerm_subst] at hty ⊢
    obtain ⟨hpsTy, hmajTy⟩ := canonicalProjTerm_typing_inv hpubWF hty
    have hprojTy := hgp.1.hasType hpubWF hpsTy hmajTy
    rw [← hfi] at hprojTy
    let T₀ := (canonicalProjMotive bev.fe.pubEnv (η₀.map (famAxPrefix P.ζ syn.universes.length b.types.length))
      (Head.here.map (axPre P.pre (fun s => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)).sigs) sSort c hi ls
      (fun p => (ps_raw p).subst Ξ.letSubst) fieldIdx).inst (s'.subst Ξ.letSubst)
    have hT₀_sort : bev.fe.pubEnv[Ξ.toCtx] ⊢ T₀ : .sort v := by
      let ηP := η₀.map (famAxPrefix P.ζ syn.universes.length b.types.length)
      have hB := hpubWF.inductiveWF ηP
      have hparams := hB.params.instLevel (Q := fun _ => True) ls (fun _ => trivial)
      have hΓp : bev.fe.pubEnv[(bev.fe.pubEnv.get ηP).block.params{ls}] ⊢ ok := by
        simpa using hparams.appendCtxWF (Γ := .nil) .nil
      have hind : bev.fe.pubEnv[(bev.fe.pubEnv.get ηP).block.params{ls}] ⊢
          .ind ηP sSort ls Subst.id hi.elim :
          .sort (bev.fe.pubEnv.get ηP).block.level{ls} :=
        .indDF (fun p => by
          have hvar := hΓp.var p
          rw [← Ctx.get_instL] at hvar
          rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]; exact hvar) hi.elim
      have hΘ : TeleWF bev.fe.pubEnv (fun _ => True) .nil
          ((bev.fe.pubEnv.get ηP).block.params{ls}.snoc
            (.ind ηP sSort ls Subst.id hi.elim)) :=
        .snoc hparams ⟨_, trivial, by simpa using hind⟩
      have hσ : bev.fe.pubEnv[Ξ.toCtx] ⊢ Subst.extend (fun p => (ps_raw p).subst Ξ.letSubst) (s'.subst Ξ.letSubst) ⊣
          (bev.fe.pubEnv.get ηP).block.params{ls}.snoc
            (.ind ηP sSort ls Subst.id hi.elim) := by
        refine SubstEq.extend ?_ (Inductive.paramSubstEq hpsTy)
        have heq : (Expr.ind ηP sSort ls Subst.id hi.elim).subst
            (fun p => (ps_raw p).subst Ξ.letSubst) =
            .ind ηP sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim := by
          rw [Expr.subst_ind]; congr 1; exact funext fun i => hi.elim i
        rwa [heq]
      have hsub := hgp.1.motiveTyped.substitution hσ
      rw [← hfi] at hsub
      have hmotEq : (canonicalProjMotive bev.fe.pubEnv ηP
          (Head.here.map (axPre P.pre (fun s => bev.fe.A (Fin.castAdd syn.registry.length s))
            b.types.length (Nat.le_refl _)).sigs) sSort c hi ls Subst.id fieldIdx).subst
          (Subst.extend (fun p => (ps_raw p).subst Ξ.letSubst) (s'.subst Ξ.letSubst)) = T₀ := by
        rw [← Expr.inst_subst_lift, canonicalProjMotive_subst]; rfl
      rwa [hmotEq] at hsub
    let hstep : Env.Prefix P.E (P.E.snoc (.inductive I)) := .step .refl
    have hpmProj : primMap P b syn bev
        (canonicalProjTerm bev.fe.pubEnv (η₀.map (famAxPrefix P.ζ syn.universes.length b.types.length))
          (Head.here.map (axPre P.pre (fun s => bev.fe.A (Fin.castAdd syn.registry.length s))
            b.types.length (Nat.le_refl _)).sigs) sSort c hi ls v
          (fun p => (ps_raw p).subst Ξ.letSubst) fieldIdx (s'.subst Ξ.letSubst)) =
        canonicalProjTerm (P.E.snoc (.inductive I)) (.there η₀) (.there (Head.here.map P.pre.sigs))
          sSort c hi ls v (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
          fieldIdx (primMap P b syn bev (s'.subst Ξ.letSubst)) := by
      rw [hηU, primMap]
      exact axMap_canonicalProjTerm (fun s => bev.fe.A (Fin.castAdd syn.registry.length s))
        hstep (primTerm P b syn bev) η₀ (Head.here.map P.pre.sigs)
        sSort c hi ls v (fun p => (ps_raw p).subst Ξ.letSubst) fieldIdx (s'.subst Ξ.letSubst)
    rw [hpmProj]
    unfold canonicalProjTerm derivedProjTerm
    have huniq' : ∀ c' : Fin (ι₀.nctors sSort), c' = c := fun c' => by
      have := huniq c'; omega
    have hlv : ∀ ν, v.eval ν = 0 ∨ ((P.E.get η₀).block.level{ls}).eval ν ≠ 0 := by
      have hlv0 := genericProjOK_level_zero_or_ne hpubWF hgp.1
      have hblk : (bev.fe.pubEnv.get (η₀.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
          (P.E.get η₀).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
        have := Env.get_map (axEnvPrefix P.E (fun s => bev.fe.A (Fin.castAdd syn.registry.length s))
          b.types.length (Nat.le_refl _)) η₀
        rw [hpreEq] at this
        cases hget : P.E.get η₀; rw [hget] at this; exact congrArg Entry.block this
      intro ν
      simpa [hblk, Inductive.map] using hlv0 ν
    have hmajNR : DefeqNoRec P.E I (primMapCtx P b syn bev Ξ.toCtx)
        (primMap P b syn bev (s'.subst Ξ.letSubst)) (primMap P b syn bev (s'.subst Ξ.letSubst))
        (.ind (.there η₀) sSort ls (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst)) hi.elim) := by
      have h1 := primMap_defeq P b syn bev hmajTy
      have hfn : (fun i : Fin (ι₀.nindices sSort) =>
          axMap (ℓ := syn.universes.length) (n := bev.fe.np + m) (.step .refl)
            (primTerm P b syn bev) (hi.elim i)) =
          (hi.elim : Fin (ι₀.nindices sSort) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (bev.fe.np + m)) :=
        funext fun i => hi.elim i
      change DefeqNoRec P.E I _ _ _ (Expr.ind _ _ _ _ _) at h1
      simpa only [unstepFamAxHead_base, hpreEq, hfn, Head.map, id_eq, primMap] using h1
    have hrecNR : DefeqNoRec P.E I (primMapCtx P b syn bev Ξ.toCtx)
        (canonicalProjTerm (P.E.snoc (.inductive I)) (.there η₀) (.there (Head.here.map P.pre.sigs))
          sSort c hi ls v (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
          fieldIdx (primMap P b syn bev (s'.subst Ξ.letSubst)))
        (canonicalProjTerm (P.E.snoc (.inductive I)) (.there η₀) (.there (Head.here.map P.pre.sigs))
          sSort c hi ls v (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
          fieldIdx (primMap P b syn bev (s'.subst Ξ.letSubst)))
        (primMap P b syn bev T₀) := by
      rw [← hpmProj]
      exact primMap_defeq P b syn bev hprojTy
    have hTNR : DefeqNoRec P.E I (primMapCtx P b syn bev Ξ.toCtx)
        (primMap P b syn bev T₀) (primMap P b syn bev T₀) (.sort v) :=
      primMap_defeq P b syn bev hT₀_sort
    have hmin : derivedProjMinors (P.E.snoc (.inductive I)) (.there η₀) (.there (Head.here.map P.pre.sigs))
        sSort c hi ls v (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
        (canonicalProjMotive (P.E.snoc (.inductive I)) (.there η₀) (.there (Head.here.map P.pre.sigs))
          sSort c hi ls (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst)) fieldIdx)
        fieldIdx (.inl sSort) c =
        Ctx.lam
          (match fieldIdx with
           | .inl f => (ι₀.ctors sSort c).caseOrdinary f
           | .inr r => (ι₀.ctors sSort c).caseRecursive r)
          (((P.E.snoc (.inductive I)).get (.there η₀)).block.caseTele (.there η₀) ls
            (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
            (derivedProjMotives (P.E.snoc (.inductive I)) (.there η₀) (.there (Head.here.map P.pre.sigs))
              sSort hi ls v (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
              (canonicalProjMotive (P.E.snoc (.inductive I)) (.there η₀) (.there (Head.here.map P.pre.sigs))
                sSort c hi ls (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst)) fieldIdx))
            sSort c) := by
      rw [derivedProjMinors_self]; cases fieldIdx <;> rfl
    exact .proj_there η₀ sSort c huniq' hi ls v _ _ _ _ (primMap P b syn bev T₀) fieldIdx
      hlv hmajNR hrecNR hTNR hmin (ihs hs hsty)

/-- Any `Term.UniformOccs` tree read in `bev.fe.pubEnv` under an arbitrary `LocalTele` `Ξ`
(whose `let`-substituted bindings are `SelfUniformNoRec` and whose first `np` slots are the
block parameter variables) maps under `primMap ∘ subst Ξ.letSubst` to `Expr.SelfUniformNoRec`
in `P.E.snoc (.inductive (blockOf P b syn bev))`. -/
theorem uniformOccs_primMap_selfUniformNoRec
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {d m : Nat}
    {Ξ : LocalContext (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d) (bev.fe.np + m)}
    {t : Term} {e_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d)}
    {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + m)}
    (hu : t.UniformOccs (b.types.map (·.sig.name)) syn.universes b.params d)
    (hΓ : bev.fe.pubEnv[Ξ.toCtx] ⊢ ok)
    (hP_let : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hletUnif : ∀ v : Var (bev.fe.np + d),
      (primMap P b syn bev (Ξ.letSubst v)).SelfUniformNoRec P.E (blockOf P b syn bev)
        (by dsimp [blockSig]; omega)
        (primMapCtx P b syn bev Ξ.toCtx))
    (hrd : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup Ξ (fun _ => none) t e_pub)
    (hty : bev.fe.pubEnv[Ξ.toCtx] ⊢ e_pub.subst Ξ.letSubst : T_pub) :
    (primMap P b syn bev (e_pub.subst Ξ.letSubst)).SelfUniformNoRec P.E (blockOf P b syn bev)
      (by dsimp [blockSig]; omega)
      (primMapCtx P b syn bev Ξ.toCtx) := by
  let I := blockOf P b syn bev
  induction hu generalizing m T_pub with
  | @occ d' nm hnm =>
    exact uniformOccs_primMap_occ hlay hnm hΓ hP_let hrd hty
  | @const _ nm _ hnot =>
    cases hrd with
    | const _ hhd =>
      have hne : ∀ s : Fin b.types.length, nm ≠ primNamesFn b s := fun s heq =>
        hnot (heq ▸ List.mem_map.mpr ⟨b.types[s], List.getElem_mem s.isLt, rfl⟩)
      obtain ⟨t₀, _, rfl⟩ := axRoles_head_reflect hne hhd
      rw [Expr.wkClosed_subst, primMap, ← Expr.map_wkClosed, axMap_of_prefix]
      exact .of_selfUniform (selfUniform_of_map_step (by dsimp [blockSig]; omega) _)
  | app _ _ ihf iha =>
    cases hrd with
    | app hf ha =>
      obtain ⟨A, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hΓ hP_let hletUnif hf hfTy) (iha hΓ hP_let hletUnif ha haTy)
  | @lam d' _ _ _ _ ihA ihb =>
    cases hrd with
    | @lam _ _ _ _ _ _ A' b' hA hb =>
      obtain ⟨B, hbTy, hTconv⟩ := Defeq.lam_inv hty hΓ
      obtain ⟨_, hpiTy⟩ := hTconv.right
      obtain ⟨⟨u₁, hATy⟩, _⟩ := Defeq.forallE_inv hpiTy
      have hΓ' : bev.fe.pubEnv[(Ξ.snocVar A').toCtx] ⊢ ok := hΓ.snoc ⟨u₁, hATy⟩
      have hP' : ∀ q : Fin bev.fe.np, (Ξ.snocVar A').letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩ := by
        intro q
        have hq : (⟨q.val, by omega⟩ : Var (bev.fe.np + d' + 1)) = (⟨q.val, by omega⟩ : Var (bev.fe.np + d')).castSucc :=
          Fin.ext rfl
        rw [hq, LocalContext.letSubst, Subst.lift_castSucc, hP_let q]
        dsimp only [Expr.wk, Expr.wkFrom]
        rw [Expr.rename.var]
        simp only [Ren.wkFrom, show q.val < bev.fe.np + m by omega]
        rfl
      have hlet' : ∀ v : Var (bev.fe.np + (d' + 1)),
          (primMap P b syn bev ((Ξ.snocVar A').letSubst v)).SelfUniformNoRec P.E I
            (by dsimp [I, blockSig]; omega) (primMapCtx P b syn bev (Ξ.snocVar A').toCtx) := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have hlast : (Ξ.snocVar A').letSubst (Fin.last (bev.fe.np.add d')) = .var (Fin.last (bev.fe.np + m)) :=
            Subst.lift_last Ξ.letSubst
          rw [hlast]
          exact .of_selfUniform trivial
        | cast w =>
          simp only [LocalContext.letSubst, Subst.lift_castSucc, primMap, axMap_wk, primMapCtx]
          exact (hletUnif w).wk _
      have hlf : liftFree (fun _ : Nat => (none : Option (Var (bev.fe.np + d')))) = fun _ => none := by
        funext x; rfl
      rw [hlf] at hb
      have hbTy' : bev.fe.pubEnv[(Ξ.snocVar A').toCtx] ⊢ b'.subst (Ξ.snocVar A').letSubst : B := hbTy
      exact .lam (ihA hΓ hP_let hletUnif hA hATy) (ihb (m := m + 1) (Ξ := Ξ.snocVar A') hΓ' hP' hlet' hb hbTy')
  | @pi d' _ _ _ _ ihA ihb =>
    cases hrd with
    | @pi _ _ _ _ _ _ A' b' hA hb =>
      obtain ⟨⟨u₁, hATy⟩, ⟨u₂, hbTy⟩⟩ := Defeq.forallE_inv hty
      have hΓ' : bev.fe.pubEnv[(Ξ.snocVar A').toCtx] ⊢ ok := hΓ.snoc ⟨u₁, hATy⟩
      have hP' : ∀ q : Fin bev.fe.np, (Ξ.snocVar A').letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩ := by
        intro q
        have hq : (⟨q.val, by omega⟩ : Var (bev.fe.np + d' + 1)) = (⟨q.val, by omega⟩ : Var (bev.fe.np + d')).castSucc :=
          Fin.ext rfl
        rw [hq, LocalContext.letSubst, Subst.lift_castSucc, hP_let q]
        dsimp only [Expr.wk, Expr.wkFrom]
        rw [Expr.rename.var]
        simp only [Ren.wkFrom, show q.val < bev.fe.np + m by omega]
        rfl
      have hlet' : ∀ v : Var (bev.fe.np + (d' + 1)),
          (primMap P b syn bev ((Ξ.snocVar A').letSubst v)).SelfUniformNoRec P.E I
            (by dsimp [I, blockSig]; omega) (primMapCtx P b syn bev (Ξ.snocVar A').toCtx) := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have hlast : (Ξ.snocVar A').letSubst (Fin.last (bev.fe.np.add d')) = .var (Fin.last (bev.fe.np + m)) :=
            Subst.lift_last Ξ.letSubst
          rw [hlast]
          exact .of_selfUniform trivial
        | cast w =>
          simp only [LocalContext.letSubst, Subst.lift_castSucc, primMap, axMap_wk, primMapCtx]
          exact (hletUnif w).wk _
      have hlf : liftFree (fun _ : Nat => (none : Option (Var (bev.fe.np + d')))) = fun _ => none := by
        funext x; rfl
      rw [hlf] at hb
      have hbTy' : bev.fe.pubEnv[(Ξ.snocVar A').toCtx] ⊢ b'.subst (Ξ.snocVar A').letSubst : .sort u₂ := hbTy
      exact .forallE (ihA hΓ hP_let hletUnif hA hATy) (ihb (m := m + 1) (Ξ := Ξ.snocVar A') hΓ' hP' hlet' hb hbTy')
  | @letE d' _ _ _ _ _ _ _ ihv ihb =>
    cases hrd with
    | @letE _ _ _ _ _ _ _ ty' v' b' _ hv hb =>
      obtain ⟨rT, _, hvTy, hinstTy, _⟩ := Defeq.letE_inv hty hΓ
      have hvU := ihv hΓ hP_let hletUnif hv hvTy
      have hP' : ∀ q : Fin bev.fe.np, (Ξ.snocLet ty' v').letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩ := by
        intro q
        have hq : (⟨q.val, by omega⟩ : Var (bev.fe.np + d' + 1)) = (⟨q.val, by omega⟩ : Var (bev.fe.np + d')).castSucc :=
          Fin.ext rfl
        rw [hq, LocalContext.letSubst, Subst.extend_castSucc]
        exact hP_let q
      have hlet' : ∀ v : Var (bev.fe.np + (d' + 1)),
          (primMap P b syn bev ((Ξ.snocLet ty' v').letSubst v)).SelfUniformNoRec P.E I
            (by dsimp [I, blockSig]; omega) (primMapCtx P b syn bev (Ξ.snocLet ty' v').toCtx) := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have hlast : (Ξ.snocLet ty' v').letSubst (Fin.last (bev.fe.np.add d')) = v'.subst Ξ.letSubst :=
            Subst.extend_last Ξ.letSubst (v'.subst Ξ.letSubst)
          rw [hlast]
          exact hvU
        | cast w => simpa only [LocalContext.letSubst, LocalContext.toCtx, Subst.extend_castSucc] using hletUnif w
      have hbTy : bev.fe.pubEnv[(Ξ.snocLet ty' v').toCtx] ⊢ b'.subst (Ξ.snocLet ty' v').letSubst : rT := by
        simpa only [LocalContext.toCtx, LocalContext.letSubst, ← Expr.inst_subst_lift] using hinstTy
      have hlf : liftFree (fun _ : Nat => (none : Option (Var (bev.fe.np + d')))) = fun _ => none := by
        funext x; rfl
      rw [hlf] at hb
      have hbU := ihb (Ξ := Ξ.snocLet ty' v') hΓ hP' hlet' hb hbTy
      refine .letE ?_
      simpa only [primMap, ← axMap_inst, LocalContext.letSubst, LocalContext.toCtx, ← Expr.inst_subst_lift] using hbU
  | proj _ _ ihs =>
    exact uniformOccs_primMap_proj (fun hs hsty => ihs hΓ hP_let hletUnif hs hsty) hrd hty
  | bound =>
    cases hrd with
    | bound _ => exact hletUnif _
  | free =>
    cases hrd with
    | free h => cases h
  | sort =>
    cases hrd with
    | sort _ => exact .of_selfUniform trivial
  | natLit hguard =>
    cases hrd with
    | natLit hl =>
      obtain ⟨e₀, rfl⟩ := pubAxRoles_litN_reflect hguard hl
      rw [Expr.wkClosed_subst, primMap, ← Expr.map_wkClosed, axMap_of_prefix]
      exact .of_selfUniform (selfUniform_of_map_step (by dsimp [blockSig]; omega) _)
  | strLit hguard =>
    cases hrd with
    | strLit hl =>
      obtain ⟨e₀, rfl⟩ := pubAxRoles_litS_reflect hguard hl
      rw [Expr.wkClosed_subst, primMap, ← Expr.map_wkClosed, axMap_of_prefix]
      exact .of_selfUniform (selfUniform_of_map_step (by dsimp [blockSig]; omega) _)

/-! ### 3. `blockOf_primAuxParamsUniform` (N2) -/

/-- **N2:** `primAuxParamsUniform` for `I := blockOf P b syn bev`. -/
theorem blockOf_primAuxParamsUniform
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let ι := blockSig P b syn bev
    ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (r : Fin (ι.ctors s c).nrecFields)
      (a : Fin ι.nnested),
      (ι.ctors s c).recursiveTarget r = .inr a →
      ∀ q : Fin (I.auxSorts a).containerSig.nparams,
        ((I.auxSorts a).params q).SelfUniformNoRec P.E I le_rfl (I.params.map (.step .refl)) := by
  intro I ι s c r a htgt q
  let j : Fin (memberCountT b syn.registry) := Fin.castAdd syn.registry.length s
  let c' : Fin (ctorsOfT syn.outss j.val) := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j c'
  let g_ev : Fin ev.nf := ev.recFields[r]
  let g : Fin (syn.fields j c').length := ⟨g_ev.val, by rw [← bev.dims_ctor j c']; exact g_ev.isLt⟩
  -- Relate `ev.recTargetFin r` to `syn.exits j c' g` via `bev.reads.2.2.1`
  have hexR := bev.reads.2.2.1 j c' g
  have hrec := ev.recFields_get_isRec r
  have hexAux : ∃ idx, syn.exits j c' g = .recursive (.inr a) idx := by
    dsimp only at hexR
    cases hEx : syn.exits j c' g with
    | ordinary =>
      cases hEv : ev.exit g_ev with
      | ordinary _ _ =>
        change Leap.SessionTheory.CtorEv.isRec ev g_ev = true at hrec
        unfold Leap.SessionTheory.CtorEv.isRec at hrec
        rw [hEv] at hrec; cases hrec
      | recursive _ _ _ _ _ _ =>
        change (match syn.exits j c' g, ev.exit g_ev with | _, _ => _) at hexR
        rw [hEx, hEv] at hexR; exact hexR.elim
    | recursive t idx =>
      cases hEv : ev.exit g_ev with
      | ordinary _ _ =>
        change (match syn.exits j c' g, ev.exit g_ev with | _, _ => _) at hexR
        rw [hEx, hEv] at hexR; exact hexR.elim
      | recursive ar Δ t' κ _ _ =>
        change (match syn.exits j c' g, ev.exit g_ev with | _, _ => _) at hexR
        rw [hEx, hEv] at hexR
        have ht'Eq : t' = ev.recTargetFin r := by
          have haux : ev.recExitAux g_ev (ev.recFields_get_isRec r) =
              { arity := ar, target := t', tele := Δ, idx := κ } := by
            unfold Leap.SessionTheory.CtorEv.recExitAux
            split
            · rename_i _ _ h'
              rw [hEv] at h'; cases h'
            · rename_i _ _ _ _ _ _ h'
              rw [hEv] at h'; cases h'; rfl
          exact (congrArg Leap.SessionTheory.RecExit.target haux).symm
        have htgt' : toSortIdx b.types.length syn.registry.length t' = .inr a := by
          rw [ht'Eq]; exact htgt
        cases t with
        | inl s₀ =>
          have hteq : s₀.val = t'.val := hexR.2.1
          have hlt : t'.val < b.types.length := by have := s₀.isLt; omega
          simp only [toSortIdx, hlt, ↓reduceDIte] at htgt'
          cases htgt'
        | inr a₀ =>
          have hteq : b.types.length + a₀.val = t'.val := hexR.2.1
          have hge : ¬ t'.val < b.types.length := by omega
          simp only [toSortIdx, hge, ↓reduceDIte, Sum.inr.injEq] at htgt'
          have haEq : a₀ = a := by
            have hval := congrArg Fin.val htgt'
            dsimp only at hval
            exact Fin.ext (by omega)
          subst haEq
          exact ⟨idx, rfl⟩
  obtain ⟨idx, hex⟩ := hexAux
  obtain ⟨_, _, hargsLen, hargsRd⟩ := bev.reads.2.2.2.2.2.1 a
  have hqLt : q.val < (syn.registry[a]).key.abstractedParams.length := by
    have h1 : ((syn.registry[a]).key.abstractedParams.map OpenTerm.ofDExpr).length = (bev.entry a).J.nparams := hargsLen
    have h2 : q.val < (bev.entry a).J.nparams := q.isLt
    simp only [List.length_map] at h1; omega
  obtain ⟨t_q, ht_q, hu_q⟩ := prim_aux_params_uniformOccs hlay hex ⟨q.val, hqLt⟩
  have hrd_q := hargsRd q
  have hcloseEq : OpenTerm.close bev.priv (((syn.registry[a]).key.abstractedParams.map OpenTerm.ofDExpr)[q.val]'(by rw [hargsLen]; exact q.isLt)) = t_q := by
    simp only [List.getElem_map]
    exact openTerm_ofDExpr_toClosedDExpr_toOpen bev.priv ht_q
  rw [hcloseEq] at hrd_q
  have hΓ : bev.fe.pubEnv[(LocalContext.ofCtx (bev.fe.paramsUp b.types.length)).toCtx] ⊢ ok := by
    rw [localTele_ofCtx_toCtx]
    let hpre := axEnvPrefix P.E (fun s => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length (Nat.le_refl _)
    have hsigs := axEnvPrefix_sigs P.E (fun s => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length (Nat.le_refl _)
    have hm := (bev.fe.params_wf.map hpre).appendCtxWF .nil
    rw [hsigs] at hm
    simpa [Leap.SessionTheory.FormerEv.paramsUp] using hm
  have hty_q := entryEv_d_typed P b syn bev a q
  dsimp only at hty_q
  rw [← Expr.subst_id ((bev.entry a).d q),
    ← localTele_ofCtx_letSubst (Γ := bev.fe.paramsUp b.types.length)] at hty_q
  have hres := uniformOccs_primMap_selfUniformNoRec (d := 0) (m := 0)
    (Ξ := LocalContext.ofCtx (bev.fe.paramsUp b.types.length)) hlay hu_q hΓ
    (fun p => by simp [localTele_ofCtx_letSubst, Subst.id])
    (fun v => by
      rw [localTele_ofCtx_letSubst]
      exact .of_selfUniform trivial)
    hrd_q.1 (by rw [localTele_ofCtx_toCtx]; exact hty_q)
  have hctxEq : primMapCtx P b syn bev (LocalContext.ofCtx (bev.fe.paramsUp b.types.length)).toCtx =
      I.params.map (.step .refl) := by
    rw [localTele_ofCtx_toCtx, Leap.SessionTheory.FormerEv.paramsUp, primMapCtx, axMapCtx_of_prefix]
    rfl
  simpa only [localTele_ofCtx_letSubst, Expr.subst_id, hctxEq, I, blockOf, auxParams] using hres

end Model
