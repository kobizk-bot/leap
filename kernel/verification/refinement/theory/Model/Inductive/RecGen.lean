module

public import Model.Inductive.RecSpec

/-!
# Recursor generation and restoration soundness

Reading and restoration lemmas for generated recursor rows (`GenerateViewsT` + `RestoreViewsT`):
- Section 1: Recursor universe parameters (`recLs`, `recL`) and `Reads` lifting (`reads_instL_rec`).
- Section 2: `abstractRev` calculus on `OpenTermH` / `GenTerm` (`bindRaw`, `openBindersT`,
  `openPis`, `instLamsT`, `UnannotatesT`, and `GenCtorOfT` reading extraction).
- Section 3: Restoration soundness (`restoreExpr_reads_conv`) using `extAuxTerm_apps_defeq_indHead`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm head_map_trans CtxEquivNoRec
  defeqNoRec_ctxEquiv typeEqNoRec_ctxEquiv)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)
open Leap.SessionTheory (ctxEquiv_refl ctxEquiv_toRight ctxEquiv_toLeft subst_lift_inst canonicalProjTerm_typing_inv)

/-! ### 1. Recursor universe parameters and `Reads` level-lifting -/

section RecUniverses

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

theorem recUniverses_nodup {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    syn.recUniverses.Nodup := by
  have hnd : syn.universes.Nodup := hlay.2.2.1
  have hru := hlay.2.2.2.1
  cases hop : syn.onlyProp
  · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hru
    obtain ⟨u, hruEq, huNot, _⟩ := hru
    rw [hruEq]; exact List.nodup_cons.mpr ⟨huNot, hnd⟩
  · simp only [hop, ↓reduceIte] at hru
    rw [hru.1]; exact hnd

theorem recUniverses_length {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    syn.recUniverses.length =
      (if (blockDecor P b syn bev).onlyProp then (blockSig P b syn bev).nlevels
       else (blockSig P b syn bev).nlevels + 1) := by
  have hru := hlay.2.2.2.1
  by_cases hop : syn.onlyProp = true
  · have hop' : (blockDecor P b syn bev).onlyProp = true := hop
    simp only [hop, ↓reduceIte] at hru
    simp only [hop', ↓reduceIte, hru.1, blockSig]
  · have hfb : syn.onlyProp = false := Bool.eq_false_iff.mpr hop
    have hfb' : (blockDecor P b syn bev).onlyProp = false := hfb
    simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hru
    obtain ⟨u, hruEq, _, _⟩ := hru
    simp only [hfb', Bool.false_eq_true, ↓reduceIte, hruEq, List.length_cons, blockSig]

/-- Block universe instantiation inside a recursor row (`Pred.lean` recursor `ls`). -/
def recLs {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    Fin (blockSig P b syn bev).nlevels → Level syn.recUniverses.length :=
  fun j =>
    if hop : (blockDecor P b syn bev).onlyProp then
      .param ⟨j.val, by
        have hlen := recUniverses_length P b syn bev hlay
        simp only [hop, ↓reduceIte] at hlen; rw [hlen]; exact j.isLt⟩
    else
      .param ⟨j.val + 1, by
        have hlen := recUniverses_length P b syn bev hlay
        have hfb : (blockDecor P b syn bev).onlyProp = false := Bool.eq_false_iff.mpr hop
        simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hlen; rw [hlen]; exact Nat.succ_lt_succ j.isLt⟩

/-- Elimination motive universe inside a recursor row (`Pred.lean` recursor `l`). -/
def recL {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    Level syn.recUniverses.length :=
  if hop : (blockDecor P b syn bev).onlyProp then .zero
  else .param ⟨0, by
    have hlen := recUniverses_length P b syn bev hlay
    have hfb : (blockDecor P b syn bev).onlyProp = false := Bool.eq_false_iff.mpr hop
    simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hlen; omega⟩

theorem recLs_denotes {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (i : Fin syn.universes.length) :
    ULevel.Denotes syn.recUniverses (.param syn.universes[i]) (recLs P b syn bev hlay i) := by
  have hru := hlay.2.2.2.1
  dsimp only [recLs]
  by_cases hop : syn.onlyProp = true
  · have hop' : (blockDecor P b syn bev).onlyProp = true := hop
    simp only [hop, ↓reduceIte] at hru
    simp only [hop', ↓reduceDIte]
    have hlt : i.val < syn.recUniverses.length := by rw [hru.1]; exact i.isLt
    have hget : syn.universes[i] = syn.recUniverses[i.val]'hlt := by simp [hru.1]
    rw [hget]; exact .param ⟨i.val, hlt⟩
  · have hfb : syn.onlyProp = false := Bool.eq_false_iff.mpr hop
    have hfb' : (blockDecor P b syn bev).onlyProp = false := hfb
    simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hru
    obtain ⟨u, hruEq, _, _⟩ := hru
    simp only [hfb', Bool.false_eq_true, ↓reduceDIte]
    have hlt : i.val + 1 < syn.recUniverses.length := by rw [hruEq]; simp [i.isLt]
    have hget : syn.universes[i] = syn.recUniverses[i.val + 1]'hlt := by simp [hruEq]
    rw [hget]; exact .param ⟨i.val + 1, hlt⟩

theorem recL_denotes {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ULevel.Denotes syn.recUniverses syn.elim (recL P b syn bev hlay) := by
  have hru := hlay.2.2.2.1
  dsimp only [recL]
  by_cases hop : syn.onlyProp = true
  · have hop' : (blockDecor P b syn bev).onlyProp = true := hop
    simp only [hop, ↓reduceIte] at hru
    simp only [hop', ↓reduceDIte, hru.2]
    exact .zero
  · have hfb : syn.onlyProp = false := Bool.eq_false_iff.mpr hop
    have hfb' : (blockDecor P b syn bev).onlyProp = false := hfb
    simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hru
    obtain ⟨u, hruEq, _, helim⟩ := hru
    simp only [hfb', Bool.false_eq_true, ↓reduceDIte, helim]
    have hlt : 0 < syn.recUniverses.length := by rw [hruEq]; simp
    have hget : u = syn.recUniverses[0]'hlt := by simp [hruEq]
    rw [hget]; exact .param ⟨0, hlt⟩

/-- Lift `ULevel.Denotes` along any universe-parameter substitution `ls` whose images denote the
source parameters in `recUs`. -/
private theorem ulevel_denotes_instL {ps recUs : List Name}
    {ls : Param ps.length → Level recUs.length}
    (hls : ∀ a : Fin ps.length, ULevel.Denotes recUs (.param ps[a]) (ls a))
    {u : ULevel} {l : Level ps.length}
    (hd : ULevel.Denotes ps u l) :
    ULevel.Denotes recUs u l{ls} := by
  induction hd with
  | zero => exact .zero
  | @succ l' u' _ ih =>
    have hEq : (Level.succ u'){ls} = Level.succ (u'{ls}) := Level.inst_succ ls u'
    rw [hEq]; exact .succ ih
  | @max a' b' u' v' _ _ ih1 ih2 =>
    have hEq : (Level.max u' v'){ls} = Level.max (u'{ls}) (v'{ls}) :=
      Level.ext fun ν => by simp [Level.eval_inst]
    rw [hEq]; exact .max ih1 ih2
  | @imax a' b' u' v' _ _ ih1 ih2 =>
    have hEq : (Level.imax u' v'){ls} = Level.imax (u'{ls}) (v'{ls}) := Level.inst_imax ls u' v'
    rw [hEq]; exact .imax ih1 ih2
  | param i => exact hls i

theorem ulevel_denotes_instL_rec {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {u : ULevel} {l : Level syn.universes.length}
    (hd : ULevel.Denotes syn.universes u l) :
    ULevel.Denotes syn.recUniverses u l{recLs P b syn bev hlay} :=
  ulevel_denotes_instL (recLs_denotes P b syn bev hlay) hd

theorem blockLevels_denotes {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    List.Forall₂ (ULevel.Denotes syn.recUniverses)
      (syn.universes.map ULevel.param) (List.ofFn (recLs P b syn bev hlay)) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [blockSig], fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  exact recLs_denotes P b syn bev hlay ⟨i, by simpa using h1⟩

theorem recLevels_denotes :
    List.Forall₂ (ULevel.Denotes syn.recUniverses)
      (syn.recUniverses.map ULevel.param) (List.ofFn (Level.param : Fin syn.recUniverses.length → Level _)) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  have hlt : i < syn.recUniverses.length := by simpa using h1
  exact .param ⟨i, hlt⟩

/-- Lift `Reads` along any universe-parameter substitution `ls` whose images denote the source
parameters in `recUs`. -/
theorem reads_instL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps recUs : List Name} {hps : ps.Nodup} {hndRec : recUs.Nodup}
    {ls : Param ps.length → Level recUs.length}
    (hls : ∀ a : Fin ps.length, ULevel.Denotes recUs (.param ps[a]) (ls a))
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n}
    (hrd : Reads E .all ρ ps hps Ξ φ t e) :
    Reads E .all ρ recUs hndRec (localTeleInstL ls Ξ) φ t e{ls} := by
  induction hrd with
  | bound hlt => exact .bound hlt
  | free hφ => exact .free hφ
  | sort hu => exact .sort (ulevel_denotes_instL hls hu)
  | @const _ _ _ _ _ us ls_rd _ hls' hhd =>
    rw [Expr.instL_wkClosed]
    have hls'' : List.Forall₂ (ULevel.Denotes recUs) us (ls_rd.map (·{ls})) := by
      clear hhd; induction hls' with
      | nil => exact .nil
      | cons h _ ih => exact .cons (ulevel_denotes_instL hls h) ih
    exact .const hls'' (roles_head_instL ρ ls hhd)
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | pi _ _ ihd ihb => exact .pi ihd ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | natLit h =>
    rw [Expr.instL_wkClosed]
    exact .natLit (roles_litN_instL ρ ls _ h)
  | strLit h =>
    rw [Expr.instL_wkClosed]
    exact .strLit (roles_litS_instL ρ ls h)
  | @proj ι η _ _ Ξ' _ _ _ _ s_rd sSort c hi ls_rd v ps_raw fieldIdx dec
      hco hdec huniq hlt hfi _ hsty _ hgp ihs =>
    rw [canonicalProjTerm_instL]
    have hsty' := hsty.instLevel ls
    rw [← localTeleInstL_toCtx ls Ξ'] at hsty'
    have hsubEq : (s_rd.subst Ξ'.letSubst){ls} = (s_rd{ls}).subst (localTeleInstL ls Ξ').letSubst := by
      rw [Expr.instL_subst, localTeleInstL_letSubst]; rfl
    have hpsEq : (Expr.ind η sSort ls_rd (fun p => (ps_raw p).subst Ξ'.letSubst) hi.elim){ls} =
        .ind η sSort (fun q => (ls_rd q){ls})
          (fun p => ((ps_raw p){ls}).subst (localTeleInstL ls Ξ').letSubst) hi.elim := by
      change Expr.ind η sSort (fun q => (ls_rd q){ls}) (fun p => ((ps_raw p).subst Ξ'.letSubst){ls}) _ = _
      congr 1
      · funext p; rw [Expr.instL_subst, localTeleInstL_letSubst]; rfl
      · funext j; exact hi.elim j
    rw [hsubEq, hpsEq] at hsty'
    exact .proj hco hdec huniq hlt hfi ihs hsty' (fun _ => trivial) (hgp.instL ls)

/-- Lift `Reads` from `syn.universes` to `syn.recUniverses` via `recLs`. -/
theorem reads_instL_rec {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n m : Nat} {Ξ : LocalContext ζ syn.universes.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ syn.universes.length n}
    (hrd : Reads E .all ρ syn.universes bev.universes_nodup Ξ φ t e) :
    Reads E .all ρ syn.recUniverses (recUniverses_nodup P b syn hlay)
      (localTeleInstL (recLs P b syn bev hlay) Ξ) φ t e{recLs P b syn bev hlay} :=
  reads_instL (recLs_denotes P b syn bev hlay) hrd

end RecUniverses

/-! ### 2. `abstractRev` calculus on `OpenTermH` / `GenTerm` and `GenCtorOfT` reading extraction -/

section AbstractRev

variable {Hd : Type}

/-- Abstract free variable `x` into `.bound d` (tracking binder depth starting at `d`). -/
def OpenTermH.abstractAt (x : Nat) (d : Nat) (e : OpenTermH Hd) : OpenTermH Hd :=
  e.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d

theorem OpenTermH.abstractOne_eq_abstractAt (x : Nat) (e : OpenTermH Hd) :
    e.abstractOne x = e.abstractAt x 0 := rfl

/-- Abstract a list of local IDs in `bindRaw` order: head outermost (highest de Bruijn index),
last innermost (de Bruijn index `d`). -/
def OpenTermH.abstractRev : List Nat → Nat → OpenTermH Hd → OpenTermH Hd
  | [], _, e => e
  | x :: xs, d, e => (e.abstractRev xs d).abstractAt x (d + xs.length)

/-- Closed-form formula for `abstractRev` when `xs.Nodup`: each `j ∈ xs` at position `idx`
becomes `.bound (d' + (xs.length - 1 - idx))`, while `.bound i` is unchanged. -/
theorem OpenTermH.abstractRev_eq_mapVars :
    ∀ (xs : List Nat), xs.Nodup → ∀ (d : Nat) (e : OpenTermH Hd),
      e.abstractRev xs d =
        e.mapVars (fun _ i => .bound i)
          (fun d' j => match xs.idxOf? j with
            | some idx => .bound (d' + (xs.length - 1 - idx))
            | none => .free j) d
  | [], _, d, e => by
    have hmapId : ∀ (d : Nat) (e : OpenTermH Hd),
        e.mapVars (fun _ i => .bound i) (fun _ j => .free j) d = e := by
      intro d e; induction e generalizing d with
      | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
      | app f a ihf iha => simp [OpenTermH.mapVars, ihf, iha]
      | lam t b iht ihb => simp [OpenTermH.mapVars, iht, ihb]
      | pi t b iht ihb => simp [OpenTermH.mapVars, iht, ihb]
      | letE t v b iht ihv ihb => simp [OpenTermH.mapVars, iht, ihv, ihb]
      | proj o i s ihs => simp [OpenTermH.mapVars, ihs]
    simpa [OpenTermH.abstractRev, List.idxOf?] using (hmapId d e).symm
  | x :: xs, hnd, d, e => by
    rw [List.nodup_cons] at hnd
    have ih := abstractRev_eq_mapVars xs hnd.2 d e
    simp only [OpenTermH.abstractRev, ih, OpenTermH.abstractAt]
    have hcomp : ∀ (k : Nat) (e : OpenTermH Hd),
        (e.mapVars (fun _ i => .bound i)
          (fun d' j => match xs.idxOf? j with
            | some idx => .bound (d' + (xs.length - 1 - idx))
            | none => .free j) (d + k)).mapVars
          (fun _ i => .bound i)
          (fun d' j => if j = x then .bound d' else .free j) (d + xs.length + k) =
        e.mapVars (fun _ i => .bound i)
          (fun d' j => match (x :: xs).idxOf? j with
            | some idx => .bound (d' + ((x :: xs).length - 1 - idx))
            | none => .free j) (d + k) := by
      intro k e
      induction e generalizing k with
      | bound i => rfl
      | sort l => rfl
      | const hd us => rfl
      | natLit n => rfl
      | strLit s => rfl
      | free j =>
        simp only [OpenTermH.mapVars]
        by_cases hjx : j = x
        · subst hjx
          have hnot : xs.idxOf? j = none := List.idxOf?_eq_none_iff.mpr hnd.1
          have hself : (j :: xs).idxOf? j = some 0 := by simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
          simp only [hnot, hself, OpenTermH.mapVars, ↓reduceIte, List.length_cons]
          congr 1; omega
        · have hne : (x == j) = false := beq_false_of_ne (Ne.symm hjx)
          have hcons : (x :: xs).idxOf? j = (xs.idxOf? j).map (· + 1) := by
            simp [List.idxOf?, List.findIdx?_cons, hne]
          rw [hcons, List.length_cons]
          cases hidx : xs.idxOf? j with
          | none => simp [OpenTermH.mapVars, hjx]
          | some idx =>
            have hlt : idx < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
            simp only [OpenTermH.mapVars, Option.map_some]
            congr 1; omega
      | app f a ihf iha => simp [OpenTermH.mapVars, ihf k, iha k]
      | lam t b iht ihb =>
        simp only [OpenTermH.mapVars]
        have h1 := ihb (k + 1)
        simp only [← Nat.add_assoc] at h1
        exact congrArg₂ OpenTermH.lam (iht k) h1
      | pi t b iht ihb =>
        simp only [OpenTermH.mapVars]
        have h1 := ihb (k + 1)
        simp only [← Nat.add_assoc] at h1
        exact congrArg₂ OpenTermH.pi (iht k) h1
      | letE t v b iht ihv ihb =>
        simp only [OpenTermH.mapVars]
        have h1 := ihb (k + 1)
        simp only [← Nat.add_assoc] at h1
        rw [iht k, ihv k, h1]
      | proj o i s ihs => simp [OpenTermH.mapVars, ihs k]
    simpa using hcomp 0 e

theorem OpenTermH.abstractRev_append (xs : List Nat) (y : Nat) (d : Nat) (e : OpenTermH Hd) :
    e.abstractRev (xs ++ [y]) d = (e.abstractAt y d).abstractRev xs (d + 1) := by
  induction xs generalizing d with
  | nil => simp [OpenTermH.abstractRev]
  | cons x xs ih =>
    simp only [List.cons_append, OpenTermH.abstractRev, List.length_append, List.length_singleton]
    rw [ih d]
    congr 1; omega

theorem OpenTermH.abstractAt_pi (x d : Nat) (A B : OpenTermH Hd) :
    (OpenTermH.pi A B).abstractAt x d = .pi (A.abstractAt x d) (B.abstractAt x (d + 1)) := rfl

theorem OpenTermH.abstractAt_lam (x d : Nat) (A B : OpenTermH Hd) :
    (OpenTermH.lam A B).abstractAt x d = .lam (A.abstractAt x d) (B.abstractAt x (d + 1)) := rfl

theorem OpenTermH.abstractRev_pi (xs : List Nat) (d : Nat) (A B : OpenTermH Hd) :
    (OpenTermH.pi A B).abstractRev xs d = .pi (A.abstractRev xs d) (B.abstractRev xs (d + 1)) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [OpenTermH.abstractRev, ih d, OpenTermH.abstractAt_pi]
    congr 2; omega

theorem OpenTermH.abstractRev_lam (xs : List Nat) (d : Nat) (A B : OpenTermH Hd) :
    (OpenTermH.lam A B).abstractRev xs d = .lam (A.abstractRev xs d) (B.abstractRev xs (d + 1)) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [OpenTermH.abstractRev, ih d, OpenTermH.abstractAt_lam]
    congr 2; omega

theorem OpenTermH.abstractRev_bindRaw_cons (isLam : Bool) (pref : List Nat)
    (y : Nat) (A : OpenTermH Hd) (bs : List (OpenBinderH Hd)) (body : OpenTermH Hd) :
    (OpenTermH.bindRaw isLam ((y, A) :: bs) body).abstractRev pref 0 =
      if isLam then
        .lam (A.abstractRev pref 0) ((OpenTermH.bindRaw isLam bs body).abstractRev (pref ++ [y]) 0)
      else
        .pi (A.abstractRev pref 0) ((OpenTermH.bindRaw isLam bs body).abstractRev (pref ++ [y]) 0) := by
  cases isLam
  · change (OpenTermH.pi A ((OpenTermH.bindRaw false bs body).abstractAt y 0)).abstractRev pref 0 = _
    rw [OpenTermH.abstractRev_pi, ← OpenTermH.abstractRev_append]; rfl
  · change (OpenTermH.lam A ((OpenTermH.bindRaw true bs body).abstractAt y 0)).abstractRev pref 0 = _
    rw [OpenTermH.abstractRev_lam, ← OpenTermH.abstractRev_append]; rfl

theorem OpenTermH.bindRaw_append (isLam : Bool) (bs₁ bs₂ : List (OpenBinderH Hd)) (body : OpenTermH Hd) :
    OpenTermH.bindRaw isLam (bs₁ ++ bs₂) body =
      OpenTermH.bindRaw isLam bs₁ (OpenTermH.bindRaw isLam bs₂ body) := by
  induction bs₁ with
  | nil => rfl
  | cons b bs₁ ih =>
    simp only [List.cons_append, OpenTermH.bindRaw, List.foldr_cons] at ih ⊢
    rw [ih]

/-- Equality of two `bindRaw` expressions of the same binder length implies literal equality of
every `abstractRev`-closed binder domain and body. -/
theorem OpenTermH.bindRaw_eq_abstractRev (isLam : Bool) :
    ∀ {bs₁ bs₂ : List (OpenBinderH Hd)} {p₁ p₂ : List Nat} {body₁ body₂ : OpenTermH Hd},
      bs₁.length = bs₂.length →
      (OpenTermH.bindRaw isLam bs₁ body₁).abstractRev p₁ 0 =
        (OpenTermH.bindRaw isLam bs₂ body₂).abstractRev p₂ 0 →
      (∀ (k : Nat) (h1 : k < bs₁.length) (h2 : k < bs₂.length),
        (bs₁[k]'h1).2.abstractRev (p₁ ++ (bs₁.take k).map Prod.fst) 0 =
          (bs₂[k]'h2).2.abstractRev (p₂ ++ (bs₂.take k).map Prod.fst) 0) ∧
      body₁.abstractRev (p₁ ++ bs₁.map Prod.fst) 0 =
        body₂.abstractRev (p₂ ++ bs₂.map Prod.fst) 0
  | [], [], p₁, p₂, body₁, body₂, _, hEq => by
    simp only [List.append_nil, List.map_nil]
    exact ⟨fun k h1 _ => absurd h1 (Nat.not_lt_zero _), hEq⟩
  | (x₁, A₁) :: bs₁, (x₂, A₂) :: bs₂, p₁, p₂, body₁, body₂, hlen, hEq => by
    rw [OpenTermH.abstractRev_bindRaw_cons, OpenTermH.abstractRev_bindRaw_cons] at hEq
    have hdom : A₁.abstractRev p₁ 0 = A₂.abstractRev p₂ 0 := by
      cases isLam
      · simp only [Bool.false_eq_true, ↓reduceIte, OpenTermH.pi.injEq] at hEq; exact hEq.1
      · simp only [↓reduceIte, OpenTermH.lam.injEq] at hEq; exact hEq.1
    have hbody : (OpenTermH.bindRaw isLam bs₁ body₁).abstractRev (p₁ ++ [x₁]) 0 =
        (OpenTermH.bindRaw isLam bs₂ body₂).abstractRev (p₂ ++ [x₂]) 0 := by
      cases isLam
      · simp only [Bool.false_eq_true, ↓reduceIte, OpenTermH.pi.injEq] at hEq; exact hEq.2
      · simp only [↓reduceIte, OpenTermH.lam.injEq] at hEq; exact hEq.2
    have ⟨ihDom, ihBody⟩ := bindRaw_eq_abstractRev isLam (Nat.succ.inj hlen) hbody
    refine ⟨fun k h1 h2 => ?_, ?_⟩
    · cases k with
      | zero => simpa using hdom
      | succ k =>
        simpa [List.append_assoc] using ihDom k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    · simpa [List.append_assoc] using ihBody

theorem OpenTermH.abstractAt_app (x d : Nat) (f a : OpenTermH Hd) :
    (OpenTermH.app f a).abstractAt x d = .app (f.abstractAt x d) (a.abstractAt x d) := rfl

theorem OpenTermH.abstractAt_const (x d : Nat) (hd : Hd) (us : List ULevel) :
    (OpenTermH.const hd us).abstractAt x d = .const hd us := rfl

theorem OpenTermH.abstractAt_spine (x d : Nat) (e : OpenTermH Hd) :
    (e.abstractAt x d).spine = ((e.spine.1).abstractAt x d, e.spine.2.map (·.abstractAt x d)) := by
  induction e with
  | app f a ihf _ =>
    simp only [OpenTermH.abstractAt_app, OpenTermH.spine, ihf, List.map_append, List.map_singleton]
  | bound _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.spine]
  | free j =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.spine, List.map_nil]
    split <;> simp [OpenTermH.spine]

theorem OpenTermH.abstractRev_spine (xs : List Nat) (d : Nat) (e : OpenTermH Hd) :
    (e.abstractRev xs d).spine = ((e.spine.1).abstractRev xs d, e.spine.2.map (·.abstractRev xs d)) := by
  induction xs generalizing d with
  | nil => simp [OpenTermH.abstractRev]
  | cons x xs ih =>
    simp only [OpenTermH.abstractRev, OpenTermH.abstractAt_spine, ih, List.map_map]
    rfl

theorem OpenTermH.abstractAt_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (x d : Nat) (e : OpenTermH Hd₁) :
    (e.mapHead f).abstractAt x d = (e.abstractAt x d).mapHead f := by
  induction e generalizing d with
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | free j => simp only [OpenTermH.mapHead, OpenTermH.abstractAt, OpenTermH.mapVars]; split <;> rfl
  | app a b iha ihb =>
    change OpenTermH.app ((a.mapHead f).abstractAt x d) ((b.mapHead f).abstractAt x d) =
      OpenTermH.app ((a.abstractAt x d).mapHead f) ((b.abstractAt x d).mapHead f)
    rw [iha, ihb]
  | lam a b iha ihb =>
    change OpenTermH.lam ((a.mapHead f).abstractAt x d) ((b.mapHead f).abstractAt x (d + 1)) =
      OpenTermH.lam ((a.abstractAt x d).mapHead f) ((b.abstractAt x (d + 1)).mapHead f)
    rw [iha, ihb]
  | pi a b iha ihb =>
    change OpenTermH.pi ((a.mapHead f).abstractAt x d) ((b.mapHead f).abstractAt x (d + 1)) =
      OpenTermH.pi ((a.abstractAt x d).mapHead f) ((b.abstractAt x (d + 1)).mapHead f)
    rw [iha, ihb]
  | letE a b c iha ihb ihc =>
    change OpenTermH.letE ((a.mapHead f).abstractAt x d) ((b.mapHead f).abstractAt x d)
        ((c.mapHead f).abstractAt x (d + 1)) =
      OpenTermH.letE ((a.abstractAt x d).mapHead f) ((b.abstractAt x d).mapHead f)
        ((c.abstractAt x (d + 1)).mapHead f)
    rw [iha, ihb, ihc]
  | proj o i s ihs =>
    change OpenTermH.proj (f o) i ((s.mapHead f).abstractAt x d) =
      OpenTermH.proj (f o) i ((s.abstractAt x d).mapHead f)
    rw [ihs]

theorem OpenTermH.abstractRev_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (xs : List Nat) (d : Nat) (e : OpenTermH Hd₁) :
    (e.mapHead f).abstractRev xs d = (e.abstractRev xs d).mapHead f := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [OpenTermH.abstractRev, ih, OpenTermH.abstractAt_mapHead]

theorem OpenTermH.mapHead_inj {Hd₁ Hd₂ : Type} {f : Hd₁ → Hd₂} (hf : Function.Injective f) :
    ∀ {e₁ e₂ : OpenTermH Hd₁}, e₁.mapHead f = e₂.mapHead f → e₁ = e₂ := by
  intro e₁; induction e₁ with
  | bound i => intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.bound.injEq, reduceCtorEq] at h; rw [h]
  | free x => intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.free.injEq, reduceCtorEq] at h; rw [h]
  | sort l => intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.sort.injEq, reduceCtorEq] at h; rw [h]
  | const hd us =>
    intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.const.injEq, reduceCtorEq] at h
    rw [hf h.1, h.2]
  | app a b iha ihb =>
    intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.app.injEq, reduceCtorEq] at h
    rw [iha h.1, ihb h.2]
  | lam a b iha ihb =>
    intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.lam.injEq, reduceCtorEq] at h
    rw [iha h.1, ihb h.2]
  | pi a b iha ihb =>
    intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.pi.injEq, reduceCtorEq] at h
    rw [iha h.1, ihb h.2]
  | letE a b c iha ihb ihc =>
    intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.letE.injEq, reduceCtorEq] at h
    rw [iha h.1, ihb h.2.1, ihc h.2.2]
  | proj o i s ihs =>
    intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.proj.injEq, reduceCtorEq] at h
    rw [hf h.1, h.2.1, ihs h.2.2]
  | natLit k => intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.natLit.injEq, reduceCtorEq] at h; rw [h]
  | strLit s => intro e₂ h; cases e₂ <;> simp only [OpenTermH.mapHead, OpenTermH.strLit.injEq, reduceCtorEq] at h; rw [h]

theorem SessionHead.toGen_inj : Function.Injective SessionHead.toGen := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

theorem GenTerm.close_toGen (priv : Nat → Name) (t : OpenTerm) :
    GenTerm.close priv (OpenTerm.toGen t) = OpenTerm.close priv t := by
  induction t with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => rfl
  | const hd us => cases hd <;> rfl
  | proj o i s ihs =>
    cases o <;> exact congrArg (Term.proj _ i) ihs
  | app f a ihf iha =>
    change Term.app (GenTerm.close priv (OpenTerm.toGen f)) (GenTerm.close priv (OpenTerm.toGen a)) =
      Term.app (OpenTerm.close priv f) (OpenTerm.close priv a)
    rw [ihf, iha]
  | lam d b ihd ihb =>
    change Term.lam (GenTerm.close priv (OpenTerm.toGen d)) (GenTerm.close priv (OpenTerm.toGen b)) =
      Term.lam (OpenTerm.close priv d) (OpenTerm.close priv b)
    rw [ihd, ihb]
  | pi d b ihd ihb =>
    change Term.pi (GenTerm.close priv (OpenTerm.toGen d)) (GenTerm.close priv (OpenTerm.toGen b)) =
      Term.pi (OpenTerm.close priv d) (OpenTerm.close priv b)
    rw [ihd, ihb]
  | letE t v b iht ihv ihb =>
    change Term.letE (GenTerm.close priv (OpenTerm.toGen t)) (GenTerm.close priv (OpenTerm.toGen v))
        (GenTerm.close priv (OpenTerm.toGen b)) =
      Term.letE (OpenTerm.close priv t) (OpenTerm.close priv v) (OpenTerm.close priv b)
    rw [iht, ihv, ihb]

/-- `gadgetArg` commutes with `abstractAt`, hence with `abstractRev`. -/
theorem OpenTerm.gadgetArg_abstractAt (unary binary : List Name) (x d : Nat) (e : OpenTerm) :
    OpenTerm.gadgetArg unary binary (e.abstractAt x d) =
      (OpenTerm.gadgetArg unary binary e).map (·.abstractAt x d) := by
  unfold OpenTerm.gadgetArg
  rw [OpenTermH.abstractAt_spine]
  cases hsp : e.spine with
  | mk hd args =>
    cases hd with
    | const h us =>
      cases h with
      | name n =>
        cases args with
        | nil => rfl
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [OpenTermH.abstractAt_const, List.map_cons, List.map_nil]
            split <;> rfl
          | cons b rest' =>
            cases rest' with
            | nil =>
              simp only [OpenTermH.abstractAt_const, List.map_cons, List.map_nil]
              split <;> rfl
            | cons _ _ => rfl
      | priv _ => rfl
    | free j =>
      simp only [OpenTermH.abstractAt, OpenTermH.mapVars]
      by_cases hj : j = x <;> simp [hj]
    | bound _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => rfl

theorem UnannotatesT.abstractAt {unary binary : List Name} {x d : Nat} {a b : OpenTerm}
    (h : UnannotatesT unary binary a b) :
    UnannotatesT unary binary (a.abstractAt x d) (b.abstractAt x d) := by
  induction h with
  | done hnone =>
    exact .done (by rw [OpenTerm.gadgetArg_abstractAt, hnone]; rfl)
  | strip hsome _ ih =>
    exact .strip (by rw [OpenTerm.gadgetArg_abstractAt, hsome]; rfl) ih

theorem UnannotatesT.abstractRev {unary binary : List Name} {xs : List Nat} {d : Nat} {a b : OpenTerm}
    (h : UnannotatesT unary binary a b) :
    UnannotatesT unary binary (a.abstractRev xs d) (b.abstractRev xs d) := by
  induction xs generalizing d with
  | nil => exact h
  | cons x xs ih => exact (ih (d := d)).abstractAt

theorem UnannotatesT.det {unary binary : List Name} {a b₁ b₂ : OpenTerm}
    (h₁ : UnannotatesT unary binary a b₁) (h₂ : UnannotatesT unary binary a b₂) :
    b₁ = b₂ := by
  induction h₁ with
  | done hnone =>
    cases h₂ with
    | done _ => rfl
    | strip hsome _ => rw [hnone] at hsome; cases hsome
  | strip hsome _ ih =>
    cases h₂ with
    | done hnone => rw [hnone] at hsome; cases hsome
    | strip hsome' h₂' =>
      rw [hsome] at hsome'; cases hsome'
      exact ih h₂'

theorem scopedG_closedAt {xs : List Nat} : ∀ {d : Nat} {t : GenTerm}, ScopedG xs d t → t.ClosedAt d := by
  intro d t; induction t generalizing d with
  | bound _ => intro h; exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; trivial
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro h; exact ih h

theorem binderScopeG_closedAt {xs : List Nat} :
    ∀ {bs : List (OpenBinderH GenHead)}, BinderScopeG xs bs → ∀ b ∈ bs, b.2.ClosedAt 0
  | [], _, _, h => by cases h
  | (_, _) :: _, ⟨h1, h2⟩, _, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact scopedG_closedAt h1
    · exact binderScopeG_closedAt h2 _ hrest

theorem closedAt_mapHead_iff {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) :
    ∀ {d : Nat} {t : OpenTermH Hd₁}, (t.mapHead f).ClosedAt d ↔ t.ClosedAt d := by
  intro d t; induction t generalizing d with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => exact Iff.rfl
  | app _ _ ih1 ih2 => exact and_congr ih1 ih2
  | lam _ _ ih1 ih2 => exact and_congr ih1 ih2
  | pi _ _ ih1 ih2 => exact and_congr ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact and_congr ih1 (and_congr ih2 ih3)
  | proj _ _ _ ih => exact ih

/-- `(t.abstractAt x d).substOne (.free x) d = t` whenever `t.ClosedAt d`. -/
theorem OpenTermH.substOne_abstractAt_free {x : Nat} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt d →
      (t.abstractAt x d).substOne (.free x) d = t := by
  intro d t; induction t generalizing d with
  | bound i =>
    intro h; simp only [OpenTermH.ClosedAt] at h
    simp [OpenTermH.abstractAt, OpenTermH.substOne, OpenTermH.mapVars, h]
  | free y =>
    intro _; simp only [OpenTermH.abstractAt, OpenTermH.substOne, OpenTermH.mapVars]
    by_cases hyx : y = x
    · subst hyx; simp [OpenTermH.shift, OpenTermH.mapVars]
    · simp [hyx, OpenTermH.mapVars]
  | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
  | app a b ih1 ih2 =>
    intro ⟨h1, h2⟩
    change OpenTermH.app ((a.abstractAt x d).substOne (.free x) d) ((b.abstractAt x d).substOne (.free x) d) = _
    rw [ih1 h1, ih2 h2]
  | lam a b ih1 ih2 =>
    intro ⟨h1, h2⟩
    change OpenTermH.lam ((a.abstractAt x d).substOne (.free x) d) ((b.abstractAt x (d + 1)).substOne (.free x) (d + 1)) = _
    rw [ih1 h1, ih2 h2]
  | pi a b ih1 ih2 =>
    intro ⟨h1, h2⟩
    change OpenTermH.pi ((a.abstractAt x d).substOne (.free x) d) ((b.abstractAt x (d + 1)).substOne (.free x) (d + 1)) = _
    rw [ih1 h1, ih2 h2]
  | letE a b c ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩
    change OpenTermH.letE ((a.abstractAt x d).substOne (.free x) d) ((b.abstractAt x d).substOne (.free x) d)
        ((c.abstractAt x (d + 1)).substOne (.free x) (d + 1)) = _
    rw [ih1 h1, ih2 h2, ih3 h3]
  | proj o i s ih =>
    intro h; change OpenTermH.proj o i ((s.abstractAt x d).substOne (.free x) d) = _; rw [ih h]

theorem openBindersT_bindRaw (isLam : Bool) :
    ∀ (bs : List (OpenBinderH GenHead)) {body : GenTerm},
      (∀ b ∈ bs, b.2.ClosedAt 0) → body.ClosedAt 0 →
      openBindersT (OpenTermH.bindRaw isLam bs body) (OpenTermH.vars bs) = some body
  | [], _, _, _ => rfl
  | (x, A) :: bs, body, hbsCl, hbodyCl => by
    have hrestCl : (OpenTermH.bindRaw isLam bs body).ClosedAt 0 :=
      openTerm_closedAt_bindRaw (fun b hb => hbsCl b (List.mem_cons_of_mem _ hb)) hbodyCl
    have hstep : ((OpenTermH.bindRaw isLam bs body).abstractOne x).substOne (.free x) 0 =
        OpenTermH.bindRaw isLam bs body :=
      OpenTermH.substOne_abstractAt_free hrestCl
    cases isLam
    · simp only [OpenTermH.vars, List.map_cons, OpenTermH.bindRaw, List.foldr_cons,
        Bool.false_eq_true, ↓reduceIte, openBindersT]
      change openBindersT (((OpenTermH.bindRaw false bs body).abstractOne x).substOne (.free x) 0)
        (OpenTermH.vars bs) = some body
      rw [hstep]
      exact openBindersT_bindRaw false bs (fun b hb => hbsCl b (List.mem_cons_of_mem _ hb)) hbodyCl
    · simp only [OpenTermH.vars, List.map_cons, OpenTermH.bindRaw, List.foldr_cons,
        ↓reduceIte, openBindersT]
      change openBindersT (((OpenTermH.bindRaw true bs body).abstractOne x).substOne (.free x) 0)
        (OpenTermH.vars bs) = some body
      rw [hstep]
      exact openBindersT_bindRaw true bs (fun b hb => hbsCl b (List.mem_cons_of_mem _ hb)) hbodyCl

/-- `substOne (.free y) d` followed by `abstractAt y d` is the identity on a `ClosedAt (d + 1)`
term that does not mention `.free y`. -/
theorem OpenTermH.abstractAt_substOne_free {y : Nat} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt (d + 1) → t.freeIn y = false →
      (t.substOne (.free y) d).abstractAt y d = t := by
  intro d t; induction t generalizing d with
  | bound i =>
    intro hcl _
    simp only [OpenTermH.ClosedAt] at hcl
    simp only [OpenTermH.substOne, OpenTermH.abstractAt, OpenTermH.mapVars]
    by_cases hlt : i < d
    · simp [hlt, OpenTermH.mapVars]
    · have heq : i = d := by omega
      subst heq; simp [OpenTermH.shift, OpenTermH.mapVars]
  | free z =>
    intro _ hfr
    have hne : z ≠ y := by simp only [OpenTermH.freeIn, beq_eq_false_iff_ne] at hfr; exact hfr
    simp [OpenTermH.substOne, OpenTermH.abstractAt, OpenTermH.mapVars, hne]
  | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
  | app a b ih1 ih2 =>
    intro ⟨h1, h2⟩ hfr
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hfr
    change OpenTermH.app ((a.substOne (.free y) d).abstractAt y d) ((b.substOne (.free y) d).abstractAt y d) = _
    rw [ih1 h1 hfr.1, ih2 h2 hfr.2]
  | lam a b ih1 ih2 =>
    intro ⟨h1, h2⟩ hfr
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hfr
    change OpenTermH.lam ((a.substOne (.free y) d).abstractAt y d) ((b.substOne (.free y) (d + 1)).abstractAt y (d + 1)) = _
    rw [ih1 h1 hfr.1, ih2 h2 hfr.2]
  | pi a b ih1 ih2 =>
    intro ⟨h1, h2⟩ hfr
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hfr
    change OpenTermH.pi ((a.substOne (.free y) d).abstractAt y d) ((b.substOne (.free y) (d + 1)).abstractAt y (d + 1)) = _
    rw [ih1 h1 hfr.1, ih2 h2 hfr.2]
  | letE a b c ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩ hfr
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hfr
    change OpenTermH.letE ((a.substOne (.free y) d).abstractAt y d) ((b.substOne (.free y) d).abstractAt y d)
        ((c.substOne (.free y) (d + 1)).abstractAt y (d + 1)) = _
    rw [ih1 h1 hfr.1.1, ih2 h2 hfr.1.2, ih3 h3 hfr.2]
  | proj o i s ih =>
    intro hcl hfr
    change OpenTermH.proj o i ((s.substOne (.free y) d).abstractAt y d) = _
    rw [ih hcl hfr]

theorem OpenTermH.freeIn_abstractAt_self {x : Nat} :
    ∀ {d : Nat} (t : OpenTermH Hd), (t.abstractAt x d).freeIn x = false := by
  intro d t; induction t generalizing d with
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | free y =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars]
    by_cases h : y = x
    · simp [h, OpenTermH.freeIn]
    · simp [h, OpenTermH.freeIn, beq_false_of_ne h]
  | app f a ihf iha =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, ihf, iha]; rfl
  | lam t b iht ihb =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, iht, ihb]; rfl
  | pi t b iht ihb =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, iht, ihb]; rfl
  | letE t v b iht ihv ihb =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, ← OpenTermH.abstractAt, iht, ihv, ihb]; rfl
  | proj _ _ s ihs =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt]; exact ihs

theorem OpenTermH.freeIn_abstractAt_other {x y : Nat} (_hne : x ≠ y) :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.freeIn y = false → (t.abstractAt x d).freeIn y = false := by
  intro d t; induction t generalizing d with
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
  | free z =>
    intro h; simp only [OpenTermH.abstractAt, OpenTermH.mapVars]
    by_cases hzx : z = x
    · simp [hzx, OpenTermH.freeIn]
    · simpa [hzx] using h
  | app f a ihf iha =>
    intro h; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at h
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, ihf h.1, iha h.2]; rfl
  | lam t b iht ihb =>
    intro h; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at h
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, iht h.1, ihb h.2]; rfl
  | pi t b iht ihb =>
    intro h; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at h
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, iht h.1, ihb h.2]; rfl
  | letE t v b iht ihv ihb =>
    intro h; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at h
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, ← OpenTermH.abstractAt,
      iht h.1.1, ihv h.1.2, ihb h.2]; rfl
  | proj _ _ s ihs =>
    intro h
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn]
    rw [← OpenTermH.abstractAt]; exact ihs h

theorem OpenTermH.freeIn_abstractRev_false {xs : List Nat} {d : Nat} {t : OpenTermH Hd}
    (h : ∀ y, t.freeIn y = true → y ∈ xs) : ∀ y, (t.abstractRev xs d).freeIn y = false := by
  induction xs generalizing d with
  | nil =>
    intro y
    cases hfy : t.freeIn y with
    | false => exact hfy
    | true => cases h y hfy
  | cons x xs ih =>
    intro y
    simp only [OpenTermH.abstractRev]
    by_cases hyx : y = x
    · subst hyx; exact OpenTermH.freeIn_abstractAt_self _
    · apply OpenTermH.freeIn_abstractAt_other (Ne.symm hyx)
      by_cases hyIn : y ∈ xs
      · clear ih h hyx
        induction xs generalizing d with
        | nil => cases hyIn
        | cons z zs ihz =>
          simp only [OpenTermH.abstractRev]
          rcases List.mem_cons.mp hyIn with rfl | hzs
          · exact OpenTermH.freeIn_abstractAt_self _
          · by_cases hyz : y = z
            · subst hyz; exact OpenTermH.freeIn_abstractAt_self _
            · exact OpenTermH.freeIn_abstractAt_other (Ne.symm hyz) (ihz hzs)
      · have hty : t.freeIn y = false := by
          cases hfy : t.freeIn y with
          | false => rfl
          | true =>
            rcases List.mem_cons.mp (h y hfy) with rfl | hmem
            · exact absurd rfl hyx
            · exact absurd hmem hyIn
        clear ih h hyx hyIn
        induction xs generalizing d with
        | nil => exact hty
        | cons z zs ihz =>
          simp only [OpenTermH.abstractRev]
          by_cases hyz : y = z
          · subst hyz; exact OpenTermH.freeIn_abstractAt_self _
          · exact OpenTermH.freeIn_abstractAt_other (Ne.symm hyz) (ihz (d := d))

theorem OpenTermH.closedAt_abstractAt {x : Nat} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt d → (t.abstractAt x d).ClosedAt (d + 1) := by
  intro d t; induction t generalizing d with
  | bound i => intro h; exact Nat.lt_succ_of_lt h
  | free y =>
    intro _; simp only [OpenTermH.abstractAt, OpenTermH.mapVars]
    split
    · exact Nat.lt_succ_self d
    · trivial
  | sort _ | const _ _ | natLit _ | strLit _ => intro _; trivial
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro h; exact ih h

theorem OpenTermH.closedAt_abstractRev {xs : List Nat} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt d → (t.abstractRev xs d).ClosedAt (d + xs.length) := by
  induction xs with
  | nil => intro d t h; simpa [OpenTermH.abstractRev] using h
  | cons x xs ih =>
    intro d t h
    simp only [OpenTermH.abstractRev, List.length_cons]
    have h1 := ih h
    have h2 : d + (xs.length + 1) = (d + xs.length) + 1 := by omega
    rw [h2]
    exact OpenTermH.closedAt_abstractAt h1

/-- Simultaneous de Bruijn instantiation of the `vs.length` outer variables starting at depth `d`,
with `vs[0]` replacing the highest index `d + vs.length - 1` and `vs.getLast` replacing `d`. -/
def OpenTermH.substMany (vs : List (OpenTermH Hd)) (d : Nat) (t : OpenTermH Hd) : OpenTermH Hd :=
  t.mapVars
    (fun d' i =>
      if _ : i < d' then .bound i
      else if h2 : i - d' < vs.length then
        (vs[vs.length - 1 - (i - d')]'(by omega)).shift d'
      else .bound (i - vs.length))
    (fun _ x => .free x) d

theorem OpenTermH.shift_of_closedAt {n : Nat} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt d →
      t.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d = t := by
  intro d t; induction t generalizing d with
  | bound i => intro h; simp [OpenTermH.mapVars, show i < d from h]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; change OpenTermH.app _ _ = _; rw [ih1 h1, ih2 h2]
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; change OpenTermH.lam _ _ = _; rw [ih1 h1, ih2 h2]
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; change OpenTermH.pi _ _ = _; rw [ih1 h1, ih2 h2]
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; change OpenTermH.letE _ _ _ = _; rw [ih1 h1, ih2 h2, ih3 h3]
  | proj _ _ _ ih => intro h; change OpenTermH.proj _ _ _ = _; rw [ih h]

theorem OpenTermH.shift_eq_self {n : Nat} {t : OpenTermH Hd} (h : t.ClosedAt 0) :
    t.shift n = t := OpenTermH.shift_of_closedAt h

theorem OpenTermH.substMany_of_closedAt {vs : List (OpenTermH Hd)} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt d → t.substMany vs d = t := by
  intro d t; induction t generalizing d with
  | bound i => intro h; simp [OpenTermH.substMany, OpenTermH.mapVars, show i < d from h]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
  | app a b ih1 ih2 =>
    intro ⟨h1, h2⟩; change OpenTermH.app (a.substMany vs d) (b.substMany vs d) = _; rw [ih1 h1, ih2 h2]
  | lam a b ih1 ih2 =>
    intro ⟨h1, h2⟩; change OpenTermH.lam (a.substMany vs d) (b.substMany vs (d + 1)) = _; rw [ih1 h1, ih2 h2]
  | pi a b ih1 ih2 =>
    intro ⟨h1, h2⟩; change OpenTermH.pi (a.substMany vs d) (b.substMany vs (d + 1)) = _; rw [ih1 h1, ih2 h2]
  | letE a b c ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩
    change OpenTermH.letE (a.substMany vs d) (b.substMany vs d) (c.substMany vs (d + 1)) = _
    rw [ih1 h1, ih2 h2, ih3 h3]
  | proj o i s ih =>
    intro h; change OpenTermH.proj o i (s.substMany vs d) = _; rw [ih h]

theorem OpenTermH.substMany_nil (d : Nat) (t : OpenTermH Hd) : t.substMany [] d = t := by
  induction t generalizing d with
  | bound i =>
    simp only [OpenTermH.substMany, OpenTermH.mapVars, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
      Nat.sub_zero]
    split <;> rfl
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app a b ih1 ih2 => exact congrArg₂ OpenTermH.app (ih1 d) (ih2 d)
  | lam a b ih1 ih2 => exact congrArg₂ OpenTermH.lam (ih1 d) (ih2 (d + 1))
  | pi a b ih1 ih2 => exact congrArg₂ OpenTermH.pi (ih1 d) (ih2 (d + 1))
  | letE a b c ih1 ih2 ih3 =>
    change OpenTermH.letE (a.substMany [] d) (b.substMany [] d) (c.substMany [] (d + 1)) = _
    rw [ih1 d, ih2 d, ih3 (d + 1)]
  | proj _ _ _ ih => exact congrArg (OpenTermH.proj _ _) (ih d)

theorem OpenTermH.substMany_cons {v : OpenTermH Hd} (hv : v.ClosedAt 0) (vs : List (OpenTermH Hd)) :
    ∀ (d : Nat) (t : OpenTermH Hd),
      t.substMany (v :: vs) d = (t.substOne v (d + vs.length)).substMany vs d := by
  intro d t
  induction t generalizing d with
  | bound i =>
    simp only [OpenTermH.substMany, OpenTermH.substOne, OpenTermH.mapVars, List.length_cons]
    by_cases h1 : i < d
    · have h1' : i < d + vs.length := by omega
      simp [h1, h1', OpenTermH.mapVars]
    · by_cases h2 : i - d < vs.length
      · have hlt : i < d + vs.length := by omega
        have hlt2 : i - d < vs.length + 1 := by omega
        have hidx : vs.length + 1 - 1 - (i - d) = (vs.length - 1 - (i - d)) + 1 := by omega
        simp only [h1, hlt, h2, hlt2, ↓reduceDIte, ↓reduceIte, OpenTermH.mapVars]
        congr 1
        simp only [hidx, List.getElem_cons_succ]
      · by_cases h3 : i = d + vs.length
        · subst h3
          have hlt2 : d + vs.length - d < vs.length + 1 := by omega
          have hidx : vs.length + 1 - 1 - (d + vs.length - d) = 0 := by omega
          have hnotlt : ¬ d + vs.length < d + vs.length := Nat.lt_irrefl _
          simp only [h1, hlt2, hnotlt, ↓reduceDIte, ↓reduceIte]
          change ((v :: vs)[vs.length + 1 - 1 - (d + vs.length - d)]'(by simp)).shift d =
            (v.shift (d + vs.length)).substMany vs d
          simp only [hidx, List.getElem_cons_zero, OpenTermH.shift_eq_self hv]
          have hv_d : v.ClosedAt d := by
            have hmono : ∀ {a b : Nat} {e : OpenTermH Hd}, a ≤ b → e.ClosedAt a → e.ClosedAt b := by
              intro a b e hab he
              induction e generalizing a b with
              | bound _ => exact Nat.lt_of_lt_of_le he hab
              | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
              | app _ _ ih1 ih2 => exact ⟨ih1 hab he.1, ih2 hab he.2⟩
              | lam _ _ ih1 ih2 => exact ⟨ih1 hab he.1, ih2 (Nat.succ_le_succ hab) he.2⟩
              | pi _ _ ih1 ih2 => exact ⟨ih1 hab he.1, ih2 (Nat.succ_le_succ hab) he.2⟩
              | letE _ _ _ ih1 ih2 ih3 =>
                exact ⟨ih1 hab he.1, ih2 hab he.2.1, ih3 (Nat.succ_le_succ hab) he.2.2⟩
              | proj _ _ _ ih => exact ih hab he
            exact hmono (Nat.zero_le d) hv
          exact (OpenTermH.substMany_of_closedAt hv_d).symm
        · have hnotlt1 : ¬ i - d < vs.length + 1 := by omega
          have hnotlt2 : ¬ i < d + vs.length := by omega
          have hnotlt3 : ¬ i - 1 < d := by omega
          have hnotlt4 : ¬ i - 1 - d < vs.length := by omega
          simp only [h1, hnotlt1, hnotlt2, h3, hnotlt3, hnotlt4, ↓reduceDIte, ↓reduceIte,
            OpenTermH.mapVars]
          congr 1; omega
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 => exact congrArg₂ OpenTermH.app (ih1 d) (ih2 d)
  | lam _ _ ih1 ih2 =>
    have h2 := ih2 (d + 1)
    rw [show d + 1 + vs.length = d + vs.length + 1 by omega] at h2
    exact congrArg₂ OpenTermH.lam (ih1 d) h2
  | pi _ _ ih1 ih2 =>
    have h2 := ih2 (d + 1)
    rw [show d + 1 + vs.length = d + vs.length + 1 by omega] at h2
    exact congrArg₂ OpenTermH.pi (ih1 d) h2
  | letE a b c ih1 ih2 ih3 =>
    have h3 := ih3 (d + 1)
    rw [show d + 1 + vs.length = d + vs.length + 1 by omega] at h3
    change OpenTermH.letE (a.substMany (v :: vs) d) (b.substMany (v :: vs) d) (c.substMany (v :: vs) (d + 1)) =
      OpenTermH.letE ((a.substOne v (d + vs.length)).substMany vs d)
        ((b.substOne v (d + vs.length)).substMany vs d)
        ((c.substOne v (d + vs.length + 1)).substMany vs (d + 1))
    rw [ih1 d, ih2 d, h3]
  | proj _ _ _ ih => exact congrArg (OpenTermH.proj _ _) (ih d)

/-- `t` has `k` leading `λ` (if `isLam = true`) or `Π` (if `isLam = false`) binders wrapping `body`. -/
def OpenTermH.hasLeadBinders (isLam : Bool) : Nat → OpenTermH Hd → OpenTermH Hd → Prop
  | 0, t, body => t = body
  | k + 1, t, body => ∃ A B, (if isLam then t = .lam A B else t = .pi A B) ∧
      OpenTermH.hasLeadBinders isLam k B body

theorem OpenTermH.hasLeadBinders_bindRaw (isLam : Bool) :
    ∀ (bs : List (OpenBinderH Hd)) (pref : List Nat) (body : OpenTermH Hd),
      OpenTermH.hasLeadBinders isLam bs.length
        ((OpenTermH.bindRaw isLam bs body).abstractRev pref 0)
        (body.abstractRev (pref ++ bs.map Prod.fst) 0)
  | [], pref, body => by simp [OpenTermH.hasLeadBinders, OpenTermH.bindRaw]
  | (x, A) :: bs, pref, body => by
    rw [List.length_cons, OpenTermH.hasLeadBinders]
    refine ⟨A.abstractRev pref 0, (OpenTermH.bindRaw isLam bs body).abstractRev (pref ++ [x]) 0, ?_, ?_⟩
    · rw [OpenTermH.abstractRev_bindRaw_cons]
      cases isLam <;> simp
    · simpa [List.append_assoc] using hasLeadBinders_bindRaw isLam bs (pref ++ [x]) body

theorem OpenTermH.hasLeadBinders_substOne {isLam : Bool} {v : OpenTermH Hd} :
    ∀ {k d : Nat} {t body : OpenTermH Hd},
      OpenTermH.hasLeadBinders isLam k t body →
      OpenTermH.hasLeadBinders isLam k (t.substOne v d) (body.substOne v (d + k))
  | 0, d, t, body, h => by subst h; rfl
  | k + 1, d, t, body, ⟨A, B, ht, hB⟩ => by
    refine ⟨A.substOne v d, B.substOne v (d + 1), ?_, ?_⟩
    · cases isLam
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢; subst ht; rfl
      · simp only [↓reduceIte] at ht ⊢; subst ht; rfl
    · have ih := hasLeadBinders_substOne (v := v) (d := d + 1) hB
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem openPis_of_hasLeadBinders :
    ∀ {vs : List (OpenTermH Hd)} {t body : OpenTermH Hd},
      OpenTermH.hasLeadBinders false vs.length t body →
      (∀ v ∈ vs, v.ClosedAt 0) →
      OpenTermH.openPis t vs = some (body.substMany vs 0)
  | [], t, body, h, _ => by
    subst h; simp [OpenTermH.openPis, OpenTermH.substMany_nil]
  | v :: vs, t, body, ⟨A, B, ht, hB⟩, hvs => by
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    subst ht
    simp only [OpenTermH.openPis]
    have hB' := OpenTermH.hasLeadBinders_substOne (v := v) (d := 0) hB
    rw [Nat.zero_add] at hB'
    have ih := openPis_of_hasLeadBinders hB' (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
    rw [ih, OpenTermH.substMany_cons (hvs v List.mem_cons_self), Nat.zero_add]

theorem instLamsT_of_hasLeadBinders :
    ∀ {vs : List GenTerm} {t body : GenTerm},
      OpenTermH.hasLeadBinders true vs.length t body →
      (∀ v ∈ vs, v.ClosedAt 0) →
      instLamsT t vs = some (body.substMany vs 0)
  | [], t, body, h, _ => by
    subst h; simp [instLamsT, OpenTermH.substMany_nil]
  | v :: vs, t, body, ⟨A, B, ht, hB⟩, hvs => by
    simp only [↓reduceIte] at ht
    subst ht
    simp only [instLamsT]
    have hB' := OpenTermH.hasLeadBinders_substOne (v := v) (d := 0) hB
    rw [Nat.zero_add] at hB'
    have ih := instLamsT_of_hasLeadBinders hB' (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
    rw [ih, OpenTermH.substMany_cons (hvs v List.mem_cons_self), Nat.zero_add]

theorem OpenTermH.substMany_map_free {ys : List Nat} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt (d + ys.length) →
      t.substMany (ys.map OpenTermH.free) d =
        t.mapVars
          (fun d' i =>
            if h : d' ≤ i ∧ i - d' < ys.length then
              .free (ys[ys.length - 1 - (i - d')]'(by omega))
            else .bound i)
          (fun _ x => .free x) d
  | d, .bound i, hcl => by
    simp only [OpenTermH.ClosedAt] at hcl
    simp only [OpenTermH.substMany, OpenTermH.mapVars, List.length_map]
    by_cases h1 : i < d
    · have hnot : ¬ (d ≤ i ∧ i - d < ys.length) := by omega
      simp [h1, hnot]
    · have h2 : i - d < ys.length := by omega
      have hcond : d ≤ i ∧ i - d < ys.length := ⟨by omega, h2⟩
      simp [h1, h2, hcond, OpenTermH.shift, OpenTermH.mapVars]
  | _, .free _, _ | _, .sort _, _ | _, .const _ _, _ | _, .natLit _, _ | _, .strLit _, _ => rfl
  | _, .app _ _, ⟨h1, h2⟩ => congrArg₂ OpenTermH.app (substMany_map_free h1) (substMany_map_free h2)
  | d, .lam _ _, ⟨h1, h2⟩ =>
    congrArg₂ OpenTermH.lam (substMany_map_free h1)
      (substMany_map_free (d := d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2))
  | d, .pi _ _, ⟨h1, h2⟩ =>
    congrArg₂ OpenTermH.pi (substMany_map_free h1)
      (substMany_map_free (d := d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2))
  | d, .letE a b c, ⟨h1, h2, h3⟩ => by
    change OpenTermH.letE (a.substMany (ys.map OpenTermH.free) d) (b.substMany (ys.map OpenTermH.free) d)
        (c.substMany (ys.map OpenTermH.free) (d + 1)) = _
    rw [substMany_map_free h1, substMany_map_free h2,
      substMany_map_free (d := d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3)]
    rfl
  | _, .proj _ _ _, h => congrArg (OpenTermH.proj _ _) (substMany_map_free h)

theorem OpenTermH.abstractRev_openAt {ys : List Nat} (hnd : ys.Nodup) :
    ∀ {t : OpenTermH Hd}, t.ClosedAt ys.length → (∀ y, t.freeIn y = false) →
      (t.openAt ys).abstractRev ys 0 = t := by
  intro t hcl hno
  rw [OpenTermH.abstractRev_eq_mapVars ys hnd]
  have hgo : ∀ (d : Nat) (e : OpenTermH Hd), e.ClosedAt (d + ys.length) → (∀ y, e.freeIn y = false) →
      (e.mapVars
        (fun d' i =>
          if h : d' ≤ i ∧ i - d' < ys.length then
            .free (ys[ys.length - 1 - (i - d')]'(by omega))
          else .bound i)
        (fun _ x => .free x) d).mapVars
        (fun _ i => .bound i)
        (fun d' j => match ys.idxOf? j with
          | some idx => .bound (d' + (ys.length - 1 - idx))
          | none => .free j) d = e := by
    intro d e; induction e generalizing d with
    | bound i =>
      intro hcl _
      simp only [OpenTermH.ClosedAt] at hcl
      simp only [OpenTermH.mapVars]
      by_cases h1 : d ≤ i
      · have h2 : i - d < ys.length := by omega
        have hcond : d ≤ i ∧ i - d < ys.length := ⟨h1, h2⟩
        simp only [hcond]
        change (match ys.idxOf? (ys[ys.length - 1 - (i - d)]'(by omega)) with
          | some idx => OpenTermH.bound (d + (ys.length - 1 - idx))
          | none => OpenTermH.free _) = OpenTermH.bound i
        have hidx : ys.idxOf? (ys[ys.length - 1 - (i - d)]'(by omega)) =
            some (ys.length - 1 - (i - d)) :=
          List.idxOf?_eq_some_iff.mpr ⟨by omega, rfl, fun j hj hEq => by
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hfin : (⟨j, by omega⟩ : Fin ys.length) = ⟨ys.length - 1 - (i - d), by omega⟩ :=
              hinj hEq
            have : j = ys.length - 1 - (i - d) := congrArg Fin.val hfin
            omega⟩
        rw [hidx]; dsimp only; congr 1; omega
      · have hcond : ¬ (d ≤ i ∧ i - d < ys.length) := by omega
        simp [hcond, OpenTermH.mapVars]
    | free x =>
      intro _ hno
      have := hno x
      simp [OpenTermH.freeIn] at this
    | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
    | app _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩ hno
      simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
      exact congrArg₂ OpenTermH.app (ih1 d h1 (fun y => (hno y).1)) (ih2 d h2 (fun y => (hno y).2))
    | lam _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩ hno
      simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
      exact congrArg₂ OpenTermH.lam (ih1 d h1 (fun y => (hno y).1))
        (ih2 (d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2) (fun y => (hno y).2))
    | pi _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩ hno
      simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
      exact congrArg₂ OpenTermH.pi (ih1 d h1 (fun y => (hno y).1))
        (ih2 (d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2) (fun y => (hno y).2))
    | letE a b c ih1 ih2 ih3 =>
      intro ⟨h1, h2, h3⟩ hno
      simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
      simp only [OpenTermH.mapVars]
      rw [ih1 d h1 (fun y => (hno y).1.1), ih2 d h2 (fun y => (hno y).1.2),
        ih3 (d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3) (fun y => (hno y).2)]
    | proj _ _ _ ih =>
      intro h1 hno
      exact congrArg (OpenTermH.proj _ _) (ih d h1 hno)
  exact hgo 0 t (by simpa using hcl) hno

/-- Key `openPis` bridge for `GenCtorOfT`: if `openPis (bindRaw false bs body) (ys.map .free) = some rhs`,
where `bs.length = ys.length`, `ys.Nodup`, `body.ClosedAt 0`, and all free vars of `body` lie in `bs`,
then `rhs.abstractRev ys 0 = body.abstractRev (bs.map Prod.fst) 0`. -/
theorem openPis_bindRaw_abstractRev {bs : List (OpenBinderH Hd)} {ys : List Nat}
    {body rhs : OpenTermH Hd}
    (hlen : bs.length = ys.length) (hnd : ys.Nodup) (hbodyCl : body.ClosedAt 0)
    (hbodyFr : ∀ y, body.freeIn y = true → y ∈ bs.map Prod.fst)
    (hop : OpenTermH.openPis (OpenTermH.bindRaw false bs body) (ys.map (OpenTermH.free (Hd := Hd))) = some rhs) :
    rhs.abstractRev ys 0 = body.abstractRev (bs.map Prod.fst) 0 := by
  have hlead : OpenTermH.hasLeadBinders false (ys.map (OpenTermH.free (Hd := Hd))).length
      (OpenTermH.bindRaw false bs body) (body.abstractRev (bs.map Prod.fst) 0) := by
    have h1 := OpenTermH.hasLeadBinders_bindRaw false bs List.nil body
    simp only [List.nil_append, OpenTermH.abstractRev] at h1
    rw [List.length_map, ← hlen]; exact h1
  have hres := openPis_of_hasLeadBinders hlead (fun v hv => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv; trivial)
  rw [hres, Option.some.injEq] at hop
  subst hop
  have hcl : (body.abstractRev (bs.map Prod.fst) 0).ClosedAt ys.length := by
    have h1 := OpenTermH.closedAt_abstractRev (xs := bs.map Prod.fst) (d := 0) hbodyCl
    simpa [hlen] using h1
  have hno : ∀ y, (body.abstractRev (bs.map Prod.fst) 0).freeIn y = false :=
    OpenTermH.freeIn_abstractRev_false hbodyFr
  rw [OpenTermH.substMany_map_free (d := 0) (by simpa using hcl)]
  exact OpenTermH.abstractRev_openAt hnd hcl hno

/-- `Reads` on a `ClosedAt 0` open tree under `localMapT xs n` is equivalent to `Reads` on
`t.abstractRev xs 0` under `fun _ => none` (pure de Bruijn). -/
theorem reads_abstractRev_iff {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {xs : List Nat} (hxsNd : xs.Nodup) :
    ∀ {d m : Nat} {Ξ : LocalContext ζ ps.length (xs.length + d) m}
      {t : OpenTerm} {e : Expr ζ ps.length (xs.length + d)},
      t.ClosedAt d →
      (Reads E R ρ ps hnd Ξ (fun y => (localMapT xs xs.length y).map (Fin.castAdd d))
        (OpenTerm.close priv t) e ↔
      Reads E R ρ ps hnd Ξ (fun _ => none)
        (OpenTerm.close priv (t.abstractRev xs d)) e) := by
  intro d m Ξ t
  induction t generalizing d m Ξ with
  | bound i =>
    intro e hcl
    simp only [OpenTermH.ClosedAt] at hcl
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | bound hlt => exact .bound hlt)
  | free x =>
    intro e _
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars]
    cases hidx : xs.idxOf? x with
    | none =>
      simp only [OpenTerm.close]
      constructor
      · intro hr; cases hr with | free hφ => simp [localMapT, hidx] at hφ
      · intro hr; cases hr with | free hφ => cases hφ
    | some idx =>
      have hlt : idx < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
      simp only [OpenTerm.close]
      constructor
      · intro hr; cases hr with
        | free hφ =>
          simp only [localMapT, hidx, hlt, ↓reduceDIte, Option.map_some, Option.some.injEq] at hφ
          subst hφ
          have hlt' : d + (xs.length - 1 - idx) < xs.length + d := by omega
          have hEq : (⟨xs.length + d - 1 - (d + (xs.length - 1 - idx)), by omega⟩ :
              Var (xs.length + d)) = Fin.castAdd d ⟨idx, hlt⟩ := Fin.ext (by simp; omega)
          rw [← hEq]
          exact .bound hlt'
      · intro hr; cases hr with
        | bound hlt' =>
          have hEq : (⟨xs.length + d - 1 - (d + (xs.length - 1 - idx)), by omega⟩ :
              Var (xs.length + d)) = Fin.castAdd d ⟨idx, hlt⟩ := Fin.ext (by simp; omega)
          rw [hEq]
          exact .free (by simp [localMapT, hidx, hlt])
  | sort l =>
    intro e _
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | sort hu => exact .sort hu)
  | const hd us =>
    intro e _
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | const hls hhd => exact .const hls hhd)
  | natLit k =>
    intro e _
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | natLit hl => exact .natLit hl)
  | strLit s =>
    intro e _
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | strLit hl => exact .strLit hl)
  | app f a ihf iha =>
    intro e ⟨hf, ha⟩
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractRev_eq_mapVars xs hxsNd, ← OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    constructor
    · intro hr; cases hr with
      | app h1 h2 => exact .app ((ihf hf).mp h1) ((iha ha).mp h2)
    · intro hr; cases hr with
      | app h1 h2 => exact .app ((ihf hf).mpr h1) ((iha ha).mpr h2)
  | lam A B ihA ihB =>
    intro e ⟨hA, hB⟩
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractRev_eq_mapVars xs hxsNd, ← OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    have hlift : liftFree (fun y => (localMapT xs xs.length y).map (Fin.castAdd d)) =
        (fun y => (localMapT xs xs.length y).map (Fin.castAdd (d + 1))) := by
      funext y; simp only [liftFree, Option.map_map]; congr 1
    have hliftNone : liftFree (n := xs.length + d) (fun _ => none) = (fun _ => none) := by
      funext y; rfl
    constructor
    · intro hr; cases hr with
      | lam h1 h2 =>
        rw [hlift] at h2
        exact .lam ((ihA hA).mp h1) (by rw [hliftNone]; exact (ihB hB).mp h2)
    · intro hr; cases hr with
      | lam h1 h2 =>
        rw [hliftNone] at h2
        exact .lam ((ihA hA).mpr h1) (by rw [hlift]; exact (ihB hB).mpr h2)
  | pi A B ihA ihB =>
    intro e ⟨hA, hB⟩
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractRev_eq_mapVars xs hxsNd, ← OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    have hlift : liftFree (fun y => (localMapT xs xs.length y).map (Fin.castAdd d)) =
        (fun y => (localMapT xs xs.length y).map (Fin.castAdd (d + 1))) := by
      funext y; simp only [liftFree, Option.map_map]; congr 1
    have hliftNone : liftFree (n := xs.length + d) (fun _ => none) = (fun _ => none) := by
      funext y; rfl
    constructor
    · intro hr; cases hr with
      | pi h1 h2 =>
        rw [hlift] at h2
        exact .pi ((ihA hA).mp h1) (by rw [hliftNone]; exact (ihB hB).mp h2)
    · intro hr; cases hr with
      | pi h1 h2 =>
        rw [hliftNone] at h2
        exact .pi ((ihA hA).mpr h1) (by rw [hlift]; exact (ihB hB).mpr h2)
  | letE A V B ihA ihV ihB =>
    intro e ⟨hA, hV, hB⟩
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractRev_eq_mapVars xs hxsNd, ← OpenTermH.abstractRev_eq_mapVars xs hxsNd,
      ← OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    have hlift : liftFree (fun y => (localMapT xs xs.length y).map (Fin.castAdd d)) =
        (fun y => (localMapT xs xs.length y).map (Fin.castAdd (d + 1))) := by
      funext y; simp only [liftFree, Option.map_map]; congr 1
    have hliftNone : liftFree (n := xs.length + d) (fun _ => none) = (fun _ => none) := by
      funext y; rfl
    constructor
    · intro hr; cases hr with
      | letE h1 h2 h3 =>
        rw [hlift] at h3
        exact .letE ((ihA hA).mp h1) ((ihV hV).mp h2) (by rw [hliftNone]; exact (ihB hB).mp h3)
    · intro hr; cases hr with
      | letE h1 h2 h3 =>
        rw [hliftNone] at h3
        exact .letE ((ihA hA).mpr h1) ((ihV hV).mpr h2) (by rw [hlift]; exact (ihB hB).mpr h3)
  | proj o i s ihs =>
    intro e hs
    rw [OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    simp only [OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractRev_eq_mapVars xs hxsNd]
    constructor
    · intro hr; cases hr with
      | proj hco hdec huniq hlt hfi hs' hsty hst hgp =>
        exact .proj hco hdec huniq hlt hfi ((ihs hs).mp hs') hsty hst hgp
    · intro hr; cases hr with
      | proj hco hdec huniq hlt hfi hs' hsty hst hgp =>
        exact .proj hco hdec huniq hlt hfi ((ihs hs).mpr hs') hsty hst hgp

theorem reads_abstractRev_zero_iff {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {xs : List Nat} (hxsNd : xs.Nodup)
    {n m : Nat} (hlen : xs.length = n)
    {Ξ : LocalContext ζ ps.length n m} {t : OpenTerm} {e : Expr ζ ps.length n}
    (hcl : t.ClosedAt 0) :
    Reads E R ρ ps hnd Ξ (localMapT xs n) (OpenTerm.close priv t) e ↔
      Reads E R ρ ps hnd Ξ (fun _ => none) (OpenTerm.close priv (t.abstractRev xs 0)) e := by
  subst hlen
  have hcast : (fun y => (localMapT xs xs.length y).map (Fin.castAdd 0)) = localMapT xs xs.length := by
    funext y; cases localMapT xs xs.length y <;> rfl
  simpa [hcast] using reads_abstractRev_iff (E := E) (R := R) (ρ := ρ) (ps := ps) (hnd := hnd)
    (priv := priv) hxsNd (d := 0) (Ξ := Ξ) (e := e) hcl

/-! ### 2b. `GenTerm.toTerm?`, `reads_bindRaw_cons`, `reads_wk`, and `reads_substMany` -/

theorem GenTerm.toTerm?_toOpen {g : GenTerm} {t : Term} (h : GenTerm.toTerm? g = some t) :
    t.toOpen.toGen = g := by
  induction g generalizing t with
  | bound _ | free _ | sort _ | natLit _ | strLit _ =>
    cases h; rfl
  | const hd us =>
    cases hd with
    | name n => cases h; rfl
    | privFam _ | privCtor _ _ | privRec _ => cases h
  | app f a ihf iha =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨tf, htf, ta, hta, rfl⟩ := h
    change OpenTermH.app tf.toOpen.toGen ta.toOpen.toGen = OpenTermH.app f a
    rw [ihf htf, iha hta]
  | lam d b ihd ihb =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨td, htd, tb, htb, rfl⟩ := h
    change OpenTermH.lam td.toOpen.toGen tb.toOpen.toGen = OpenTermH.lam d b
    rw [ihd htd, ihb htb]
  | pi d b ihd ihb =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨td, htd, tb, htb, rfl⟩ := h
    change OpenTermH.pi td.toOpen.toGen tb.toOpen.toGen = OpenTermH.pi d b
    rw [ihd htd, ihb htb]
  | letE ty v b ihty ihv ihb =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨tty, htty, tv, htv, tb, htb, rfl⟩ := h
    change OpenTermH.letE tty.toOpen.toGen tv.toOpen.toGen tb.toOpen.toGen = OpenTermH.letE ty v b
    rw [ihty htty, ihv htv, ihb htb]
  | proj o i s ihs =>
    cases o with
    | name n =>
      simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨ts, hts, rfl⟩ := h
      change OpenTermH.proj (.name n) i ts.toOpen.toGen = OpenTermH.proj (.name n) i s
      rw [ihs hts]
    | privFam _ | privCtor _ _ | privRec _ => cases h

theorem GenTerm.toTerm?_of_toOpen (t : Term) : GenTerm.toTerm? (OpenTerm.toGen t.toOpen) = some t := by
  induction t with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app f a ihf iha =>
    change (GenTerm.toTerm? (OpenTerm.toGen f.toOpen)).bind
        (fun tf => (GenTerm.toTerm? (OpenTerm.toGen a.toOpen)).bind fun ta => some (Term.app tf ta)) = _
    rw [ihf, iha]; rfl
  | lam d b ihd ihb =>
    change (GenTerm.toTerm? (OpenTerm.toGen d.toOpen)).bind
        (fun td => (GenTerm.toTerm? (OpenTerm.toGen b.toOpen)).bind fun tb => some (Term.lam td tb)) = _
    rw [ihd, ihb]; rfl
  | pi d b ihd ihb =>
    change (GenTerm.toTerm? (OpenTerm.toGen d.toOpen)).bind
        (fun td => (GenTerm.toTerm? (OpenTerm.toGen b.toOpen)).bind fun tb => some (Term.pi td tb)) = _
    rw [ihd, ihb]; rfl
  | letE ty v b ihty ihv ihb =>
    change (GenTerm.toTerm? (OpenTerm.toGen ty.toOpen)).bind
        (fun tty => (GenTerm.toTerm? (OpenTerm.toGen v.toOpen)).bind fun tv =>
          (GenTerm.toTerm? (OpenTerm.toGen b.toOpen)).bind fun tb => some (Term.letE tty tv tb)) = _
    rw [ihty, ihv, ihb]; rfl
  | proj o i s ihs =>
    change (GenTerm.toTerm? (OpenTerm.toGen s.toOpen)).bind (fun ts => some (Term.proj o i ts)) = _
    rw [ihs]; rfl

theorem GenTerm.toTerm?_close_eq {g : GenTerm} {t : Term} (priv : Nat → Name)
    (h : GenTerm.toTerm? g = some t) : GenTerm.close priv g = t := by
  rw [← GenTerm.toTerm?_toOpen h, GenTerm.close_toGen, OpenTerm.close_toOpen]

private theorem option_isSome_bind_some {α β : Type} (o : Option α) (k : α → β) :
    (o.bind fun a => some (k a)).isSome ↔ o.isSome := by
  cases o <;> exact Iff.rfl

private theorem option_isSome_bind2 {α β γ : Type} (o₁ : Option α) (o₂ : Option β) (k : α → β → γ) :
    (o₁.bind fun a => o₂.bind fun b => some (k a b)).isSome ↔ o₁.isSome ∧ o₂.isSome := by
  cases o₁ <;> cases o₂ <;> simp

private theorem option_isSome_bind3 {α β γ δ : Type} (o₁ : Option α) (o₂ : Option β) (o₃ : Option γ)
    (k : α → β → γ → δ) :
    (o₁.bind fun a => o₂.bind fun b => o₃.bind fun c => some (k a b c)).isSome ↔
      o₁.isSome ∧ o₂.isSome ∧ o₃.isSome := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> simp

theorem GenTerm.toTerm?_abstractAt_iff {x : Nat} :
    ∀ {d : Nat} {g : GenTerm},
      (GenTerm.toTerm? (g.abstractAt x d)).isSome ↔ (GenTerm.toTerm? g).isSome := by
  intro d g; induction g generalizing d with
  | bound _ | sort _ | natLit _ | strLit _ => exact Iff.rfl
  | free y =>
    change (GenTerm.toTerm? (if y = x then (OpenTermH.bound d : GenTerm) else .free y)).isSome ↔
      (GenTerm.toTerm? (OpenTermH.free y : GenTerm)).isSome
    split <;> exact Iff.rfl
  | const hd _ => cases hd <;> exact Iff.rfl
  | app f a ihf iha =>
    change ((GenTerm.toTerm? (f.abstractAt x d)).bind fun tf =>
      (GenTerm.toTerm? (a.abstractAt x d)).bind fun ta => some (Term.app tf ta)).isSome ↔
      ((GenTerm.toTerm? f).bind fun tf => (GenTerm.toTerm? a).bind fun ta => some (Term.app tf ta)).isSome
    rw [option_isSome_bind2, option_isSome_bind2]
    exact and_congr (ihf (d := d)) (iha (d := d))
  | lam ty b iht ihb =>
    change ((GenTerm.toTerm? (ty.abstractAt x d)).bind fun td =>
      (GenTerm.toTerm? (b.abstractAt x (d + 1))).bind fun tb => some (Term.lam td tb)).isSome ↔
      ((GenTerm.toTerm? ty).bind fun td => (GenTerm.toTerm? b).bind fun tb => some (Term.lam td tb)).isSome
    rw [option_isSome_bind2, option_isSome_bind2]
    exact and_congr (iht (d := d)) (ihb (d := d + 1))
  | pi ty b iht ihb =>
    change ((GenTerm.toTerm? (ty.abstractAt x d)).bind fun td =>
      (GenTerm.toTerm? (b.abstractAt x (d + 1))).bind fun tb => some (Term.pi td tb)).isSome ↔
      ((GenTerm.toTerm? ty).bind fun td => (GenTerm.toTerm? b).bind fun tb => some (Term.pi td tb)).isSome
    rw [option_isSome_bind2, option_isSome_bind2]
    exact and_congr (iht (d := d)) (ihb (d := d + 1))
  | letE ty v b iht ihv ihb =>
    change ((GenTerm.toTerm? (ty.abstractAt x d)).bind fun td =>
      (GenTerm.toTerm? (v.abstractAt x d)).bind fun tv =>
      (GenTerm.toTerm? (b.abstractAt x (d + 1))).bind fun tb => some (Term.letE td tv tb)).isSome ↔
      ((GenTerm.toTerm? ty).bind fun td => (GenTerm.toTerm? v).bind fun tv =>
      (GenTerm.toTerm? b).bind fun tb => some (Term.letE td tv tb)).isSome
    rw [option_isSome_bind3, option_isSome_bind3]
    exact and_congr (iht (d := d)) (and_congr (ihv (d := d)) (ihb (d := d + 1)))
  | proj o i s ihs =>
    cases o with
    | name n =>
      change ((GenTerm.toTerm? (s.abstractAt x d)).bind fun ts => some (Term.proj n i ts)).isSome ↔
        ((GenTerm.toTerm? s).bind fun ts => some (Term.proj n i ts)).isSome
      rw [option_isSome_bind_some, option_isSome_bind_some]
      exact ihs (d := d)
    | privFam _ | privCtor _ _ | privRec _ => exact Iff.rfl

/-- Single-binder abstraction equivalence on `Reads`: abstracts free variable `x` (fresh wrt `φ`)
into the newest bound variable `Fin.last n` under `d` enclosing binders. -/
theorem reads_abstractAt_one_iff {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {n : Nat} {φ : Nat → Option (Var n)} {x : Nat} (hx : φ x = none) :
    ∀ {d m : Nat} {Ξ : LocalContext ζ ps.length (n + 1 + d) m}
      {t : OpenTerm} {e : Expr ζ ps.length (n + 1 + d)},
      t.ClosedAt d →
      (Reads E R ρ ps hnd Ξ
        (fun y => if y = x then some (Fin.castAdd d (Fin.last n))
          else (φ y).map (fun v => Fin.castAdd d v.castSucc))
        (OpenTerm.close priv t) e ↔
      Reads E R ρ ps hnd Ξ
        (fun y => (φ y).map (fun v => Fin.castAdd d v.castSucc))
        (OpenTerm.close priv (t.abstractAt x d)) e) := by
  intro d m Ξ t
  induction t generalizing d m Ξ with
  | bound i =>
    intro e _
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | bound hlt => exact .bound hlt)
  | free y =>
    intro e _
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, OpenTerm.close]
      constructor
      · intro hr; cases hr with
        | free hφ =>
          simp only [↓reduceIte, Option.some.injEq] at hφ
          subst hφ
          have hlt : d < n + 1 + d := by omega
          have hEq : (⟨n + 1 + d - 1 - d, by omega⟩ : Var (n + 1 + d)) =
              Fin.castAdd d (Fin.last n) := Fin.ext (by simp)
          rw [← hEq]; exact .bound hlt
      · intro hr; cases hr with
        | bound hlt =>
          have hEq : (⟨n + 1 + d - 1 - d, by omega⟩ : Var (n + 1 + d)) =
              Fin.castAdd d (Fin.last n) := Fin.ext (by simp)
          rw [hEq]; exact .free (by simp)
    · simp only [hyx, ↓reduceIte, OpenTerm.close]
      constructor
      · intro hr; cases hr with | free hφ => exact .free (by simpa [hyx] using hφ)
      · intro hr; cases hr with | free hφ => exact .free (by simpa [hyx] using hφ)
  | sort _ =>
    intro e _; simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | sort hu => exact .sort hu)
  | const _ _ =>
    intro e _; simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | const h1 h2 => exact .const h1 h2)
  | natLit _ =>
    intro e _; simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | natLit h => exact .natLit h)
  | strLit _ =>
    intro e _; simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    constructor <;> (intro hr; cases hr with | strLit h => exact .strLit h)
  | app f a ihf iha =>
    intro e ⟨hf, ha⟩
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt]
    constructor
    · intro hr; cases hr with | app h1 h2 => exact .app ((ihf hf).mp h1) ((iha ha).mp h2)
    · intro hr; cases hr with | app h1 h2 => exact .app ((ihf hf).mpr h1) ((iha ha).mpr h2)
  | lam A B ihA ihB =>
    intro e ⟨hA, hB⟩
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt]
    have hL1 : liftFree (fun y => if y = x then some (Fin.castAdd d (Fin.last n))
          else (φ y).map (fun v => Fin.castAdd d v.castSucc)) =
        (fun y => if y = x then some (Fin.castAdd (d + 1) (Fin.last n))
          else (φ y).map (fun v => Fin.castAdd (d + 1) v.castSucc)) := by
      funext y; by_cases hy : y = x
      · subst hy; simp only [liftFree, Option.map_some, ↓reduceIte]; exact congrArg some (Fin.ext (by simp))
      · simp [liftFree, hy, Option.map_map]; congr 1
    have hL2 : liftFree (fun y => (φ y).map (fun v => Fin.castAdd d v.castSucc)) =
        (fun y => (φ y).map (fun v => Fin.castAdd (d + 1) v.castSucc)) := by
      funext y; simp [liftFree, Option.map_map]; congr 1
    constructor
    · intro hr; cases hr with
      | lam h1 h2 =>
        rw [hL1] at h2
        exact .lam ((ihA hA).mp h1) (by rw [hL2]; exact (ihB hB).mp h2)
    · intro hr; cases hr with
      | lam h1 h2 =>
        rw [hL2] at h2
        exact .lam ((ihA hA).mpr h1) (by rw [hL1]; exact (ihB hB).mpr h2)
  | pi A B ihA ihB =>
    intro e ⟨hA, hB⟩
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt]
    have hL1 : liftFree (fun y => if y = x then some (Fin.castAdd d (Fin.last n))
          else (φ y).map (fun v => Fin.castAdd d v.castSucc)) =
        (fun y => if y = x then some (Fin.castAdd (d + 1) (Fin.last n))
          else (φ y).map (fun v => Fin.castAdd (d + 1) v.castSucc)) := by
      funext y; by_cases hy : y = x
      · subst hy; simp only [liftFree, Option.map_some, ↓reduceIte]; exact congrArg some (Fin.ext (by simp))
      · simp [liftFree, hy, Option.map_map]; congr 1
    have hL2 : liftFree (fun y => (φ y).map (fun v => Fin.castAdd d v.castSucc)) =
        (fun y => (φ y).map (fun v => Fin.castAdd (d + 1) v.castSucc)) := by
      funext y; simp [liftFree, Option.map_map]; congr 1
    constructor
    · intro hr; cases hr with
      | pi h1 h2 =>
        rw [hL1] at h2
        exact .pi ((ihA hA).mp h1) (by rw [hL2]; exact (ihB hB).mp h2)
    · intro hr; cases hr with
      | pi h1 h2 =>
        rw [hL2] at h2
        exact .pi ((ihA hA).mpr h1) (by rw [hL1]; exact (ihB hB).mpr h2)
  | letE A V B ihA ihV ihB =>
    intro e ⟨hA, hV, hB⟩
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractAt, ← OpenTermH.abstractAt, ← OpenTermH.abstractAt]
    have hL1 : liftFree (fun y => if y = x then some (Fin.castAdd d (Fin.last n))
          else (φ y).map (fun v => Fin.castAdd d v.castSucc)) =
        (fun y => if y = x then some (Fin.castAdd (d + 1) (Fin.last n))
          else (φ y).map (fun v => Fin.castAdd (d + 1) v.castSucc)) := by
      funext y; by_cases hy : y = x
      · subst hy; simp only [liftFree, Option.map_some, ↓reduceIte]; exact congrArg some (Fin.ext (by simp))
      · simp [liftFree, hy, Option.map_map]; congr 1
    have hL2 : liftFree (fun y => (φ y).map (fun v => Fin.castAdd d v.castSucc)) =
        (fun y => (φ y).map (fun v => Fin.castAdd (d + 1) v.castSucc)) := by
      funext y; simp [liftFree, Option.map_map]; congr 1
    constructor
    · intro hr; cases hr with
      | letE h1 h2 h3 =>
        rw [hL1] at h3
        exact .letE ((ihA hA).mp h1) ((ihV hV).mp h2) (by rw [hL2]; exact (ihB hB).mp h3)
    · intro hr; cases hr with
      | letE h1 h2 h3 =>
        rw [hL2] at h3
        exact .letE ((ihA hA).mpr h1) ((ihV hV).mpr h2) (by rw [hL1]; exact (ihB hB).mpr h3)
  | proj o i s ihs =>
    intro e hs
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTerm.close]
    rw [← OpenTermH.abstractAt]
    constructor
    · intro hr; cases hr with
      | proj hco hdec huniq hlt hfi hs' hsty hst hgp =>
        exact .proj hco hdec huniq hlt hfi ((ihs hs).mp hs') hsty hst hgp
    · intro hr; cases hr with
      | proj hco hdec huniq hlt hfi hs' hsty hst hgp =>
        exact .proj hco hdec huniq hlt hfi ((ihs hs).mpr hs') hsty hst hgp

theorem localMapT_append_singleton {xs : List Nat} {x : Nat} (hx : x ∉ xs) :
    localMapT (xs ++ [x]) (xs.length + 1) =
      fun y => if y = x then some (Fin.last xs.length) else liftFree (localMapT xs xs.length) y := by
  funext y
  by_cases hyx : y = x
  · subst hyx
    have hidx : (xs ++ [y]).idxOf? y = some xs.length := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by simp, by simp, fun j hj => ?_⟩
      intro hEq
      have hjlt : j < xs.length := hj
      rw [List.getElem_append_left hjlt] at hEq
      exact hx (hEq ▸ List.getElem_mem hjlt)
    simp [localMapT, hidx, Fin.last]
  · simp only [hyx, ↓reduceIte, liftFree]
    cases h : xs.idxOf? y with
    | none =>
      have hyNot : y ∉ xs := List.idxOf?_eq_none_iff.mp h
      have hidx : (xs ++ [x]).idxOf? y = none := by
        rw [List.idxOf?_eq_none_iff]
        intro hmem; rcases List.mem_append.mp hmem with h1 | h2
        · exact hyNot h1
        · exact hyx (List.mem_singleton.mp h2)
      simp [localMapT, h, hidx]
    | some i =>
      obtain ⟨hlt, hget, hfirst⟩ := List.idxOf?_eq_some_iff.mp h
      have hidx : (xs ++ [x]).idxOf? y = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨by simp; omega, by rw [List.getElem_append_left hlt]; exact hget, fun j hj => ?_⟩
        rw [List.getElem_append_left (by omega)]
        exact hfirst j hj
      simp [localMapT, h, hidx, hlt, show i < xs.length + 1 by omega, Fin.castSucc]

/-- Single-binder step for reading `OpenTermH.bindRaw isLam ((x, A) :: bs) body` on `GenTerm`
after `toTerm?`. -/
theorem reads_bindRaw_cons {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {isLam : Bool} {pref : List Nat} {x : Nat} (hx : x ∉ pref)
    {Γ : Ctx ζ ps.length 0 pref.length}
    {A : GenTerm} {bs : List (OpenBinderH GenHead)} {body : GenTerm}
    {tA tRest : Term} {A' : Expr ζ ps.length pref.length} {B' : Expr ζ ps.length (pref.length + 1)}
    (htA : GenTerm.toTerm? A = some tA)
    (htRest : GenTerm.toTerm? (OpenTermH.bindRaw isLam bs body) = some tRest)
    (hclRest : (OpenTermH.bindRaw isLam bs body).ClosedAt 0)
    (hrA : Reads E R ρ ps hnd (LocalContext.ofCtx Γ) (localMapT pref pref.length) tA A')
    (hrRest : Reads E R ρ ps hnd (LocalContext.ofCtx (Γ.snoc A'))
      (localMapT (pref ++ [x]) (pref.length + 1)) tRest B') :
    ∃ tFull : Term, GenTerm.toTerm? (OpenTermH.bindRaw isLam ((x, A) :: bs) body) = some tFull ∧
      Reads E R ρ ps hnd (LocalContext.ofCtx Γ) (localMapT pref pref.length) tFull
        (if isLam then .lam A' B' else .forallE A' B') := by
  have hAbsSome : (GenTerm.toTerm? ((OpenTermH.bindRaw isLam bs body).abstractOne x)).isSome :=
    (GenTerm.toTerm?_abstractAt_iff (x := x) (d := 0)).mpr (by rw [htRest]; rfl)
  obtain ⟨tAbs, htAbs⟩ := Option.isSome_iff_exists.mp hAbsSome
  have hclOpen : tRest.toOpen.ClosedAt 0 := by
    rw [← closedAt_mapHead_iff SessionHead.toGen]
    change (OpenTerm.toGen tRest.toOpen).ClosedAt 0
    rw [GenTerm.toTerm?_toOpen htRest]
    exact hclRest
  have htAbsEq : OpenTerm.close (fun _ => .anonymous) (tRest.toOpen.abstractAt x 0) = tAbs := by
    have h1 : OpenTerm.toGen (tRest.toOpen.abstractAt x 0) = (OpenTermH.bindRaw isLam bs body).abstractOne x := by
      change (tRest.toOpen.abstractAt x 0).mapHead SessionHead.toGen = _
      rw [← OpenTermH.abstractAt_mapHead]
      change (OpenTerm.toGen tRest.toOpen).abstractAt x 0 = _
      rw [GenTerm.toTerm?_toOpen htRest]; rfl
    rw [← GenTerm.close_toGen (fun _ => .anonymous), h1]
    exact GenTerm.toTerm?_close_eq _ htAbs
  have hφx : localMapT pref pref.length x = none := by
    simp [localMapT, List.idxOf?_eq_none_iff.mpr hx]
  have hrAbs : Reads E R ρ ps hnd ((LocalContext.ofCtx Γ).snocVar A')
      (liftFree (localMapT pref pref.length)) tAbs B' := by
    rw [← htAbsEq]
    have hiff := reads_abstractAt_one_iff (E := E) (R := R) (ρ := ρ) (ps := ps) (hnd := hnd)
      (priv := fun _ => .anonymous) (φ := localMapT pref pref.length) (x := x) hφx
      (d := 0) (Ξ := (LocalContext.ofCtx Γ).snocVar A') (t := tRest.toOpen) (e := B') hclOpen
    have hmap1 : (fun y => if y = x then some (Fin.castAdd 0 (Fin.last pref.length))
          else (localMapT pref pref.length y).map (fun v => Fin.castAdd 0 v.castSucc)) =
        localMapT (pref ++ [x]) (pref.length + 1) := by
      rw [localMapT_append_singleton hx]
      funext y; by_cases hy : y = x
      · subst hy; simp [Fin.castAdd]
      · simp [hy, liftFree]
    have hmap2 : (fun y => (localMapT pref pref.length y).map (fun v => Fin.castAdd 0 v.castSucc)) =
        liftFree (localMapT pref pref.length) := by
      funext y; simp [liftFree]
    rw [hmap1, hmap2] at hiff
    apply hiff.mp
    rw [OpenTerm.close_toOpen]
    exact hrRest
  cases isLam
  · refine ⟨.pi tA tAbs, ?_, .pi hrA hrAbs⟩
    change GenTerm.toTerm? (OpenTermH.pi A ((OpenTermH.bindRaw false bs body).abstractOne x)) = _
    simp [GenTerm.toTerm?, htA, htAbs]
  · refine ⟨.lam tA tAbs, ?_, .lam hrA hrAbs⟩
    change GenTerm.toTerm? (OpenTermH.lam A ((OpenTermH.bindRaw true bs body).abstractOne x)) = _
    simp [GenTerm.toTerm?, htA, htAbs]

/-- Weakening a `Reads` judgment on a `ClosedAt 0` term from `LocalTele.ofCtx Γ_base` into an
extended `LocalTele` `Ξ₂` via `LocalTeleSubst` (where `σ = fun v => .var (Fin.castAdd d v)`). -/
theorem reads_wk_closedAt {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a : Nat} {φ_base : Nat → Option (Var a)} :
    ∀ {t : Term} {depth d m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (a + d) m₁}
      {Ξ₂ : LocalContext ζ ps.length (a + depth + d) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {e : Expr ζ ps.length (a + d)} {T : Expr ζ ps.length m₁},
      t.toOpen.ClosedAt d →
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂
        (fun v : Var (a + d) => .var (Ren.liftN (Fin.castAdd depth) d v)) τ →
      Reads E .all ρ ps hnd Ξ₁
        (fun y => (φ_base y).map (Fin.castAdd d)) t e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads E .all ρ ps hnd Ξ₂
        (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v))) t
        (e.rename (Ren.liftN (Fin.castAdd depth) d)) := by
  have hRenSubst : ∀ {p q : Nat} (r : Ren p q) (x : Expr ζ ps.length p),
      x.subst (fun v => .var (r v)) = x.rename r := fun r x => by
    rw [← Expr.subst_id (e := x.rename r), Expr.rename_subst]; rfl
  have hLiftRen : ∀ (depth d : Nat),
      (Subst.lift fun v : Var (a + d) =>
        (Expr.var (Ren.liftN (Fin.castAdd depth) d v) : Expr ζ ps.length (a + depth + d))) =
      (fun v : Var (a + (d + 1)) => .var (Ren.liftN (Fin.castAdd depth) (d + 1) v)) := by
    intro depth d; funext v; cases v using Fin.lastCases with
    | last =>
      simp only [Subst.lift_last]
      exact congrArg Expr.var (Fin.ext (by simp [Ren.liftN, Ren.lift]))
    | cast v =>
      simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename.var]
      exact congrArg Expr.var (Fin.ext (by
        simp [Ren.liftN, Ren.lift, Ren.wkFrom, (Ren.liftN (Fin.castAdd depth) d v).isLt]))
  have hRenLiftCast : ∀ {p q : Nat} (r : Ren p q) (k : Nat) (v : Fin p),
      Ren.liftN r k (v.castAdd k) = (r v).castAdd k := by
    intro p q r k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      change (Ren.liftN r k).lift (v.castAdd k).castSucc = _
      rw [Ren.lift_castSucc, ih v]; rfl
  have hRenLiftNat : ∀ {p q : Nat} (r : Ren p q) (k : Nat) (j : Fin k),
      Ren.liftN r k (Fin.natAdd p j) = Fin.natAdd q j := by
    intro p q r k; induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j; cases j using Fin.lastCases with
      | last =>
        have h1 : Fin.natAdd p (Fin.last k) = Fin.last (p + k) := Fin.ext (by simp)
        have h2 : Fin.natAdd q (Fin.last k) = Fin.last (q + k) := Fin.ext (by simp)
        change (Ren.liftN r k).lift (Fin.natAdd p (Fin.last k)) = _
        rw [h1, h2, Ren.lift_last]
      | cast j =>
        have h1 : Fin.natAdd p j.castSucc = (Fin.natAdd p j).castSucc := Fin.ext (by simp)
        change (Ren.liftN r k).lift (Fin.natAdd p j.castSucc) = _
        rw [h1, Ren.lift_castSucc, ih j]; exact Fin.ext (by simp)
  intro t
  induction t with
  | bound i =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T hcl _ _ hrd _
    simp only [Term.toOpen, OpenTermH.ClosedAt] at hcl
    cases hrd with
    | bound hlt =>
      have hv : (⟨a + d - 1 - i, by omega⟩ : Var (a + d)) =
          Fin.natAdd a ⟨d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
      simp only [Expr.rename.var, hv, hRenLiftNat]
      have hv2 : Fin.natAdd (a + depth) (⟨d - 1 - i, by omega⟩ : Fin d) =
          ⟨a + depth + d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
      rw [hv2]
      exact .bound (by omega)
  | free y =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T _ _ _ hrd _
    cases hrd with
    | free hφ =>
      cases hy : φ_base y with
      | none => simp [hy] at hφ
      | some v =>
        simp only [hy, Option.map_some, Option.some.injEq] at hφ
        subst hφ
        simp only [Expr.rename.var, hRenLiftCast]
        exact .free (by simp [hy])
  | sort l =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | sort hu => exact .sort hu
  | const c us =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | const hls hhd =>
      rw [Expr.wkClosed_rename]
      exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | natLit hl =>
      rw [Expr.wkClosed_rename]
      exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | strLit hl =>
      rw [Expr.wkClosed_rename]
      exact .strLit hl
  | app f arg ihf iha =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨hfCl, haCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hfCl hΓ₁ hsub hf hfTy) (iha haCl hΓ₁ hsub ha haTy)
  | lam ty b iht ihb =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ_base y).map (Fin.castAdd d)) =
          (fun y => (φ_base y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v))) =
          (fun y => (φ_base y).map (fun v => Fin.castAdd (d + 1) (Fin.castAdd depth v))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .lam (iht htCl hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') hbCl (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbTy
  | pi ty b iht ihb =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ_base y).map (Fin.castAdd d)) =
          (fun y => (φ_base y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v))) =
          (fun y => (φ_base y).map (fun v => Fin.castAdd (d + 1) (Fin.castAdd depth v))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .pi (iht htCl hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') hbCl (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbSort
  | letE ty v b iht ihv ihb =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hvCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      rw [hLiftRen, hRenSubst, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ_base y).map (Fin.castAdd d)) =
          (fun y => (φ_base y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v))) =
          (fun y => (φ_base y).map (fun v => Fin.castAdd (d + 1) (Fin.castAdd depth v))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .letE (iht htCl hΓ₁ hsub ht htSort) (ihv hvCl hΓ₁ hsub hv hvTy) ?_
      rw [hlift2]
      exact ihb (d := d + 1) hbCl hΓ₁ hsub' hb hbSub
  | proj o i s ihs =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T hsCl hΓ₁ hsub hrd hty
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [← hRenSubst, canonicalProjTerm_subst]
      rw [canonicalProjTerm_subst] at hty
      obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
      have hsty2 := hsty.substitution hsub.ctx_wf
      have hcomm : ∀ x : Expr ζ ps.length (a + d),
          (x.subst Ξ₁.letSubst).subst τ = (x.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · x) (funext hsub.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst) hi.elim := by
        rw [Expr.subst_ind]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      have hhs := ihs hsCl hΓ₁ hsub hs hsTy
      simpa only [hRenSubst] using
        Reads.proj hco hdec huniq hlt hfi hhs hsty2 (fun _ => trivial) hgp

/-- Simultaneous substitution on `Reads` for `OpenTermH.substMany` on a `NoFree` open tree
(`auxTemplate` arguments after `instLamsT`). -/
theorem reads_substMany {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a np_c : Nat} {Γ_base : Ctx ζ ps.length 0 a} (hΓ_base : E[Γ_base] ⊢ ok)
    {φ_base : Nat → Option (Var a)}
    {rs : List GenTerm} {ts : List Term} (hrsLen : rs.length = np_c)
    (hrsTerm : List.Forall₂ (fun g t => GenTerm.toTerm? g = some t ∧ g.ClosedAt 0) rs ts)
    {δ : Subst ζ ps.length np_c a}
    (hrsRd : ∀ q : Fin np_c,
      Reads E .all ρ ps hnd (LocalContext.ofCtx Γ_base) φ_base
        (ts[q.val]'(by rw [← hrsTerm.length_eq, hrsLen]; exact q.isLt)) (δ q))
    (hrsTy : ∀ q : Fin np_c, ∃ Tq : Expr ζ ps.length a, E[Γ_base] ⊢ δ q : Tq) :
    ∀ {g : GenTerm} {t₀ : Term} {depth m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (np_c + depth) m₁}
      {Ξ₂ : LocalContext ζ ps.length (a + depth) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {τ_base : Subst ζ ps.length a m₂}
      {e : Expr ζ ps.length (np_c + depth)} {T : Expr ζ ps.length m₁},
      GenTerm.toTerm? g = some t₀ →
      (∀ y, g.freeIn y = false) →
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂ (δ.liftN depth) τ →
      LocalTeleSubst E (LocalContext.ofCtx Γ_base) Ξ₂ (fun v => .var (Fin.castAdd depth v)) τ_base →
      Reads E .all ρ ps hnd Ξ₁ (fun _ => none) t₀ e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      ∃ t' : Term, GenTerm.toTerm? (g.substMany rs depth) = some t' ∧
        Reads E .all ρ ps hnd Ξ₂ (fun y => (φ_base y).map (Fin.castAdd depth)) t'
          (e.subst (δ.liftN depth)) := by
  have htsLen : ts.length = np_c := hrsTerm.length_eq.symm.trans hrsLen
  have hget : ∀ q : Fin np_c,
      GenTerm.toTerm? (rs[q.val]'(by omega)) = some (ts[q.val]'(by omega)) ∧
      (rs[q.val]'(by omega)).ClosedAt 0 := fun q =>
    (List.forall₂_iff_get.mp hrsTerm).2 q.val (by omega) (by omega)
  intro g
  induction g with
  | bound i =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ _ _ _ hbase hrd _
    cases ht₀; cases hrd with
    | bound hlt =>
      simp only [OpenTermH.substMany, OpenTermH.mapVars]
      by_cases h1 : i < depth
      · simp only [h1, ↓reduceDIte, GenTerm.toTerm?, Option.some.injEq]
        refine ⟨.bound i, rfl, ?_⟩
        have hv1 : (⟨np_c + depth - 1 - i, by omega⟩ : Var (np_c + depth)) =
            Fin.natAdd np_c ⟨depth - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        change Reads _ _ _ _ _ _ _ _ ((δ.liftN depth) ⟨np_c + depth - 1 - i, by omega⟩)
        rw [hv1, Subst.liftN_var]
        have hv2 : Fin.natAdd a (⟨depth - 1 - i, by omega⟩ : Fin depth) =
            ⟨a + depth - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        rw [hv2]; exact .bound (by omega)
      · have h2 : i - depth < rs.length := by omega
        simp only [h1, h2, ↓reduceDIte]
        let q : Fin np_c := ⟨rs.length - 1 - (i - depth), by omega⟩
        have hqEq : rs.length - 1 - (i - depth) = q.val := rfl
        have ⟨htq, hclq⟩ := hget q
        rw [OpenTermH.shift_eq_self hclq]
        refine ⟨ts[q.val]'(by omega), htq, ?_⟩
        have hv1 : (⟨np_c + depth - 1 - i, by omega⟩ : Var (np_c + depth)) =
            Fin.castAdd depth q := Fin.ext (by simp [q, hrsLen]; omega)
        change Reads _ _ _ _ _ _ _ _ ((δ.liftN depth) ⟨np_c + depth - 1 - i, by omega⟩)
        rw [hv1, Subst.liftN_castAdd, Expr.wkN_eq_rename]
        have hrenEq : Ren.wkN (n := a) depth = Ren.liftN (Fin.castAdd depth) 0 := by
          funext v; exact Fin.ext (by simp [Ren.wkN, Ren.liftN])
        rw [hrenEq]
        have hclT : (ts[q.val]'(by omega)).toOpen.ClosedAt 0 := by
          rw [← closedAt_mapHead_iff SessionHead.toGen]
          change (OpenTerm.toGen (ts[q.val]'(by omega)).toOpen).ClosedAt 0
          rw [GenTerm.toTerm?_toOpen htq]
          exact hclq
        obtain ⟨Tq, hTq⟩ := hrsTy q
        have hcast0 : (fun y => (φ_base y).map (Fin.castAdd 0)) = φ_base := by
          funext y; cases φ_base y <;> rfl
        have hbase' : LocalTeleSubst E (LocalContext.ofCtx Γ_base) Ξ₂
            (fun v : Var (a + 0) => .var (Ren.liftN (Fin.castAdd depth) 0 v)) τ_base := by
          simpa [Ren.liftN] using hbase
        have hres := reads_wk_closedAt hE (a := a) (φ_base := φ_base)
          (depth := depth) (d := 0) (Ξ₁ := LocalContext.ofCtx Γ_base) (Ξ₂ := Ξ₂) (τ := τ_base)
          hclT (by rw [localTele_ofCtx_toCtx]; exact hΓ_base) hbase'
          (by rw [hcast0]; exact hrsRd q)
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hTq)
        have hφEq : (fun y => (φ_base y).map (fun v => Fin.castAdd 0 (Fin.castAdd depth v))) =
            (fun y => (φ_base y).map (Fin.castAdd depth)) := by
          funext y; cases φ_base y <;> rfl
        simpa [hφEq] using hres
  | free y =>
    intro _ _ _ _ _ _ _ _ _ _ _ hno _ _ _ _ _
    have := hno y; simp [OpenTermH.freeIn] at this
  | sort l =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases ht₀; cases hrd with | sort hu => exact ⟨.sort l, rfl, .sort hu⟩
  | const hd us =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases hd with
    | name n =>
      cases ht₀; cases hrd with
      | const hls hhd =>
        exact ⟨.const n us, rfl, by rw [Expr.wkClosed_subst]; exact .const hls hhd⟩
    | privFam _ | privCtor _ _ | privRec _ => cases ht₀
  | natLit k =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases ht₀; cases hrd with
    | natLit hl => exact ⟨.natLit k, rfl, by rw [Expr.wkClosed_subst]; exact .natLit hl⟩
  | strLit s =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases ht₀; cases hrd with
    | strLit hl => exact ⟨.strLit s, rfl, by rw [Expr.wkClosed_subst]; exact .strLit hl⟩
  | app f arg ihf iha =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨tf, htf, ta, hta, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      obtain ⟨tf', htf', hrf'⟩ := ihf htf (fun y => (hno y).1) hΓ₁ hsub hbase hf hfTy
      obtain ⟨ta', hta', hra'⟩ := iha hta (fun y => (hno y).2) hΓ₁ hsub hbase ha haTy
      exact ⟨.app tf' ta', by
        change (GenTerm.toTerm? (f.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (arg.substMany rs depth)).bind fun y => some (Term.app x y)) = _
        rw [htf', hta']; rfl,
        .app hrf' hra'⟩
  | lam ty b iht ihb =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨td, htd, tb, htb, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, htSort2⟩
      have hbase' := hbase.wkRight (t'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftNone : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftBase : liftFree (fun y => (φ_base y).map (Fin.castAdd depth)) =
          (fun y => (φ_base y).map (Fin.castAdd (depth + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hliftNone] at hb
      obtain ⟨td', htd', hrd'⟩ := iht htd (fun y => (hno y).1) hΓ₁ hsub hbase ht htSort
      obtain ⟨tb', htb', hrb'⟩ := ihb (depth := depth + 1) (Ξ₁ := Ξ₁.snocVar t') htb
        (fun y => (hno y).2) (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hbase' hb hbTy
      refine ⟨.lam td' tb', by
        change (GenTerm.toTerm? (ty.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (b.substMany rs (depth + 1))).bind fun y => some (Term.lam x y)) = _
        rw [htd', htb']; rfl,
        .lam hrd' (by rw [hliftBase]; exact hrb')⟩
  | pi ty b iht ihb =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨td, htd, tb, htb, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, htSort2⟩
      have hbase' := hbase.wkRight (t'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftNone : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftBase : liftFree (fun y => (φ_base y).map (Fin.castAdd depth)) =
          (fun y => (φ_base y).map (Fin.castAdd (depth + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hliftNone] at hb
      obtain ⟨td', htd', hrd'⟩ := iht htd (fun y => (hno y).1) hΓ₁ hsub hbase ht htSort
      obtain ⟨tb', htb', hrb'⟩ := ihb (depth := depth + 1) (Ξ₁ := Ξ₁.snocVar t') htb
        (fun y => (hno y).2) (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hbase' hb hbSort
      refine ⟨.pi td' tb', by
        change (GenTerm.toTerm? (ty.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (b.substMany rs (depth + 1))).bind fun y => some (Term.pi x y)) = _
        rw [htd', htb']; rfl,
        .pi hrd' (by rw [hliftBase]; exact hrb')⟩
  | letE ty v b iht ihv ihb =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨td, htd, tv, htv, tb, htb, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      have hbase' := hbase.snocLetRight (t'.subst (δ.liftN depth)) (v'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftNone : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftBase : liftFree (fun y => (φ_base y).map (Fin.castAdd depth)) =
          (fun y => (φ_base y).map (Fin.castAdd (depth + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hliftNone] at hb
      obtain ⟨td', htd', hrd'⟩ := iht htd (fun y => (hno y).1.1) hΓ₁ hsub hbase ht htSort
      obtain ⟨tv', htv', hrv'⟩ := ihv htv (fun y => (hno y).1.2) hΓ₁ hsub hbase hv hvTy
      obtain ⟨tb', htb', hrb'⟩ := ihb (depth := depth + 1) htb (fun y => (hno y).2) hΓ₁ hsub' hbase' hb hbSub
      refine ⟨.letE td' tv' tb', by
        change (GenTerm.toTerm? (ty.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (v.substMany rs depth)).bind fun y =>
          (GenTerm.toTerm? (b.substMany rs (depth + 1))).bind fun z => some (Term.letE x y z)) = _
        rw [htd', htv', htb']; rfl,
        .letE hrd' hrv' (by rw [hliftBase]; exact hrb')⟩
  | proj o i s ihs =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    cases o with
    | name n =>
      simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
      obtain ⟨ts', hts', rfl⟩ := ht₀
      cases hrd with
      | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
        rw [canonicalProjTerm_subst] at hty ⊢
        obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
        have hsty2 := hsty.substitution hsub.ctx_wf
        have hcomm : ∀ x : Expr ζ ps.length (np_c + depth),
            (x.subst Ξ₁.letSubst).subst τ = (x.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
          intro x
          rw [Expr.subst_subst, Expr.subst_subst]
          exact congrArg (Expr.subst · x) (funext hsub.comm)
        rw [hcomm s'] at hsty2
        have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
            .ind η sSort ls (fun p => ((ps_raw p).subst (δ.liftN depth)).subst Ξ₂.letSubst) hi.elim := by
          rw [Expr.subst_ind]
          congr 1
          · funext p; exact hcomm (ps_raw p)
          · funext j; exact hi.elim j
        rw [hpsEq] at hsty2
        obtain ⟨ts'', hts'', hrs''⟩ := ihs hts' hno hΓ₁ hsub hbase hs hsTy
        exact ⟨.proj n i ts'', by
          change (GenTerm.toTerm? (s.substMany rs depth)).bind (fun x => some (Term.proj n i x)) = _
          rw [hts'']; rfl,
          .proj hco hdec huniq hlt hfi hrs'' hsty2 (fun _ => trivial) hgp⟩
    | privFam _ | privCtor _ _ | privRec _ => cases ht₀

end AbstractRev

/-! ### 3a. `PrivLevelsOk` and `GenCtorOfT` reading extraction -/

section GenCtorExtract

/-- Every `.const (.priv _) us` in an `OpenTerm` carries `us = blockLs`, and no `.proj (.priv _)` occurs. -/
def privLevelsOk (blockLs : List ULevel) : OpenTerm → Prop
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => True
  | .const (.name _) _ => True
  | .const (.priv _) us => us = blockLs
  | .app f a => privLevelsOk blockLs f ∧ privLevelsOk blockLs a
  | .lam d b | .pi d b => privLevelsOk blockLs d ∧ privLevelsOk blockLs b
  | .letE t v b => privLevelsOk blockLs t ∧ privLevelsOk blockLs v ∧ privLevelsOk blockLs b
  | .proj (.name _) _ s => privLevelsOk blockLs s
  | .proj (.priv _) _ _ => False

/-- No `.priv _` constant or projection occurs in `d`. -/
def dexprNoPriv : DExpr SessionHead → Prop
  | .bound _ | .sort _ | .natLit _ | .strLit _ => True
  | .const (.name _) _ => True
  | .const (.priv _) _ => False
  | .app f a => dexprNoPriv f ∧ dexprNoPriv a
  | .lam d b | .pi d b => dexprNoPriv d ∧ dexprNoPriv b
  | .letE t v b => dexprNoPriv t ∧ dexprNoPriv v ∧ dexprNoPriv b
  | .proj (.name _) _ s => dexprNoPriv s
  | .proj (.priv _) _ _ => False

/-- Every `.const (.priv _) us` in `d` carries `us = rawLs`, and no `.proj (.priv _)` occurs. -/
def dexprPrivLevelsOk (rawLs : List RawUniv) : DExpr SessionHead → Prop
  | .bound _ | .sort _ | .natLit _ | .strLit _ => True
  | .const (.name _) _ => True
  | .const (.priv _) us => us = rawLs
  | .app f a => dexprPrivLevelsOk rawLs f ∧ dexprPrivLevelsOk rawLs a
  | .lam d b | .pi d b => dexprPrivLevelsOk rawLs d ∧ dexprPrivLevelsOk rawLs b
  | .letE t v b => dexprPrivLevelsOk rawLs t ∧ dexprPrivLevelsOk rawLs v ∧ dexprPrivLevelsOk rawLs b
  | .proj (.name _) _ s => dexprPrivLevelsOk rawLs s
  | .proj (.priv _) _ _ => False

theorem dexprNoPriv_privLevelsOk {rawLs : List RawUniv} :
    ∀ {d : DExpr SessionHead}, dexprNoPriv d → dexprPrivLevelsOk rawLs d := by
  intro d; induction d with
  | bound _ | sort _ | natLit _ | strLit _ => intro _; trivial
  | const hd _ => cases hd with | name _ => intro _; trivial | priv _ => intro h; exact False.elim h
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj o _ _ ih => cases o <;> (intro h; first | exact ih h | exact False.elim h)

theorem dexpr_noPriv_of_toClosedDExpr_term :
    ∀ {t : Term} {d : DExpr SessionHead}, OpenTerm.toClosedDExpr t.toOpen = some d → dexprNoPriv d := by
  intro t; induction t with
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ h; cases h; trivial
  | free _ => intro _ h; cases h
  | app _ _ ih1 ih2 =>
    intro d h
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 =>
    intro d h
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 =>
    intro d h
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    intro d h
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := h
    exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih =>
    intro d h
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨w, h1, rfl⟩ := h
    exact ih (d := w) h1

theorem dexpr_noPriv_peelPis :
    ∀ {k : Nat} {d d' : DExpr SessionHead}, DExpr.peelPis k d = some d' → dexprNoPriv d → dexprNoPriv d' := by
  intro k; induction k with
  | zero => intro _ _ h hd; cases h; exact hd
  | succ k ih =>
    intro d d' h hd
    cases d with
    | pi _ b => exact ih h hd.2
    | _ => cases h

theorem dexpr_noPriv_copyLevels {ps : List Name} {us : List RawUniv} :
    ∀ {d d' : DExpr SessionHead}, DExpr.copyLevels ps us d = some d' → dexprNoPriv d → dexprNoPriv d' := by
  intro d; induction d with
  | bound _ | natLit _ | strLit _ => intro _ h _; cases h; trivial
  | sort _ =>
    intro _ h _
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; trivial
  | const hd _ =>
    intro _ h hdP; cases hd with
    | name _ =>
      simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; trivial
    | priv _ => exact False.elim hdP
  | app _ _ ih1 ih2 =>
    intro _ h ⟨h1, h2⟩
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2⟩
  | lam _ _ ih1 ih2 =>
    intro _ h ⟨h1, h2⟩
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2⟩
  | pi _ _ ih1 ih2 =>
    intro _ h ⟨h1, h2⟩
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    intro _ h ⟨h1, h2, h3⟩
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', _, h3', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2, ih3 h3' h3⟩
  | proj o _ _ ih =>
    intro _ h hs; cases o with
    | name _ =>
      simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
      obtain ⟨w, hs', rfl⟩ := h
      exact ih (d' := w) hs' hs
    | priv _ => exact False.elim hs

theorem dexpr_noPriv_lift {k : Nat} :
    ∀ {c : Nat} {d : DExpr SessionHead}, dexprNoPriv d → dexprNoPriv (DExpr.lift k c d) := by
  intro c d; induction d generalizing c with
  | bound _ | sort _ | natLit _ | strLit _ => intro _; trivial
  | const hd _ => cases hd <;> (intro h; exact h)
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj o _ _ ih => cases o <;> (intro h; first | exact False.elim h | exact ih h)

theorem dexpr_noPriv_instTerms {args : List (DExpr SessionHead)}
    (hargs : ∀ a ∈ args, dexprNoPriv a) :
    ∀ {c : Nat} {d : DExpr SessionHead}, dexprNoPriv d → dexprNoPriv (DExpr.instTerms args c d) := by
  intro c d; induction d generalizing c with
  | bound i =>
    intro _
    simp only [DExpr.instTerms]
    split
    · trivial
    · split
      · exact dexpr_noPriv_lift (hargs _ (List.getElem_mem _))
      · trivial
  | sort _ | natLit _ | strLit _ => intro _; trivial
  | const hd _ => cases hd <;> (intro h; exact h)
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj o _ _ ih => cases o <;> (intro h; first | exact False.elim h | exact ih h)

theorem dexpr_noPriv_abstractParam {np cb : Nat} :
    ∀ {c : Nat} {d d' : DExpr SessionHead},
      DExpr.abstractParam np cb c d = some d' → dexprNoPriv d → dexprNoPriv d' := by
  intro c d; induction d generalizing c with
  | bound i =>
    intro d' h _
    simp only [DExpr.abstractParam] at h
    by_cases h1 : i < c
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; trivial
    · by_cases h2 : i < c + cb
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at h
      · by_cases h3 : i < c + cb + np
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h; subst h; trivial
        · simp only [h1, h2, h3, ↓reduceIte, reduceCtorEq] at h
  | sort _ | natLit _ | strLit _ => intro d' h _; cases h; trivial
  | const hd _ =>
    intro d' h hdP; cases hd
    · cases h; trivial
    · exact False.elim hdP
  | app _ _ ih1 ih2 =>
    intro d' h ⟨h1, h2⟩
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2⟩
  | lam _ _ ih1 ih2 =>
    intro d' h ⟨h1, h2⟩
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2⟩
  | pi _ _ ih1 ih2 =>
    intro d' h ⟨h1, h2⟩
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    intro d' h ⟨h1, h2, h3⟩
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1', _, h2', _, h3', rfl⟩ := h
    exact ⟨ih1 h1' h1, ih2 h2' h2, ih3 h3' h3⟩
  | proj o _ _ ih =>
    intro d' h hs; cases o
    · simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨w, hs', rfl⟩ := h
      exact ih (d' := w) hs' hs
    · exact False.elim hs

theorem dexpr_noPriv_spine :
    ∀ {d : DExpr SessionHead}, dexprNoPriv d → dexprNoPriv d.spine.1 ∧ ∀ a ∈ d.spine.2, dexprNoPriv a
  | .app f a, ⟨hf, ha⟩ => by
    have ⟨h1, h2⟩ := dexpr_noPriv_spine hf
    refine ⟨h1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h | h
    · exact h2 x h
    · rw [List.mem_singleton.mp h]; exact ha
  | .bound _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h | .natLit _, h | .strLit _, h => ⟨h, fun _ hx => nomatch hx⟩

theorem dexpr_privLevelsOk_foldl_app {rawLs : List RawUniv} :
    ∀ {f : DExpr SessionHead} {xs : List (DExpr SessionHead)},
      dexprPrivLevelsOk rawLs f → (∀ x ∈ xs, dexprPrivLevelsOk rawLs x) →
      dexprPrivLevelsOk rawLs (xs.foldl DExpr.app f)
  | _, [], hf, _ => hf
  | f, x :: xs, hf, hxs =>
    dexpr_privLevelsOk_foldl_app (f := .app f x) (xs := xs) ⟨hf, hxs x List.mem_cons_self⟩
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem replaceBodyAt_privLevelsOk
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {litSupport : Bool → SessionHead → Prop}
    {np : Nat} {lsB : List RawUniv}
    (hcont : ∀ hd ci, containers hd = some ci →
      ∀ j : Fin ci.siblingCtors.length, ∀ ct ∈ ci.siblingCtors[j], dexprNoPriv ct)
    {cb : Nat} {e e' : DExpr SessionHead} {σ τ : Leap.SessionTheory.RunState SessionHead Name}
    (h : Leap.SessionTheory.ReplaceBodyAt containers primary SessionHead.priv litSupport np lsB cb e σ e' τ)
    (he : dexprNoPriv e) (hσq : ∀ item ∈ σ.2, ∀ ct ∈ item, dexprNoPriv ct) :
    dexprPrivLevelsOk lsB e' ∧ (∀ item ∈ τ.2, ∀ ct ∈ item, dexprNoPriv ct) := by
  induction h with
  | @existing cb e hd ls args ci absDs σ hhit _ a _ =>
    have hsp : e.spine = (.const hd ls, args) := hhit.1
    have hargs : ∀ x ∈ args, dexprNoPriv x := by
      have := (dexpr_noPriv_spine he).2; rwa [hsp] at this
    refine ⟨?_, hσq⟩
    unfold Leap.SessionTheory.privApp
    apply dexpr_privLevelsOk_foldl_app (show dexprPrivLevelsOk lsB (DExpr.const (.priv a.val) lsB) from rfl)
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h1; trivial
    · exact dexprNoPriv_privLevelsOk (hargs x (List.mem_of_mem_drop h2))
  | @allocate cb e hd ls args ci absDs σ entries hhit habs _ hsib _ =>
    have hsp : e.spine = (.const hd ls, args) := hhit.1
    have hargs : ∀ x ∈ args, dexprNoPriv x := by
      have := (dexpr_noPriv_spine he).2; rwa [hsp] at this
    have habsNoPriv : ∀ a ∈ absDs, dexprNoPriv a := by
      have ⟨hlen, hget⟩ := list_mapM_getElem habs
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have h1 := hget i (by omega) hi
      exact dexpr_noPriv_abstractParam h1 (hargs _ (List.mem_of_mem_take (List.getElem_mem _)))
    refine ⟨?_, ?_⟩
    · unfold Leap.SessionTheory.privApp
      apply dexpr_privLevelsOk_foldl_app (show dexprPrivLevelsOk lsB (DExpr.const (.priv _) lsB) from rfl)
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h1; trivial
      · exact dexprNoPriv_privLevelsOk (hargs x (List.mem_of_mem_drop h2))
    · intro item hitem ct hct
      rcases List.mem_append.mp hitem with h1 | h2
      · exact hσq item h1 ct hct
      · obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp h2
        obtain ⟨hso, hsc, hne, hspec⟩ := hsib
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hent
        have hctF := (hspec ⟨j, by omega⟩).2
        dsimp only at hctF
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hct
        have hlen := hctF.length_eq
        have ⟨peeled, copied, hpeel, hcopy, hEq⟩ :=
          (List.forall₂_iff_get.mp hctF).2 i (by omega) hi
        simp only [List.get_eq_getElem] at hpeel hEq
        have hsrcNoPriv : dexprNoPriv ((ci.siblingCtors[j]'(by omega))[i]'(by omega)) :=
          hcont hd ci hhit.2.1 ⟨j, by omega⟩ _ (List.getElem_mem _)
        rw [hEq]
        exact dexpr_noPriv_instTerms habsNoPriv
          (dexpr_noPriv_copyLevels hcopy (dexpr_noPriv_peelPis hpeel hsrcNoPriv))
  | app _ _ _ ih1 ih2 =>
    have ⟨hf, hσ1⟩ := ih1 he.1 hσq
    have ⟨ha, hσ2⟩ := ih2 he.2 hσ1
    exact ⟨⟨hf, ha⟩, hσ2⟩
  | pi _ _ ih1 ih2 =>
    have ⟨hA, hσ1⟩ := ih1 he.1 hσq
    have ⟨hB, hσ2⟩ := ih2 he.2 hσ1
    exact ⟨⟨hA, hB⟩, hσ2⟩
  | lam _ _ ih1 ih2 =>
    have ⟨hA, hσ1⟩ := ih1 he.1 hσq
    have ⟨hB, hσ2⟩ := ih2 he.2 hσ1
    exact ⟨⟨hA, hB⟩, hσ2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    have ⟨hA, hσ1⟩ := ih1 he.1 hσq
    have ⟨hv, hσ2⟩ := ih2 he.2.1 hσ1
    have ⟨hB, hσ3⟩ := ih3 he.2.2 hσ2
    exact ⟨⟨hA, hv, hB⟩, hσ3⟩
  | @proj cb n i x x' σ τ _ ih =>
    cases n with
    | name _ => exact ih he hσq
    | priv _ => exact False.elim he
  | leaf _ => exact ⟨dexprNoPriv_privLevelsOk he, hσq⟩

theorem replaceCtorsAt_privLevelsOk
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {litSupport : Bool → SessionHead → Prop}
    {np : Nat} {lsB : List RawUniv}
    (hcont : ∀ hd ci, containers hd = some ci →
      ∀ j : Fin ci.siblingCtors.length, ∀ ct ∈ ci.siblingCtors[j], dexprNoPriv ct)
    {cs cs' : List (DExpr SessionHead)} {σ τ : Leap.SessionTheory.RunState SessionHead Name}
    (h : Leap.SessionTheory.ReplaceCtorsAt containers primary SessionHead.priv litSupport np lsB cs σ cs' τ)
    (hcs : ∀ c ∈ cs, dexprNoPriv c) (hσq : ∀ item ∈ σ.2, ∀ ct ∈ item, dexprNoPriv ct) :
    (∀ c ∈ cs', dexprPrivLevelsOk lsB c) ∧ (∀ item ∈ τ.2, ∀ ct ∈ item, dexprNoPriv ct) := by
  induction h with
  | nil => exact ⟨(fun _ hc => nomatch hc), hσq⟩
  | cons h1 _ ih =>
    have ⟨hc', hσ1⟩ := replaceBodyAt_privLevelsOk hcont h1 (hcs _ List.mem_cons_self) hσq
    have ⟨hcs', hσ2⟩ := ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) hσ1
    exact ⟨fun c hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hc'; exact hcs' c hr, hσ2⟩

theorem replaceQueueAt_privLevelsOk
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {litSupport : Bool → SessionHead → Prop}
    {np : Nat} {lsB : List RawUniv}
    (hcont : ∀ hd ci, containers hd = some ci →
      ∀ j : Fin ci.siblingCtors.length, ∀ ct ∈ ci.siblingCtors[j], dexprNoPriv ct)
    {reg₀ regF : Registry} {q outss : List (List (DExpr SessionHead))}
    (h : Leap.SessionTheory.ReplaceQueueAt containers primary SessionHead.priv litSupport np lsB reg₀ q outss regF)
    (hq : ∀ item ∈ q, ∀ ct ∈ item, dexprNoPriv ct) :
    ∀ outs ∈ outss, ∀ ct ∈ outs, dexprPrivLevelsOk lsB ct := by
  induction h with
  | done => intro _ ho; cases ho
  | step hct _ ih =>
    have ⟨houts, hq1⟩ := replaceCtorsAt_privLevelsOk hcont hct
      (hq _ List.mem_cons_self) (fun item hi => hq item (List.mem_cons_of_mem _ hi))
    have hrest := ih hq1
    intro outs ho
    rcases List.mem_cons.mp ho with rfl | hr
    · exact houts
    · exact hrest outs hr

theorem openTerm_privLevelsOk_of_toClosedDExpr {ls : List Name} :
    ∀ {t : OpenTerm} {d : DExpr SessionHead},
      OpenTerm.toClosedDExpr t = some d →
      dexprPrivLevelsOk (ls.map RawUniv.param) d →
      privLevelsOk (ls.map ULevel.param) t := by
  intro t; induction t with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => intro _ _ _; trivial
  | const hd us =>
    intro d h hdP; cases hd with
    | name _ => trivial
    | priv a =>
      cases h
      change us.map ULevel.toRaw = ls.map RawUniv.param at hdP
      have hlen : us.length = ls.length := by simpa using congrArg List.length hdP
      apply List.ext_getElem (by simpa using hlen)
      intro i h1 h2
      have hgi : (us.map ULevel.toRaw)[i]'(by simpa using h1) = (ls.map RawUniv.param)[i]'(by simpa using h2) := by
        simp [hdP]
      simp only [List.getElem_map] at hgi ⊢
      have := congrArg ULevel.ofRaw hgi
      simpa [ULevel.ofRaw_toRaw, ULevel.ofRaw] using this
  | app _ _ ih1 ih2 =>
    intro d h hd
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    exact ⟨ih1 h1 hd.1, ih2 h2 hd.2⟩
  | lam _ _ ih1 ih2 =>
    intro d h hd
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    exact ⟨ih1 h1 hd.1, ih2 h2 hd.2⟩
  | pi _ _ ih1 ih2 =>
    intro d h hd
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    exact ⟨ih1 h1 hd.1, ih2 h2 hd.2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    intro d h hd
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := h
    exact ⟨ih1 h1 hd.1, ih2 h2 hd.2.1, ih3 h3 hd.2.2⟩
  | proj o _ _ ih =>
    intro d h hd; cases o with
    | name _ =>
      simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, hs, rfl⟩ := h
      exact ih hs hd
    | priv _ =>
      simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact False.elim hd

theorem openTerm_privLevelsOk_term {ls : List ULevel} : ∀ (t : Term), privLevelsOk ls t.toOpen
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => trivial
  | .app f a => ⟨openTerm_privLevelsOk_term f, openTerm_privLevelsOk_term a⟩
  | .lam d b | .pi d b => ⟨openTerm_privLevelsOk_term d, openTerm_privLevelsOk_term b⟩
  | .letE t v b => ⟨openTerm_privLevelsOk_term t, openTerm_privLevelsOk_term v, openTerm_privLevelsOk_term b⟩
  | .proj _ _ s => openTerm_privLevelsOk_term s

theorem openTerm_privLevelsOk_abstractAt_iff {ls : List ULevel} {x : Nat} :
    ∀ {d : Nat} {t : OpenTerm}, privLevelsOk ls (t.abstractAt x d) ↔ privLevelsOk ls t := by
  intro d t; induction t generalizing d with
  | bound _ | sort _ | natLit _ | strLit _ => exact Iff.rfl
  | free y =>
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars]
    by_cases h : y = x <;> simp [h, privLevelsOk]
  | const hd _ => cases hd <;> exact Iff.rfl
  | app _ _ ih1 ih2 => exact and_congr ih1 ih2
  | lam _ _ ih1 ih2 => exact and_congr ih1 ih2
  | pi _ _ ih1 ih2 => exact and_congr ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact and_congr ih1 (and_congr ih2 ih3)
  | proj o _ _ ih => cases o <;> first | exact Iff.rfl | exact ih

theorem openTerm_privLevelsOk_abstractRev_iff {ls : List ULevel} {xs : List Nat} :
    ∀ {d : Nat} {t : OpenTerm}, privLevelsOk ls (t.abstractRev xs d) ↔ privLevelsOk ls t := by
  induction xs with
  | nil => intro _ _; exact Iff.rfl
  | cons x xs ih =>
    intro d t
    simp only [OpenTermH.abstractRev]
    exact openTerm_privLevelsOk_abstractAt_iff.trans ih

theorem openTerm_privLevelsOk_bindRaw_iff {ls : List ULevel} {isLam : Bool} :
    ∀ {bs : List OpenBinderT} {body : OpenTerm},
      privLevelsOk ls (OpenTermH.bindRaw isLam bs body) ↔
        (∀ b ∈ bs, privLevelsOk ls b.2) ∧ privLevelsOk ls body
  | [], body => by simp [OpenTermH.bindRaw]
  | (x, A) :: bs, body => by
    cases isLam <;>
    · change (privLevelsOk ls A ∧ privLevelsOk ls ((OpenTermH.bindRaw _ bs body).abstractAt x 0)) ↔ _
      rw [openTerm_privLevelsOk_abstractAt_iff, openTerm_privLevelsOk_bindRaw_iff]
      constructor
      · rintro ⟨hA, hbs, hbody⟩
        exact ⟨fun b hb => by rcases List.mem_cons.mp hb with rfl | hr; exact hA; exact hbs b hr, hbody⟩
      · rintro ⟨hbs, hbody⟩
        exact ⟨hbs _ List.mem_cons_self, fun b hb => hbs b (List.mem_cons_of_mem _ hb), hbody⟩

theorem openTerm_privLevelsOk_mapVars_subst {ls : List ULevel} {onB onF : Nat → Nat → OpenTerm}
    (honB : ∀ d i, privLevelsOk ls (onB d i)) (honF : ∀ d x, privLevelsOk ls (onF d x)) :
    ∀ {d : Nat} {t : OpenTerm}, privLevelsOk ls t → privLevelsOk ls (t.mapVars onB onF d) := by
  intro d t; induction t generalizing d with
  | bound i => intro _; exact honB d i
  | free x => intro _; exact honF d x
  | sort _ | natLit _ | strLit _ => intro _; trivial
  | const hd _ => cases hd <;> (intro h; exact h)
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj o _ _ ih => cases o <;> (intro h; first | exact False.elim h | exact ih h)

theorem openTerm_privLevelsOk_shift {ls : List ULevel} {n : Nat} {t : OpenTerm}
    (ht : privLevelsOk ls t) : privLevelsOk ls (t.shift n) := by
  dsimp only [OpenTermH.shift]
  apply openTerm_privLevelsOk_mapVars_subst _ _ ht
  · intro _ _; trivial
  · intro _ _; trivial

theorem openTerm_privLevelsOk_substOne {ls : List ULevel} {body v : OpenTerm} {d : Nat}
    (hb : privLevelsOk ls body) (hv : privLevelsOk ls v) : privLevelsOk ls (body.substOne v d) := by
  dsimp only [OpenTermH.substOne]
  apply openTerm_privLevelsOk_mapVars_subst _ _ hb
  · intro d' i
    by_cases h1 : i < d'
    · simp only [h1, ↓reduceIte]; trivial
    · by_cases h2 : i = d'
      · simp only [h2, Nat.lt_irrefl, ↓reduceIte]; exact openTerm_privLevelsOk_shift hv
      · simp only [h1, h2, ↓reduceIte]; trivial
  · intro _ _; trivial

theorem openTerm_privLevelsOk_spine_iff {ls : List ULevel} :
    ∀ {t : OpenTerm}, privLevelsOk ls t ↔
      privLevelsOk ls t.spine.1 ∧ ∀ a ∈ t.spine.2, privLevelsOk ls a
  | .app f a => by
    simp only [privLevelsOk, OpenTermH.spine, List.mem_append, List.mem_singleton]
    rw [openTerm_privLevelsOk_spine_iff (t := f)]
    constructor
    · rintro ⟨⟨hf, hfs⟩, ha⟩; exact ⟨hf, fun x hx => by rcases hx with h | rfl; exact hfs x h; exact ha⟩
    · rintro ⟨hf, hxs⟩; exact ⟨⟨hf, fun x hx => hxs x (Or.inl hx)⟩, hxs a (Or.inr rfl)⟩
  | .bound _ | .free _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _
  | .letE _ _ _ | .proj _ _ _ | .natLit _ | .strLit _ => by simp [OpenTermH.spine]

theorem openTerm_privLevelsOk_apps {ls : List ULevel} {f : OpenTerm} {xs : List OpenTerm}
    (hf : privLevelsOk ls f) (hxs : ∀ x ∈ xs, privLevelsOk ls x) : privLevelsOk ls (f.apps xs) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih ⟨hf, hxs x List.mem_cons_self⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem openTerm_privLevelsOk_substLevels {ls : List ULevel} {ps : List Name} {us : List ULevel} :
    ∀ {t : Term}, privLevelsOk ls (t.toOpen.substLevels ps us) := by
  intro t; induction t with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ _ ih => exact ih

theorem openTerm_noPriv_of_lvlMapEq {ls : List ULevel} :
    ∀ {t t' : OpenTerm}, OpenTermH.LvlMapEq t t' →
      (∀ ls', privLevelsOk ls' t) → privLevelsOk ls t' := by
  intro t t' h
  induction h with
  | bound | free | sort _ | natLit | strLit => intro _; trivial
  | @const hd _ _ _ =>
    cases hd with
    | name _ => intro _; trivial
    | priv a =>
      intro hforall
      have h1 := hforall []
      have h2 := hforall [.zero]
      simp [privLevelsOk] at h1 h2
      rw [h1] at h2; cases h2
  | app _ _ ih1 ih2 => intro h; exact ⟨ih1 (fun ls' => (h ls').1), ih2 (fun ls' => (h ls').2)⟩
  | lam _ _ ih1 ih2 => intro h; exact ⟨ih1 (fun ls' => (h ls').1), ih2 (fun ls' => (h ls').2)⟩
  | pi _ _ ih1 ih2 => intro h; exact ⟨ih1 (fun ls' => (h ls').1), ih2 (fun ls' => (h ls').2)⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    intro h; exact ⟨ih1 (fun ls' => (h ls').1), ih2 (fun ls' => (h ls').2.1), ih3 (fun ls' => (h ls').2.2)⟩
  | @proj o _ _ _ _ ih =>
    cases o with
    | name _ => intro h; exact ih h
    | priv _ => intro h; exact False.elim (h [])

theorem openTerm_privLevelsOk_exposeStep {rows₀ : List Row} {ls : List ULevel} {x y : OpenTerm}
    (h : ExposeStepT rows₀ x y) (hx : privLevelsOk ls x) : privLevelsOk ls y := by
  rcases h with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
    ⟨n, us, rest, r, v, hdef, V', hsp, _, _, _, _, _, _, hlvl, rfl⟩
  · have ⟨hlam, hargs⟩ := openTerm_privLevelsOk_spine_iff.mp hx
    rw [hsp] at hlam hargs
    exact openTerm_privLevelsOk_apps
      (openTerm_privLevelsOk_substOne hlam.2 (hargs v List.mem_cons_self))
      (fun a ha => hargs a (List.mem_cons_of_mem _ ha))
  · have ⟨hlet, hargs⟩ := openTerm_privLevelsOk_spine_iff.mp hx
    rw [hsp] at hlet hargs
    exact openTerm_privLevelsOk_apps
      (openTerm_privLevelsOk_substOne hlet.2.2 hlet.2.1) hargs
  · have ⟨_, hargs⟩ := openTerm_privLevelsOk_spine_iff.mp hx
    rw [hsp] at hargs
    exact openTerm_privLevelsOk_apps
      (openTerm_noPriv_of_lvlMapEq hlvl (fun _ => openTerm_privLevelsOk_substLevels)) hargs

theorem openTerm_privLevelsOk_unannotates {unary binary : List Name} {ls : List ULevel}
    {x y : OpenTerm} (h : UnannotatesT unary binary x y) (hx : privLevelsOk ls x) :
    privLevelsOk ls y := by
  induction h with
  | done _ => exact hx
  | @strip a0 b0 c0 hga _ ih =>
    apply ih
    unfold OpenTerm.gadgetArg at hga
    have ⟨_, hargs⟩ := openTerm_privLevelsOk_spine_iff.mp hx
    cases hsp : a0.spine with
    | mk hd args =>
      rw [hsp] at hga hargs
      cases hd with
      | const h' us =>
        cases h' with
        | name n =>
          cases args with
          | nil => cases hga
          | cons a rest =>
            cases rest with
            | nil =>
              by_cases hc : unary.contains n = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hga
                subst hga; exact hargs a List.mem_cons_self
              · simp only [hc, ↓reduceIte, reduceCtorEq] at hga
            | cons b rest' =>
              cases rest' with
              | nil =>
                by_cases hc : binary.contains n = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at hga
                  subst hga; exact hargs a List.mem_cons_self
                · simp only [hc, ↓reduceIte, reduceCtorEq] at hga
              | cons _ _ => cases hga
        | priv _ => cases hga
      | _ => cases hga

theorem openTerm_privLevelsOk_fieldWalk {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {ls : List ULevel} {x z : OpenTerm} {args : List OpenBinderT}
    (h : FieldWalkT rows₀ Avoid Indep unary binary x args z) (hx : privLevelsOk ls x) :
    (∀ b ∈ args, privLevelsOk ls b.2) ∧ privLevelsOk ls z := by
  induction h with
  | done => exact ⟨(fun _ hb => nomatch hb), hx⟩
  | expose hex _ ih => exact ih (openTerm_privLevelsOk_exposeStep hex hx)
  | peel hun _ _ _ ih =>
    have ⟨hargs, hz⟩ := ih (openTerm_privLevelsOk_substOne hx.2 trivial)
    exact ⟨fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hr
      · exact openTerm_privLevelsOk_unannotates hun hx.1
      · exact hargs b hr, hz⟩

/-- Every `syn.fields j c`, `syn.unannotated j c`, `syn.ret j c`, `syn.args j c g`, and recursive
exit index satisfies `privLevelsOk (syn.universes.map ULevel.param)`. -/
theorem syn_ctor_privLevelsOk {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val)) :
    (∀ f ∈ syn.fields j c, privLevelsOk (syn.universes.map ULevel.param) f.2) ∧
    (∀ u ∈ syn.unannotated j c, privLevelsOk (syn.universes.map ULevel.param) u) ∧
    privLevelsOk (syn.universes.map ULevel.param) (syn.ret j c) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcat, hseeds, hqueue, _, _, _, _, hexp,
    hPlen, _, _, hopenedAll, _, _, _, _, _, _⟩ := hlay
  have hopened := hopenedAll j c
  have hbodyOk : privLevelsOk (syn.universes.map ULevel.param)
      (OpenTermH.bindRaw false (syn.fields j c) (syn.ret j c)) := by
    by_cases hreg : syn.registry = []
    · have h1 := (hexp j c).1 hreg
      cases hget : (b.types[j.val]?).bind (·.ctors[c.val]?) with
      | none => rw [hget] at h1; cases h1
      | some ct =>
        rw [hget, Option.map_some, Option.some.injEq] at h1
        have hrootOk : privLevelsOk (syn.universes.map ULevel.param) (syn.expandedRoot j c) := by
          rw [← h1]; exact openTerm_privLevelsOk_term ct.sig.type
        rw [hopened.2.1, openTerm_privLevelsOk_bindRaw_iff] at hrootOk
        exact hrootOk.2
    · obtain ⟨rD, bodyD, hrD, hpeel, hout⟩ := (hexp j c).2 hreg
      have hcont : ∀ hd ci, syn.containerFn hd = some ci →
          ∀ idx : Fin ci.siblingCtors.length, ∀ ct ∈ ci.siblingCtors[idx], dexprNoPriv ct := by
        intro hd ci hci idx ct hct
        cases hd with
        | priv _ => cases hci
        | name n =>
          simp only [BlockSyn.containerFn, Option.map_eq_some_iff] at hci
          obtain ⟨⟨n', ci'⟩, hfind, rfl⟩ := hci
          have hmem : (n', ci') ∈ syn.containers := List.mem_of_find?_eq_some hfind
          have hspec := hcat.2.2.1 (n', ci') hmem
          have hsib := hspec.2.2.2.2.2.2.2 ⟨idx.val, by rw [← hspec.2.2.1]; exact idx.isLt⟩
          obtain ⟨_, _, _, _, _, _, _, _, _, cs, _, _, _, _, _, _, hcsLen, hctSpec⟩ := hsib
          dsimp only at hcsLen hctSpec
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hct
          obtain ⟨rc, _, _, _, _, _, _, _, hclosed⟩ := hctSpec ⟨k, by rw [hcsLen]; exact hk⟩
          exact dexpr_noPriv_of_toClosedDExpr_term hclosed
      have hseedsNoPriv : ∀ item ∈ syn.seeds, ∀ ct ∈ item, dexprNoPriv ct := by
        intro item hitem ct hct
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hitem
        have hfi := (List.forall₂_iff_get.mp hseeds).2 i (by rw [hseeds.length_eq]; exact hi) hi
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hct
        have hfk := (List.forall₂_iff_get.mp hfi).2 k (by rw [hfi.length_eq]; exact hk) hk
        simp only [Option.bind_eq_some_iff] at hfk
        obtain ⟨d0, hd0, hpeel0⟩ := hfk
        exact dexpr_noPriv_peelPis hpeel0 (dexpr_noPriv_of_toClosedDExpr_term hd0)
      have houtOk := replaceQueueAt_privLevelsOk hcont hqueue hseedsNoPriv
      have hbodyDOk : dexprPrivLevelsOk (syn.universes.map RawUniv.param) bodyD := by
        cases hj : syn.outss[j.val]? with
        | none => rw [hj] at hout; cases hout
        | some outs =>
          rw [hj, Option.bind_some] at hout
          exact houtOk outs (List.mem_of_getElem? hj) bodyD (List.mem_of_getElem? hout)
      -- `toClosedDExpr (bindRaw false ctorParams (bindRaw false fields ret)) = some rD` and `peelPis b.params rD = some bodyD`,
      -- so `toClosedDExpr ((bindRaw false fields ret).abstractRev (ctorParams.map Prod.fst) 0) = some bodyD`!
      have hpeelToOpen : ∀ {bs : List OpenBinderT} {pref : List Nat} {body : OpenTerm} {d0 db : DExpr SessionHead},
          OpenTerm.toClosedDExpr ((OpenTermH.bindRaw false bs body).abstractRev pref 0) = some d0 →
          DExpr.peelPis bs.length d0 = some db →
          OpenTerm.toClosedDExpr (body.abstractRev (pref ++ bs.map Prod.fst) 0) = some db := by
        intro bs; induction bs with
        | nil => intro _ _ _ _ h1 h2; cases h2; simpa [OpenTermH.bindRaw] using h1
        | cons b0 bs ih =>
          intro pref body d0 db h1 h2
          rw [OpenTermH.abstractRev_bindRaw_cons] at h1
          simp only [Bool.false_eq_true, ↓reduceIte, OpenTerm.toClosedDExpr, Bind.bind,
            Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
          obtain ⟨dA, _, dB, hdB, rfl⟩ := h1
          simp only [List.length_cons, DExpr.peelPis] at h2
          simpa [List.append_assoc] using ih hdB h2
      have hlenP : (syn.ctorParams j c).length = b.params := by
        have h1 := hopened.1
        have h2 := congrArg List.length h1
        simp only [List.length_map] at h2
        exact h2.trans hPlen
      rw [hopened.2.1] at hrD
      rw [← hlenP] at hpeel
      have hclosedBody := hpeelToOpen (pref := []) hrD hpeel
      have hAbsOk := openTerm_privLevelsOk_of_toClosedDExpr hclosedBody hbodyDOk
      exact openTerm_privLevelsOk_abstractRev_iff.mp hAbsOk
  have ⟨hfieldsOk, hretOk⟩ := openTerm_privLevelsOk_bindRaw_iff.mp hbodyOk
  refine ⟨hfieldsOk, fun u hu => ?_, hretOk⟩
  obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hu
  have hgF : g < (syn.fields j c).length := by rw [← hopened.2.2.1]; exact hg
  exact openTerm_privLevelsOk_unannotates (hopened.2.2.2.1 ⟨g, hgF⟩ hg) (hfieldsOk _ (List.getElem_mem hgF))

/-- Any `OpenTerm` whose `OpenTerm.close priv` reads under `localMapT xs n` only mentions free
variables in `xs`. -/
theorem freeIn_mem_of_reads_localMapT {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {xs : List Nat} {n : Nat} :
    ∀ {d m : Nat} {Ξ : LocalContext ζ ps.length (n + d) m}
      {t : OpenTerm} {e : Expr ζ ps.length (n + d)},
      Reads E R ρ ps hnd Ξ (fun y => (localMapT xs n y).map (Fin.castAdd d))
        (OpenTerm.close priv t) e →
      ∀ y, t.freeIn y = true → y ∈ xs := by
  intro d m Ξ t
  induction t generalizing d m Ξ with
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ _ h; cases h
  | free x =>
    intro e hrd y hy
    simp only [OpenTermH.freeIn, beq_iff_eq] at hy
    subst hy
    cases hrd with
    | free hφ =>
      cases hidx : xs.idxOf? x with
      | none => simp [localMapT, hidx] at hφ
      | some idx =>
        have ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        exact hget ▸ List.getElem_mem hlt
  | app f a ihf iha =>
    intro e hrd y hy
    simp only [OpenTermH.freeIn, Bool.or_eq_true] at hy
    cases hrd with
    | app hf ha =>
      rcases hy with hf' | ha'
      · exact ihf hf y hf'
      · exact iha ha y ha'
  | lam A B ihA ihB =>
    intro e hrd y hy
    simp only [OpenTermH.freeIn, Bool.or_eq_true] at hy
    have hlift : liftFree (fun z => (localMapT xs n z).map (Fin.castAdd d)) =
        (fun z => (localMapT xs n z).map (Fin.castAdd (d + 1))) := by
      funext z; simp [liftFree, Option.map_map]; congr 1
    cases hrd with
    | lam hA hB =>
      rw [hlift] at hB
      rcases hy with h1 | h2
      · exact ihA hA y h1
      · exact ihB (d := d + 1) hB y h2
  | pi A B ihA ihB =>
    intro e hrd y hy
    simp only [OpenTermH.freeIn, Bool.or_eq_true] at hy
    have hlift : liftFree (fun z => (localMapT xs n z).map (Fin.castAdd d)) =
        (fun z => (localMapT xs n z).map (Fin.castAdd (d + 1))) := by
      funext z; simp [liftFree, Option.map_map]; congr 1
    cases hrd with
    | pi hA hB =>
      rw [hlift] at hB
      rcases hy with h1 | h2
      · exact ihA hA y h1
      · exact ihB (d := d + 1) hB y h2
  | letE A V B ihA ihV ihB =>
    intro e hrd y hy
    simp only [OpenTermH.freeIn, Bool.or_eq_true] at hy
    have hlift : liftFree (fun z => (localMapT xs n z).map (Fin.castAdd d)) =
        (fun z => (localMapT xs n z).map (Fin.castAdd (d + 1))) := by
      funext z; simp [liftFree, Option.map_map]; congr 1
    cases hrd with
    | letE hA hV hB =>
      rw [hlift] at hB
      rcases hy with (h1 | h2) | h3
      · exact ihA hA y h1
      · exact ihV hV y h2
      · exact ihB (d := d + 1) hB y h3
  | proj o i s ihs =>
    intro e hrd y hy
    cases hrd with
    | proj _ _ _ _ _ hs _ _ _ => exact ihs hs y hy

/-- If `gTerm.abstractRev xs 0 = OpenTerm.toGen oTerm`, then `gTerm` itself comes from an `OpenTerm`. -/
theorem openTerm_of_abstractRev_toGen {xs : List Nat} {gTerm : GenTerm} {oTerm : OpenTerm}
    (hEq : gTerm.abstractRev xs 0 = OpenTerm.toGen oTerm) : ∃ o : OpenTerm, gTerm = OpenTerm.toGen o := by
  have hconst : ∀ (ys : List Nat) (d : Nat) (hd : GenHead) (us : List ULevel),
      (OpenTermH.const hd us).abstractRev ys d = .const hd us := by
    intro ys; induction ys with
    | nil => intro _ _ _; rfl
    | cons _ _ ih => intro d hd us; simp [OpenTermH.abstractRev, ih]; rfl
  have happ : ∀ (ys : List Nat) (d : Nat) (f a : GenTerm),
      (OpenTermH.app f a).abstractRev ys d = .app (f.abstractRev ys d) (a.abstractRev ys d) := by
    intro ys; induction ys with
    | nil => intro _ _ _; rfl
    | cons _ _ ih => intro d f a; simp [OpenTermH.abstractRev, ih]; rfl
  have hlet : ∀ (ys : List Nat) (d : Nat) (A V B : GenTerm),
      (OpenTermH.letE A V B).abstractRev ys d =
        .letE (A.abstractRev ys d) (V.abstractRev ys d) (B.abstractRev ys (d + 1)) := by
    intro ys; induction ys with
    | nil => intro _ _ _ _; rfl
    | cons _ _ ih =>
      intro d A V B
      simp only [OpenTermH.abstractRev, ih, OpenTermH.abstractAt, OpenTermH.mapVars]
      congr 1; exact congrArg (OpenTermH.mapVars _ _ · _) (by omega)
  have hpr : ∀ (ys : List Nat) (d : Nat) (o : GenHead) (k : Nat) (s : GenTerm),
      (OpenTermH.proj o k s).abstractRev ys d = .proj o k (s.abstractRev ys d) := by
    intro ys; induction ys with
    | nil => intro _ _ _ _; rfl
    | cons _ _ ih => intro d o k s; simp [OpenTermH.abstractRev, ih]; rfl
  have hgo : ∀ {d : Nat} {g' : GenTerm} {o' : OpenTerm},
      g'.abstractRev xs d = OpenTerm.toGen o' → ∃ o : OpenTerm, g' = OpenTerm.toGen o := by
    intro d g'; induction g' generalizing d with
    | bound k => intro _ _; exact ⟨.bound k, rfl⟩
    | free x => intro _ _; exact ⟨.free x, rfl⟩
    | sort l => intro _ _; exact ⟨.sort l, rfl⟩
    | natLit k => intro _ _; exact ⟨.natLit k, rfl⟩
    | strLit s => intro _ _; exact ⟨.strLit s, rfl⟩
    | const hd us =>
      intro o' h
      rw [hconst] at h
      cases o' <;> simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.const.injEq, reduceCtorEq] at h
      rename_i ohd ous
      exact ⟨.const ohd ous, by simp [OpenTerm.toGen, OpenTermH.mapHead, h.1, h.2]⟩
    | app f a ihf iha =>
      intro o' h
      rw [happ] at h
      cases o' <;> simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.app.injEq, reduceCtorEq] at h
      obtain ⟨of, rfl⟩ := ihf h.1; obtain ⟨oa, rfl⟩ := iha h.2
      exact ⟨.app of oa, rfl⟩
    | lam A B ihA ihB =>
      intro o' h
      rw [OpenTermH.abstractRev_lam] at h
      cases o' <;> simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.lam.injEq, reduceCtorEq] at h
      obtain ⟨oA, rfl⟩ := ihA h.1; obtain ⟨oB, rfl⟩ := ihB h.2
      exact ⟨.lam oA oB, rfl⟩
    | pi A B ihA ihB =>
      intro o' h
      rw [OpenTermH.abstractRev_pi] at h
      cases o' <;> simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.pi.injEq, reduceCtorEq] at h
      obtain ⟨oA, rfl⟩ := ihA h.1; obtain ⟨oB, rfl⟩ := ihB h.2
      exact ⟨.pi oA oB, rfl⟩
    | letE A V B ihA ihV ihB =>
      intro o' h
      rw [hlet] at h
      cases o' <;> simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.letE.injEq, reduceCtorEq] at h
      obtain ⟨oA, rfl⟩ := ihA h.1; obtain ⟨oV, rfl⟩ := ihV h.2.1; obtain ⟨oB, rfl⟩ := ihB h.2.2
      exact ⟨.letE oA oV oB, rfl⟩
    | proj o k s ihs =>
      intro o' h
      rw [hpr] at h
      cases o' <;> simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.proj.injEq, reduceCtorEq] at h
      rename_i ohd _ _
      obtain ⟨os, rfl⟩ := ihs h.2.2
      exact ⟨.proj ohd k os, by simp [OpenTerm.toGen, OpenTermH.mapHead, h.1, h.2.1]⟩
  exact hgo hEq

/-- Transfers a reading across an `abstractRev` equality of closed open terms. -/
private theorem reads_of_abstractRev_eq {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {xs ys : List Nat} {n m : Nat} (hxsNd : xs.Nodup) (hysNd : ys.Nodup)
    (hxsLen : xs.length = n) (hysLen : ys.length = n)
    {Ξ : LocalContext ζ ps.length n m} {s t : OpenTerm} {e : Expr ζ ps.length n}
    (hsCl : s.ClosedAt 0) (htCl : t.ClosedAt 0)
    (hEq : s.abstractRev xs 0 = t.abstractRev ys 0)
    (hrd : Reads E R ρ ps hnd Ξ (localMapT ys n) (OpenTerm.close priv t) e) :
    Reads E R ρ ps hnd Ξ (localMapT xs n) (OpenTerm.close priv s) e := by
  rw [reads_abstractRev_zero_iff hxsNd hxsLen hsCl, hEq]
  exact (reads_abstractRev_zero_iff hysNd hysLen htCl).mp hrd

/-- Transfers `privLevelsOk` across an `abstractRev` equality. -/
private theorem privLevelsOk_of_abstractRev_eq {ls : List ULevel} {xs ys : List Nat} {s t : OpenTerm}
    (hEq : s.abstractRev xs 0 = t.abstractRev ys 0) (ht : privLevelsOk ls t) : privLevelsOk ls s := by
  rw [← openTerm_privLevelsOk_abstractRev_iff (xs := xs) (d := 0), hEq,
    openTerm_privLevelsOk_abstractRev_iff]
  exact ht

private theorem sublist_flatMap_of_mem {α β : Type} (f : α → List β) {l : List α} {a : α}
    (hm : a ∈ l) : (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp hm with rfl | hr
    · exact List.sublist_append_left _ _
    · exact (ih hr).trans (List.sublist_append_right _ _)

private theorem openTermH_spine_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (e : OpenTermH Hd₁) :
    (e.mapHead f).spine = ((e.spine.1).mapHead f, e.spine.2.map (·.mapHead f)) := by
  induction e with
  | app a b iha _ =>
    simp only [OpenTermH.mapHead, OpenTermH.spine, iha, List.map_append, List.map_cons, List.map_nil]
  | _ => rfl

private theorem openTerm_toGen_spine (e : OpenTerm) :
    (OpenTerm.toGen e).spine = (OpenTerm.toGen e.spine.1, e.spine.2.map OpenTerm.toGen) :=
  openTermH_spine_mapHead SessionHead.toGen e

private theorem genTerm_apps_freeIn {z : Nat} : ∀ {f : GenTerm} {xs : List GenTerm},
    (f.apps xs).freeIn z = true → f.freeIn z = true ∨ ∃ x ∈ xs, x.freeIn z = true := by
  intro f xs; induction xs generalizing f with
  | nil => intro h; exact Or.inl h
  | cons x xs ihx =>
    intro h; rcases ihx h with h1 | ⟨y, hy, h2⟩
    · rcases Bool.or_eq_true _ _ |>.mp h1 with hf | hx
      · exact Or.inl hf
      · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h2⟩

private theorem genTerm_apps_spine_args (f : GenTerm) (xs : List GenTerm) (hf : f.spine.2 = []) :
    (f.apps xs).spine.2 = xs := by
  have hgo : ∀ (g0 : GenTerm) (ys : List GenTerm), (g0.apps ys).spine.2 = g0.spine.2 ++ ys := by
    intro g0 ys; induction ys generalizing g0 with
    | nil => simp [OpenTermH.apps]
    | cons y ys ihy =>
      change (OpenTermH.apps (.app g0 y) ys).spine.2 = _
      rw [ihy]
      simp [OpenTermH.spine, List.append_assoc]
  rw [hgo, hf, List.nil_append]

/-- Embedding an `OpenTerm` into `GenTerm` via `OpenTerm.toGen` preserves free-variable occurrences. -/
theorem openTerm_toGen_freeIn (e : OpenTerm) (z : Nat) :
    (OpenTerm.toGen e).freeIn z = e.freeIn z := by
  unfold OpenTerm.toGen
  induction e with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 => simp only [OpenTermH.mapHead, OpenTermH.freeIn, ih1, ih2]
  | lam _ _ ih1 ih2 => simp only [OpenTermH.mapHead, OpenTermH.freeIn, ih1, ih2]
  | pi _ _ ih1 ih2 => simp only [OpenTermH.mapHead, OpenTermH.freeIn, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp only [OpenTermH.mapHead, OpenTermH.freeIn, ih1, ih2, ih3]
  | proj _ _ _ ih => exact ih

/-- Free variables of a `bindRaw` telescope lie in the prefix when each binder domain and the body
only mention the prefix and the earlier binders. -/
private theorem genTerm_bindRaw_freeIn_mem : ∀ (pref : List Nat) (bs : List (OpenBinderH GenHead))
    (body : GenTerm),
    (∀ (i : Nat) (hi : i < bs.length), ∀ z, (bs[i]'hi).2.freeIn z = true →
      z ∈ pref ++ (bs.take i).map Prod.fst) →
    (∀ z, body.freeIn z = true → z ∈ pref ++ bs.map Prod.fst) →
    ∀ z, (OpenTermH.bindRaw false bs body).freeIn z = true → z ∈ pref := by
  intro pref bs; induction bs generalizing pref with
  | nil => intro body _ hb z hz; simpa using hb z hz
  | cons b0 bs ihb =>
    intro body hbs hbody z hz
    change (b0.2.freeIn z || ((OpenTermH.bindRaw false bs body).abstractAt b0.1 0).freeIn z) = true at hz
    rcases Bool.or_eq_true _ _ |>.mp hz with h1 | h2
    · simpa using hbs 0 (Nat.zero_lt_succ _) z h1
    · by_cases hzb : z = b0.1
      · subst hzb; rw [OpenTermH.freeIn_abstractAt_self] at h2; cases h2
      · have hzRest : (OpenTermH.bindRaw false bs body).freeIn z = true := by
          cases hfr0 : (OpenTermH.bindRaw false bs body).freeIn z with
          | true => rfl
          | false =>
            rw [OpenTermH.freeIn_abstractAt_other (Ne.symm hzb) hfr0] at h2; cases h2
        have hzIn := ihb (pref ++ [b0.1]) body
          (fun i hi z' hz' => by simpa [List.append_assoc] using hbs (i + 1) (Nat.succ_lt_succ hi) z' hz')
          (fun z' hz' => by simpa [List.append_assoc] using hbody z' hz') z hzRest
        rcases List.mem_append.mp hzIn with hL | hR
        · exact hL
        · exact absurd (List.mem_singleton.mp hR) hzb

/-- Transfers the reading of one recursor argument binder from `synArgs` to `ihArgs` across their
`abstractRev` domain equality. -/
private theorem reads_ihArg_of_abstractRev {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {ls : List ULevel} {xsL xsR : List Nat}
    {ihArgs : List (OpenBinderH GenHead)} {synArgs : List OpenBinderT} {i n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {e : Expr ζ ps.length n}
    (hiIh : i < ihArgs.length) (hiSyn : i < synArgs.length)
    (hdom : (ihArgs[i]'hiIh).2.abstractRev (xsL ++ (ihArgs.take i).map Prod.fst) 0 =
      ((synArgs.map OpenBinderT.toGen)[i]'(by rw [List.length_map]; exact hiSyn)).2.abstractRev
        (xsR ++ ((synArgs.map OpenBinderT.toGen).take i).map Prod.fst) 0)
    (hcl : (ihArgs[i]'hiIh).2.ClosedAt 0)
    (hndL : (xsL ++ ihArgs.map Prod.fst).Nodup) (hndR : (xsR ++ synArgs.map Prod.fst).Nodup)
    (hlenL : xsL.length + i = n) (hlenR : xsR.length + i = n)
    (hsynCl : (synArgs[i]'hiSyn).2.ClosedAt 0) (hpriv : privLevelsOk ls (synArgs[i]'hiSyn).2)
    (hrd : Reads E R ρ ps hnd Ξ (localMapT (xsR ++ (synArgs.take i).map Prod.fst) n)
      (OpenTerm.close priv (synArgs[i]'hiSyn).2) e) :
    ∃ at' : OpenTerm, (ihArgs[i]'hiIh).2 = OpenTerm.toGen at' ∧ at'.ClosedAt 0 ∧ privLevelsOk ls at' ∧
      Reads E R ρ ps hnd Ξ (localMapT (xsL ++ (ihArgs.take i).map Prod.fst) n)
        (OpenTerm.close priv at') e := by
  have hdom' : (ihArgs[i]'hiIh).2.abstractRev (xsL ++ (ihArgs.take i).map Prod.fst) 0 =
      OpenTerm.toGen ((synArgs[i]'hiSyn).2.abstractRev (xsR ++ (synArgs.take i).map Prod.fst) 0) := by
    have h1 : ((synArgs.map OpenBinderT.toGen)[i]'(by rw [List.length_map]; exact hiSyn)).2 =
        OpenTerm.toGen (synArgs[i]'hiSyn).2 := by simp [OpenBinderT.toGen]
    rw [h1, OpenTerm.toGen, OpenTermH.abstractRev_mapHead] at hdom
    simpa [List.map_take, List.map_map, Function.comp_def, OpenBinderT.toGen, OpenTerm.toGen] using hdom
  obtain ⟨at', hatEq⟩ := openTerm_of_abstractRev_toGen hdom'
  rw [hatEq, OpenTerm.toGen, OpenTermH.abstractRev_mapHead] at hdom'
  have hAbsEqO := OpenTermH.mapHead_inj SessionHead.toGen_inj hdom'
  have hatCl : at'.ClosedAt 0 :=
    (closedAt_mapHead_iff SessionHead.toGen).mp (by change (OpenTerm.toGen at').ClosedAt 0; rw [← hatEq]; exact hcl)
  have hndL' : (xsL ++ (ihArgs.take i).map Prod.fst).Nodup :=
    hndL.sublist (List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _)))
  have hndR' : (xsR ++ (synArgs.take i).map Prod.fst).Nodup :=
    hndR.sublist (List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _)))
  have hlenL' : (xsL ++ (ihArgs.take i).map Prod.fst).length = n := by
    rw [List.length_append, List.length_map, List.length_take, Nat.min_eq_left hiIh.le, hlenL]
  have hlenR' : (xsR ++ (synArgs.take i).map Prod.fst).length = n := by
    rw [List.length_append, List.length_map, List.length_take, Nat.min_eq_left hiSyn.le, hlenR]
  exact ⟨at', hatEq, hatCl, privLevelsOk_of_abstractRev_eq hAbsEqO hpriv,
    reads_of_abstractRev_eq hndL' hndR' hlenL' hlenR' hatCl hsynCl hAbsEqO hrd⟩

/-- Transfers the reading of one recursor index from `synIdx` to `ihIdx` across the `abstractRev`
equality of the two applied heads. -/
private theorem reads_ihIndex_of_abstractRev {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {ls : List ULevel} {xsL xsR : List Nat} {hd : GenTerm} {pL pR : List GenTerm}
    {ihIdx : List GenTerm} {synIdx : List OpenTerm} {i n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {e : Expr ζ ps.length n}
    (hhd : hd.spine.2 = []) (hpLen : pL.length = pR.length)
    (hbody : (hd.apps (pL ++ ihIdx)).abstractRev xsL 0 =
      (hd.apps (pR ++ synIdx.map OpenTerm.toGen)).abstractRev xsR 0)
    (hiIh : i < ihIdx.length) (hiSyn : i < synIdx.length) (hcl : (ihIdx[i]'hiIh).ClosedAt 0)
    (hndL : xsL.Nodup) (hndR : xsR.Nodup) (hlenL : xsL.length = n) (hlenR : xsR.length = n)
    (hsynCl : (synIdx[i]'hiSyn).ClosedAt 0) (hpriv : privLevelsOk ls (synIdx[i]'hiSyn))
    (hrd : Reads E R ρ ps hnd Ξ (localMapT xsR n) (OpenTerm.close priv (synIdx[i]'hiSyn)) e) :
    ∃ it' : OpenTerm, ihIdx[i]'hiIh = OpenTerm.toGen it' ∧ it'.ClosedAt 0 ∧ privLevelsOk ls it' ∧
      Reads E R ρ ps hnd Ξ (localMapT xsL n) (OpenTerm.close priv it') e := by
  have hspBody := congrArg (fun e => e.spine.2) hbody
  rw [OpenTermH.abstractRev_spine, OpenTermH.abstractRev_spine] at hspBody
  dsimp only at hspBody
  rw [genTerm_apps_spine_args hd _ hhd, genTerm_apps_spine_args hd _ hhd, List.map_append,
    List.map_append] at hspBody
  have hgi0 := congrArg (fun l => l[i]?) (List.append_inj hspBody (by simp [hpLen])).2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hiIh, List.getElem?_eq_getElem hiSyn,
    Option.map_some, Option.some.injEq] at hgi0
  rw [OpenTerm.toGen, OpenTermH.abstractRev_mapHead] at hgi0
  obtain ⟨it', hit'Eq⟩ := openTerm_of_abstractRev_toGen hgi0
  rw [hit'Eq, OpenTerm.toGen, OpenTermH.abstractRev_mapHead] at hgi0
  have hAbsEqO := OpenTermH.mapHead_inj SessionHead.toGen_inj hgi0
  have hit'Cl : it'.ClosedAt 0 :=
    (closedAt_mapHead_iff SessionHead.toGen).mp (by change (OpenTerm.toGen it').ClosedAt 0; rw [← hit'Eq]; exact hcl)
  exact ⟨it', hit'Eq, hit'Cl, privLevelsOk_of_abstractRev_eq hAbsEqO hpriv,
    reads_of_abstractRev_eq hndL hndR hlenL hlenR hit'Cl hsynCl hAbsEqO hrd⟩

private theorem genBinderIdsG_sublist_ctor {k : Nat} {genP : List (OpenBinderH GenHead)}
    {s : Fin k → GenSortT k} {j : Fin k} {gc : GenCtorT k} (hgc : gc ∈ (s j).ctors) {l : List Nat}
    (hl : l.Sublist (gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]))) :
    (genP.map Prod.fst ++ l).Sublist (genBinderIdsG genP s) := by
  unfold genBinderIdsG
  apply List.Sublist.append (List.Sublist.refl _)
  refine hl.trans (List.Sublist.trans ?_ (sublist_flatMap_of_mem _ (List.mem_finRange j)))
  refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
  refine List.Sublist.trans ?_ (sublist_flatMap_of_mem _ hgc)
  exact List.sublist_append_left _ _

/-- Splits an opened recursor shape into the `abstractRev` equalities of its argument binders and of
its applied head. -/
private theorem recShape_openPis_abstractRev {P pre synArgs : List OpenBinderT} {hd : GenTerm}
    {indices : List OpenTerm} {genP ihArgs : List (OpenBinderH GenHead)} {ihIdx : List GenTerm}
    {xs : List Nat}
    (hop : OpenTermH.openPis (recShapeT (P.map OpenBinderT.toGen) (pre.map OpenBinderT.toGen)
        (synArgs.map OpenBinderT.toGen) hd (indices.map OpenTerm.toGen))
        (xs.map (OpenTermH.free (Hd := GenHead))) =
      some (OpenTermH.bindRaw false ihArgs (hd.apps (OpenTermH.vars genP ++ ihIdx))))
    (hlen : P.length + pre.length = xs.length) (hnd : xs.Nodup)
    (hargsLen : ihArgs.length = synArgs.length)
    (hhdCl : hd.ClosedAt 0) (hhdFr : ∀ z, hd.freeIn z = false)
    (hargsCl : ∀ a ∈ synArgs, a.2.ClosedAt 0) (hidxCl : ∀ e ∈ indices, e.ClosedAt 0)
    (hargsFr : ∀ (i : Nat) (hi : i < synArgs.length) (z : Nat), (synArgs[i]'hi).2.freeIn z = true →
      z ∈ P.map Prod.fst ++ pre.map Prod.fst ++ (synArgs.take i).map Prod.fst)
    (hidxFr : ∀ e ∈ indices, ∀ z, e.freeIn z = true →
      z ∈ P.map Prod.fst ++ pre.map Prod.fst ++ synArgs.map Prod.fst) :
    (∀ (k : Nat) (h1 : k < ihArgs.length) (h2 : k < (synArgs.map OpenBinderT.toGen).length),
      (ihArgs[k]'h1).2.abstractRev (xs ++ (ihArgs.take k).map Prod.fst) 0 =
        ((synArgs.map OpenBinderT.toGen)[k]'h2).2.abstractRev
          (P.map Prod.fst ++ pre.map Prod.fst ++ ((synArgs.map OpenBinderT.toGen).take k).map Prod.fst) 0) ∧
    (hd.apps (OpenTermH.vars genP ++ ihIdx)).abstractRev (xs ++ ihArgs.map Prod.fst) 0 =
      (hd.apps (OpenTermH.vars (P.map OpenBinderT.toGen) ++ indices.map OpenTerm.toGen)).abstractRev
        (P.map Prod.fst ++ pre.map Prod.fst ++ synArgs.map Prod.fst) 0 := by
  have hmapFst : ((P ++ pre).map OpenBinderT.toGen).map Prod.fst = P.map Prod.fst ++ pre.map Prod.fst := by
    simp [List.map_map, Function.comp_def, OpenBinderT.toGen]
  have hmapArgs : (synArgs.map OpenBinderT.toGen).map Prod.fst = synArgs.map Prod.fst := by
    simp [List.map_map, Function.comp_def, OpenBinderT.toGen]
  have hinnerCl : (OpenTermH.bindRaw false (synArgs.map OpenBinderT.toGen)
      (hd.apps (OpenTermH.vars (P.map OpenBinderT.toGen) ++ indices.map OpenTerm.toGen))).ClosedAt 0 := by
    apply openTerm_closedAt_bindRaw
    · intro b' hb'
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hb'
      exact (closedAt_mapHead_iff SessionHead.toGen).mpr (hargsCl a' ha')
    · apply openTerm_closedAt_apps hhdCl
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
        exact (closedAt_mapHead_iff SessionHead.toGen).mpr (hidxCl e he)
  have hinnerFr : ∀ y, (OpenTermH.bindRaw false (synArgs.map OpenBinderT.toGen)
      (hd.apps (OpenTermH.vars (P.map OpenBinderT.toGen) ++ indices.map OpenTerm.toGen))).freeIn y = true →
      y ∈ ((P ++ pre).map OpenBinderT.toGen).map Prod.fst := by
    rw [hmapFst]
    apply genTerm_bindRaw_freeIn_mem
    · intro i hi z hz
      have hi' : i < synArgs.length := by simpa using hi
      have hgetA : ((synArgs.map OpenBinderT.toGen)[i]'hi).2 = OpenTerm.toGen (synArgs[i]'hi').2 := by
        simp [OpenBinderT.toGen]
      rw [hgetA, openTerm_toGen_freeIn] at hz
      simpa [List.map_take, List.map_map, Function.comp_def, OpenBinderT.toGen] using hargsFr i hi' z hz
    · intro z hz
      rw [hmapArgs]
      rcases genTerm_apps_freeIn hz with hhd | ⟨x, hx, hxz⟩
      · rw [hhdFr] at hhd; cases hhd
      · rcases List.mem_append.mp hx with h1 | h2
        · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp h1
          obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hb'
          simp only [OpenBinderT.toGen, OpenTermH.freeIn, beq_iff_eq] at hxz; subst hxz
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p', hp', rfl⟩))
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
          rw [openTerm_toGen_freeIn] at hxz
          exact hidxFr e he z hxz
  have hshapeEq : recShapeT (P.map OpenBinderT.toGen) (pre.map OpenBinderT.toGen)
      (synArgs.map OpenBinderT.toGen) hd (indices.map OpenTerm.toGen) =
      OpenTermH.bindRaw false ((P ++ pre).map OpenBinderT.toGen)
        (OpenTermH.bindRaw false (synArgs.map OpenBinderT.toGen)
          (hd.apps (OpenTermH.vars (P.map OpenBinderT.toGen) ++ indices.map OpenTerm.toGen))) := by
    unfold recShapeT
    rw [OpenTermH.bindRaw_append, List.map_append]
  rw [hshapeEq] at hop
  have hAbsShape := openPis_bindRaw_abstractRev (by simp [hlen]) hnd hinnerCl hinnerFr hop
  rw [hmapFst] at hAbsShape
  have h := OpenTermH.bindRaw_eq_abstractRev false (by simp [hargsLen]) hAbsShape
  rw [hmapArgs] at h
  exact h

/-- The `gc.ihs` part of `genCtor_reads_spec`. -/
private theorem genCtor_reads_ihs (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts j).ctors[c.val]? = some gc) :
    let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
    let ev := bev.ctor j c
    let blockLs := syn.universes.map ULevel.param
    ∃ hih : gc.ihs.length = ev.recFields.length,
      ∀ k : Fin ev.recFields.length,
        let ih := gc.ihs[k.val]'(by rw [hih]; exact k.isLt)
        let g := ev.recFields[k]
        ih.field.val = g.val ∧
        match ev.exit g with
        | .ordinary _ _ => False
        | .recursive arity Δ t' κ _ _ =>
          ih.target = t' ∧
          ∃ (hargsLen : ih.args.length = arity) (hidxLen : ih.indices.length = bev.fe.nidx t'),
            (∀ i : Fin arity,
              ∃ at' : OpenTerm, (ih.args[i.val]'(by rw [hargsLen]; exact i.isLt)).2 = OpenTerm.toGen at' ∧
                at'.ClosedAt 0 ∧ privLevelsOk blockLs at' ∧
                Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
                  (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                    teleTake ev.Φ g g.isLt.le ++ teleTake Δ i i.isLt.le))
                  (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                    (ih.args.take i.val).map Prod.fst) (bev.fe.np + g.val + i.val))
                  (OpenTerm.close bev.priv at') (teleAt Δ i)) ∧
            (∀ i : Fin (bev.fe.nidx t'),
              ∃ it' : OpenTerm, ih.indices[i.val]'(by rw [hidxLen]; exact i.isLt) = OpenTerm.toGen it' ∧
                it'.ClosedAt 0 ∧ privLevelsOk blockLs it' ∧
                Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
                  (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                    teleTake ev.Φ g g.isLt.le ++ Δ))
                  (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                    ih.args.map Prod.fst) (bev.fe.np + g.val + arity))
                  (OpenTerm.close bev.priv it') (κ i)) := by
  intro ρexp ev blockLs
  have hprivOkAll := syn_ctor_privLevelsOk hlay j c
  have ⟨hPlen, hopened, hfwAll, _, hgen⟩ :
      syn.P.length = b.params ∧
      OpenedCtorT syn.unaryGadgets syn.binaryGadgets (syn.expandedRoot j c)
        syn.P (syn.ctorParams j c) (syn.fields j c) (syn.unannotated j c) (syn.ret j c) ∧
      (∀ g, FieldWalkAtT P.rows syn.unaryGadgets syn.binaryGadgets b syn.registry
        (syn.universes.map ULevel.param) syn.P syn.arity
        (((syn.fields j c).take g.val).map Prod.fst)
        (recIdsBeforeT (syn.fields j c) (syn.exits j c) g.val)
        ((syn.fields j c)[g]).2 (syn.args j c g) (syn.tails j c g) (syn.exits j c g)) ∧
      (∃ hd idx, memberHeadT b syn.registry j.val = some hd ∧
        (syn.ret j c).spine = (.const hd (syn.universes.map ULevel.param), OpenTermH.vars syn.P ++ idx) ∧
        idx.length = syn.arity j.val ∧
        ∀ i ∈ idx, OpenTerm.mentions ((b.types.map fun t => SessionHead.name t.sig.name) ++
          List.ofFn (fun a : Fin syn.registry.length => SessionHead.priv a.val)) i = false ∧
          ∀ y ∈ recIdsBeforeT (syn.fields j c) (syn.exits j c) (syn.fields j c).length,
            i.freeIn y = false) ∧
      GenRestoreOK P.rows b syn rs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hPlen, _, _, hopenedAll, hfwAll, hretAll, hgen, _, _, _⟩ := hlay
    exact ⟨hPlen, hopenedAll j c, hfwAll j c, hretAll j c, hgen⟩
  obtain ⟨_, _, hgenSorts, hgenWF, _, _, _, _⟩ := hgen
  have hjs := hgenSorts j
  have hgcOf := (hjs.2.2.2.2 c gc hgc).2
  obtain ⟨_, hexLen, _, hihMap, hihSpec⟩ := hgcOf
  have hgenIdsNd : (genBinderIdsG syn.genP syn.genSorts).Nodup := hgenWF.1
  have hgenP_len : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hP_len : syn.P.length = bev.fe.np := by
    rw [bev.np_eq]; exact hPlen
  have hfl : gc.fields.length = ev.nf := by
    have h1 := hexLen
    simp only [List.length_ofFn] at h1
    rw [← h1, ← bev.dims_ctor j c]
  have hctorsLen := hjs.2.2.2.1
  have hciLt : c.val < (syn.genSorts j).ctors.length := by rw [hctorsLen]; exact c.isLt
  have hgcGet : (syn.genSorts j).ctors[c.val]'hciLt = gc := by
    rw [List.getElem?_eq_getElem hciLt] at hgc; cases hgc; rfl
  have hgcWF := (hgenWF.2.2 j).2.2 ⟨c.val, hciLt⟩
  dsimp only at hgcWF
  have hgcGet' : (syn.genSorts j).ctors[(⟨c.val, hciLt⟩ : Fin (syn.genSorts j).ctors.length)] = gc := hgcGet
  rw [hgcGet'] at hgcWF
  -- Nodup of `syn.genP.map Prod.fst ++ gc.fields.map Prod.fst` (sublist of `genBinderIdsG`)
  have hmemC : gc ∈ (syn.genSorts j).ctors := hgcGet ▸ List.getElem_mem hciLt
  have hsubPF : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).Nodup :=
    hgenIdsNd.sublist (genBinderIdsG_sublist_ctor hmemC (List.sublist_append_left _ _))
  have hmapEq : gc.ihs.map (fun ih => ih.field.val) = ev.recFields.map Fin.val := by
    have hrangeEq : (List.finRange ev.nf).map Fin.val = List.range ev.nf :=
      List.ext_getElem (by simp) (by intro i _ _; simp)
    rw [hihMap, hfl, ← hrangeEq, CtorEv.recFields]
    have hfiltMap : ∀ (p : Nat → Bool), (∀ x : Fin ev.nf, p x.val = ev.isRec x) →
        ∀ (l : List (Fin ev.nf)), (l.map Fin.val).filter p = (l.filter fun g => ev.isRec g).map Fin.val := by
      intro p hp l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons, hp x]
        cases ev.isRec x
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [↓reduceIte, List.map_cons, ih]
    apply hfiltMap
    intro x
    have hnfEq : ev.nf = (syn.fields j c).length := bev.dims_ctor j c
    have hxLt : x.val < (syn.fields j c).length := by have h2 := x.isLt; omega
    have hget : (List.ofFn (syn.exits j c))[x.val]? = some (syn.exits j c ⟨x.val, hxLt⟩) := by
      rw [List.getElem?_eq_getElem (by simp [hxLt]), List.getElem_ofFn]
    rw [hget]
    have hexR := bev.reads.2.2.1 j c ⟨x.val, hxLt⟩
    dsimp only at hexR
    have hxEx : (bev.ctor j c).exit ⟨x.val, x.isLt⟩ = ev.exit x := rfl
    rw [hxEx] at hexR
    dsimp only [CtorEv.isRec]
    cases h1 : syn.exits j c ⟨x.val, hxLt⟩ <;> cases h2 : ev.exit x
    · rfl
    · rw [h1, h2] at hexR; exact False.elim hexR
    · rw [h1, h2] at hexR; exact False.elim hexR
    · rfl
  refine ⟨?_, ?_⟩
  · have := congrArg List.length hmapEq
    simp only [List.length_map] at this; exact this
  · intro k ih g
    have hihLen : gc.ihs.length = ev.recFields.length := by
      have := congrArg List.length hmapEq; simp only [List.length_map] at this; exact this
    have hfieldVal : ih.field.val = g.val := by
      have h1 : (gc.ihs.map (fun h => h.field.val))[k.val]'(by simp [hihLen, k.isLt]) =
          (ev.recFields.map Fin.val)[k.val]'(by simp [k.isLt]) := by simp [hmapEq]
      simpa [ih, g] using h1
    refine ⟨hfieldVal, ?_⟩
    have hgRec : ev.isRec g = true := ev.recFields_get_isRec k
    have hnfEq : ev.nf = (syn.fields j c).length := bev.dims_ctor j c
    have hgLt : g.val < (syn.fields j c).length := by have h2 := g.isLt; omega
    have hexRd := bev.reads.2.2.1 j c ⟨g.val, hgLt⟩
    dsimp only at hexRd
    have hihMem : ih ∈ gc.ihs := List.getElem_mem _
    obtain ⟨t, indices, shape, hexSome, htVal, hshSome, hdT, hhdT, hopShape⟩ := hihSpec ih hihMem
    have hexGet : (List.ofFn (syn.exits j c))[ih.field.val]? = some (syn.exits j c ⟨g.val, hgLt⟩) := by
      rw [hfieldVal, List.getElem?_eq_getElem (by simp [hgLt]), List.getElem_ofFn]
    rw [hexGet, Option.some.injEq] at hexSome
    rw [hexSome] at hexRd
    cases hexEv : ev.exit g with
    | ordinary _ _ =>
      simp [CtorEv.isRec, hexEv] at hgRec
    | recursive arity Δ t' κ hΔ hκ =>
      have hgEx : (bev.ctor j c).exit ⟨g.val, g.isLt⟩ =
          .recursive arity Δ t' κ hΔ hκ := hexEv
      rw [hgEx] at hexRd
      obtain ⟨hargsEq, ht'Eq, hargsRd, hidxRd⟩ := hexRd
      have htEq : ih.target = t' := Fin.ext (by cases t <;> exact htVal.trans ht'Eq)
      have hihWF := hgcWF.2.2.2.2 ih hihMem
      have hargsLen : ih.args.length = arity := by
        have hsh0 := hihWF.1
        have hcf : c.val < ctorsOfT syn.outss j.val := c.isLt
        have hgf : ih.field.val < (syn.fields j c).length := by rw [hfieldVal]; exact hgLt
        simp only [hcf, hgf, ↓reduceDIte] at hsh0
        have hfeq : (⟨ih.field.val, hgf⟩ : Fin (syn.fields j c).length) = ⟨g.val, hgLt⟩ := Fin.ext hfieldVal
        rw [hfeq, hexSome, Option.some.injEq] at hsh0
        exact hsh0.symm.trans hargsEq
      have hidxLen : ih.indices.length = bev.fe.nidx t' := by
        rw [bev.dims_idx t', ← htEq]; exact hihWF.2.2.1
      refine ⟨htEq, hargsLen, hidxLen, ?_⟩
      -- Unpack `shape` from `hshSome`:
      rw [hfieldVal, List.getElem?_eq_getElem (by simp [hgLt]), List.getElem_ofFn] at hshSome
      simp only [hexSome, Option.some.injEq] at hshSome
      rw [Option.map_eq_some_iff] at hshSome
      obtain ⟨hdT', hhdT', rfl⟩ := hshSome
      have hhdEq : hdT = hdT' := by
        cases t <;>
        · dsimp only at htVal hhdT'
          rw [← htVal] at hhdT'
          have h1 : Option.map (fun x => OpenTermH.const x (List.map ULevel.param syn.universes))
              (famHead b syn ih.target.val) = some hdT := hhdT
          rw [h1] at hhdT'
          exact Option.some.inj hhdT'
      cases hhdEq
      -- Now `hopShape` is `openPis (bindRaw false (P ++ fields.take g) (bindRaw false args (hdT.apps (vars P ++ indices)))) (vars genP ++ vars (gc.fields.take g)) = some (bindRaw false ih.args (hdT.apps (vars genP ++ ih.indices)))`!
      have hfw := hfwAll ⟨g.val, hgLt⟩
      have hsynArgCl : ∀ a ∈ syn.args j c ⟨g.val, hgLt⟩, a.2.ClosedAt 0 := by
        have h1 := openTerm_closedAt_fieldWalk P hfw.1 (hopened.2.2.2.2.2.2.1 _ (List.getElem_mem hgLt))
        exact h1.1
      have hsynIdxCl : ∀ e ∈ indices, e.ClosedAt 0 := by
        have h1 := openTerm_closedAt_fieldWalk P hfw.1 (hopened.2.2.2.2.2.2.1 _ (List.getElem_mem hgLt))
        have hexit := hfw.2.1
        rw [hexSome] at hexit
        obtain ⟨_, _, hspT, _, _⟩ := hexit
        intro e he
        exact (openTerm_closedAt_spine h1.2).2 e (by rw [hspT]; exact List.mem_append_right _ he)
      have hhdTConst : ∃ hd0, hdT = OpenTermH.const hd0 (List.map ULevel.param syn.universes) := by
        simp only [Option.map_eq_some_iff] at hhdT
        obtain ⟨hd0, _, rfl⟩ := hhdT; exact ⟨hd0, rfl⟩
      obtain ⟨hd0, rfl⟩ := hhdTConst
      have hcast0 : ∀ {n : Nat} (xs : List Nat),
          (fun y => (localMapT xs n y).map (Fin.castAdd 0)) = localMapT xs n := by
        intro n xs; funext y; cases localMapT xs n y <;> rfl
      have hidxFr : ∀ e ∈ indices, ∀ z, e.freeIn z = true → z ∈ syn.P.map Prod.fst ++
          ((syn.fields j c).take g.val).map Prod.fst ++ (syn.args j c ⟨g.val, hgLt⟩).map Prod.fst := by
        intro e he z hz
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hiIdx : i < bev.fe.nidx t' := by
          have hexit := hfw.2.1; rw [hexSome] at hexit
          obtain ⟨_, _, _, hlenIdx, _⟩ := hexit
          cases t <;> (dsimp only at ht'Eq hlenIdx; rw [bev.dims_idx t', ← ht'Eq, ← hlenIdx]; exact hi)
        exact freeIn_mem_of_reads_localMapT (d := 0) (by rw [hcast0]; exact (hidxRd ⟨i, hiIdx⟩ hi).1) z hz
      have hvarsEq : OpenTermH.vars syn.genP ++ OpenTermH.vars (gc.fields.take ih.field.val) =
          (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst).map (OpenTermH.free (Hd := GenHead)) := by
        rw [hfieldVal, List.map_append, List.map_map, List.map_map]; rfl
      rw [hvarsEq] at hopShape
      have hxsLlen : (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst).length =
          bev.fe.np + g.val := by
        have hgLe : g.val ≤ gc.fields.length := by have := g.isLt; omega
        simp [hgenP_len, Nat.min_eq_left hgLe]
      have hxsRlen : (syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst).length =
          bev.fe.np + g.val := by
        simp [hP_len, Nat.min_eq_left hgLt.le]
      have ⟨hargDomEq, hargBodyEq⟩ := recShape_openPis_abstractRev hopShape
        (by rw [hxsLlen, ← hxsRlen, List.length_append, List.length_map, List.length_map])
        (hsubPF.sublist (List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _))))
        (by rw [hargsLen, hargsEq]) trivial (fun _ => rfl) hsynArgCl hsynIdxCl
        (fun i hi z hz => freeIn_mem_of_reads_localMapT (d := 0)
          (by rw [hcast0]; exact (hargsRd ⟨i, by omega⟩ hi).1) z hz)
        hidxFr
      have hsubPFArgs : (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
          ih.args.map Prod.fst).Nodup := by
        rw [List.append_assoc]
        refine hgenIdsNd.sublist (genBinderIdsG_sublist_ctor hmemC ?_)
        apply List.Sublist.append (List.Sublist.map _ (List.take_sublist _ _))
        exact (List.sublist_append_left _ _).trans
          (sublist_flatMap_of_mem (fun h => h.args.map Prod.fst ++ [h.ihId]) hihMem)
      have hsynArgNd : (syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst ++
          (syn.args j c ⟨g.val, hgLt⟩).map Prod.fst).Nodup := hfw.2.2.1
      have hfwPriv := openTerm_privLevelsOk_fieldWalk hfw.1 (hprivOkAll.1 _ (List.getElem_mem hgLt))
      constructor
      · -- `ih.args`
        intro i
        have hiIh : i.val < ih.args.length := by rw [hargsLen]; exact i.isLt
        have hiSyn : i.val < (syn.args j c ⟨g.val, hgLt⟩).length := by omega
        exact reads_ihArg_of_abstractRev hiIh hiSyn (hargDomEq i.val hiIh (by simp [hiSyn]))
          (binderScopeG_closedAt hihWF.2.1 _ (List.getElem_mem hiIh)) hsubPFArgs hsynArgNd
          (by rw [hxsLlen]) (by rw [hxsRlen]) (hsynArgCl _ (List.getElem_mem hiSyn))
          (hfwPriv.1 _ (List.getElem_mem hiSyn)) (hargsRd i hiSyn).1
      · -- `ih.indices`
        intro i
        have hiIh : i.val < ih.indices.length := by rw [hidxLen]; exact i.isLt
        have hiSyn : i.val < indices.length := by
          have hexit := hfw.2.1; rw [hexSome] at hexit
          obtain ⟨_, _, _, hlenIdx, _⟩ := hexit
          cases t <;> (dsimp only at ht'Eq hlenIdx; rw [hlenIdx, ht'Eq, ← bev.dims_idx t']; exact i.isLt)
        have hpriv : privLevelsOk blockLs (indices[i.val]'hiSyn) := by
          have hexit := hfw.2.1; rw [hexSome] at hexit
          obtain ⟨_, _, hspT, _, _⟩ := hexit
          have h2 := (openTerm_privLevelsOk_spine_iff.mp hfwPriv.2).2
          rw [hspT] at h2
          exact h2 _ (List.mem_append_right _ (List.getElem_mem hiSyn))
        exact reads_ihIndex_of_abstractRev rfl (by simp [OpenTermH.vars, hgenP_len, hP_len])
          hargBodyEq hiIh hiSyn (scopedG_closedAt (hihWF.2.2.2 _ (List.getElem_mem hiIh)))
          hsubPFArgs hsynArgNd (by rw [List.length_append, hxsLlen, List.length_map, hargsLen])
          (by rw [List.length_append, hxsRlen, List.length_map, hargsEq])
          (hsynIdxCl _ (List.getElem_mem hiSyn)) hpriv (hidxRd i hiSyn).1

/-- `GenCtorOfT` reading bridge: transfers `FieldReadsT`, `ReturnReadsT`, and `ExitReadsT`
from `(syn.P, syn.fields, syn.args, syn.ret)` to `(syn.genP, gc.fields, gc.resultIndices, gc.ihs)`. -/
theorem genCtor_reads_spec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts j).ctors[c.val]? = some gc) :
    let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
    let ev := bev.ctor j c
    let blockLs := syn.universes.map ULevel.param
    (∃ hfl : gc.fields.length = ev.nf,
      ∀ g : Fin ev.nf,
        ∃ ft : OpenTerm, (gc.fields[g.val]'(by rw [hfl]; exact g.isLt)).2 = OpenTerm.toGen ft ∧
          ft.ClosedAt 0 ∧ privLevelsOk blockLs ft ∧
          Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
            (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g g.isLt.le))
            (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst) (bev.fe.np + g.val))
            (OpenTerm.close bev.priv ft) (teleAt ev.Φ g)) ∧
    (∃ hri : gc.resultIndices.length = bev.fe.nidx j,
      ∀ i : Fin (bev.fe.nidx j),
        ∃ it : OpenTerm, gc.resultIndices[i.val]'(by rw [hri]; exact i.isLt) = OpenTerm.toGen it ∧
          it.ClosedAt 0 ∧ privLevelsOk blockLs it ∧
          Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
            (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ))
            (localMapT (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) (bev.fe.np + ev.nf))
            (OpenTerm.close bev.priv it) (ev.is i)) ∧
    (∃ hih : gc.ihs.length = ev.recFields.length,
      ∀ k : Fin ev.recFields.length,
        let ih := gc.ihs[k.val]'(by rw [hih]; exact k.isLt)
        let g := ev.recFields[k]
        ih.field.val = g.val ∧
        match ev.exit g with
        | .ordinary _ _ => False
        | .recursive arity Δ t' κ _ _ =>
          ih.target = t' ∧
          ∃ (hargsLen : ih.args.length = arity) (hidxLen : ih.indices.length = bev.fe.nidx t'),
            (∀ i : Fin arity,
              ∃ at' : OpenTerm, (ih.args[i.val]'(by rw [hargsLen]; exact i.isLt)).2 = OpenTerm.toGen at' ∧
                at'.ClosedAt 0 ∧ privLevelsOk blockLs at' ∧
                Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
                  (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                    teleTake ev.Φ g g.isLt.le ++ teleTake Δ i i.isLt.le))
                  (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                    (ih.args.take i.val).map Prod.fst) (bev.fe.np + g.val + i.val))
                  (OpenTerm.close bev.priv at') (teleAt Δ i)) ∧
            (∀ i : Fin (bev.fe.nidx t'),
              ∃ it' : OpenTerm, ih.indices[i.val]'(by rw [hidxLen]; exact i.isLt) = OpenTerm.toGen it' ∧
                it'.ClosedAt 0 ∧ privLevelsOk blockLs it' ∧
                Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
                  (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                    teleTake ev.Φ g g.isLt.le ++ Δ))
                  (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                    ih.args.map Prod.fst) (bev.fe.np + g.val + arity))
                  (OpenTerm.close bev.priv it') (κ i))) := by
  intro ρexp ev blockLs
  have hprivOkAll := syn_ctor_privLevelsOk hlay j c
  have ⟨hPlen, hopened, _, hretLay, hgen⟩ :
      syn.P.length = b.params ∧
      OpenedCtorT syn.unaryGadgets syn.binaryGadgets (syn.expandedRoot j c)
        syn.P (syn.ctorParams j c) (syn.fields j c) (syn.unannotated j c) (syn.ret j c) ∧
      (∀ g, FieldWalkAtT P.rows syn.unaryGadgets syn.binaryGadgets b syn.registry
        (syn.universes.map ULevel.param) syn.P syn.arity
        (((syn.fields j c).take g.val).map Prod.fst)
        (recIdsBeforeT (syn.fields j c) (syn.exits j c) g.val)
        ((syn.fields j c)[g]).2 (syn.args j c g) (syn.tails j c g) (syn.exits j c g)) ∧
      (∃ hd idx, memberHeadT b syn.registry j.val = some hd ∧
        (syn.ret j c).spine = (.const hd (syn.universes.map ULevel.param), OpenTermH.vars syn.P ++ idx) ∧
        idx.length = syn.arity j.val ∧
        ∀ i ∈ idx, OpenTerm.mentions ((b.types.map fun t => SessionHead.name t.sig.name) ++
          List.ofFn (fun a : Fin syn.registry.length => SessionHead.priv a.val)) i = false ∧
          ∀ y ∈ recIdsBeforeT (syn.fields j c) (syn.exits j c) (syn.fields j c).length,
            i.freeIn y = false) ∧
      GenRestoreOK P.rows b syn rs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hPlen, _, _, hopenedAll, hfwAll, hretAll, hgen, _, _, _⟩ := hlay
    exact ⟨hPlen, hopenedAll j c, hfwAll j c, hretAll j c, hgen⟩
  obtain ⟨_, _, hgenSorts, hgenWF, _, _, _, _⟩ := hgen
  have hjs := hgenSorts j
  have hgcOf := (hjs.2.2.2.2 c gc hgc).2
  obtain ⟨⟨own, written, stripped, ret, hownIds, hrootEq, hws, hstripEq, hd, hhd, hretSp⟩,
    hexLen, _, _, _⟩ := hgcOf
  have hgenIdsNd : (genBinderIdsG syn.genP syn.genSorts).Nodup := hgenWF.1
  have hgenP_len : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hP_len : syn.P.length = bev.fe.np := by
    rw [bev.np_eq]; exact hPlen
  have hfl : gc.fields.length = ev.nf := by
    have h1 := hexLen
    simp only [List.length_ofFn] at h1
    rw [← h1, ← bev.dims_ctor j c]
  have hctorsLen := hjs.2.2.2.1
  have hciLt : c.val < (syn.genSorts j).ctors.length := by rw [hctorsLen]; exact c.isLt
  have hgcGet : (syn.genSorts j).ctors[c.val]'hciLt = gc := by
    rw [List.getElem?_eq_getElem hciLt] at hgc; cases hgc; rfl
  have hgcWF := (hgenWF.2.2 j).2.2 ⟨c.val, hciLt⟩
  dsimp only at hgcWF
  have hgcGet' : (syn.genSorts j).ctors[(⟨c.val, hciLt⟩ : Fin (syn.genSorts j).ctors.length)] = gc := hgcGet
  rw [hgcGet'] at hgcWF
  -- Nodup of `syn.genP.map Prod.fst ++ gc.fields.map Prod.fst` (sublist of `genBinderIdsG`)
  have hmemC : gc ∈ (syn.genSorts j).ctors := hgcGet ▸ List.getElem_mem hciLt
  have hsubPF : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).Nodup :=
    hgenIdsNd.sublist (genBinderIdsG_sublist_ctor hmemC (List.sublist_append_left _ _))
  have hsynPFNd : (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst).Nodup := hopened.2.2.2.2.1
  -- Root equality gives literal `abstractRev` equality on `(own ++ written, ret)` vs `(ctorParams ++ fields, syn.ret)`!
  have hownLen : own.length = (syn.ctorParams j c).length := by
    have h1 := congrArg List.length hownIds
    have h2 := congrArg List.length hopened.1
    simp only [List.length_map] at h1 h2
    omega
  have hwrLen : written.length = (syn.fields j c).length := by
    have h1 := hws.length_eq
    have h2 := congrArg List.length hstripEq
    simp only [List.length_map] at h2
    rw [h1, h2, hfl, bev.dims_ctor j c]
  have hbindEq : OpenTermH.bindRaw false (own ++ written) ret =
      OpenTermH.bindRaw false (syn.ctorParams j c ++ syn.fields j c) (syn.ret j c) := by
    rw [OpenTermH.bindRaw_append, OpenTermH.bindRaw_append, ← hrootEq, ← hopened.2.1]
  have hbindEq' : (OpenTermH.bindRaw false (own ++ written) ret).abstractRev [] 0 =
      (OpenTermH.bindRaw false (syn.ctorParams j c ++ syn.fields j c) (syn.ret j c)).abstractRev [] 0 :=
    hbindEq
  have ⟨hdomAbsEq, hretAbsEq⟩ := OpenTermH.bindRaw_eq_abstractRev false
    (by simp [hownLen, hwrLen]) hbindEq'
  have hwrIds : written.map Prod.fst = gc.fields.map Prod.fst := by
    rw [← hstripEq, List.map_map]
    apply List.ext_getElem (by simp [hws.length_eq])
    intro i h1 h2
    simp only [List.getElem_map, Function.comp_def, OpenBinderT.toGen]
    exact ((List.forall₂_iff_get.mp hws).2 i (by simpa using h1) (by simpa using h2)).1
  refine ⟨⟨hfl, fun g => ?_⟩, ⟨?_, ?_⟩, genCtor_reads_ihs P b syn bev hlay j c gc hgc⟩
  · -- 1. `gc.fields`
    have hgStrip : g.val < stripped.length := by
      have h := congrArg List.length hstripEq; simp only [List.length_map] at h; omega
    have hgWr : g.val < written.length := by rw [hws.length_eq]; exact hgStrip
    have hgF : g.val < (syn.fields j c).length := by rw [← bev.dims_ctor j c]; exact g.isLt
    let ft : OpenTerm := (stripped[g.val]'hgStrip).2
    have hftEq : (gc.fields[g.val]'(by rw [hfl]; exact g.isLt)).2 = OpenTerm.toGen ft := by
      have h1 : gc.fields[g.val]'(by rw [hfl]; exact g.isLt) = (stripped[g.val]'hgStrip).toGen := by
        simp [← hstripEq]
      rw [h1]; rfl
    have hftCl : ft.ClosedAt 0 := by
      have hclG : (gc.fields[g.val]'(by rw [hfl]; exact g.isLt)).2.ClosedAt 0 :=
        binderScopeG_closedAt hgcWF.1 _ (List.getElem_mem _)
      rw [hftEq] at hclG
      exact (closedAt_mapHead_iff SessionHead.toGen).mp hclG
    -- `UnannotatesT.abstractRev` + `UnannotatesT.det` gives literal equality of `abstractRev` with `syn.unannotated`!
    have hdomG := hdomAbsEq (own.length + g.val) (by simp; omega) (by simp; omega)
    have hLdom : ((own ++ written)[own.length + g.val]'(by simp; omega)).2 = (written[g.val]'hgWr).2 := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    have hRdom : ((syn.ctorParams j c ++ syn.fields j c)[own.length + g.val]'(by simp; omega)).2 =
        ((syn.fields j c)[g.val]'hgF).2 := by
      rw [List.getElem_append_right (by omega)]; simp [hownLen]
    have hLids : ([] ++ ((own ++ written).take (own.length + g.val)).map Prod.fst) =
        syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst := by
      rw [List.nil_append, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        List.map_append, hownIds]
      congr 1
      have hsub : own.length + g.val - own.length = g.val := by omega
      rw [hsub, List.map_take, hwrIds, ← List.map_take]
    have hRids : ([] ++ ((syn.ctorParams j c ++ syn.fields j c).take (own.length + g.val)).map Prod.fst) =
        syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst := by
      rw [List.nil_append, List.take_append, List.take_of_length_le (by omega),
        List.map_append, hopened.1]
      congr 1; simp [hownLen]
    rw [hLdom, hRdom, hLids, hRids] at hdomG
    have hun1 : UnannotatesT syn.unaryGadgets syn.binaryGadgets (written[g.val]'hgWr).2 ft :=
      ((List.forall₂_iff_get.mp hws).2 g.val hgWr hgStrip).2
    have hun2 : UnannotatesT syn.unaryGadgets syn.binaryGadgets ((syn.fields j c)[g.val]'hgF).2
        ((syn.unannotated j c)[g.val]'(by rw [hopened.2.2.1]; exact hgF)) :=
      hopened.2.2.2.1 ⟨g.val, hgF⟩ (by rw [hopened.2.2.1]; exact hgF)
    have hAbsStripEq : ft.abstractRev (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst) 0 =
        ((syn.unannotated j c)[g.val]'(by rw [hopened.2.2.1]; exact hgF)).abstractRev
          (syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst) 0 :=
      UnannotatesT.det (hun1.abstractRev) (hdomG ▸ hun2.abstractRev)
    have hftPriv : privLevelsOk blockLs ft :=
      privLevelsOk_of_abstractRev_eq hAbsStripEq (hprivOkAll.2.1 _ (List.getElem_mem _))
    have hfr := (bev.reads.2.1 j c ⟨g.val, hgF⟩).2
    obtain ⟨hu, hfrRd⟩ := hfr
    have huCl : ((syn.unannotated j c)[g.val]'hu).ClosedAt 0 :=
      openTerm_closedAt_unannotates (hopened.2.2.2.1 ⟨g.val, hgF⟩ hu)
        (hopened.2.2.2.2.2.2.1 _ (List.getElem_mem hgF))
    have hndL : (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst).Nodup :=
      hsubPF.sublist (List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _)))
    have hndR : (syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst).Nodup :=
      hsynPFNd.sublist (List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _)))
    have hlenL : (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst).length = bev.fe.np + g.val := by
      simp [hgenP_len, Nat.min_eq_left (by omega : g.val ≤ gc.fields.length)]
    have hlenR : (syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst).length = bev.fe.np + g.val := by
      simp [hP_len, Nat.min_eq_left (by omega : g.val ≤ (syn.fields j c).length)]
    exact ⟨ft, hftEq, hftCl, hftPriv,
      reads_of_abstractRev_eq hndL hndR hlenL hlenR hftCl huCl hAbsStripEq hfrRd.1⟩
  · -- 2a. `gc.resultIndices.length = bev.fe.nidx j`
    rw [bev.dims_idx j]; exact hgcWF.2.1
  · -- 2b. `gc.resultIndices` readings
    intro i
    have hriLen : gc.resultIndices.length = bev.fe.nidx j := by rw [bev.dims_idx j]; exact hgcWF.2.1
    have hiGc : i.val < gc.resultIndices.length := by rw [hriLen]; exact i.isLt
    have hLids : [] ++ (own ++ written).map Prod.fst = syn.genP.map Prod.fst ++ gc.fields.map Prod.fst := by
      rw [List.nil_append, List.map_append, hownIds, hwrIds]
    have hRids : [] ++ (syn.ctorParams j c ++ syn.fields j c).map Prod.fst =
        syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst := by
      rw [List.nil_append, List.map_append, hopened.1]
    rw [hLids, hRids] at hretAbsEq
    have hretSpO : (OpenTerm.toGen ret).spine = (hd, OpenTermH.vars syn.genP ++ gc.resultIndices) := hretSp
    have hretSpMap := openTerm_toGen_spine ret
    have hretArgsEq : ret.spine.2.map OpenTerm.toGen = OpenTermH.vars syn.genP ++ gc.resultIndices := by
      have := congrArg Prod.snd (hretSpMap.symm.trans hretSpO); exact this
    have hretSpLen : ret.spine.2.length = bev.fe.np + gc.resultIndices.length := by
      have := congrArg List.length hretArgsEq
      simp only [List.length_map, List.length_append, OpenTermH.vars, hgenP_len] at this; exact this
    let it : OpenTerm := ret.spine.2[bev.fe.np + i.val]'(by omega)
    have hitEq : gc.resultIndices[i.val]'hiGc = OpenTerm.toGen it := by
      have hget : (ret.spine.2.map OpenTerm.toGen)[bev.fe.np + i.val]'(by simp; omega) =
          (OpenTermH.vars syn.genP ++ gc.resultIndices)[bev.fe.np + i.val]'(by simp [OpenTermH.vars, hgenP_len]; omega) := by
        simp [hretArgsEq]
      rw [List.getElem_map, List.getElem_append_right (by simp [OpenTermH.vars, hgenP_len])] at hget
      simpa [OpenTermH.vars, hgenP_len] using hget.symm
    have hitCl : it.ClosedAt 0 := by
      have hclG : (gc.resultIndices[i.val]'hiGc).ClosedAt 0 :=
        scopedG_closedAt (hgcWF.2.2.1 _ (List.getElem_mem hiGc))
      rw [hitEq] at hclG
      exact (closedAt_mapHead_iff SessionHead.toGen).mp hclG
    -- Compare spine of `hretAbsEq` at index `bev.fe.np + i.val`:
    have hspAbs := congrArg (fun e => e.spine.2) hretAbsEq
    rw [OpenTermH.abstractRev_spine, OpenTermH.abstractRev_spine] at hspAbs
    dsimp only at hspAbs
    obtain ⟨hdR, idxR, _, hretRSp, hidxRLen, _⟩ := hretLay
    have hretRDrop : (syn.ret j c).spine.2.drop b.params = idxR := by
      rw [hretRSp]; simp [OpenTermH.vars, hPlen]
    have hrr := bev.reads.2.2.2.1 j c i
    obtain ⟨hiR, hrrRd⟩ := hrr
    have hsynRetSpLen : (syn.ret j c).spine.2.length = bev.fe.np + idxR.length := by
      rw [hretRSp]; simp [OpenTermH.vars, hP_len]
    have hiIdx : i.val < idxR.length := by rw [hidxRLen, ← bev.dims_idx j]; exact i.isLt
    have hIdxAbsEq : it.abstractRev (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) 0 =
        (((syn.ret j c).spine.2.drop b.params)[i.val]'hiR).abstractRev
          (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) 0 := by
      have hgi : (ret.spine.2.map (·.abstractRev (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) 0))[bev.fe.np + i.val]'(by simp; omega) =
          ((syn.ret j c).spine.2.map (·.abstractRev (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) 0))[bev.fe.np + i.val]'(by simp [hsynRetSpLen]; omega) := by
        simp [hspAbs]
      simp only [List.getElem_map] at hgi
      have hdropGet : ((syn.ret j c).spine.2.drop b.params)[i.val]'hiR =
          (syn.ret j c).spine.2[bev.fe.np + i.val]'(by simp [hsynRetSpLen]; omega) := by
        rw [List.getElem_drop]
        congr 1; exact congrArg (· + i.val) bev.np_eq.symm
      rw [hdropGet]; exact hgi
    have hitPriv : privLevelsOk blockLs it :=
      privLevelsOk_of_abstractRev_eq hIdxAbsEq
        ((openTerm_privLevelsOk_spine_iff.mp hprivOkAll.2.2).2 _ (List.mem_of_mem_drop (List.getElem_mem hiR)))
    have hretRCl : (((syn.ret j c).spine.2.drop b.params)[i.val]'hiR).ClosedAt 0 :=
      (openTerm_closedAt_spine hopened.2.2.2.2.2.2.2).2 _ (List.mem_of_mem_drop (List.getElem_mem hiR))
    have hlenL : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).length = bev.fe.np + ev.nf := by
      simp [hgenP_len, hfl]
    have hlenR : (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst).length = bev.fe.np + ev.nf := by
      simp [hP_len, ← bev.dims_ctor j c]; rfl
    exact ⟨it, hitEq, hitCl, hitPriv,
      reads_of_abstractRev_eq hsubPF hsynPFNd hlenL hlenR hitCl hretRCl hIdxAbsEq hrrRd.1⟩

end GenCtorExtract

/-! ### 3b. Restoration soundness (`RestoreSound`) -/

section RestoreSound

/-! #### `localTeleEmbed` -/

/-- Embeds `Ξ.toCtx` variables (`Fin m`) back into `Ξ` variables (`Fin n`), skipping `snocLet`s. -/
def localTeleEmbed {ζ : Sigs} {ℓ : Nat} : ∀ {n m : Nat}, LocalContext ζ ℓ n m → Ren m n
  | _, _, .nil => Fin.elim0
  | _, _, .snocVar Ξ _ => Ren.lift (localTeleEmbed Ξ)
  | _, _, .snocLet Ξ _ _ => fun w => (localTeleEmbed Ξ w).castSucc

theorem localTeleEmbed_letSubst {ζ : Sigs} {ℓ : Nat} :
    ∀ {n m : Nat} (Ξ : LocalContext ζ ℓ n m) (w : Var m),
      Ξ.letSubst (localTeleEmbed Ξ w) = .var w
  | _, _, .nil, w => w.elim0
  | _, _, .snocVar Ξ _, w => by
    cases w using Fin.lastCases with
    | last =>
      simp only [localTeleEmbed, LocalContext.letSubst, Ren.lift_last, Subst.lift_last]
    | cast w =>
      simp only [localTeleEmbed, LocalContext.letSubst, Ren.lift_castSucc, Subst.lift_castSucc,
        localTeleEmbed_letSubst Ξ w]
      simp only [Expr.wk, Expr.wkFrom_var, w.isLt, ↓reduceIte]
  | _, _, .snocLet Ξ _ _, w => by
    simp only [localTeleEmbed, LocalContext.letSubst, Subst.extend_castSucc]
    exact localTeleEmbed_letSubst Ξ w

theorem expr_rename_localTeleEmbed_subst {ζ : Sigs} {ℓ n m : Nat}
    (Ξ : LocalContext ζ ℓ n m) (e : Expr ζ ℓ m) :
    (e.rename (localTeleEmbed Ξ)).subst Ξ.letSubst = e := by
  rw [Expr.rename_subst]
  have hEq : Ξ.letSubst.precomp (localTeleEmbed Ξ) = Subst.id :=
    funext fun w => localTeleEmbed_letSubst Ξ w
  rw [hEq, Expr.subst_id]

/-! #### `shiftAt`, general `substMany`, `reads_shift`, and `reads_substMany_open` -/

/-- Shift bound variables `≥ d` up by `n` inside an `OpenTermH`. -/
def OpenTermH.shiftAt {Hd : Type} (n d : Nat) (e : OpenTermH Hd) : OpenTermH Hd :=
  e.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d

theorem OpenTermH.shiftAt_zero {Hd : Type} (n : Nat) (e : OpenTermH Hd) :
    e.shiftAt n 0 = e.shift n := rfl

theorem OpenTermH.shiftAt_zero_add {Hd : Type} :
    ∀ (d : Nat) (e : OpenTermH Hd), e.shiftAt 0 d = e := by
  intro d e; induction e generalizing d with
  | bound i => simp [OpenTermH.shiftAt, OpenTermH.mapVars]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 => exact congrArg₂ OpenTermH.app (ih1 d) (ih2 d)
  | lam _ _ ih1 ih2 => exact congrArg₂ OpenTermH.lam (ih1 d) (ih2 (d + 1))
  | pi _ _ ih1 ih2 => exact congrArg₂ OpenTermH.pi (ih1 d) (ih2 (d + 1))
  | letE t v b ih1 ih2 ih3 =>
    change OpenTermH.letE (t.shiftAt 0 d) (v.shiftAt 0 d) (b.shiftAt 0 (d + 1)) = _
    rw [ih1 d, ih2 d, ih3 (d + 1)]
  | proj _ _ _ ih => exact congrArg (OpenTermH.proj _ _) (ih d)

/-- Shift bound variables `≥ d` up by `n` inside a closed `Term`. -/
def Term.shiftAt (n d : Nat) : Term → Term
  | .bound i => .bound (if i < d then i else i + n)
  | .free y => .free y
  | .sort l => .sort l
  | .const c us => .const c us
  | .app f a => .app (f.shiftAt n d) (a.shiftAt n d)
  | .lam t b => .lam (t.shiftAt n d) (b.shiftAt n (d + 1))
  | .pi t b => .pi (t.shiftAt n d) (b.shiftAt n (d + 1))
  | .letE t v b => .letE (t.shiftAt n d) (v.shiftAt n d) (b.shiftAt n (d + 1))
  | .proj o i s => .proj o i (s.shiftAt n d)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

theorem GenTerm.toTerm?_shiftAt {n : Nat} :
    ∀ {g : GenTerm} {d : Nat},
      GenTerm.toTerm? (g.shiftAt n d) = (GenTerm.toTerm? g).map (Term.shiftAt n d)
  | .bound _, _ => rfl
  | .free _, _ => rfl
  | .sort _, _ => rfl
  | .const (.name _) _, _ => rfl
  | .const (.privFam _) _, _ | .const (.privCtor _ _) _, _ | .const (.privRec _) _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl
  | .app f a, d => by
    change (GenTerm.toTerm? (f.shiftAt n d)).bind (fun tf =>
      (GenTerm.toTerm? (a.shiftAt n d)).bind fun ta => some (Term.app tf ta)) = _
    rw [toTerm?_shiftAt (g := f), toTerm?_shiftAt (g := a)]
    simp only [GenTerm.toTerm?, Bind.bind, pure]
    cases GenTerm.toTerm? f <;> cases GenTerm.toTerm? a <;> rfl
  | .lam t b, d => by
    change (GenTerm.toTerm? (t.shiftAt n d)).bind (fun tt =>
      (GenTerm.toTerm? (b.shiftAt n (d + 1))).bind fun tb => some (Term.lam tt tb)) = _
    rw [toTerm?_shiftAt (g := t), toTerm?_shiftAt (g := b)]
    simp only [GenTerm.toTerm?, Bind.bind, pure]
    cases GenTerm.toTerm? t <;> cases GenTerm.toTerm? b <;> rfl
  | .pi t b, d => by
    change (GenTerm.toTerm? (t.shiftAt n d)).bind (fun tt =>
      (GenTerm.toTerm? (b.shiftAt n (d + 1))).bind fun tb => some (Term.pi tt tb)) = _
    rw [toTerm?_shiftAt (g := t), toTerm?_shiftAt (g := b)]
    simp only [GenTerm.toTerm?, Bind.bind, pure]
    cases GenTerm.toTerm? t <;> cases GenTerm.toTerm? b <;> rfl
  | .letE t v b, d => by
    change (GenTerm.toTerm? (t.shiftAt n d)).bind (fun tt =>
      (GenTerm.toTerm? (v.shiftAt n d)).bind fun tv =>
      (GenTerm.toTerm? (b.shiftAt n (d + 1))).bind fun tb => some (Term.letE tt tv tb)) = _
    rw [toTerm?_shiftAt (g := t), toTerm?_shiftAt (g := v), toTerm?_shiftAt (g := b)]
    simp only [GenTerm.toTerm?, Bind.bind, pure]
    cases GenTerm.toTerm? t <;> cases GenTerm.toTerm? v <;> cases GenTerm.toTerm? b <;> rfl
  | .proj (.name _) _ s, d => by
    change (GenTerm.toTerm? (s.shiftAt n d)).bind (fun ts => some (Term.proj _ _ ts)) = _
    rw [toTerm?_shiftAt (g := s)]
    simp only [GenTerm.toTerm?, Bind.bind, pure]
    cases GenTerm.toTerm? s <;> rfl
  | .proj (.privFam _) _ _, _ | .proj (.privCtor _ _) _ _, _ | .proj (.privRec _) _ _, _ => rfl

theorem OpenTermH.shiftAt_substMany_cancel {Hd : Type} {vs : List (OpenTermH Hd)} :
    ∀ {d c : Nat} (v : OpenTermH Hd),
      (v.shiftAt (d + vs.length) c).substMany vs (d + c) = v.shiftAt d c := by
  intro d c v
  induction v generalizing c with
  | bound i =>
    simp only [OpenTermH.shiftAt, OpenTermH.substMany, OpenTermH.mapVars]
    by_cases h1 : i < c
    · have h2 : i < d + c := by omega
      simp [h1, h2]
    · have h2 : ¬ i + (d + vs.length) < d + c := by omega
      have h3 : ¬ i + (d + vs.length) - (d + c) < vs.length := by omega
      simp only [h1, ↓reduceIte, h2, h3, ↓reduceDIte]
      congr 1; omega
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 => exact congrArg₂ OpenTermH.app (ih1 (c := c)) (ih2 (c := c))
  | lam _ _ ih1 ih2 =>
    have h2 := ih2 (c := c + 1)
    rw [show d + (c + 1) = (d + c) + 1 by omega] at h2
    exact congrArg₂ OpenTermH.lam (ih1 (c := c)) h2
  | pi _ _ ih1 ih2 =>
    have h2 := ih2 (c := c + 1)
    rw [show d + (c + 1) = (d + c) + 1 by omega] at h2
    exact congrArg₂ OpenTermH.pi (ih1 (c := c)) h2
  | letE t v b ih1 ih2 ih3 =>
    have h3 := ih3 (c := c + 1)
    rw [show d + (c + 1) = (d + c) + 1 by omega] at h3
    change OpenTermH.letE
      ((t.shiftAt (d + vs.length) c).substMany vs (d + c))
      ((v.shiftAt (d + vs.length) c).substMany vs (d + c))
      ((b.shiftAt (d + vs.length) (c + 1)).substMany vs (d + c + 1)) = _
    rw [ih1 (c := c), ih2 (c := c), h3]; rfl
  | proj _ _ _ ih => exact congrArg (OpenTermH.proj _ _) (ih (c := c))

theorem OpenTermH.substMany_cons_general {Hd : Type} (v : OpenTermH Hd) (vs : List (OpenTermH Hd)) :
    ∀ (d : Nat) (t : OpenTermH Hd),
      t.substMany (v :: vs) d = (t.substOne v (d + vs.length)).substMany vs d := by
  intro d t
  induction t generalizing d with
  | bound i =>
    simp only [OpenTermH.substMany, OpenTermH.substOne, OpenTermH.mapVars, List.length_cons]
    by_cases h1 : i < d
    · have h1' : i < d + vs.length := by omega
      simp [h1, h1', OpenTermH.mapVars]
    · by_cases h2 : i - d < vs.length
      · have hlt : i < d + vs.length := by omega
        have hlt2 : i - d < vs.length + 1 := by omega
        have hidx : vs.length + 1 - 1 - (i - d) = (vs.length - 1 - (i - d)) + 1 := by omega
        simp only [h1, hlt, h2, hlt2, ↓reduceDIte, ↓reduceIte, OpenTermH.mapVars]
        congr 1; simp only [hidx, List.getElem_cons_succ]
      · by_cases h3 : i = d + vs.length
        · subst h3
          have hlt2 : d + vs.length - d < vs.length + 1 := by omega
          have hidx : vs.length + 1 - 1 - (d + vs.length - d) = 0 := by omega
          have hnotlt : ¬ d + vs.length < d + vs.length := Nat.lt_irrefl _
          simp only [h1, hlt2, hnotlt, ↓reduceDIte, ↓reduceIte]
          change ((v :: vs)[vs.length + 1 - 1 - (d + vs.length - d)]'(by simp)).shift d =
            (v.shift (d + vs.length)).substMany vs d
          simp only [hidx, List.getElem_cons_zero]
          have hcan := OpenTermH.shiftAt_substMany_cancel (vs := vs) (d := d) (c := 0) v
          simpa only [OpenTermH.shiftAt_zero, Nat.add_zero] using hcan.symm
        · have hnotlt1 : ¬ i - d < vs.length + 1 := by omega
          have hnotlt2 : ¬ i < d + vs.length := by omega
          have hnotlt3 : ¬ i - 1 < d := by omega
          have hnotlt4 : ¬ i - 1 - d < vs.length := by omega
          simp only [h1, hnotlt1, hnotlt2, h3, hnotlt3, hnotlt4, ↓reduceDIte, ↓reduceIte,
            OpenTermH.mapVars]
          congr 1; omega
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 => exact congrArg₂ OpenTermH.app (ih1 d) (ih2 d)
  | lam _ _ ih1 ih2 =>
    have h2 := ih2 (d + 1)
    rw [show d + 1 + vs.length = d + vs.length + 1 by omega] at h2
    exact congrArg₂ OpenTermH.lam (ih1 d) h2
  | pi _ _ ih1 ih2 =>
    have h2 := ih2 (d + 1)
    rw [show d + 1 + vs.length = d + vs.length + 1 by omega] at h2
    exact congrArg₂ OpenTermH.pi (ih1 d) h2
  | letE ty val body ih1 ih2 ih3 =>
    have h3 := ih3 (d + 1)
    rw [show d + 1 + vs.length = d + vs.length + 1 by omega] at h3
    change OpenTermH.letE (ty.substMany (v :: vs) d) (val.substMany (v :: vs) d) (body.substMany (v :: vs) (d + 1)) = _
    rw [ih1 d, ih2 d, h3]; rfl
  | proj _ _ _ ih => exact congrArg (OpenTermH.proj _ _) (ih d)

theorem instLamsT_of_hasLeadBinders_general :
    ∀ {vs : List GenTerm} {t body : GenTerm},
      OpenTermH.hasLeadBinders true vs.length t body →
      instLamsT t vs = some (body.substMany vs 0)
  | [], t, body, h => by subst h; simp [instLamsT, OpenTermH.substMany_nil]
  | v :: vs, t, body, ⟨A, B, ht, hB⟩ => by
    simp only [↓reduceIte] at ht; subst ht
    simp only [instLamsT]
    have hB' := OpenTermH.hasLeadBinders_substOne (v := v) (d := 0) hB
    rw [Nat.zero_add] at hB'
    rw [instLamsT_of_hasLeadBinders_general hB', OpenTermH.substMany_cons_general, Nat.zero_add]

/-- General shifting of `Reads` across a `LocalTeleSubst` (no `ClosedAt` assumption). -/
theorem reads_shift {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a : Nat} {φ_base : Nat → Option (Var a)} :
    ∀ {t : Term} {depth d m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (a + d) m₁}
      {Ξ₂ : LocalContext ζ ps.length (a + depth + d) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {e : Expr ζ ps.length (a + d)} {T : Expr ζ ps.length m₁},
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂
        (fun v : Var (a + d) => .var (Ren.liftN (Fin.castAdd depth) d v)) τ →
      Reads E .all ρ ps hnd Ξ₁
        (fun y => (φ_base y).map (Fin.castAdd d)) t e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads E .all ρ ps hnd Ξ₂
        (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v)))
        (t.shiftAt depth d)
        (e.rename (Ren.liftN (Fin.castAdd depth) d)) := by
  have hRenSubst : ∀ {p q : Nat} (r : Ren p q) (x : Expr ζ ps.length p),
      x.subst (fun v => .var (r v)) = x.rename r := fun r x => by
    rw [← Expr.subst_id (e := x.rename r), Expr.rename_subst]; rfl
  have hLiftRen : ∀ (depth d : Nat),
      (Subst.lift fun v : Var (a + d) =>
        (Expr.var (Ren.liftN (Fin.castAdd depth) d v) : Expr ζ ps.length (a + depth + d))) =
      (fun v : Var (a + (d + 1)) => .var (Ren.liftN (Fin.castAdd depth) (d + 1) v)) := by
    intro depth d; funext v; cases v using Fin.lastCases with
    | last =>
      rw [Subst.lift_last]
      exact congrArg Expr.var (Ren.lift_last _).symm
    | cast v =>
      rw [Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename.var]
      exact congrArg Expr.var ((Ren.wkFrom_of_lt _ (Ren.liftN (Fin.castAdd depth) d v).isLt).trans
        (Ren.lift_castSucc _ v).symm)
  have hRenLiftCast : ∀ {p q : Nat} (r : Ren p q) (k : Nat) (v : Fin p),
      Ren.liftN r k (v.castAdd k) = (r v).castAdd k := by
    intro p q r k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v; change (Ren.liftN r k).lift (v.castAdd k).castSucc = _
      rw [Ren.lift_castSucc, ih v]; rfl
  have hRenLiftNat : ∀ {p q : Nat} (r : Ren p q) (k : Nat) (j : Fin k),
      Ren.liftN r k (Fin.natAdd p j) = Fin.natAdd q j := by
    intro p q r k; induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j; cases j using Fin.lastCases with
      | last =>
        have h1 : Fin.natAdd p (Fin.last k) = Fin.last (p + k) := Fin.ext (by simp)
        have h2 : Fin.natAdd q (Fin.last k) = Fin.last (q + k) := Fin.ext (by simp)
        change (Ren.liftN r k).lift (Fin.natAdd p (Fin.last k)) = _
        rw [h1, h2, Ren.lift_last]
      | cast j =>
        have h1 : Fin.natAdd p j.castSucc = (Fin.natAdd p j).castSucc := Fin.ext (by simp)
        change (Ren.liftN r k).lift (Fin.natAdd p j.castSucc) = _
        rw [h1, Ren.lift_castSucc, ih j]; exact Fin.ext (by simp)
  intro t
  induction t with
  | bound i =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T _ _ hrd _
    cases hrd with
    | bound hlt =>
      simp only [Term.shiftAt, Expr.rename.var]
      by_cases hid : i < d
      · simp only [hid, ↓reduceIte]
        have hv : (⟨a + d - 1 - i, by omega⟩ : Var (a + d)) =
            Fin.natAdd a ⟨d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        rw [hv, hRenLiftNat]
        have hv2 : Fin.natAdd (a + depth) (⟨d - 1 - i, by omega⟩ : Fin d) =
            ⟨a + depth + d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        rw [hv2]; exact .bound (by omega)
      · simp only [hid, ↓reduceIte]
        have hv : (⟨a + d - 1 - i, by omega⟩ : Var (a + d)) =
            Fin.castAdd d ⟨a + d - 1 - i, by omega⟩ := Fin.ext rfl
        rw [hv, hRenLiftCast]
        have hv2 : Fin.castAdd d (Fin.castAdd depth (⟨a + d - 1 - i, by omega⟩ : Fin a)) =
            ⟨a + depth + d - 1 - (i + depth), by omega⟩ := Fin.ext (by simp; omega)
        rw [hv2]; exact .bound (by omega)
  | free y =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T _ _ hrd _
    cases hrd with
    | free hφ =>
      cases hy : φ_base y with
      | none => change Option.map _ (φ_base y) = _ at hφ; rw [hy] at hφ; cases hφ
      | some v =>
        simp only [hy, Option.map_some, Option.some.injEq] at hφ
        subst hφ
        simp only [Term.shiftAt, Expr.rename.var, hRenLiftCast]
        exact .free (by rw [hy]; rfl)
  | sort l =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _; cases hrd with | sort hu => exact .sort hu
  | const c us =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | const hls hhd => rw [Expr.wkClosed_rename]; exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | natLit hl => rw [Expr.wkClosed_rename]; exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | strLit hl => rw [Expr.wkClosed_rename]; exact .strLit hl
  | app f arg ihf iha =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hΓ₁ hsub hf hfTy) (iha hΓ₁ hsub ha haTy)
  | lam ty b iht ihb =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ_base y).map (Fin.castAdd d)) =
          (fun y => (φ_base y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v))) =
          (fun y => (φ_base y).map (fun v => Fin.castAdd (d + 1) (Fin.castAdd depth v))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .lam (iht hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbTy
  | pi ty b iht ihb =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ_base y).map (Fin.castAdd d)) =
          (fun y => (φ_base y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v))) =
          (fun y => (φ_base y).map (fun v => Fin.castAdd (d + 1) (Fin.castAdd depth v))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .pi (iht hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbSort
  | letE ty v b iht ihv ihb =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      rw [hLiftRen, hRenSubst, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ_base y).map (Fin.castAdd d)) =
          (fun y => (φ_base y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ_base y).map (fun v => Fin.castAdd d (Fin.castAdd depth v))) =
          (fun y => (φ_base y).map (fun v => Fin.castAdd (d + 1) (Fin.castAdd depth v))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .letE (iht hΓ₁ hsub ht htSort) (ihv hΓ₁ hsub hv hvTy) ?_
      rw [hlift2]
      exact ihb (d := d + 1) hΓ₁ hsub' hb hbSub
  | proj o i s ihs =>
    intro depth d m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [← hRenSubst, canonicalProjTerm_subst]
      rw [canonicalProjTerm_subst] at hty
      obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
      have hsty2 := hsty.substitution hsub.ctx_wf
      have hcomm : ∀ x : Expr ζ ps.length (a + d),
          (x.subst Ξ₁.letSubst).subst τ = (x.rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · x) (funext hsub.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).rename (Ren.liftN (Fin.castAdd depth) d)).subst Ξ₂.letSubst) hi.elim := by
        rw [Expr.subst_ind]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      have hhs := ihs hΓ₁ hsub hs hsTy
      simpa only [hRenSubst, Term.shiftAt] using
        Reads.proj hco hdec huniq hlt hfi hhs hsty2 (fun _ => trivial) hgp

/-- Simultaneous substitution on `Reads` for `OpenTermH.substMany` on a `NoFree` open tree,
into an arbitrary `LocalTele` `Ξ_base` with open arguments `rs` (no `ClosedAt 0` required). -/
theorem reads_substMany_open {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a m_base np_c : Nat} {Ξ_base : LocalContext ζ ps.length a m_base}
    (hΞ_base : E[Ξ_base.toCtx] ⊢ ok)
    {φ_base : Nat → Option (Var a)}
    {rs : List GenTerm} {ts : List Term} (hrsLen : rs.length = np_c)
    (hrsTerm : List.Forall₂ (fun g t => GenTerm.toTerm? g = some t) rs ts)
    {δ : Subst ζ ps.length np_c a}
    (hrsRd : ∀ q : Fin np_c,
      Reads E .all ρ ps hnd Ξ_base φ_base
        (ts[q.val]'(by rw [← hrsTerm.length_eq, hrsLen]; exact q.isLt)) (δ q))
    (hrsTy : ∀ q : Fin np_c, ∃ Tq : Expr ζ ps.length m_base, E[Ξ_base.toCtx] ⊢ (δ q).subst Ξ_base.letSubst : Tq) :
    ∀ {g : GenTerm} {t₀ : Term} {depth m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (np_c + depth) m₁}
      {Ξ₂ : LocalContext ζ ps.length (a + depth) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {τ_base : Subst ζ ps.length m_base m₂}
      {e : Expr ζ ps.length (np_c + depth)} {T : Expr ζ ps.length m₁},
      GenTerm.toTerm? g = some t₀ →
      (∀ y, g.freeIn y = false) →
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂ (δ.liftN depth) τ →
      LocalTeleSubst E Ξ_base Ξ₂ (fun v => .var (Fin.castAdd depth v)) τ_base →
      Reads E .all ρ ps hnd Ξ₁ (fun _ => none) t₀ e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      ∃ t' : Term, GenTerm.toTerm? (g.substMany rs depth) = some t' ∧
        Reads E .all ρ ps hnd Ξ₂ (fun y => (φ_base y).map (Fin.castAdd depth)) t'
          (e.subst (δ.liftN depth)) := by
  have htsLen : ts.length = np_c := hrsTerm.length_eq.symm.trans hrsLen
  have hget : ∀ q : Fin np_c,
      GenTerm.toTerm? (rs[q.val]'(by omega)) = some (ts[q.val]'(by omega)) := fun q =>
    (List.forall₂_iff_get.mp hrsTerm).2 q.val (by omega) (by omega)
  intro g
  induction g with
  | bound i =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ _ _ _ hbase hrd _
    cases ht₀; cases hrd with
    | bound hlt =>
      simp only [OpenTermH.substMany, OpenTermH.mapVars]
      by_cases h1 : i < depth
      · simp only [h1, ↓reduceDIte, GenTerm.toTerm?, Option.some.injEq]
        refine ⟨.bound i, rfl, ?_⟩
        have hv1 : (⟨np_c + depth - 1 - i, by omega⟩ : Var (np_c + depth)) =
            Fin.natAdd np_c ⟨depth - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        change Reads _ _ _ _ _ _ _ _ ((δ.liftN depth) ⟨np_c + depth - 1 - i, by omega⟩)
        rw [hv1, Subst.liftN_var]
        have hv2 : Fin.natAdd a (⟨depth - 1 - i, by omega⟩ : Fin depth) =
            ⟨a + depth - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        rw [hv2]; exact .bound (by omega)
      · have h2 : i - depth < rs.length := by omega
        simp only [h1, h2, ↓reduceDIte]
        let q : Fin np_c := ⟨rs.length - 1 - (i - depth), by omega⟩
        have htq := hget q
        have hshiftTerm : GenTerm.toTerm? ((rs[q.val]'(by omega)).shift depth) =
            some ((ts[q.val]'(by omega)).shiftAt depth 0) := by
          rw [← OpenTermH.shiftAt_zero, GenTerm.toTerm?_shiftAt, htq]; rfl
        refine ⟨(ts[q.val]'(by omega)).shiftAt depth 0, hshiftTerm, ?_⟩
        have hv1 : (⟨np_c + depth - 1 - i, by omega⟩ : Var (np_c + depth)) =
            Fin.castAdd depth q := Fin.ext (by simp [q, hrsLen]; omega)
        change Reads _ _ _ _ _ _ _ _ ((δ.liftN depth) ⟨np_c + depth - 1 - i, by omega⟩)
        rw [hv1, Subst.liftN_castAdd, Expr.wkN_eq_rename]
        have hrenEq : Ren.wkN (n := a) depth = Ren.liftN (Fin.castAdd depth) 0 := by
          funext v; exact Fin.ext (by simp [Ren.wkN, Ren.liftN])
        rw [hrenEq]
        obtain ⟨Tq, hTq⟩ := hrsTy q
        have hcast0 : (fun y => (φ_base y).map (Fin.castAdd 0)) = φ_base := by
          funext y; cases φ_base y <;> rfl
        have hbase' : LocalTeleSubst E Ξ_base Ξ₂
            (fun v : Var (a + 0) => .var (Ren.liftN (Fin.castAdd depth) 0 v)) τ_base := by
          simpa [Ren.liftN] using hbase
        have hres := reads_shift hE (a := a) (φ_base := φ_base)
          (depth := depth) (d := 0) (Ξ₁ := Ξ_base) (Ξ₂ := Ξ₂) (τ := τ_base)
          hΞ_base hbase' (by rw [hcast0]; exact hrsRd q) hTq
        have hφEq : (fun y => (φ_base y).map (fun v => Fin.castAdd 0 (Fin.castAdd depth v))) =
            (fun y => (φ_base y).map (Fin.castAdd depth)) := by
          funext y; cases φ_base y <;> rfl
        simpa [hφEq] using hres
  | free y =>
    intro _ _ _ _ _ _ _ _ _ _ _ hno _ _ _ _ _
    have := hno y; simp [OpenTermH.freeIn] at this
  | sort l =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases ht₀; cases hrd with | sort hu => exact ⟨.sort l, rfl, .sort hu⟩
  | const hd us =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases hd with
    | name n =>
      cases ht₀; cases hrd with
      | const hls hhd =>
        exact ⟨.const n us, rfl, by rw [Expr.wkClosed_subst]; exact .const hls hhd⟩
    | privFam _ | privCtor _ _ | privRec _ => cases ht₀
  | natLit k =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases ht₀; cases hrd with
    | natLit hl => exact ⟨.natLit k, rfl, by rw [Expr.wkClosed_subst]; exact .natLit hl⟩
  | strLit s =>
    intro t₀ _ _ _ _ _ _ _ _ _ ht₀ _ _ _ _ hrd _
    cases ht₀; cases hrd with
    | strLit hl => exact ⟨.strLit s, rfl, by rw [Expr.wkClosed_subst]; exact .strLit hl⟩
  | app f arg ihf iha =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨tf, htf, ta, hta, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      obtain ⟨tf', htf', hrf'⟩ := ihf htf (fun y => (hno y).1) hΓ₁ hsub hbase hf hfTy
      obtain ⟨ta', hta', hra'⟩ := iha hta (fun y => (hno y).2) hΓ₁ hsub hbase ha haTy
      exact ⟨.app tf' ta', by
        change (GenTerm.toTerm? (f.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (arg.substMany rs depth)).bind fun y => some (Term.app x y)) = _
        rw [htf', hta']; rfl,
        .app hrf' hra'⟩
  | lam ty b iht ihb =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨td, htd, tb, htb, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, htSort2⟩
      have hbase' := hbase.wkRight (t'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftNone : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftBase : liftFree (fun y => (φ_base y).map (Fin.castAdd depth)) =
          (fun y => (φ_base y).map (Fin.castAdd (depth + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hliftNone] at hb
      obtain ⟨td', htd', hrd'⟩ := iht htd (fun y => (hno y).1) hΓ₁ hsub hbase ht htSort
      obtain ⟨tb', htb', hrb'⟩ := ihb (depth := depth + 1) (Ξ₁ := Ξ₁.snocVar t') htb
        (fun y => (hno y).2) (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hbase' hb hbTy
      refine ⟨.lam td' tb', by
        change (GenTerm.toTerm? (ty.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (b.substMany rs (depth + 1))).bind fun y => some (Term.lam x y)) = _
        rw [htd', htb']; rfl,
        .lam hrd' (by rw [hliftBase]; exact hrb')⟩
  | pi ty b iht ihb =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨td, htd, tb, htb, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, htSort2⟩
      have hbase' := hbase.wkRight (t'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftNone : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftBase : liftFree (fun y => (φ_base y).map (Fin.castAdd depth)) =
          (fun y => (φ_base y).map (Fin.castAdd (depth + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hliftNone] at hb
      obtain ⟨td', htd', hrd'⟩ := iht htd (fun y => (hno y).1) hΓ₁ hsub hbase ht htSort
      obtain ⟨tb', htb', hrb'⟩ := ihb (depth := depth + 1) (Ξ₁ := Ξ₁.snocVar t') htb
        (fun y => (hno y).2) (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hbase' hb hbSort
      refine ⟨.pi td' tb', by
        change (GenTerm.toTerm? (ty.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (b.substMany rs (depth + 1))).bind fun y => some (Term.pi x y)) = _
        rw [htd', htb']; rfl,
        .pi hrd' (by rw [hliftBase]; exact hrb')⟩
  | letE ty v b iht ihv ihb =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
    obtain ⟨td, htd, tv, htv, tb, htb, rfl⟩ := ht₀
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      have hbase' := hbase.snocLetRight (t'.subst (δ.liftN depth)) (v'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftNone : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftBase : liftFree (fun y => (φ_base y).map (Fin.castAdd depth)) =
          (fun y => (φ_base y).map (Fin.castAdd (depth + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hliftNone] at hb
      obtain ⟨td', htd', hrd'⟩ := iht htd (fun y => (hno y).1.1) hΓ₁ hsub hbase ht htSort
      obtain ⟨tv', htv', hrv'⟩ := ihv htv (fun y => (hno y).1.2) hΓ₁ hsub hbase hv hvTy
      obtain ⟨tb', htb', hrb'⟩ := ihb (depth := depth + 1) htb (fun y => (hno y).2) hΓ₁ hsub' hbase' hb hbSub
      refine ⟨.letE td' tv' tb', by
        change (GenTerm.toTerm? (ty.substMany rs depth)).bind (fun x =>
          (GenTerm.toTerm? (v.substMany rs depth)).bind fun y =>
          (GenTerm.toTerm? (b.substMany rs (depth + 1))).bind fun z => some (Term.letE x y z)) = _
        rw [htd', htv', htb']; rfl,
        .letE hrd' hrv' (by rw [hliftBase]; exact hrb')⟩
  | proj o i s ihs =>
    intro t₀ depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T ht₀ hno hΓ₁ hsub hbase hrd hty
    cases o with
    | name n =>
      simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht₀
      obtain ⟨ts', hts', rfl⟩ := ht₀
      cases hrd with
      | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
        rw [canonicalProjTerm_subst] at hty ⊢
        obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
        have hsty2 := hsty.substitution hsub.ctx_wf
        have hcomm : ∀ x : Expr ζ ps.length (np_c + depth),
            (x.subst Ξ₁.letSubst).subst τ = (x.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
          intro x
          rw [Expr.subst_subst, Expr.subst_subst]
          exact congrArg (Expr.subst · x) (funext hsub.comm)
        rw [hcomm s'] at hsty2
        have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
            .ind η sSort ls (fun p => ((ps_raw p).subst (δ.liftN depth)).subst Ξ₂.letSubst) hi.elim := by
          rw [Expr.subst_ind]
          congr 1
          · funext p; exact hcomm (ps_raw p)
          · funext j; exact hi.elim j
        rw [hpsEq] at hsty2
        obtain ⟨ts'', hts'', hrs''⟩ := ihs hts' hno hΓ₁ hsub hbase hs hsTy
        exact ⟨.proj n i ts'', by
          change (GenTerm.toTerm? (s.substMany rs depth)).bind (fun x => some (Term.proj n i x)) = _
          rw [hts'']; rfl,
          .proj hco hdec huniq hlt hfi hrs'' hsty2 (fun _ => trivial) hgp⟩
    | privFam _ | privCtor _ _ | privRec _ => cases ht₀

/-! #### `OpenTermH.treeSize` and `restoreExprT` algebra -/

def OpenTermH.treeSize {Hd : Type} : OpenTermH Hd → Nat
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => 1
  | .app f a | .lam f a | .pi f a => f.treeSize + a.treeSize + 1
  | .letE t v b => t.treeSize + v.treeSize + b.treeSize + 1
  | .proj _ _ s => s.treeSize + 1

theorem OpenTermH.treeSize_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) :
    ∀ (e : OpenTermH Hd₁), (e.mapHead f).treeSize = e.treeSize
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app a b => by simp only [OpenTermH.mapHead, OpenTermH.treeSize, treeSize_mapHead f a, treeSize_mapHead f b]
  | .lam a b => by simp only [OpenTermH.mapHead, OpenTermH.treeSize, treeSize_mapHead f a, treeSize_mapHead f b]
  | .pi a b => by simp only [OpenTermH.mapHead, OpenTermH.treeSize, treeSize_mapHead f a, treeSize_mapHead f b]
  | .letE a b c => by
    simp only [OpenTermH.mapHead, OpenTermH.treeSize, treeSize_mapHead f a, treeSize_mapHead f b, treeSize_mapHead f c]
  | .proj _ _ s => by simp only [OpenTermH.mapHead, OpenTermH.treeSize, treeSize_mapHead f s]

theorem OpenTermH.treeSize_spine_lt {Hd : Type} :
    ∀ (e : OpenTermH Hd), ∀ x ∈ e.spine.2, x.treeSize < e.treeSize
  | .app f a, x, hx => by
    simp only [OpenTermH.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · have := treeSize_spine_lt f x h; simp only [OpenTermH.treeSize]; omega
    · simp only [OpenTermH.treeSize]; omega
  | .bound _, _, hx | .free _, _, hx | .sort _, _, hx | .const _ _, _, hx | .lam _ _, _, hx
  | .pi _ _, _, hx | .letE _ _ _, _, hx | .proj _ _ _, _, hx | .natLit _, _, hx | .strLit _, _, hx => by
    simp [OpenTermH.spine] at hx

theorem OpenTermH.treeSize_mapVars_var {Hd : Type}
    {f g : Nat → Nat → OpenTermH Hd}
    (hf : ∀ d i, (f d i).treeSize = 1) (hg : ∀ d x, (g d x).treeSize = 1) :
    ∀ (d : Nat) (e : OpenTermH Hd), (e.mapVars f g d).treeSize = e.treeSize
  | d, .bound i => hf d i
  | d, .free x => hg d x
  | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => rfl
  | d, .app a b => by
    simp only [OpenTermH.mapVars, OpenTermH.treeSize, treeSize_mapVars_var hf hg d a,
      treeSize_mapVars_var hf hg d b]
  | d, .lam a b => by
    simp only [OpenTermH.mapVars, OpenTermH.treeSize, treeSize_mapVars_var hf hg d a,
      treeSize_mapVars_var hf hg (d + 1) b]
  | d, .pi a b => by
    simp only [OpenTermH.mapVars, OpenTermH.treeSize, treeSize_mapVars_var hf hg d a,
      treeSize_mapVars_var hf hg (d + 1) b]
  | d, .letE a b c => by
    simp only [OpenTermH.mapVars, OpenTermH.treeSize, treeSize_mapVars_var hf hg d a,
      treeSize_mapVars_var hf hg d b, treeSize_mapVars_var hf hg (d + 1) c]
  | d, .proj _ _ s => by
    simp only [OpenTermH.mapVars, OpenTermH.treeSize, treeSize_mapVars_var hf hg d s]

theorem OpenTermH.treeSize_abstractAt {Hd : Type} (x d : Nat) (e : OpenTermH Hd) :
    (e.abstractAt x d).treeSize = e.treeSize :=
  OpenTermH.treeSize_mapVars_var (fun _ _ => rfl) (fun _ _ => by split <;> rfl) d e

theorem OpenTermH.treeSize_substOne_free {Hd : Type} (x d : Nat) (e : OpenTermH Hd) :
    (e.substOne (.free x) d).treeSize = e.treeSize :=
  OpenTermH.treeSize_mapVars_var (fun _ _ => by split; rfl; split; rfl; rfl) (fun _ _ => rfl) d e

/-- A `GenTerm` has no private heads (`.privFam`, `.privCtor`, `.privRec`). -/
def genTermNoPriv : GenTerm → Prop
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => True
  | .const (.name _) _ => True
  | .const (.privFam _) _ | .const (.privCtor _ _) _ | .const (.privRec _) _ => False
  | .app f a | .lam f a | .pi f a => genTermNoPriv f ∧ genTermNoPriv a
  | .letE t v b => genTermNoPriv t ∧ genTermNoPriv v ∧ genTermNoPriv b
  | .proj (.name _) _ s => genTermNoPriv s
  | .proj (.privFam _) _ _ | .proj (.privCtor _ _) _ _ | .proj (.privRec _) _ _ => False

theorem genTermNoPriv_iff_toTerm?_isSome :
    ∀ {g : GenTerm}, genTermNoPriv g ↔ (GenTerm.toTerm? g).isSome
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => by simp [genTermNoPriv, GenTerm.toTerm?]
  | .const (.name _) _ => by simp [genTermNoPriv, GenTerm.toTerm?]
  | .const (.privFam _) _ | .const (.privCtor _ _) _ | .const (.privRec _) _ => by
    simp [genTermNoPriv, GenTerm.toTerm?]
  | .app f a => by
    simp only [genTermNoPriv, GenTerm.toTerm?, Bind.bind, pure]
    rw [genTermNoPriv_iff_toTerm?_isSome (g := f), genTermNoPriv_iff_toTerm?_isSome (g := a)]
    cases GenTerm.toTerm? f <;> cases GenTerm.toTerm? a <;> simp
  | .lam t b => by
    simp only [genTermNoPriv, GenTerm.toTerm?, Bind.bind, pure]
    rw [genTermNoPriv_iff_toTerm?_isSome (g := t), genTermNoPriv_iff_toTerm?_isSome (g := b)]
    cases GenTerm.toTerm? t <;> cases GenTerm.toTerm? b <;> simp
  | .pi t b => by
    simp only [genTermNoPriv, GenTerm.toTerm?, Bind.bind, pure]
    rw [genTermNoPriv_iff_toTerm?_isSome (g := t), genTermNoPriv_iff_toTerm?_isSome (g := b)]
    cases GenTerm.toTerm? t <;> cases GenTerm.toTerm? b <;> simp
  | .letE t v b => by
    simp only [genTermNoPriv, GenTerm.toTerm?, Bind.bind, pure]
    rw [genTermNoPriv_iff_toTerm?_isSome (g := t), genTermNoPriv_iff_toTerm?_isSome (g := v),
      genTermNoPriv_iff_toTerm?_isSome (g := b)]
    cases GenTerm.toTerm? t <;> cases GenTerm.toTerm? v <;> cases GenTerm.toTerm? b <;> simp
  | .proj (.name _) _ s => by
    simp only [genTermNoPriv, GenTerm.toTerm?, Bind.bind, pure]
    rw [genTermNoPriv_iff_toTerm?_isSome (g := s)]
    cases GenTerm.toTerm? s <;> simp
  | .proj (.privFam _) _ _ | .proj (.privCtor _ _) _ _ | .proj (.privRec _) _ _ => by
    simp [genTermNoPriv, GenTerm.toTerm?]

theorem restoreExprT_bound (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (i : Nat) :
    restoreExprT P template recName (.bound i) = some (.bound i) := by
  rw [restoreExprT]
  · rfl
  all_goals (intros; contradiction)

theorem restoreExprT_free (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (x : Nat) :
    restoreExprT P template recName (.free x) = some (.free x) := by
  rw [restoreExprT]
  · rfl
  all_goals (intros; contradiction)

theorem restoreExprT_sort (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (l : ULevel) :
    restoreExprT P template recName (.sort l) = some (.sort l) := by
  rw [restoreExprT]
  · rfl
  all_goals (intros; contradiction)

theorem restoreExprT_natLit (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (k : Nat) :
    restoreExprT P template recName (.natLit k) = some (.natLit k) := by
  rw [restoreExprT]
  · rfl
  all_goals (intros; contradiction)

theorem restoreExprT_strLit (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (s : String) :
    restoreExprT P template recName (.strLit s) = some (.strLit s) := by
  rw [restoreExprT]
  · rfl
  all_goals (intros; contradiction)

theorem restoreExprT_lam (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (A b : GenTerm) :
    restoreExprT P template recName (.lam A b) =
      (restoreExprT P template recName A).bind fun A' =>
        (restoreExprT P template recName b).map (.lam A') := by
  rw [restoreExprT]; rfl

theorem restoreExprT_pi (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (A b : GenTerm) :
    restoreExprT P template recName (.pi A b) =
      (restoreExprT P template recName A).bind fun A' =>
        (restoreExprT P template recName b).map (.pi A') := by
  rw [restoreExprT]; rfl

theorem restoreExprT_letE (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (A v b : GenTerm) :
    restoreExprT P template recName (.letE A v b) =
      (restoreExprT P template recName A).bind fun A' =>
        (restoreExprT P template recName v).bind fun v' =>
          (restoreExprT P template recName b).map (.letE A' v') := by
  rw [restoreExprT]; rfl

theorem restoreExprT_proj (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) (n : GenHead) (i : Nat) (x : GenTerm) :
    restoreExprT P template recName (.proj n i x) =
      (restoreExprT P template recName x).map (.proj n i) := by
  rw [restoreExprT]; rfl

theorem restoreExprT_const_spine (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {e : GenTerm} {n : GenHead} {us : List ULevel} {args : List GenTerm}
    (hs : e.spine = (.const n us, args)) :
    restoreExprT P template recName e =
      match recName n, template n with
      | some n', _ => (args.mapM (restoreExprT P template recName)).map (OpenTermH.apps (.const n' us))
      | none, some t =>
        if P.length ≤ args.length then
          (args.mapM (restoreExprT P template recName)).bind fun rs =>
            (instLamsT (OpenTermH.bindRaw true P t) (rs.take P.length)).map
              (OpenTermH.apps · (rs.drop P.length))
        else none
      | none, none =>
        match e with
        | .app f a =>
          (restoreExprT P template recName f).bind fun f' =>
            (restoreExprT P template recName a).map (.app f')
        | x => some x := by
  have hmapM : ∀ (l : List GenTerm) (f : (a : {x // x ∈ l}) → Option GenTerm) (g : GenTerm → Option GenTerm),
      (∀ a, f a = g a.1) → l.attach.mapM f = l.mapM g := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro f g hfg
      simp only [List.attach_cons, List.mapM_cons, Bind.bind, hfg ⟨x, List.mem_cons_self⟩]
      congr 1; funext y
      have hsub : (xs.attach.map (fun ⟨a, h⟩ => ⟨a, List.mem_cons_of_mem x h⟩)).mapM f = xs.mapM g := by
        rw [← ih (fun a => f ⟨a.1, List.mem_cons_of_mem x a.2⟩) g (fun a => hfg _)]
        clear ih hfg
        induction xs.attach with
        | nil => rfl
        | cons z zs ihz =>
          simp only [List.map_cons, List.mapM_cons, Bind.bind, ihz]
      rw [hsub]
  cases e with
  | app f a =>
    rw [restoreExprT]; dsimp only
    split
    · rename_i n' us' args' hsp
      rw [hs] at hsp; cases hsp
      rw [hmapM _ _ (restoreExprT P template recName) (fun _ => rfl)]
      rfl
    · rename_i hnot; exact absurd hs (hnot n us args)
  | const n' us' =>
    simp only [OpenTermH.spine, Prod.mk.injEq, OpenTermH.const.injEq] at hs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    rw [restoreExprT]
    · dsimp only [OpenTermH.spine]
      cases recName n' <;> cases template n' <;> rfl
    all_goals (intros; contradiction)
  | bound _ | free _ | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    simp [OpenTermH.spine] at hs

theorem restoreExprT_app_nonconst (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {f a : GenTerm} (hnc : ∀ n us, f.spine.1 = .const n us → recName n = none ∧ template n = none) :
    restoreExprT P template recName (.app f a) =
      (restoreExprT P template recName f).bind fun f' =>
        (restoreExprT P template recName a).map (.app f') := by
  cases hsp : f.spine with
  | mk hd args =>
    cases hd with
    | const n us =>
      have ⟨hr, ht⟩ := hnc n us (by rw [hsp])
      have hsp' : (OpenTermH.app f a).spine = (.const n us, args ++ [a]) := by
        simp [OpenTermH.spine, hsp]
      rw [restoreExprT_const_spine P template recName hsp', hr, ht]
    | _ =>
      rw [restoreExprT]
      dsimp only
      split
      · rename_i n' us' args' hsp'
        simp [OpenTermH.spine, hsp] at hsp'
      · rfl

theorem restoreExprT_apps_of_head (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {hd : GenTerm} (hhdSp : hd.spine = (hd, []))
    (hnc : ∀ n us, hd = .const n us → recName n = none ∧ template n = none)
    (hhdR : restoreExprT P template recName hd = some hd) :
    ∀ (xs : List GenTerm),
      restoreExprT P template recName (hd.apps xs) =
        (xs.mapM (restoreExprT P template recName)).map (hd.apps ·) := by
  have hspApps : ∀ (g : GenTerm) (ys : List GenTerm),
      (g.apps ys).spine = (g.spine.1, g.spine.2 ++ ys) := by
    intro g ys; induction ys generalizing g with
    | nil => simp [OpenTermH.apps]
    | cons y ys ihy =>
      change (OpenTermH.apps (.app g y) ys).spine = _
      rw [ihy]; simp [OpenTermH.spine, List.append_assoc]
  have happs_append : ∀ (g : GenTerm) (l₁ l₂ : List GenTerm),
      g.apps (l₁ ++ l₂) = (g.apps l₁).apps l₂ := fun g l₁ l₂ => by
    simp [OpenTermH.apps, List.foldl_append]
  intro xs
  induction xs using List.reverseRecOn with
  | nil => simp [OpenTermH.apps, hhdR]
  | append_singleton xs x ih =>
    have happs : hd.apps (xs ++ [x]) = .app (hd.apps xs) x := by
      rw [happs_append]; rfl
    rw [happs, restoreExprT_app_nonconst P template recName (fun n us h => by
      rw [hspApps, hhdSp] at h; exact hnc n us h), ih]
    rw [List.mapM_append]
    simp only [List.mapM_cons, List.mapM_nil, Bind.bind, pure]
    cases xs.mapM (restoreExprT P template recName) with
    | none => rfl
    | some rs =>
      cases restoreExprT P template recName x with
      | none => rfl
      | some rx =>
        simp [OpenTermH.apps]

theorem restoreExprT_eq_of_noPriv (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (hname : ∀ n, template (.name n) = none ∧ recName (.name n) = none) :
    ∀ {e : GenTerm}, genTermNoPriv e → restoreExprT P template recName e = some e := by
  intro e
  induction e with
  | bound i => intro _; exact restoreExprT_bound ..
  | free x => intro _; exact restoreExprT_free ..
  | sort l => intro _; exact restoreExprT_sort ..
  | natLit k => intro _; exact restoreExprT_natLit ..
  | strLit s => intro _; exact restoreExprT_strLit ..
  | const hd us =>
    intro hnp
    cases hd with
    | name n =>
      have ⟨ht, hr⟩ := hname n
      rw [restoreExprT_const_spine P template recName (n := .name n) (us := us) (args := []) rfl, hr, ht]
    | privFam _ | privCtor _ _ | privRec _ => cases hnp
  | app f a ihf iha =>
    intro ⟨hfp, hap⟩
    have hnc : ∀ n us, f.spine.1 = .const n us → recName n = none ∧ template n = none := by
      have hspNp : ∀ {g : GenTerm}, genTermNoPriv g → genTermNoPriv g.spine.1 := by
        intro g; induction g with
        | app g1 _ ih1 _ => intro ⟨h1, _⟩; exact ih1 h1
        | _ => intro h; exact h
      intro n us h
      have h1 := hspNp hfp; rw [h] at h1
      cases n with
      | name nm => exact ⟨(hname nm).2, (hname nm).1⟩
      | privFam _ | privCtor _ _ | privRec _ => cases h1
    rw [restoreExprT_app_nonconst P template recName hnc, ihf hfp, iha hap]; rfl
  | lam t b iht ihb =>
    intro ⟨ht, hb⟩; rw [restoreExprT_lam, iht ht, ihb hb]; rfl
  | pi t b iht ihb =>
    intro ⟨ht, hb⟩; rw [restoreExprT_pi, iht ht, ihb hb]; rfl
  | letE t v b iht ihv ihb =>
    intro ⟨ht, hv, hb⟩; rw [restoreExprT_letE, iht ht, ihv hv, ihb hb]; rfl
  | proj hd i s ihs =>
    intro hnp
    cases hd with
    | name n => rw [restoreExprT_proj, ihs hnp]; rfl
    | privFam _ | privCtor _ _ | privRec _ => cases hnp

/-- Helper: `(v.shiftAt n c).abstractAt x (d + c) = (v.abstractAt x d).shiftAt n c` when `d` shifts past `n`. -/
theorem OpenTermH.shiftAt_abstractAt {Hd : Type} (x n : Nat) :
    ∀ (d c : Nat) (v : OpenTermH Hd),
      (v.shiftAt n c).abstractAt x (d + n + c) = (v.abstractAt x (d + c)).shiftAt n c := by
  intro d c v
  induction v generalizing c with
  | bound i =>
    simp only [OpenTermH.shiftAt, OpenTermH.abstractAt, OpenTermH.mapVars]
  | free y =>
    simp only [OpenTermH.shiftAt, OpenTermH.abstractAt, OpenTermH.mapVars]
    by_cases hyx : y = x
    · subst hyx
      have hnot : ¬ (d + c < c) := by omega
      simp only [↓reduceIte, OpenTermH.mapVars, hnot]
      congr 1; omega
    · simp [hyx, OpenTermH.mapVars]
  | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 => exact congrArg₂ OpenTermH.app (ih1 c) (ih2 c)
  | lam _ _ ih1 ih2 =>
    have h2 := ih2 (c + 1)
    rw [show d + n + (c + 1) = (d + n + c) + 1 by omega, show d + (c + 1) = (d + c) + 1 by omega] at h2
    exact congrArg₂ OpenTermH.lam (ih1 c) h2
  | pi _ _ ih1 ih2 =>
    have h2 := ih2 (c + 1)
    rw [show d + n + (c + 1) = (d + n + c) + 1 by omega, show d + (c + 1) = (d + c) + 1 by omega] at h2
    exact congrArg₂ OpenTermH.pi (ih1 c) h2
  | letE ty val body ih1 ih2 ih3 =>
    have h3 := ih3 (c + 1)
    rw [show d + n + (c + 1) = (d + n + c) + 1 by omega, show d + (c + 1) = (d + c) + 1 by omega] at h3
    change OpenTermH.letE
      ((ty.shiftAt n c).abstractAt x (d + n + c))
      ((val.shiftAt n c).abstractAt x (d + n + c))
      ((body.shiftAt n (c + 1)).abstractAt x (d + n + c + 1)) = _
    rw [ih1 c, ih2 c, h3]; rfl
  | proj _ _ _ ih => exact congrArg (OpenTermH.proj _ _) (ih c)

theorem OpenTermH.substMany_abstractAt {Hd : Type} (x : Nat) (vs : List (OpenTermH Hd)) :
    ∀ {d d' : Nat} {body : OpenTermH Hd},
      body.ClosedAt (d' + vs.length) →
      (∀ y, body.freeIn y = false) →
      (body.substMany vs d').abstractAt x (d + d') =
        body.substMany (vs.map (·.abstractAt x d)) d' := by
  intro d d' body
  induction body generalizing d' with
  | bound i =>
    intro hcl _
    simp only [OpenTermH.ClosedAt] at hcl
    simp only [OpenTermH.substMany, OpenTermH.abstractAt, OpenTermH.mapVars, List.length_map]
    by_cases h1 : i < d'
    · simp [h1, OpenTermH.mapVars]
    · have h2 : i - d' < vs.length := by omega
      simp only [h1, h2, ↓reduceDIte, List.getElem_map]
      rw [← OpenTermH.shiftAt_zero, ← OpenTermH.shiftAt_zero]
      have hsh := OpenTermH.shiftAt_abstractAt x d' d 0 (vs[vs.length - 1 - (i - d')]'(by omega))
      simpa only [Nat.add_zero, OpenTermH.abstractAt] using hsh
  | free y =>
    intro _ hno; have := hno y; simp [OpenTermH.freeIn] at this
  | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
  | app _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    exact congrArg₂ OpenTermH.app (ih1 h1 (fun y => (hno y).1)) (ih2 h2 (fun y => (hno y).2))
  | lam _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    have h2' := ih2 (d' := d' + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2)
      (fun y => (hno y).2)
    rw [show d + (d' + 1) = (d + d') + 1 by omega] at h2'
    exact congrArg₂ OpenTermH.lam (ih1 h1 (fun y => (hno y).1)) h2'
  | pi _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    have h2' := ih2 (d' := d' + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2)
      (fun y => (hno y).2)
    rw [show d + (d' + 1) = (d + d') + 1 by omega] at h2'
    exact congrArg₂ OpenTermH.pi (ih1 h1 (fun y => (hno y).1)) h2'
  | letE ty val body ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    have h3' := ih3 (d' := d' + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3)
      (fun y => (hno y).2)
    rw [show d + (d' + 1) = (d + d') + 1 by omega] at h3'
    change OpenTermH.letE
      ((ty.substMany vs d').abstractAt x (d + d'))
      ((val.substMany vs d').abstractAt x (d + d'))
      ((body.substMany vs (d' + 1)).abstractAt x (d + d' + 1)) = _
    rw [ih1 h1 (fun y => (hno y).1.1), ih2 h2 (fun y => (hno y).1.2), h3']; rfl
  | proj _ _ _ ih =>
    intro h1 hno
    exact congrArg (OpenTermH.proj _ _) (ih h1 hno)

theorem OpenTermH.abstractAt_apps {Hd : Type} (x d : Nat) (f : OpenTermH Hd) (xs : List (OpenTermH Hd)) :
    (f.apps xs).abstractAt x d = (f.abstractAt x d).apps (xs.map (·.abstractAt x d)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    simp only [OpenTermH.apps, List.foldl_cons, List.map_cons]
    exact ih (.app f a)

/-- `restoreExprT` commutes with `abstractAt x d` whenever every template is closed and uses only
free variables from `P`. -/
theorem restoreExprT_abstractAt (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (htpl : ∀ hd t, template hd = some t → t.ClosedAt 0 ∧ ∀ y, t.freeIn y = true → y ∈ P.map Prod.fst) :
    ∀ (k : Nat) (e : GenTerm), e.treeSize ≤ k → ∀ (x d : Nat),
      restoreExprT P template recName (e.abstractAt x d) =
        (restoreExprT P template recName e).map (·.abstractAt x d) := by
  intro k
  induction k with
  | zero =>
    intro e hle; cases e <;> simp [OpenTermH.treeSize] at hle
  | succ k ih =>
    intro e hle x d
    have ihLt : ∀ (a : GenTerm), a.treeSize < e.treeSize → ∀ (d' : Nat),
        restoreExprT P template recName (a.abstractAt x d') =
          (restoreExprT P template recName a).map (·.abstractAt x d') := fun a ha d' =>
      ih a (by omega) x d'
    have hmapM : ∀ (args : List GenTerm), (∀ a ∈ args, a.treeSize < e.treeSize) →
        (args.map (·.abstractAt x d)).mapM (restoreExprT P template recName) =
          (args.mapM (restoreExprT P template recName)).map (List.map (·.abstractAt x d)) := by
      intro args; induction args with
      | nil => intro _; rfl
      | cons a rest ihr =>
        intro hlt
        simp only [List.map_cons, List.mapM_cons, Bind.bind, pure]
        rw [ihLt a (hlt a List.mem_cons_self) d, ihr (fun y hy => hlt y (List.mem_cons_of_mem _ hy))]
        cases restoreExprT P template recName a <;> cases rest.mapM (restoreExprT P template recName) <;> rfl
    by_cases hconst : ∃ n us, e.spine.1 = .const n us
    · obtain ⟨n, us, hhd⟩ := hconst
      have hsp : e.spine = (.const n us, e.spine.2) := Prod.ext hhd rfl
      have hspAbs : (e.abstractAt x d).spine = (.const n us, e.spine.2.map (·.abstractAt x d)) := by
        rw [OpenTermH.abstractAt_spine, hhd]; rfl
      rw [restoreExprT_const_spine P template recName hspAbs,
        restoreExprT_const_spine P template recName hsp]
      cases hrec : recName n with
      | some n' =>
        simp only
        rw [hmapM e.spine.2 (fun a ha => OpenTermH.treeSize_spine_lt e a ha)]
        cases e.spine.2.mapM (restoreExprT P template recName) with
        | none => rfl
        | some rs =>
          simp only [Option.map_some, OpenTermH.abstractAt_apps]; rfl
      | none =>
        cases htm : template n with
        | some t =>
          simp only [List.length_map]
          by_cases hlen : P.length ≤ e.spine.2.length
          · simp only [hlen, ↓reduceIte]
            rw [hmapM e.spine.2 (fun a ha => OpenTermH.treeSize_spine_lt e a ha)]
            cases hm : e.spine.2.mapM (restoreExprT P template recName) with
            | none => rfl
            | some rs =>
              have hrsLen : rs.length = e.spine.2.length := by
                have hgo : ∀ (l₁ l₂ : List GenTerm), l₁.mapM (restoreExprT P template recName) = some l₂ →
                    l₂.length = l₁.length := by
                  intro l₁; induction l₁ with
                  | nil => intro l₂ h; cases h; rfl
                  | cons z zs ihz =>
                    intro l₂ h
                    simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
                    obtain ⟨r, _, rs', hrs', rfl⟩ := h
                    simp [ihz rs' hrs']
                exact hgo e.spine.2 rs hm
              have ⟨htCl, htFr⟩ := htpl n t htm
              have hbodyCl : (t.abstractRev (P.map Prod.fst) 0).ClosedAt P.length := by
                have := OpenTermH.closedAt_abstractRev (xs := P.map Prod.fst) (d := 0) htCl
                simpa using this
              have hbodyFr : ∀ y, (t.abstractRev (P.map Prod.fst) 0).freeIn y = false :=
                OpenTermH.freeIn_abstractRev_false htFr
              have hlead := OpenTermH.hasLeadBinders_bindRaw true P (List.nil : List Nat) t
              simp only [OpenTermH.abstractRev, List.nil_append] at hlead
              have htakeLen : (rs.take P.length).length = P.length := by simp [hrsLen]; omega
              have htakeMapLen : ((rs.map (·.abstractAt x d)).take P.length).length = P.length := by
                simp [hrsLen]; omega
              have hinst1 := instLamsT_of_hasLeadBinders_general (vs := rs.take P.length)
                (by rw [htakeLen]; exact hlead)
              have hinst2 := instLamsT_of_hasLeadBinders_general
                (vs := (rs.map (·.abstractAt x d)).take P.length)
                (by rw [htakeMapLen]; exact hlead)
              simp only [Option.map_some, Option.bind_some, hinst1, hinst2]
              congr 1
              rw [OpenTermH.abstractAt_apps, ← List.map_drop, ← List.map_take]
              congr 1
              have hsm := OpenTermH.substMany_abstractAt x (rs.take P.length) (d := d) (d' := 0)
                (by simpa [htakeLen] using hbodyCl) hbodyFr
              simpa only [Nat.add_zero] using hsm.symm
          · simp [hlen]
        | none =>
          cases e with
          | app f a =>
            change (restoreExprT P template recName (f.abstractAt x d)).bind (fun f' =>
                Option.map (OpenTermH.app f') (restoreExprT P template recName (a.abstractAt x d))) =
              Option.map (fun x_1 => OpenTermH.abstractAt x d x_1)
                ((restoreExprT P template recName f).bind fun f' =>
                  Option.map (OpenTermH.app f') (restoreExprT P template recName a))
            rw [ihLt f (by simp [OpenTermH.treeSize]) d,
              ihLt a (by simp [OpenTermH.treeSize]) d]
            cases restoreExprT P template recName f <;> cases restoreExprT P template recName a <;> rfl
          | const _ _ => rfl
          | bound _ | free _ | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
            simp [OpenTermH.spine] at hhd
    · cases e with
      | bound i =>
        rw [restoreExprT_bound]; simp [OpenTermH.abstractAt, OpenTermH.mapVars, restoreExprT_bound]
      | free y =>
        rw [restoreExprT_free]
        change restoreExprT P template recName (if y = x then .bound d else .free y) =
          some (if y = x then .bound d else .free y)
        split
        · exact restoreExprT_bound ..
        · exact restoreExprT_free ..
      | sort l =>
        rw [restoreExprT_sort]; simp [OpenTermH.abstractAt, OpenTermH.mapVars, restoreExprT_sort]
      | natLit m =>
        rw [restoreExprT_natLit]; simp [OpenTermH.abstractAt, OpenTermH.mapVars, restoreExprT_natLit]
      | strLit s =>
        rw [restoreExprT_strLit]; simp [OpenTermH.abstractAt, OpenTermH.mapVars, restoreExprT_strLit]
      | const n us => exact absurd ⟨n, us, rfl⟩ hconst
      | app f a =>
        have hnc1 : ∀ n us, f.spine.1 = .const n us → recName n = none ∧ template n = none := by
          intro n us hf; exact absurd ⟨n, us, hf⟩ hconst
        have hnc2 : ∀ n us, (f.abstractAt x d).spine.1 = .const n us → recName n = none ∧ template n = none := by
          intro n us hf
          rw [OpenTermH.abstractAt_spine] at hf
          dsimp only at hf
          cases hfs : f.spine.1 with
          | const n' us' => exact absurd ⟨n', us', hfs⟩ hconst
          | free y =>
            rw [hfs] at hf; simp only [OpenTermH.abstractAt, OpenTermH.mapVars] at hf
            split at hf <;> cases hf
          | bound _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
            rw [hfs] at hf; simp [OpenTermH.abstractAt, OpenTermH.mapVars] at hf
        change restoreExprT P template recName (.app (f.abstractAt x d) (a.abstractAt x d)) = _
        rw [restoreExprT_app_nonconst P template recName hnc2,
          restoreExprT_app_nonconst P template recName hnc1,
          ihLt f (by simp [OpenTermH.treeSize]) d,
          ihLt a (by simp [OpenTermH.treeSize]) d]
        cases restoreExprT P template recName f <;> cases restoreExprT P template recName a <;> rfl
      | lam t b =>
        change restoreExprT P template recName (.lam (t.abstractAt x d) (b.abstractAt x (d + 1))) = _
        rw [restoreExprT_lam, restoreExprT_lam,
          ihLt t (by simp [OpenTermH.treeSize]) d,
          ihLt b (by simp [OpenTermH.treeSize]) (d + 1)]
        cases restoreExprT P template recName t <;> cases restoreExprT P template recName b <;> rfl
      | pi t b =>
        change restoreExprT P template recName (.pi (t.abstractAt x d) (b.abstractAt x (d + 1))) = _
        rw [restoreExprT_pi, restoreExprT_pi,
          ihLt t (by simp [OpenTermH.treeSize]) d,
          ihLt b (by simp [OpenTermH.treeSize]) (d + 1)]
        cases restoreExprT P template recName t <;> cases restoreExprT P template recName b <;> rfl
      | letE t v b =>
        change restoreExprT P template recName (.letE (t.abstractAt x d) (v.abstractAt x d) (b.abstractAt x (d + 1))) = _
        rw [restoreExprT_letE, restoreExprT_letE,
          ihLt t (by simp [OpenTermH.treeSize]; omega) d,
          ihLt v (by simp [OpenTermH.treeSize]; omega) d,
          ihLt b (by simp [OpenTermH.treeSize]) (d + 1)]
        cases restoreExprT P template recName t <;>
          cases restoreExprT P template recName v <;>
          cases restoreExprT P template recName b <;> rfl
      | proj o i s =>
        change restoreExprT P template recName (.proj o i (s.abstractAt x d)) = _
        rw [restoreExprT_proj, restoreExprT_proj,
          ihLt s (by simp [OpenTermH.treeSize]) d]
        cases restoreExprT P template recName s <;> rfl

/-- `restoreExprT` commutes with `OpenTermH.bindRaw`: restoring a `bindRaw` telescope restores each
binder domain and the body independently. -/
theorem restoreExprT_bindRaw (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (htpl : ∀ hd t, template hd = some t → t.ClosedAt 0 ∧ ∀ y, t.freeIn y = true → y ∈ P.map Prod.fst)
    (isLam : Bool) :
    ∀ (bs : List (OpenBinderH GenHead)) (body : GenTerm),
      restoreExprT P template recName (OpenTermH.bindRaw isLam bs body) =
        (bs.mapM fun p => (restoreExprT P template recName p.2).map (p.1, ·)).bind fun bs' =>
          (restoreExprT P template recName body).map (OpenTermH.bindRaw isLam bs') := by
  intro bs; induction bs with
  | nil =>
    intro body
    simp only [OpenTermH.bindRaw, List.foldr_nil, List.mapM_nil, pure, Option.bind_some]
    cases restoreExprT P template recName body <;> rfl
  | cons p bs ih =>
    intro body
    simp only [List.mapM_cons, Bind.bind, pure]
    cases isLam
    · change restoreExprT P template recName (.pi p.2 ((OpenTermH.bindRaw false bs body).abstractAt p.1 0)) = _
      rw [restoreExprT_pi, restoreExprT_abstractAt P template recName htpl _ _ (Nat.le_refl _), ih body]
      cases restoreExprT P template recName p.2 with
      | none => rfl
      | some A' =>
        simp only [Option.bind_some, Option.map_some]
        cases bs.mapM (fun q => (restoreExprT P template recName q.2).map (q.1, ·)) with
        | none => rfl
        | some bs' =>
          cases restoreExprT P template recName body with
          | none => rfl
          | some body' => rfl
    · change restoreExprT P template recName (.lam p.2 ((OpenTermH.bindRaw true bs body).abstractAt p.1 0)) = _
      rw [restoreExprT_lam, restoreExprT_abstractAt P template recName htpl _ _ (Nat.le_refl _), ih body]
      cases restoreExprT P template recName p.2 with
      | none => rfl
      | some A' =>
        simp only [Option.bind_some, Option.map_some]
        cases bs.mapM (fun q => (restoreExprT P template recName q.2).map (q.1, ·)) with
        | none => rfl
        | some bs' =>
          cases restoreExprT P template recName body with
          | none => rfl
          | some body' => rfl

theorem restoreExprT_closedAt (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (htpl : ∀ hd t, template hd = some t → t.ClosedAt 0 ∧ ∀ y, t.freeIn y = true → y ∈ P.map Prod.fst) :
    ∀ (k : Nat) {e e' : GenTerm}, e.treeSize ≤ k →
      restoreExprT P template recName e = some e' → ∀ {d : Nat}, e.ClosedAt d → e'.ClosedAt d := by
  have hclApps : ∀ {f : GenTerm} {xs : List GenTerm} {d : Nat},
      f.ClosedAt d → (∀ x ∈ xs, x.ClosedAt d) → (f.apps xs).ClosedAt d := by
    intro f xs d hf hxs
    induction xs generalizing f with
    | nil => exact hf
    | cons x xs ih => exact ih ⟨hf, hxs x List.mem_cons_self⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  have hclSpine : ∀ {e : GenTerm} {d : Nat}, e.ClosedAt d →
      e.spine.1.ClosedAt d ∧ ∀ a ∈ e.spine.2, a.ClosedAt d := by
    intro e d; induction e with
    | app f a ihf _ =>
      intro ⟨hf, ha⟩
      refine ⟨(ihf hf).1, fun x hx => ?_⟩
      simp only [OpenTermH.spine, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact (ihf hf).2 x h
      · exact ha
    | _ => intro h; exact ⟨h, fun _ hx => by cases hx⟩
  have hclShift : ∀ {v : GenTerm} {n d c : Nat}, v.ClosedAt (d + c) → (v.shiftAt n c).ClosedAt (d + n + c) := by
    intro v; induction v with
    | bound i =>
      intro n d c h; simp only [OpenTermH.shiftAt, OpenTermH.mapVars, OpenTermH.ClosedAt] at h ⊢
      split <;> omega
    | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ _ _; trivial
    | app _ _ ih1 ih2 => intro _ _ _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
    | lam _ b ih1 ih2 =>
      intro n d c ⟨h1, h2⟩
      refine ⟨ih1 h1, ?_⟩
      change OpenTermH.ClosedAt _ (b.shiftAt n (c + 1))
      have h2' := ih2 (n := n) (d := d) (c := c + 1) (by simpa [Nat.add_assoc] using h2)
      simpa [Nat.add_assoc] using h2'
    | pi _ b ih1 ih2 =>
      intro n d c ⟨h1, h2⟩
      refine ⟨ih1 h1, ?_⟩
      change OpenTermH.ClosedAt _ (b.shiftAt n (c + 1))
      have h2' := ih2 (n := n) (d := d) (c := c + 1) (by simpa [Nat.add_assoc] using h2)
      simpa [Nat.add_assoc] using h2'
    | letE _ _ b ih1 ih2 ih3 =>
      intro n d c ⟨h1, h2, h3⟩
      refine ⟨ih1 h1, ih2 h2, ?_⟩
      change OpenTermH.ClosedAt _ (b.shiftAt n (c + 1))
      have h3' := ih3 (n := n) (d := d) (c := c + 1) (by simpa [Nat.add_assoc] using h3)
      simpa [Nat.add_assoc] using h3'
    | proj _ _ _ ih => intro _ _ _ h; exact ih h
  have hclSubstMany : ∀ {body : GenTerm} {vs : List GenTerm} {d d' : Nat},
      body.ClosedAt (d' + vs.length) → (∀ v ∈ vs, v.ClosedAt d) →
      (body.substMany vs d').ClosedAt (d + d') := by
    intro body; induction body with
    | bound i =>
      intro vs d d' hcl hvs
      simp only [OpenTermH.ClosedAt] at hcl
      simp only [OpenTermH.substMany, OpenTermH.mapVars]
      by_cases h1 : i < d'
      · simp only [h1, ↓reduceDIte, OpenTermH.ClosedAt]; omega
      · have h2 : i - d' < vs.length := by omega
        simp only [h1, h2, ↓reduceDIte]
        rw [← OpenTermH.shiftAt_zero]
        have hv := hvs (vs[vs.length - 1 - (i - d')]'(by omega)) (List.getElem_mem (by omega))
        simpa only [Nat.add_zero] using hclShift (n := d') (d := d) (c := 0) (by simpa using hv)
    | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ _ _ _; trivial
    | app _ _ ih1 ih2 => intro _ _ _ ⟨h1, h2⟩ hvs; exact ⟨ih1 h1 hvs, ih2 h2 hvs⟩
    | lam _ b ih1 ih2 =>
      intro vs d d' ⟨h1, h2⟩ hvs
      refine ⟨ih1 h1 hvs, ?_⟩
      change OpenTermH.ClosedAt _ (b.substMany vs (d' + 1))
      have h2' := ih2 (d := d) (d' := d' + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2) hvs
      simpa [Nat.add_assoc] using h2'
    | pi _ b ih1 ih2 =>
      intro vs d d' ⟨h1, h2⟩ hvs
      refine ⟨ih1 h1 hvs, ?_⟩
      change OpenTermH.ClosedAt _ (b.substMany vs (d' + 1))
      have h2' := ih2 (d := d) (d' := d' + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2) hvs
      simpa [Nat.add_assoc] using h2'
    | letE _ _ b ih1 ih2 ih3 =>
      intro vs d d' ⟨h1, h2, h3⟩ hvs
      refine ⟨ih1 h1 hvs, ih2 h2 hvs, ?_⟩
      change OpenTermH.ClosedAt _ (b.substMany vs (d' + 1))
      have h3' := ih3 (d := d) (d' := d' + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3) hvs
      simpa [Nat.add_assoc] using h3'
    | proj _ _ _ ih => intro _ _ _ h hvs; exact ih h hvs
  intro k
  induction k with
  | zero => intro e _ hle; cases e <;> simp [OpenTermH.treeSize] at hle
  | succ k ih =>
    intro e e' hle hrest d hcl
    have ihLt : ∀ {a a' : GenTerm}, a.treeSize < e.treeSize →
        restoreExprT P template recName a = some a' → ∀ {d' : Nat}, a.ClosedAt d' → a'.ClosedAt d' :=
      fun {_ _} ha hr {_} h => ih (by omega) hr h
    have hmapCl : ∀ {args rs : List GenTerm},
        (∀ a ∈ args, a.treeSize < e.treeSize) → (∀ a ∈ args, a.ClosedAt d) →
        args.mapM (restoreExprT P template recName) = some rs →
        rs.length = args.length ∧ ∀ r ∈ rs, r.ClosedAt d := by
      intro args; induction args with
      | nil =>
        intro rs _ _ hm; cases hm; exact ⟨rfl, fun _ h => nomatch h⟩
      | cons a rest ihr =>
        intro rs hlt haCl hm
        simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨ra, hra, rs', hrs', rfl⟩ := hm
        have ⟨hlen', hcl'⟩ := ihr (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
          (fun y hy => haCl y (List.mem_cons_of_mem _ hy)) hrs'
        refine ⟨by simp [hlen'], fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ihLt (hlt a List.mem_cons_self) hra (haCl a List.mem_cons_self)
        · exact hcl' r hr'
    by_cases hconst : ∃ n us, e.spine.1 = .const n us
    · obtain ⟨n, us, hhd⟩ := hconst
      have hsp : e.spine = (.const n us, e.spine.2) := Prod.ext hhd rfl
      rw [restoreExprT_const_spine P template recName hsp] at hrest
      have hargsCl : ∀ a ∈ e.spine.2, a.ClosedAt d := fun a ha => (hclSpine hcl).2 a ha
      cases hrec : recName n with
      | some n' =>
        simp only [hrec, Option.map_eq_some_iff] at hrest
        obtain ⟨rs, hrs, rfl⟩ := hrest
        have ⟨_, hrsCl⟩ := hmapCl (fun a ha => OpenTermH.treeSize_spine_lt e a ha) hargsCl hrs
        exact hclApps trivial hrsCl
      | none =>
        cases htm : template n with
        | some t =>
          simp only [hrec, htm] at hrest
          by_cases hlen : P.length ≤ e.spine.2.length
          · simp only [hlen, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
            obtain ⟨rs, hrs, base', hinst, rfl⟩ := hrest
            have ⟨hrsLen, hrsCl⟩ := hmapCl (fun a ha => OpenTermH.treeSize_spine_lt e a ha) hargsCl hrs
            have ⟨htCl, _⟩ := htpl n t htm
            have hbodyCl : (t.abstractRev (P.map Prod.fst) 0).ClosedAt P.length := by
              simpa using OpenTermH.closedAt_abstractRev (xs := P.map Prod.fst) (d := 0) htCl
            have hlead := OpenTermH.hasLeadBinders_bindRaw true P (List.nil : List Nat) t
            simp only [OpenTermH.abstractRev, List.nil_append] at hlead
            have htakeLen : (rs.take P.length).length = P.length := by simp [hrsLen]; omega
            have hinstEq := instLamsT_of_hasLeadBinders_general (vs := rs.take P.length) (by rw [htakeLen]; exact hlead)
            rw [hinstEq] at hinst; cases hinst
            apply hclApps
            · simpa only [Nat.add_zero] using hclSubstMany (d := d) (d' := 0)
                (by simpa [htakeLen] using hbodyCl) (fun v hv => hrsCl v (List.mem_of_mem_take hv))
            · exact fun v hv => hrsCl v (List.mem_of_mem_drop hv)
          · simp [hlen] at hrest
        | none =>
          simp only [hrec, htm] at hrest
          cases e with
          | app f a =>
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
            obtain ⟨f', hf', a', ha', rfl⟩ := hrest
            exact ⟨ihLt (by simp [OpenTermH.treeSize]) hf' hcl.1,
              ihLt (by simp [OpenTermH.treeSize]) ha' hcl.2⟩
          | const _ _ => cases hrest; trivial
          | bound _ | free _ | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
            simp [OpenTermH.spine] at hhd
    · cases e with
      | bound _ => rw [restoreExprT_bound] at hrest; cases hrest; exact hcl
      | free _ => rw [restoreExprT_free] at hrest; cases hrest; trivial
      | sort _ => rw [restoreExprT_sort] at hrest; cases hrest; trivial
      | natLit _ => rw [restoreExprT_natLit] at hrest; cases hrest; trivial
      | strLit _ => rw [restoreExprT_strLit] at hrest; cases hrest; trivial
      | const n us => exact absurd ⟨n, us, rfl⟩ hconst
      | app f a =>
        have hnc : ∀ n us, f.spine.1 = .const n us → recName n = none ∧ template n = none := by
          intro n us hf; exact absurd ⟨n, us, hf⟩ hconst
        rw [restoreExprT_app_nonconst P template recName hnc] at hrest
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
        obtain ⟨f', hf', a', ha', rfl⟩ := hrest
        exact ⟨ihLt (by simp [OpenTermH.treeSize]) hf' hcl.1,
          ihLt (by simp [OpenTermH.treeSize]) ha' hcl.2⟩
      | lam t b =>
        rw [restoreExprT_lam] at hrest
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
        obtain ⟨t', ht', b', hb', rfl⟩ := hrest
        exact ⟨ihLt (by simp [OpenTermH.treeSize]) ht' hcl.1,
          ihLt (by simp [OpenTermH.treeSize]) hb' hcl.2⟩
      | pi t b =>
        rw [restoreExprT_pi] at hrest
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
        obtain ⟨t', ht', b', hb', rfl⟩ := hrest
        exact ⟨ihLt (by simp [OpenTermH.treeSize]) ht' hcl.1,
          ihLt (by simp [OpenTermH.treeSize]) hb' hcl.2⟩
      | letE t v b =>
        rw [restoreExprT_letE] at hrest
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
        obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := hrest
        exact ⟨ihLt (by simp [OpenTermH.treeSize]; omega) ht' hcl.1,
          ihLt (by simp [OpenTermH.treeSize]; omega) hv' hcl.2.1,
          ihLt (by simp [OpenTermH.treeSize]) hb' hcl.2.2⟩
      | proj o i s =>
        rw [restoreExprT_proj] at hrest
        simp only [Option.map_eq_some_iff] at hrest
        obtain ⟨s', hs', rfl⟩ := hrest
        exact ihLt (by simp [OpenTermH.treeSize]) hs' hcl

/-! #### `auxTemplate` reading lemmas -/

theorem closedAt_of_reads_term {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} :
    ∀ {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
      {t : Term} {e : Expr ζ ps.length n},
      Reads E R ρ ps hnd Ξ φ t e → t.toOpen.ClosedAt n := by
  intro n m Ξ φ t e hr
  induction hr with
  | bound hlt => exact hlt
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | pi _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ _ _ _ _ _ _ _ ihs => exact ihs

theorem closedAt_of_close {priv : Nat → Name} :
    ∀ {t : OpenTerm} {d : Nat}, (OpenTerm.close priv t).toOpen.ClosedAt d → t.ClosedAt d := by
  intro t; induction t with
  | bound _ => intro _ h; exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro _ ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro _ h; exact ih h

theorem ofDExpr_freeIn_false :
    ∀ (d : DExpr SessionHead) (y : Nat), (OpenTerm.ofDExpr d).freeIn y = false
  | .bound _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, y => by simp [OpenTerm.ofDExpr, OpenTermH.freeIn, ofDExpr_freeIn_false f y, ofDExpr_freeIn_false a y]
  | .lam t b, y => by simp [OpenTerm.ofDExpr, OpenTermH.freeIn, ofDExpr_freeIn_false t y, ofDExpr_freeIn_false b y]
  | .pi t b, y => by simp [OpenTerm.ofDExpr, OpenTermH.freeIn, ofDExpr_freeIn_false t y, ofDExpr_freeIn_false b y]
  | .letE t v b, y => by
    simp [OpenTerm.ofDExpr, OpenTermH.freeIn, ofDExpr_freeIn_false t y, ofDExpr_freeIn_false v y,
      ofDExpr_freeIn_false b y]
  | .proj _ _ s, y => ofDExpr_freeIn_false s y

theorem openTerm_noPriv_of_reads_none {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} (hnone : ∀ a, ρ.coord (priv a) = none) :
    ∀ {t : OpenTerm} {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
      {e : Expr ζ ps.length n},
      Reads E R ρ ps hnd Ξ φ (OpenTerm.close priv t) e →
      GenTerm.toTerm? t.toGen = some (OpenTerm.close priv t) := by
  intro t; induction t with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => intro _ _ _ _ _ _; rfl
  | const hd us =>
    intro _ _ _ _ _ hr
    cases hd with
    | name _ => rfl
    | priv a =>
      cases hr with
      | const _ hhd =>
        simp [SessionHead.close, Roles.head, hnone a] at hhd
  | app f a ihf iha =>
    intro _ _ _ _ _ hr
    cases hr with
    | app hf ha =>
      change (GenTerm.toTerm? (OpenTerm.toGen f)).bind (fun x =>
        (GenTerm.toTerm? (OpenTerm.toGen a)).bind fun y => some (Term.app x y)) = _
      rw [ihf hf, iha ha]; rfl
  | lam t b iht ihb =>
    intro _ _ _ _ _ hr
    cases hr with
    | lam ht hb =>
      change (GenTerm.toTerm? (OpenTerm.toGen t)).bind (fun x =>
        (GenTerm.toTerm? (OpenTerm.toGen b)).bind fun y => some (Term.lam x y)) = _
      rw [iht ht, ihb hb]; rfl
  | pi t b iht ihb =>
    intro _ _ _ _ _ hr
    cases hr with
    | pi ht hb =>
      change (GenTerm.toTerm? (OpenTerm.toGen t)).bind (fun x =>
        (GenTerm.toTerm? (OpenTerm.toGen b)).bind fun y => some (Term.pi x y)) = _
      rw [iht ht, ihb hb]; rfl
  | letE t v b iht ihv ihb =>
    intro _ _ _ _ _ hr
    cases hr with
    | letE ht hv hb =>
      change (GenTerm.toTerm? (OpenTerm.toGen t)).bind (fun x =>
        (GenTerm.toTerm? (OpenTerm.toGen v)).bind fun y =>
        (GenTerm.toTerm? (OpenTerm.toGen b)).bind fun z => some (Term.letE x y z)) = _
      rw [iht ht, ihv hv, ihb hb]; rfl
  | proj hd idx s ihs =>
    intro _ _ _ _ _ hr
    cases hd with
    | name n =>
      cases hr with
      | proj _ _ _ _ _ hs _ _ _ =>
        change (GenTerm.toTerm? (OpenTerm.toGen s)).bind (fun x => some (Term.proj n idx x)) = _
        rw [ihs hs]; rfl
    | priv a =>
      cases hr with
      | proj hco _ _ _ _ _ _ _ _ =>
        simp [SessionHead.close, hnone a] at hco

theorem openAt_closedAt_freeIn {Hd : Type} {xs : List Nat} :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt (d + xs.length) → (∀ y, t.freeIn y = false) →
      (t.mapVars (fun d' i =>
          if h : d' ≤ i ∧ i - d' < xs.length then .free (xs[xs.length - 1 - (i - d')]'(by omega))
          else .bound i) (fun _ x => .free x) d).ClosedAt d ∧
      ∀ y, (t.mapVars (fun d' i =>
          if h : d' ≤ i ∧ i - d' < xs.length then .free (xs[xs.length - 1 - (i - d')]'(by omega))
          else .bound i) (fun _ x => .free x) d).freeIn y = true → y ∈ xs := by
  intro d t; induction t generalizing d with
  | bound i =>
    intro hcl _
    simp only [OpenTermH.ClosedAt] at hcl
    simp only [OpenTermH.mapVars]
    by_cases h1 : i < d
    · have hnot : ¬ (d ≤ i ∧ i - d < xs.length) := by omega
      simp only [hnot, ↓reduceDIte, OpenTermH.ClosedAt, OpenTermH.freeIn]
      exact ⟨h1, fun _ h => by cases h⟩
    · have hcond : d ≤ i ∧ i - d < xs.length := ⟨by omega, by omega⟩
      rw [dite_eq_left hcond]
      simp only [OpenTermH.ClosedAt, OpenTermH.freeIn, beq_iff_eq]
      exact ⟨trivial, fun y hy => hy ▸ List.getElem_mem (by omega)⟩
  | free y =>
    intro _ hno; have := hno y; simp [OpenTermH.freeIn] at this
  | sort _ | const _ _ | natLit _ | strLit _ =>
    intro _ _; exact ⟨trivial, fun _ h => by cases h⟩
  | app _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    have ⟨hc1, hf1⟩ := ih1 h1 (fun y => (hno y).1)
    have ⟨hc2, hf2⟩ := ih2 h2 (fun y => (hno y).2)
    refine ⟨⟨hc1, hc2⟩, fun y hy => ?_⟩
    simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_true] at hy
    exact hy.elim (hf1 y) (hf2 y)
  | lam _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    have ⟨hc1, hf1⟩ := ih1 h1 (fun y => (hno y).1)
    have ⟨hc2, hf2⟩ := ih2 (d := d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2) (fun y => (hno y).2)
    refine ⟨⟨hc1, hc2⟩, fun y hy => ?_⟩
    simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_true] at hy
    exact hy.elim (hf1 y) (hf2 y)
  | pi _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    have ⟨hc1, hf1⟩ := ih1 h1 (fun y => (hno y).1)
    have ⟨hc2, hf2⟩ := ih2 (d := d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2) (fun y => (hno y).2)
    refine ⟨⟨hc1, hc2⟩, fun y hy => ?_⟩
    simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_true] at hy
    exact hy.elim (hf1 y) (hf2 y)
  | letE _ _ _ ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩ hno
    simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hno
    have ⟨hc1, hf1⟩ := ih1 h1 (fun y => (hno y).1.1)
    have ⟨hc2, hf2⟩ := ih2 h2 (fun y => (hno y).1.2)
    have ⟨hc3, hf3⟩ := ih3 (d := d + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3) (fun y => (hno y).2)
    refine ⟨⟨hc1, hc2, hc3⟩, fun y hy => ?_⟩
    simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_true] at hy
    rcases hy with (h | h) | h
    · exact hf1 y h
    · exact hf2 y h
    · exact hf3 y h
  | proj _ _ _ ih =>
    intro h1 hno; exact ih h1 hno

/-- The base open tree of an auxiliary entry `a` headed by `n` (before `openAt`). -/
def auxBaseTerm (b : BlockDecl) (syn : BlockSyn b) (a : Fin syn.registry.length) (n : Name) : GenTerm :=
  let key := (syn.registry[a]).key
  OpenTerm.toGen ((key.abstractedParams.map OpenTerm.ofDExpr).foldl OpenTermH.app
    (OpenTermH.const (.name n) (key.rawLevels.map ULevel.ofRaw)))

theorem auxBaseTerm_props (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (n : Name) :
    let base := auxBaseTerm b syn a n
    base.ClosedAt bev.fe.np ∧ (∀ y, base.freeIn y = false) ∧
    GenTerm.toTerm? base = some (OpenTerm.close bev.priv
      (((syn.registry[a]).key.abstractedParams.map OpenTerm.ofDExpr).foldl OpenTermH.app
        (OpenTermH.const (.name n) ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)))) := by
  have hpubNone : ∀ a', (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (bev.priv a') = none := by
    intro a'
    apply axRoles_coord_none
    · exact coord_none_of_not_mem_rows P (bev.priv_fresh a').1
    · intro s' _ hEq; exact absurd (hEq ▸ primNamesFn_mem_blockRowNames b syn s') (bev.priv_fresh a').2
  have ⟨_, _, hargsLen, hargsRd⟩ := bev.reads.2.2.2.2.2.1 a
  have hargProps : ∀ x ∈ (syn.registry[a]).key.abstractedParams.map OpenTerm.ofDExpr,
      x.ClosedAt bev.fe.np ∧ (∀ y, x.freeIn y = false) ∧
      GenTerm.toTerm? (OpenTerm.toGen x) = some (OpenTerm.close bev.priv x) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiP : i < (bev.entry a).J.nparams := by omega
    have hrd := (hargsRd ⟨i, hiP⟩).1
    have hcl := closedAt_of_close (closedAt_of_reads_term hrd)
    have hto := openTerm_noPriv_of_reads_none hpubNone hrd
    have hfr : ∀ y, (((syn.registry[a]).key.abstractedParams.map OpenTerm.ofDExpr)[i]'hi).freeIn y = false := by
      rw [List.getElem_map]; exact ofDExpr_freeIn_false _
    exact ⟨hcl, hfr, hto⟩
  have hfold : ∀ (f : OpenTerm) (xs : List OpenTerm),
      f.ClosedAt bev.fe.np → (∀ y, f.freeIn y = false) →
      GenTerm.toTerm? (OpenTerm.toGen f) = some (OpenTerm.close bev.priv f) →
      (∀ x ∈ xs, x.ClosedAt bev.fe.np ∧ (∀ y, x.freeIn y = false) ∧
        GenTerm.toTerm? (OpenTerm.toGen x) = some (OpenTerm.close bev.priv x)) →
      (OpenTerm.toGen (xs.foldl OpenTermH.app f)).ClosedAt bev.fe.np ∧
      (∀ y, (OpenTerm.toGen (xs.foldl OpenTermH.app f)).freeIn y = false) ∧
      GenTerm.toTerm? (OpenTerm.toGen (xs.foldl OpenTermH.app f)) =
        some (OpenTerm.close bev.priv (xs.foldl OpenTermH.app f)) := by
    intro f xs
    induction xs generalizing f with
    | nil =>
      intro hfCl hfFr hfTo _
      have hfrMapHead : ∀ (e : OpenTerm) (y : Nat), (e.mapHead SessionHead.toGen).freeIn y = e.freeIn y := by
        intro e; induction e with
        | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
        | app _ _ ih1 ih2 => intro y; simp [OpenTermH.mapHead, OpenTermH.freeIn, ih1 y, ih2 y]
        | lam _ _ ih1 ih2 => intro y; simp [OpenTermH.mapHead, OpenTermH.freeIn, ih1 y, ih2 y]
        | pi _ _ ih1 ih2 => intro y; simp [OpenTermH.mapHead, OpenTermH.freeIn, ih1 y, ih2 y]
        | letE _ _ _ ih1 ih2 ih3 => intro y; simp [OpenTermH.mapHead, OpenTermH.freeIn, ih1 y, ih2 y, ih3 y]
        | proj _ _ _ ih => intro y; exact ih y
      refine ⟨(closedAt_mapHead_iff SessionHead.toGen).mpr hfCl, fun y => ?_, hfTo⟩
      rw [OpenTerm.toGen, hfrMapHead]; exact hfFr y
    | cons x xs ih =>
      intro hfCl hfFr hfTo hxs
      have ⟨hxCl, hxFr, hxTo⟩ := hxs x List.mem_cons_self
      apply ih (.app f x) ⟨hfCl, hxCl⟩
        (fun y => by simp [OpenTermH.freeIn, hfFr y, hxFr y])
        (by
          change (GenTerm.toTerm? (OpenTerm.toGen f)).bind (fun tf =>
            (GenTerm.toTerm? (OpenTerm.toGen x)).bind fun tx => some (Term.app tf tx)) = _
          rw [hfTo, hxTo]; rfl)
        (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
  exact hfold _ _ trivial (fun _ => rfl) rfl hargProps

theorem restoreMaps_template_props (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (ctorNames : Fin syn.registry.length → List Name) :
    let M := restoreMaps b syn ctorNames
    ∀ hd t, M.template hd = some t →
      t.ClosedAt 0 ∧ ∀ y, t.freeIn y = true → y ∈ syn.genP.map Prod.fst := by
  intro M hd t htm
  have hgenPLen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have haux : ∀ (a : Fin syn.registry.length) (n : Name),
      (auxTemplate syn.genP (syn.registry[a]).key n).ClosedAt 0 ∧
      ∀ y, (auxTemplate syn.genP (syn.registry[a]).key n).freeIn y = true → y ∈ syn.genP.map Prod.fst := by
    intro a n
    have ⟨hcl, hfr, _⟩ := auxBaseTerm_props P b syn bev a n
    have h := openAt_closedAt_freeIn (xs := syn.genP.map Prod.fst) (d := 0) (t := auxBaseTerm b syn a n)
      (by simpa [hgenPLen] using hcl) hfr
    exact h
  cases hd with
  | privFam a =>
    simp only [M, restoreMaps] at htm
    split at htm
    · rename_i ha; cases htm; exact haux ⟨a, ha⟩ _
    · cases htm
  | privCtor a c =>
    simp only [M, restoreMaps] at htm
    split at htm
    · rename_i ha
      simp only [Option.map_eq_some_iff] at htm
      obtain ⟨nm, _, rfl⟩ := htm
      exact haux ⟨a, ha⟩ nm
    · cases htm
  | name _ | privRec _ => simp [M, restoreMaps] at htm

theorem auxTemplate_instLamsT_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (n : Name)
    {vs : List GenTerm} (hvsLen : vs.length = bev.fe.np) :
    instLamsT (OpenTermH.bindRaw true syn.genP (auxTemplate syn.genP (syn.registry[a]).key n)) vs =
      some ((auxBaseTerm b syn a n).substMany vs 0) := by
  have hgenPLen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hgenPNd : (syn.genP.map Prod.fst).Nodup := by
    have hgen : GenRestoreOK P.rows b syn rs := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgen, _, _, _⟩ := hlay
      exact hgen
    obtain ⟨_, _, _, hwf, _⟩ := hgen
    exact hwf.1.sublist (List.sublist_append_left _ _)
  have ⟨hcl, hfr, _⟩ := auxBaseTerm_props P b syn bev a n
  have hlead := OpenTermH.hasLeadBinders_bindRaw true syn.genP (List.nil : List Nat)
    (auxTemplate syn.genP (syn.registry[a]).key n)
  simp only [OpenTermH.abstractRev, List.nil_append] at hlead
  have habs : (auxTemplate syn.genP (syn.registry[a]).key n).abstractRev (syn.genP.map Prod.fst) 0 =
      auxBaseTerm b syn a n :=
    OpenTermH.abstractRev_openAt hgenPNd (t := auxBaseTerm b syn a n) (by simpa [hgenPLen] using hcl) hfr
  rw [habs] at hlead
  exact instLamsT_of_hasLeadBinders_general (by rw [hvsLen, ← hgenPLen]; exact hlead)

/-- Reading `auxBaseTerm b syn a n` in `E₁` at `LocalTele.ofCtx ((I.params.map stepSig){recLs})`
for any container head `n` whose `P.ρ.head n` at `(entry a).us{recLs}` is `hd₀`. -/
theorem auxBaseTerm_reads_in_params (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (n : Name)
    (hd₀ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0)
    (hhd : (blockRoles P b syn bev).head n
      (List.ofFn fun k : Fin (bev.entry a).J.nlevels => ((bev.entry a).us k){recLs P b syn bev hlay}) = some hd₀) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    ∃ t₀ : Term, GenTerm.toTerm? (auxBaseTerm b syn a n) = some t₀ ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
        (LocalContext.ofCtx ((bev.fe.params.map stepSig){rLs})) (fun _ => none)
        t₀ (hd₀.wkClosed.apps fun q => (auxParams P b syn bev a q){rLs}) := by
  intro I E₁ ρ₁ rLs hnd_rec stepSig
  have ⟨_, _, htoBase⟩ := auxBaseTerm_props P b syn bev a n
  refine ⟨_, htoBase, ?_⟩
  have ⟨_, ⟨husLen, husDen⟩, ⟨hargsLen, hargsRd⟩⟩ := bev.reads.2.2.2.2.2.1 a
  let key := (syn.registry[a]).key
  let us := key.rawLevels.map ULevel.ofRaw
  let args := key.abstractedParams.map OpenTerm.ofDExpr
  have husLen' : us.length = (bev.entry a).J.nlevels := husLen
  have hargsLen' : args.length = (bev.entry a).J.nparams := hargsLen
  have husRec : List.Forall₂ (ULevel.Denotes syn.recUniverses) us
      (List.ofFn fun k : Fin (bev.entry a).J.nlevels => ((bev.entry a).us k){rLs}) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [husLen'], fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ulevel_denotes_instL_rec P b syn bev hlay (husDen ⟨i, by omega⟩)
  have hhdRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
      (LocalContext.ofCtx ((bev.fe.params.map stepSig){rLs})) (fun _ => none)
      (.const n us) hd₀.wkClosed :=
    .const husRec hhd
  have hargRd1 : ∀ i : Fin (bev.entry a).J.nparams,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
        (LocalContext.ofCtx ((bev.fe.params.map stepSig){rLs})) (fun _ => none)
        (OpenTerm.close bev.priv (args[i.val]'(by rw [hargsLen']; exact i.isLt)))
        ((auxParams P b syn bev a i){rLs}) := by
    intro i
    have h1 := reads_primMap P b syn bev hlay (hargsRd i).1
    have h2 := reads_instL_rec P b syn bev hlay h1
    have hteleEq : localTeleInstL rLs
        (localTeleAxMap (.step .refl) (primTerm P b syn bev)
          (LocalContext.ofCtx (bev.fe.paramsUp b.types.length))) =
        LocalContext.ofCtx ((bev.fe.params.map stepSig){rLs}) := by
      have hctxEq : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) =
          bev.fe.params.map stepSig := by
        unfold primMapCtx FormerEv.paramsUp
        rw [axMapCtx_of_prefix]
      rw [localTeleAxMap_ofCtx, localTeleInstL_ofCtx]
      exact congrArg LocalContext.ofCtx (congrArg (·{rLs}) hctxEq)
    change Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
      (localTeleInstL rLs (localTeleAxMap (.step .refl) (primTerm P b syn bev) (LocalContext.ofCtx (bev.fe.paramsUp b.types.length))))
      (fun _ => none) (OpenTerm.close bev.priv (args[i.val]'(by rw [hargsLen']; exact i.isLt)))
      ((auxParams P b syn bev a i){rLs}) at h2
    rwa [hteleEq] at h2
  -- Fold `Reads.app` over `args`
  have hcloseFold : ∀ (f : OpenTerm) (xs : List OpenTerm),
      OpenTerm.close bev.priv (xs.foldl OpenTermH.app f) =
        xs.foldl (fun acc x => Term.app acc (OpenTerm.close bev.priv x)) (OpenTerm.close bev.priv f) := by
    intro f xs; induction xs generalizing f with
    | nil => rfl
    | cons x xs ih => exact ih (.app f x)
  rw [hcloseFold]
  have hgo : ∀ (k : Nat) (hk : k ≤ (bev.entry a).J.nparams)
      (f_t : Term) (f_e : Expr _ syn.recUniverses.length bev.fe.np),
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
        (LocalContext.ofCtx ((bev.fe.params.map stepSig){rLs})) (fun _ => none) f_t f_e →
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
        (LocalContext.ofCtx ((bev.fe.params.map stepSig){rLs})) (fun _ => none)
        ((args.take k).foldl (fun acc x => Term.app acc (OpenTerm.close bev.priv x)) f_t)
        (Expr.apps f_e (fun q : Fin k => (auxParams P b syn bev a ⟨q.val, by omega⟩){rLs})) := by
    intro k; induction k with
    | zero =>
      intro _ f_t f_e hf
      simpa [Expr.apps] using hf
    | succ k ih =>
      intro hk f_t f_e hf
      have hkLt : k < args.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hkLt, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have happEq : Expr.apps f_e (fun q : Fin (k + 1) => (auxParams P b syn bev a ⟨q.val, by omega⟩){rLs}) =
          .app (Expr.apps f_e (fun q : Fin k => (auxParams P b syn bev a ⟨q.val, by omega⟩){rLs}))
            ((auxParams P b syn bev a ⟨k, hk⟩){rLs}) := by
        simp only [Expr.apps, Fin.foldl_succ_last]; rfl
      rw [happEq]
      exact .app (ih (Nat.le_of_succ_le hk) f_t f_e hf) (hargRd1 ⟨k, hk⟩)
  have hres := hgo (bev.entry a).J.nparams (Nat.le_refl _) (.const n us) hd₀.wkClosed hhdRd
  rw [List.take_of_length_le (by omega)] at hres
  exact hres

/-- Substituting `vs` (reading as `ps_raw` in `Ξ`) into `auxTemplate` for a container head `n`
whose `blockRoles.head n` at `(entry a).us{recLs}` is `hd₀` (covers BOTH former and ctor heads!). -/
theorem auxTemplate_instLamsT_reads (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (n : Name)
    (hd₀ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0)
    (hhd : (blockRoles P b syn bev).head n
      (List.ofFn fun k : Fin (bev.entry a).J.nlevels => ((bev.entry a).us k){recLs P b syn bev hlay}) = some hd₀)
    {n_ctx m_ctx : Nat}
    {Ξ : LocalContext (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx m_ctx}
    {φ : Nat → Option (Var n_ctx)}
    {vs : List GenTerm} {ts : List Term}
    (hvsLen : vs.length = bev.fe.np)
    (hvsTerm : List.Forall₂ (fun g t => GenTerm.toTerm? g = some t) vs ts)
    {ps_raw : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx}
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Ξ.toCtx] ⊢ ok)
    (hvsRd : ∀ q : Fin bev.fe.np,
      Reads (P.E.snoc (.inductive (blockOf P b syn bev))) .all (blockRoles P b syn bev)
        syn.recUniverses (recUniverses_nodup P b syn hlay) Ξ φ
        (ts[q.val]'(by rw [← hvsTerm.length_eq, hvsLen]; exact q.isLt)) (ps_raw q))
    (hps : (P.E.snoc (.inductive (blockOf P b syn bev)))[Ξ.toCtx] ⊢
      (fun q => (ps_raw q).subst Ξ.letSubst) ⊣
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay})
    (hbaseTy : ∃ T_base, (P.E.snoc (.inductive (blockOf P b syn bev)))[((bev.fe.params.map (.step .refl)){recLs P b syn bev hlay})] ⊢
      (hd₀.wkClosed.apps fun q => (auxParams P b syn bev a q){recLs P b syn bev hlay}) : T_base) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    ∃ g_res : GenTerm, ∃ t_res : Term,
      instLamsT (OpenTermH.bindRaw true syn.genP (auxTemplate syn.genP (syn.registry[a]).key n)) vs = some g_res ∧
      GenTerm.toTerm? g_res = some t_res ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ t_res
        (hd₀.wkClosed.apps fun q => ((auxParams P b syn bev a q){rLs}).subst ps_raw) := by
  intro I E₁ ρ₁ rLs hnd_rec
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hinst := auxTemplate_instLamsT_eq P b syn bev hlay a n hvsLen
  have ⟨_, hfrBase, _⟩ := auxBaseTerm_props P b syn bev a n
  obtain ⟨t₀, ht₀, hbaseRd⟩ := auxBaseTerm_reads_in_params P b syn bev hlay a n hd₀ hhd
  obtain ⟨T_base, hT_base⟩ := hbaseTy
  have hParamsEq : (E₁.get .here).block.params = bev.fe.params.map (.step .refl) := rfl
  have hΓ_params : E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢ ok := by
    have h1 := hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hParamsEq] at h1
    simpa using h1.appendCtxWF .nil
  have hsub : LocalTeleSubst E₁ (LocalContext.ofCtx ((bev.fe.params.map (.step .refl)){rLs})) Ξ
      (Subst.liftN ps_raw 0) (fun q => (ps_raw q).subst Ξ.letSubst) := by
    refine ⟨by rw [localTele_ofCtx_toCtx, ← hParamsEq]; exact hps, fun v => ?_⟩
    simp [localTele_ofCtx_letSubst, Subst.liftN, Subst.id]
  have hbaseSub : LocalTeleSubst E₁ Ξ Ξ (fun v => .var (Fin.castAdd 0 v)) Subst.id := by
    refine ⟨SubstWF.id hΓ, fun v => ?_⟩
    simp [Expr.subst_id]
  have hvsTy : ∀ q : Fin bev.fe.np, ∃ Tq, E₁[Ξ.toCtx] ⊢ (ps_raw q).subst Ξ.letSubst : Tq :=
    fun q => ⟨_, hps q⟩
  obtain ⟨t_res, ht_res, hrd_res⟩ := reads_substMany_open hE₁ hΓ hvsLen hvsTerm hvsRd hvsTy
    (g := auxBaseTerm b syn a n) (t₀ := t₀) (depth := 0)
    (Ξ₁ := LocalContext.ofCtx ((bev.fe.params.map (.step .refl)){rLs})) (Ξ₂ := Ξ)
    ht₀ hfrBase (by simpa [localTele_ofCtx_toCtx] using hΓ_params) hsub hbaseSub hbaseRd
    (by simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hT_base)
  have hφ0 : (fun y => (φ y).map (Fin.castAdd 0)) = φ := by
    funext y; cases φ y <;> rfl
  have hsubst0 : (hd₀.wkClosed.apps fun q => (auxParams P b syn bev a q){rLs}).subst (Subst.liftN ps_raw 0) =
      hd₀.wkClosed.apps fun q => ((auxParams P b syn bev a q){rLs}).subst ps_raw := by
    rw [Expr.subst_apps, Expr.wkClosed_subst]; rfl
  rw [hφ0, hsubst0] at hrd_res
  exact ⟨_, t_res, hinst, ht_res, hrd_res⟩

/-- Specialization of `auxTemplate_instLamsT_reads` to the container's former head `key.containerOcc`. -/
theorem auxTemplate_reads_ind (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length)
    {n_ctx m_ctx : Nat}
    {Ξ : LocalContext (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx m_ctx}
    {φ : Nat → Option (Var n_ctx)}
    {vs : List GenTerm} {ts : List Term}
    (hvsLen : vs.length = bev.fe.np)
    (hvsTerm : List.Forall₂ (fun g t => GenTerm.toTerm? g = some t) vs ts)
    {ps_raw : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx}
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Ξ.toCtx] ⊢ ok)
    (hvsRd : ∀ q : Fin bev.fe.np,
      Reads (P.E.snoc (.inductive (blockOf P b syn bev))) .all (blockRoles P b syn bev)
        syn.recUniverses (recUniverses_nodup P b syn hlay) Ξ φ
        (ts[q.val]'(by rw [← hvsTerm.length_eq, hvsLen]; exact q.isLt)) (ps_raw q))
    (hps : (P.E.snoc (.inductive (blockOf P b syn bev)))[Ξ.toCtx] ⊢
      (fun q => (ps_raw q).subst Ξ.letSubst) ⊣
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let e := bev.entry a
    ∃ g_res : GenTerm, ∃ t_res : Term,
      instLamsT (OpenTermH.bindRaw true syn.genP
        (auxTemplate syn.genP (syn.registry[a]).key (syn.registry[a]).key.containerOcc)) vs = some g_res ∧
      GenTerm.toTerm? g_res = some t_res ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ t_res
        ((indHeadSpec E₁ (.there e.η) e.sort (fun k => (e.us k){rLs})).term.wkClosed.apps
          fun q => ((auxParams P b syn bev a q){rLs}).subst ps_raw) := by
  intro I E₁ ρ₁ rLs hnd_rec e
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hext := blockRoles_extends P b syn bev
  have hco0 : P.ρ.coord (syn.registry[a]).key.containerOcc = some (.ind e.η e.sort) :=
    (bev.reads.2.2.2.2.2.1 a).1
  have hco1 : ρ₁.coord (syn.registry[a]).key.containerOcc = some (.ind (.there e.η) e.sort) :=
    hext.coord_mono _ _ hco0
  have hhd : ρ₁.head (syn.registry[a]).key.containerOcc
      (List.ofFn fun k : Fin e.J.nlevels => (e.us k){rLs}) =
      some (indHeadSpec E₁ (.there e.η) e.sort (fun k => (e.us k){rLs})).term := by
    simp only [Roles.head, Bind.bind, hco1, Option.bind_some, Roles.denote, listToFinFun,
      List.length_ofFn, ↓reduceDIte, Option.map_some, Option.some.injEq]
    congr 1; congr 1; funext k; simp
  have hParamsEq : (E₁.get .here).block.params = bev.fe.params.map (.step .refl) := rfl
  have hΓ_params : E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢ ok := by
    have h1 := hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hParamsEq] at h1
    simpa using h1.appendCtxWF .nil
  have hbaseTy : ∃ T_base, E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢
      ((indHeadSpec E₁ (.there e.η) e.sort (fun k => (e.us k){rLs})).term.wkClosed.apps
        fun q => (auxParams P b syn bev a q){rLs}) : T_base := by
    have hEq := extAuxTerm_apps_defeq_indHead P b syn bev hlay a rLs
      (fun q => .var q) hΓ_params (by rw [hParamsEq]; exact SubstWF.id hΓ_params)
    have hR := hEq.right
    have hsubId : (fun q => ((auxParams P b syn bev a q){rLs}).subst (fun p => .var p)) =
        (fun q => (auxParams P b syn bev a q){rLs}) := funext fun q => Expr.subst_id _
    exact ⟨_, by rwa [hsubId] at hR⟩
  exact auxTemplate_instLamsT_reads P b syn bev hlay a _ _ hhd hvsLen hvsTerm hΓ hvsRd hps hbaseTy

/-! #### `defeq_app`, `canonicalProjTerm_congr_maj`, `apps_pi_typing_inv`, and `restoreExpr_reads_conv` -/

private theorem defeq_app {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ a₁ a₂ A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE A B) (ha : E[Γ] ⊢ a₁ ≡ a₂ : A) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  obtain ⟨_, hPi⟩ := hf.regular
  obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hPi
  exact Defeq.appDF hA hB hf ha (Defeq.inst_congr hB ha)

theorem canonicalProjTerm_congr_maj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ι' : IndSig}
    {η : Head ζ (.inductive ι')} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)} {hi : IsEmpty (Fin (ι'.nindices s))}
    {ls : Fin ι'.nlevels → Level ℓ} {v : Level ℓ} {ps : Fin ι'.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι'.ctors s c).nfields ⊕ Fin (ι'.ctors s c).nrecFields}
    {maj₁ maj₂ T : Expr ζ ℓ n}
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps hi.elim)
    (ht : E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj₁ : T) :
    E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj₁ ≡
      canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj₂ : T := by
  have hB := hE.inductiveWF η
  unfold canonicalProjTerm derivedProjTerm at ht ⊢
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁', hallow, hps, hms, hmins, his, hmaj', hres₁, htyEq⟩ :=
    Defeq.recr_inv ht
  have hindEq : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps hi.elim :
      .sort (E.get η).block.level{ls} :=
    Defeq.indDF hps (fun i => hi.elim i)
  have hmajEq : E[Γ] ⊢ maj₁' ≡ maj₂ : (E.get η).block.sortType η (.inl s) ls ps₁ is₁ :=
    hmaj'.trans (Defeq.defeqDF hindEq.symm hmaj)
  have hres₂ := hB.motiveResult_congr (.inl s) hΓ hps (hms (.inl s)) his hmajEq
  have h1 := Defeq.recrDF hallow hps hms hmins his hmaj' hres₁
  have h2 := Defeq.recrDF hallow hps hms hmins his hmajEq hres₂
  exact htyEq.symm.conv (h1.symm.trans h2)

/-- Peeling `List`-argument applications from a typed spine `(Δ.pi B).wkClosed` yields `SubstWF`
for the prefix `xs.take np` against `Δ`. -/
theorem apps_pi_typing_inv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {k m : Nat} {Δ₀ : Ctx ζ ℓ 0 k} {Δ : Ctx ζ ℓ k (k + m)} {B : Expr ζ ℓ (k + m)}
      {σ : Subst ζ ℓ k n} {f : Expr ζ ℓ n} {xs : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n},
      (E[Δ₀ ++ Δ] ⊢ ok) →
      (E[Γ] ⊢ σ ⊣ Δ₀) →
      (E[Γ] ⊢ f : (Δ.pi B).subst σ) →
      (hlen : xs.length = m) →
      (E[Γ] ⊢ xs.foldl Expr.app f : T) →
      ∃ σ' : Subst ζ ℓ (k + m) n,
        (E[Γ] ⊢ σ' ⊣ Δ₀ ++ Δ) ∧
        (∀ i : Fin k, σ' (i.castAdd m) = σ i) ∧
        (∀ j : Fin m, σ' (Fin.natAdd k j) = xs[j.val]'(by omega)) ∧
        (E[Γ] ⊢ xs.foldl Expr.app f : B.subst σ') := by
  have hpi_append : ∀ {a b c : Nat} (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (B : Expr ζ ℓ c),
      (Δ₁ ++ Δ₂).pi B = Δ₁.pi (Δ₂.pi B) := by
    intro a b c Δ₁ Δ₂; induction Δ₂ with
    | nil => intro _; rfl
    | snoc Δ₂' A ih => intro B; exact ih (.forallE A B)
  have hgo : ∀ (m : Nat), ∀ {k : Nat} {Δ₀ : Ctx ζ ℓ 0 k} {Δ : Ctx ζ ℓ k (k + m)} {B : Expr ζ ℓ (k + m)}
      {σ : Subst ζ ℓ k n} {f : Expr ζ ℓ n} {xs : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n},
      (E[Δ₀ ++ Δ] ⊢ ok) →
      (E[Γ] ⊢ σ ⊣ Δ₀) →
      (E[Γ] ⊢ f : (Δ.pi B).subst σ) →
      (hlen : xs.length = m) →
      (E[Γ] ⊢ xs.foldl Expr.app f : T) →
      ∃ σ' : Subst ζ ℓ (k + m) n,
        (E[Γ] ⊢ σ' ⊣ Δ₀ ++ Δ) ∧
        (∀ i : Fin k, σ' (i.castAdd m) = σ i) ∧
        (∀ j : Fin m, σ' (Fin.natAdd k j) = xs[j.val]'(by omega)) ∧
        (E[Γ] ⊢ xs.foldl Expr.app f : B.subst σ') := by
    intro m; induction m with
    | zero =>
      intro k Δ₀ Δ B σ f xs T _ hσ hf hlen _
      cases xs with
      | nil =>
        have hnil_of_eq : ∀ {α : Nat → Type _} {a b : Nat} (t : Tele α a b) (h : b = a), h ▸ t = .nil := by
          intro α a b t; cases t with
          | nil => intro _; rfl
          | snoc t' _ =>
            intro h
            have hle : ∀ {a b : Nat}, Tele α a b → a ≤ b := fun t => by
              induction t with | nil => exact Nat.le_refl _ | snoc _ _ ih => exact Nat.le_succ_of_le ih
            exact absurd (hle t') (by omega)
        have hΔnil : Δ = .nil := by
          simpa using hnil_of_eq Δ (Nat.add_zero k)
        subst hΔnil
        refine ⟨σ, hσ, fun i => rfl, fun j => j.elim0, hf⟩
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro k Δ₀ Δ B σ f xs T hΔwf hσ hf hlen happ
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hcast : k + (m + 1) = (k + 1) + m := by omega
        let Δc : Ctx ζ ℓ k ((k + 1) + m) := Δ.castEnd hcast
        let sp := Tele.split (Nat.le_succ k) m Δc
        cases hsp1 : sp.1 with
        | snoc Δnil A =>
          have hnil : Δnil = .nil := by
            cases Δnil with
            | nil => rfl
            | snoc Δ'' _ =>
              have hle : ∀ {α : Nat → Type _} {a b : Nat}, Tele α a b → a ≤ b := by
                intro α a b t; induction t with
                | nil => exact Nat.le_refl _
                | snoc _ _ ih => exact Nat.le_succ_of_le ih
              have h1 := hle Δ''; omega
          subst hnil
          have hΔeq : Δc = (Ctx.snoc Ctx.nil A) ++ sp.2 := by
            have h1 := Tele.append_split (Nat.le_succ k) Δc
            change (sp.1 ++ sp.2) = Δc at h1
            rw [hsp1] at h1
            exact h1.symm
          have hpiEq : Δ.pi B = .forallE A (Ctx.pi (B.rename (Fin.cast hcast)) sp.2) := by
            have hcastPi : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ k m₁) (C : Expr ζ ℓ m₁),
                Ctx.pi (C.rename (Fin.cast hm)) (Θ.castEnd hm) = Ctx.pi C Θ := by
              intro _ _ hm _ _; subst hm; rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
            rw [← hcastPi hcast Δ B, show Δ.castEnd hcast = Δc from rfl, hΔeq, hpi_append]
            rfl
          rw [hpiEq] at hf
          rw [Expr.subst_forallE] at hf
          have hfxTy : ∃ T₁, E[Γ] ⊢ .app f x : T₁ := by
            have hpeel : ∀ (ys : List (Expr ζ ℓ n)) (g : Expr ζ ℓ n) (Tg : Expr ζ ℓ n),
                (E[Γ] ⊢ ys.foldl Expr.app g : Tg) → ∃ T₁, E[Γ] ⊢ g : T₁ := by
              intro ys; induction ys with
              | nil => intro g Tg h; exact ⟨Tg, h⟩
              | cons y ys ihy =>
                intro g Tg h
                obtain ⟨T2, h2⟩ := ihy (.app g y) Tg h
                obtain ⟨_, _, hgTy, _, _⟩ := Defeq.app_inv h2
                exact ⟨_, hgTy⟩
            exact hpeel xs' (.app f x) T happ
          obtain ⟨T₁, hfx⟩ := hfxTy
          obtain ⟨A₁, B₁, hf1, hx1, _⟩ := Defeq.app_inv hfx
          have hPiEq := Defeq.uniqTy hE hΓ hf1 hf
          have ⟨hAeq, _⟩ := TypeEq.forallE_inj hE hΓ hPiEq
          have hxA : E[Γ] ⊢ x : A.subst σ := hAeq.conv hx1
          have hfxB : E[Γ] ⊢ .app f x : (Ctx.pi (B.rename (Fin.cast hcast)) sp.2).subst (Subst.extend σ x) := by
            have h1 := defeq_app hf hxA
            simpa only [subst_lift_inst] using h1
          have hσ1 : E[Γ] ⊢ Subst.extend σ x ⊣ Δ₀.snoc A := hσ.extend hxA
          have hAppNil : ∀ {c : Nat} (T₂ : Ctx ζ ℓ (k + 1) c),
              Δ₀ ++ ((Ctx.snoc Ctx.nil A) ++ T₂) = Δ₀.snoc A ++ T₂ := by
            intro c T₂; induction T₂ with
            | nil => rfl
            | snoc _ _ ih2 => exact congrArg (fun x => Ctx.snoc x _) ih2
          have hΔwf1 : E[Δ₀.snoc A ++ sp.2] ⊢ ok := by
            have hcastWf : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ k m₁),
                (E[Δ₀ ++ Θ] ⊢ ok) → (E[Δ₀ ++ Θ.castEnd hm] ⊢ ok) := by
              intro _ _ hm _ h; subst hm; exact h
            have h1 := hcastWf hcast Δ hΔwf
            change E[Δ₀ ++ Δc] ⊢ ok at h1
            rwa [hΔeq, hAppNil] at h1
          obtain ⟨σ', hσ'wf, hσ'pref, hσ'tail, hfinal⟩ :=
            ih hΔwf1 hσ1 hfxB hlen happ
          let σ'' : Subst ζ ℓ (k + (m + 1)) n := fun v => σ' (v.cast hcast)
          have hcastSubst : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ 0 m₁) (τ' : Subst ζ ℓ m₂ n),
              (E[Γ] ⊢ τ' ⊣ Θ.castEnd hm) → E[Γ] ⊢ (fun v => τ' (v.cast hm)) ⊣ Θ := by
            intro _ _ hm _ _ h; subst hm; exact h
          have hcastApp : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ k m₁),
              (Δ₀ ++ Θ).castEnd hm = Δ₀ ++ Θ.castEnd hm := by
            intro _ _ hm _; subst hm; rfl
          have hctxCast : (Δ₀ ++ Δ).castEnd hcast = Δ₀.snoc A ++ sp.2 := by
            rw [hcastApp hcast Δ]; change Δ₀ ++ Δc = _; rw [hΔeq, hAppNil]
          refine ⟨σ'', hcastSubst hcast (Δ₀ ++ Δ) σ' (hctxCast ▸ hσ'wf), ?_, ?_, ?_⟩
          · intro i
            have h1 := hσ'pref (i.castSucc)
            have hv : (i.castAdd (m + 1)).cast hcast = i.castSucc.castAdd m := Fin.ext rfl
            simp only [σ'', hv, h1, Subst.extend_castSucc]
          · intro j
            cases j using Fin.cases with
            | zero =>
              have hv : (Fin.natAdd k (0 : Fin (m + 1))).cast hcast = (Fin.last k).castAdd m := Fin.ext (by simp)
              simp only [σ'', hv, hσ'pref (Fin.last k), Subst.extend_last]; rfl
            | succ j' =>
              have hv : (Fin.natAdd k j'.succ).cast hcast = Fin.natAdd (k + 1) j' := Fin.ext (by simp; omega)
              simp only [σ'', hv, hσ'tail j']; rfl
          · have hBsub : (B.rename (Fin.cast hcast)).subst σ' = B.subst σ'' := by
              rw [Expr.rename_subst]; rfl
            rwa [hBsub] at hfinal
  intro k m Δ₀ Δ B σ f xs T hΔwf hσ hf hlen happ
  exact hgo m hΔwf hσ hf hlen happ

theorem apps_pi_typing_inv_closed {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {Δ : Ctx ζ ℓ 0 m} {B : Expr ζ ℓ m}
    {f : Expr ζ ℓ n} {xs : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}
    (hΔwf : E[Δ] ⊢ ok)
    (hf : E[Γ] ⊢ f : (Δ.pi B).wkClosed)
    (hlen : xs.length = m)
    (happ : E[Γ] ⊢ xs.foldl Expr.app f : T) :
    ∃ σ' : Subst ζ ℓ m n,
      (E[Γ] ⊢ σ' ⊣ Δ) ∧
      (∀ j : Fin m, σ' j = xs[j.val]'(by omega)) ∧
      (E[Γ] ⊢ xs.foldl Expr.app f : B.subst σ') := by
  have hz : m = 0 + m := (Nat.zero_add m).symm
  have hcastPi : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ 0 m₁) (C : Expr ζ ℓ m₁),
      Ctx.pi (C.rename (Fin.cast hm)) (Θ.castEnd hm) = Ctx.pi C Θ := by
    intro _ _ hm _ _; subst hm; rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
  have hΔ' : E[(Ctx.nil : Ctx ζ ℓ 0 0) ++ Δ.castEnd hz] ⊢ ok := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ 0 m₁),
        (E[Θ] ⊢ ok) → (E[(Ctx.nil : Ctx ζ ℓ 0 0) ++ Θ.castEnd hm] ⊢ ok) := by
      intro _ _ hm _ h; subst hm; simpa using h
    exact hgo hz Δ hΔwf
  have hf' : E[Γ] ⊢ f : (Ctx.pi (B.rename (Fin.cast hz)) (Δ.castEnd hz)).subst Fin.elim0 := by
    rw [hcastPi hz Δ B]
    have hfn0 : (fun v => Expr.var (Fin.elim0 v)) = (Fin.elim0 : Subst ζ ℓ 0 n) :=
      funext fun v => v.elim0
    simpa only [Expr.wkClosed_eq_rename, ← Expr.subst_vars, hfn0] using hf
  obtain ⟨σ₀, hσ₀wf, _, hσ₀vals, hfin⟩ :=
    apps_pi_typing_inv hE hΓ (k := 0) (m := m) (Δ₀ := .nil) (Δ := Δ.castEnd hz)
      hΔ' (fun v => v.elim0) hf' hlen happ
  let σ' : Subst ζ ℓ m n := fun j => σ₀ (j.cast hz)
  have hσ'wf : E[Γ] ⊢ σ' ⊣ Δ := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ 0 m₁) (τ : Subst ζ ℓ m₂ n),
        (E[Γ] ⊢ τ ⊣ ((Ctx.nil : Ctx ζ ℓ 0 0) ++ Θ.castEnd hm)) → (E[Γ] ⊢ (fun j => τ (j.cast hm)) ⊣ Θ) := by
      intro _ _ hm _ _ h; subst hm; simpa using h
    exact hgo hz Δ σ₀ hσ₀wf
  have hσ'vals : ∀ j : Fin m, σ' j = xs[j.val]'(by omega) := fun j => by
    have h1 := hσ₀vals j
    have h2 : j.cast hz = Fin.natAdd 0 j := Fin.ext (by simp)
    dsimp only [σ']
    rw [h2]
    exact h1
  have hfin' : E[Γ] ⊢ xs.foldl Expr.app f : B.subst σ' := by
    rwa [Expr.rename_subst] at hfin
  exact ⟨σ', hσ'wf, hσ'vals, hfin'⟩

/-- The head of a typed application spine is typed. -/
private theorem foldl_app_typed_head {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ (ys : List (Expr ζ ℓ n)) (g Tg : Expr ζ ℓ n),
      (E[Γ] ⊢ ys.foldl Expr.app g : Tg) → ∃ T₁, E[Γ] ⊢ g : T₁
  | [], _, Tg, h => ⟨Tg, h⟩
  | y :: ys, g, Tg, h => by
    obtain ⟨_, h2⟩ := foldl_app_typed_head ys (.app g y) Tg h
    obtain ⟨_, _, hgTy, _, _⟩ := Defeq.app_inv h2
    exact ⟨_, hgTy⟩

/-- Every argument of a typed application spine is typed. -/
private theorem foldl_app_typed_args {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ (ys : List (Expr ζ ℓ n)) (g Tg : Expr ζ ℓ n),
      (E[Γ] ⊢ ys.foldl Expr.app g : Tg) → ∀ (i : Nat) (hi : i < ys.length), ∃ Ti, E[Γ] ⊢ ys[i]'hi : Ti
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys, g, Tg, h, 0, _ => by
    obtain ⟨_, hgy⟩ := foldl_app_typed_head ys (.app g y) Tg h
    obtain ⟨_, _, _, hyTy, _⟩ := Defeq.app_inv hgy
    exact ⟨_, hyTy⟩
  | y :: ys, g, Tg, h, i + 1, hi => foldl_app_typed_args ys (.app g y) Tg h i (Nat.lt_of_succ_lt_succ hi)

private theorem ctx_pi_append {ζ : Sigs} {ℓ a b c : Nat} (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) :
    ∀ (B : Expr ζ ℓ c), (Δ₁ ++ Δ₂).pi B = Δ₁.pi (Δ₂.pi B) := by
  induction Δ₂ with
  | nil => intro _; rfl
  | snoc Δ₂' A ih => intro B; exact ih (.forallE A B)

/-- Peeling `Reads` of a closed spine into its head and argument readings. -/
private theorem reads_close_spine {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name} {n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)} (t : OpenTerm) :
    ∀ {e : Expr ζ ps.length n}, Reads E R ρ ps hnd Ξ φ (OpenTerm.close priv t) e →
      ∃ (ehd : Expr ζ ps.length n) (eargs : List (Expr ζ ps.length n)),
        e = eargs.foldl Expr.app ehd ∧
        Reads E R ρ ps hnd Ξ φ (OpenTerm.close priv t.spine.1) ehd ∧
        List.Forall₂ (fun a ea => Reads E R ρ ps hnd Ξ φ (OpenTerm.close priv a) ea) t.spine.2 eargs := by
  induction t with
  | app f a ihf _ =>
    intro e hr
    cases hr with
    | app hf ha =>
      rename_i ef' ea'
      obtain ⟨ehd, eargs, rfl, hhd, hfa⟩ := ihf hf
      refine ⟨ehd, eargs ++ [ea'], by simp [List.foldl_append], hhd, ?_⟩
      simp only [OpenTermH.spine]
      have hfaApp : ∀ {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β},
          List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
        intro _ _ _ _ _ _ _ h1 h2; induction h1 with
        | nil => exact h2
        | cons hx _ ih => exact .cons hx ih
      exact hfaApp hfa (.cons ha .nil)
  | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    intro e hr; exact ⟨e, [], rfl, hr, .nil⟩

private theorem extMap_wkClosed_subst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (x : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0)
    {n m₁ m₂ : Nat} (Ξ_exp : LocalContext (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n m₁)
    (τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₁ m₂) :
    ((extMap P b syn bev (x.wkClosed.subst Ξ_exp.letSubst)){recLs P b syn bev hlay}).subst τ =
      ((extMap P b syn bev x){recLs P b syn bev hlay}).wkClosed := by
  rw [Expr.wkClosed_subst, extMap, Expr.wkClosed_eq_rename, ← axMap_rename, ← Expr.wkClosed_eq_rename,
    Expr.wkClosed_instL, Expr.wkClosed_subst]; rfl

private theorem extMap_head_lift (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {nm : Name} {us : List ULevel} {ls : List (Level syn.universes.length)}
    {x : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0}
    (hne : ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val)
    (hls : List.Forall₂ (ULevel.Denotes syn.universes) us ls)
    (hhd : (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).head nm ls = some x) :
    List.Forall₂ (ULevel.Denotes syn.recUniverses) us (ls.map (·{recLs P b syn bev hlay})) ∧
      (blockRoles P b syn bev).head nm (ls.map (·{recLs P b syn bev hlay})) =
        some ((extMap P b syn bev x){recLs P b syn bev hlay}) := by
  have h1 := extMap_head_of_exp P b syn bev hlay hne hhd
  have h2 : (blockRoles P b syn bev).head nm (ls.map (·{recLs P b syn bev hlay})) =
      some ((extMap P b syn bev x){recLs P b syn bev hlay}) :=
    roles_head_instL (E := P.E.snoc (.inductive (blockOf P b syn bev))) (ρ := blockRoles P b syn bev) (recLs P b syn bev hlay) h1
  have h3 : List.Forall₂ (ULevel.Denotes syn.recUniverses) us (ls.map (·{recLs P b syn bev hlay})) := by
    clear h1 h2 hhd
    induction hls with
    | nil => exact .nil
    | cons h _ ih => exact .cons (ulevel_denotes_instL_rec P b syn bev hlay h) ih
  exact ⟨h3, h2⟩

/-- Restoration soundness at one open term `t`: the conclusion of `restoreExpr_reads_conv` for `t`. -/
private def RestoreConvAt (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (t : OpenTerm) : Prop :=
    let M := restoreMaps b syn ctorNames
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let blockLs := syn.universes.map ULevel.param
    ∀ {g' : GenTerm} {n m₁ m₂ : Nat}
      {Ξ_exp : LocalContext (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n m₁}
      {Ξ : LocalContext (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n m₂}
      {φ : Nat → Option (Var n)}
      {e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n}
      {T : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₂}
      {τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₁ m₂},
      restoreExprT syn.genP M.template M.recName (OpenTerm.toGen t) = some g' →
      privLevelsOk blockLs t →
      t.AvoidsPriv bev.priv →
      (E₁[Ξ.toCtx] ⊢ ok) →
      (E₁[Ξ.toCtx] ⊢ τ ⊣ (extMapCtx P b syn bev Ξ_exp.toCtx){rLs}) →
      (∀ v : Var n, ∃ Tv, E₁[Ξ.toCtx] ⊢ Ξ.letSubst v ≡ ((extMap P b syn bev (Ξ_exp.letSubst v)){rLs}).subst τ : Tv) →
      Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup Ξ_exp φ (OpenTerm.close bev.priv t) e →
      (E₁[Ξ.toCtx] ⊢ ((extMap P b syn bev (e.subst Ξ_exp.letSubst)){rLs}).subst τ : T) →
      ∃ (t' : Term) (e' : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n),
        GenTerm.toTerm? g' = some t' ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ t' e' ∧
        (E₁[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst ≡ ((extMap P b syn bev (e.subst Ξ_exp.letSubst)){rLs}).subst τ : T)

private theorem restoreConvAt_bound (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (i : Nat) :
    RestoreConvAt P b syn bev hlay ctorNames (.bound i) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  rw [OpenTerm.toGen, OpenTermH.mapHead, restoreExprT_bound] at hrest; cases hrest
  cases hrd with
  | bound hlt =>
    have ⟨Tv, hv⟩ := hτ_comm ⟨n - 1 - i, by omega⟩
    refine ⟨.bound i, .var ⟨n - 1 - i, by omega⟩, rfl, .bound hlt, ?_⟩
    exact (Defeq.uniqTy hE₁ hΓ hv.right hty).conv hv

private theorem restoreConvAt_free (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (y : Nat) :
    RestoreConvAt P b syn bev hlay ctorNames (.free y) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  rw [OpenTerm.toGen, OpenTermH.mapHead, restoreExprT_free] at hrest; cases hrest
  cases hrd with
  | free hφ =>
    rename_i v
    have ⟨Tv, hv⟩ := hτ_comm v
    refine ⟨.free y, .var v, rfl, .free hφ, ?_⟩
    exact (Defeq.uniqTy hE₁ hΓ hv.right hty).conv hv

private theorem restoreConvAt_sort (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (l : ULevel) :
    RestoreConvAt P b syn bev hlay ctorNames (.sort l) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  rw [OpenTerm.toGen, OpenTermH.mapHead, restoreExprT_sort] at hrest; cases hrest
  cases hrd with
  | sort hu =>
    exact ⟨.sort l, .sort _, rfl, .sort (ulevel_denotes_instL_rec P b syn bev hlay hu), hty⟩

private theorem restoreConvAt_const (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (nm : Name) (us : List ULevel) :
    RestoreConvAt P b syn bev hlay ctorNames (.const (.name nm) us) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hLiftWkClosed : ∀ (x : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0)
      {n m₁ m₂ : Nat} (Ξ_exp : LocalContext _ syn.universes.length n m₁) (τ : Subst _ syn.recUniverses.length m₁ m₂),
      ((extMap P b syn bev (x.wkClosed.subst Ξ_exp.letSubst)){rLs}).subst τ =
      ((extMap P b syn bev x){rLs}).wkClosed := fun x _ _ _ Ξ_exp τ => extMap_wkClosed_subst P b syn bev hlay x Ξ_exp τ
  have hLiftHeadRec : ∀ {nm : Name} {us : List ULevel} {ls : List (Level syn.universes.length)}
      {x : Expr _ syn.universes.length 0},
      (∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val) →
      List.Forall₂ (ULevel.Denotes syn.universes) us ls →
      ρexp.head nm ls = some x →
      List.Forall₂ (ULevel.Denotes syn.recUniverses) us (ls.map (·{rLs})) ∧
      ρ₁.head nm (ls.map (·{rLs})) = some ((extMap P b syn bev x){rLs}) := fun hne hls hhd => extMap_head_lift P b syn bev hlay hne hls hhd
  have hsp : (OpenTerm.toGen (.const (.name nm) us)).spine = (.const (.name nm) us, []) := rfl
  rw [restoreExprT_const_spine syn.genP M.template M.recName hsp] at hrest
  have hrecN : M.recName (.name nm) = none := rfl
  have htmN : M.template (.name nm) = none := rfl
  simp only [hrecN, htmN] at hrest; cases hrest
  cases hrd with
  | const hls hhd =>
    have ⟨hls', hhd'⟩ := hLiftHeadRec (fun a => hav a.val) hls hhd
    rw [hLiftWkClosed] at hty ⊢
    exact ⟨.const nm us, _, rfl, .const hls' hhd', by rw [Expr.wkClosed_subst]; exact hty⟩

private theorem restoreConvAt_natLit (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (m : Nat) :
    RestoreConvAt P b syn bev hlay ctorNames (.natLit m) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hLiftWkClosed : ∀ (x : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0)
      {n m₁ m₂ : Nat} (Ξ_exp : LocalContext _ syn.universes.length n m₁) (τ : Subst _ syn.recUniverses.length m₁ m₂),
      ((extMap P b syn bev (x.wkClosed.subst Ξ_exp.letSubst)){rLs}).subst τ =
      ((extMap P b syn bev x){rLs}).wkClosed := fun x _ _ _ Ξ_exp τ => extMap_wkClosed_subst P b syn bev hlay x Ξ_exp τ
  rw [OpenTerm.toGen, OpenTermH.mapHead, restoreExprT_natLit] at hrest; cases hrest
  cases hrd with
  | @natLit _ _ _ _ _ x hl =>
    have hlit : ∀ (k : Nat) {t0 : Expr _ syn.universes.length 0},
        (∀ nm ∈ natLitUsedNames k, ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val) →
        ρexp.litN k = some t0 → ρ₁.litN k = some ((extMap P b syn bev t0){rLs}) := by
      intro k'; induction k' with
      | zero =>
        intro t0 hne h0
        have h1 := extMap_head_of_exp P b syn bev hlay (hne `Nat.zero (by simp [natLitUsedNames])) h0
        exact roles_head_instL (E := E₁) (ρ := ρ₁) rLs h1
      | succ k' ihk =>
        intro t0 hne h0
        simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
        obtain ⟨s, hs, n0, hn0, rfl⟩ := h0
        have hne' : ∀ nm ∈ natLitUsedNames k', ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val :=
          fun nm hnm => hne nm (by cases k' <;> simp [natLitUsedNames] at hnm ⊢; exact Or.inl hnm; exact hnm)
        have hs1 := extMap_head_of_exp P b syn bev hlay (hne `Nat.succ (by simp [natLitUsedNames])) hs
        exact ⟨(extMap P b syn bev s){rLs}, roles_head_instL (E := E₁) (ρ := ρ₁) rLs hs1,
          (extMap P b syn bev n0){rLs}, ihk hne' hn0, rfl⟩
    rw [hLiftWkClosed] at hty ⊢
    exact ⟨.natLit m, _, rfl, .natLit (hlit m (fun nm hnm a => hav nm hnm a.val) hl),
      by rw [Expr.wkClosed_subst]; exact hty⟩

private theorem restoreConvAt_strLit (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (s : String) :
    RestoreConvAt P b syn bev hlay ctorNames (.strLit s) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hLiftWkClosed : ∀ (x : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0)
      {n m₁ m₂ : Nat} (Ξ_exp : LocalContext _ syn.universes.length n m₁) (τ : Subst _ syn.recUniverses.length m₁ m₂),
      ((extMap P b syn bev (x.wkClosed.subst Ξ_exp.letSubst)){rLs}).subst τ =
      ((extMap P b syn bev x){rLs}).wkClosed := fun x _ _ _ Ξ_exp τ => extMap_wkClosed_subst P b syn bev hlay x Ξ_exp τ
  rw [OpenTerm.toGen, OpenTermH.mapHead, restoreExprT_strLit] at hrest; cases hrest
  cases hrd with
  | @strLit _ _ _ _ _ x hl =>
    have hlitN : ∀ (k : Nat) {t0 : Expr _ syn.universes.length 0},
        (∀ nm ∈ natLitUsedNames k, ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val) →
        ρexp.litN k = some t0 → ρ₁.litN k = some ((extMap P b syn bev t0){rLs}) := by
      intro k'; induction k' with
      | zero =>
        intro t0 hne h0
        have h1 := extMap_head_of_exp P b syn bev hlay (hne `Nat.zero (by simp [natLitUsedNames])) h0
        exact roles_head_instL (E := E₁) (ρ := ρ₁) rLs h1
      | succ k' ihk =>
        intro t0 hne h0
        simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
        obtain ⟨s0, hs0, n0, hn0, rfl⟩ := h0
        have hne' : ∀ nm ∈ natLitUsedNames k', ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val :=
          fun nm hnm => hne nm (by cases k' <;> simp [natLitUsedNames] at hnm ⊢; exact Or.inl hnm; exact hnm)
        have hs1 := extMap_head_of_exp P b syn bev hlay (hne `Nat.succ (by simp [natLitUsedNames])) hs0
        exact ⟨(extMap P b syn bev s0){rLs}, roles_head_instL (E := E₁) (ρ := ρ₁) rLs hs1,
          (extMap P b syn bev n0){rLs}, ihk hne' hn0, rfl⟩
    have hlitL : ∀ (cs : List Char) {t0 : Expr _ syn.universes.length 0},
        (∀ nm ∈ charListUsedNames cs, ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val) →
        ρexp.litL cs = some t0 → ρ₁.litL cs = some ((extMap P b syn bev t0){rLs}) := by
      intro cs; induction cs with
      | nil =>
        intro t0 hne h0
        simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
        obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h0
        have h1 := extMap_head_of_exp P b syn bev hlay (hne `List.nil (by simp [charListUsedNames])) hnil
        have h2 := extMap_head_of_exp P b syn bev hlay (hne `Char (by simp [charListUsedNames])) hch
        exact ⟨(extMap P b syn bev nil_){rLs}, by simpa using roles_head_instL (E := E₁) (ρ := ρ₁) rLs h1,
          (extMap P b syn bev ch){rLs}, roles_head_instL (E := E₁) (ρ := ρ₁) rLs h2, rfl⟩
      | cons c cs ihc =>
        intro t0 hne h0
        simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
        obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n0, hn0, tl, htl, rfl⟩ := h0
        have h1 := extMap_head_of_exp P b syn bev hlay (hne `List.cons (by simp [charListUsedNames])) hcons
        have h2 := extMap_head_of_exp P b syn bev hlay (hne `Char (by simp [charListUsedNames])) hch
        have h3 := extMap_head_of_exp P b syn bev hlay (hne `Char.ofNat (by simp [charListUsedNames])) hofN
        exact ⟨(extMap P b syn bev cons_){rLs}, by simpa using roles_head_instL (E := E₁) (ρ := ρ₁) rLs h1,
          (extMap P b syn bev ch){rLs}, roles_head_instL (E := E₁) (ρ := ρ₁) rLs h2,
          (extMap P b syn bev ofN){rLs}, roles_head_instL (E := E₁) (ρ := ρ₁) rLs h3,
          (extMap P b syn bev n0){rLs}, hlitN c.toNat (fun nm hnm => hne nm (by simp [charListUsedNames, hnm])) hn0,
          (extMap P b syn bev tl){rLs}, ihc (fun nm hnm => hne nm (by simp [charListUsedNames, hnm])) htl, rfl⟩
    have hlitS : ρ₁.litS s = some ((extMap P b syn bev x){rLs}) := by
      simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl ⊢
      obtain ⟨ofL, hofL, l, hl', rfl⟩ := hl
      have h1 := extMap_head_of_exp P b syn bev hlay (fun a => hav `String.ofList (by simp [strLitUsedNames]) a.val) hofL
      exact ⟨(extMap P b syn bev ofL){rLs}, roles_head_instL (E := E₁) (ρ := ρ₁) rLs h1,
        (extMap P b syn bev l){rLs},
        hlitL s.toList (fun nm hnm a => hav nm (by simp [strLitUsedNames, hnm]) a.val) hl', rfl⟩
    rw [hLiftWkClosed] at hty ⊢
    exact ⟨.strLit s, _, rfl, .strLit hlitS, by rw [Expr.wkClosed_subst]; exact hty⟩

private theorem restoreConvAt_app (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (f a : OpenTerm)
    (hprivHead : ¬∃ (p : Nat) (us : List ULevel), (OpenTermH.app f a).spine.1 = .const (.priv p) us)
    (ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < (OpenTermH.app f a).treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁) :
    RestoreConvAt P b syn bev hlay ctorNames (.app f a) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hnc : ∀ hd us, (OpenTerm.toGen f).spine.1 = OpenTermH.const hd us → M.recName hd = none ∧ M.template hd = none := by
    intro hd us hfSp
    rw [OpenTerm.toGen, openTermH_spine_mapHead] at hfSp
    cases hf1 : f.spine.1 with
    | const sh us' =>
      rw [hf1] at hfSp; cases hfSp
      cases sh with
      | name nm => exact ⟨rfl, rfl⟩
      | priv p_a => exact absurd ⟨p_a, us, hf1⟩ hprivHead
    | bound _ | free _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      rw [hf1] at hfSp; cases hfSp
  change restoreExprT syn.genP M.template M.recName (.app (OpenTerm.toGen f) (OpenTerm.toGen a)) = some g' at hrest
  rw [restoreExprT_app_nonconst syn.genP M.template M.recName hnc] at hrest
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
  obtain ⟨gf, hgf, ga, hga, rfl⟩ := hrest
  cases hrd with
  | app hf ha =>
    rename_i ef ea
    obtain ⟨A_app, B_app, hfTy, haTy, hTyEq⟩ := Defeq.app_inv hty
    obtain ⟨tf, ef', htof, hrdf, hconvf⟩ := ihLt (by simp [OpenTermH.treeSize]) hgf hpriv.1 hav.1 hΓ hτ_wf hτ_comm hf hfTy
    obtain ⟨ta, ea', htoa, hrda, hconva⟩ := ihLt (by simp [OpenTermH.treeSize]) hga hpriv.2 hav.2 hΓ hτ_wf hτ_comm ha haTy
    refine ⟨.app tf ta, .app ef' ea', ?_, .app hrdf hrda, ?_⟩
    · change (GenTerm.toTerm? gf).bind (fun x => (GenTerm.toTerm? ga).bind fun y => some (Term.app x y)) = _
      rw [htof, htoa]; rfl
    · have happ := defeq_app hconvf hconva
      have ⟨_, hPi⟩ := hconvf.regular
      have ⟨_, ⟨_, hBapp⟩⟩ := Defeq.forallE_inv hPi
      have hBinstEq := Defeq.inst_congr hBapp hconva
      exact hTyEq.symm.conv (Defeq.defeqDF hBinstEq happ)

private theorem restoreConvAt_lam (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (A body : OpenTerm)
    (ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < (OpenTermH.lam A body).treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁) :
    RestoreConvAt P b syn bev hlay ctorNames (.lam A body) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  change restoreExprT syn.genP M.template M.recName (.lam (OpenTerm.toGen A) (OpenTerm.toGen body)) = some g' at hrest
  rw [restoreExprT_lam] at hrest
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
  obtain ⟨gA, hgA, gB, hgB, rfl⟩ := hrest
  cases hrd with
  | lam hA hB_rd =>
    rename_i eA eB
    obtain ⟨B₀, hbTy, hPiEq⟩ := Defeq.lam_inv hty hΓ
    have ⟨_, hPiTy⟩ := hPiEq.right
    have ⟨⟨uA, hASort⟩, _⟩ := Defeq.forallE_inv hPiTy
    obtain ⟨tA, eA', htoA, hrdA, hconvA⟩ := ihLt (by simp [OpenTermH.treeSize]) hgA hpriv.1 hav.1 hΓ hτ_wf hτ_comm hA hASort
    have hΓ' : E₁[(Ξ.snocVar eA').toCtx] ⊢ ok := hΓ.snoc ⟨uA, hconvA.left⟩
    have hτ_wf' : E₁[(Ξ.snocVar eA').toCtx] ⊢ Subst.lift τ ⊣ (extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs} := by
      intro v
      cases v using Fin.lastCases with
      | last =>
        have hvar := hΓ'.var (Fin.last m₂)
        have hlast1 : (Ξ.snocVar eA').toCtx.get (Fin.last m₂) = (eA'.subst Ξ.letSubst).wk := by
          simp [LocalContext.toCtx]
        rw [hlast1] at hvar
        have hconvWk := hconvA.wk (t₁ := eA'.subst Ξ.letSubst)
        have hlast2 : (((extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs}).get (Fin.last m₁)).subst (Subst.lift τ) =
            (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ).wk := by
          have hget : ((extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs}).get (Fin.last m₁) =
              ((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).wk := by
            simp [LocalContext.toCtx, extMapCtx, axMapCtx, extMap]
          rw [hget, Expr.wk_subst_lift]
        rw [hlast2]
        simpa only [Subst.lift_last, LocalContext.toCtx] using Defeq.defeqDF hconvWk hvar
      | cast v =>
        have h1 := (hτ_wf v).wk (t₁ := eA'.subst Ξ.letSubst)
        have hget : ((extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs}).get v.castSucc =
            (((extMapCtx P b syn bev Ξ_exp.toCtx){rLs}).get v).wk := by
          simp [LocalContext.toCtx, extMapCtx, axMapCtx]
        rw [hget, Expr.wk_subst_lift]
        simpa only [Subst.lift_castSucc, LocalContext.toCtx] using h1
    have hτ_comm' : ∀ v : Var (n + 1), ∃ Tv, E₁[(Ξ.snocVar eA').toCtx] ⊢
        (Ξ.snocVar eA').letSubst v ≡ ((extMap P b syn bev ((Ξ_exp.snocVar eA).letSubst v)){rLs}).subst (Subst.lift τ) : Tv := by
      intro v; cases v using Fin.lastCases with
      | last =>
        simp only [LocalContext.letSubst, Subst.lift_last]
        change ∃ Tv, E₁[(Ξ.snocVar eA').toCtx] ⊢ .var (Fin.last m₂) ≡ (Subst.lift τ) (Fin.last m₁) : Tv
        rw [Subst.lift_last]
        exact ⟨_, hΓ'.var (Fin.last m₂)⟩
      | cast v =>
        obtain ⟨Tv, hv⟩ := hτ_comm v
        refine ⟨Tv.wk, ?_⟩
        have hwk : ((extMap P b syn bev ((Ξ_exp.letSubst v).wk)){rLs}).subst (Subst.lift τ) =
            (((extMap P b syn bev (Ξ_exp.letSubst v)){rLs}).subst τ).wk := by
          unfold Expr.wk Expr.wkFrom
          rw [extMap, ← axMap_rename]
          change (((extMap P b syn bev (Ξ_exp.letSubst v)).wk){rLs}).subst (Subst.lift τ) = _
          rw [Expr.instL_wk, Expr.wk_subst_lift]; rfl
        simpa only [LocalContext.toCtx, LocalContext.letSubst, Subst.lift_castSucc, hwk] using hv.wk (t₁ := eA'.subst Ξ.letSubst)
    have hCtxEq : CtxEquiv E₁ ((Ξ.snocVar eA').toCtx)
        (Ξ.toCtx.snoc (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ)) :=
      .snoc (ctxEquiv_refl hΓ) (.single ⟨uA, hconvA⟩)
    have hbTy' : E₁[(Ξ.snocVar eA').toCtx] ⊢
        ((extMap P b syn bev (eB.subst (Ξ_exp.snocVar eA).letSubst)){rLs}).subst (Subst.lift τ) : B₀ :=
      ctxEquiv_toLeft hCtxEq hbTy
    obtain ⟨tB, eB', htoB, hrdB, hconvB⟩ := ihLt (by simp [OpenTermH.treeSize]) hgB hpriv.2 hav.2
      hΓ' hτ_wf' hτ_comm' hB_rd hbTy'
    have hB0_sort : ∃ uB, E₁[(Ξ.snocVar eA').toCtx] ⊢ B₀ : .sort uB := hbTy'.regular
    obtain ⟨uB, hB0_sort⟩ := hB0_sort
    have hB0_sortR : E₁[Ξ.toCtx.snoc (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ)] ⊢ B₀ : .sort uB :=
      ctxEquiv_toRight hCtxEq hB0_sort
    have hconvB_R : E₁[Ξ.toCtx.snoc (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ)] ⊢
        eB'.subst (Subst.lift Ξ.letSubst) ≡
        ((extMap P b syn bev (eB.subst (Subst.lift Ξ_exp.letSubst))){rLs}).subst (Subst.lift τ) : B₀ :=
      ctxEquiv_toRight hCtxEq hconvB
    have hlamConv : E₁[Ξ.toCtx] ⊢
        .lam (eA'.subst Ξ.letSubst) (eB'.subst (Subst.lift Ξ.letSubst)) ≡
        .lam (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ)
          (((extMap P b syn bev (eB.subst (Subst.lift Ξ_exp.letSubst))){rLs}).subst (Subst.lift τ)) :
        .forallE (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ) B₀ :=
      Defeq.defeqDF (Defeq.forallEDF hconvA hB0_sort hB0_sortR) (Defeq.lamDF hconvA hB0_sort hB0_sortR hconvB hconvB_R)
    refine ⟨.lam tA tB, .lam eA' eB', ?_, .lam hrdA hrdB, ?_⟩
    · change (GenTerm.toTerm? gA).bind (fun x => (GenTerm.toTerm? gB).bind fun y => some (Term.lam x y)) = _
      rw [htoA, htoB]; rfl
    · exact hPiEq.symm.conv hlamConv

private theorem restoreConvAt_pi (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (A body : OpenTerm)
    (ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < (OpenTermH.pi A body).treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁) :
    RestoreConvAt P b syn bev hlay ctorNames (.pi A body) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  change restoreExprT syn.genP M.template M.recName (.pi (OpenTerm.toGen A) (OpenTerm.toGen body)) = some g' at hrest
  rw [restoreExprT_pi] at hrest
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
  obtain ⟨gA, hgA, gB, hgB, rfl⟩ := hrest
  cases hrd with
  | pi hA hB_rd =>
    rename_i eA eB
    have ⟨⟨uA, hASort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hty
    obtain ⟨tA, eA', htoA, hrdA, hconvA⟩ := ihLt (by simp [OpenTermH.treeSize]) hgA hpriv.1 hav.1 hΓ hτ_wf hτ_comm hA hASort
    have hΓ' : E₁[(Ξ.snocVar eA').toCtx] ⊢ ok := hΓ.snoc ⟨uA, hconvA.left⟩
    have hτ_wf' : E₁[(Ξ.snocVar eA').toCtx] ⊢ Subst.lift τ ⊣ (extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs} := by
      intro v
      cases v using Fin.lastCases with
      | last =>
        have hvar := hΓ'.var (Fin.last m₂)
        have hlast1 : (Ξ.snocVar eA').toCtx.get (Fin.last m₂) = (eA'.subst Ξ.letSubst).wk := by
          simp [LocalContext.toCtx]
        rw [hlast1] at hvar
        have hconvWk := hconvA.wk (t₁ := eA'.subst Ξ.letSubst)
        have hlast2 : (((extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs}).get (Fin.last m₁)).subst (Subst.lift τ) =
            (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ).wk := by
          have hget : ((extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs}).get (Fin.last m₁) =
              ((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).wk := by
            simp [LocalContext.toCtx, extMapCtx, axMapCtx, extMap]
          rw [hget, Expr.wk_subst_lift]
        rw [hlast2]
        simpa only [Subst.lift_last, LocalContext.toCtx] using Defeq.defeqDF hconvWk hvar
      | cast v =>
        have h1 := (hτ_wf v).wk (t₁ := eA'.subst Ξ.letSubst)
        have hget : ((extMapCtx P b syn bev (Ξ_exp.snocVar eA).toCtx){rLs}).get v.castSucc =
            (((extMapCtx P b syn bev Ξ_exp.toCtx){rLs}).get v).wk := by
          simp [LocalContext.toCtx, extMapCtx, axMapCtx]
        rw [hget, Expr.wk_subst_lift]
        simpa only [Subst.lift_castSucc, LocalContext.toCtx] using h1
    have hτ_comm' : ∀ v : Var (n + 1), ∃ Tv, E₁[(Ξ.snocVar eA').toCtx] ⊢
        (Ξ.snocVar eA').letSubst v ≡ ((extMap P b syn bev ((Ξ_exp.snocVar eA).letSubst v)){rLs}).subst (Subst.lift τ) : Tv := by
      intro v; cases v using Fin.lastCases with
      | last =>
        simp only [LocalContext.letSubst, Subst.lift_last]
        change ∃ Tv, E₁[(Ξ.snocVar eA').toCtx] ⊢ .var (Fin.last m₂) ≡ (Subst.lift τ) (Fin.last m₁) : Tv
        rw [Subst.lift_last]
        exact ⟨_, hΓ'.var (Fin.last m₂)⟩
      | cast v =>
        obtain ⟨Tv, hv⟩ := hτ_comm v
        refine ⟨Tv.wk, ?_⟩
        have hwk : ((extMap P b syn bev ((Ξ_exp.letSubst v).wk)){rLs}).subst (Subst.lift τ) =
            (((extMap P b syn bev (Ξ_exp.letSubst v)){rLs}).subst τ).wk := by
          unfold Expr.wk Expr.wkFrom
          rw [extMap, ← axMap_rename]
          change (((extMap P b syn bev (Ξ_exp.letSubst v)).wk){rLs}).subst (Subst.lift τ) = _
          rw [Expr.instL_wk, Expr.wk_subst_lift]; rfl
        simpa only [LocalContext.toCtx, LocalContext.letSubst, Subst.lift_castSucc, hwk] using hv.wk (t₁ := eA'.subst Ξ.letSubst)
    have hCtxEq : CtxEquiv E₁ ((Ξ.snocVar eA').toCtx)
        (Ξ.toCtx.snoc (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ)) :=
      .snoc (ctxEquiv_refl hΓ) (.single ⟨uA, hconvA⟩)
    have hBSort' : E₁[(Ξ.snocVar eA').toCtx] ⊢
        ((extMap P b syn bev (eB.subst (Ξ_exp.snocVar eA).letSubst)){rLs}).subst (Subst.lift τ) : .sort uB :=
      ctxEquiv_toLeft hCtxEq hBSort
    obtain ⟨tB, eB', htoB, hrdB, hconvB⟩ := ihLt (by simp [OpenTermH.treeSize]) hgB hpriv.2 hav.2
      hΓ' hτ_wf' hτ_comm' hB_rd hBSort'
    have hconvB_R := ctxEquiv_toRight hCtxEq hconvB
    have hpiConv := Defeq.forallEDF hconvA hconvB hconvB_R
    have hSortEq := Defeq.uniqTy hE₁ hΓ hpiConv.right hty
    refine ⟨.pi tA tB, .forallE eA' eB', ?_, .pi hrdA hrdB, ?_⟩
    · change (GenTerm.toTerm? gA).bind (fun x => (GenTerm.toTerm? gB).bind fun y => some (Term.pi x y)) = _
      rw [htoA, htoB]; rfl
    · exact hSortEq.conv hpiConv

private theorem restoreConvAt_letE (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (A val body : OpenTerm)
    (ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < (OpenTermH.letE A val body).treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁) :
    RestoreConvAt P b syn bev hlay ctorNames (.letE A val body) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  change restoreExprT syn.genP M.template M.recName (.letE (OpenTerm.toGen A) (OpenTerm.toGen val) (OpenTerm.toGen body)) = some g' at hrest
  rw [restoreExprT_letE] at hrest
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
  obtain ⟨gA, hgA, gV, hgV, gB, hgB, rfl⟩ := hrest
  cases hrd with
  | letE hA hV hB_rd =>
    rename_i eA eV eB
    obtain ⟨r, ⟨uA, hASort⟩, hVTy, hBInst, hRConv⟩ := Defeq.letE_inv hty hΓ
    obtain ⟨tA, eA', htoA, hrdA, hconvA⟩ := ihLt (by simp [OpenTermH.treeSize]; omega) hgA hpriv.1 hav.1 hΓ hτ_wf hτ_comm hA hASort
    obtain ⟨tV, eV', htoV, hrdV, hconvV⟩ := ihLt (by simp [OpenTermH.treeSize]; omega) hgV hpriv.2.1 hav.2.1 hΓ hτ_wf hτ_comm hV hVTy
    have hτ_comm' : ∀ v : Var (n + 1), ∃ Tv, E₁[(Ξ.snocLet eA' eV').toCtx] ⊢
        (Ξ.snocLet eA' eV').letSubst v ≡ ((extMap P b syn bev ((Ξ_exp.snocLet eA eV).letSubst v)){rLs}).subst τ : Tv := by
      intro v; cases v using Fin.lastCases with
      | last =>
        simp only [LocalContext.toCtx, LocalContext.letSubst, Subst.extend_last]
        exact ⟨_, hconvV⟩
      | cast v =>
        simp only [LocalContext.toCtx, LocalContext.letSubst, Subst.extend_castSucc]
        exact hτ_comm v
    have hBInstEq : ((extMap P b syn bev (eB.subst (Ξ_exp.snocLet eA eV).letSubst)){rLs}).subst τ =
        (((extMap P b syn bev (eB.subst (Subst.lift Ξ_exp.letSubst))){rLs}).subst (Subst.lift τ)).inst
          (((extMap P b syn bev (eV.subst Ξ_exp.letSubst)){rLs}).subst τ) := by
      rw [LocalContext.letSubst, ← subst_lift_inst, Expr.inst, extMap, ← axMap_subst, Expr.instL_subst, Expr.subst_subst]
      rw [Expr.inst, Expr.subst_subst]
      congr 1; funext w; cases w using Fin.lastCases with
      | last =>
        simp [Subst.comp, Subst.extend_last, Subst.lift_last, extMap]
      | cast w =>
        simp only [Subst.comp, Subst.lift_castSucc]
        change Expr.subst τ (InstLevel.inst rLs (axMap (.step .refl) (extTerm P b syn bev)
            (Subst.id.extend (eV.subst Ξ_exp.letSubst) w.castSucc))) =
          (τ w).wk.subst (Subst.id.extend _)
        rw [Subst.extend_castSucc]
        change (Expr.var w).subst τ = (τ w).wk.subst (Subst.id.extend _)
        rw [Expr.subst_var, Expr.wk_subst_extend, Expr.subst_id]
    have hBInst' : E₁[(Ξ.snocLet eA' eV').toCtx] ⊢
        ((extMap P b syn bev (eB.subst (Ξ_exp.snocLet eA eV).letSubst)){rLs}).subst τ : r := by
      change E₁[Ξ.toCtx] ⊢ _ : r
      rwa [hBInstEq]
    obtain ⟨tB, eB', htoB, hrdB, hconvB⟩ := ihLt (n := n + 1)
      (Ξ_exp := Ξ_exp.snocLet eA eV) (Ξ := Ξ.snocLet eA' eV')
      (by simp [OpenTermH.treeSize]) hgB hpriv.2.2 hav.2.2 hΓ hτ_wf hτ_comm' hB_rd hBInst'
    have hVTyL : E₁[Ξ.toCtx] ⊢ eV'.subst Ξ.letSubst : eA'.subst Ξ.letSubst :=
      Defeq.defeqDF hconvA.symm hconvV.left
    have hBInstL : E₁[Ξ.toCtx] ⊢ (eB'.subst (Subst.lift Ξ.letSubst)).inst (eV'.subst Ξ.letSubst) : r := by
      simpa only [LocalContext.toCtx, LocalContext.letSubst, subst_lift_inst] using hconvB.left
    obtain ⟨uR, hRSort⟩ := hBInst.regular
    have hzetaL : E₁[Ξ.toCtx] ⊢
        .letE (eA'.subst Ξ.letSubst) (eV'.subst Ξ.letSubst) (eB'.subst (Subst.lift Ξ.letSubst)) ≡
        (eB'.subst (Subst.lift Ξ.letSubst)).inst (eV'.subst Ξ.letSubst) : r :=
      Defeq.zeta hconvA.left hVTyL hRSort hBInstL
    have hzetaR : E₁[Ξ.toCtx] ⊢
        .letE (((extMap P b syn bev (eA.subst Ξ_exp.letSubst)){rLs}).subst τ)
          (((extMap P b syn bev (eV.subst Ξ_exp.letSubst)){rLs}).subst τ)
          (((extMap P b syn bev (eB.subst (Subst.lift Ξ_exp.letSubst))){rLs}).subst (Subst.lift τ)) ≡
        (((extMap P b syn bev (eB.subst (Subst.lift Ξ_exp.letSubst))){rLs}).subst (Subst.lift τ)).inst
          (((extMap P b syn bev (eV.subst Ξ_exp.letSubst)){rLs}).subst τ) : r :=
      Defeq.zeta hASort hVTy hRSort hBInst
    have hBconvInst : E₁[Ξ.toCtx] ⊢
        (eB'.subst (Subst.lift Ξ.letSubst)).inst (eV'.subst Ξ.letSubst) ≡
        (((extMap P b syn bev (eB.subst (Subst.lift Ξ_exp.letSubst))){rLs}).subst (Subst.lift τ)).inst
          (((extMap P b syn bev (eV.subst Ξ_exp.letSubst)){rLs}).subst τ) : r := by
      have h1 : (eB'.subst (Subst.lift Ξ.letSubst)).inst (eV'.subst Ξ.letSubst) =
          eB'.subst (Ξ.snocLet eA' eV').letSubst := by
        simp [LocalContext.letSubst, subst_lift_inst]
      rw [h1, ← hBInstEq]; exact hconvB
    refine ⟨.letE tA tV tB, .letE eA' eV' eB', ?_, .letE hrdA hrdV hrdB, ?_⟩
    · change (GenTerm.toTerm? gA).bind (fun x => (GenTerm.toTerm? gV).bind fun y =>
        (GenTerm.toTerm? gB).bind fun z => some (Term.letE x y z)) = _
      rw [htoA, htoV, htoB]; rfl
    · exact hRConv.symm.conv (hzetaL.trans (hBconvInst.trans hzetaR.symm))

private theorem restoreConvAt_proj (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) (hd : SessionHead) (idx : Nat) (s : OpenTerm)
    (ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < (OpenTermH.proj hd idx s).treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁) :
    RestoreConvAt P b syn bev hlay ctorNames (.proj hd idx s) := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hext := blockRoles_extends P b syn bev
  cases hd with
  | priv a => cases hpriv
  | name owner =>
    change restoreExprT syn.genP M.template M.recName (.proj (.name owner) idx (OpenTerm.toGen s)) = some g' at hrest
    rw [restoreExprT_proj] at hrest
    simp only [Option.map_eq_some_iff] at hrest
    obtain ⟨gs, hgs, rfl⟩ := hrest
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s_exp sSort c hi ls_p v_p ps_raw fieldIdx d_exp hco hdec huniq hlt hfi hrs hsty _ hgp =>
      obtain ⟨η₀, hco₀, rfl⟩ := axRoles_coord_ind_reflect hco
      obtain ⟨η₁, d₀, hη₁, hd₀, rfl⟩ := axRoles_indDecor_reflect (b.types.length + syn.registry.length) (Nat.le_refl _) hdec
      have hηEq : η₁ = η₀ := by
        have h1 : η₀.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs =
            η₁.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs := by
          simpa [axEnvPrefix_sigs] using hη₁
        have hmapInj : ∀ {ζ₁ ζ₂ : Sigs} {sig : Sig} (pre : ζ₁ ⟶ ζ₂) {x y : Head ζ₁ sig},
            x.map pre = y.map pre → x = y := by
          intro ζ₁ ζ₂ sig pre; induction pre with
          | refl => intro _ _ h; exact h
          | step _ ih => intro _ _ h; exact ih (Head.there.inj h)
        exact hmapInj _ h1.symm
      subst hηEq
      -- Compute lifted `canonicalProjTerm`
      let stepE : P.E.as ⟶ E₁.as := Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl
      let pre₁ : punitEnv.as ⟶ E₁.as := P.pre.step (entry := .inductive I)
      let ls₁ : Fin ι.nlevels → Level syn.recUniverses.length := fun k => (ls_p k){rLs}
      let v₁ : Level syn.recUniverses.length := v_p{rLs}
      let ps_targ : Fin ι.nparams → Expr _ syn.recUniverses.length m₂ :=
        fun p => ((extMap P b syn bev ((ps_raw p).subst Ξ_exp.letSubst)){rLs}).subst τ
      let s_targ : Expr _ syn.recUniverses.length m₂ :=
        ((extMap P b syn bev (s_exp.subst Ξ_exp.letSubst)){rLs}).subst τ
      have hcpLift : ((extMap P b syn bev ((canonicalProjTerm bev.fe.expEnv
            (η₁.map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
            (Head.here.map (axPre P.pre bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs)
            sSort c hi ls_p v_p ps_raw fieldIdx s_exp).subst Ξ_exp.letSubst)){rLs}).subst τ =
          canonicalProjTerm E₁ (.there η₁) (Head.here.map pre₁.sigs)
            sSort c hi ls₁ v₁ ps_targ fieldIdx s_targ := by
        rw [canonicalProjTerm_subst]
        have hseed : Head.here.map (axPre P.pre bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs =
            (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)) := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        have hseed2 : (Head.here.map P.pre.sigs).map stepE.sigs = Head.here.map pre₁.sigs := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        rw [hseed, ← hseed2]
        have hax := axMap_canonicalProjTerm (E₀ := P.E) bev.fe.A stepE (extTerm P b syn bev)
          η₁ (Head.here.map P.pre.sigs) sSort c hi ls_p v_p
          (fun p => (ps_raw p).subst Ξ_exp.letSubst) fieldIdx (s_exp.subst Ξ_exp.letSubst)
        have hcp1 : extMap P b syn bev (canonicalProjTerm bev.fe.expEnv
              (η₁.map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
              ((Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
              sSort c hi ls_p v_p (fun p => (ps_raw p).subst Ξ_exp.letSubst) fieldIdx (s_exp.subst Ξ_exp.letSubst)) =
            canonicalProjTerm E₁ (η₁.map stepE.sigs) ((Head.here.map P.pre.sigs).map stepE.sigs)
              sSort c hi ls_p v_p
              (fun p => extMap P b syn bev ((ps_raw p).subst Ξ_exp.letSubst)) fieldIdx
              (extMap P b syn bev (s_exp.subst Ξ_exp.letSubst)) := hax
        rw [hcp1, canonicalProjTerm_instL, canonicalProjTerm_subst]
        rfl
      rw [hcpLift] at hty ⊢
      have hgp' : TelescopeProjOK (Leap.SessionTheory.axEnv P.E bev.fe.A)
          (η₁.map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
          ((Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
          sSort c hi ls_p v_p (d₀.ctorPerm (.inl sSort) c)
          ((d₀.srcFields (.inl sSort) c).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))) ⟨idx, hlt⟩ := by
        have hseed : Head.here.map (axPre P.pre bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs =
            (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)) := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        have hpre := axEnvPrefix_sigs P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)
        have hsrc : ((hη₁ ▸ d₀.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _))).srcFields (.inl sSort) c) =
            (d₀.srcFields (.inl sSort) c).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)) := by
          have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) (hp : p₁ = p₂)
              (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E bev.fe.A) (η₁.map p₂)),
              d'.srcFields (.inl sSort) c = (d₀.srcFields (.inl sSort) c).map p₂ →
              (hη ▸ d').srcFields (.inl sSort) c = (d₀.srcFields (.inl sSort) c).map p₁ := by
            intro _ _ hp _ _ h; subst hp; exact h
          exact hgo _ _ hpre.symm hη₁ _ rfl
        have hperm : (hη₁ ▸ d₀.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _))).ctorPerm (.inl sSort) c =
            d₀.ctorPerm (.inl sSort) c := by
          have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) (hp : p₁ = p₂)
              (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E bev.fe.A) (η₁.map p₂)),
              (hη ▸ d').ctorPerm (.inl sSort) c = d'.ctorPerm (.inl sSort) c := by
            intro _ _ hp _ _; subst hp; rfl
          exact hgo _ _ hpre.symm hη₁ _
        rw [hseed, hsrc, hperm] at hgp; exact hgp
      have hgp₀ := telescopeProjOK_descend_axEnv bev.fe (punitHead_block P) hgp'
      have hgp₁_base : TelescopeProjOK E₁ (.there η₁) (Head.here.map pre₁.sigs) sSort c hi ls_p v_p
          (d₀.ctorPerm (.inl sSort) c) ((d₀.map stepE).srcFields (.inl sSort) c) ⟨idx, hlt⟩ := by
        have h1 := hgp₀.1.map stepE
        have hseed : (punitHead P).map stepE.sigs = Head.here.map pre₁.sigs := by
          unfold punitHead; rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        rw [hseed] at h1
        exact ⟨h1, Leap.SessionTheory.propProjTelescopeOK_map stepE (sigsPrefix_eq _ _) hgp₀.2⟩
      have hgp₁ : TelescopeProjOK E₁ (.there η₁) (Head.here.map pre₁.sigs) sSort c hi ls₁ v₁
          (d₀.ctorPerm (.inl sSort) c) ((d₀.map stepE).srcFields (.inl sSort) c) ⟨idx, hlt⟩ :=
        hgp₁_base.instL rLs
      have hfi' : fieldIdx = splitFields ((d₀.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) := by
        have hpre := axEnvPrefix_sigs P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)
        have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) (hp : p₁ = p₂)
            (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E bev.fe.A) (η₁.map p₂)),
            (hη ▸ d').ctorPerm (.inl sSort) c = d'.ctorPerm (.inl sSort) c := by
          intro _ _ hp _ _; subst hp; rfl
        rw [hgo _ _ hpre.symm hη₁ _] at hfi; exact hfi
      obtain ⟨_, hsTargTy⟩ := canonicalProjTerm_typing_inv hE₁ hty
      obtain ⟨ts', s', htoS, hrdS, hconvS⟩ := ihLt (by simp [OpenTermH.treeSize]) hgs hpriv hav.2
        hΓ hτ_wf hτ_comm hrs hsTargTy
      let ps₁ : Fin ι.nparams → Expr _ syn.recUniverses.length n :=
        fun p => (ps_targ p).rename (localTeleEmbed Ξ)
      have hps₁_sub : ∀ p, (ps₁ p).subst Ξ.letSubst = ps_targ p :=
        fun p => expr_rename_localTeleEmbed_subst Ξ (ps_targ p)
      have hs'Ty : E₁[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst :
          .ind (.there η₁) sSort ls₁ (fun p => (ps₁ p).subst Ξ.letSubst) hi.elim := by
        simp only [hps₁_sub]; exact hconvS.left
      have hrdProj : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ (.proj owner idx ts')
          (canonicalProjTerm E₁ (.there η₁) (Head.here.map pre₁.sigs) sSort c hi ls₁ v₁ ps₁ fieldIdx s') :=
        .proj (hext.coord_mono _ _ hco₀) (hext.indDecor_mono η₁ d₀ hd₀) huniq hlt hfi'
          hrdS hs'Ty (fun _ => trivial) hgp₁
      refine ⟨.proj owner idx ts', _, ?_, hrdProj, ?_⟩
      · change (GenTerm.toTerm? gs).bind (fun x => some (Term.proj owner idx x)) = _
        rw [htoS]; rfl
      · rw [canonicalProjTerm_subst]
        have hpsFun : (fun p => (ps₁ p).subst Ξ.letSubst) = ps_targ := funext hps₁_sub
        rw [hpsFun]
        exact (canonicalProjTerm_congr_maj hE₁ hΓ hconvS.symm hty).symm

private theorem restoreConv_priv_head (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {n m : Nat} {Ξ_exp : LocalContext (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n m} {φ : Nat → Option (Var n)}
    {a : Nat} {ehd : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n}
    (hhdRd : Reads bev.fe.expEnv .all (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup Ξ_exp φ
      (OpenTerm.close bev.priv (.const (.priv a) (syn.universes.map ULevel.param))) ehd) :
    ∃ a' : Fin syn.registry.length, a'.val = a ∧
      ehd = (Expr.const (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (Fin.natAdd b.types.length a')) Level.param : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0).wkClosed := by
  cases hhdRd with
  | @const _ _ _ _ _ _ ls t₀ hlsDen hhdExp =>
    -- Identify `a < syn.registry.length` and `t₀` from `ρexp.head (bev.priv a) ls = some t₀`
    have haIn : ∃ a' : Fin syn.registry.length, a'.val = a := by
      simp only [SessionHead.close, Roles.head, Bind.bind, Option.bind_eq_some_iff] at hhdExp
      obtain ⟨rc, hco, _⟩ := hhdExp
      by_contra hnot
      have hne : ∀ j : Fin (b.types.length + syn.registry.length),
          j.val < b.types.length + syn.registry.length → expNamesFn b syn bev.priv j ≠ bev.priv a := by
        intro j _ hEq
        cases j using Fin.addCases with
        | left s =>
          simp only [expNamesFn, Fin.append_left] at hEq
          exact absurd (hEq ▸ primNamesFn_mem_blockRowNames b syn s) (bev.priv_fresh a).2
        | right a' =>
          simp only [expNamesFn, Fin.append_right] at hEq
          exact hnot ⟨a', bev.priv_inj hEq⟩
      have hnone := axRoles_coord_none P.ρ bev.fe.A (expNamesFn b syn bev.priv)
        (expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a' => (bev.priv_fresh a').2))
        (fun j => by
          cases j using Fin.addCases with
          | left s =>
            simp only [expNamesFn, Fin.append_left]
            exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s))
          | right a' =>
            simp only [expNamesFn, Fin.append_right]
            exact coord_none_of_not_mem_rows P (bev.priv_fresh a'.val).1)
        (b.types.length + syn.registry.length) (Nat.le_refl _) (bev.priv a)
        (coord_none_of_not_mem_rows P (bev.priv_fresh a).1) hne
      change (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).coord (bev.priv a) = none at hnone
      rw [hnone] at hco; cases hco
    obtain ⟨a', rfl⟩ := haIn
    -- Identify `ls = List.ofFn Level.param` and `t₀ = .const (famAxHeadOf ... (Fin.natAdd p a')) Level.param`
    have hlsParam : ls = List.ofFn (fun i : Fin syn.universes.length => Level.param i) := by
      have hblock : List.Forall₂ (ULevel.Denotes syn.universes) (syn.universes.map ULevel.param)
          (List.ofFn (fun i : Fin syn.universes.length => Level.param i)) := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp, fun i h1 h2 => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
        exact .param ⟨i, by simpa using h1⟩
      exact ULevel.Denotes.list_det bev.universes_nodup hlsDen hblock
    have hcoA : (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).coord (bev.priv a'.val) =
        some (.const .axiom syn.universes.length
          (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length)
            (Fin.natAdd b.types.length a'))) := by
      have h1 := axRoles_coord_fam P.ρ bev.fe.A (expNamesFn b syn bev.priv)
        (expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun x => (bev.priv_fresh x).2))
        (fun j => by
          cases j using Fin.addCases with
          | left s =>
            simp only [expNamesFn, Fin.append_left]
            exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s))
          | right x =>
            simp only [expNamesFn, Fin.append_right]
            exact coord_none_of_not_mem_rows P (bev.priv_fresh x.val).1)
        (b.types.length + syn.registry.length) (Nat.le_refl _)
        (Fin.natAdd b.types.length a') (Fin.natAdd b.types.length a').isLt
      dsimp only [expAxRoles]
      simpa only [expNamesFn, Fin.append_right, Fin.eta] using h1
    have ht₀Eq : t₀ = .const (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (Fin.natAdd b.types.length a')) Level.param := by
      simp only [SessionHead.close, Roles.head, Bind.bind, hcoA, Option.bind_some, Roles.denote,
        hlsParam, listToFinFun, List.length_ofFn, ↓reduceDIte, Option.map_some, Option.some.injEq] at hhdExp
      rw [← hhdExp]; congr 1; funext i; simp
    subst ht₀Eq
    exact ⟨a', rfl, rfl⟩

private theorem extMap_famAux_instL (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (a' : Fin syn.registry.length) :
    (extMap P b syn bev (Expr.const (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (Fin.natAdd b.types.length a')) Level.param : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0)){recLs P b syn bev hlay} =
      extAuxTerm P b syn bev a' (recLs P b syn bev hlay) := by
  rw [extMap, axMap_const_fam, Expr.wkClosed_eq_rename,
    show (Fin.elim0 : Ren 0 0) = Ren.id from funext fun v => v.elim0, Expr.rename_id]
  have hinst := (extAxInst P b syn bev hlay).term_instL (Fin.natAdd b.types.length a') Level.param (recLs P b syn bev hlay)
  simpa only [extAxInst, extTerm, toSortIdx_natAdd, Level.inst_param] using hinst

private theorem restoreConv_priv_sigma (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (a' : Fin syn.registry.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let rLs := recLs P b syn bev hlay
    ∀ {m₂ : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 m₂}
      {targetArgs : List (Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₂)}
      {T : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₂},
      (E₁[Γ] ⊢ ok) → (hnp : bev.fe.np ≤ targetArgs.length) →
      (E₁[Γ] ⊢ targetArgs.foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T) →
      ∃ σ_np : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₂,
        (E₁[Γ] ⊢ σ_np ⊣ (bev.fe.params.map (.step .refl)){rLs}) ∧
        (∀ q : Fin bev.fe.np, σ_np q = targetArgs[q.val]'(by omega)) := by
  intro I E₁ rLs m₂ Γ targetArgs T hΓ hnp hty
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hAuxHeadTy : E₁[Γ] ⊢ (extAuxTerm P b syn bev a' rLs).wkClosed :
      (Ctx.pi (.sort bev.fe.level{rLs})
        ((bev.fe.params.map stepSig){rLs} ++
          ((bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig){rLs})).wkClosed := by
    have hraw := ((extAxInst P b syn bev hlay).term_typed (Fin.natAdd b.types.length a') rLs).mono (K₂ := .all) (fun _ _ _ => trivial)
    have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl).sigs = stepSig :=
      sigsPrefix_eq _ _
    have hpi_map : ∀ {a₀ b₀ : Nat} (Δ : Ctx P.ζ syn.universes.length a₀ b₀) (C : Expr P.ζ syn.universes.length b₀),
        (Δ.pi C).map stepSig = (Δ.map stepSig).pi (C.map stepSig) := by
      intro a₀ b₀ Δ; induction Δ with
      | nil => intro _; rfl
      | snoc _ A ih => intro C; exact ih (.forallE A C)
    have htyEq : ((bev.fe.teleTypes (Fin.natAdd b.types.length a')).map stepSig){rLs} =
        Ctx.pi (.sort bev.fe.level{rLs})
          ((bev.fe.params.map stepSig){rLs} ++
            ((bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig){rLs}) := by
      unfold FormerEv.teleTypes
      rw [hpi_map, Ctx.pi_instL, Ctx.map_append, Ctx.instL_append]
      rfl
    have hauxTyClosed : E₁[.nil] ⊢ extAuxTerm P b syn bev a' rLs :
        Ctx.pi (.sort bev.fe.level{rLs})
          ((bev.fe.params.map stepSig){rLs} ++
            ((bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig){rLs}) := by
      rw [← htyEq]
      simpa only [extAxInst, extTerm, toSortIdx_natAdd, hpre, Expr.map_instL] using hraw
    exact hauxTyClosed.wkClosed
  -- Use `apps_pi_typing_inv_closed` on `targetArgs.take bev.fe.np` to get `SubstWF`!
  have htakeTy : ∃ T_np, E₁[Γ] ⊢ (targetArgs.take bev.fe.np).foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T_np := by
    have hty' : E₁[Γ] ⊢ targetArgs.foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T := hty
    have hsp : targetArgs = targetArgs.take bev.fe.np ++ targetArgs.drop bev.fe.np :=
      (List.take_append_drop bev.fe.np targetArgs).symm
    rw [hsp, List.foldl_append] at hty'
    exact foldl_app_typed_head _ _ _ hty'
  obtain ⟨T_np, hT_np⟩ := htakeTy
  have hParamsEq : (E₁.get .here).block.params = bev.fe.params.map (.step .refl) := rfl
  have hΔ_params_wf : E₁[(bev.fe.params.map stepSig){rLs}] ⊢ ok := by
    have h1 := hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hParamsEq] at h1
    simpa [stepSig] using h1.appendCtxWF .nil
  have hAuxHeadTy' : E₁[Γ] ⊢ (extAuxTerm P b syn bev a' rLs).wkClosed :
      (((bev.fe.params.map stepSig){rLs}).pi
        ((((bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig){rLs}).pi
          (.sort bev.fe.level{rLs}))).wkClosed := by
    rw [← ctx_pi_append]; exact hAuxHeadTy
  obtain ⟨σ_np, hσ_np_wf, hσ_np_vals, _⟩ := apps_pi_typing_inv_closed hE₁ hΓ
    hΔ_params_wf hAuxHeadTy' (by rw [List.length_take]; omega) hT_np
  refine ⟨σ_np, hσ_np_wf, fun q => ?_⟩
  have h1 := hσ_np_vals q
  simp only [List.getElem_take] at h1
  exact h1

private theorem restoreConv_priv_main (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) {t : OpenTerm} (a' : Fin syn.registry.length)
    (ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < (t).treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁)
    (hprivArgs : ∀ x ∈ t.spine.2, privLevelsOk (syn.universes.map ULevel.param) x)
    (havArgs : ∀ x ∈ t.spine.2, x.AvoidsPriv bev.priv)
    (hnpLe : bev.fe.np ≤ t.spine.2.length) :
    let M := restoreMaps b syn ctorNames
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    ∀ {n m₁ m₂ : Nat}
      {Ξ_exp : LocalContext (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n m₁}
      {Ξ : LocalContext (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n m₂}
      {φ : Nat → Option (Var n)}
      {T : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₂}
      {τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₁ m₂}
      {eargs : List (Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n)}
      {rs_g : List GenTerm} {base_g : GenTerm},
      (E₁[Ξ.toCtx] ⊢ ok) →
      (E₁[Ξ.toCtx] ⊢ τ ⊣ (extMapCtx P b syn bev Ξ_exp.toCtx){rLs}) →
      (∀ v : Var n, ∃ Tv, E₁[Ξ.toCtx] ⊢ Ξ.letSubst v ≡ ((extMap P b syn bev (Ξ_exp.letSubst v)){rLs}).subst τ : Tv) →
      List.Forall₂ (fun a ea => Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup Ξ_exp φ
        (OpenTerm.close bev.priv a) ea) t.spine.2 eargs →
      (t.spine.2.map OpenTerm.toGen).mapM (restoreExprT syn.genP M.template M.recName) = some rs_g →
      instLamsT (OpenTermH.bindRaw true syn.genP
        (auxTemplate syn.genP (syn.registry[a']).key (syn.registry[a']).key.containerOcc)) (rs_g.take bev.fe.np) = some base_g →
      (E₁[Ξ.toCtx] ⊢ (eargs.map fun x => ((extMap P b syn bev (x.subst Ξ_exp.letSubst)){rLs}).subst τ).foldl Expr.app
        (extAuxTerm P b syn bev a' rLs).wkClosed : T) →
      ∃ (t' : Term) (e' : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n),
        GenTerm.toTerm? (OpenTermH.apps base_g (rs_g.drop bev.fe.np)) = some t' ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ t' e' ∧
        (E₁[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst ≡ (eargs.map fun x => ((extMap P b syn bev (x.subst Ξ_exp.letSubst)){rLs}).subst τ).foldl
          Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T) := by
  intro M I E₁ ρ₁ ρexp rLs hnd_rec n m₁ m₂ Ξ_exp Ξ φ T τ eargs rs_g base_g hΓ hτ_wf hτ_comm hargsRd hrs_g hinst_g hty
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  let targetArgs := eargs.map fun x => ((extMap P b syn bev (x.subst Ξ_exp.letSubst)){rLs}).subst τ
  have hargsLenEq : eargs.length = t.spine.2.length := hargsRd.length_eq.symm
  have htargetLen : targetArgs.length = t.spine.2.length := by simp [targetArgs, hargsLenEq]
  obtain ⟨σ_np, hσ_np_wf, hval⟩ :=
    restoreConv_priv_sigma P b syn bev hlay a' (targetArgs := targetArgs) hΓ (by omega) hty
  have hargListTy : ∀ (idx : Nat) (hidx : idx < targetArgs.length), ∃ T_idx, E₁[Ξ.toCtx] ⊢ targetArgs[idx]'hidx : T_idx :=
    foldl_app_typed_args targetArgs _ T hty
  have hrsLen : rs_g.length = t.spine.2.length := by
    rw [← (list_mapM_getElem hrs_g).1, List.length_map]
  have hrsGet : ∀ (i : Nat) (hi : i < t.spine.2.length),
      restoreExprT syn.genP M.template M.recName (OpenTerm.toGen (t.spine.2[i]'hi)) = some (rs_g[i]'(by omega)) :=
    fun i hi => by
      have h := (list_mapM_getElem hrs_g).2 i (by rw [List.length_map]; exact hi) (by omega)
      simpa only [List.getElem_map] using h
  -- Apply IH to every argument `i : Fin t.spine.2.length`
  have hIH_all : ∀ i : Fin t.spine.2.length,
      ∃ (ti' : Term) (ei' : Expr _ syn.recUniverses.length n),
        GenTerm.toTerm? (rs_g[i.val]'(by rw [hrsLen]; exact i.isLt)) = some ti' ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ ti' ei' ∧
        (∀ Ti, (E₁[Ξ.toCtx] ⊢ targetArgs[i.val]'(by rw [htargetLen]; exact i.isLt) : Ti) →
          E₁[Ξ.toCtx] ⊢ ei'.subst Ξ.letSubst ≡ targetArgs[i.val]'(by rw [htargetLen]; exact i.isLt) : Ti) := by
    intro i
    have hiTarget : i.val < targetArgs.length := by omega
    obtain ⟨T0, hT0⟩ := hargListTy i.val hiTarget
    have htargetEq : targetArgs[i.val]'hiTarget =
        ((extMap P b syn bev ((eargs[i.val]'(by omega)).subst Ξ_exp.letSubst)){rLs}).subst τ := by
      simp [targetArgs]
    have hr_i := (List.forall₂_iff_get.mp hargsRd).2 i.val i.isLt (by omega)
    simp only [List.get_eq_getElem] at hr_i
    obtain ⟨ti', ei', hto_i, hrd_i, hconv_i⟩ := ihLt
      (OpenTermH.treeSize_spine_lt t _ (List.getElem_mem i.isLt))
      (hrsGet i.val i.isLt)
      (hprivArgs _ (List.getElem_mem i.isLt))
      (havArgs _ (List.getElem_mem i.isLt))
      hΓ hτ_wf hτ_comm hr_i (htargetEq ▸ hT0)
    refine ⟨ti', ei', hto_i, hrd_i, fun Ti hTi => ?_⟩
    have hEqT := Defeq.uniqTy hE₁ hΓ hT0 hTi
    exact hEqT.conv (htargetEq ▸ hconv_i)
  choose ts_fn es_fn hto_fn hrd_fn hconv_fn using hIH_all
  -- Build `ps_raw` for the first `bev.fe.np` arguments and prove `hps` + `ps ≡ targetArgs[0..np-1]`
  let ps_raw : Fin bev.fe.np → Expr _ syn.recUniverses.length n :=
    fun q => es_fn ⟨q.val, by omega⟩
  -- Prove `SubstWF` for `ps := fun q => (ps_raw q).subst Ξ.letSubst` and componentwise `Defeq` to `σ_np`
  have hps_wf_and_eq :
      (E₁[Ξ.toCtx] ⊢ (fun q => (ps_raw q).subst Ξ.letSubst) ⊣ (E₁.get .here).block.params{rLs}) ∧
      (∀ q : Fin bev.fe.np,
        E₁[Ξ.toCtx] ⊢ (ps_raw q).subst Ξ.letSubst ≡ σ_np q :
          (((bev.fe.params.map (.step .refl)){rLs}).get q).subst σ_np) := by
    have hconv : ∀ q : Fin bev.fe.np,
        E₁[Ξ.toCtx] ⊢ (ps_raw q).subst Ξ.letSubst ≡ σ_np q :
          (((bev.fe.params.map (.step .refl)){rLs}).get q).subst σ_np := by
      intro q
      have hqTy := hσ_np_wf q
      have h1 := hconv_fn ⟨q.val, by omega⟩ _ (hval q ▸ hqTy)
      rwa [← hval q] at h1
    refine ⟨?_, hconv⟩
    -- Build `SubstWF` inductively on `q` using `paramType_congr`
    have hgetPt : ∀ q : Fin (blockSig P b syn bev).nparams,
        (((bev.fe.params.map (.step .refl)){rLs}).get q).subst σ_np =
          (E₁.get .here).block.paramType rLs σ_np q := fun q => by
      unfold Inductive.paramType
      rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Ctx.entry_instL, Expr.rename_subst]
      congr 1
    have hpsTyped : ∀ q : Fin (blockSig P b syn bev).nparams,
        E₁[Ξ.toCtx] ⊢ (ps_raw q).subst Ξ.letSubst :
          (E₁.get .here).block.paramType rLs (fun q => (ps_raw q).subst Ξ.letSubst) q := by
      intro q
      have hq1 := (hconv q).left
      rw [hgetPt q] at hq1
      have hpc := hB.paramType_congr (ls := rLs) q (fun q' => hgetPt q' ▸ (hconv q').symm)
      exact hpc.conv hq1
    exact params_substWF hpsTyped
  have ⟨hps_wf, hps_eq⟩ := hps_wf_and_eq
  -- Now apply `auxTemplate_reads_ind` on `rs_g.take bev.fe.np`!
  have htakeForall : List.Forall₂ (fun g t => GenTerm.toTerm? g = some t)
      (rs_g.take bev.fe.np) (List.ofFn fun q : Fin bev.fe.np => ts_fn ⟨q.val, by omega⟩) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hrsLen]; omega, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn]
    exact hto_fn ⟨i, by rw [List.length_take] at h1; omega⟩
  obtain ⟨g_ind, t_ind, hinst_ind, hto_ind, hrd_ind⟩ :=
    auxTemplate_reads_ind P b syn bev hlay a' (vs := rs_g.take bev.fe.np)
      (ts := List.ofFn fun q : Fin bev.fe.np => ts_fn ⟨q.val, by omega⟩)
      (by simp [hrsLen]; omega) htakeForall hΓ
      (fun q => by
        simp only [List.getElem_ofFn]
        exact hrd_fn ⟨q.val, by omega⟩)
      hps_wf
  rw [hinst_ind] at hinst_g; cases hinst_g
  -- Convert `(indHeadSpec ...).apps (auxParams.subst ps)` ≡ `(extAuxTerm a' rLs).wkClosed.apps ps` ≡ `(extAuxTerm a' rLs).wkClosed.apps σ_np`
  have hIndDefeq : E₁[Ξ.toCtx] ⊢
      ((indHeadSpec E₁ (.there (bev.entry a').η) (bev.entry a').sort (fun k => ((bev.entry a').us k){rLs})).term.wkClosed.apps
        fun q => ((auxParams P b syn bev a' q){rLs}).subst (fun p => (ps_raw p).subst Ξ.letSubst)) ≡
      (extAuxTerm P b syn bev a' rLs).wkClosed.apps (fun p => (ps_raw p).subst Ξ.letSubst) :
      (Ctx.substN (fun p => (ps_raw p).subst Ξ.letSubst) (bev.fe.nidx (Fin.natAdd b.types.length a'))
        (((bev.fe.indices (Fin.natAdd b.types.length a')).map (.step .refl)){rLs})).pi (.sort bev.fe.level{rLs}) :=
    (extAuxTerm_apps_defeq_indHead P b syn bev hlay a' rLs _ hΓ hps_wf).symm
  -- Show `(extAuxTerm a' rLs).wkClosed.apps ps ≡ (targetArgs.take bev.fe.np).foldl Expr.app (extAuxTerm a' rLs).wkClosed`
  have hAppsEq : ∀ (xs : Fin bev.fe.np → Expr _ syn.recUniverses.length m₂),
      (extAuxTerm P b syn bev a' rLs).wkClosed.apps xs =
        (List.ofFn xs).foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed := by
    intro xs
    have hgo : ∀ (k : Nat) (f : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₂)
        (xs : Fin k → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₂),
        f.apps xs = (List.ofFn xs).foldl Expr.app f := by
      intro m; induction m with
      | zero => intro f xs; rfl
      | succ m ihm =>
        intro f xs
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ihm]
        exact Expr.apps_last f xs
    exact hgo bev.fe.np _ xs
  have hPrefixConv : ∃ T_p,
      E₁[Ξ.toCtx] ⊢
        ((indHeadSpec E₁ (.there (bev.entry a').η) (bev.entry a').sort (fun k => ((bev.entry a').us k){rLs})).term.wkClosed.apps
          fun q => ((auxParams P b syn bev a' q){rLs}).subst (fun p => (ps_raw p).subst Ξ.letSubst)) ≡
        (targetArgs.take bev.fe.np).foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T_p := by
    -- Apply `Defeq.appDF` for each of the `bev.fe.np` arguments using `hps_eq`
    -- Directly build `Defeq` step by step over `m ≤ bev.fe.np`
    have hstep : ∀ (m : Nat) (hm : m ≤ bev.fe.np),
        ∃ Tm, E₁[Ξ.toCtx] ⊢
          ((List.ofFn fun q : Fin m => (ps_raw ⟨q.val, by omega⟩).subst Ξ.letSubst).foldl Expr.app
            (extAuxTerm P b syn bev a' rLs).wkClosed) ≡
          ((targetArgs.take m).foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed) : Tm := by
      intro m; induction m with
      | zero =>
        intro _; exact foldl_app_typed_head targetArgs _ T hty
      | succ m ihm =>
        intro hm
        obtain ⟨Tm, hTm⟩ := ihm (Nat.le_of_succ_le hm)
        have hmLt : m < targetArgs.length := by omega
        have htakeM1 : targetArgs.take (m + 1) = targetArgs.take m ++ [targetArgs[m]'hmLt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hmLt, Option.toList_some]
        have hofFnM1 : (List.ofFn fun q : Fin (m + 1) => (ps_raw ⟨q.val, by omega⟩).subst Ξ.letSubst) =
            (List.ofFn fun q : Fin m => (ps_raw ⟨q.val, by omega⟩).subst Ξ.letSubst) ++
              [(ps_raw ⟨m, hm⟩).subst Ξ.letSubst] := by
          rw [List.ofFn_succ', List.concat_eq_append]; rfl
        rw [htakeM1, hofFnM1, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
        -- From typing of `(targetArgs.take (m+1)).foldl ...` get typing of `app`
        have hAppM1Ty : ∃ T', E₁[Ξ.toCtx] ⊢
            .app ((targetArgs.take m).foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed)
              (targetArgs[m]'hmLt) : T' := by
          have hty' : E₁[Ξ.toCtx] ⊢ targetArgs.foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T := hty
          have hsp : targetArgs = targetArgs.take (m + 1) ++ targetArgs.drop (m + 1) :=
            (List.take_append_drop (m + 1) targetArgs).symm
          rw [hsp, List.foldl_append] at hty'
          obtain ⟨T', hT'⟩ := foldl_app_typed_head _ _ _ hty'
          rw [htakeM1, List.foldl_append, List.foldl_cons, List.foldl_nil] at hT'
          exact ⟨T', hT'⟩
        obtain ⟨T', hT'⟩ := hAppM1Ty
        obtain ⟨A_m, B_m, hf_m, hx_m, _⟩ := Defeq.app_inv hT'
        have hTmPi := (Defeq.uniqTy hE₁ hΓ hTm.right hf_m).conv hTm
        have hxEq := hconv_fn ⟨m, by omega⟩ A_m hx_m
        exact ⟨_, defeq_app hTmPi hxEq⟩
    obtain ⟨T_p, hT_p⟩ := hstep bev.fe.np (Nat.le_refl _)
    rw [← hAppsEq] at hT_p
    have hT_p' := (Defeq.uniqTy hE₁ hΓ hIndDefeq.right hT_p.left).conv hIndDefeq
    exact ⟨T_p, hT_p'.trans hT_p⟩
  obtain ⟨T_p, hT_p⟩ := hPrefixConv
  -- Now fold the remaining arguments `rs_g.drop bev.fe.np` onto `base_g` and `t_ind`!
  have hDropFold : ∀ (k_rem : Nat) (hk : bev.fe.np + k_rem ≤ t.spine.2.length),
      ∃ (t_k : Term) (e_k : Expr _ syn.recUniverses.length n) (T_k : Expr _ syn.recUniverses.length m₂),
        GenTerm.toTerm? (OpenTermH.apps base_g ((rs_g.drop bev.fe.np).take k_rem)) = some t_k ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ t_k e_k ∧
        (E₁[Ξ.toCtx] ⊢ e_k.subst Ξ.letSubst ≡
          (targetArgs.take (bev.fe.np + k_rem)).foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T_k) := by
    intro k_rem; induction k_rem with
    | zero =>
      intro _
      refine ⟨t_ind, _, T_p, by simpa [OpenTermH.apps] using hto_ind, hrd_ind, ?_⟩
      have hsubstEq : ((indHeadSpec E₁ (.there (bev.entry a').η) (bev.entry a').sort (fun k => ((bev.entry a').us k){rLs})).term.wkClosed.apps
            fun q => ((auxParams P b syn bev a' q){rLs}).subst ps_raw).subst Ξ.letSubst =
          (indHeadSpec E₁ (.there (bev.entry a').η) (bev.entry a').sort (fun k => ((bev.entry a').us k){rLs})).term.wkClosed.apps
            fun q => ((auxParams P b syn bev a' q){rLs}).subst (fun p => (ps_raw p).subst Ξ.letSubst) := by
        rw [Expr.subst_apps, Expr.wkClosed_subst]
        congr 1; funext q; rw [Expr.subst_subst]
      rw [Nat.add_zero]
      change E₁[Ξ.toCtx] ⊢ (((indHeadSpec E₁ (.there (bev.entry a').η) (bev.entry a').sort (fun k => ((bev.entry a').us k){rLs})).term.wkClosed.apps
            fun q => ((auxParams P b syn bev a' q){rLs}).subst ps_raw).subst Ξ.letSubst) ≡ _ : T_p
      rw [hsubstEq]
      exact hT_p
    | succ k_rem ihk =>
      intro hk
      obtain ⟨t_k, e_k, T_k, hto_k, hrd_k, hconv_k⟩ := ihk (by omega)
      let idx := bev.fe.np + k_rem
      have hidxLt : idx < t.spine.2.length := by omega
      have hidxTarget : idx < targetArgs.length := by omega
      have htakeDrop : (rs_g.drop bev.fe.np).take (k_rem + 1) =
          (rs_g.drop bev.fe.np).take k_rem ++ [rs_g[idx]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by omega), Option.toList_some]
      have htakeTarg : targetArgs.take (bev.fe.np + (k_rem + 1)) =
          targetArgs.take idx ++ [targetArgs[idx]'hidxTarget] := by
        rw [show bev.fe.np + (k_rem + 1) = idx + 1 from by omega, List.take_add_one,
          List.getElem?_eq_getElem hidxTarget, Option.toList_some]
      have hAppTy : ∃ T', E₁[Ξ.toCtx] ⊢
          .app ((targetArgs.take idx).foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed)
            (targetArgs[idx]'hidxTarget) : T' := by
        have hty' : E₁[Ξ.toCtx] ⊢ targetArgs.foldl Expr.app (extAuxTerm P b syn bev a' rLs).wkClosed : T := hty
        have hsp : targetArgs = targetArgs.take (idx + 1) ++ targetArgs.drop (idx + 1) :=
          (List.take_append_drop (idx + 1) targetArgs).symm
        rw [hsp, List.foldl_append] at hty'
        obtain ⟨T', hT'⟩ := foldl_app_typed_head _ _ _ hty'
        rw [show targetArgs.take (idx + 1) = targetArgs.take idx ++ [targetArgs[idx]'hidxTarget] by
          rw [List.take_add_one, List.getElem?_eq_getElem hidxTarget, Option.toList_some],
          List.foldl_append, List.foldl_cons, List.foldl_nil] at hT'
        exact ⟨T', hT'⟩
      obtain ⟨T', hT'⟩ := hAppTy
      obtain ⟨A_i, B_i, hf_i, hx_i, _⟩ := Defeq.app_inv hT'
      have hconv_k' := (Defeq.uniqTy hE₁ hΓ hconv_k.right hf_i).conv hconv_k
      have hx_eq := hconv_fn ⟨idx, hidxLt⟩ A_i hx_i
      refine ⟨.app t_k (ts_fn ⟨idx, hidxLt⟩), .app e_k (es_fn ⟨idx, hidxLt⟩),
        B_i.inst ((es_fn ⟨idx, hidxLt⟩).subst Ξ.letSubst), ?_,
        .app hrd_k (hrd_fn ⟨idx, hidxLt⟩), ?_⟩
      · rw [htakeDrop]
        have happs1 : OpenTermH.apps base_g ((rs_g.drop bev.fe.np).take k_rem ++ [rs_g[idx]'(by omega)]) =
            .app (OpenTermH.apps base_g ((rs_g.drop bev.fe.np).take k_rem)) (rs_g[idx]'(by omega)) := by
          simp [OpenTermH.apps, List.foldl_append]
        rw [happs1]
        change (GenTerm.toTerm? _).bind (fun x => (GenTerm.toTerm? _).bind fun y => some (Term.app x y)) = _
        rw [hto_k, hto_fn ⟨idx, hidxLt⟩]; rfl
      · rw [htakeTarg, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact defeq_app hconv_k' hx_eq
  obtain ⟨t_fin, e_fin, T_fin, hto_fin, hrd_fin, hconv_fin⟩ :=
    hDropFold (t.spine.2.length - bev.fe.np) (by omega)
  have hdropTake : (rs_g.drop bev.fe.np).take (t.spine.2.length - bev.fe.np) = rs_g.drop bev.fe.np :=
    List.take_of_length_le (by simp [hrsLen])
  have htakeAll : targetArgs.take (bev.fe.np + (t.spine.2.length - bev.fe.np)) = targetArgs :=
    List.take_of_length_le (by omega)
  rw [hdropTake] at hto_fin
  rw [htakeAll] at hconv_fin
  exact ⟨t_fin, e_fin, hto_fin, hrd_fin, (Defeq.uniqTy hE₁ hΓ hconv_fin.right hty).conv hconv_fin⟩

private theorem restoreConvAt_priv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) {t : OpenTerm}
    (hprivHead : ∃ a us, t.spine.1 = .const (.priv a) us)
    (ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < (t).treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁) :
    RestoreConvAt P b syn bev hlay ctorNames t := by
  unfold RestoreConvAt
  intro M I E₁ ρ₁ ρexp rLs hnd_rec blockLs g' n m₁ m₂ Ξ_exp Ξ φ e T τ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  have hgenPLen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hLiftWkClosed : ∀ (x : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0)
      {n m₁ m₂ : Nat} (Ξ_exp : LocalContext _ syn.universes.length n m₁) (τ : Subst _ syn.recUniverses.length m₁ m₂),
      ((extMap P b syn bev (x.wkClosed.subst Ξ_exp.letSubst)){rLs}).subst τ =
      ((extMap P b syn bev x){rLs}).wkClosed := fun x _ _ _ Ξ_exp τ => extMap_wkClosed_subst P b syn bev hlay x Ξ_exp τ
  obtain ⟨a, us, hhdEq⟩ := hprivHead
  have ⟨hprivHd, hprivArgs⟩ := openTerm_privLevelsOk_spine_iff.mp hpriv
  rw [hhdEq] at hprivHd
  have husEq : us = blockLs := hprivHd
  subst husEq
  obtain ⟨ehd, eargs, rfl, hhdRd, hargsRd⟩ := reads_close_spine t hrd
  rw [hhdEq] at hhdRd
  obtain ⟨a', rfl, rfl⟩ := restoreConv_priv_head P b syn bev hhdRd
  have hextAux : (extMap P b syn bev (.const (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length)
      (Fin.natAdd b.types.length a')) Level.param)){rLs} = extAuxTerm P b syn bev a' rLs :=
    extMap_famAux_instL P b syn bev hlay a'
  -- Unpack `restoreExprT` on `OpenTerm.toGen t`
  have hspGen : (OpenTerm.toGen t).spine = (.const (.privFam a'.val) blockLs, t.spine.2.map OpenTerm.toGen) := by
    rw [OpenTerm.toGen, openTermH_spine_mapHead, hhdEq]; rfl
  rw [restoreExprT_const_spine syn.genP M.template M.recName hspGen] at hrest
  have hrecNone : M.recName (.privFam a'.val) = none := rfl
  have htmSome : M.template (.privFam a'.val) =
      some (auxTemplate syn.genP (syn.registry[a']).key (syn.registry[a']).key.containerOcc) := by
    simp [M, restoreMaps, a'.isLt]
  simp only [hrecNone, htmSome, List.length_map, hgenPLen] at hrest
  by_cases hnpLe : bev.fe.np ≤ t.spine.2.length
  · simp only [hnpLe, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
    obtain ⟨rs_g, hrs_g, base_g, hinst_g, rfl⟩ := hrest
    -- Lift the spine expression `eargs.foldl Expr.app t₀.wkClosed` into `E₁[Ξ.toCtx]`
    have hliftFold : ∀ (xs : List (Expr _ syn.universes.length n)) (hd : Expr _ syn.universes.length n),
        ((extMap P b syn bev ((xs.foldl Expr.app hd).subst Ξ_exp.letSubst)){rLs}).subst τ =
        (xs.map fun x => ((extMap P b syn bev (x.subst Ξ_exp.letSubst)){rLs}).subst τ).foldl Expr.app
          (((extMap P b syn bev (hd.subst Ξ_exp.letSubst)){rLs}).subst τ) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons x xs ihx =>
        intro hd; exact ihx (.app hd x)
    rw [hliftFold, hLiftWkClosed, hextAux] at hty ⊢
    exact restoreConv_priv_main P b syn bev hlay ctorNames a' ihLt hprivArgs (avoidsPriv_spine hav).2 hnpLe
      hΓ hτ_wf hτ_comm hargsRd hrs_g hinst_g hty
  · simp [hnpLe] at hrest

private theorem restoreConvAt_all (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) :
    ∀ t : OpenTerm, RestoreConvAt P b syn bev hlay ctorNames t := by
  have hk : ∀ (k : Nat) (t : OpenTerm), t.treeSize ≤ k → RestoreConvAt P b syn bev hlay ctorNames t := by
    intro k
    induction k with
    | zero => intro t hle; cases t <;> simp [OpenTermH.treeSize] at hle
    | succ k ih =>
      intro t hle
      have ihLt : ∀ {t₁ : OpenTerm}, t₁.treeSize < t.treeSize → RestoreConvAt P b syn bev hlay ctorNames t₁ := fun hlt => ih _ (by omega)
      rcases Classical.em (∃ a us, t.spine.1 = .const (.priv a) us) with hprivHead | hprivHead
      · exact @restoreConvAt_priv P b syn bev _ hlay ctorNames _ hprivHead ihLt
      · cases t with
        | bound i => exact @restoreConvAt_bound P b syn bev _ hlay ctorNames i
        | free y => exact @restoreConvAt_free P b syn bev _ hlay ctorNames y
        | sort l => exact @restoreConvAt_sort P b syn bev _ hlay ctorNames l
        | const hd us =>
          cases hd with
          | priv a => exact (hprivHead ⟨a, us, rfl⟩).elim
          | name nm => exact @restoreConvAt_const P b syn bev _ hlay ctorNames nm us
        | natLit m => exact @restoreConvAt_natLit P b syn bev _ hlay ctorNames m
        | strLit s => exact @restoreConvAt_strLit P b syn bev _ hlay ctorNames s
        | app f a => exact @restoreConvAt_app P b syn bev _ hlay ctorNames f a hprivHead ihLt
        | lam A body => exact @restoreConvAt_lam P b syn bev _ hlay ctorNames A body ihLt
        | pi A body => exact @restoreConvAt_pi P b syn bev _ hlay ctorNames A body ihLt
        | letE A val body => exact @restoreConvAt_letE P b syn bev _ hlay ctorNames A val body ihLt
        | proj hd idx s => exact @restoreConvAt_proj P b syn bev _ hlay ctorNames hd idx s ihLt
  exact fun t => hk _ t (Nat.le_refl _)

/-- **Restoration soundness (`restoreExpr_reads_conv`):**
If `t : OpenTerm` has `privLevelsOk blockLs t`, `t.AvoidsPriv bev.priv`, reads in `bev.fe.expEnv`
at `Ξ_exp` as `e`, its lifted target `((extMap (e.subst Ξ_exp.letSubst)){recLs}).subst τ` is typed
at `T` in `E₁[Ξ.toCtx]`, and `restoreExprT syn.genP M.template M.recName t.toGen = some g'`, then
`GenTerm.toTerm? g' = some t'` for a `Term` `t'` that reads in `E₁` at `Ξ` as some `e'` with
`E₁[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst ≡ ((extMap (e.subst Ξ_exp.letSubst)){recLs}).subst τ : T`. -/
theorem restoreExpr_reads_conv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) :
    let M := restoreMaps b syn ctorNames
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let blockLs := syn.universes.map ULevel.param
    ∀ {t : OpenTerm} {g' : GenTerm} {n m₁ m₂ : Nat}
      {Ξ_exp : LocalContext (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n m₁}
      {Ξ : LocalContext (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n m₂}
      {φ : Nat → Option (Var n)}
      {e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n}
      {T : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₂}
      {τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length m₁ m₂},
      restoreExprT syn.genP M.template M.recName (OpenTerm.toGen t) = some g' →
      privLevelsOk blockLs t →
      t.AvoidsPriv bev.priv →
      (E₁[Ξ.toCtx] ⊢ ok) →
      (E₁[Ξ.toCtx] ⊢ τ ⊣ (extMapCtx P b syn bev Ξ_exp.toCtx){rLs}) →
      (∀ v : Var n, ∃ Tv, E₁[Ξ.toCtx] ⊢ Ξ.letSubst v ≡ ((extMap P b syn bev (Ξ_exp.letSubst v)){rLs}).subst τ : Tv) →
      Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup Ξ_exp φ (OpenTerm.close bev.priv t) e →
      (E₁[Ξ.toCtx] ⊢ ((extMap P b syn bev (e.subst Ξ_exp.letSubst)){rLs}).subst τ : T) →
      ∃ (t' : Term) (e' : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n),
        GenTerm.toTerm? g' = some t' ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ t' e' ∧
        (E₁[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst ≡ ((extMap P b syn bev (e.subst Ξ_exp.letSubst)){rLs}).subst τ : T) := by
  intro _ _ _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ _ hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty
  exact restoreConvAt_all P b syn bev hlay ctorNames t hrest hpriv hav hΓ hτ_wf hτ_comm hrd hty

end RestoreSound

end Model
