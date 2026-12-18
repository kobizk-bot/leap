module

public import Metalean

@[expose] public section

/-!
# Saturated New-Head Nodes as Variables of a Predecessor Context

At a stage rule set the new inductive head has formation rules only. A judgment of the extension
`E₀.snoc (.inductive I)` is read in the predecessor `E₀` by sending each saturated node at the new head
to a term of a slot context applied to the node's arguments, in the binder order of the head's
specification: a family node to its family slot applied to the parameters and indices, a constructor
node to its constructor slot applied to the parameters, ordinary fields and recursive fields, a
recursor node to its recursor slot applied to the recursor binders. Older heads are read as
themselves. The reading instantiates universe levels on the way, so that it commutes with level
instantiation.
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ₀ : Sigs} {ι : IndSig}

/-- The role of a saturated node at the new head, at its universe assignment. -/
inductive Slot (ι : IndSig) (ℓ : Nat) where
  | fam (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
  | ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
  | recr (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)

/-- Read an expression of the extension in the predecessor behind a slot context of length `N`,
instantiating its levels by `lv`: the slot term of a new-head node is applied to the node's arguments. -/
def slotInterp {ℓ' ℓ N : Nat} (lv : Param ℓ' → Level ℓ) (sl : Slot ι ℓ → Expr ζ₀ ℓ N) :
    {n : Nat} → Expr (ζ₀.snoc (.inductive ι)) ℓ' n → Expr ζ₀ ℓ (N + n)
  | _, .var v => .var (Fin.natAdd N v)
  | _, .sort u => .sort u{lv}
  | _, .const (.there η) us => .const η us{lv}
  | n, .ind .here s us ps is =>
      ((sl (.fam s us{lv})).wkN n).apps
        (Fin.append (fun p => slotInterp lv sl (ps p)) fun i => slotInterp lv sl (is i))
  | _, .ind (.there η) s us ps is =>
      .ind η s us{lv} (fun p => slotInterp lv sl (ps p)) fun i => slotInterp lv sl (is i)
  | n, .ctor .here s c us ps fds recFds =>
      ((sl (.ctor s c us{lv})).wkN n).apps
        (Fin.append (fun p => slotInterp lv sl (ps p))
          (Fin.append (fun f => slotInterp lv sl (fds f)) fun r => slotInterp lv sl (recFds r)))
  | _, .ctor (.there η) s c us ps fds recFds =>
      .ctor η s c us{lv} (fun p => slotInterp lv sl (ps p))
        (fun f => slotInterp lv sl (fds f)) fun r => slotInterp lv sl (recFds r)
  | n, .recr .here s us l ps ms mins is maj =>
      ((sl (.recr s us{lv} l{lv})).wkN n).apps
        (Inductive.recrSubst (fun p => slotInterp lv sl (ps p)) (fun t => slotInterp lv sl (ms t))
          (fun t c => slotInterp lv sl (mins t c)) (fun i => slotInterp lv sl (is i))
          (slotInterp lv sl maj))
  | _, .recr (.there η) s us l ps ms mins is maj =>
      .recr η s us{lv} l{lv} (fun p => slotInterp lv sl (ps p)) (fun t => slotInterp lv sl (ms t))
        (fun t c => slotInterp lv sl (mins t c)) (fun i => slotInterp lv sl (is i))
        (slotInterp lv sl maj)
  | _, .quot (.there η) l α r => .quot η l{lv} (slotInterp lv sl α) (slotInterp lv sl r)
  | _, .quotMk (.there η) l α r a =>
      .quotMk η l{lv} (slotInterp lv sl α) (slotInterp lv sl r) (slotInterp lv sl a)
  | _, .quotLift (.there η) l₁ l₂ α r β f h a =>
      .quotLift η l₁{lv} l₂{lv} (slotInterp lv sl α) (slotInterp lv sl r) (slotInterp lv sl β)
        (slotInterp lv sl f) (slotInterp lv sl h) (slotInterp lv sl a)
  | _, .quotInd (.there η) l α r β f a =>
      .quotInd η l{lv} (slotInterp lv sl α) (slotInterp lv sl r) (slotInterp lv sl β)
        (slotInterp lv sl f) (slotInterp lv sl a)
  | _, .app f a => .app (slotInterp lv sl f) (slotInterp lv sl a)
  | _, .lam t b => .lam (slotInterp lv sl t) (slotInterp lv sl b)
  | _, .forallE t b => .forallE (slotInterp lv sl t) (slotInterp lv sl b)
  | _, .letE t v b => .letE (slotInterp lv sl t) (slotInterp lv sl v) (slotInterp lv sl b)

section Commute

variable {ℓ' ℓ N : Nat} (lv : Param ℓ' → Level ℓ) (sl : Slot ι ℓ → Expr ζ₀ ℓ N)

/-- A renaming of the extension's variables, behind the slot context. -/
def slotRen (N : Nat) {m n : Nat} (ρ : Ren m n) : Ren (N + m) (N + n) := fun v =>
  if h : v.val < N then ⟨v.val, by omega⟩ else ⟨N + (ρ ⟨v.val - N, by omega⟩).val, by omega⟩

theorem slotRen_natAdd {m n : Nat} (ρ : Ren m n) (v : Var m) :
    slotRen N ρ (Fin.natAdd N v) = Fin.natAdd N (ρ v) := by
  apply Fin.ext
  simp [slotRen]

theorem slotRen_lift {m n : Nat} (ρ : Ren m n) : slotRen N ρ.lift = (slotRen N ρ).lift := by
  funext v
  apply Fin.ext
  simp only [slotRen, Ren.lift]
  by_cases h₁ : v.val < N
  · simp [h₁, show v.val < N + m by omega]
  · by_cases h₂ : v.val < N + m
    · simp [h₁, h₂, show v.val - N < m by omega]
    · simp [h₁, h₂, show ¬ v.val - N < m by omega]

theorem wkN_rename_slotRen (e : Expr ζ₀ ℓ N) {m n : Nat} (ρ : Ren m n) :
    (e.wkN m).rename (slotRen N ρ) = e.wkN n := by
  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
  congr 1
  funext v
  apply Fin.ext
  simp [slotRen, Ren.comp, Ren.wkN]

theorem rename_apps {m n k : Nat} (ρ : Ren m n) (f : Expr ζ₀ ℓ m) (args : Fin k → Expr ζ₀ ℓ m) :
    (f.apps args).rename ρ = (f.rename ρ).apps fun i => (args i).rename ρ := by
  rw [← Expr.subst_vars, Expr.subst_apps]
  simp only [Expr.subst_vars]

private theorem recrSubst_rename {m n : Nat} {s : ι.SortIdx} (ρ : Ren m n)
    (ps : Fin ι.nparams → Expr ζ₀ ℓ m) (ms : ι.SortIdx → Expr ζ₀ ℓ m)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₀ ℓ m)
    (is : Fin (ι.allNindices s) → Expr ζ₀ ℓ m) (maj : Expr ζ₀ ℓ m) :
    Inductive.recrSubst (fun p => (ps p).rename ρ) (fun t => (ms t).rename ρ)
        (fun t c => (mins t c).rename ρ) (fun i => (is i).rename ρ) (maj.rename ρ) =
      fun j => (Inductive.recrSubst ps ms mins is maj j).rename ρ := by
  have mapped := Inductive.recrSubst_comp
    (ps₁ := ps) (ms₁ := ms) (mins₁ := mins) (is₁ := is) (maj₁ := maj) (fun v => Expr.var (ρ v))
  simp only [Expr.subst_vars] at mapped
  refine mapped.symm.trans ?_
  funext j
  exact Expr.subst_vars ρ (Inductive.recrSubst ps ms mins is maj j)

theorem slotInterp_rename {m n : Nat} (ρ : Ren m n) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' m) :
    slotInterp lv sl (e.rename ρ) = (slotInterp lv sl e).rename (slotRen N ρ) :=
  match e with
  | .var v => by
    change Expr.var (Fin.natAdd N (ρ v)) = Expr.var (slotRen N ρ (Fin.natAdd N v))
    exact congrArg Expr.var (slotRen_natAdd ρ v).symm
  | .sort u => rfl
  | .const (.there η) us => rfl
  | .ind (.there η) s us ps is => by
    change Expr.ind η s us{lv}
      (fun p => slotInterp lv sl ((ps p).rename ρ))
      (fun i => slotInterp lv sl ((is i).rename ρ)) =
      Expr.ind η s us{lv}
      (fun p => (slotInterp lv sl (ps p)).rename (slotRen N ρ))
      (fun i => (slotInterp lv sl (is i)).rename (slotRen N ρ))
    have h_ps := funext fun p => slotInterp_rename ρ (ps p)
    have h_is := funext fun i => slotInterp_rename ρ (is i)
    rw [h_ps, h_is]
  | .ind .here s us ps is => by
    change slotInterp lv sl ((Expr.ind .here s us ps is).rename ρ) =
      (((sl (.fam s us{lv})).wkN m).apps (Fin.append (fun p => slotInterp lv sl (ps p)) (fun i => slotInterp lv sl (is i)))).rename (slotRen N ρ)
    rw [rename_apps, wkN_rename_slotRen]
    change ((sl (.fam s us{lv})).wkN n).apps (Fin.append
      (fun p => slotInterp lv sl ((ps p).rename ρ))
      (fun i => slotInterp lv sl ((is i).rename ρ))) =
      ((sl (.fam s us{lv})).wkN n).apps
      (fun i => ((Fin.append
      (fun p => slotInterp lv sl (ps p))
      (fun i => slotInterp lv sl (is i))) i).rename (slotRen N ρ))
    have h_ps := funext fun p => slotInterp_rename ρ (ps p)
    have h_is := funext fun i => slotInterp_rename ρ (is i)
    rw [h_ps, h_is]
    congr 1
    funext j
    refine Fin.addCases (fun p => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  | .ctor (.there η) s c us ps fds recFds => by
    change Expr.ctor η s c us{lv}
      (fun p => slotInterp lv sl ((ps p).rename ρ))
      (fun f => slotInterp lv sl ((fds f).rename ρ))
      (fun r => slotInterp lv sl ((recFds r).rename ρ)) =
      Expr.ctor η s c us{lv}
      (fun p => (slotInterp lv sl (ps p)).rename (slotRen N ρ))
      (fun f => (slotInterp lv sl (fds f)).rename (slotRen N ρ))
      (fun r => (slotInterp lv sl (recFds r)).rename (slotRen N ρ))
    have h_ps := funext fun p => slotInterp_rename ρ (ps p)
    have h_fds := funext fun f => slotInterp_rename ρ (fds f)
    have h_recFds := funext fun r => slotInterp_rename ρ (recFds r)
    rw [h_ps, h_fds, h_recFds]
  | .ctor .here s c us ps fds recFds => by
    change slotInterp lv sl ((Expr.ctor .here s c us ps fds recFds).rename ρ) =
      (((sl (.ctor s c us{lv})).wkN m).apps (Fin.append (fun p => slotInterp lv sl (ps p))
        (Fin.append (fun f => slotInterp lv sl (fds f)) (fun r => slotInterp lv sl (recFds r))))).rename (slotRen N ρ)
    rw [rename_apps, wkN_rename_slotRen]
    change ((sl (.ctor s c us{lv})).wkN n).apps (Fin.append
      (fun p => slotInterp lv sl ((ps p).rename ρ)) (Fin.append
      (fun f => slotInterp lv sl ((fds f).rename ρ))
      (fun r => slotInterp lv sl ((recFds r).rename ρ)))) =
      ((sl (.ctor s c us{lv})).wkN n).apps
      (fun i => ((Fin.append
      (fun p => slotInterp lv sl (ps p)) (Fin.append
      (fun f => slotInterp lv sl (fds f))
      (fun r => slotInterp lv sl (recFds r)))) i).rename (slotRen N ρ))
    have h_ps := funext fun p => slotInterp_rename ρ (ps p)
    have h_fds := funext fun f => slotInterp_rename ρ (fds f)
    have h_recFds := funext fun r => slotInterp_rename ρ (recFds r)
    rw [h_ps, h_fds, h_recFds]
    congr 1
    funext j
    refine Fin.addCases (fun p => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
      refine Fin.addCases (fun f => ?_) (fun r => ?_) i
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
  | .recr (.there η) s us l ps ms mins is maj => by
    change Expr.recr η s us{lv} l{lv}
      (fun p => slotInterp lv sl ((ps p).rename ρ))
      (fun t => slotInterp lv sl ((ms t).rename ρ)) (fun t c => slotInterp lv sl ((mins t c).rename ρ))
      (fun i => slotInterp lv sl ((is i).rename ρ)) (slotInterp lv sl (maj.rename ρ)) =
      Expr.recr η s us{lv} l{lv}
      (fun p => (slotInterp lv sl (ps p)).rename (slotRen N ρ))
      (fun t => (slotInterp lv sl (ms t)).rename (slotRen N ρ)) (fun t c => (slotInterp lv sl (mins t c)).rename (slotRen N ρ))
      (fun i => (slotInterp lv sl (is i)).rename (slotRen N ρ)) ((slotInterp lv sl maj).rename (slotRen N ρ))
    have h_ps := funext fun p => slotInterp_rename ρ (ps p)
    have h_ms := funext fun t => slotInterp_rename ρ (ms t)
    have h_mins := funext fun t => funext fun c => slotInterp_rename ρ (mins t c)
    have h_is := funext fun i => slotInterp_rename ρ (is i)
    have h_maj := slotInterp_rename ρ maj
    rw [h_ps, h_ms, h_mins, h_is, h_maj]
  | .recr .here s us l ps ms mins is maj => by
    change slotInterp lv sl ((Expr.recr .here s us l ps ms mins is maj).rename ρ) =
      (((sl (.recr s us{lv} l{lv})).wkN m).apps (Inductive.recrSubst (fun p => slotInterp lv sl (ps p))
        (fun t => slotInterp lv sl (ms t)) (fun t c => slotInterp lv sl (mins t c))
        (fun i => slotInterp lv sl (is i)) (slotInterp lv sl maj))).rename (slotRen N ρ)
    rw [rename_apps, wkN_rename_slotRen]
    change ((sl (.recr s us{lv} l{lv})).wkN n).apps (Inductive.recrSubst
      (fun p => slotInterp lv sl ((ps p).rename ρ))
      (fun t => slotInterp lv sl ((ms t).rename ρ)) (fun t c => slotInterp lv sl ((mins t c).rename ρ))
      (fun i => slotInterp lv sl ((is i).rename ρ)) (slotInterp lv sl (maj.rename ρ))) =
      ((sl (.recr s us{lv} l{lv})).wkN n).apps
      (fun i => ((Inductive.recrSubst
      (fun p => slotInterp lv sl (ps p))
      (fun t => slotInterp lv sl (ms t)) (fun t c => slotInterp lv sl (mins t c))
      (fun i => slotInterp lv sl (is i)) (slotInterp lv sl maj)) i).rename (slotRen N ρ))
    have h_ps := funext fun p => slotInterp_rename ρ (ps p)
    have h_ms := funext fun t => slotInterp_rename ρ (ms t)
    have h_mins := funext fun t => funext fun c => slotInterp_rename ρ (mins t c)
    have h_is := funext fun i => slotInterp_rename ρ (is i)
    have h_maj := slotInterp_rename ρ maj
    rw [h_ps, h_ms, h_mins, h_is, h_maj]
    congr 1
    exact recrSubst_rename (slotRen N ρ) (fun p => slotInterp lv sl (ps p))
      (fun t => slotInterp lv sl (ms t)) (fun t c => slotInterp lv sl (mins t c))
      (fun i => slotInterp lv sl (is i)) (slotInterp lv sl maj)
  | .quot (.there η) l α r => by
    change Expr.quot η l{lv} (slotInterp lv sl (α.rename ρ)) (slotInterp lv sl (r.rename ρ)) =
      Expr.quot η l{lv} ((slotInterp lv sl α).rename (slotRen N ρ)) ((slotInterp lv sl r).rename (slotRen N ρ))
    have h_α := slotInterp_rename ρ α
    have h_r := slotInterp_rename ρ r
    rw [h_α, h_r]
  | .quotMk (.there η) l α r a => by
    change Expr.quotMk η l{lv} (slotInterp lv sl (α.rename ρ)) (slotInterp lv sl (r.rename ρ)) (slotInterp lv sl (a.rename ρ)) =
      Expr.quotMk η l{lv} ((slotInterp lv sl α).rename (slotRen N ρ)) ((slotInterp lv sl r).rename (slotRen N ρ)) ((slotInterp lv sl a).rename (slotRen N ρ))
    have h_α := slotInterp_rename ρ α
    have h_r := slotInterp_rename ρ r
    have h_a := slotInterp_rename ρ a
    rw [h_α, h_r, h_a]
  | .quotLift (.there η) l₁ l₂ α r β f h a => by
    change Expr.quotLift η l₁{lv} l₂{lv} (slotInterp lv sl (α.rename ρ)) (slotInterp lv sl (r.rename ρ)) (slotInterp lv sl (β.rename ρ)) (slotInterp lv sl (f.rename ρ)) (slotInterp lv sl (h.rename ρ)) (slotInterp lv sl (a.rename ρ)) =
      Expr.quotLift η l₁{lv} l₂{lv} ((slotInterp lv sl α).rename (slotRen N ρ)) ((slotInterp lv sl r).rename (slotRen N ρ)) ((slotInterp lv sl β).rename (slotRen N ρ)) ((slotInterp lv sl f).rename (slotRen N ρ)) ((slotInterp lv sl h).rename (slotRen N ρ)) ((slotInterp lv sl a).rename (slotRen N ρ))
    have h_α := slotInterp_rename ρ α
    have h_r := slotInterp_rename ρ r
    have h_β := slotInterp_rename ρ β
    have h_f := slotInterp_rename ρ f
    have h_h := slotInterp_rename ρ h
    have h_a := slotInterp_rename ρ a
    rw [h_α, h_r, h_β, h_f, h_h, h_a]
  | .quotInd (.there η) l α r β f a => by
    change Expr.quotInd η l{lv} (slotInterp lv sl (α.rename ρ)) (slotInterp lv sl (r.rename ρ)) (slotInterp lv sl (β.rename ρ)) (slotInterp lv sl (f.rename ρ)) (slotInterp lv sl (a.rename ρ)) =
      Expr.quotInd η l{lv} ((slotInterp lv sl α).rename (slotRen N ρ)) ((slotInterp lv sl r).rename (slotRen N ρ)) ((slotInterp lv sl β).rename (slotRen N ρ)) ((slotInterp lv sl f).rename (slotRen N ρ)) ((slotInterp lv sl a).rename (slotRen N ρ))
    have h_α := slotInterp_rename ρ α
    have h_r := slotInterp_rename ρ r
    have h_β := slotInterp_rename ρ β
    have h_f := slotInterp_rename ρ f
    have h_a := slotInterp_rename ρ a
    rw [h_α, h_r, h_β, h_f, h_a]
  | .app f a => by
    change Expr.app (slotInterp lv sl (f.rename ρ)) (slotInterp lv sl (a.rename ρ)) =
      Expr.app ((slotInterp lv sl f).rename (slotRen N ρ)) ((slotInterp lv sl a).rename (slotRen N ρ))
    have h_f := slotInterp_rename ρ f
    have h_a := slotInterp_rename ρ a
    rw [h_f, h_a]
  | .lam t b => by
    change Expr.lam (slotInterp lv sl (t.rename ρ)) (slotInterp lv sl (b.rename ρ.lift)) =
      Expr.lam ((slotInterp lv sl t).rename (slotRen N ρ)) ((slotInterp lv sl b).rename ((slotRen N ρ).lift))
    have h_t := slotInterp_rename ρ t
    have h_b := (by simpa only [slotRen_lift ρ] using slotInterp_rename ρ.lift b)
    rw [h_t, h_b]
  | .forallE t b => by
    change Expr.forallE (slotInterp lv sl (t.rename ρ)) (slotInterp lv sl (b.rename ρ.lift)) =
      Expr.forallE ((slotInterp lv sl t).rename (slotRen N ρ)) ((slotInterp lv sl b).rename ((slotRen N ρ).lift))
    have h_t := slotInterp_rename ρ t
    have h_b := (by simpa only [slotRen_lift ρ] using slotInterp_rename ρ.lift b)
    rw [h_t, h_b]
  | .letE t v b => by
    change Expr.letE (slotInterp lv sl (t.rename ρ)) (slotInterp lv sl (v.rename ρ)) (slotInterp lv sl (b.rename ρ.lift)) =
      Expr.letE ((slotInterp lv sl t).rename (slotRen N ρ)) ((slotInterp lv sl v).rename (slotRen N ρ)) ((slotInterp lv sl b).rename ((slotRen N ρ).lift))
    have h_t := slotInterp_rename ρ t
    have h_v := slotInterp_rename ρ v
    have h_b := (by simpa only [slotRen_lift ρ] using slotInterp_rename ρ.lift b)
    rw [h_t, h_v, h_b]
termination_by structural e

theorem slotRen_wkFrom {n : Nat} (cut : Nat) :
    slotRen N (Ren.wkFrom (n := n) cut) = Ren.wkFrom (N + cut) := by
  funext v
  apply Fin.ext
  simp only [slotRen, Ren.wkFrom]
  by_cases h₁ : v.val < N
  · simp [h₁, show v.val < N + cut by omega]
  · by_cases h₂ : v.val < N + cut
    · simp [h₁, h₂, show v.val - N < cut by omega]; omega
    · simp [h₁, h₂, show ¬ v.val - N < cut by omega]; omega

theorem slotInterp_wkFrom {n : Nat} (cut : Nat) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n) :
    slotInterp lv sl (e.wkFrom cut) = (slotInterp lv sl e).wkFrom (N + cut) := by
  rw [Expr.wkFrom, slotInterp_rename, slotRen_wkFrom]
  rfl

theorem slotInterp_wk {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n) :
    slotInterp lv sl e.wk = (slotInterp lv sl e).wk := by
  rw [Expr.wk, slotInterp_wkFrom]
  rfl

/-- A substitution of the extension's variables, read behind the slot context. -/
def slotSubst {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) : Subst ζ₀ ℓ (N + m) (N + n) :=
  fun v => if h : v.val < N then .var ⟨v.val, by omega⟩ else slotInterp lv sl (σ ⟨v.val - N, by omega⟩)

theorem slotSubst_natAdd {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) (v : Var m) :
    slotSubst lv sl σ (Fin.natAdd N v) = slotInterp lv sl (σ v) := by
  simp [slotSubst]

theorem slotSubst_lift {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) :
    slotSubst lv sl σ.lift = (slotSubst lv sl σ).lift := by
  funext v
  simp only [slotSubst, Subst.lift]
  by_cases h₁ : v.val < N
  · simp [h₁, show v.val < N + m by omega, Expr.wk, Expr.wkFrom, Ren.wkFrom, show v.val < N + n by omega]
  · by_cases h₂ : v.val < N + m
    · simp only [h₁, h₂, show v.val - N < m by omega, dite_true, dite_false, slotInterp_wk]
    · simp only [h₁, h₂, show ¬ v.val - N < m by omega, dite_false]
      change Expr.var (Fin.natAdd N (Fin.last n)) = Expr.var (Fin.last (N + n))
      exact congrArg Expr.var (Fin.ext rfl)

theorem wkN_subst_slotSubst (e : Expr ζ₀ ℓ N) {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n) :
    (e.wkN m).subst (slotSubst lv sl σ) = e.wkN n := by
  rw [Expr.wkN_eq_rename, Expr.rename_subst, Expr.wkN_eq_rename, ← Expr.subst_vars]
  congr 1
  funext v
  simp [Subst.precomp, slotSubst, Ren.wkN]
  rfl

theorem slotInterp_subst {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ' m n)
    (e : Expr (ζ₀.snoc (.inductive ι)) ℓ' m) :
    slotInterp lv sl (e.subst σ) = (slotInterp lv sl e).subst (slotSubst lv sl σ) :=
  match e with
  | .var v => (slotSubst_natAdd lv sl σ v).symm
  | .sort u => rfl
  | .const (.there η) us => rfl
  | .ind (.there η) s us ps is => by
    change Expr.ind η s us{lv}
      (fun p => slotInterp lv sl ((ps p).subst σ))
      (fun i => slotInterp lv sl ((is i).subst σ)) =
      Expr.ind η s us{lv}
      (fun p => (slotInterp lv sl (ps p)).subst (slotSubst lv sl σ))
      (fun i => (slotInterp lv sl (is i)).subst (slotSubst lv sl σ))
    have h_ps := funext fun p => slotInterp_subst σ (ps p)
    have h_is := funext fun i => slotInterp_subst σ (is i)
    rw [h_ps, h_is]
  | .ind .here s us ps is => by
    change slotInterp lv sl ((Expr.ind .here s us ps is).subst σ) =
      (((sl (.fam s us{lv})).wkN m).apps (Fin.append (fun p => slotInterp lv sl (ps p)) (fun i => slotInterp lv sl (is i)))).subst (slotSubst lv sl σ)
    rw [Expr.subst_apps, wkN_subst_slotSubst]
    change ((sl (.fam s us{lv})).wkN n).apps (Fin.append
      (fun p => slotInterp lv sl ((ps p).subst σ))
      (fun i => slotInterp lv sl ((is i).subst σ))) =
      ((sl (.fam s us{lv})).wkN n).apps
      (fun i => ((Fin.append
      (fun p => slotInterp lv sl (ps p))
      (fun i => slotInterp lv sl (is i))) i).subst (slotSubst lv sl σ))
    have h_ps := funext fun p => slotInterp_subst σ (ps p)
    have h_is := funext fun i => slotInterp_subst σ (is i)
    rw [h_ps, h_is]
    congr 1
    funext j
    refine Fin.addCases (fun p => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  | .ctor (.there η) s c us ps fds recFds => by
    change Expr.ctor η s c us{lv}
      (fun p => slotInterp lv sl ((ps p).subst σ))
      (fun f => slotInterp lv sl ((fds f).subst σ))
      (fun r => slotInterp lv sl ((recFds r).subst σ)) =
      Expr.ctor η s c us{lv}
      (fun p => (slotInterp lv sl (ps p)).subst (slotSubst lv sl σ))
      (fun f => (slotInterp lv sl (fds f)).subst (slotSubst lv sl σ))
      (fun r => (slotInterp lv sl (recFds r)).subst (slotSubst lv sl σ))
    have h_ps := funext fun p => slotInterp_subst σ (ps p)
    have h_fds := funext fun f => slotInterp_subst σ (fds f)
    have h_recFds := funext fun r => slotInterp_subst σ (recFds r)
    rw [h_ps, h_fds, h_recFds]
  | .ctor .here s c us ps fds recFds => by
    change slotInterp lv sl ((Expr.ctor .here s c us ps fds recFds).subst σ) =
      (((sl (.ctor s c us{lv})).wkN m).apps (Fin.append (fun p => slotInterp lv sl (ps p))
        (Fin.append (fun f => slotInterp lv sl (fds f)) (fun r => slotInterp lv sl (recFds r))))).subst (slotSubst lv sl σ)
    rw [Expr.subst_apps, wkN_subst_slotSubst]
    change ((sl (.ctor s c us{lv})).wkN n).apps (Fin.append
      (fun p => slotInterp lv sl ((ps p).subst σ)) (Fin.append
      (fun f => slotInterp lv sl ((fds f).subst σ))
      (fun r => slotInterp lv sl ((recFds r).subst σ)))) =
      ((sl (.ctor s c us{lv})).wkN n).apps
      (fun i => ((Fin.append
      (fun p => slotInterp lv sl (ps p)) (Fin.append
      (fun f => slotInterp lv sl (fds f))
      (fun r => slotInterp lv sl (recFds r)))) i).subst (slotSubst lv sl σ))
    have h_ps := funext fun p => slotInterp_subst σ (ps p)
    have h_fds := funext fun f => slotInterp_subst σ (fds f)
    have h_recFds := funext fun r => slotInterp_subst σ (recFds r)
    rw [h_ps, h_fds, h_recFds]
    congr 1
    funext j
    refine Fin.addCases (fun p => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
      refine Fin.addCases (fun f => ?_) (fun r => ?_) i
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
  | .recr (.there η) s us l ps ms mins is maj => by
    change Expr.recr η s us{lv} l{lv}
      (fun p => slotInterp lv sl ((ps p).subst σ))
      (fun t => slotInterp lv sl ((ms t).subst σ)) (fun t c => slotInterp lv sl ((mins t c).subst σ))
      (fun i => slotInterp lv sl ((is i).subst σ)) (slotInterp lv sl (maj.subst σ)) =
      Expr.recr η s us{lv} l{lv}
      (fun p => (slotInterp lv sl (ps p)).subst (slotSubst lv sl σ))
      (fun t => (slotInterp lv sl (ms t)).subst (slotSubst lv sl σ)) (fun t c => (slotInterp lv sl (mins t c)).subst (slotSubst lv sl σ))
      (fun i => (slotInterp lv sl (is i)).subst (slotSubst lv sl σ)) ((slotInterp lv sl maj).subst (slotSubst lv sl σ))
    have h_ps := funext fun p => slotInterp_subst σ (ps p)
    have h_ms := funext fun t => slotInterp_subst σ (ms t)
    have h_mins := funext fun t => funext fun c => slotInterp_subst σ (mins t c)
    have h_is := funext fun i => slotInterp_subst σ (is i)
    have h_maj := slotInterp_subst σ maj
    rw [h_ps, h_ms, h_mins, h_is, h_maj]
  | .recr .here s us l ps ms mins is maj => by
    change slotInterp lv sl ((Expr.recr .here s us l ps ms mins is maj).subst σ) =
      (((sl (.recr s us{lv} l{lv})).wkN m).apps (Inductive.recrSubst (fun p => slotInterp lv sl (ps p))
        (fun t => slotInterp lv sl (ms t)) (fun t c => slotInterp lv sl (mins t c))
        (fun i => slotInterp lv sl (is i)) (slotInterp lv sl maj))).subst (slotSubst lv sl σ)
    rw [Expr.subst_apps, wkN_subst_slotSubst]
    change ((sl (.recr s us{lv} l{lv})).wkN n).apps (Inductive.recrSubst
      (fun p => slotInterp lv sl ((ps p).subst σ))
      (fun t => slotInterp lv sl ((ms t).subst σ)) (fun t c => slotInterp lv sl ((mins t c).subst σ))
      (fun i => slotInterp lv sl ((is i).subst σ)) (slotInterp lv sl (maj.subst σ))) =
      ((sl (.recr s us{lv} l{lv})).wkN n).apps
      (fun i => ((Inductive.recrSubst
      (fun p => slotInterp lv sl (ps p))
      (fun t => slotInterp lv sl (ms t)) (fun t c => slotInterp lv sl (mins t c))
      (fun i => slotInterp lv sl (is i)) (slotInterp lv sl maj)) i).subst (slotSubst lv sl σ))
    have h_ps := funext fun p => slotInterp_subst σ (ps p)
    have h_ms := funext fun t => slotInterp_subst σ (ms t)
    have h_mins := funext fun t => funext fun c => slotInterp_subst σ (mins t c)
    have h_is := funext fun i => slotInterp_subst σ (is i)
    have h_maj := slotInterp_subst σ maj
    rw [h_ps, h_ms, h_mins, h_is, h_maj]
    congr 1
    have mapped := Inductive.recrSubst_comp (ps₁ := fun p => slotInterp lv sl (ps p))
      (ms₁ := fun t => slotInterp lv sl (ms t)) (mins₁ := fun t c => slotInterp lv sl (mins t c))
      (is₁ := fun i => slotInterp lv sl (is i)) (maj₁ := slotInterp lv sl maj)
      (slotSubst lv sl σ)
    exact mapped.symm
  | .quot (.there η) l α r => by
    change Expr.quot η l{lv} (slotInterp lv sl (α.subst σ)) (slotInterp lv sl (r.subst σ)) =
      Expr.quot η l{lv} ((slotInterp lv sl α).subst (slotSubst lv sl σ)) ((slotInterp lv sl r).subst (slotSubst lv sl σ))
    have h_α := slotInterp_subst σ α
    have h_r := slotInterp_subst σ r
    rw [h_α, h_r]
  | .quotMk (.there η) l α r a => by
    change Expr.quotMk η l{lv} (slotInterp lv sl (α.subst σ)) (slotInterp lv sl (r.subst σ)) (slotInterp lv sl (a.subst σ)) =
      Expr.quotMk η l{lv} ((slotInterp lv sl α).subst (slotSubst lv sl σ)) ((slotInterp lv sl r).subst (slotSubst lv sl σ)) ((slotInterp lv sl a).subst (slotSubst lv sl σ))
    have h_α := slotInterp_subst σ α
    have h_r := slotInterp_subst σ r
    have h_a := slotInterp_subst σ a
    rw [h_α, h_r, h_a]
  | .quotLift (.there η) l₁ l₂ α r β f h a => by
    change Expr.quotLift η l₁{lv} l₂{lv} (slotInterp lv sl (α.subst σ)) (slotInterp lv sl (r.subst σ)) (slotInterp lv sl (β.subst σ)) (slotInterp lv sl (f.subst σ)) (slotInterp lv sl (h.subst σ)) (slotInterp lv sl (a.subst σ)) =
      Expr.quotLift η l₁{lv} l₂{lv} ((slotInterp lv sl α).subst (slotSubst lv sl σ)) ((slotInterp lv sl r).subst (slotSubst lv sl σ)) ((slotInterp lv sl β).subst (slotSubst lv sl σ)) ((slotInterp lv sl f).subst (slotSubst lv sl σ)) ((slotInterp lv sl h).subst (slotSubst lv sl σ)) ((slotInterp lv sl a).subst (slotSubst lv sl σ))
    have h_α := slotInterp_subst σ α
    have h_r := slotInterp_subst σ r
    have h_β := slotInterp_subst σ β
    have h_f := slotInterp_subst σ f
    have h_h := slotInterp_subst σ h
    have h_a := slotInterp_subst σ a
    rw [h_α, h_r, h_β, h_f, h_h, h_a]
  | .quotInd (.there η) l α r β f a => by
    change Expr.quotInd η l{lv} (slotInterp lv sl (α.subst σ)) (slotInterp lv sl (r.subst σ)) (slotInterp lv sl (β.subst σ)) (slotInterp lv sl (f.subst σ)) (slotInterp lv sl (a.subst σ)) =
      Expr.quotInd η l{lv} ((slotInterp lv sl α).subst (slotSubst lv sl σ)) ((slotInterp lv sl r).subst (slotSubst lv sl σ)) ((slotInterp lv sl β).subst (slotSubst lv sl σ)) ((slotInterp lv sl f).subst (slotSubst lv sl σ)) ((slotInterp lv sl a).subst (slotSubst lv sl σ))
    have h_α := slotInterp_subst σ α
    have h_r := slotInterp_subst σ r
    have h_β := slotInterp_subst σ β
    have h_f := slotInterp_subst σ f
    have h_a := slotInterp_subst σ a
    rw [h_α, h_r, h_β, h_f, h_a]
  | .app f a => by
    change Expr.app (slotInterp lv sl (f.subst σ)) (slotInterp lv sl (a.subst σ)) =
      Expr.app ((slotInterp lv sl f).subst (slotSubst lv sl σ)) ((slotInterp lv sl a).subst (slotSubst lv sl σ))
    have h_f := slotInterp_subst σ f
    have h_a := slotInterp_subst σ a
    rw [h_f, h_a]
  | .lam t b => by
    change Expr.lam (slotInterp lv sl (t.subst σ)) (slotInterp lv sl (b.subst σ.lift)) =
      Expr.lam ((slotInterp lv sl t).subst (slotSubst lv sl σ)) ((slotInterp lv sl b).subst ((slotSubst lv sl σ).lift))
    have h_t := slotInterp_subst σ t
    have h_b := (by simpa only [slotSubst_lift lv sl σ] using slotInterp_subst σ.lift b)
    rw [h_t, h_b]
  | .forallE t b => by
    change Expr.forallE (slotInterp lv sl (t.subst σ)) (slotInterp lv sl (b.subst σ.lift)) =
      Expr.forallE ((slotInterp lv sl t).subst (slotSubst lv sl σ)) ((slotInterp lv sl b).subst ((slotSubst lv sl σ).lift))
    have h_t := slotInterp_subst σ t
    have h_b := (by simpa only [slotSubst_lift lv sl σ] using slotInterp_subst σ.lift b)
    rw [h_t, h_b]
  | .letE t v b => by
    change Expr.letE (slotInterp lv sl (t.subst σ)) (slotInterp lv sl (v.subst σ)) (slotInterp lv sl (b.subst σ.lift)) =
      Expr.letE ((slotInterp lv sl t).subst (slotSubst lv sl σ)) ((slotInterp lv sl v).subst (slotSubst lv sl σ)) ((slotInterp lv sl b).subst ((slotSubst lv sl σ).lift))
    have h_t := slotInterp_subst σ t
    have h_v := slotInterp_subst σ v
    have h_b := (by simpa only [slotSubst_lift lv sl σ] using slotInterp_subst σ.lift b)
    rw [h_t, h_v, h_b]
termination_by structural e

theorem natAddRen_lift {n : Nat} :
    Ren.lift (fun v : Var n => Fin.natAdd N v) = fun v : Var (n + 1) => Fin.natAdd N v := by
  funext v
  apply Fin.ext
  simp only [Ren.lift]
  split <;> simp; omega

/-- An older expression is read as itself, behind the slot context, at the instantiated levels. -/
theorem slotInterp_map {n : Nat} (e : Expr ζ₀ ℓ' n) :
    slotInterp lv sl (e.map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))) =
      (e{lv}).rename (fun v => Fin.natAdd N v) :=
  match e with
  | .var v => rfl
  | .sort u => rfl
  | .const η us => rfl
  | .ind η s us ps is => by
    change Expr.ind η s us{lv}
      (fun p => slotInterp lv sl ((ps p).map (.step .refl)))
      (fun i => slotInterp lv sl ((is i).map (.step .refl))) =
      Expr.ind η s us{lv}
      (fun p => ((ps p){lv}).rename (fun v => Fin.natAdd N v))
      (fun i => ((is i){lv}).rename (fun v => Fin.natAdd N v))
    have h_ps := funext fun p => slotInterp_map (ps p)
    have h_is := funext fun i => slotInterp_map (is i)
    rw [h_ps, h_is]
  | .ctor η s c us ps fds recFds => by
    change Expr.ctor η s c us{lv}
      (fun p => slotInterp lv sl ((ps p).map (.step .refl)))
      (fun f => slotInterp lv sl ((fds f).map (.step .refl)))
      (fun r => slotInterp lv sl ((recFds r).map (.step .refl))) =
      Expr.ctor η s c us{lv}
      (fun p => ((ps p){lv}).rename (fun v => Fin.natAdd N v))
      (fun f => ((fds f){lv}).rename (fun v => Fin.natAdd N v))
      (fun r => ((recFds r){lv}).rename (fun v => Fin.natAdd N v))
    have h_ps := funext fun p => slotInterp_map (ps p)
    have h_fds := funext fun f => slotInterp_map (fds f)
    have h_recFds := funext fun r => slotInterp_map (recFds r)
    rw [h_ps, h_fds, h_recFds]
  | .recr η s us l ps ms mins is maj => by
    change Expr.recr η s us{lv} l{lv}
      (fun p => slotInterp lv sl ((ps p).map (.step .refl)))
      (fun t => slotInterp lv sl ((ms t).map (.step .refl))) (fun t c => slotInterp lv sl ((mins t c).map (.step .refl)))
      (fun i => slotInterp lv sl ((is i).map (.step .refl))) (slotInterp lv sl (maj.map (.step .refl))) =
      Expr.recr η s us{lv} l{lv}
      (fun p => ((ps p){lv}).rename (fun v => Fin.natAdd N v))
      (fun t => ((ms t){lv}).rename (fun v => Fin.natAdd N v)) (fun t c => ((mins t c){lv}).rename (fun v => Fin.natAdd N v))
      (fun i => ((is i){lv}).rename (fun v => Fin.natAdd N v)) ((maj{lv}).rename (fun v => Fin.natAdd N v))
    have h_ps := funext fun p => slotInterp_map (ps p)
    have h_ms := funext fun t => slotInterp_map (ms t)
    have h_mins := funext fun t => funext fun c => slotInterp_map (mins t c)
    have h_is := funext fun i => slotInterp_map (is i)
    have h_maj := slotInterp_map maj
    rw [h_ps, h_ms, h_mins, h_is, h_maj]
  | .quot η l α r => by
    change Expr.quot η l{lv} (slotInterp lv sl (α.map (.step .refl))) (slotInterp lv sl (r.map (.step .refl))) =
      Expr.quot η l{lv} ((α{lv}).rename (fun v => Fin.natAdd N v)) ((r{lv}).rename (fun v => Fin.natAdd N v))
    have h_α := slotInterp_map α
    have h_r := slotInterp_map r
    rw [h_α, h_r]
  | .quotMk η l α r a => by
    change Expr.quotMk η l{lv} (slotInterp lv sl (α.map (.step .refl))) (slotInterp lv sl (r.map (.step .refl))) (slotInterp lv sl (a.map (.step .refl))) =
      Expr.quotMk η l{lv} ((α{lv}).rename (fun v => Fin.natAdd N v)) ((r{lv}).rename (fun v => Fin.natAdd N v)) ((a{lv}).rename (fun v => Fin.natAdd N v))
    have h_α := slotInterp_map α
    have h_r := slotInterp_map r
    have h_a := slotInterp_map a
    rw [h_α, h_r, h_a]
  | .quotLift η l₁ l₂ α r β f h a => by
    change Expr.quotLift η l₁{lv} l₂{lv} (slotInterp lv sl (α.map (.step .refl))) (slotInterp lv sl (r.map (.step .refl))) (slotInterp lv sl (β.map (.step .refl))) (slotInterp lv sl (f.map (.step .refl))) (slotInterp lv sl (h.map (.step .refl))) (slotInterp lv sl (a.map (.step .refl))) =
      Expr.quotLift η l₁{lv} l₂{lv} ((α{lv}).rename (fun v => Fin.natAdd N v)) ((r{lv}).rename (fun v => Fin.natAdd N v)) ((β{lv}).rename (fun v => Fin.natAdd N v)) ((f{lv}).rename (fun v => Fin.natAdd N v)) ((h{lv}).rename (fun v => Fin.natAdd N v)) ((a{lv}).rename (fun v => Fin.natAdd N v))
    have h_α := slotInterp_map α
    have h_r := slotInterp_map r
    have h_β := slotInterp_map β
    have h_f := slotInterp_map f
    have h_h := slotInterp_map h
    have h_a := slotInterp_map a
    rw [h_α, h_r, h_β, h_f, h_h, h_a]
  | .quotInd η l α r β f a => by
    change Expr.quotInd η l{lv} (slotInterp lv sl (α.map (.step .refl))) (slotInterp lv sl (r.map (.step .refl))) (slotInterp lv sl (β.map (.step .refl))) (slotInterp lv sl (f.map (.step .refl))) (slotInterp lv sl (a.map (.step .refl))) =
      Expr.quotInd η l{lv} ((α{lv}).rename (fun v => Fin.natAdd N v)) ((r{lv}).rename (fun v => Fin.natAdd N v)) ((β{lv}).rename (fun v => Fin.natAdd N v)) ((f{lv}).rename (fun v => Fin.natAdd N v)) ((a{lv}).rename (fun v => Fin.natAdd N v))
    have h_α := slotInterp_map α
    have h_r := slotInterp_map r
    have h_β := slotInterp_map β
    have h_f := slotInterp_map f
    have h_a := slotInterp_map a
    rw [h_α, h_r, h_β, h_f, h_a]
  | .app f a => by
    change Expr.app (slotInterp lv sl (f.map (.step .refl))) (slotInterp lv sl (a.map (.step .refl))) =
      Expr.app ((f{lv}).rename (fun v => Fin.natAdd N v)) ((a{lv}).rename (fun v => Fin.natAdd N v))
    have h_f := slotInterp_map f
    have h_a := slotInterp_map a
    rw [h_f, h_a]
  | .lam t b => by
    change Expr.lam (slotInterp lv sl (t.map (.step .refl))) (slotInterp lv sl (b.map (.step .refl))) =
      Expr.lam ((t{lv}).rename (fun v => Fin.natAdd N v)) ((b{lv}).rename (Ren.lift (fun v => Fin.natAdd N v)))
    have h_t := slotInterp_map t
    have h_b := (by simpa only [natAddRen_lift (N := N).symm] using slotInterp_map b)
    rw [h_t, h_b]
  | .forallE t b => by
    change Expr.forallE (slotInterp lv sl (t.map (.step .refl))) (slotInterp lv sl (b.map (.step .refl))) =
      Expr.forallE ((t{lv}).rename (fun v => Fin.natAdd N v)) ((b{lv}).rename (Ren.lift (fun v => Fin.natAdd N v)))
    have h_t := slotInterp_map t
    have h_b := (by simpa only [natAddRen_lift (N := N).symm] using slotInterp_map b)
    rw [h_t, h_b]
  | .letE t v b => by
    change Expr.letE (slotInterp lv sl (t.map (.step .refl))) (slotInterp lv sl (v.map (.step .refl))) (slotInterp lv sl (b.map (.step .refl))) =
      Expr.letE ((t{lv}).rename (fun v => Fin.natAdd N v)) ((v{lv}).rename (fun v => Fin.natAdd N v)) ((b{lv}).rename (Ren.lift (fun v => Fin.natAdd N v)))
    have h_t := slotInterp_map t
    have h_v := slotInterp_map v
    have h_b := (by simpa only [natAddRen_lift (N := N).symm] using slotInterp_map b)
    rw [h_t, h_v, h_b]
termination_by structural e

/-- A telescope of the extension, read behind the slot context. -/
def slotInterpCtx : {a b : Nat} → Ctx (ζ₀.snoc (.inductive ι)) ℓ' a b → Ctx ζ₀ ℓ (N + a) (N + b)
  | _, _, .nil => .nil
  | _, _, .snoc Γ t => .snoc (slotInterpCtx Γ) (slotInterp lv sl t)

theorem slotInterp_pi {a b : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ' a b)
    (B : Expr (ζ₀.snoc (.inductive ι)) ℓ' b) :
    slotInterp lv sl (Δ.pi B) = (slotInterpCtx lv sl Δ).pi (slotInterp lv sl B) := by
  induction Δ with
  | nil => simp [slotInterpCtx]
  | snoc Δ t ih => exact (ih _).trans rfl

theorem slotInterpCtx_get {M : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ' 0 M)
    (v : Var M) :
    (Ω ++ slotInterpCtx lv sl Γ).get (Fin.natAdd N v) = slotInterp lv sl (Γ.get v) := by
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ t ih =>
    rename_i m
    change Ctx.get (Fin.natAdd N v) ((Ω ++ slotInterpCtx lv sl Γ).snoc (slotInterp lv sl t)) = _
    simp only [Ctx.get]
    by_cases h : v.val = m
    · simp [h, slotInterp_wk]
    · simp only [Fin.val_natAdd, show ¬ N + v.val = N + m by omega, dite_false, h, slotInterp_wk]
      congr 1
      exact ih (v.castLT (by omega))

end Commute

end Leap.SessionTheory
