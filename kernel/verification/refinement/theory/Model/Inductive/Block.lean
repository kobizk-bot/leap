module

public import Model.Inductive.Evidence
public import Model.Inductive.AxInst

/-!
# The block, decoration, and role map

Stable field partition on `CtorEv` (`ordFields`, `recFields`, `ordBefore`, `recBefore`,
`stablePerm`), `blockSig`, collapse (`collapseTerm`, `collapseSubst`, `collapseExpr`,
`collapseTele`), stage maps without `blockOf` (`primTerm`, `primMap`, `auxParams`, `extAuxTerm`,
`extTerm`, `extMap`), `blockOf`, `famIndTerm_eq_primTerm`, `famAuxTerm_eq_extAuxTerm`,
`blockDecor`, `blockDecor_srcFields_inr_eq`, `Roles.snocInd`, `Roles.snocInd_extends`,
`blockCoords`, and `blockBind`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm auxParams_here_var
  head_position_lt roleCoord_entryIndex_lt roleCoord_entryIndex_map roleCoord_map_step_inj)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv
  famAxSigs famAxPrefix famAxHeadOf classifyFamAxHead unstepFamAxHead
  sigsPrefix_eq)

/-! ### Stable field partition on `CtorEv` -/

def toSortIdx (p r : Nat) (t : Fin (p + r)) : Fin p ⊕ Fin r :=
  if h : t.val < p then .inl ⟨t.val, h⟩
  else .inr ⟨t.val - p, by omega⟩

end Model

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

section FinRangeFilter

private theorem filter_add_not_length {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter fun x => !p x).length + (l.filter p).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_add_not_length p xs
    cases hp : p x <;> simp [hp] <;> omega

private theorem filter_sublist_length {α : Type} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := filter_sublist_length h xs
    cases hp : p x with
    | false =>
      cases hq : q x <;> simp [hp, hq] <;> omega
    | true =>
      have hq := h x hp
      simp [hp, hq]; omega

private theorem filter_strict_lt_of_mem {α : Type} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) {a : α} :
    ∀ {l : List α}, a ∈ l → p a = false → q a = true →
      (l.filter p).length < (l.filter q).length
  | [], ha, _, _ => nomatch ha
  | x :: xs, ha, hpa, hqa => by
    rcases List.mem_cons.mp ha with rfl | hmem
    · have ih := filter_sublist_length h xs
      simp [hpa, hqa]; omega
    · have ih := filter_strict_lt_of_mem h hmem hpa hqa
      cases hp : p x with
      | false => cases hq : q x <;> simp [hp, hq] <;> omega
      | true => have hq := h x hp; simp [hp, hq]; omega

private theorem finRange_filter_split (n : Nat) (p : Fin n → Bool) (m : Nat) (_hm : m ≤ n) :
    (List.finRange n).filter p =
      (List.finRange n).filter (fun g => decide (g.val < m) && p g) ++
      (List.finRange n).filter (fun g => decide (m ≤ g.val) && p g) := by
  have hgen : ∀ (l : List (Fin n)),
      (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → (l[i]'hi).val < (l[j]'hj).val) →
      l.filter p =
        l.filter (fun g => decide (g.val < m) && p g) ++
        l.filter (fun g => decide (m ≤ g.val) && p g) := by
    intro l hmono
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hmono' : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
          i < j → (xs[i]'hi).val < (xs[j]'hj).val := fun i j hi hj hij => by
        have := hmono (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
        simpa using this
      by_cases hx : x.val < m
      · have ih' := ih hmono'
        cases hp : p x <;> simp [hp, hx, Nat.not_le_of_lt hx, ih']
      · have hxge : m ≤ x.val := Nat.le_of_not_lt hx
        have hall : ∀ y ∈ xs, m ≤ y.val := by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          have hlt := hmono 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          omega
        have hleftNil : xs.filter (fun g => decide (g.val < m) && p g) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have hge := hall y hy
          simp [Nat.not_lt_of_ge hge]
        have hrightEq : xs.filter (fun g => decide (m ≤ g.val) && p g) = xs.filter p := by
          apply List.filter_congr
          intro y hy
          simp [hall y hy]
        cases hp : p x <;> simp [hp, hx, hxge, hleftNil, hrightEq]
  exact hgen (List.finRange n) fun i j hi hj hij => by
    simp [hij]

private theorem finRange_filter_succ (n : Nat) (p : Fin n → Bool) (g : Fin n) :
    (List.finRange n).filter (fun x => decide (x.val < g.val + 1) && p x) =
      (List.finRange n).filter (fun x => decide (x.val < g.val) && p x) ++
      if p g then [g] else [] := by
  have hsplit := finRange_filter_split n (fun x => decide (x.val < g.val + 1) && p x) g.val g.isLt.le
  rw [hsplit]
  congr 1
  · apply List.filter_congr
    intro x _
    by_cases h1 : x.val < g.val
    · have h2 : x.val < g.val + 1 := by omega
      simp [h1, h2]
    · simp [h1]
  · have hpred : ∀ x : Fin n,
        (decide (g.val ≤ x.val) && (decide (x.val < g.val + 1) && p x)) =
          (decide (x = g) && p g) := by
      intro x
      by_cases hEq : x = g
      · subst hEq; simp
      · have hne : x.val ≠ g.val := fun h => hEq (Fin.ext h)
        by_cases hle : g.val ≤ x.val
        · have hnotlt : ¬ x.val < g.val + 1 := by omega
          simp [hEq, hle, hnotlt]
        · simp [hEq, hle]
    rw [List.filter_congr fun x _ => hpred x]
    cases hpg : p g with
    | false =>
      simp
    | true =>
      have hsingle : ∀ (l : List (Fin n)), l.Nodup → g ∈ l → l.filter (fun x => decide (x = g)) = [g] := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hxs
          · simp only [List.filter_cons, decide_true, ↓reduceIte]
            congr 1
            rw [List.filter_eq_nil_iff]
            intro y hy
            simp only [decide_eq_true_eq]
            intro hyEq; subst hyEq; exact hnd.1 hy
          · have hne : x ≠ g := fun h => hnd.1 (h ▸ hxs)
            simp only [List.filter_cons, decide_eq_true_eq, hne, ↓reduceIte]
            exact ih hnd.2 hxs
      simpa [hpg] using hsingle (List.finRange n) (List.nodup_finRange n) (List.mem_finRange g)

private theorem finRange_filter_get_before (n : Nat) (p : Fin n → Bool) (g : Fin n) (hg : p g = true) :
    let full := (List.finRange n).filter p
    let before := (List.finRange n).filter (fun x => decide (x.val < g.val) && p x)
    ∃ hlt : before.length < full.length, full[before.length]'hlt = g := by
  intro full before
  have h1 := finRange_filter_split n p (g.val + 1) g.isLt
  have h2 := finRange_filter_succ n p g
  simp only [hg, ↓reduceIte] at h2
  have hfull : full = before ++ g :: (List.finRange n).filter (fun x => decide (g.val + 1 ≤ x.val) && p x) := by
    dsimp [full, before]
    rw [h1, h2, List.append_assoc, List.singleton_append]
  have hlt : before.length < full.length := by rw [hfull]; simp
  refine ⟨hlt, ?_⟩
  simp [hfull]

end FinRangeFilter

section CtorPartition
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
  {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)}

def CtorEv.isRec (ev : CtorEv fe j) (g : Fin ev.nf) : Bool :=
  match ev.exit g with
  | .ordinary _ _ => false
  | .recursive _ _ _ _ _ _ => true

def CtorEv.ordFields (ev : CtorEv fe j) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => !ev.isRec g

def CtorEv.recFields (ev : CtorEv fe j) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => ev.isRec g

def CtorEv.ordBefore (ev : CtorEv fe j) (m : Nat) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => decide (g.val < m) && !ev.isRec g

def CtorEv.recBefore (ev : CtorEv fe j) (m : Nat) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => decide (g.val < m) && ev.isRec g

theorem CtorEv.ordFields_add_recFields (ev : CtorEv fe j) :
    ev.ordFields.length + ev.recFields.length = ev.nf := by
  unfold ordFields recFields
  rw [filter_add_not_length ev.isRec (List.finRange ev.nf), List.length_finRange]

theorem CtorEv.ordBefore_zero (ev : CtorEv fe j) : ev.ordBefore 0 = [] := by
  unfold ordBefore
  rw [List.filter_eq_nil_iff]
  intro x _; simp

theorem CtorEv.ordBefore_full (ev : CtorEv fe j) : ev.ordBefore ev.nf = ev.ordFields := by
  unfold ordBefore ordFields
  apply List.filter_congr
  intro g _; simp [g.isLt]

theorem CtorEv.ordBefore_succ (ev : CtorEv fe j) (g : Fin ev.nf) :
    (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + if ev.isRec g then 0 else 1 := by
  unfold ordBefore
  rw [finRange_filter_succ ev.nf (fun x => !ev.isRec x) g]
  cases h : ev.isRec g <;> simp

theorem CtorEv.ordBefore_le_ordFields (ev : CtorEv fe j) (m : Nat) :
    (ev.ordBefore m).length ≤ ev.ordFields.length :=
  filter_sublist_length (fun _ h => (Bool.and_eq_true _ _ |>.mp h).2) (List.finRange ev.nf)

theorem CtorEv.ordBefore_lt_ordFields (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = false) :
    (ev.ordBefore g.val).length < ev.ordFields.length :=
  filter_strict_lt_of_mem (fun _ hx => (Bool.and_eq_true _ _ |>.mp hx).2)
    (List.mem_finRange g) (by simp) (by simp [h])

theorem CtorEv.recBefore_lt_recFields (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = true) :
    (ev.recBefore g.val).length < ev.recFields.length :=
  filter_strict_lt_of_mem (fun _ hx => (Bool.and_eq_true _ _ |>.mp hx).2)
    (List.mem_finRange g) (by simp) h

theorem CtorEv.ordFields_get_isRec (ev : CtorEv fe j) (f : Fin ev.ordFields.length) :
    ev.isRec ev.ordFields[f] = false := by
  have hmem : ev.ordFields[f] ∈ ev.ordFields := List.getElem_mem f.isLt
  have h := (List.mem_filter.mp hmem).2
  simpa using h

theorem CtorEv.recFields_get_isRec (ev : CtorEv fe j) (f : Fin ev.recFields.length) :
    ev.isRec ev.recFields[f] = true := by
  have hmem : ev.recFields[f] ∈ ev.recFields := List.getElem_mem f.isLt
  exact (List.mem_filter.mp hmem).2

theorem CtorEv.ordFields_get_ordBefore (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = false) :
    ev.ordFields[(ev.ordBefore g.val).length]'(ev.ordBefore_lt_ordFields g h) = g :=
  (finRange_filter_get_before ev.nf (fun x => !ev.isRec x) g (by simp [h])).2

theorem CtorEv.recFields_get_recBefore (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = true) :
    ev.recFields[(ev.recBefore g.val).length]'(ev.recBefore_lt_recFields g h) = g :=
  (finRange_filter_get_before ev.nf ev.isRec g h).2

theorem CtorEv.ordBefore_ordFields_get (ev : CtorEv fe j) (f : Fin ev.ordFields.length) :
    (ev.ordBefore ev.ordFields[f].val).length = f.val := by
  have hnd : ev.ordFields.Nodup := (List.nodup_finRange ev.nf).filter _
  have his := ev.ordFields_get_isRec f
  have hget := ev.ordFields_get_ordBefore ev.ordFields[f] his
  exact (List.Nodup.getElem_inj_iff hnd).mp hget

theorem CtorEv.recBefore_recFields_get (ev : CtorEv fe j) (f : Fin ev.recFields.length) :
    (ev.recBefore ev.recFields[f].val).length = f.val := by
  have hnd : ev.recFields.Nodup := (List.nodup_finRange ev.nf).filter _
  have his := ev.recFields_get_isRec f
  have hget := ev.recFields_get_recBefore ev.recFields[f] his
  exact (List.Nodup.getElem_inj_iff hnd).mp hget

def CtorEv.ordValAux (ev : CtorEv fe j) (g : Fin ev.nf) (hg : ev.isRec g = false) :
    Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g.val) :=
  match h : ev.exit g with
  | .ordinary O _ => O
  | .recursive _ _ _ _ _ _ =>
      False.elim (by
        have h' : ev.isRec g = true := by simp [CtorEv.isRec, h]
        rw [hg] at h'
        cases h')

def CtorEv.ordVal (ev : CtorEv fe j) (f : Fin ev.ordFields.length) :
    Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + ev.ordFields[f].val) :=
  ev.ordValAux ev.ordFields[f] (ev.ordFields_get_isRec f)

/-- Data of a recursive field exit, unpacked in one match with no dependent casts. -/
structure RecExit (fe : FormerEv E₀ ℓ₀ (p + r)) (g : Nat) : Type where
  arity : Nat
  target : Fin (p + r)
  tele : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g) (fe.np + g + arity)
  idx : Fin (fe.nidx target) → Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g + arity)

def CtorEv.recExitAux (ev : CtorEv fe j) (g : Fin ev.nf) (hg : ev.isRec g = true) :
    RecExit fe g.val :=
  match h : ev.exit g with
  | .ordinary _ _ =>
      False.elim (by
        have h' : ev.isRec g = false := by simp [CtorEv.isRec, h]
        rw [hg] at h'
        cases h')
  | .recursive arity Δ t κ _ _ => ⟨arity, t, Δ, κ⟩

def CtorEv.recExit (ev : CtorEv fe j) (f : Fin ev.recFields.length) :
    RecExit fe ev.recFields[f].val :=
  ev.recExitAux ev.recFields[f] (ev.recFields_get_isRec f)

abbrev CtorEv.recArity (ev : CtorEv fe j) (f : Fin ev.recFields.length) : Nat := (ev.recExit f).arity
abbrev CtorEv.recTargetFin (ev : CtorEv fe j) (f : Fin ev.recFields.length) : Fin (p + r) := (ev.recExit f).target
abbrev CtorEv.recTele (ev : CtorEv fe j) (f : Fin ev.recFields.length) := (ev.recExit f).tele
abbrev CtorEv.recIndices (ev : CtorEv fe j) (f : Fin ev.recFields.length) := (ev.recExit f).idx

/-- Stable partition permutation between written order (`ev.nf`) and positional order. -/
def CtorEv.stablePerm (ev : CtorEv fe j) :
    Perm (ev.ordFields.length + ev.recFields.length) where
  toMeta i :=
    let g := i.cast ev.ordFields_add_recFields
    if h : ev.isRec g = false then
      (⟨(ev.ordBefore g.val).length, ev.ordBefore_lt_ordFields g h⟩ : Fin ev.ordFields.length).castAdd _
    else
      Fin.natAdd ev.ordFields.length
        ⟨(ev.recBefore g.val).length, ev.recBefore_lt_recFields g (Bool.eq_true_of_not_eq_false h)⟩
  toLean o :=
    if h : o.val < ev.ordFields.length then
      (ev.ordFields[o.val]'h).cast ev.ordFields_add_recFields.symm
    else
      (ev.recFields[o.val - ev.ordFields.length]'(by omega)).cast ev.ordFields_add_recFields.symm
  left_inv i := by
    let g := i.cast ev.ordFields_add_recFields
    by_cases h : ev.isRec g = false
    · have hlt := ev.ordBefore_lt_ordFields g h
      have hget := ev.ordFields_get_ordBefore g h
      dsimp only
      rw [dite_eq_left h]
      simp only [Fin.val_castAdd]
      rw [dite_eq_left hlt]
      exact Fin.ext (by simpa [g, Fin.val_cast] using congrArg Fin.val hget)
    · have htr := Bool.eq_true_of_not_eq_false h
      have hge : ¬ (ev.ordFields.length + (ev.recBefore g.val).length < ev.ordFields.length) := by omega
      have hget := ev.recFields_get_recBefore g htr
      dsimp only
      rw [dite_eq_right h]
      simp only [Fin.val_natAdd]
      rw [dite_eq_right hge]
      simp only [Nat.add_sub_cancel_left]
      exact Fin.ext (by simpa [g, Fin.val_cast] using congrArg Fin.val hget)
  right_inv o := by
    by_cases h : o.val < ev.ordFields.length
    · have his : ev.isRec (ev.ordFields[o.val]'h) = false := ev.ordFields_get_isRec ⟨o.val, h⟩
      have hcast : ((ev.ordFields[o.val]'h).cast ev.ordFields_add_recFields.symm).cast
          ev.ordFields_add_recFields = ev.ordFields[o.val]'h := Fin.ext rfl
      dsimp only
      rw [dite_eq_left h, hcast, dite_eq_left his]
      exact Fin.ext (ev.ordBefore_ordFields_get ⟨o.val, h⟩)
    · have hlt : o.val - ev.ordFields.length < ev.recFields.length := by omega
      have his : ev.isRec (ev.recFields[o.val - ev.ordFields.length]'hlt) = true :=
        ev.recFields_get_isRec ⟨o.val - ev.ordFields.length, hlt⟩
      have hne : ev.isRec (ev.recFields[o.val - ev.ordFields.length]'hlt) ≠ false := by
        rw [his]; decide
      have hcast : ((ev.recFields[o.val - ev.ordFields.length]'hlt).cast
          ev.ordFields_add_recFields.symm).cast ev.ordFields_add_recFields =
          ev.recFields[o.val - ev.ordFields.length]'hlt := Fin.ext rfl
      dsimp only
      rw [dite_eq_right h, hcast, dite_eq_right hne]
      exact Fin.ext (by
        have hpos : (ev.recBefore (ev.recFields[o.val - ev.ordFields.length]'hlt).val).length =
            o.val - ev.ordFields.length :=
          ev.recBefore_recFields_get ⟨o.val - ev.ordFields.length, hlt⟩
        simp only [Fin.val_natAdd, hpos]; omega)

end CtorPartition

end Leap.SessionTheory

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm auxParams_here_var
  head_position_lt roleCoord_entryIndex_lt roleCoord_entryIndex_map roleCoord_map_step_inj)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv
  famAxSigs famAxPrefix famAxHeadOf classifyFamAxHead unstepFamAxHead
  sigsPrefix_eq)

/-! ### The signature (`blockSig`), collapse, and stage maps -/

@[reducible] def blockSig (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) : IndSig where
  nlevels := syn.universes.length
  nparams := bev.fe.np
  nsorts := b.types.length
  nnested := syn.registry.length
  nindices s := bev.fe.nidx (Fin.castAdd syn.registry.length s)
  nctors s := (b.types[s]).ctors.length
  ctors s c :=
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    { nfields := ev.ordFields.length
      nrecFields := ev.recFields.length
      recursiveArity f := ev.recArity f
      recursiveTarget f := toSortIdx b.types.length syn.registry.length (ev.recTargetFin f) }
  auxNindices a := bev.fe.nidx (Fin.natAdd b.types.length a)
  auxNctors a := (bev.entry a).J.nctors (bev.entry a).sort
  auxCtors a c :=
    let e := bev.entry a
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let csig := e.J.ctors e.sort c
    { ctorNfields := csig.nfields
      ctorNrecFields := csig.nrecFields
      nIhs := ev.recFields.length
      ihFieldPos f :=
        ((bev.entryDecor a).ctorPerm (.inl e.sort) c).toMeta
          ((ev.recFields[f]).cast (bev.dims_aux_nf a c))
      ihArity f := ev.recArity f
      ihTarget f := toSortIdx b.types.length syn.registry.length (ev.recTargetFin f) }

theorem blockSig_allNindices_toSortIdx (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (t : Fin (b.types.length + syn.registry.length)) :
    (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t) = bev.fe.nidx t := by
  unfold toSortIdx
  split
  · next h =>
    change bev.fe.nidx (Fin.castAdd _ ⟨t.val, h⟩) = bev.fe.nidx t
    congr 1
  · next h =>
    change bev.fe.nidx (Fin.natAdd _ ⟨t.val - b.types.length, _⟩) = bev.fe.nidx t
    congr 1; apply Fin.ext; simp; omega

/-- The `PUnit` seed head inside `P.ζ`. -/
def punitHead (P : Pred) : Head P.ζ (.inductive PUnit.sig) :=
  Head.here.map P.pre.sigs

/-- Instance 2 head target: every family axiom `j` goes to the constant function into `PUnit`
at `fe.level`, over the parameter and index telescopes of `j`. -/
def collapseTerm (P : Pred) {ℓ₀ k : Nat} (fe : FormerEv P.E ℓ₀ k) (j : Fin k)
    {ℓ : Nat} (ls : Fin ℓ₀ → Level ℓ) : Expr P.ζ ℓ 0 :=
  ((fe.params ++ fe.indices j){ls}).lam (Metalean.Checker.Value.PUnit.type (punitHead P) (fe.level{ls}))

/-- Collapse substitution `σ m : Subst P.ζ ℓ₀ (fe.np + m) (fe.np + (ev.ordBefore m).length)`. -/
def collapseSubst (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) :
    (m : Nat) → (hm : m ≤ ev.nf) → Subst P.ζ ℓ₀ (fe.np + m) (fe.np + (ev.ordBefore m).length)
  | 0, _ => fun v => .var (Fin.cast (by simp [CtorEv.ordBefore_zero]) v)
  | m + 1, hm =>
    let g : Fin ev.nf := ⟨m, hm⟩
    let prev := collapseSubst P ev m (Nat.le_of_succ_le hm)
    match h : ev.exit g with
    | .ordinary _ _ =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, h]
      fun v =>
        if hv : v.val < fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.castLE (by rw [hlen]; omega))
        else
          .var ⟨fe.np + (ev.ordBefore m).length, by rw [hlen]; omega⟩
    | .recursive arity Δ _ _ _ _ =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, h]
      let Δ' : Ctx P.ζ ℓ₀ (fe.np + (ev.ordBefore m).length) (fe.np + (ev.ordBefore m).length + arity) :=
        Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)
      let u : Expr P.ζ ℓ₀ (fe.np + (ev.ordBefore (m + 1)).length) :=
        (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename
          (Fin.cast (by rw [hlen]))
      fun v =>
        if hv : v.val < fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.cast (by rw [hlen]))
        else
          u

def collapseExpr (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf)
    (e : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m)) :
    Expr P.ζ ℓ₀ (fe.np + (ev.ordBefore m).length) :=
  (axMap Sigs.Prefix.refl (collapseTerm P fe) e).subst (collapseSubst P ev m hm)

def collapseTele (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf) {k : Nat}
    (Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m) (fe.np + m + k)) :
    Ctx P.ζ ℓ₀ (fe.np + (ev.ordBefore m).length) (fe.np + (ev.ordBefore m).length + k) :=
  Ctx.substN (collapseSubst P ev m hm) k (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)

/-- Primary stage term of sort `s` at universe arguments `ls`, written without `blockOf`. -/
def primTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0 :=
  (((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)){ls}).map (.step .refl)).lam
    (.ind .here s ls
      (fun q : Fin (blockSig P b syn bev).nparams => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
      (fun i : Fin ((blockSig P b syn bev).nindices s) =>
        .var ⟨(blockSig P b syn bev).nparams + i.val, by dsimp [blockSig]; omega⟩))

/-- Public family-axiom translation (`k = p`) into `P.ζ.snoc (.inductive (blockSig ...))`. -/
def primMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ n : Nat} (e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ n) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ n :=
  axMap (.step .refl) (primTerm P b syn bev) e

def primMapCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ m n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ m n) :
    Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ m n :=
  axMapCtx (.step .refl) (primTerm P b syn bev) Δ

/-- Container parameter arguments for auxiliary sort `a`, written without `blockOf`. -/
def auxParams (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (q : Fin (bev.entry a).J.nparams) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np :=
  primMap P b syn bev ((bev.entry a).d q)

/-- Auxiliary stage term of entry `a` at universe arguments `ls`, written without `blockOf`. -/
def extAuxTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0 :=
  let e := bev.entry a
  (((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)){ls}).map (.step .refl)).lam
    (.ind (.there e.η) e.sort (fun k => (e.us k){ls})
      (fun q => ((auxParams P b syn bev a q){ls}).subst
        (fun p : Fin bev.fe.np => .var ⟨p.val, by omega⟩))
      (fun i => .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by
        have hi := (i.cast e.nidx_eq).isLt; omega⟩))

/-- Expanded stage term of member `j : Fin (p + r)` at universe arguments `ls`. -/
def extTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length))
    {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0 :=
  match toSortIdx b.types.length syn.registry.length j with
  | .inl s => primTerm P b syn bev s ls
  | .inr a => extAuxTerm P b syn bev a ls

/-- Expanded family-axiom translation (`k = p + r`) into `P.ζ.snoc (.inductive (blockSig ...))`. -/
def extMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ n : Nat} (e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ n :=
  axMap (.step .refl) (extTerm P b syn bev) e

def extMapCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ m n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ m n) :
    Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ m n :=
  axMapCtx (.step .refl) (extTerm P b syn bev) Δ

private theorem Ctx.lam_noSelfCtorRecr {ζ : Sigs} {ι : IndSig} {ℓ a b : Nat}
    {Δ : Ctx (ζ.snoc (.inductive ι)) ℓ a b} {e : Expr (ζ.snoc (.inductive ι)) ℓ b}
    (hΔ : Δ.Forall fun _ t => t.NoSelfCtorRecr) (he : e.NoSelfCtorRecr) :
    (Δ.lam e).NoSelfCtorRecr := by
  induction Δ with
  | nil => exact he
  | snoc _ _ ih =>
    cases hΔ with
    | snoc hΔ' ht => exact ih hΔ' ⟨ht, he⟩

private theorem Ctx.map_step_noSelfCtorRecr {ζ : Sigs} {ι : IndSig} {ℓ a b : Nat}
    (Δ : Ctx ζ ℓ a b) :
    (Ctx.map (.step (sig := .inductive ι) .refl) Δ).Forall fun _ t => t.NoSelfCtorRecr := by
  induction Δ with
  | nil => exact .nil
  | snoc _ t ih => exact .snoc ih (Expr.NoSelfCtorRecr.map_step t)

private theorem Expr.NoSelfCtorRecr.instL {ζ : Sigs} {ι : IndSig} {ℓ₁ ℓ₂ n : Nat}
    {e : Expr (ζ.snoc (.inductive ι)) ℓ₁ n} (h : e.NoSelfCtorRecr) (ls : Param ℓ₁ → Level ℓ₂) :
    (e{ls}).NoSelfCtorRecr := by
  induction e with
  | var _ => trivial
  | sort _ => trivial
  | const _ _ => trivial
  | ind _ _ _ _ _ ihp ihi => exact ⟨fun p => ihp p (h.1 p), fun i => ihi i (h.2 i)⟩
  | ctor η _ _ _ _ _ _ ihp ihf ihr =>
    cases η with
    | here => exact h
    | there _ => exact ⟨fun p => ihp p (h.1 p), fun f => ihf f (h.2.1 f), fun r => ihr r (h.2.2 r)⟩
  | recr η _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihj =>
    cases η with
    | here => exact h
    | there _ =>
      exact ⟨fun p => ihp p (h.1 p), fun t => ihm t (h.2.1 t),
        fun t c => ihmin t c (h.2.2.1 t c), fun i => ihi i (h.2.2.2.1 i), ihj h.2.2.2.2⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα h.1, ihr h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα h.1, ihr h.2.1, iha h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2⟩
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | forallE _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩

private theorem Expr.NoSelfCtorRecr.subst {ζ : Sigs} {ι : IndSig} {ℓ m n : Nat}
    {e : Expr (ζ.snoc (.inductive ι)) ℓ m} {σ : Subst (ζ.snoc (.inductive ι)) ℓ m n}
    (he : e.NoSelfCtorRecr) (hσ : ∀ v, (σ v).NoSelfCtorRecr) :
    (e.subst σ).NoSelfCtorRecr := by
  induction e generalizing n with
  | var v => exact hσ v
  | sort _ => trivial
  | const _ _ => trivial
  | ind _ _ _ _ _ ihp ihi => exact ⟨fun p => ihp p (he.1 p) hσ, fun i => ihi i (he.2 i) hσ⟩
  | ctor η _ _ _ _ _ _ ihp ihf ihr =>
    cases η with
    | here => exact he
    | there _ =>
      exact ⟨fun p => ihp p (he.1 p) hσ, fun f => ihf f (he.2.1 f) hσ,
        fun r => ihr r (he.2.2 r) hσ⟩
  | recr η _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihj =>
    cases η with
    | here => exact he
    | there _ =>
      exact ⟨fun p => ihp p (he.1 p) hσ, fun t => ihm t (he.2.1 t) hσ,
        fun t c => ihmin t c (he.2.2.1 t c) hσ, fun i => ihi i (he.2.2.2.1 i) hσ,
        ihj he.2.2.2.2 hσ⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα he.1 hσ, ihr he.2 hσ⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα he.1 hσ, ihr he.2.1 hσ, iha he.2.2 hσ⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα he.1 hσ, ihr he.2.1 hσ, ihβ he.2.2.1 hσ, ihf he.2.2.2.1 hσ,
      ihh he.2.2.2.2.1 hσ, iha he.2.2.2.2.2 hσ⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα he.1 hσ, ihr he.2.1 hσ, ihβ he.2.2.1 hσ, ihf he.2.2.2.1 hσ, iha he.2.2.2.2 hσ⟩
  | app _ _ ihf iha => exact ⟨ihf he.1 hσ, iha he.2 hσ⟩
  | lam _ _ iht ihb =>
    refine ⟨iht he.1 hσ, ihb he.2 fun v => ?_⟩
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last]; trivial
    | cast v => simp [Subst.lift_castSucc]; exact (hσ v).rename _
  | forallE _ _ iht ihb =>
    refine ⟨iht he.1 hσ, ihb he.2 fun v => ?_⟩
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last]; trivial
    | cast v => simp [Subst.lift_castSucc]; exact (hσ v).rename _
  | letE _ _ _ iht ihv ihb =>
    refine ⟨iht he.1 hσ, ihv he.2.1 hσ, ihb he.2.2 fun v => ?_⟩
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last]; trivial
    | cast v => simp [Subst.lift_castSucc]; exact (hσ v).rename _

theorem primTerm_noSelf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    (primTerm P b syn bev s ls).NoSelfCtorRecr :=
  Ctx.lam_noSelfCtorRecr (Ctx.map_step_noSelfCtorRecr _) ⟨fun _ => trivial, fun _ => trivial⟩

theorem extTerm_noSelf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length)) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    (extTerm P b syn bev j ls).NoSelfCtorRecr := by
  unfold extTerm
  cases toSortIdx b.types.length syn.registry.length j with
  | inl s => exact primTerm_noSelf P b syn bev s ls
  | inr a =>
    unfold extAuxTerm
    apply Ctx.lam_noSelfCtorRecr (Ctx.map_step_noSelfCtorRecr _)
    refine ⟨fun q => ?_, fun _ => trivial⟩
    exact Model.Expr.NoSelfCtorRecr.subst
      ((axMap_noSelfCtorRecr _ (primTerm_noSelf P b syn bev) _).instL ls) fun _ => trivial

/-! ### The block (`blockOf`) and decoration (`blockDecor`) -/

/-- Pure renaming from written prefix `a + g` into the container constructor's positional context
`a + nfields + nrecFields` via `Perm.invRen`. -/
def auxToPosRen {a k g n₁ n₂ : Nat} (hg : g ≤ k) (hkn : a + k = n₁ + n₂) (perm : Perm k) :
    Ren (a + g) (n₁ + n₂) :=
  fun v => Fin.cast hkn (perm.invRen (a := a) (v.castLE (by omega)))

def blockOf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Inductive P.ζ (blockSig P b syn bev) where
  params := bev.fe.params
  indices s := bev.fe.indices (Fin.castAdd syn.registry.length s)
  level := bev.fe.level
  ctors s c :=
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    { ordinary f :=
        let g := ev.ordFields[f]
        { type := (collapseExpr P ev g.val g.isLt.le (ev.ordVal f)).rename
                    (Fin.cast (congrArg (bev.fe.np + ·) (ev.ordBefore_ordFields_get f)))
          level := ev.u g }
      recursive f :=
        let g := ev.recFields[f]
        let arity := ev.recArity f
        have hbase : bev.fe.np + (ev.ordBefore g.val).length ≤ bev.fe.np + ev.ordFields.length :=
          Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) _
        { tele := Ctx.renameN (Fin.castLE hbase) (collapseTele P ev g.val g.isLt.le (ev.recTele f))
          indices i :=
            let κ_i := ev.recIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev _))
            (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) κ_i).subst
                ((collapseSubst P ev g.val g.isLt.le).liftN arity)).rename
              (Ren.liftN (Fin.castLE hbase) arity)).map (.step .refl)
          indices_noSelf i := Expr.NoSelfCtorRecr.map_step _ }
      targetIndices i :=
        (collapseExpr P ev ev.nf le_rfl (ev.is i)).rename
          (Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length ev.ordBefore_full))) }
  auxSorts a :=
    let e := bev.entry a
    { containerSig := e.J
      head := e.η
      sort := e.sort
      nindices_eq := e.nidx_eq
      nctors_eq := rfl
      ctorArity_eq _ := ⟨rfl, rfl⟩
      levels := e.us
      params q := auxParams P b syn bev a q
      params_noSelf q := axMap_noSelfCtorRecr _ (primTerm_noSelf P b syn bev) _
      ctors c :=
        let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
        let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
        { ihTele f :=
            let g := ev.recFields[f]
            let ρ := auxToPosRen (a := bev.fe.np)
              (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
              (hkn := (Nat.add_assoc _ _ _).symm) perm
            Ctx.renameN ρ (extMapCtx P b syn bev (ev.recTele f))
          ihIndices f i :=
            let g := ev.recFields[f]
            let ρ := auxToPosRen (a := bev.fe.np)
              (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
              (hkn := (Nat.add_assoc _ _ _).symm) perm
            let κ_i := ev.recIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev _))
            (extMap P b syn bev κ_i).rename (Ren.liftN ρ (ev.recArity f))
          ihTele_noSelf f :=
            Ctx.noSelfCtorRecr_renameN _ (axMapCtx_noSelfCtorRecr _ (extTerm_noSelf P b syn bev) _)
          ihIndices_noSelf f i :=
            Expr.NoSelfCtorRecr.rename _ (axMap_noSelfCtorRecr _ (extTerm_noSelf P b syn bev) _) } }

theorem famIndTerm_eq_primTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    famIndTerm P.E (blockOf P b syn bev) s ls = primTerm P b syn bev s ls := by
  unfold famIndTerm HeadSpec.term indHeadSpec primTerm
  have hblk : ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block =
      (blockOf P b syn bev).map (.step .refl) :=
    Entry.block_map (.inductive (blockOf P b syn bev)) (.step .refl)
  rw [hblk]
  simp only [Inductive.map, Inductive.argTele, blockOf, Ctx.map_instL, Ctx.map_append]

theorem famAuxTerm_eq_extAuxTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    famAuxTerm P.E (blockOf P b syn bev) (fun a => bev.fe.indices (Fin.natAdd b.types.length a)) a ls =
      extAuxTerm P b syn bev a ls := by
  have hauxP :
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.auxParams .here a ls
        (fun p : Fin (blockSig P b syn bev).nparams =>
          Expr.var (n := bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a))
            ⟨p.val, by have hp : p.val < bev.fe.np := p.isLt; omega⟩) =
      fun q => Expr.subst
        (fun p : Fin bev.fe.np =>
          Expr.var (n := bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)) ⟨p.val, by omega⟩)
        ((auxParams P b syn bev a q){ls}) := by
    funext q
    exact auxParams_here_var P.E (blockOf P b syn bev) a ls _ q
  unfold famAuxTerm extAuxTerm
  congr 1
  simp only [Inductive.sortType]
  rw [hauxP]
  rfl

def blockDecor (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    IndBlockDecor (P.E.snoc (.inductive (blockOf P b syn bev))) .here where
  ctorPerm
    | .inl s, c =>
        (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).stablePerm
    | .inr a, c =>
        (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
  srcFields
    | .inl s, c =>
        let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
        Tele.castEnd (by dsimp [blockSig]; rw [bev.nf_eq s c, ← ev.ordFields_add_recFields])
          (primMapCtx P b syn bev (bev.pubCtor s c).W)
    | .inr a, c =>
        let I := blockOf P b syn bev
        let e := bev.entry a
        let dec_aux := (bev.entryDecor a).map (Env.Prefix.step (entry := .inductive I) .refl)
        Ctx.substN (auxParams P b syn bev a)
          (e.J.allCtorArity (.inl e.sort) c)
          ((dec_aux.srcFields (.inl e.sort) c){e.us})
  onlyProp := syn.onlyProp

theorem blockDecor_srcFields_inr_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    (blockDecor P b syn bev).srcFields (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)
        ((((bev.entryDecor a).srcFields (.inl (bev.entry a).sort) c){(bev.entry a).us}).map (.step .refl)) := by
  dsimp only [blockDecor, IndBlockDecor.map]
  rw [Ctx.map_instL, sigsPrefix_eq Env.Prefix.refl.step.sigs (.step .refl)]

/-! ### The role map (`Roles.snocInd`, `blockCoords`, `blockBind`) -/

/-- Extend `ρ` along `Env.Prefix.step .refl` for a new inductive entry whose rows `bind` names. -/
def Roles.snocInd {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E} (ρ : Roles E pre) {ι : IndSig}
    (I : Inductive ζ ι) (decor : IndBlockDecor (E.snoc (.inductive I)) .here)
    (bind : Name → Option (RoleCoord (ζ := ζ.snoc (.inductive ι))))
    (hhere : ∀ n rc, bind n = some rc →
      rc.entryIndex = (Head.here : Head (ζ.snoc (.inductive ι)) (.inductive ι)).position)
    (hinj : ∀ n₁ n₂ rc, bind n₁ = some rc → bind n₂ = some rc → n₁ = n₂)
    (_hfresh : ∀ n, (bind n).isSome → ρ.coord n = none) :
    Roles (E.snoc (.inductive I)) pre.step where
  coord n := (bind n).orElse fun _ => (ρ.coord n).map (RoleCoord.map (.step .refl))
  indDecor := fun η => match η with
    | .here => some decor
    | .there η₀ => (ρ.indDecor η₀).map (IndBlockDecor.map (Env.Prefix.step .refl))
  coordInj := by
    intro n₁ n₂ rc h₁ h₂
    cases hb₁ : bind n₁ <;> cases hb₂ : bind n₂ <;> simp only [hb₁, hb₂, Option.orElse] at h₁ h₂
    · obtain ⟨rc₁, hrc₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨rc₂, hrc₂, heq⟩ := Option.map_eq_some_iff.mp h₂
      exact ρ.coordInj n₁ n₂ rc₁ hrc₁ (roleCoord_map_step_inj heq.symm ▸ hrc₂)
    · obtain ⟨rc₁, _, hrc₁⟩ := Option.map_eq_some_iff.mp h₁
      cases h₂
      have hidx := (hhere n₂ _ hb₂).symm.trans (congrArg RoleCoord.entryIndex hrc₁.symm)
      rw [roleCoord_entryIndex_map] at hidx
      exact absurd hidx (Nat.ne_of_gt (roleCoord_entryIndex_lt rc₁))
    · obtain ⟨rc₂, _, hrc₂⟩ := Option.map_eq_some_iff.mp h₂
      cases h₁
      have hidx := (hhere n₁ _ hb₁).symm.trans (congrArg RoleCoord.entryIndex hrc₂.symm)
      rw [roleCoord_entryIndex_map] at hidx
      exact absurd hidx (Nat.ne_of_gt (roleCoord_entryIndex_lt rc₂))
    · cases h₁; cases h₂
      exact hinj n₁ n₂ _ hb₁ hb₂
  seedPriv := by
    intro n rc h
    have hseed : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
        (Env.Prefix.step pre (entry := .inductive I)).sigs).position =
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position := rfl
    rw [hseed]
    cases hb : bind n <;> simp only [hb, Option.orElse] at h
    · obtain ⟨rc₀, hrc₀, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [roleCoord_entryIndex_map]
      exact ρ.seedPriv n rc₀ hrc₀
    · cases h
      rw [hhere n _ hb]
      exact Nat.ne_of_gt (head_position_lt (Head.here.map pre.sigs))

theorem Roles.snocInd_extends {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) {ι : IndSig} (I : Inductive ζ ι)
    (decor : IndBlockDecor (E.snoc (.inductive I)) .here)
    (bind : Name → Option (RoleCoord (ζ := ζ.snoc (.inductive ι))))
    (hhere hinj hfresh) :
    Roles.Extends ρ (ρ.snocInd I decor bind hhere hinj hfresh) (Env.Prefix.step .refl) where
  pre_sigs := sigsPrefix_eq _ _
  coord_mono n rc₀ hrc₀ := by
    have hnone : bind n = none := by
      cases hb : bind n with
      | none => rfl
      | some rc =>
        have := hfresh n (by simp [hb])
        rw [this] at hrc₀; cases hrc₀
    simp only [Roles.snocInd, hnone, Option.orElse, hrc₀, Option.map_some, Option.some.injEq]
    rfl
  indDecor_mono η d hd := by
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (ρ.indDecor η) = _
    simp [hd]

/-- `(name, coord)` list in layout order: formers, constructors in family-major order, primary
recursors, auxiliary recursors. Its first projection is `blockRowNames b syn`. -/
def blockCoords (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    List (Name × RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))) :=
  let formers := List.ofFn fun s : Fin b.types.length =>
    ((b.types[s]).sig.name, RoleCoord.ind .here s)
  let ctors := (List.finRange b.types.length).flatMap fun s =>
    List.ofFn fun c : Fin ((b.types[s]).ctors.length) =>
      (((b.types[s]).ctors[c]).sig.name, RoleCoord.ctor .here s c)
  let primRecs := List.ofFn fun s : Fin b.types.length =>
    (Lean.Name.str (b.types[s]).sig.name "rec", RoleCoord.recr .here (.inl s))
  let auxRecs := match b.types[0]? with
    | some t0 => List.ofFn fun a : Fin syn.registry.length =>
        (Lean.Name.str t0.sig.name s!"rec_{a.val + 1}", RoleCoord.recr .here (.inr a))
    | none => []
  formers ++ ctors ++ primRecs ++ auxRecs

def blockBind (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (n : Name) : Option (RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))) :=
  (blockCoords P b syn bev).lookup n

private theorem list_lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp hk
      subst hka; subst h
      exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (list_lookup_mem h)

private theorem list_map_flatMap.{u, v, w} {α : Type u} {β : Type v} {γ : Type w}
    (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, list_map_flatMap f g l]

private theorem list_mem_flatMap.{u, v} {α : Type u} {β : Type v} {g : α → List β} {y : β} :
    ∀ {l : List α}, y ∈ l.flatMap g ↔ ∃ a ∈ l, y ∈ g a
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, list_mem_flatMap]
    constructor
    · rintro (h | ⟨x, hx, hy⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hy⟩
    · rintro ⟨x, rfl | hx, hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨x, hx, hy⟩

theorem blockCoords_map_fst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (blockCoords P b syn bev).map Prod.fst = blockRowNames b syn := by
  dsimp only [blockCoords, blockRowNames]
  simp only [List.map_append, List.map_ofFn, Function.comp_def]
  rw [list_map_flatMap]
  simp only [List.map_ofFn, Function.comp_def]
  cases h0 : b.types[0]? <;> simp [List.map_ofFn, Function.comp_def]

private theorem mem_blockCoords_iff (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (n : Name) (rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))) :
    (n, rc) ∈ blockCoords P b syn bev ↔
      (∃ s : Fin b.types.length, (b.types[s]).sig.name = n ∧ RoleCoord.ind .here s = rc) ∨
      (∃ (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length),
        ((b.types[s]).ctors[c]).sig.name = n ∧ RoleCoord.ctor .here s c = rc) ∨
      (∃ s : Fin b.types.length, Lean.Name.str (b.types[s]).sig.name "rec" = n ∧ RoleCoord.recr .here (.inl s) = rc) ∨
      (∃ (t0 : IndDecl) (_ : b.types[0]? = some t0) (a : Fin syn.registry.length),
        Lean.Name.str t0.sig.name s!"rec_{a.val + 1}" = n ∧ RoleCoord.recr .here (.inr a) = rc) := by
  dsimp only [blockCoords]
  simp only [List.mem_append]
  rw [list_mem_flatMap]
  simp only [List.mem_ofFn, Prod.mk.injEq]
  constructor
  · rintro (((⟨s, h1, h2⟩ | ⟨s, _, c, h1, h2⟩) | ⟨s, h1, h2⟩) | haux)
    · exact Or.inl ⟨s, h1, h2⟩
    · exact Or.inr (Or.inl ⟨s, c, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, h1, h2⟩))
    · cases h0 : b.types[0]? with
      | none => rw [h0] at haux; cases haux
      | some t0 =>
        rw [h0] at haux
        obtain ⟨a, h1, h2⟩ := by simpa [List.mem_ofFn, Prod.mk.injEq] using haux
        exact Or.inr (Or.inr (Or.inr ⟨t0, rfl, a, h1, h2⟩))
  · rintro (⟨s, h1, h2⟩ | ⟨s, c, h1, h2⟩ | ⟨s, h1, h2⟩ | ⟨t0, h0, a, h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨s, h1, h2⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, c, h1, h2⟩))
    · exact Or.inl (Or.inr ⟨s, h1, h2⟩)
    · refine Or.inr ?_
      rw [h0]
      exact List.mem_ofFn.mpr ⟨a, Prod.ext h1 h2⟩

theorem blockBind_here (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ n rc, blockBind P b syn bev n = some rc →
      rc.entryIndex = (Head.here : Head (P.ζ.snoc (.inductive (blockSig P b syn bev)))
        (.inductive (blockSig P b syn bev))).position := by
  intro n rc h
  have hmem := (mem_blockCoords_iff P b syn bev n rc).mp (list_lookup_mem h)
  rcases hmem with ⟨s, _, rfl⟩ | ⟨s, c, _, rfl⟩ | ⟨s, _, rfl⟩ | ⟨t0, _, a, _, rfl⟩ <;> rfl

theorem blockBind_inj (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ n₁ n₂ rc, blockBind P b syn bev n₁ = some rc → blockBind P b syn bev n₂ = some rc → n₁ = n₂ := by
  intro n₁ n₂ rc h₁ h₂
  have hm₁ := (mem_blockCoords_iff P b syn bev n₁ rc).mp (list_lookup_mem h₁)
  have hm₂ := (mem_blockCoords_iff P b syn bev n₂ rc).mp (list_lookup_mem h₂)
  rcases hm₁ with ⟨s₁, rfl, rfl⟩ | ⟨s₁, c₁, rfl, rfl⟩ | ⟨s₁, rfl, rfl⟩ | ⟨t0₁, h0₁, a₁, rfl, rfl⟩
  · rcases hm₂ with ⟨s₂, rfl, hrc⟩ | ⟨_, _, _, hrc⟩ | ⟨_, _, hrc⟩ | ⟨_, _, _, _, hrc⟩
    · cases hrc; rfl
    · cases hrc
    · cases hrc
    · cases hrc
  · rcases hm₂ with ⟨_, _, hrc⟩ | ⟨s₂, c₂, rfl, hrc⟩ | ⟨_, _, hrc⟩ | ⟨_, _, _, _, hrc⟩
    · cases hrc
    · cases hrc; rfl
    · cases hrc
    · cases hrc
  · rcases hm₂ with ⟨_, _, hrc⟩ | ⟨_, _, _, hrc⟩ | ⟨s₂, rfl, hrc⟩ | ⟨_, _, _, _, hrc⟩
    · cases hrc
    · cases hrc
    · cases hrc; rfl
    · cases hrc
  · rcases hm₂ with ⟨_, _, hrc⟩ | ⟨_, _, _, hrc⟩ | ⟨_, _, hrc⟩ | ⟨t0₂, h0₂, a₂, rfl, hrc⟩
    · cases hrc
    · cases hrc
    · cases hrc
    · rw [h0₁] at h0₂; cases h0₂; cases hrc; rfl

theorem blockBind_fresh (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ n, (blockBind P b syn bev n).isSome → P.ρ.coord n = none := by
  intro n hs
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hs
  have hmem := list_lookup_mem hrc
  have hfst : n ∈ blockRowNames b syn := by
    rw [← blockCoords_map_fst P b syn bev]
    exact List.mem_map.mpr ⟨(n, rc), hmem, rfl⟩
  exact coord_none_of_not_mem_rows P (bev.names_fresh n hfst)

end Model
