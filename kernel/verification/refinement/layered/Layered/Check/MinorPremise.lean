import Layered.Check.Recursors
import Layered.Check.IndApp
import SessionTheory.ListLemmas

/-!
# Minor Premises (`inductive.rs`: `minor_premise`)

A constructor's minor premise opens its fields, and for each recursive field reopens the field's
reduced type at the parameters and earlier fields with fresh locals for the field's arguments, giving
an induction hypothesis local. The minor premise binds the hypotheses and then the fields over the
motive applied to the constructor application. The raw shapes are recorded by `MinorWalk`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-- The raw data of a recursive field: the field local, the family index, the index arguments of
its family, and its argument locals. -/
abbrev RecRaw := (U32 × RawTerm) × Nat × List RawTerm × List (U32 × RawTerm)

/-- A recursive field's shape `rsh` with `nargs` arguments, reopened after the opened handles
`oqs`: its telescope peels a binder per opened handle and opens the argument locals, it ends in the
block type `inds[idx]` at the levels, and the induction hypothesis type binds the arguments over the
motive at the indices applied to the field at the arguments. -/
def RecIH (gs : Option inductive.Gadgets) (np : Nat) (inds : List inductive.Ind) (levels : List U32) (pqs mqs oqs : List (U32 × RawTerm))
    (fq : U32 × RawTerm) (rsh : RawTerm) (nargs : Nat) (r : RecRaw) (ihq : U32 × RawTerm) : Prop :=
  r.1 = fq ∧ ∃ rbM rbF ind mq, PeelRaw rsh oqs.length rbM ∧ FieldPeel gs rbM oqs r.2.2.2 rbF ∧
    r.2.2.2.length = nargs ∧ inds[r.2.1]? = some ind ∧ mqs[r.2.1]? = some mq ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).1 =
      .const ind.d.name levels ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).2.length =
      np + ind.indices.val ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).2.take np =
      pqs.map (fun q => RawTerm.free q.1) ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).2.drop np = r.2.2.1 ∧
    ihq.2 = bindRaw false r.2.2.2 (.app (r.2.2.1.foldl .app (.free mq.1))
      ((r.2.2.2.map fun q => RawTerm.free q.1).foldl .app (.free fq.1)))

/-- `minor_premise`'s walk over the fields `fqs` and their shapes after the opened handles `oqs`:
each recursive field contributes its raw data and its induction hypothesis local. -/
inductive MinorWalk (gs : Option inductive.Gadgets) (np : Nat) (inds : List inductive.Ind) (levels : List U32) (pqs mqs : List (U32 × RawTerm)) :
    List (U32 × RawTerm) → List (U32 × RawTerm) → List (Option (RawTerm × Nat)) →
    List (RecRaw × (U32 × RawTerm)) → Prop
  | nil {oqs : List (U32 × RawTerm)} : MinorWalk gs np inds levels pqs mqs oqs ([] : List _) ([] : List _) ([] : List _)
  | skip {oqs fqs : List (U32 × RawTerm)} {fq : U32 × RawTerm} {shs : List (Option (RawTerm × Nat))}
      {w : List (RecRaw × (U32 × RawTerm))} :
      MinorWalk gs np inds levels pqs mqs (oqs ++ [fq]) fqs shs w → MinorWalk gs np inds levels pqs mqs oqs (fq :: fqs) (none :: shs) w
  | recur {oqs fqs : List (U32 × RawTerm)} {fq : U32 × RawTerm} {rsh : RawTerm} {n : Nat}
      {shs : List (Option (RawTerm × Nat))} {w : List (RecRaw × (U32 × RawTerm))} {r : RecRaw}
      {ihq : U32 × RawTerm} :
      RecIH gs np inds levels pqs mqs oqs fq rsh n r ihq → MinorWalk gs np inds levels pqs mqs (oqs ++ [fq]) fqs shs w →
      MinorWalk gs np inds levels pqs mqs oqs (fq :: fqs) (some (rsh, n) :: shs) ((r, ihq) :: w)

theorem MinorWalk.gadgets_mono {gs gs' : Option inductive.Gadgets} {np : Nat} {inds : List inductive.Ind}
    {levels : List U32} {pqs mqs : List (U32 × RawTerm)} (hgs : ∀ g, gs = some g → gs' = some g) :
    ∀ {oqs fqs : List (U32 × RawTerm)} {shs : List (Option (RawTerm × Nat))} {w : List (RecRaw × (U32 × RawTerm))},
      MinorWalk gs np inds levels pqs mqs oqs fqs shs w → MinorWalk gs' np inds levels pqs mqs oqs fqs shs w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip hw => .skip (MinorWalk.gadgets_mono hgs hw)
  | _, _, _, _, .recur hr hw => by
    obtain ⟨h1, rbM, rbF, ind, mq, h2, h3, h4⟩ := hr
    exact .recur ⟨h1, rbM, rbF, ind, mq, h2, h3.gadgets_mono hgs, h4⟩ (MinorWalk.gadgets_mono hgs hw)

/-- A shape handle of `check_ctor` and its raw reading. -/
def ShapeDen (nodes : scope_backend.Storage) : Option (U32 × Usize) → Option (RawTerm × Nat) → Prop
  | none, none => True
  | some (h, n), some (r, m) => RawTermDenotes (termCell nodes) h r ∧ n.val = m
  | _, _ => False

theorem ShapeDen.mono {a b : scope_backend.Storage} (hx : TermArenasExtend a b) :
    ∀ {s : Option (U32 × Usize)} {r : Option (RawTerm × Nat)}, ShapeDen a s r → ShapeDen b s r
  | none, none, _ => trivial
  | some (_, _), some (_, _), h => ⟨h.1.mono hx.cells, h.2⟩
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem forall₂_rtd_functional {N : Nat → Option expr_ast.Node} :
    ∀ {l : List U32} {r1 r2 : List RawTerm}, List.Forall₂ (RawTermDenotes N) l r1 →
      List.Forall₂ (RawTermDenotes N) l r2 → r1 = r2
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [RawTermDenotes.functional h1 h2, forall₂_rtd_functional t1 t2]

/-- A `recursive` entry of `minor_premise` and its raw data. -/
def RecEntry (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (e : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32) (r : RecRaw) : Prop :=
  VarOK nodes locals e.1 r.1 ∧ e.2.1.val = r.2.1 ∧
    List.Forall₂ (RawTermDenotes (termCell nodes)) e.2.2.1.val r.2.2.1 ∧ OpenedRun nodes locals e.2.2.2.val r.2.2.2

theorem RecEntry.grow {a b : scope_backend.Storage} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {e : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32} {r : RecRaw} (h : RecEntry a locals e r)
    (hx : TermArenasExtend a b) (hl : ∃ added, locals'.val = locals.val ++ added) : RecEntry b locals' e r := by
  exact ⟨h.1.grow hx hl, h.2.1, h.2.2.1.imp (fun _ _ hr => hr.mono hx.cells), h.2.2.2.grow hx hl⟩

/-- The locals a walk over recursive fields opens, in order: each recursive field's argument locals,
then its induction hypothesis. -/
def recOpened (w : List (RecRaw × (U32 × RawTerm))) : List (U32 × RawTerm) :=
  w.flatMap fun p => p.1.2.2.2 ++ [p.2]

/-- The locals `minor_premise` opens, in order: the fields, the recursive fields' argument locals and
induction hypotheses, and the minor premise. -/
def minorOpened (fqs : List (U32 × RawTerm)) (w : List (RecRaw × (U32 × RawTerm))) (zq : U32 × RawTerm) :
    List (U32 × RawTerm) :=
  fqs ++ recOpened w ++ [zq]

theorem recOpened_cons (p : RecRaw × (U32 × RawTerm)) (w : List (RecRaw × (U32 × RawTerm))) (zq : U32 × RawTerm) :
    recOpened (p :: w) ++ [zq] = p.1.2.2.2 ++ p.2 :: (recOpened w ++ [zq]) := by
  simp [recOpened]

theorem zip_slice_next {α β : Type} {z z' : core.iter.adapters.zip.Zip (core.slice.iter.Iter α) (core.slice.iter.Iter β)}
    {o : Option (α × β)}
    (h : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter α) (core.iter.traits.iterator.IteratorSliceIter β) z = Result.ok (o, z')) :
    (o = none ∧ (sliceRest z.fst = [] ∨ sliceRest z.snd = [])) ∨
      ∃ a b, o = some (a, b) ∧ sliceRest z.fst = a :: sliceRest z'.fst ∧ sliceRest z.snd = b :: sliceRest z'.snd := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
  dsimp only [core.iter.traits.iterator.IteratorSliceIter] at h
  obtain ⟨⟨oa, a'⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨hoa, hra⟩ := slice_next_rest ha
  cases oa with
  | none =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, .inl (List.head?_eq_none_iff.mp hoa.symm)⟩
  | some a =>
    obtain ⟨⟨ob, b'⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨hob, hrb⟩ := slice_next_rest hb
    cases ob with
    | none =>
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl ⟨rfl, .inr (List.head?_eq_none_iff.mp hob.symm)⟩
    | some b =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine .inr ⟨a, b, rfl, ?_, ?_⟩
      · rw [hra]; exact (List.cons_head?_tail hoa.symm).symm
      · rw [hrb]; exact (List.cons_head?_tail hob.symm).symm

theorem vec_index_from {v : alloc.vec.Vec U32} {a : Usize} {sl : Slice U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) v { start := a } = Result.ok sl) :
    sl.val = v.val.drop a.val ∧ a.val ≤ v.val.length :=
  Layered.Nbe.Physical.slice_range_from_val (s := v.slice) h

theorem length_lt_of_pairwise_pos {qs : List (U32 × RawTerm)} (hp : qs.Pairwise (fun a b => a.1.val < b.1.val))
    (hpos : ∀ q ∈ qs, 0 < q.1.val) : qs.length < 2 ^ 32 := by
  have hl := pairwise_lt_length_le (l := qs.map fun q => q.1.val - 1) (N := 2 ^ 32 - 1)
    (by
      rw [List.pairwise_map]
      exact hp.imp_of_mem fun ha hb hab => by have := hpos _ ha; have := hpos _ hb; omega)
    (by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      have := hpos q hq
      have : q.1.val < 2 ^ 32 := by scalar_tac
      omega)
  simp only [List.length_map] at hl
  omega

/-- `Terms::app` on the engine's terms as a checker step. -/
theorem app_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f a i : U32} {t' : term.Terms} {rf ra : RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hf : RawTermDenotes (termCell en.t.scope) f rf) (ha : RawTermDenotes (termCell en.t.scope) a ra)
    (h : term.Terms.app en.t f a = Result.ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧ RawTermDenotes (termCell t'.scope) i (.app rf ra) := by
  unfold term.Terms.app at h
  obtain ⟨hinv', ho', hX, hxN, hxL, hr⟩ :=
    hinv.node_step ho (n := .App f a) (r := .app rf ra) ⟨rf, ra, rfl, hf, ha⟩ h
  exact ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, hr⟩

/-- `inductive.rs:minor_premise`'s loop over the fields and their shapes: each recursive field
reopens its shape after the opened handles, reads its family as the block type `inds[idx]`, and
opens an induction hypothesis local at the motive applied to the field; at the end, the hypotheses
and then the fields are bound over `mt1`, and the result is a fresh checked local. -/
theorem minor_premise_loop_ok (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 out,
      inductive.minor_premise_loop inds params levels motives c c1 fields ret idx is cf cv cv1 mt mt1 ihs
        recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 = Result.ok out →
      ∀ z recs ck', out = .inr (z, recs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.locals.val ≠ [] → GadgetsInv c.en.t rows c.gadgets →
      ∀ mqs, List.Forall₂ (VarOK c.en.t.scope c.en.locals) motives.val mqs →
      ∀ pqs, List.Forall₂ (VarOK c.en.t.scope c.en.locals) params.val pqs →
      ∀ fqs, OpenedRun c.en.t.scope c.en.locals fields.val fqs → (∀ q ∈ fqs, 0 < q.1.val) →
      ∀ oqs, List.Forall₂ (VarOK c.en.t.scope c.en.locals) opened.val oqs →
      ∀ fqR, List.Forall₂ (VarOK c.en.t.scope c.en.locals) (sliceRest iter.fst) fqR →
      ∀ shR, List.Forall₂ (ShapeDen c.en.t.scope) (sliceRest iter.snd) shR → fqR.length = shR.length →
      ∀ ihqs, OpenedRun c.en.t.scope c.en.locals ihs.val ihqs → (∀ q ∈ ihqs, 0 < q.1.val) →
      ∀ rmt, RawTermDenotes (termCell c.en.t.scope) mt1 rmt →
      ∃ G' w zq new, QuotePost rows G Δ c.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep c ck' ∧
        MinorWalk ck'.gadgets params.val.length inds.val levels.val pqs mqs oqs fqR shR w ∧
        recs.val = recursive.val ++ new ∧ List.Forall₂ (RecEntry ck'.en.t.scope ck'.en.locals) new (w.map Prod.fst) ∧
        VarOK ck'.en.t.scope ck'.en.locals z zq ∧
        zq.2 = bindRaw false fqs (bindRaw false (ihqs ++ w.map Prod.snd) rmt) ∧
        (∃ hs, OpenedRun ck'.en.t.scope ck'.en.locals hs (ihqs ++ w.map Prod.snd)) ∧
        (recOpened w ++ [zq]).Pairwise (fun a b => a.1.val < b.1.val) ∧
        (∀ q ∈ recOpened w ++ [zq], c.en.locals.val.length ≤ q.1.val) ∧
        NewLocalsReplayed c.en ck'.en G' Δ := by
  partial_induct inductive.minor_premise_loop
  intro loop ih c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 sq6 sq7 e1 c3
    out h z recs ck' hout G Δ hinv ho hne hgI mqs hmq pqs hps fqs hfq hfpos oqs hoq fqR hfR shR hsR hlenR ihqs hih
    hihpos rmt hrmt
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨f, shape, rfl, hfst, hsnd⟩
  · -- end of the fields: bind the hypotheses, then the fields, and open the minor premise
    have hR : fqR = [] ∧ shR = [] := by
      rcases hemp with he | he
      · rw [he] at hfR; cases hfR; exact ⟨rfl, List.length_eq_zero_iff.mp (by rw [← hlenR]; rfl)⟩
      · rw [he] at hsR; cases hsR; exact ⟨List.length_eq_zero_iff.mp (by rw [hlenR]; rfl), rfl⟩
    obtain ⟨rfl, rfl⟩ := hR
    simp only at hs6
    obtain ⟨⟨mt2, ckA⟩, hb1, hs6⟩ := bind_eq_ok hs6
    simp only [Aeneas.Std.uncurry_apply_pair] at hs6
    obtain ⟨⟨mt3, ckB⟩, hb2, hs6⟩ := bind_eq_ok hs6
    simp only [Aeneas.Std.uncurry_apply_pair] at hs6
    obtain ⟨⟨r, ckC⟩, hcl, hs6⟩ := bind_eq_ok hs6
    simp only [Aeneas.Std.uncurry_apply_pair] at hs6
    have hdi : (alloc.vec.Vec.deref ihs).val = ihs.val := by simp [alloc.vec.Vec.deref]
    have hdf : (alloc.vec.Vec.deref fields).val = fields.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨hqA, hrA⟩ := checker_bind_post hinv ho hne (by rw [hdi]; exact hih.1)
      (by rw [hdi, hih.1.length_eq]; exact length_lt_of_pairwise_pos hih.2 hihpos) hrmt hb1
    obtain ⟨adA, hadA⟩ := hqA.locals
    obtain ⟨hqB, hrB⟩ := checker_bind_post hqA.inv hqA.outer (by rw [hadA]; simp [hne])
      (by rw [hdf]; exact (hfq.grow hqA.xN hqA.locals).1)
      (by rw [hdf, hfq.1.length_eq]; exact length_lt_of_pairwise_pos hfq.2 hfpos) hrA hb2
    cases r with
    | Err _ =>
      cases Result.ok_injective hs6
      cases Result.ok_injective h
    | Ok val =>
      cases Result.ok_injective hs6
      have h' := Result.ok_injective h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      obtain ⟨x, hxlen, hlocC, -, hxC, -, hcellx, -, -, -, hgCl, GC, hqC, hrepC⟩ :=
        checked_local_ok hqB.inv hqB.outer hcl
      have hgC : ckC.gadgets = c.gadgets := by
        obtain ⟨_, hckA, -⟩ := checker_bind_scope hb1
        obtain ⟨_, hckB, -⟩ := checker_bind_scope hb2
        rw [hgCl, hckB, hckA]
      have hqABC := (hqA.trans hqB).trans hqC
      have hlocx : ckC.en.locals.val[x.val]? = some (mt3, none) := by rw [hlocC, hxlen]; simp
      have hxc : c.en.locals.val.length ≤ x.val := by
        obtain ⟨adB, hadB⟩ := hqB.locals
        rw [hxlen, hadB, hadA]
        simp
      have hlocAB : ckB.en.locals = c.en.locals := by
        obtain ⟨_, hckA, -⟩ := checker_bind_scope hb1
        obtain ⟨_, hckB, -⟩ := checker_bind_scope hb2
        rw [hckB, hckA]
      refine ⟨GC, [], (x, bindRaw false fqs (bindRaw false ihqs rmt)), [], hqABC,
        hgI.of_eq hgC hqABC.xN hqABC.xL, .inl hgC, .nil, by simp, .nil, ⟨mt3, none, hcellx, hlocx, hrB.mono hxC.cells⟩, by simp,
        ⟨ihs.val, by simpa using hih.grow hqABC.xN hqABC.locals⟩, by simp [recOpened],
        (fun q hq => ?_), (NewLocalsReplayed.of_same_locals hlocAB).trans hqC (.of_push hlocC hrepC)⟩
      simp only [recOpened, List.flatMap_nil, List.nil_append, List.mem_singleton] at hq
      rw [hq]
      exact hxc
  · -- a field and its shape
    obtain ⟨fq, fqR', rfl, hvf, hfR'⟩ : ∃ fq fqR', fqR = fq :: fqR' ∧ VarOK c.en.t.scope c.en.locals f fq ∧
        List.Forall₂ (VarOK c.en.t.scope c.en.locals) (sliceRest iter1.fst) fqR' := by
      rw [hfst] at hfR; cases hfR with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    obtain ⟨sh, shR', rfl, hvs, hsR'⟩ : ∃ sh shR', shR = sh :: shR' ∧ ShapeDen c.en.t.scope shape sh ∧
        List.Forall₂ (ShapeDen c.en.t.scope) (sliceRest iter1.snd) shR' := by
      rw [hsnd] at hsR; cases hsR with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenR
    simp only at hs6
    obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
    cases shape with
    | none =>
      cases sh with
      | some _ => exact hvs.elim
      | none =>
      cases Result.ok_injective hs7
      simp only [Aeneas.Std.uncurry_apply_pair] at hs6
      obtain ⟨opened1, hop1, hs6⟩ := bind_eq_ok hs6
      cases Result.ok_injective hs6
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hop1v := Layered.Nbe.vec_push hop1
      obtain ⟨G', w, zq, new, hq', hgR, hstR, hw, hrecs, hnew, hz, hzq, hhs, hord, hfr, hrep'⟩ :=
        ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h z recs ck' rfl G Δ hinv ho hne hgI mqs hmq pqs hps
          fqs hfq hfpos (oqs ++ [fq]) (by rw [hop1v]; exact forall₂_append' hoq (.cons hvf .nil)) fqR' hfR'
          shR' hsR' hlenR ihqs hih hihpos rmt hrmt
      exact ⟨G', w, zq, new, hq', hgR, hstR, .skip hw, hrecs, hnew, hz, hzq, hhs, hord, hfr, hrep'⟩
    | some p1 =>
      obtain ⟨shape1, nargs⟩ := p1
      cases sh with
      | none => exact hvs.elim
      | some sh =>
      obtain ⟨rsh, n0⟩ := sh
      obtain ⟨hrsh, hn0⟩ := hvs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs7
      obtain ⟨⟨rT, ckT⟩, htel, hs7⟩ := bind_eq_ok hs7
      simp only [Aeneas.Std.uncurry_apply_pair] at hs7
      obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
      cases rT with
      | Err _ =>
        cases Result.ok_injective hs8
        cases Result.ok_injective hs7
        cases Result.ok_injective hs6
        cases Result.ok_injective h
      | Ok val =>
      obtain ⟨values, family⟩ := val
      simp only [Aeneas.Std.uncurry_apply_pair] at hs8
      obtain ⟨i3, hi3, hs8⟩ := bind_eq_ok hs8
      obtain ⟨s9, hs9, hs8⟩ := bind_eq_ok hs8
      split at hs9
      · obtain ⟨e2, -, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs9
        cases Result.ok_injective hs8
        cases Result.ok_injective hs7
        cases Result.ok_injective hs6
        cases Result.ok_injective h
      rename_i hlenv
      obtain ⟨s10, hs10, hs9⟩ := bind_eq_ok hs9
      obtain ⟨hs10Drop, hle⟩ := vec_index_from hs10
      have hlenv' : values.val.length = opened.val.length + nargs.val := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenv
        have hactual : values.val.length = i3.val := congrArg UScalar.val hlenv
        rw [← Result.ok_injective hi3] at hactual
        exact hactual.trans (Leap.Refinement.Models.usize_wrapping_add_val_of_le _ _
          (hactual ▸ hle))
      unfold check.Checker.telescope at htel
      obtain ⟨G1, n, ws, xq, rbM, rbF, hq1, hgT, hstT, -, hn, hws, hvsv, hrun, hfresh, hpeel, hfp, -, hr1, hrep1⟩ :=
        rec_field_tele_loop_ok opened (opened.val.length - 0) c opened _ shape1 _ htel rfl values family ckT rfl
          G Δ hinv ho rsh hrsh oqs hoq 0 (Nat.zero_le _) (by simp [alloc.vec.Vec.new]) rfl
      have hlo : oqs.length = opened.val.length := hoq.length_eq.symm
      have hnn : n = opened.val.length := by
        by_contra hne'
        have hlt : n < opened.val.length := by omega
        have := hws hlt
        subst this
        rw [hvsv] at hlenv'
        simp at hlenv'
        omega
      subst hnn
      rw [List.take_of_length_le (le_refl _)] at hvsv
      rw [List.take_of_length_le (by omega)] at hfp hr1
      have hwsl : ws.length = nargs.val := by
        rw [hvsv] at hlenv'; simp at hlenv'; omega
      have hs10v : s10.val = ws := by
        rw [hs10Drop, hvsv]; simp [alloc.vec.Vec.len]
      obtain ⟨xs, hxs, hs9⟩ := bind_eq_ok hs9
      have hxsv : xs.val = ws := by
        have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s10 (fun _ _ => rfl)
        rw [hxs, WP.spec_ok] at hsp
        rw [← hs10v]; exact (congrArg Slice.val hsp).symm
      obtain ⟨⟨o1, ck1⟩, hia, hs9⟩ := bind_eq_ok hs9
      simp only [Aeneas.Std.uncurry_apply_pair] at hs9
      obtain ⟨r1, hr1o, hs9⟩ := bind_eq_ok hs9
      obtain ⟨s11, hs11, hs9⟩ := bind_eq_ok hs9
      cases o1 with
      | none =>
        cases Result.ok_injective hr1o
        simp only at hs11
        obtain ⟨e3, -, hs11⟩ := bind_eq_ok hs11
        cases Result.ok_injective hs11
        cases Result.ok_injective hs9
        cases Result.ok_injective hs8
        cases Result.ok_injective hs7
        cases Result.ok_injective hs6
        cases Result.ok_injective h
      | some v1 =>
      cases Result.ok_injective hr1o
      obtain ⟨idx1, is1⟩ := v1
      obtain ⟨hck1, ind, hind, hhead, hlenS, hpS, hisS, -⟩ :=
        ind_app_some hq1.outer.store.terms.store hr1 hia
      subst ck1
      simp only [Aeneas.Std.uncurry_apply_pair] at hs11
      obtain ⟨i5, hi5, hs11⟩ := bind_eq_ok hs11
      have hi5v := Layered.Nbe.slice_index_usize_eq hi5
      obtain ⟨⟨m, t⟩, hm, hs11⟩ := bind_eq_ok hs11
      simp only [Aeneas.Std.uncurry_apply_pair] at hs11
      obtain ⟨⟨fx, t1⟩, hfx, hs11⟩ := bind_eq_ok hs11
      simp only [Aeneas.Std.uncurry_apply_pair] at hs11
      obtain ⟨⟨it, t2⟩, hit, hs11⟩ := bind_eq_ok hs11
      simp only [Aeneas.Std.uncurry_apply_pair] at hs11
      obtain ⟨⟨it1, ck2⟩, hbd, hs11⟩ := bind_eq_ok hs11
      simp only [Aeneas.Std.uncurry_apply_pair] at hs11
      obtain ⟨⟨r2, ck3⟩, hcl, hs11⟩ := bind_eq_ok hs11
      simp only [Aeneas.Std.uncurry_apply_pair] at hs11
      cases r2 with
      | Err _ =>
        cases Result.ok_injective hs11
        cases Result.ok_injective hs9
        cases Result.ok_injective hs8
        cases Result.ok_injective hs7
        cases Result.ok_injective hs6
        cases Result.ok_injective h
      | Ok val2 =>
      obtain ⟨ihs1, hihs1, hs11⟩ := bind_eq_ok hs11
      obtain ⟨recursive1, hrec1, hs11⟩ := bind_eq_ok hs11
      cases Result.ok_injective hs11
      cases Result.ok_injective hs9
      cases Result.ok_injective hs8
      cases Result.ok_injective hs7
      simp only [Aeneas.Std.uncurry_apply_pair] at hs6
      obtain ⟨opened1, hop1, hs6⟩ := bind_eq_ok hs6
      cases Result.ok_injective hs6
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      -- the motive application, the field application and the hypothesis type
      have hmq1 := hmq.imp fun _ _ hv => hv.grow hq1.xN hq1.locals
      obtain ⟨mq, hmqi, hvm⟩ := List.Forall₂.getElem?_left hmq1 hi5v
      have hlocT : ckT.en.locals.val ≠ [] := by
        obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp [hne]
      obtain ⟨-, -, hcm, -, -⟩ := hvm
      obtain ⟨hqM, hrM⟩ := apps_post hq1.inv hq1.outer (fun _ => hlocT) (.free hcm)
        (by simpa [alloc.vec.Vec.deref] using hisS) hm
      obtain ⟨-, -, hcf, -, -⟩ := hvf.grow hq1.xN hq1.locals
      have hdxs : (alloc.vec.Vec.deref xs).val = ws := by simp [alloc.vec.Vec.deref, hxsv]
      obtain ⟨hqX, hrX⟩ := apps_post hqM.inv hqM.outer (fun _ => hlocT)
        ((RawTermDenotes.free hcf).mono hqM.xN.cells)
        (by rw [hdxs]; exact (varOK_args hrun.1).imp fun _ _ h => h.mono hqM.xN.cells) hfx
      obtain ⟨hqA, hrA⟩ := app_post hqX.inv hqX.outer (hrM.mono hqX.xN.cells) hrX hit
      have hxT := (hqM.trans hqX).trans hqA
      have hxqpos : ∀ q ∈ xq, 0 < q.1.val := by
        intro q hq
        have := hfresh q hq
        have : 0 < c.en.locals.val.length := List.length_pos_iff.mpr hne
        omega
      obtain ⟨hqB, hrB⟩ := checker_bind_post (ck := { ckT with en := { ckT.en with t := t2 } })
        hxT.inv hxT.outer hlocT
        (by rw [hdxs]; exact (hrun.grow hxT.xN hxT.locals).1)
        (by rw [hdxs, hrun.1.length_eq]; exact length_lt_of_pairwise_pos hrun.2 hxqpos) hrA hbd
      obtain ⟨x2, hx2len, hloc3, -, hx3, -, hcellx2, -, -, -, hg3, G3, hq3, hrep3⟩ :=
        checked_local_ok hqB.inv hqB.outer hcl
      have hg3eq : ck3.gadgets = ckT.gadgets := by
        obtain ⟨_, hck2, -⟩ := checker_bind_scope hbd
        rw [hg3, hck2]
      have hT3 := (hxT.trans hqB).trans hq3
      have h03 := hq1.trans hT3
      have hloc3' : ck3.en.locals.val ≠ [] := by rw [hloc3]; simp
      have hlocx2 : ck3.en.locals.val[x2.val]? = some (it1, none) := by rw [hloc3, hx2len]; simp
      have hvx2 : VarOK ck3.en.t.scope ck3.en.locals val2 (x2, bindRaw false xq
          (.app (((RawTerm.spine (rbF.substBlock ((oqs ++ xq).map fun q => RawTerm.free q.1) 0)).2.drop
            params.val.length).foldl .app (.free mq.1))
            ((xq.map fun q => RawTerm.free q.1).foldl .app (.free fq.1)))) :=
        ⟨it1, none, hcellx2, hlocx2, by simpa using hrB.mono hx3.cells⟩
      have hihv := Layered.Nbe.vec_push hihs1
      have hrecv := Layered.Nbe.vec_push hrec1
      have hop1v := Layered.Nbe.vec_push hop1
      have h02 := (hq1.trans hxT).trans hqB
      have hih3 := (hih.grow h03.xN h03.locals).push hvx2 (fun p hp => by
        obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right (hih.grow h02.xN h02.locals).1 _ hp
        have := hv.lt_len
        change p.1.val < x2.val
        rw [hx2len]
        exact this)
      rw [← hihv] at hih3
      have hx2pos : 0 < x2.val := by
        rw [hx2len]
        obtain ⟨ad, had⟩ := h02.locals
        rw [had]
        have : 0 < c.en.locals.val.length := List.length_pos_iff.mpr hne
        simp only [List.length_append]
        omega
      obtain ⟨G', w, zq, new, hq', hgR, hstR, hw, hrecs, hnew, hz, hzq, hhs, hord, hfr, hrep'⟩ :=
        ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h z recs ck' rfl G3 Δ hq3.inv hq3.outer
          hloc3' ((hgT hgI).of_eq hg3eq hT3.xN hT3.xL) mqs (hmq.imp fun _ _ hv => hv.grow h03.xN h03.locals) pqs (hps.imp fun _ _ hv => hv.grow h03.xN h03.locals) fqs (hfq.grow h03.xN h03.locals) hfpos
          (oqs ++ [fq]) (by
            rw [hop1v]
            exact forall₂_append' (hoq.imp fun _ _ hv => hv.grow h03.xN h03.locals)
              (.cons (hvf.grow h03.xN h03.locals) .nil))
          fqR' (hfR'.imp fun _ _ hv => hv.grow h03.xN h03.locals) shR' (hsR'.imp fun _ _ hv => hv.mono h03.xN) hlenR
          _ hih3 (fun q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact hihpos q hq
            · simp at hq; rw [hq]; exact hx2pos) rmt (hrmt.mono h03.xN.cells)
      have hT' := hT3.trans hq'
      have hlocTB : ck2.en.locals = ckT.en.locals := by
        obtain ⟨_, hck2, -⟩ := checker_bind_scope hbd
        rw [hck2]
      have hrep03 : NewLocalsReplayed c.en ck3.en G3 Δ :=
        ((hrep1.trans (hxT.trans hqB) (.of_same_locals hlocTB)).trans hq3 (.of_push hloc3 hrep3))
      have hst03 : GadgetsStep c ck3 :=
        hstT.trans (.inl hg3eq) hq1.outer.store.terms.store hq3.outer.store.terms.store hT3.xN hT3.xL hT3.env hT3.context
      refine ⟨G', ((fq, idx1.val, _, xq), (x2, _)) :: w, zq, (f, idx1, is1, xs) :: new, h03.trans hq',
        hgR, hst03.trans hstR hq3.outer.store.terms.store hq'.outer.store.terms.store hq'.xN hq'.xL hq'.env hq'.context,
        .recur ⟨rfl, rbM, rbF, ind, mq, by simpa [hlo] using hpeel,
          hfp.gadgets_mono fun _ hg => hstR.keep (by rw [hg3eq]; exact hg), by rw [← hrun.1.length_eq, hwsl, hn0],
          hind, hmqi, hhead, hlenS, forall₂_rtd_functional hpS
            (varOK_args (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)), rfl, rfl⟩ hw, by rw [hrecs, hrecv]; simp,
        .cons ⟨(hvf.grow h03.xN h03.locals).grow hq'.xN hq'.locals, rfl, hisS.imp fun _ _ h => h.mono hT'.xN.cells,
          by rw [hxsv]; exact hrun.grow hT'.xN hT'.locals⟩ hnew, hz,
        by rw [hzq]; simp only [List.map_cons, List.append_assoc, List.singleton_append, bindRaw],
        by rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]; exact hhs, ?_, ?_,
        hrep03.trans hq' hrep'⟩
      · have hxq_lt : ∀ q ∈ xq, q.1.val < x2.val := by
          intro q hq
          obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hrun.1 _ hq
          have h1 := hv.lt_len
          obtain ⟨ad, had⟩ := (hxT.trans hqB).locals
          have : ckT.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [had]; simp
          rw [hx2len]
          omega
        have hrest_gt : ∀ q ∈ recOpened w ++ [zq], x2.val < q.1.val := by
          intro q hq
          have := hfr q hq
          rw [hloc3] at this
          simp only [List.length_append, List.length_singleton] at this
          rw [hx2len]
          omega
        rw [recOpened_cons]
        dsimp only
        rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨hrun.2, ⟨fun b hb => hrest_gt b hb, hord⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hxq_lt a ha
        · exact lt_trans (hxq_lt a ha) (hrest_gt b hb)
      · rw [recOpened_cons]
        dsimp only
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hfresh q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · change c.en.locals.val.length ≤ x2.val
          rw [hx2len]
          obtain ⟨ad, had⟩ := h02.locals
          rw [had]
          simp
        · have := hfr q hq
          obtain ⟨ad, had⟩ := h03.locals
          have : c.en.locals.val.length ≤ ck3.en.locals.val.length := by rw [had]; simp
          omega

/-- `minor_premise`'s loop stops early only with an error. -/
theorem minor_premise_loop_err (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 out,
      inductive.minor_premise_loop inds params levels motives c c1 fields ret idx is cf cv cv1 mt mt1 ihs
        recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 = Result.ok out →
      ∀ r ck', out = .inl (r, ck') → ∃ err, r = .Err err := by
  partial_induct inductive.minor_premise_loop
  intro loop ih c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 sq6 sq7 e1 c3
    out h0 r ck' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  simp only [Aeneas.Std.uncurry_apply_pair] at hA
  obtain ⟨s6, hs6, hB⟩ := bind_eq_ok hA
  cases s6 with
  | inl r0 =>
    cases Result.ok_injective hB
    cases hout
    unwind hs6
    all_goals cases Result.ok_injective hs6
    all_goals exact ⟨_, rfl⟩
  | inr s7 =>
    cases s7 with
    | inl t => exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB r ck' hout
    | inr p =>
      cases Result.ok_injective hB
      cases hout

/-- `inductive.rs:minor_premise`: the constructor's fields are opened after its parameters, its return
type is the block type `inds[idx]` at the levels, and the minor premise is a fresh checked local whose
type binds the fields, then the induction hypotheses of `MinorWalk`, over the motive `motives[idx]` at
the return indices applied to the constructor at the parameters and fields. -/
theorem minor_premise_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {c : inductive.Ctor}
    {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {z : U32} {fields : alloc.vec.Vec U32} {recs : alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    (h : inductive.minor_premise ck c shapes inds params levels motives = Result.ok (.Ok (z, fields, recs), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hne : ck.en.locals.val ≠ [])
    {rc : RawTerm} (hrc : RawTermDenotes (termCell ck.en.t.scope) c.d.ty rc)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs)
    {mqs : List (U32 × RawTerm)} (hmq : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) motives.val mqs)
    {shR : List (Option (RawTerm × Nat))} (hsh : List.Forall₂ (ShapeDen ck.en.t.scope) shapes.val shR)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G' rbP fqs rbF w zq, ∃ (idx : Nat) (ind : inductive.Ind) (mq : U32 × RawTerm), QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      PeelRaw rc params.val.length rbP ∧
      (∃ h, RawTermDenotes (termCell ck'.en.t.scope) h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) ∧
      OpenedRun ck'.en.t.scope ck'.en.locals fields.val fqs ∧
      (∀ q ∈ fqs, ck.en.locals.val.length ≤ q.1.val) ∧
      FieldPeel ck'.gadgets (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) ([] : List _) fqs rbF ∧
      inds.val[idx]? = some ind ∧ mqs[idx]? = some mq ∧
      (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).1 = .const ind.d.name levels.val ∧
      (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.length =
        params.val.length + ind.indices.val ∧
      (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.take params.val.length =
        pqs.map (fun q => RawTerm.free q.1) ∧
      MinorWalk ck'.gadgets params.val.length inds.val levels.val pqs mqs pqs fqs shR w ∧
      List.Forall₂ (RecEntry ck'.en.t.scope ck'.en.locals) recs.val (w.map Prod.fst) ∧
      VarOK ck'.en.t.scope ck'.en.locals z zq ∧
      zq.2 = bindRaw false fqs (bindRaw false (w.map Prod.snd)
        (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop
            params.val.length).foldl .app (.free mq.1))
          ((fqs.map fun q => RawTerm.free q.1).foldl .app
            ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const c.d.name levels.val))))) ∧
      (∃ hs, OpenedRun ck'.en.t.scope ck'.en.locals hs (w.map Prod.snd)) ∧
      (∃ hr, RawTermDenotes (termCell ck'.en.t.scope) hr (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)) ∧
      (∃ hb, RawTermDenotes (termCell ck'.en.t.scope) hb
        (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop
            params.val.length).foldl .app (.free mq.1))
          ((fqs.map fun q => RawTerm.free q.1).foldl .app
            ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const c.d.name levels.val))))) ∧
      (minorOpened fqs w zq).Pairwise (fun a b => a.1.val < b.1.val) ∧
      (∀ q ∈ minorOpened fqs w zq, ck.en.locals.val.length ≤ q.1.val) ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  unfold inductive.minor_premise at h
  obtain ⟨⟨r, ck1⟩, hcf, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
  obtain ⟨fields0, ret⟩ := val
  change (if Slice.len shapes != alloc.vec.Vec.len fields0 then _ else _) = _ at h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  rename_i hlen
  obtain ⟨⟨o, ck2⟩, hia, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective hr1
    simp only at h
    obtain ⟨e1, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | some v =>
  cases Result.ok_injective hr1
  obtain ⟨idx, is⟩ := v
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨cf, t⟩, hcfn, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨cv, t1⟩, hcv, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨cv1, t2⟩, hcv1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨⟨mt, t3⟩, hmt, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨mt1, t4⟩, hmt1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨opened, hop, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi3
  cases Result.ok_injective hi3
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  cases s3 with
  | inl p =>
    cases Result.ok_injective h
    obtain ⟨err, herr⟩ := minor_premise_loop_err inds params levels motives _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ hs3 _ _ rfl
    cases herr
  | inr t5 =>
  obtain ⟨i4, v, ck3⟩ := t5
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
  obtain ⟨⟨hz, hf, hv⟩, hck⟩ := h'
  subst i4 fields0 v ck3
  -- the fields and the return type
  obtain ⟨G1, rbP, fqs, rbF, hq1, hg1I, hst1, hpeel, ⟨hP, hhP⟩, hrun, -, hfresh, hfp, -, hret, hrep1⟩ := ctor_fields_ok hcf hinv ho hrc hps
  obtain ⟨hck2, ind, hind, hhead, hlenS, hpS, hisS, -⟩ := ind_app_some hq1.outer.store.terms.store hret hia
  subst ck2
  have hloc1 : ck1.en.locals.val ≠ [] := by obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp [hne]
  obtain ⟨hqC, hrC⟩ := constant_post hq1.inv hq1.outer hcfn
  have hps1 := hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals
  obtain ⟨hqP, hrP⟩ := apps_post hqC.inv hqC.outer (fun _ => hloc1) hrC
    ((varOK_args hps1).imp fun _ _ h => h.mono hqC.xN.cells) hcv
  have hdf : (alloc.vec.Vec.deref fields).val = fields.val := by simp [alloc.vec.Vec.deref]
  have hxCP := hqC.trans hqP
  obtain ⟨hqF, hrF⟩ := apps_post hqP.inv hqP.outer (fun _ => hloc1)
    hrP (by rw [hdf]; exact (varOK_args hrun.1).imp fun _ _ h => h.mono hxCP.xN.cells) hcv1
  have hi2v := Layered.Nbe.slice_index_usize_eq hi2
  obtain ⟨mq, hmqi, hvm⟩ := List.Forall₂.getElem?_left (hmq.imp fun _ _ hv => hv.grow hq1.xN hq1.locals) hi2v
  obtain ⟨-, -, hcm, -, -⟩ := hvm
  have hxCF := hxCP.trans hqF
  obtain ⟨hqM, hrM⟩ := apps_post hqF.inv hqF.outer (fun _ => hloc1)
    ((RawTermDenotes.free hcm).mono hxCF.xN.cells)
    (by simpa [alloc.vec.Vec.deref] using hisS.imp fun _ _ h => h.mono hxCF.xN.cells) hmt
  obtain ⟨hqA, hrA⟩ := app_post hqM.inv hqM.outer hrM (hrF.mono hqM.xN.cells) hmt1
  have hx1 := ((hxCF.trans hqM).trans hqA)
  have h04 := hq1.trans hx1
  have hopv : opened.val = params.val := by
    have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 params (fun _ _ => rfl)
    rw [hop, WP.spec_ok] at hsp
    exact (congrArg Slice.val hsp).symm
  have hfpos : ∀ q ∈ fqs, 0 < q.1.val := by
    intro q hq
    have := hfresh q hq
    have : 0 < ck.en.locals.val.length := List.length_pos_iff.mpr hne
    omega
  have hlenv : shapes.val.length = fields.val.length := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
    have := congrArg UScalar.val hlen
    simpa [alloc.vec.Vec.len, Slice.len] using this
  obtain ⟨G', w, zq, new, hq', hgR, hstR, hw, hrecs, hnew, hz, hzq, hhs, hord, hfr, hrep'⟩ :=
    minor_premise_loop_ok inds params levels motives _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs3
      z recs ck' rfl G1 Δ hx1.inv hx1.outer hloc1
      ((hg1I hgI).mono hx1.xN hx1.xL) mqs
      (hmq.imp fun _ _ hv => hv.grow h04.xN h04.locals) pqs (hps.imp fun _ _ hv => hv.grow h04.xN h04.locals) fqs (hrun.grow hx1.xN hx1.locals) hfpos pqs
      (by rw [hopv]; exact hps.imp fun _ _ hv => hv.grow h04.xN h04.locals) fqs
      (by simpa [sliceRest, alloc.vec.Vec.deref] using (hrun.grow hx1.xN hx1.locals).1) shR
      (by simpa [sliceRest] using hsh.imp fun _ _ hv => hv.mono h04.xN)
      (by rw [← hrun.1.length_eq, ← hsh.length_eq, hlenv]) ([] : List _) ⟨by simp [alloc.vec.Vec.new], .nil⟩
      (fun _ hq => by cases hq) _ hrA
  have hT := hx1.trans hq'
  have hfr1 : ∀ q ∈ recOpened w ++ [zq], ck1.en.locals.val.length ≤ q.1.val := hfr
  have hlt1 : ∀ q ∈ fqs, q.1.val < ck1.en.locals.val.length := fun q hq => by
    obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hrun.1 _ hq
    exact hv.lt_len
  have hl01 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by
    obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp
  refine ⟨G', rbP, fqs, rbF, w, zq, idx.val, ind, mq, h04.trans hq', hgR,
    hst1.trans (show GadgetsStep ck1 ck' from hstR) hq1.outer.store.terms.store hq'.outer.store.terms.store hT.xN hT.xL hT.env hT.context,
    hpeel, ⟨hP, hhP.mono hT.xN.cells⟩, hrun.grow hT.xN hT.locals, hfresh, hfp.gadgets_mono fun _ hg => hstR.keep hg, hind, hmqi, hhead, hlenS, forall₂_rtd_functional hpS (varOK_args hps1), hw, ?_, hz,
    by rw [hzq]; simp, by simpa using hhs, ⟨_, hret.mono hT.xN.cells⟩, ⟨_, hrA.mono hq'.xN.cells⟩, ?_, ?_,
    (hrep1.trans hx1 (.of_same_locals rfl)).trans hq' hrep'⟩
  · rw [hrecs]
    simpa [alloc.vec.Vec.new] using hnew
  · rw [minorOpened, List.append_assoc, List.pairwise_append]
    exact ⟨hrun.2, hord, fun a ha b hb => lt_of_lt_of_le (hlt1 a ha) (hfr1 b hb)⟩
  · rw [minorOpened, List.append_assoc]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hfresh q hq
    · exact le_trans hl01 (hfr1 q hq)

/-- What `minor_premise_ok` certifies about a constructor `cr.1` with type reading `cr.2.1` and shape
readings `cr.2.2`, its minor premise `minor` and its arguments `args`, read in the arena `nodes` and the
locals `locals`; its fields are locals at or after `n0`. -/
def MinorCert (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (gs : Option inductive.Gadgets) (n0 np : Nat)
    (inds : List inductive.Ind) (levels : List U32) (pqs mqs : List (U32 × RawTerm))
    (cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))) (minor : U32)
    (args : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
    (op : List (U32 × RawTerm)) : Prop :=
  ∃ rbP fqs rbF w zq, ∃ (idx : Nat) (ind : inductive.Ind) (mq : U32 × RawTerm),
    PeelRaw cr.2.1 np rbP ∧ (∃ h, RawTermDenotes (termCell nodes) h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) ∧
    OpenedRun nodes locals args.1.val fqs ∧ (∀ q ∈ fqs, n0 ≤ q.1.val) ∧
    FieldPeel gs (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) ([] : List _) fqs rbF ∧
    inds[idx]? = some ind ∧ mqs[idx]? = some mq ∧
    (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).1 = .const ind.d.name levels ∧
    (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.length = np + ind.indices.val ∧
    (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.take np =
      pqs.map (fun q => RawTerm.free q.1) ∧
    MinorWalk gs np inds levels pqs mqs pqs fqs cr.2.2 w ∧
    List.Forall₂ (RecEntry nodes locals) args.2.val (w.map Prod.fst) ∧
    VarOK nodes locals minor zq ∧
    zq.2 = bindRaw false fqs (bindRaw false (w.map Prod.snd)
      (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop np).foldl .app
          (.free mq.1))
        ((fqs.map fun q => RawTerm.free q.1).foldl .app
          ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const cr.1.d.name levels))))) ∧
    (∃ hs, OpenedRun nodes locals hs (w.map Prod.snd)) ∧
    (∃ hr, RawTermDenotes (termCell nodes) hr (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)) ∧
    (∃ hb, RawTermDenotes (termCell nodes) hb
      (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop np).foldl .app
          (.free mq.1))
        ((fqs.map fun q => RawTerm.free q.1).foldl .app
          ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const cr.1.d.name levels))))) ∧
    (minorOpened fqs w zq).Pairwise (fun a b => a.1.val < b.1.val) ∧ (∀ q ∈ minorOpened fqs w zq, n0 ≤ q.1.val) ∧
    op = minorOpened fqs w zq

theorem MinorCert.mono {a b : scope_backend.Storage} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {gs gs' : Option inductive.Gadgets} {n0 n0' np : Nat} {inds : List inductive.Ind} {levels : List U32} {pqs mqs : List (U32 × RawTerm)}
    {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))} {minor : U32}
    {args : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {op : List (U32 × RawTerm)}
    (h : MinorCert a locals gs n0 np inds levels pqs mqs cr minor args op) (hx : TermArenasExtend a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) (hn : n0' ≤ n0) (hgs : ∀ g, gs = some g → gs' = some g) :
    MinorCert b locals' gs' n0' np inds levels pqs mqs cr minor args op := by
  obtain ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, h1, ⟨hP, hhP⟩, h2, h3, h4, h5, h6, h7, h8, h8', h9, h10, h11, h12, ⟨hs, hhs⟩, ⟨hr, hhr⟩, ⟨hb, hhb⟩, h13, h14, h15⟩ := h
  exact ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, h1, ⟨hP, hhP.mono hx.cells⟩, h2.grow hx hl, fun q hq => le_trans hn (h3 q hq), h4.gadgets_mono hgs,
    h5, h6, h7, h8, h8', MinorWalk.gadgets_mono hgs h9, h10.imp fun _ _ he => he.grow hx hl, h11.grow hx hl, h12, ⟨hs, hhs.grow hx hl⟩, ⟨hr, hhr.mono hx.cells⟩, ⟨hb, hhb.mono hx.cells⟩, h13, fun q hq => le_trans hn (h14 q hq), h15⟩

theorem minorOpened_le_last {fqs : List (U32 × RawTerm)} {w : List (RecRaw × (U32 × RawTerm))} {zq : U32 × RawTerm}
    (h : (minorOpened fqs w zq).Pairwise (fun a b => a.1.val < b.1.val)) :
    ∀ q ∈ minorOpened fqs w zq, q.1.val ≤ zq.1.val := by
  intro q hq
  unfold minorOpened at h hq
  rw [List.pairwise_append] at h
  rcases List.mem_append.mp hq with hq | hq
  · exact le_of_lt (h.2.2 q hq zq (by simp))
  · simp at hq; rw [hq]

/-- A constructor with its shapes, and its type and shape readings. -/
def CtorRaw (nodes : scope_backend.Storage) (x : inductive.Ctor × alloc.vec.Vec (Option (U32 × Usize)))
    (cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))) : Prop :=
  cr.1 = x.1 ∧ RawTermDenotes (termCell nodes) x.1.d.ty cr.2.1 ∧ List.Forall₂ (ShapeDen nodes) x.2.val cr.2.2

theorem CtorRaw.mono {a b : scope_backend.Storage} {x : inductive.Ctor × alloc.vec.Vec (Option (U32 × Usize))}
    {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))} (h : CtorRaw a x cr) (hx : TermArenasExtend a b) :
    CtorRaw b x cr := by
  exact ⟨h.1, h.2.1.mono hx.cells, h.2.2.imp (fun _ _ hs => hs.mono hx)⟩

/-- `inductive.rs:minor_premises`' loop over the constructors and their shapes: each constructor's
minor premise and arguments satisfy `MinorCert`. -/
theorem minor_premises_loop_ok (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ iter ck minors ctor_args out,
      inductive.minor_premises_loop inds params levels motives iter ck minors ctor_args = Result.ok out →
      ∀ ms cas ck', out = (.Ok (ms, cas), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → ck.en.locals.val ≠ [] → GadgetsInv ck.en.t rows ck.gadgets →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs →
      ∀ mqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) motives.val mqs →
      ∀ crs, List.Forall₂ (CtorRaw ck.en.t.scope) ((sliceRest iter.fst).zip (sliceRest iter.snd)) crs →
        (sliceRest iter.fst).length = (sliceRest iter.snd).length →
      ∃ G' newM newA, QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
        ms.val = minors.val ++ newM ∧ cas.val = ctor_args.val ++ newA ∧ newM.length = newA.length ∧
        ∃ opens : List (List (U32 × RawTerm)), opens.length = newM.length ∧
        List.Forall₂ (fun cr x => MinorCert ck'.en.t.scope ck'.en.locals ck'.gadgets ck.en.locals.val.length
          params.val.length inds.val levels.val pqs mqs cr x.1 x.2.1 x.2.2) crs (newM.zip (newA.zip opens)) ∧
        opens.flatten.Pairwise (fun a b => a.1.val < b.1.val) ∧ (∀ q ∈ opens.flatten, ck.en.locals.val.length ≤ q.1.val) ∧
        (∃ Mq, List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) newM Mq ∧
          Mq.Pairwise (fun a b => a.1.val < b.1.val) ∧ ∀ q ∈ Mq, ck.en.locals.val.length ≤ q.1.val) ∧
        NewLocalsReplayed ck.en ck'.en G' Δ := by
  partial_induct inductive.minor_premises_loop
  intro loop ih iter ck minors ctor_args out h ms cas ck' hout G Δ hinv ho hne hgI pqs hps mqs hmq crs hcr hlen
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨c, sv, rfl, hfst, hsnd⟩
  · simp only at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz] at hcr
    cases hcr
    exact ⟨G, [], [], QuotePost.refl hinv ho, hgI, .inl rfl, by simp, by simp, rfl, [], rfl, .nil, .nil, (fun _ hq => by cases hq),
      ⟨[], .nil, .nil, fun _ hq => by cases hq⟩, .of_same_locals rfl⟩
  · rw [hfst, hsnd, List.zip_cons_cons] at hcr
    obtain ⟨cr, crs', rfl, hc, hcr'⟩ : ∃ cr crs', crs = cr :: crs' ∧ CtorRaw ck.en.t.scope (c, sv) cr ∧
        List.Forall₂ (CtorRaw ck.en.t.scope) ((sliceRest iter1.fst).zip (sliceRest iter1.snd)) crs' := by
      cases hcr with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    obtain ⟨c', rc, shR⟩ := cr
    obtain ⟨hc1, hrc, hsh⟩ := hc
    simp only at hc1 hrc hsh
    subst hc1
    rw [hfst, hsnd] at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only at h
    obtain ⟨⟨r, ck1⟩, hmp, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
    obtain ⟨minor, fields, recursive⟩ := val
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨minors1, hm1v, h⟩ := bind_eq_ok h
    obtain ⟨args1, ha1v, h⟩ := bind_eq_ok h
    obtain ⟨G1, rbP, fqs, rbF, w, zq, idx, ind, mq, hq1, hgI1, hst1, hpeel, hhP, hrun, hfresh, hfp, hind, hmqi, hhead, hlenS, htk,
      hw, hrecs, hz, hzq, hhs, hhr, hhb, hord, hfr, hrep1⟩ := minor_premise_ok hmp hinv ho hne hrc hps hmq (by simpa [alloc.vec.Vec.deref] using hsh) hgI
    have hne1 : ck1.en.locals.val ≠ [] := by obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp [hne]
    obtain ⟨G', newM, newA, hq', hgR, hstR, hms, has, hlMA, opens, hlo, hcerts, hopw, hopf, ⟨Mq, hMq, hMqo, hMqf⟩, hrep'⟩ :=
      ih iter1 ck1 minors1 args1 _ h ms cas ck' rfl G1 Δ hq1.inv hq1.outer hne1 hgI1 pqs
        (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals) mqs (hmq.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)
        crs' (hcr'.imp fun _ _ hc => hc.mono hq1.xN) hlen
    have hl01 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by
      obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp
    have hzlt : zq.1.val < ck1.en.locals.val.length := hz.lt_len
    refine ⟨G', minor :: newM, (fields, recursive) :: newA, hq1.trans hq', hgR,
      hst1.trans hstR hq1.outer.store.terms.store hq'.outer.store.terms.store hq'.xN hq'.xL hq'.env hq'.context,
      by rw [hms, Layered.Nbe.vec_push hm1v]; simp, by rw [has, Layered.Nbe.vec_push ha1v]; simp,
      by simp [hlMA], minorOpened fqs w zq :: opens, by simp [hlo],
      .cons ?_ (hcerts.imp fun _ _ hc => hc.mono (TermArenasExtend.refl _) ⟨[], by simp⟩ hl01 fun _ h => h), ?_, ?_,
      ⟨zq :: Mq, .cons (hz.grow hq'.xN hq'.locals) hMq, List.Pairwise.cons (fun q hq => ?_) hMqo, fun q hq => ?_⟩,
      hrep1.trans hq' hrep'⟩
    · exact MinorCert.mono ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, hpeel, hhP, hrun, hfresh, hfp, hind, hmqi, hhead, hlenS,
        htk, hw, hrecs, hz, hzq, hhs, hhr, hhb, hord, hfr, rfl⟩ hq'.xN hq'.locals (le_refl _) fun _ h => hstR.keep h
    · rw [List.flatten_cons, List.pairwise_append]
      refine ⟨hord, hopw, fun a ha b hb => ?_⟩
      have h1 := minorOpened_le_last hord a ha
      have h2 := hopf b hb
      omega
    · intro q hq
      rw [List.flatten_cons] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hfr q hq
      · exact le_trans hl01 (hopf q hq)
    · have := hz.lt_len
      have := hMqf q hq
      omega
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hfr _ (by simp [minorOpened])
      · exact le_trans hl01 (hMqf q hq)

/-- `inductive.rs:minor_premises`: every constructor's minor premise and arguments satisfy `MinorCert`. -/
theorem minor_premises_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} {ms : alloc.vec.Vec U32}
    {cas : alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    (h : inductive.minor_premises ck ctors shapes inds params levels motives = Result.ok (.Ok (ms, cas), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hne : ck.en.locals.val ≠ [])
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs)
    {mqs : List (U32 × RawTerm)} (hmq : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) motives.val mqs)
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length) (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      ms.val.length = cas.val.length ∧
      ∃ opens : List (List (U32 × RawTerm)), opens.length = ms.val.length ∧
      List.Forall₂ (fun cr x => MinorCert ck'.en.t.scope ck'.en.locals ck'.gadgets ck.en.locals.val.length
        params.val.length inds.val levels.val pqs mqs cr x.1 x.2.1 x.2.2) crs (ms.val.zip (cas.val.zip opens)) ∧
      opens.flatten.Pairwise (fun a b => a.1.val < b.1.val) ∧ (∀ q ∈ opens.flatten, ck.en.locals.val.length ≤ q.1.val) ∧
      (∃ Mq, List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) ms.val Mq ∧
        Mq.Pairwise (fun a b => a.1.val < b.1.val) ∧ ∀ q ∈ Mq, ck.en.locals.val.length ≤ q.1.val) ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  unfold inductive.minor_premises at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨G', newM, newA, hq, hgR, hstR, hms, has, hl, opens, hlo, hc, hopw, hopf, ⟨Mq, hMq, hMqo, hMqf⟩, hrep⟩ :=
    minor_premises_loop_ok inds params levels motives _ _ _ _ _ h ms cas ck' rfl G Δ hinv ho hne hgI pqs hps
      mqs hmq crs (by simpa [sliceRest] using hcr) (by simpa [sliceRest] using hlen)
  simp [alloc.vec.Vec.new] at hms has
  exact ⟨G', hq, hgR, hstR, by rw [hms, has, hl], opens, by rw [hms, hlo], by rw [hms, has]; exact hc, hopw, hopf,
    ⟨Mq, by rw [hms]; exact hMq, hMqo, hMqf⟩, hrep⟩

end Layered.Check
