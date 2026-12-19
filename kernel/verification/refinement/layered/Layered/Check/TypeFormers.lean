import Layered.Check.NameScoping
import Layered.Check.LitScoping
import Layered.Check.Positive
import SessionTheory.ListLemmas

/-!
# Type Formers of an Inductive Block (`inductive.rs`: `check_type_formers`)

`check_type_formers` infers each type former's type, reduces it and walks its telescope
(`type_former_telescope`): the first family binds the block's parameters as fresh checked locals, the
others reuse them, and indices bind fresh locals. The walk's end reduces to a sort (`ensure_sort`)
whose level all families share. Every step moves the engine invariant forward in the world of the
checker's engine (`QuotePost`), and the certificates (`TeleSteps`, `FormerCert`) hold in the final
world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-- Handles of checker locals in the order they were opened: `Free` nodes of recorded locals whose
indices strictly increase. -/
def OpenedRun (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (vs : List U32) (qs : List (U32 × RawTerm)) : Prop :=
  List.Forall₂ (VarOK nodes locals) vs qs ∧ qs.Pairwise (fun a b => a.1.val < b.1.val)

theorem VarOK.lt_len {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK nodes locals v q) : q.1.val < locals.val.length := by
  obtain ⟨_, _, _, hl, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp hl).1

theorem VarOK.grow {a b : scope_backend.Storage} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK a locals v q) (hx : TermArenasExtend a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : VarOK b locals' v q := by
  obtain ⟨added, hl⟩ := hl
  have hlt := h.lt_len
  obtain ⟨ty, val, hc, hloc, hr⟩ := h
  exact ⟨ty, val, hx.cells _ _ hc, by rw [hl, List.getElem?_append_left hlt]; exact hloc, hr.mono hx.cells⟩

theorem VarOK.functional {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q q' : U32 × RawTerm} (h1 : VarOK nodes locals v q) (h2 : VarOK nodes locals v q') : q = q' := by
  obtain ⟨ty, val, hc, hl, hr⟩ := h1
  obtain ⟨ty', val', hc', hl', hr'⟩ := h2
  have h1' : q.1 = q'.1 := by rw [hc] at hc'; simpa using hc'
  rw [h1', hl'] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  exact Prod.ext h1' (RawTermDenotes.functional hr hr')

theorem forall₂_varOK_functional {N : scope_backend.Storage} {L : alloc.vec.Vec (U32 × Option U32)} :
    ∀ {vs : List U32} {q1 q2 : List (U32 × RawTerm)}, List.Forall₂ (VarOK N L) vs q1 →
      List.Forall₂ (VarOK N L) vs q2 → q1 = q2
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [VarOK.functional h1 h2, forall₂_varOK_functional t1 t2]

theorem forall₂_take' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} (n : Nat), List.Forall₂ R l1 l2 → List.Forall₂ R (l1.take n) (l2.take n)
  | _, _, 0, _ => by simp
  | _, _, _ + 1, .nil => by simp
  | _, _, n + 1, .cons h t => by simp only [List.take_succ_cons]; exact .cons h (forall₂_take' n t)

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l1 m1 : List α} {l2 m2 : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R m1 m2) : List.Forall₂ R (l1 ++ m1) (l2 ++ m2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem OpenedRun.grow {a b : scope_backend.Storage} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : OpenedRun a locals vs qs) (hx : TermArenasExtend a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : OpenedRun b locals' vs qs :=
  ⟨h.1.imp (fun _ _ hv => hv.grow hx hl), h.2⟩

/-- The parameters `hs` still to be bound, in order: each is a local whose type and value mention only
the allowed locals and earlier parameters below its own index. -/
def ParamsAhead (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    : (Nat → Prop) → List U32 → Prop
  | _, [] => True
  | F, h :: hs => ∃ q, VarOK nodes locals h q ∧
      (∀ ty val, locals.val[q.1.val]? = some (ty, val) →
        RawScoped nodes ty (fun i => F i ∧ i < q.1.val) ∧
        ∀ e, val = some e → RawScoped nodes e (fun i => F i ∧ i < q.1.val)) ∧
      ParamsAhead nodes locals (fun i => F i ∨ i = q.1.val) hs

/-- A lookup in a list keeps its result in an extension of the list. -/
theorem getElem?_append_of_some {α : Type} {L added : List α} {k : Nat} {x : α} (h : L[k]? = some x) :
    (L ++ added)[k]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

/-- The locals of the handles `qs` carry no value. -/
def ValueFree (locals : alloc.vec.Vec (U32 × Option U32)) (qs : List (U32 × RawTerm)) : Prop :=
  ∀ q ∈ qs, ∀ ty val, locals.val[q.1.val]? = some (ty, val) → val = none

theorem ValueFree.grow {L L' : alloc.vec.Vec (U32 × Option U32)} {qs : List (U32 × RawTerm)}
    (h : ValueFree L qs) (hl : ∃ added, L'.val = L.val ++ added) (hlt : ∀ q ∈ qs, q.1.val < L.val.length) :
    ValueFree L' qs := fun q hq ty val hk => by
  obtain ⟨added, hadd⟩ := hl
  rw [hadd, List.getElem?_append_left (hlt q hq)] at hk
  exact h q hq ty val hk

/-- The locals bound by a telescope's binders carry no value when the handles' locals do. -/
theorem binders_valueFree {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {xs : List (U32 × U32)} {qs : List (U32 × RawTerm)}
    (hqs : List.Forall₂ (VarOK nodes locals) (xs.map (·.1)) qs) (hv : ValueFree locals qs) :
    ∀ k (hk : k < xs.length) xi, termCell nodes (xs[k]'hk).1.val = some (.Free xi) →
      ∀ ty val, locals.val[xi.val]? = some (ty, val) → val = none := by
  intro k hk xi hc ty val hl
  have hlen : (xs.map (·.1)).length = qs.length := hqs.length_eq
  have hkq : k < qs.length := by rw [← hlen]; simpa using hk
  obtain ⟨_, _, hc', -, -⟩ := hqs.get (i := k) (by simpa using hk) hkq
  simp only [List.get_eq_getElem, List.getElem_map] at hc'
  rw [hc] at hc'
  cases hc'
  exact hv _ (List.getElem_mem hkq) ty val hl

theorem ParamsAhead.grow {a b : scope_backend.Storage} {L L' : alloc.vec.Vec (U32 × Option U32)}
    (hx : TermArenasExtend a b) (hl : ∃ added, L'.val = L.val ++ added) :
    ∀ {F : Nat → Prop} {hs : List U32}, ParamsAhead a L F hs → ParamsAhead b L' F hs
  | _, [], _ => trivial
  | _, _ :: _, ⟨q, hv, hty, hrest⟩ => by
    obtain ⟨added, hadd⟩ := hl
    refine ⟨q, hv.grow hx ⟨added, hadd⟩, fun ty val hk => ?_, ParamsAhead.grow hx ⟨added, hadd⟩ hrest⟩
    rw [hadd, List.getElem?_append_left hv.lt_len] at hk
    obtain ⟨h1, h3⟩ := hty ty val hk
    exact ⟨h1.mono hx fun _ h => h, fun e he => (h3 e he).mono hx fun _ h => h⟩

theorem ParamsAhead.mono {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    : ∀ {F F' : Nat → Prop} {hs : List U32}, (∀ i, F i → F' i) →
      ParamsAhead nodes locals F hs → ParamsAhead nodes locals F' hs
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, hF, ⟨q, hv, hty, hrest⟩ =>
    ⟨q, hv, fun ty val hk => by
      obtain ⟨h1, h3⟩ := hty ty val hk
      have hm : ∀ i, (_ ∧ i < q.1.val) → _ ∧ i < q.1.val := fun i hi => ⟨hF i hi.1, hi.2⟩
      exact ⟨h1.mono (TermArenasExtend.refl _) hm, fun e he => (h3 e he).mono (TermArenasExtend.refl _) hm⟩,
      ParamsAhead.mono (fun i hi => hi.imp (hF i) id) hrest⟩

/-- The remaining parameter types are scoped by the prefix of the telescope. -/
theorem ParamsAhead.of_locals {nodes : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} :
    ∀ (pre : List (U32 × RawTerm)) {ps : List U32} {qs rest : List (U32 × RawTerm)},
      List.Forall₂ (VarOK nodes locals) ps qs → (pre ++ qs ++ rest).Pairwise (fun a b => a.1.val < b.1.val) →
      LocalsScoped nodes locals.val (addQs (fun _ => False) (pre ++ qs ++ rest)) →
      ParamsAhead nodes locals (addQs (fun _ => False) pre) ps
  | _, [], [], _, .nil, _, _ => trivial
  | pre, _ :: _, q :: qs, rest, .cons hv hrest, hpw, hL => by
    have hpw' : (pre ++ (q :: (qs ++ rest))).Pairwise (fun a b => a.1.val < b.1.val) := by simpa using hpw
    have hafter : ∀ r ∈ q :: (qs ++ rest), q.1.val ≤ r.1.val := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_append.mp hpw').2.1).1 r hr)
    have hin : addQs (fun _ => False) (pre ++ q :: qs ++ rest) q.1.val := .inr ⟨q, by simp, rfl⟩
    refine ⟨q, hv, fun ty val hk => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hL q.1.val ty val hk hin
      have hm : ∀ i, (addQs (fun _ => False) (pre ++ q :: qs ++ rest) i ∧ i < q.1.val) →
          addQs (fun _ => False) pre i ∧ i < q.1.val := fun i ⟨hi, hlt⟩ => by
        refine ⟨?_, hlt⟩
        rcases hi with hi | ⟨r, hr, rfl⟩
        · exact hi.elim
        · have hr' : r ∈ pre ++ (q :: (qs ++ rest)) := by simpa using hr
          rcases List.mem_append.mp hr' with hr' | hr'
          · exact .inr ⟨r, hr', rfl⟩
          · exact absurd (hafter r hr') (by omega)
      exact ⟨h1.mono (TermArenasExtend.refl _) hm, fun e he => (h2 e he).mono (TermArenasExtend.refl _) hm⟩
    · have heq : pre ++ [q] ++ qs ++ rest = pre ++ q :: qs ++ rest := by simp
      refine ParamsAhead.mono (fun i hi => ?_)
        (ParamsAhead.of_locals (pre ++ [q]) hrest (by rw [heq]; exact hpw) (by rw [heq]; exact hL))
      rcases hi with hi | ⟨r, hr, rfl⟩
      · exact hi.elim
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inl (.inr ⟨r, hr, rfl⟩)
        · rw [List.mem_singleton.mp hr]; exact .inr rfl

theorem OpenedRun.push {a : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} {v : U32} {q : U32 × RawTerm} (h : OpenedRun a locals vs qs)
    (hv : VarOK a locals v q) (hgt : ∀ p ∈ qs, p.1.val < q.1.val) :
    OpenedRun a locals (vs ++ [v]) (qs ++ [q]) :=
  ⟨forall₂_append' h.1 (.cons hv .nil), List.pairwise_append.mpr ⟨h.2, by simp, fun p hp b hb => by
    simp only [List.mem_singleton] at hb
    subst hb
    exact hgt p hp⟩⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, hr⟩
    · exact ih hb

theorem pairwise_lt_length_le {l : List Nat} {N : Nat} (h : l.Pairwise (· < ·)) (hb : ∀ a ∈ l, a < N) :
    l.length ≤ N := by
  have hk : ∀ k (hk : k < l.length), k ≤ l[k] := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := List.pairwise_iff_getElem.mp h k (k + 1) (by omega) hk (by omega)
      have h2 := ih (by omega)
      omega
  cases hl : l.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h1 := hk n (by omega)
    have h2 := hb (l[n]'(by omega)) (List.getElem_mem (by omega : n < l.length))
    omega

theorem OpenedRun.length_le {nodes : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {vs : List U32} {qs : List (U32 × RawTerm)}
    (h : OpenedRun nodes locals vs qs) : vs.length ≤ locals.val.length := by
  have bound := pairwise_lt_length_le (l := qs.map fun q => q.1.val) (N := locals.val.length)
    (List.pairwise_map.mpr h.2) (by
      intro i hi
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
      obtain ⟨_, hv⟩ := forall₂_mem_right h.1 hq
      exact hv.lt_len)
  simpa only [h.1.length_eq, List.length_map] using bound

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hr⟩
    · exact ih ha

/-- Every handle of an opened run is a node of the arena. -/
theorem OpenedRun.lt_arena {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : OpenedRun nodes locals vs qs) (hw : TermStoreWF nodes) :
    ∀ v ∈ vs, v.val < termLen nodes := by
  intro v hv
  obtain ⟨q, _, _, hc, _, _⟩ := forall₂_mem_left h.1 hv
  exact termCell_some_lt hw.packed hc

/-- A changed telescope reduct starts at a node on which the model permits reduction. -/
def FormerRedex (nodes : Nat → Option expr_ast.Node) (e : U32) : Prop :=
  ∃ n, nodes e.val = some n ∧ match n with
    | .Const .. | .App .. | .Let .. | .Proj .. => True
    | _ => False

private theorem FormerRedex.grow {a b : scope_backend.Storage} {e : U32}
    (h : FormerRedex (termCell a) e) (ext : TermArenasExtend a b) : FormerRedex (termCell b) e :=
  h.imp fun _ p => ⟨ext.cells _ _ p.1, p.2⟩

private theorem former_changed {ck ck' : check.Checker} {e w : U32}
    (hw : check.Checker.whnf ck e = .ok (.Ok w, ck')) (hne : w ≠ e) :
    check.Checker.is_whnf ck e = .ok false := by
  unfold check.Checker.whnf at hw
  obtain ⟨⟨r0, c0⟩, red, hw⟩ := bind_eq_ok hw
  unfold check.Checker.reduce at red
  obtain ⟨b, hb, red⟩ := bind_eq_ok red
  cases b
  · exact hb
  simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at red
  obtain ⟨rfl, rfl⟩ := red
  obtain ⟨⟨r, c⟩, -, hw⟩ := bind_eq_ok hw
  cases r <;> simp_all

private theorem former_free_whnf {ck : check.Checker} {e i ty : U32}
    (view : scope_backend.Storage.view_node ck.en.t.scope e = .ok (.Free i))
    (localEq : ck.en.locals.val[i.val]? = some (ty, none)) :
    check.Checker.is_whnf ck e = .ok true := by
  have head : term.Terms.head_arity ck.en.t e = .ok (e, 0#usize) := by
    unfold term.Terms.head_arity verified_structural.head_arity
    rw [verified_structural.head_arity_loop.eq_def, view, bind_ok]
  have atI : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _)
      ck.en.locals.deref (UScalar.cast .Usize i) = .ok (some (ty, none)) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
      alloc.vec.Vec.deref
    simp [localEq]
  simp only [check.Checker.is_whnf, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, view,
    bind_ok, Aeneas.Std.uncurry_apply_pair, head, nbe.Engine.impl.locals, lift, atI]
  rfl

private theorem former_not_pi {s : scope_backend.Storage} {e : U32}
    {nv : scope_backend.NodeView} {n : expr_ast.Node}
    (hw : TermStoreWF s)
    (view : scope_backend.Storage.view_node s e = .ok nv)
    (cell : termCell s e.val = some n) (nonPi : ∀ a b, nv ≠ .Pi a b) :
    ∀ a b, n ≠ .Pi a b := by
  intro a b eq
  subst n
  have inv := view_node_cell hw.packed hw.extra view cell
  cases nv <;> simp at inv
  exact nonPi _ _ rfl

private theorem former_redex {ck ck' : check.Checker} {e w : U32}
    {W : World} {T : LocalTable} {Δ : Ctx} {F : Nat → Prop}
    (hwf : TermStoreWF ck.en.t.scope)
    (hw : check.Checker.whnf ck e = .ok (.Ok w, ck')) (hne : w ≠ e)
    (cert : WhnfCert W T Δ e w)
    (cells : ∀ n, termCell ck.en.t.scope e.val = some n → W.node e = some n)
    (scope : RawScoped ck.en.t.scope e F)
    (free : ∀ i, F i → ∃ ty, ck.en.locals.val[i]? = some (ty, none)) :
    FormerRedex (termCell ck.en.t.scope) e := by
  have wrong := former_changed hw hne
  have call := wrong
  simp only [check.Checker.is_whnf, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨v, view, call⟩ := bind_eq_ok call
  obtain ⟨raw, read, -⟩ := id scope
  obtain ⟨n, cell⟩ := rawTermDenotes_cell read
  have eq := view_node_cell hwf.packed hwf.extra view cell
  refine ⟨n, cell, ?_⟩
  cases v with
  | Bound i =>
    obtain ⟨_, _, _, _, _, _, inf, -⟩ := cert
    obtain ⟨_, atI, -⟩ := infer_bound_readback (cells _ (eq ▸ cell)) inf.derives_current
    cases atI
  | Free i =>
    obtain ⟨ty, loc⟩ := free i.val (scope.of_raw (.free (eq ▸ cell)) i rfl)
    rw [former_free_whnf view loc] at wrong
    cases Result.ok_injective wrong
  | Const =>
    obtain ⟨_, _, _, _, _, _, rfl, -⟩ := eq
    trivial
  | App | Let | Proj => subst n; trivial
  | _ => simp only [bind_ok] at call; cases Result.ok_injective call

private theorem former_ensure_sort {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.ensure_sort ck e = Result.ok (.Ok l, ck')) :
    ∃ G' w, QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      termCell ck'.en.t.scope w.val = some (.«Sort» l) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      (∃ next, check.Checker.whnf ck e = .ok (.Ok w, next)) ∧
      w.val < termLen ck'.en.t.scope ∧
      ∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w := by
  unfold check.Checker.ensure_sort at h
  obtain ⟨⟨answer, ck1⟩, hw, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases answer with
  | Err err => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w =>
    obtain ⟨G1, hq, hck, hlt, hwc, hclean, -, -⟩ := checker_whnf_ok hinv ho he hw
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    peel h as ⟨nv, hview⟩
    cases nv with
    | «Sort» k =>
      obtain ⟨hl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hl
      obtain ⟨raw, hraw⟩ := hq.outer.store.terms.decodes w hlt
      obtain ⟨n, hn⟩ := rawTermDenotes_cell hraw
      exact ⟨G1, w, hq, hck, (view_node_cell hq.outer.store.terms.store.packed hq.outer.store.terms.store.extra hview hn) ▸ hn, hwc, ⟨_, hw⟩, hlt, hclean⟩
    | _ =>
      unwind h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- `Checker::ensure_sort` (`check.rs:340-351`): the weak head normal form of `e` is a sort node, and
either `e` itself or a certified reduct of it. -/
theorem ensure_sort_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.ensure_sort ck e = Result.ok (.Ok l, ck')) :
    ∃ G' w, QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      termCell ck'.en.t.scope w.val = some (.«Sort» l) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      w.val < termLen ck'.en.t.scope ∧
      ∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w := by
  obtain ⟨G', w, post, eq, cell, cert, -, bound, clean⟩ := former_ensure_sort hinv ho he h
  exact ⟨G', w, post, eq, cell, cert, bound, clean⟩

/-- `Checker::local` (`check.rs`): appending a checker local writes its free variable; the engine
invariant moves to the world of the written engine. -/
theorem checker_local_inv {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, val)] ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧ ScopeOnly ck.en.t ck'.en.t ∧
      termCell ck'.en.t.scope r.val = some (.Free x) ∧
      ck' = { ck with en := { ck.en with t := ck'.en.t, locals := ck'.en.locals, local_binders := ck'.en.local_binders } } ∧
      Inv (engineWorld ck'.en) G Δ ck'.en ∧ OuterOK rows ck'.en := by
  have hsc := checker_local_scope h
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok ho.store h
  obtain ⟨hinv', ho', _⟩ := hinv.term_step ho hlv hst (by rw [hu]; exact ho.levels)
    (ho.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
  exact ⟨x, hx, hlv, hxt, hsc, hcell, rfl, hinv', ho'⟩

/-- `Terms::max` (`term.rs`) interns the maximum of two levels. -/
theorem terms_max_ok {t t' : term.Terms} {a b i : U32} {u v : Lvl} (hw : LevelArenaWF t.u.levels)
    (ha : LvlEval (arenaCell t.u.levels) a u) (hb : LvlEval (arenaCell t.u.levels) b v)
    (h : term.Terms.max t a b = Result.ok (i, t')) :
    t' = { t with u := t'.u } ∧ LevelArenaWF t'.u.levels ∧ ArenaExtends t.u.levels t'.u.levels ∧
      LvlEval (arenaCell t'.u.levels) i (u.max v) := by
  unfold term.Terms.max at h
  obtain ⟨⟨i0, u0⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold term.Universes.max at hu
  obtain ⟨⟨o, a1, mp⟩, hmm, hu⟩ := bind_eq_ok hu
  obtain ⟨i1, hexp, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  cases o with
  | none => simp [core.option.Option.expect] at hexp
  | some idx =>
    simp only [core.option.Option.expect] at hexp
    cases Result.ok_injective hexp
    obtain ⟨hw', hx, he⟩ := make_max_lvlEval hw ha hb hmm
    exact ⟨rfl, hw', hx, he⟩

/-- Interning levels only: the term scope is unchanged and the level arena only grows. -/
theorem _root_.Layered.Nbe.Physical.Inv.levels_step {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {t' : term.Terms} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hs : t'.scope = en.t.scope) (hw : LevelArenaWF t'.u.levels)
    (hx : ArenaExtends en.t.u.levels t'.u.levels) (hinst : InstOK t') :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) := by
  have hok : StoreOK t'.u.levels t'.scope := by
    rw [hs]
    exact ho.store.mono_levels hx hw.mem
  exact hinv.term_step ho (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp) hok hw hinst
    (by rw [hs]; exact TermArenasExtend.refl _) hx

/-- `Checker::local` as a checker step. -/
theorem checker_local_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, val)] ∧
      termCell ck'.en.t.scope r.val = some (.Free x) ∧ ck'.gadgets = ck.gadgets ∧
      QuotePost rows G Δ ck.en ck'.en G := by
  have hsc := checker_local_scope h
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok ho.store h
  have hl : ArenaExtends ck.en.t.u.levels t'.u.levels := by rw [hu]; exact .refl _
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step ho hlv hst (by rw [hu]; exact ho.levels)
    (ho.inst.scope_grow hsc hxt) hxt hl
  exact ⟨x, hx, hlv, hcell, rfl, ⟨hinv', ho', .refl _, .refl _ _, hxt, hl,
    rfl, rfl, rfl, ⟨_, hlv⟩, rfl, hX, rfl, rfl, rfl⟩⟩

/-- `Terms::subst` on the engine's terms as a checker step, while the checker has locals. -/
theorem subst_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {e v r : U32} {t' : term.Terms}
    {te tv : RawTerm} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (_hloc : en.locals.val ≠ [])
    (he : RawTermDenotes (termCell en.t.scope) e te) (hv : RawTermDenotes (termCell en.t.scope) v tv)
    (h : term.Terms.subst en.t e v = Result.ok (r, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (termCell t'.scope) r (te.substOne tv 0) := by
  obtain ⟨hsc, hok', hx, hr⟩ := terms_subst_ok ho.store he hv h
  have hu : t'.u = en.t.u := ScopeOnly.u hsc
  have hl : ArenaExtends en.t.u.levels t'.u.levels := by rw [hu]; exact .refl _
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step ho
    (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp) hok'
    (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx hl
  exact ⟨QuotePost.of_terms hinv' ho' hx hl hX, hr⟩

theorem WhnfCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {e w : U32} (h : WhnfCert W T Δ e w)
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') : WhnfCert W' T' Δ e w := by
  obtain ⟨τe, ue, τw, uw, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨τe, ue, τw, uw, a, b, h1.mono hX hg, h2.mono hX hg, h3.mono hX hg, h4.mono hX hg, h5.mono hX hg,
    h6.mono hX hg, h7.mono hX hg⟩

/-- How a type former's telescope peels in the term store `nodes`: each step reads a Π node at the
current reduct, binds the local term `x` for its domain, and reduces the instantiated body to the
next reduct, which is either the body itself or a certified reduct of it. The walk ends at a reduct
that is not a Π node. -/
inductive TeleSteps (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node) :
    U32 → List (U32 × U32) → U32 → Prop
  | stop {e : U32} {n : expr_ast.Node} : nodes e.val = some n → (∀ a b, n ≠ .Pi a b) →
      TeleSteps W T Δ nodes e ([] : List _) e
  | pi {e a b x e2 e3 ef : U32} {xs : List (U32 × U32)} {rb rx : RawTerm} :
      nodes e.val = some (.Pi a b) →
      RawTermDenotes nodes b rb → RawTermDenotes nodes x rx → RawTermDenotes nodes e2 (rb.substOne rx 0) →
      (e3 = e2 ∨ WhnfCert W T Δ e2 e3) →
      TeleSteps W T Δ nodes e3 xs ef → TeleSteps W T Δ nodes e ((x, a) :: xs) ef

theorem TeleSteps.last_cell {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    {e ef : U32} {xs : List (U32 × U32)} (h : TeleSteps W T Δ nodes e xs ef) :
    ∃ n, nodes ef.val = some n ∧ ∀ a b, n ≠ .Pi a b := by
  induction h with
  | stop hc hnp => exact ⟨_, hc, hnp⟩
  | pi _ _ _ _ _ _ ih => exact ih

/-- Each changed step starts at a redex and preserves cleanliness in every extending world. -/
inductive TeleStepsClean (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node)
    : U32 → List (U32 × U32) → U32 → Prop where
  | stop {e : U32} {nd : expr_ast.Node}
      (hc : nodes e.val = some nd) (hnp : ∀ a b, nd ≠ .Pi a b) :
      TeleStepsClean W T Δ nodes e List.nil e
  | pi {e a b x e2 e3 ef : U32} {xs : List (U32 × U32)} {rb rx : RawTerm}
      (hc : nodes e.val = some (.Pi a b))
      (hrb : RawTermDenotes nodes b rb) (hrx : RawTermDenotes nodes x rx)
      (he2 : RawTermDenotes nodes e2 (rb.substOne rx 0))
      (hstep : e3 = e2 ∨
        (WhnfCert W T Δ e2 e3 ∧ FormerRedex nodes e2 ∧
          (∀ V U S' F', WorldExtends W V → LocalTable.Grows T U →
            CleanWorld V U Δ.context S' F' → CleanTerm V S' F' e2 → CleanTerm V S' F' e3)))
      (hrest : TeleStepsClean W T Δ nodes e3 xs ef) :
      TeleStepsClean W T Δ nodes e ((x, a) :: xs) ef

/-- Every `TeleStepsClean` walk forgets to a `TypeFormers.TeleSteps` walk. -/
theorem TeleStepsClean.toTeleSteps {W : World} {T : LocalTable} {Δ : Ctx}
    {nodes : Nat → Option expr_ast.Node}
    {w ef : U32} {xs : List (U32 × U32)}
    (h : TeleStepsClean W T Δ nodes w xs ef) :
    TeleSteps W T Δ nodes w xs ef := by
  induction h with
  | stop hc hnp => exact .stop hc hnp
  | pi hc hrb hrx he2 hstep _ ih =>
    exact .pi hc hrb hrx he2 (hstep.imp id And.left) ih

/-- A clean telescope walk stays clean as the world, the local table and the node arena grow over
decoding cells. -/
theorem TeleStepsClean.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : scope_backend.Storage}
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') (hx : TermArenasExtend a b) :
    ∀ {e ef : U32} {xs : List (U32 × U32)},
      TeleStepsClean W T Δ (termCell a) e xs ef → TeleStepsClean W' T' Δ (termCell b) e xs ef := by
  intro e ef xs h
  induction h with
  | stop hc hnp => exact .stop (hx.cells _ _ hc) hnp
  | @pi e a' b' x e2 e3 ef xs rb rx hc hrb hrx he2 hstep hrest ih =>
    refine .pi (hx.cells _ _ hc) (hrb.mono hx.cells) (hrx.mono hx.cells) (he2.mono hx.cells) ?_ ih
    rcases hstep with h | ⟨hw, shape, transfer⟩
    · exact .inl h
    · exact .inr ⟨hw.mono hX hg, shape.grow hx,
        fun V U S' F' ext grow => transfer V U S' F' (hX.trans ext)
          (fun c l v h => grow c l v (hg c l v h))⟩

theorem usize_sub_val {a b c : Usize} (h : lift (a.wrapping_sub b) = Result.ok c) (hle : b.val ≤ a.val) :
    c.val = a.val - b.val := by
  rw [← Result.ok_injective h]
  exact Leap.Refinement.Models.uscalar_wrapping_sub_val a b hle

theorem TeleSteps.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx}
    {a b : scope_backend.Storage} {e ef : U32} {xs : List (U32 × U32)}
    (h : TeleSteps W T Δ (termCell a) e xs ef) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend a b) : TeleSteps W' T' Δ (termCell b) e xs ef := by
  induction h with
  | stop hc hnp => exact .stop (hn.cells _ _ hc) hnp
  | pi hc hb hx he2 hw _ ih =>
    exact .pi (hn.cells _ _ hc) (hb.mono hn.cells) (hx.mono hn.cells) (he2.mono hn.cells) (hw.imp id (·.mono hX hg)) ih

/-- `Checker::annotation` (`check.rs`): the term `p` is a checker local's free variable, and the
annotation is that local's type. -/
theorem annotation_ok {ck : check.Checker} {p pt : U32}
    (hpwf : ArenaWF ck.en.t.scope.packed)
    (h : check.Checker.annotation ck p = Result.ok pt) :
    ∃ (i : U32) (o : Option U32), termCell ck.en.t.scope p.val = some (.Free i) ∧
      ck.en.locals.val[i.val]? = some (pt, o) := by
  unfold check.Checker.annotation at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2, o⟩, hidx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  simp only [lift] at hi1
  cases Result.ok_injective hi1
  have hl := slice_index_usize_eq hidx
  rw [cast_usize_val] at hl
  unfold check.Checker.free at hi
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hi
  peel hi as ⟨nv, hview⟩
  cases nv <;> simp at hi
  case Free v =>
    subst v
    unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
      scope_backend.PackedNode.decode_view at hview
    simp only [lift, bind_ok] at hview
    obtain ⟨node, hpacked, hview⟩ := bind_eq_ok hview
    have hc := hpwf.arenaCell_of_packed_uncached hpacked
    rw [cast_usize_val] at hc
    cases hk : node.kind <;> simp only [hk] at hview
    case Free =>
      cases Result.ok_injective hview
      refine ⟨_, o, ?_, by simpa [alloc.vec.Vec.deref] using hl⟩
      simp only [termCell_eq, hc, Option.bind_some, packedTerm, hk]
    case Let | Proj =>
      obtain ⟨_, _, hview⟩ := bind_eq_ok hview
      obtain ⟨_, _, hview⟩ := bind_eq_ok hview
      obtain ⟨_, _, hview⟩ := bind_eq_ok hview
      cases Result.ok_injective hview
    all_goals cases Result.ok_injective hview

theorem rtd_cell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (h : RawTermDenotes nodes e r) : ∃ n, nodes e.val = some n := by
  cases h <;> exact ⟨_, ‹_›⟩

theorem QuotePost.lvl {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    {m : U32} {u : Lvl} (hm : LvlEval (arenaCell en.t.u.levels) m u) :
    LvlEval (arenaCell en'.t.u.levels) m u :=
  LvlEval.mono h.xL hm

/-- A constructor's parameter domain `d` converts with the type of the block's parameter `p`, a checker
local. -/
def ParamCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (d p : U32) : Prop :=
  ∃ (i pt : U32) (o : Option U32) (va vb : CVal), termCell en.t.scope p.val = some (.Free i) ∧
    en.locals.val[i.val]? = some (pt, o) ∧ Replays W T Δ (.eval CEnv.empty d va) ∧
    Replays W T Δ (.eval CEnv.empty pt vb) ∧ ConvReplays W T Δ va vb

theorem ParamCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine} {d p : U32}
    (h : ParamCert W T Δ en d p) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend en.t.scope en'.t.scope)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) : ParamCert W' T' Δ en' d p := by
  obtain ⟨added, hadd⟩ := hloc
  obtain ⟨i, pt, o, va, vb, hc, hl, hRa, hRb, hcv⟩ := h
  refine ⟨i, pt, o, va, vb, hn.cells _ _ hc, ?_, hRa.mono hX hg, hRb.mono hX hg, hcv.mono hX hg⟩
  rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
  exact hl

/-- Two certified handles of the same node name the same local. -/
theorem VarOK.idx_eq {a b : scope_backend.Storage} {l l' : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q q' : U32 × RawTerm} (h : VarOK a l v q) (h' : VarOK b l' v q') (hx : TermArenasExtend a b) :
    q.1 = q'.1 := by
  obtain ⟨_, _, hc, -, -⟩ := h
  obtain ⟨_, _, hc', -, -⟩ := h'
  have := hx.cells _ _ hc
  rw [hc'] at this
  simpa using this.symm

/-- What a type former's telescope binds for the binder `xa = (x, a)` at position `k`: a checker local
`x`, which is the block's `k`-th parameter when `k < np`, either opened fresh at the domain `a`
stripped of gadget annotations or a parameter whose type converts with `a`. -/
def BinderFact (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (params : alloc.vec.Vec U32) (np k : Nat) (xa : U32 × U32) : Prop :=
  ∃ q, VarOK en.t.scope en.locals xa.1 q ∧ (k < np → params.val[k]? = some xa.1) ∧
    ((∃ ra g ty, gs = some g ∧ RawTermDenotes (termCell en.t.scope) xa.2 ra ∧
        Unannotates g.unary.val g.binary.val ra q.2 ∧ en.locals.val[q.1.val]? = some (ty, none)) ∨
      ParamCert W T Δ en xa.2 xa.1)

theorem BinderFact.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {np k : Nat} {xa : U32 × U32}
    (h : BinderFact W T Δ en gs params np k xa) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend en.t.scope en'.t.scope)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    BinderFact W' T' Δ en' gs' params' np k xa := by
  obtain ⟨q, hv, hk, hor⟩ := h
  refine ⟨q, hv.grow hn hloc, fun hlt => ?_, ?_⟩
  · obtain ⟨tl, htl⟩ := hp
    rw [← htl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (hk hlt)).1]
    exact hk hlt
  · rcases hor with ⟨ra, g, ty, hgs0, hr, hu, hl⟩ | hpc
    · obtain ⟨added, hadd⟩ := hloc
      refine .inl ⟨ra, g, ty, hgs g hgs0, hr.mono hn.cells, hu, ?_⟩
      rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
      exact hl
    · exact .inr (hpc.mono hX hg hn hloc)

/-- Which way a type former's binder `xa` at position `k` is bound: opened fresh at its domain stripped
of gadget annotations, except at a parameter position of a family other than the first, where it is the
first family's parameter, whose type converts with the domain. -/
def BinderPolarity (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (first : Bool) (np k : Nat) (xa : U32 × U32) : Prop :=
  ((first = true ∨ np ≤ k) → ∃ q, VarOK en.t.scope en.locals xa.1 q ∧ ∃ ra g ty, gs = some g ∧
      RawTermDenotes (termCell en.t.scope) xa.2 ra ∧ Unannotates g.unary.val g.binary.val ra q.2 ∧
      en.locals.val[q.1.val]? = some (ty, none)) ∧
    ((first = false ∧ k < np) → ParamCert W T Δ en xa.2 xa.1)

theorem BinderPolarity.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {first : Bool} {np k : Nat} {xa : U32 × U32}
    (h : BinderPolarity W T Δ en gs first np k xa) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend en.t.scope en'.t.scope)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hgs : ∀ g, gs = some g → gs' = some g) :
    BinderPolarity W' T' Δ en' gs' first np k xa := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hc => ?_, fun hc => (h2 hc).mono hX hg hn hloc⟩
  obtain ⟨q, hv, ra, g, ty, hgs0, hr, hu, hl⟩ := h1 hc
  obtain ⟨added, hadd⟩ := hloc
  refine ⟨q, hv.grow hn ⟨added, hadd⟩, ra, g, ty, hgs g hgs0, hr.mono hn.cells, hu, ?_⟩
  rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
  exact hl


private abbrev FormerBinderResult :=
  (check.Checker × alloc.vec.Vec U32 × Option U32 × U32 × U32) ⊕
    (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)

private noncomputable def formerBinderRun (ck : check.Checker) (np : Usize) (first : Bool)
    (params : alloc.vec.Vec U32) (ty1 : U32) (count : Usize) (index_level : Option U32)
    (a b : U32) : Result FormerBinderResult :=
  if count < np
  then
    do
    let s2 : _root_.Sum _ ((core.result.Result (Std.Usize × Std.U32 ×
      Std.U32) (error_ast.Error error.Diagnostic)) × check.Checker) ←
      if first
      then
        do
        let (a1, ck1) ← inductive.unannotated ck a
        let (r, ck2) ← check.Checker.checked_local ck1 a1 (some ty1)
        match r with
        | core.result.Result.Ok val =>
          let params1 ← alloc.vec.Vec.push params val
          Result.ok (Sum.inl (ck2, params1, val))
        | core.result.Result.Err e =>
          Result.ok (Sum.inr (core.result.Result.Err e,
            ck2))
      else
        do
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            Std.U32) params count
        let pt ← check.Checker.annotation ck p
        let s3 : _root_.Sum _ ((core.result.Result (Std.Usize × Std.U32 ×
          Std.U32) (error_ast.Error error.Diagnostic)) × _) ←
          if a != pt
          then
            do
            let (r, ck1) ← check.Checker.infer_sort ck a true
            match r with
            | core.result.Result.Ok _ =>
              Result.ok (Sum.inl ck1)
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err
                e, ck1))
          else Result.ok (Sum.inl ck)
        let s4 : _root_.Sum ((core.result.Result (Std.Usize × Std.U32 ×
          Std.U32) (error_ast.Error error.Diagnostic)) × check.Checker)
          (check.Checker × (alloc.vec.Vec Std.U32) × Std.U32) ←
          match s3 with
          | Sum.inl ck1 =>
            do
            let (r, ck2) ← check.Checker.defeq ck1 a pt
            let s5 : _root_.Sum ((core.result.Result (Std.Usize × Std.U32 ×
              Std.U32) (error_ast.Error error.Diagnostic)) × _) _ ←
              match r with
              | core.result.Result.Ok val =>
                if val
                then Result.ok (Sum.inr (ck2, params, p))
                else
                  do
                  let e ←
                    core.convert.IntoFrom.into
                      error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                      (toStr
                      "parameters of all inductive datatypes must match")
                  Result.ok (Sum.inl
                    (core.result.Result.Err e, ck2))
              | core.result.Result.Err e =>
                Result.ok (Sum.inl
                  (core.result.Result.Err e, ck2))
            match s5 with
            | Sum.inl _ => Result.ok s5
            | Sum.inr _ => Result.ok s5
          | Sum.inr p1 => Result.ok (Sum.inl p1)
        match s4 with
        | Sum.inl p1 => Result.ok (Sum.inr p1)
        | Sum.inr t => Result.ok (Sum.inl t)
    let s3 ←
      match s2 with
      | Sum.inl t =>
        let (ck1, params1, x) := t
        Result.ok (Sum.inr (ck1, params1, index_level, b,
          x))
      | Sum.inr p => Result.ok (Sum.inl p)
    match s3 with
    | Sum.inl p => Result.ok (Sum.inr p)
    | Sum.inr t => Result.ok (Sum.inl t)
  else
    do
    let (r, ck1) ← check.Checker.infer_sort ck a true
    match r with
    | core.result.Result.Ok val =>
      let (ck2, i) ←
        match index_level with
        | none => Result.ok (ck1, val)
        | some m =>
          do
          let (val1, t) ← term.Terms.max ck1.en.t m val
          Result.ok
            ({ ck1 with en := { ck1.en with t } }, val1)
      let (a1, ck3) ← inductive.unannotated ck2 a
      let (x, ck4) ← check.Checker.local ck3 a1 none (some ty1)
      Result.ok (Sum.inl (ck4, params, some i, b, x))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, ck1))

private theorem former_binder_ok {ck : check.Checker} {np count : Usize} {first : Bool}
    {params : alloc.vec.Vec U32} {ty1 a b : U32} {il : Option U32} {s1 : FormerBinderResult}
    {G : Ghost} {Δ : Ctx} {ra : RawTerm} {pqs : List (U32 × RawTerm)}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hra : RawTermDenotes (termCell ck.en.t.scope) a ra)
    (hparams : OpenedRun ck.en.t.scope ck.en.locals params.val pqs)
    (hlen0 : first = true → count.val ≤ np.val → params.val.length = count.val)
    (hil : ∀ m, il = some m → ∃ u, LvlEval (arenaCell ck.en.t.u.levels) m u)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (hs1 : formerBinderRun ck np first params ty1 count il a b = Result.ok s1) :
  ∀ (ck1 : check.Checker) (params1 : alloc.vec.Vec U32) (il1 : Option U32) (b1 x : U32),
        s1 = .inl (ck1, params1, il1, b1, x) →
        ∃ G1, QuotePost rows G Δ ck.en ck1.en G1 ∧ ck1.en.locals.val ≠ [] ∧ b1 = b ∧
          x.val < termLen ck1.en.t.scope ∧
          (∃ pqs1, OpenedRun ck1.en.t.scope ck1.en.locals params1.val pqs1) ∧
          ((first = false ∨ np.val ≤ count.val) → params1 = params) ∧
          (first = true → count.val < np.val → params1.val = params.val ++ [x]) ∧
          GadgetsInv ck1.en.t rows ck1.gadgets ∧ (∀ g, ck.gadgets = some g → ck1.gadgets = some g) ∧
          BinderFact (engineWorld ck1.en) G1.locals Δ ck1.en ck1.gadgets params1 np.val count.val (x, a) ∧
          BinderPolarity (engineWorld ck1.en) G1.locals Δ ck1.en ck1.gadgets first np.val count.val (x, a) ∧
          ((∃ q added tyl, VarOK ck1.en.t.scope ck1.en.locals x q ∧ (∀ i, FreeIn i q.2 → FreeIn i ra) ∧
              (RawHasLit strGate q.2 → RawHasLit strGate ra) ∧
              ck1.en.locals.val = ck.en.locals.val ++ added ++ [(tyl, none)] ∧
              q.1.val = (ck.en.locals.val ++ added).length ∧
              RawTermDenotes (termCell ck1.en.t.scope) tyl q.2 ∧ (first = false → np.val ≤ count.val)) ∨
            (first = false ∧ count.val < np.val ∧ params.val[count.val]? = some x)) ∧
          (np.val ≤ count.val → ∀ q, VarOK ck1.en.t.scope ck1.en.locals x q →
            ck.en.locals.val.length ≤ q.1.val) ∧
          (∀ m, il1 = some m → ∃ u, LvlEval (arenaCell ck1.en.t.u.levels) m u) := by
  unfold formerBinderRun at hs1
  intro ck1 params1 il1 b1 x hs1eq
  rw [hs1eq] at hs1
  split at hs1
  · rename_i hcnt
    obtain ⟨s2, hs2, hE⟩ := bind_eq_ok hs1
    cases s2 with
    | inr p =>
      simp only [bind_ok] at hE
      cases Result.ok_injective hE
    | inl t' =>
      obtain ⟨ckA, paramsA, xA⟩ := t'
      obtain ⟨s3', hs3e, hE'⟩ := bind_eq_ok hE
      have hs3eq := (Result.ok_injective hs3e).symm
      subst hs3eq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : ckA = ck1 ∧ paramsA = params1 ∧ il = il1 ∧ b = b1 ∧ xA = x := by
        have := Result.ok_injective hE'
        simp only [Sum.inl.injEq, Prod.mk.injEq] at this
        exact this
      split at hs2
      · rename_i hfst
        obtain ⟨⟨a1, ckg⟩, hun, hF1⟩ := bind_eq_ok hs2
        obtain ⟨⟨r, ck2⟩, hcl, hF2⟩ := bind_eq_ok hF1
        obtain ⟨g, rfl, hsome, hgOK, hunr⟩ :=
          unannotated_gadgets ho.env.table ho.store.terms.store hgI hun
        obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
        cases r with
        | Err _ =>
          cases Result.ok_injective hF2
        | Ok val =>
          obtain ⟨params', hpush, hF3⟩ := bind_eq_ok hF2
          obtain ⟨rfl, rfl, rfl⟩ : ck2 = ckA ∧ params' = paramsA ∧ val = xA := by
            have := Result.ok_injective hF3
            simp only [Sum.inl.injEq, Prod.mk.injEq] at this
            exact this
          obtain ⟨xi, hxi, hloc2, -, hx2, -, hcellv, -, -, -, hgad2, G1, hq, -⟩ :=
            checked_local_ok (ck := { ck with gadgets := some g }) hinv ho hcl
          have hpv := Layered.Nbe.vec_push hpush
          have hxi' : xi.val = ck.en.locals.val.length := hxi
          have hpl : params.val.length = count.val := hlen0 hfst (Nat.le_of_lt hcnt)
          refine ⟨G1, hq, by rw [hloc2]; simp, rfl, termCell_some_lt hq.outer.store.terms.store.packed hcellv,
            ⟨pqs ++ [(xi, ra1)], ?_⟩, fun h => ?_, fun _ _ => hpv,
            by rw [hgad2]; exact hgOK.mono hq.xN hq.xL, fun g0 h0 => by rw [hgad2, hsome g0 h0],
            ⟨(xi, ra1), ⟨a1, none, hcellv, ?_, hra1.mono hx2.cells⟩, fun _ => ?_,
              .inl ⟨ra, g, a1, hgad2, hra.mono hx2.cells, hUn, ?_⟩⟩,
            ⟨fun _ => ⟨(xi, ra1), ⟨a1, none, hcellv, (by rw [hloc2, hxi]; simp), hra1.mono hx2.cells⟩, ra, g, a1, hgad2,
              hra.mono hx2.cells, hUn, (by rw [hloc2, hxi]; simp)⟩, fun h => absurd (hfst.symm.trans h.1) (by simp)⟩,
            .inl ⟨(xi, ra1), [], a1, ⟨a1, none, hcellv, by rw [hloc2, hxi]; simp, hra1.mono hx2.cells⟩,
              fun i hi => freeIn_unannotates hUn hi, (Unannotates.lit hUn).1, by rw [hloc2]; simp,
              by rw [hxi']; simp, hra1.mono hx2.cells, fun h => by rw [hfst] at h; cases h⟩,
            fun h => absurd hcnt (Nat.not_lt.mpr h),
            fun m hm => ?_⟩
          · rw [hpv]
            refine (hparams.grow hq.xN hq.locals).push ⟨a1, none, hcellv, ?_, hra1.mono hx2.cells⟩ ?_
            · rw [hloc2, hxi]
              simp
            · intro p hp
              obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hp
              have := hv.lt_len
              change p.1.val < xi.val
              omega
          · rcases h with h | h
            · rw [hfst] at h; cases h
            · exact absurd hcnt (Nat.not_lt.mpr h)
          · rw [hloc2, hxi]
            simp
          · rw [hpv, List.getElem?_append_right (by omega)]
            simp [hpl]
          · rw [hloc2, hxi]
            simp
          · obtain ⟨u, hu⟩ := hil m hm
            exact ⟨u, hq.lvl hu⟩
      · rename_i hfst
        obtain ⟨p, hp, hF1⟩ := bind_eq_ok hs2
        obtain ⟨pt, hpt, hF2⟩ := bind_eq_ok hF1
        obtain ⟨s3, hs3, hF3⟩ := bind_eq_ok hF2
        obtain ⟨s4, hs4, hF4⟩ := bind_eq_ok hF3
        cases s4 with
        | inl p1 =>
          cases Result.ok_injective hF4
        | inr t4 =>
          obtain ⟨ck2, params2, p2⟩ := t4
          obtain ⟨rfl, rfl, rfl⟩ : ck2 = ckA ∧ params2 = paramsA ∧ p2 = xA := by
            have := Result.ok_injective hF4
            simp only [Sum.inl.injEq, Prod.mk.injEq] at this
            exact this
          obtain ⟨li, lo, hcli, hli⟩ := annotation_ok ho.store.terms.store.packed hpt
          have hpmem : p ∈ params.val := List.mem_of_getElem? (vec_index hp)
          cases s3 with
          | inr p1 =>
            cases Result.ok_injective hs4
          | inl ckB =>
            have hq0 : ∃ G0, QuotePost rows G Δ ck.en ckB.en G0 ∧ ckB.gadgets = ck.gadgets := by
              split at hs3
              · obtain ⟨⟨r, ckI⟩, hinf, hs3'⟩ := bind_eq_ok hs3
                cases r with
                | Err _ => cases Result.ok_injective hs3'
                | Ok _ =>
                  cases Result.ok_injective hs3'
                  obtain ⟨G0, hq0, hckI, -⟩ := infer_sort_post hinv ho hinf
                  exact ⟨G0, hq0, (congrArg check.Checker.gadgets hckI).trans rfl⟩
              · cases Result.ok_injective hs3
                exact ⟨G, QuotePost.refl hinv ho, rfl⟩
            obtain ⟨G0, hq0, hgB⟩ := hq0
            obtain ⟨⟨r, ckC⟩, hdq, hG1⟩ := bind_eq_ok hs4
            obtain ⟨s5, hs5, hG2⟩ := bind_eq_ok hG1
            have hs5eq : s5 = .inr (ck2, params2, p2) := by
              cases s5 <;> exact Result.ok_injective hG2
            subst hs5eq
            cases r with
            | Err _ =>
              cases Result.ok_injective hs5
            | Ok bv =>
              cases bv with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs5
                obtain ⟨_, _, hs5'⟩ := bind_eq_ok hs5
                cases Result.ok_injective hs5'
              | true =>
                simp only [↓reduceIte] at hs5
                obtain ⟨rfl, rfl, rfl⟩ : ckC = ck2 ∧ params = params2 ∧ p = p2 := by
                  have := Result.ok_injective hs5
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at this
                  exact this
                obtain ⟨G3, va, vb, hp3, hckC, hRa, hRb, hconv⟩ :=
                  checker_defeq_true (engineWorld ckB.en) hq0.inv hdq
                have hgadA : ckC.gadgets = ck.gadgets := ((congrArg check.Checker.gadgets hckC).trans rfl).trans hgB
                have hq03 := QuotePost.of_engine hq0.outer hp3
                have hq3 := hq0.trans hq03
                obtain ⟨qp, hqp⟩ := forall₂_mem_left hparams.1 hpmem
                obtain ⟨added3, hadd3⟩ := hq3.locals
                refine ⟨G3, hq3, ?_, rfl, hq3.lt ho (hparams.lt_arena ho.store.terms.store p hpmem),
                  ⟨pqs, hparams.grow hq3.xN hq3.locals⟩, fun _ => rfl, fun h _ => absurd h hfst,
                  by rw [hgadA]; exact hgI.mono hq3.xN hq3.xL, fun g0 h0 => by rw [hgadA]; exact h0,
                  ⟨qp, hqp.grow hq3.xN hq3.locals, fun _ => vec_index hp,
                    .inr ⟨li, pt, lo, va, vb, hq3.xN.cells _ _ hcli, by
                      rw [hadd3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hli).1]; exact hli,
                      hRa.mono hq03.wx (fun _ _ _ h => h), hRb.mono hq03.wx (fun _ _ _ h => h),
                      hconv.mono hq03.wx (fun _ _ _ h => h)⟩⟩,
                  ⟨fun h => (h.elim hfst (fun h' => absurd hcnt (Nat.not_lt.mpr h'))).elim,
                    fun _ => ⟨li, pt, lo, va, vb, hq3.xN.cells _ _ hcli, by
                      rw [hadd3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hli).1]; exact hli,
                      hRa.mono hq03.wx (fun _ _ _ h => h), hRb.mono hq03.wx (fun _ _ _ h => h),
                      hconv.mono hq03.wx (fun _ _ _ h => h)⟩⟩,
                  .inr ⟨by simpa using hfst, hcnt, vec_index hp⟩,
                  fun h => absurd hcnt (Nat.not_lt.mpr h),
                  fun m hm => ?_⟩
                · obtain ⟨added, hadd⟩ := hq3.locals
                  rw [hadd]
                  intro hnil
                  have := List.append_eq_nil_iff.mp hnil
                  rw [this.1] at hli
                  simp at hli
                · obtain ⟨u, hu⟩ := hil m hm
                  exact ⟨u, hq3.lvl hu⟩
  · rename_i hcnt
    obtain ⟨⟨r, ckI⟩, hinf, hE⟩ := bind_eq_ok hs1
    cases r with
    | Err _ =>
      cases Result.ok_injective hE
    | Ok l =>
      obtain ⟨G1, hqI, hckI, τ, u, hlv, -, -, -⟩ := infer_sort_post hinv ho hinf
      have hgI' : ckI.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hckI).trans rfl
      obtain ⟨⟨ckM, i1⟩, hmx, hE1⟩ := bind_eq_ok hE
      obtain ⟨⟨a1, ckU⟩, hun, hE2⟩ := bind_eq_ok hE1
      obtain ⟨⟨xv, ckL⟩, hloc, hE3⟩ := bind_eq_ok hE2
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : ckL = ck1 ∧ params = params1 ∧ some i1 = il1 ∧ b = b1 ∧ xv = x := by
        have := Result.ok_injective hE3
        simp only [Sum.inl.injEq, Prod.mk.injEq] at this
        exact this
      have hqM : ∃ uM, QuotePost rows G Δ ck.en ckM.en G1 ∧ LvlEval (arenaCell ckM.en.t.u.levels) i1 uM ∧
          ckM.gadgets = ck.gadgets := by
        cases il with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx)
          exact ⟨u, hqI, hlv, hgI'⟩
        | some m =>
          obtain ⟨⟨val1, t⟩, hmax, hmx'⟩ := bind_eq_ok hmx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx')
          obtain ⟨um, hum⟩ := hil m rfl
          obtain ⟨ht, hw, hx, hev⟩ := terms_max_ok hqI.outer.levels (hqI.lvl hum) hlv hmax
          have hsc : t.scope = ckI.en.t.scope := by rw [ht]
          have hinst : InstOK t := by rw [ht]; exact hqI.outer.inst.level_grow hx
          obtain ⟨hinvM, hoM, hXM⟩ := hqI.inv.levels_step hqI.outer hsc hw hx hinst
          exact ⟨_, hqI.trans (QuotePost.of_terms hinvM hoM (by rw [hsc]; exact TermArenasExtend.refl _) hx hXM), hev,
            hgI'⟩
      obtain ⟨uM, hqM, hevM, hgM⟩ := hqM
      obtain ⟨g, rfl, hsome, hgOK, hunr⟩ := unannotated_gadgets hqM.outer.env.table hqM.outer.store.terms.store
        (by rw [hgM]; exact hgI.mono hqM.xN hqM.xL) hun
      obtain ⟨ra1, hra1, hUn⟩ := hunr ra (hra.mono hqM.xN.cells)
      obtain ⟨xi, hxi, hlocL, hcellL, hgadL, hqL⟩ := checker_local_post (ck := { ckM with gadgets := some g })
        hqM.inv hqM.outer hloc
      have hq := hqM.trans hqL
      obtain ⟨addM, haddM⟩ := hqM.locals
      refine ⟨G1, hq, by rw [hlocL]; simp, rfl, termCell_some_lt hq.outer.store.terms.store.packed hcellL,
        ⟨pqs, hparams.grow hq.xN hq.locals⟩, fun _ => rfl, fun _ h => absurd h hcnt,
        by rw [hgadL]; exact hgOK.mono hqL.xN hqL.xL,
        fun g0 h0 => by rw [hgadL, hsome g0 (by rw [hgM]; exact h0)],
        ⟨(xi, ra1), ⟨a1, none, hcellL, by rw [hlocL, hxi]; simp, hra1.mono hqL.xN.cells⟩, fun h => absurd h hcnt,
          .inl ⟨ra, g, a1, hgadL, hra.mono hq.xN.cells, hUn, by rw [hlocL, hxi]; simp⟩⟩,
        ⟨fun _ => ⟨(xi, ra1), ⟨a1, none, hcellL, (by rw [hlocL, hxi]; simp), hra1.mono hqL.xN.cells⟩, ra, g, a1, hgadL,
          hra.mono hq.xN.cells, hUn, (by rw [hlocL, hxi]; simp)⟩, fun h => absurd h.2 hcnt⟩,
        .inl ⟨(xi, ra1), addM, a1, ⟨a1, none, hcellL, by rw [hlocL, hxi]; simp, hra1.mono hqL.xN.cells⟩,
          fun i hi => freeIn_unannotates hUn hi, (Unannotates.lit hUn).1,
          by rw [hlocL]; exact congrArg (· ++ [(a1, none)]) haddM,
          by rw [← haddM]; exact hxi, hra1.mono hqL.xN.cells, fun _ => Nat.le_of_not_lt hcnt⟩, fun _ q hq' => ?_,
          fun m hm => ?_⟩
      · obtain ⟨_, _, hc, -, -⟩ := hq'
        rw [hcellL] at hc
        have hq1 : xi = q.1 := by simpa using hc
        have h1 : xi.val = ckM.en.locals.val.length := hxi
        obtain ⟨added, hadd⟩ := hqM.locals
        rw [← hq1, h1, hadd, List.length_append]
        omega
      simp only [Option.some.injEq] at hm
      subst hm
      exact ⟨uM, hqL.lvl hevM⟩

private theorem former_binder_err {ck : check.Checker} {np count : Usize} {first : Bool}
    {params : alloc.vec.Vec U32} {ty1 a b : U32} {il : Option U32} {s1 : FormerBinderResult}
    (hs1 : formerBinderRun ck np first params ty1 count il a b = Result.ok s1) :
    ∀ r0 c0, s1 = .inr (r0, c0) → ∃ e, r0 = .Err e := by
  unfold formerBinderRun at hs1
  intro r0 c0 hs1eq
  rw [hs1eq] at hs1
  unwind hs1
  all_goals
    first
      | (have hq := Result.ok_injective hs1
         simp only [Sum.inr.injEq, Prod.mk.injEq] at hq
         obtain ⟨rfl, -⟩ := hq
         exact ⟨_, rfl⟩)
      | (have hq := Result.ok_injective hs1
         simp at hq)

local macro "former_tele_clean_post% " Δ:term:max ck:term:max ty1:term:max count:term:max
    params:term:max first:term:max np:term:max G':term:max xs:term:max tyF:term:max ckF:term:max qs:term:max : term => `(
  (∀ F, (∀ i, F i → i < ($ck).en.locals.val.length) → LocalsScoped ($ck).en.t.scope ($ck).en.locals.val F →
    RawScoped ($ck).en.t.scope $ty1 F → ($first = false → ($params).val.length ≤ ($np).val) →
    ($first = false → ParamsAhead ($ck).en.t.scope ($ck).en.locals F (($params).val.drop ($count).val)) →
    TeleScoped F $qs ∧ LocalsScoped ($ckF).en.t.scope ($ckF).en.locals.val (addQs F $qs) ∧
    RawScoped ($ckF).en.t.scope $tyF (addQs F $qs) ∧
    ((∀ i, F i → ∃ ty, ($ck).en.locals.val[i]? = some (ty, none)) →
    TeleStepsClean (engineWorld ($ckF).en) ($G').locals $Δ (termCell ($ckF).en.t.scope)
      $ty1 $xs $tyF)))

local macro "former_tele_lit_post% " rows:term:max ck:term:max ty1:term:max first:term:max
    tyF:term:max ckF:term:max qs:term:max : term => `(
  ($first = true → ∀ F, (∀ i, F i → i < ($ck).en.locals.val.length) →
    LocalsScoped ($ck).en.t.scope ($ck).en.locals.val F → LocalsLit ($ck).en.t.scope ($ck).en.locals.val F →
    RawScoped ($ck).en.t.scope $ty1 F → RawLit ($ck).en.t.scope $ty1 →
    (∀ n d, $rows n = some d → ∀ root ∈ declRoots d, RawLit ($ck).en.t.scope root) →
    (∀ q ∈ $qs, ¬ RawHasLit strGate q.2) ∧ LocalsLit ($ckF).en.t.scope ($ckF).en.locals.val (addQs F $qs) ∧
    RawLit ($ckF).en.t.scope $tyF))

local macro "former_tele_scoped_post% " rows:term:max Δ:term:max ck:term:max ty1:term:max
    count:term:max params:term:max first:term:max np:term:max G':term:max xs:term:max tyF:term:max
    ckF:term:max : term => `(
  ∃ qs, List.Forall₂ (VarOK ($ckF).en.t.scope ($ckF).en.locals) (($xs).map (·.1)) qs ∧
    (∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), ($np).val ≤ ($count).val + k' → k < k' →
      (qs[k]'hk).1.val < (qs[k']'hk').1.val) ∧
    (∀ k' (hk' : k' < qs.length), ($np).val ≤ ($count).val + k' →
      ($ck).en.locals.val.length ≤ (qs[k']'hk').1.val) ∧
    ValueFree ($ckF).en.locals qs ∧
    (former_tele_clean_post% $Δ $ck $ty1 $count $params $first $np $G' $xs $tyF $ckF qs) ∧
    (former_tele_lit_post% $rows $ck $ty1 $first $tyF $ckF qs))

local macro "former_tele_post% " out:term:max rows:term:max G:term:max Δ:term:max ck:term:max ty1:term:max count:term:max params:term:max first:term:max np:term:max : term => `(
  match (generalizing := false) ($out) with
  | .inl (cnt, tyF, ilF, ckF, pF) => ∃ G' xs, QuotePost $rows $G $Δ ($ck).en ckF.en G' ∧
      TeleSteps (engineWorld ckF.en) G'.locals $Δ (termCell ckF.en.t.scope) $ty1 xs tyF ∧
      cnt.val = ($count).val + xs.length ∧ (∃ u, LvlEval (arenaCell ckF.en.t.u.levels) ilF u) ∧
      (∃ pqs', OpenedRun ckF.en.t.scope ckF.en.locals pF.val pqs') ∧
      (($first = false ∨ ($np).val ≤ ($count).val) → pF = $params) ∧
      ($first = true → ($count).val ≤ ($np).val →
        pF.val.length = ($params).val.length + min (($np).val - ($count).val) xs.length) ∧
      ($params).val <+: pF.val ∧
      GadgetsInv ckF.en.t $rows ckF.gadgets ∧ (∀ g, ($ck).gadgets = some g → ckF.gadgets = some g) ∧
      (∀ k (hk : k < xs.length),
        BinderFact (engineWorld ckF.en) G'.locals $Δ ckF.en ckF.gadgets pF ($np).val (($count).val + k) (xs[k]'hk)) ∧
      (∀ k (hk : k < xs.length), BinderPolarity (engineWorld ckF.en) G'.locals $Δ ckF.en ckF.gadgets $first ($np).val
        (($count).val + k) (xs[k]'hk)) ∧
      (former_tele_scoped_post% $rows $Δ $ck $ty1 $count $params $first $np G' xs tyF ckF)
  | .inr q => ∃ e, q.1 = .Err e)

private theorem former_tele_stop {ck : check.Checker} {np count : Usize} {first : Bool}
    {params : alloc.vec.Vec U32} {ty1 : U32} {il : Option U32}
    {out : (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32) ⊕
      (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32)}
    {G : Ghost} {Δ : Ctx} {n : expr_ast.Node} {pqs : List (U32 × RawTerm)}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hcell : termCell ck.en.t.scope ty1.val = some n) (hnotPi : ∀ a b, n ≠ .Pi a b)
    (hparams : OpenedRun ck.en.t.scope ck.en.locals params.val pqs)
    (hil : ∀ m, il = some m → ∃ u, LvlEval (arenaCell ck.en.t.u.levels) m u)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (hC : (do
      let i ← lift (core.option.Option.unwrap_or il 0#u32)
      Result.ok (.inl (count, ty1, i, ck, params))) = Result.ok out) :
    former_tele_post% out rows G Δ ck ty1 count params first np := by
  obtain ⟨i1, hi1, hD⟩ := bind_eq_ok hC
  cases Result.ok_injective hD
  refine ⟨G, [], QuotePost.refl hinv ho, .stop hcell hnotPi, by simp, ?_, ⟨pqs, hparams⟩,
    fun _ => rfl, fun _ _ => by simp, List.prefix_refl _, hgI, fun _ h => h, fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp),
    [], .nil,
    fun _ _ _ hk' => absurd hk' (by simp), fun _ hk' => absurd hk' (by simp), fun _ hq => (by cases hq),
    fun F _ hL hR _ _ => ⟨trivial, by rw [addQs_nil]; exact hL,
      by rw [addQs_nil]; exact hR, fun _ => .stop hcell hnotPi⟩,
    fun _ F _ _ hLL _ hRL _ => ⟨fun _ hq => (by cases hq), by rw [addQs_nil]; exact hLL, hRL⟩⟩
  cases il with
  | none =>
    simp only [lift, core.option.Option.unwrap_or] at hi1
    cases Result.ok_injective hi1
    exact ⟨_, .zero ho.levels.zeroAt0⟩
  | some _ =>
    simp only [lift, core.option.Option.unwrap_or] at hi1
    cases Result.ok_injective hi1
    exact hil _ rfl


/-- `inductive::type_former_telescope` loop (`inductive.rs:1417-1451`): an accepted walk peels Π
binders off the reduct of a type former, binding the parameters (fresh checked locals for the first
family, the first family's locals for the others) and the indices (fresh locals) and reducing each
instantiated body; it stops at a reduct that is not a Π node. -/
theorem former_tele_loop_ok :
    ∀ (ck : check.Checker) (ty : U32) (np : Usize) (first : Bool) (params : alloc.vec.Vec U32) (ty1 : U32)
      (count : Usize) (il : Option U32)
      (out : _root_.Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
        ((core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker ×
          alloc.vec.Vec U32)),
      inductive.type_former_telescope_loop ck ty np first params ty1 count il = Result.ok out →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        ty1.val < termLen ck.en.t.scope → count.val ≤ ck.en.locals.val.length →
        ∀ pqs, OpenedRun ck.en.t.scope ck.en.locals params.val pqs →
        (first = false → ValueFree ck.en.locals pqs) →
        (first = true → count.val ≤ np.val → params.val.length = count.val) →
        (∀ m, il = some m → ∃ u, LvlEval (arenaCell ck.en.t.u.levels) m u) →
        GadgetsInv ck.en.t rows ck.gadgets →
        former_tele_post% out rows G Δ ck ty1 count params first np := by
  partial_induct inductive.type_former_telescope_loop
  intro loop ih ck ty np first params ty1 count il out h0 G Δ hinv ho hty1 hcount pqs hparams hnone0 hlen0 hil hgI
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h0
  obtain ⟨nv, hview, hC⟩ := bind_eq_ok h0
  obtain ⟨rty, hrty⟩ := ho.decodes hty1
  obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrty
  have hnv := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
  split at hC
  · rename_i a b
    subst n
    obtain ⟨ra, rb, hrpi, hra, hrb⟩ := raw_inv hcell hrty
    obtain ⟨s1, hs1, hD⟩ := bind_eq_ok hC
    have hrBinder : formerBinderRun ck np first params ty1 count il a b = Result.ok s1 := hs1
    have hdom := former_binder_ok hinv ho hra hparams hlen0 hil hgI hrBinder
    have hdomErr := former_binder_err hrBinder
    revert hD
    cases s1 with
    | inr p =>
      intro hD
      obtain ⟨r0, c0⟩ := p
      obtain ⟨e0, rfl⟩ := hdomErr r0 c0 rfl
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hD
      cases Result.ok_injective hD
      exact ⟨_, rfl⟩
    | inl t =>
      intro hD
      obtain ⟨ck1, params1, il1, b1, x⟩ := t
      obtain ⟨G1, hq1, hloc1, rfl, hx1, ⟨pqs1, hp1⟩, hkeep1, hpush1, hgI1, hmono1, hbf1, hpol1, hnew1, hfresh1, hil1⟩ :=
        hdom _ _ _ _ _ rfl
      obtain ⟨s2, hs2', hK⟩ := bind_eq_ok hD
      obtain ⟨⟨ty2, t1⟩, hsub, hL⟩ := bind_eq_ok hs2'
      obtain ⟨rx, hrx⟩ := hq1.outer.decodes hx1
      obtain ⟨hq2, hr2⟩ := subst_post hq1.inv hq1.outer hloc1
        (hrb.mono hq1.xN.cells) hrx hsub
      obtain ⟨⟨r2, ck2⟩, hwh, hM⟩ := bind_eq_ok hL
      cases r2 with
      | Err _ =>
        have hs2eq := (Result.ok_injective hM).symm
        subst hs2eq
        obtain ⟨s3, hs3', hO⟩ := bind_eq_ok hK
        have hs3eq := (Result.ok_injective hs3').symm
        subst hs3eq
        cases Result.ok_injective hO
        exact ⟨_, rfl⟩
      | Ok val =>
        obtain ⟨count1, hc1, hM'⟩ := bind_eq_ok hM
        have hs2eq := (Result.ok_injective hM').symm
        subst hs2eq
        obtain ⟨s3, hs3', hO⟩ := bind_eq_ok hK
        have hs3eq := (Result.ok_injective hs3').symm
        subst hs3eq
        have hJ : loop ck2 ty np first params1 val count1 il1 = Result.ok out := hO
        have hty2 : ty2.val < termLen t1.scope := by
          obtain ⟨n0, hc0⟩ := rtd_cell hr2
          exact termCell_some_lt hq2.outer.store.terms.store.packed hc0
        obtain ⟨G2, hq3, hck2, hlt2, hcert, hclw, hlitw, -⟩ := checker_whnf_ok
          (ck := { ck1 with en := { ck1.en with t := t1 } }) (ck' := ck2) (e := ty2) (w := val)
          hq2.inv hq2.outer hty2 hwh
        have hgad2 : ck2.gadgets = ck1.gadgets := (congrArg check.Checker.gadgets hck2).trans rfl
        have hq13 := (hq1.trans hq2).trans hq3
        have hroom : count.val < ck1.en.locals.val.length := by
          rcases hnew1 with ⟨_, added, _, _, _, _, heq, _⟩ | ⟨_, _, hget⟩
          · rw [heq, List.length_append, List.length_append, List.length_singleton]
            omega
          · obtain ⟨extra, heq⟩ := hq1.locals
            have hlt := (List.getElem?_eq_some_iff.mp hget).1.trans_le hparams.length_le
            rw [heq, List.length_append]
            omega
        have hc1v : count1.val = count.val + 1 := by
          rw [← Result.ok_injective hc1]
          exact Leap.Refinement.Models.usize_wrapping_succ_val count hroom (alloc.vec.Vec.len_ineq _)
        have hcount2 : count1.val ≤ ck2.en.locals.val.length := by
          obtain ⟨extra, heq⟩ := (hq2.trans hq3).locals
          rw [heq, List.length_append, hc1v]
          omega
        have hrec := ih ck2 ty np first params1 val count1 il1 out hJ G2 Δ hq3.inv hq3.outer
          hlt2 hcount2 pqs1 (hp1.grow (hq2.trans hq3).xN (hq2.trans hq3).locals)
          (fun hf => by
            have hpq : pqs1 = pqs := forall₂_varOK_functional hp1.1
              (by rw [hkeep1 (.inl hf)]; exact (hparams.grow hq1.xN hq1.locals).1)
            rw [hpq]
            exact (hnone0 hf).grow (hq1.trans (hq2.trans hq3)).locals fun q hq => by
              obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
              exact hv.lt_len)
          (fun hf hle => by
            rw [hpush1 hf (by omega), List.length_append, hlen0 hf (by omega)]
            simp [hc1v])
          (fun m hm => by obtain ⟨u, hu⟩ := hil1 m hm; exact ⟨u, (hq2.trans hq3).lvl hu⟩)
          (by rw [hgad2]; exact hgI1.mono (hq2.trans hq3).xN (hq2.trans hq3).xL)
        cases out with
        | inr _ => exact hrec
        | inl q =>
          obtain ⟨cnt, tyF, ilF, ckF, pF⟩ := q
          obtain ⟨G3, xs, hq4, hts, hcnt, hlv, hpF, hkeepF, hlenF, hpreF, hgIF, hmonoF, hbfs, hpols, qs', hqs', hpw', hfr',
            hnone', hsc', hlit'⟩ := hrec
          have hall := hq13.trans hq4
          have hpre1 : params.val <+: params1.val := by
            by_cases hlt : count.val < np.val
            · cases first with
              | true => rw [hpush1 rfl hlt]; exact List.prefix_append _ _
              | false => rw [hkeep1 (.inl rfl)]
            · rw [hkeep1 (.inr (Nat.le_of_not_lt hlt))]
          have hq1F := (hq2.trans hq3).trans hq4
          obtain ⟨q0, hv0, -⟩ := id hbf1
          have h12 := (hq2.trans hq3).locals
          have h02 := hq13.locals
          have hv0F := hv0.grow hq1F.xN hq1F.locals
          have qnone : ∃ ty, ck1.en.locals.val[q0.1.val]? = some (ty, none) := by
            rcases hnew1 with ⟨q, added, tyl, hvq, -, -, hlocq, hq1v, -, -⟩ | ⟨hf0, -, hxc⟩
            · obtain rfl := VarOK.functional hvq hv0
              exact ⟨tyl, by rw [hlocq, hq1v]; simp⟩
            · obtain ⟨qp, hqp, hvp⟩ := List.Forall₂.mem_left hparams.1 (List.mem_of_getElem? hxc)
              obtain rfl := VarOK.functional (hvp.grow hq1.xN hq1.locals) hv0
              obtain ⟨tyq, valq, -, hlq, -⟩ := hvp
              obtain ⟨add, hadd⟩ := hq1.locals
              exact ⟨tyq, by rw [hadd, getElem?_append_of_some hlq, hnone0 hf0 _ hqp _ _ hlq]⟩
          refine ⟨G3, (x, a) :: xs, hall, ?_, ?_, hlv, hpF, fun h => ?_, fun hf hle => ?_, hpre1.trans hpreF,
            hgIF, fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact hmono1 g0 h0), fun k hk => ?_, fun k hk => ?_, q0 :: qs', .cons hv0F hqs', fun k k' hk hk' hnk hkk => ?_, fun k' hk' hnk => ?_,
            fun q hq ty' val' hl => ?_, fun F nativeAuthorizedFrame hL hR hPl hPA => ?_,
            fun hfirst F nativeAuthorizedFrame hL hLL hR hRL hrows => ?_⟩
          · exact .pi (hall.xN.cells _ _ hcell) (hrb.mono hall.xN.cells) (hrx.mono ((hq2.trans hq3).trans hq4).xN.cells)
              (hr2.mono (hq3.trans hq4).xN.cells) (hcert.imp id (·.mono hq4.wx hq4.ghost.locals)) hts
          · rw [hcnt, hc1v]
            simp
            omega
          · rw [hkeepF (h.imp id (fun h' => by omega)), hkeep1 h]
          · by_cases hlt : count.val < np.val
            · rw [hlenF hf (by omega), hpush1 hf hlt]
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.min_def]
              split <;> split <;> omega
            · have hnp : np.val ≤ count.val := Nat.le_of_not_lt hlt
              rw [hkeepF (.inr (by omega)), hkeep1 (.inr hnp)]
              simp only [List.length_cons, Nat.min_def]
              split <;> omega
          · cases k with
            | zero =>
              simpa using hbf1.mono hq1F.wx hq1F.ghost.locals hq1F.xN hq1F.locals hpreF
                (fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact h0))
            | succ k =>
              have h1 := hbfs k (by simpa using hk)
              rw [show count1.val + k = count.val + (k + 1) by omega] at h1
              simpa using h1
          · cases k with
            | zero =>
              simpa using hpol1.mono hq1F.wx hq1F.ghost.locals hq1F.xN hq1F.locals
                (fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact h0))
            | succ k =>
              have h1 := hpols k (by simpa using hk)
              rw [show count1.val + k = count.val + (k + 1) by omega] at h1
              simpa using h1
          · cases k' with
            | zero => omega
            | succ j =>
              have hj : j < qs'.length := by simpa using hk'
              cases k with
              | zero =>
                have hf := hfr' j hj (by omega)
                have hl := hv0.lt_len
                obtain ⟨ad, had⟩ := h12
                have : ck1.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [had]; simp
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                omega
              | succ i =>
                simpa using hpw' i j (by simpa using hk) hj (by omega) (by omega)
          · cases k' with
            | zero =>
              exact hfresh1 (by omega) q0 hv0
            | succ j =>
              have hf := hfr' j (by simpa using hk') (by omega)
              obtain ⟨ad, had⟩ := h02
              have : ck.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [had]; simp
              simp only [List.getElem_cons_succ]
              omega
          · -- the bound locals carry no value
            rcases List.mem_cons.mp hq with rfl | hq
            · obtain ⟨ty, hty⟩ := qnone
              obtain ⟨add, hadd⟩ := hq1F.locals
              rw [hadd, getElem?_append_of_some hty] at hl
              cases hl
              rfl
            · exact hnone' q hq ty' val' hl
          · -- Scope the bound local, the instantiated body and its reduct.
            have hpi : ∀ i, FreeIn i (.pi ra rb) → F i.val := by rw [← hrpi]; exact hR.of_raw hrty
            have hl01 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := hq1.locals_le
            have hq0lt : q0.1.val < ck1.en.locals.val.length := hv0.lt_len
            have hF1 : ∀ i, (F i ∨ i = q0.1.val) → i < ck1.en.locals.val.length := fun i hi => by
              rcases hi with hi | rfl
              · exact lt_of_lt_of_le (nativeAuthorizedFrame i hi) hl01
              · exact hq0lt
            obtain ⟨hq0F, hL1, hPA1⟩ : (∀ i, FreeIn i q0.2 → F i.val) ∧
                LocalsScoped ck1.en.t.scope ck1.en.locals.val (fun i => F i ∨ i = q0.1.val) ∧
                (first = false → ParamsAhead ck1.en.t.scope ck1.en.locals (fun i => F i ∨ i = q0.1.val)
                  (params1.val.drop count1.val)) := by
              rcases hnew1 with ⟨q, added, tyl, hvq, hfq, -, hlocq, hq1v, htyl, hnpc⟩ | ⟨hf0, hc0, hxc⟩
              · obtain rfl := VarOK.functional hvq hv0
                have hqF : ∀ i, FreeIn i q.2 → F i.val := fun i hi => hpi i (.inl (hfq i hi))
                have hpush := ((hL.grow hq1.xN ⟨added, rfl⟩ nativeAuthorizedFrame).push (ty := tyl)
                  (fun i hi => by have := nativeAuthorizedFrame i hi; simp; omega) ⟨q.2, htyl, hqF⟩)
                rw [← hlocq, ← hq1v] at hpush
                refine ⟨hqF, hpush, fun hf => ?_⟩
                rw [hkeep1 (.inr (hnpc hf)), List.drop_eq_nil_of_le (by have := hPl hf; have := hnpc hf; omega)]
                trivial
              · have hPA0 := hPA hf0
                rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hxc).1,
                  (List.getElem?_eq_some_iff.mp hxc).2] at hPA0
                obtain ⟨qp, hvqp, hqty, hPArest⟩ := hPA0
                obtain rfl := VarOK.functional (hvqp.grow hq1.xN hq1.locals) hv0
                obtain ⟨tyq, valq, -, hlq, hrq⟩ := hvqp
                obtain ⟨hRty, hval⟩ := hqty tyq valq hlq
                have hqF : ∀ i, FreeIn i qp.2 → F i.val := fun i hi => (hRty.of_raw hrq i hi).1
                have hqlt : qp.1.val < ck.en.locals.val.length := (List.getElem?_eq_some_iff.mp hlq).1
                have hF0 : ∀ i, (F i ∨ i = qp.1.val) → i < ck.en.locals.val.length := fun i hi => by
                  rcases hi with hi | rfl
                  · exact nativeAuthorizedFrame i hi
                  · exact hqlt
                refine ⟨hqF, (hL.add hlq hRty hval).grow hq1.xN hq1.locals hF0, fun _ => ?_⟩
                rw [hkeep1 (.inl hf0), hc1v]
                exact hPArest.grow hq1.xN hq1.locals
            have hrx0 : rx = .free q0.1 := by
              obtain ⟨-, -, hc0, -, -⟩ := hv0
              exact RawTermDenotes.functional hrx (.free hc0)
            have hR2 : RawScoped t1.scope ty2 (fun i => F i ∨ i = q0.1.val) := ⟨_, hr2, fun i hi => by
              rcases freeIn_substBlock hi with h | ⟨a', ha', h⟩
              · exact .inl (hpi i (.inr h))
              · simp only [List.mem_singleton] at ha'
                subst ha'
                rw [hrx0] at h
                simp only [FreeIn] at h
                exact .inr (by rw [h])⟩
            have hRv := hq3.scoped hclw hlt2 (fun i hi => lt_of_lt_of_le (hF1 i hi) hq2.locals_le)
              (hL1.grow hq2.xN hq2.locals hF1) hR2
            have hq23 := hq2.trans hq3
            obtain ⟨hT', hLF, hRF, hTSC⟩ := hsc' _
              (fun i hi => lt_of_lt_of_le (hF1 i hi) hq23.locals_le)
              (hL1.grow hq23.xN hq23.locals hF1) hRv (fun hf => by rw [hkeep1 (.inl hf)]; exact hPl hf)
              (fun hf => (hPA1 hf).grow hq23.xN hq23.locals)
            refine ⟨⟨hq0F, hT'⟩, by rw [← addQs_cons_eq]; exact hLF,
              by rw [← addQs_cons_eq]; exact hRF, ?_⟩
            intro free
            have free1 : ∀ i, F i ∨ i = q0.1.val → ∃ ty, ck1.en.locals.val[i]? = some (ty, none) := by
              rintro i (hi | rfl)
              · obtain ⟨ty, hit⟩ := free i hi
                obtain ⟨_, eq⟩ := hq1.locals
                exact ⟨ty, by rw [eq, getElem?_append_of_some hit]⟩
              · exact qnone
            have free2 : ∀ i, F i ∨ i = q0.1.val → ∃ ty, ck2.en.locals.val[i]? = some (ty, none) := by
              intro i hi
              obtain ⟨ty, hit⟩ := free1 i hi
              obtain ⟨_, eq⟩ := hq23.locals
              exact ⟨ty, by rw [eq, getElem?_append_of_some hit]⟩
            refine .pi (hall.xN.cells _ _ hcell) (hrb.mono hall.xN.cells) (hrx.mono ((hq2.trans hq3).trans hq4).xN.cells)
              (hr2.mono (hq3.trans hq4).xN.cells) ?_ (hTSC free2)
            rcases hcert with h | h
            · exact .inl h
            · by_cases same : val = ty2
              · exact .inl same
              have shape := former_redex hq2.outer.store.terms.store hwh same h (fun _ hc => hq3.xN.cells _ _ hc) hR2 free1
              refine .inr ⟨h.mono hq4.wx hq4.ghost.locals, shape.grow (hq3.trans hq4).xN,
                fun V U S' F' ext grow => hclw V U S' F' (hq4.wx.trans ext)
                  (fun c l v h => grow c l v (hq4.ghost.locals c l v h))⟩
          · -- the bound local, the instantiated body and its reduct hold no string literal
            have hpiL : ¬ RawHasLit strGate (.pi ra rb) := by rw [← hrpi]; exact hRL.of_raw hrty
            rcases hnew1 with ⟨q, added, tyl, hvq, hfq, hlitq, hlocq, hq1v, htyl, -⟩ | ⟨hf0, -, -⟩
            swap
            · rw [hfirst] at hf0; cases hf0
            obtain rfl := VarOK.functional hvq hv0
            have hq0L : ¬ RawHasLit strGate q.2 := fun h => hpiL (.inl (hlitq h))
            have hpi : ∀ i, FreeIn i (.pi ra rb) → F i.val := by rw [← hrpi]; exact hR.of_raw hrty
            have hqF : ∀ i, FreeIn i q.2 → F i.val := fun i hi => hpi i (.inl (hfq i hi))
            have hF1 : ∀ i, (F i ∨ i = q.1.val) → i < ck1.en.locals.val.length := fun i hi => by
              rcases hi with hi | rfl
              · exact lt_of_lt_of_le (nativeAuthorizedFrame i hi) hq1.locals_le
              · exact hv0.lt_len
            have hL1 := (hL.grow hq1.xN ⟨added, rfl⟩ nativeAuthorizedFrame).push (ty := tyl)
              (fun i hi => by have := nativeAuthorizedFrame i hi; simp; omega) ⟨q.2, htyl, hqF⟩
            have hLL1 := (hLL.grow hq1.xN ⟨added, rfl⟩ nativeAuthorizedFrame).push (ty := tyl) ⟨q.2, htyl, hq0L⟩
            rw [← hlocq, ← hq1v] at hL1 hLL1
            have hrx0 : rx = .free q.1 := by
              obtain ⟨-, -, hc0, -, -⟩ := hv0
              exact RawTermDenotes.functional hrx (.free hc0)
            have hR2 : RawScoped t1.scope ty2 (fun i => F i ∨ i = q.1.val) := ⟨_, hr2, fun i hi => by
              rcases freeIn_substBlock hi with h | ⟨a', ha', h⟩
              · exact .inl (hpi i (.inr h))
              · simp only [List.mem_singleton] at ha'
                subst ha'
                rw [hrx0] at h
                simp only [FreeIn] at h
                exact .inr (by rw [h])⟩
            have hRL2 : RawLit t1.scope ty2 := ⟨_, hr2, fun h => hpiL (.inr (RawHasLit.substBlock
              (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rw [hrx0]; exact id) h))⟩
            have hRv := hq3.scoped hclw hlt2 (fun i hi => lt_of_lt_of_le (hF1 i hi) hq2.locals_le)
              (hL1.grow hq2.xN hq2.locals hF1) hR2
            have hq23 := hq2.trans hq3
            have hrows2 : ∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck2.en.t.scope root :=
              fun n d hd root hroot => (hrows n d hd root hroot).mono (hq1.trans hq23).xN
            have hW2 := litWorld_of_rows hq3.outer.env hrows2
            have hL2 := hL1.grow hq23.xN hq23.locals hF1
            have hLL2 := hLL1.grow hq23.xN hq23.locals hF1
            have hT2 := litTable_of_locals hq3.inv hW2 hL2 hLL2
            have hty2L : LitTerm (engineWorld ck2.en) strGate (fun i => F i ∨ i = q.1.val) ty2 :=
              RawLit.litTerm (hR2.mono hq3.xN fun _ h => h) (hRL2.mono hq3.xN)
            have hvL := hlitw (engineWorld ck2.en) G2.locals _ (WorldExtends.refl _) (fun _ _ _ h => h)
              (LitWorld.mono (fun _ h => h.elim) hW2) hT2 hty2L
            obtain ⟨rv, hrv⟩ := hq3.outer.decodes hlt2
            have hRLv : RawLit ck2.en.t.scope val := RawLit.of_litTerm hrv hvL
            obtain ⟨hqs'L, hLLF, hRLF⟩ := hlit' hfirst _ (fun i hi => lt_of_lt_of_le (hF1 i hi) hq23.locals_le)
              hL2 hLL2 hRv hRLv (fun n d hd root hroot => (hrows2 n d hd root hroot).mono (TermArenasExtend.refl _))
            refine ⟨fun q hq => ?_, by rw [← addQs_cons_eq]; exact hLLF, hRLF⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hq0L
            · exact hqs'L q hq
  · rename_i nonPi
    have hnotPi := former_not_pi ho.store.terms.store hview hcell nonPi
    exact former_tele_stop (np := np) (first := first) hinv ho hcell hnotPi hparams hil hgI hC

/-- The locals a former's telescope binds are opened in order: binders at or past the parameters are
ordered after every earlier binder, and the parameter binders are the parameters' locals, which are
opened in order. -/
theorem former_pairwise {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine} {gs : Option inductive.Gadgets}
    {params : alloc.vec.Vec U32}
    {np : Nat} {xs : List (U32 × U32)} {qs pqs : List (U32 × RawTerm)}
    (hqs : List.Forall₂ (VarOK en.t.scope en.locals) (xs.map (·.1)) qs)
    (hp : OpenedRun en.t.scope en.locals params.val pqs)
    (hbfs : ∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk))
    (hpw : ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), np ≤ k' → k < k' →
      (qs[k]'hk).1.val < (qs[k']'hk').1.val) :
    ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val := by
  intro k k' hk hk' hkk
  by_cases hn : np ≤ k'
  · exact hpw k k' hk hk' hn hkk
  have hlen : qs.length = xs.length := by simpa using hqs.length_eq.symm
  have hpar : ∀ j (hj : j < qs.length), j < np → ∃ (hjp : j < pqs.length), (qs[j]'hj).1 = (pqs[j]'hjp).1 := by
    intro j hj hjn
    have hjx : j < xs.length := hlen ▸ hj
    obtain ⟨q, -, hpk, -⟩ := hbfs j hjx
    have hpj := hpk hjn
    have hjl : j < params.val.length := (List.getElem?_eq_some_iff.mp hpj).1
    have hpl : params.val.length = pqs.length := hp.1.length_eq
    have hjp : j < pqs.length := hpl ▸ hjl
    have hv1 : VarOK en.t.scope en.locals (xs[j]'hjx).1 (qs[j]'hj) := by
      have := (List.forall₂_iff_get.mp hqs).2 j (by simpa using hjx) hj
      simpa using this
    have hv2 : VarOK en.t.scope en.locals (params.val[j]'hjl) (pqs[j]'hjp) := by
      have := (List.forall₂_iff_get.mp hp.1).2 j hjl hjp
      simpa using this
    have hpe : params.val[j]'hjl = (xs[j]'hjx).1 := by
      rw [List.getElem?_eq_getElem hjl] at hpj; exact Option.some.inj hpj
    rw [hpe] at hv2
    exact ⟨hjp, VarOK.idx_eq hv1 hv2 (TermArenasExtend.refl _)⟩
  obtain ⟨hkp, hq⟩ := hpar k hk (by omega)
  obtain ⟨hkp', hq'⟩ := hpar k' hk' (by omega)
  rw [hq, hq']
  exact List.pairwise_iff_getElem.mp hp.2 k k' hkp hkp' hkk


/-- `inductive::type_former_telescope` (`inductive.rs:1407-1451`): the type former reduces to a
reduct whose telescope walk ends at a non-Π reduct after `cnt` peels. -/
theorem former_tele_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty : U32} {np : Usize} {first : Bool}
    {params params' : alloc.vec.Vec U32} {cnt : Usize} {tyF il : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hty : ty.val < termLen ck.en.t.scope) {pqs : List (U32 × RawTerm)}
    (hparams : OpenedRun ck.en.t.scope ck.en.locals params.val pqs) (hfst0 : first = true → params.val = [])
    (hnone0 : first = false → ValueFree ck.en.locals pqs)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.type_former_telescope ck ty np first params = Result.ok (.Ok (cnt, tyF, il), ck', params')) :
    ∃ G' w xs, QuotePost rows G Δ ck.en ck'.en G' ∧
      (w = ty ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ ty w) ∧
      TeleSteps (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) w xs tyF ∧
      cnt.val = xs.length ∧ (∃ u, LvlEval (arenaCell ck'.en.t.u.levels) il u) ∧
      (∃ pqs', OpenedRun ck'.en.t.scope ck'.en.locals params'.val pqs' ∧
        (first = true → RawScoped ck.en.t.scope ty (fun _ => False) → TeleScoped (fun _ => False) pqs') ∧
        (first = true → ValueFree ck'.en.locals pqs') ∧
        (first = true → RawScoped ck.en.t.scope ty (fun _ => False) → RawLit ck.en.t.scope ty →
          (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck.en.t.scope root) →
          ∀ q ∈ pqs', ¬ RawHasLit strGate q.2)) ∧
      (first = false → params' = params) ∧
      (first = true → params'.val.length = params.val.length + min np.val xs.length) ∧
      params.val <+: params'.val ∧
      GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
      (∀ k (hk : k < xs.length),
        BinderFact (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets params' np.val k (xs[k]'hk)) ∧
      (∀ k (hk : k < xs.length),
        BinderPolarity (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets first np.val k (xs[k]'hk)) ∧
      ∃ qs, List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) (xs.map (·.1)) qs ∧
        (∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' →
          (qs[k]'hk).1.val < (qs[k']'hk').1.val) ∧
        ValueFree ck'.en.locals qs ∧
        (RawScoped ck.en.t.scope ty (fun _ => False) →
          (first = false → params.val.length ≤ np.val) →
          (first = false → ParamsAhead ck.en.t.scope ck.en.locals (fun _ => False) params.val) →
          (w = ty ∨ (WhnfCert (engineWorld ck'.en) G'.locals Δ ty w ∧
            FormerRedex (termCell ck'.en.t.scope) ty ∧
            (∀ V U S' F', WorldExtends (engineWorld ck'.en) V → LocalTable.Grows G'.locals U →
              CleanWorld V U Δ.context S' F' → CleanTerm V S' F' ty → CleanTerm V S' F' w))) ∧
          TeleStepsClean (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope)
            w xs tyF ∧
          RawScoped ck'.en.t.scope tyF (addQs (fun _ => False) qs) ∧
          (first = true → ParamsAhead ck'.en.t.scope ck'.en.locals (fun _ => False) params'.val)) := by
  unfold inductive.type_former_telescope at h
  obtain ⟨⟨r0, ck1⟩, hw, hA⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective hA)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq1, hck1, hlt, hc, hclw, hlitw, -⟩ := checker_whnf_ok hinv ho hty hw
    have hg1 : ck1.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hck1).trans rfl
    obtain ⟨s, hs, hB⟩ := bind_eq_ok hA
    have hrec := former_tele_loop_ok ck1 ty np first params w 0#usize none s hs G1 Δ hq1.inv hq1.outer
      hlt (Nat.zero_le _) pqs (hparams.grow hq1.xN hq1.locals)
      (fun hf => (hnone0 hf).grow hq1.locals fun q hq => by
        obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
        exact hv.lt_len)
      (fun hf _ => by rw [hfst0 hf]; rfl) (fun _ hm => by cases hm) (by rw [hg1]; exact hgI.mono hq1.xN hq1.xL)
    cases s with
    | inr p =>
      cases Result.ok_injective hB
      obtain ⟨_, he⟩ := hrec
      cases he
    | inl t =>
      obtain ⟨c0, t1, i0, c, p0⟩ := t
      simp only at hB
      obtain ⟨G2, xs, hq2, hts, hcnt, hlv, hpF, hkeep, hlen, hpre, hgIF, hmonoF, hbfs, hpols, qs, hqs, hpw, -, hvfq, hsc, hlitL⟩ := hrec
      have hB' := Result.ok_injective hB
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hB'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := hB'
      obtain ⟨pqs', hp'⟩ := hpF
      -- the first family's parameters are the first binders of its type's telescope
      have hpq : first = true → p0.val = (xs.map (·.1)).take np.val ∧ pqs' = qs.take np.val := fun hf => by
        have hlen' : p0.val.length = min np.val xs.length := by
          have := hlen hf (Nat.zero_le _)
          rw [hfst0 hf] at this
          simpa using this
        have hpe : p0.val = (xs.map (·.1)).take np.val := by
          refine List.ext_getElem? fun k => ?_
          by_cases hk : k < min np.val xs.length
          · have hkx : k < xs.length := by omega
            obtain ⟨q, -, hk2, -⟩ := hbfs k hkx
            have hk3 : p0.val[k]? = some (xs[k]'hkx).1 := by simpa using hk2 (by simp; omega)
            rw [hk3]
            simp [show k < np.val by omega, hkx]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
        exact ⟨hpe, forall₂_varOK_functional hp'.1 (by rw [hpe]; exact forall₂_take' np.val hqs)⟩
      have hscP : first = true → RawScoped ck.en.t.scope ty (fun _ => False) →
          TeleScoped (fun _ => False) pqs' := fun hf hR => by
        have hRw : RawScoped ck1.en.t.scope w (fun _ => False) :=
          hq1.scoped hclw hlt (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hR
        have hT := (hsc (fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hRw
          (fun h => by rw [hf] at h; cases h) (fun h => by rw [hf] at h; cases h)).1
        rw [(hpq hf).2]
        exact hT.take np.val
      have hlitP : first = true → RawScoped ck.en.t.scope ty (fun _ => False) → RawLit ck.en.t.scope ty →
          (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck.en.t.scope root) →
          ∀ q ∈ pqs', ¬ RawHasLit strGate q.2 := fun hf hR hRL hrows => by
        have hRw : RawScoped ck1.en.t.scope w (fun _ => False) :=
          hq1.scoped hclw hlt (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hR
        have hrows1 : ∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck1.en.t.scope root :=
          fun n d hd root hroot => (hrows n d hd root hroot).mono hq1.xN
        have hW1 := litWorld_of_rows hq1.outer.env hrows1
        have hT1 := litTable_of_locals (F := fun _ => False) hq1.inv hW1 (fun _ _ _ _ h => h.elim)
          (fun _ _ _ _ h => h.elim)
        have hwL := hlitw (engineWorld ck1.en) G1.locals _ (WorldExtends.refl _) (fun _ _ _ h => h)
          (LitWorld.mono (fun _ h => h.elim) hW1) hT1 (RawLit.litTerm (hR.mono hq1.xN fun _ h => h) (hRL.mono hq1.xN))
        obtain ⟨rw1, hrw1⟩ := hq1.outer.decodes hlt
        obtain ⟨hqL, -, -⟩ := hlitL hf (fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ h => h.elim)
          (fun _ _ _ _ h => h.elim) hRw (RawLit.of_litTerm hrw1 hwL) hrows1
        intro q hq
        rw [(hpq hf).2] at hq
        exact hqL q (List.mem_of_mem_take hq)
      have hpwQ := former_pairwise hqs hp' (fun k hk => by simpa using hbfs k hk)
          (fun k k' hk hk' hnk hkk => hpw k k' hk hk' (by simpa using hnk) hkk)
      refine ⟨G2, w, xs, hq1.trans hq2, hc.imp id (·.mono hq2.wx hq2.ghost.locals), hts, by rw [hcnt]; simp, hlv,
        ⟨pqs', hp', hscP, fun hf q hq => hvfq q (by rw [(hpq hf).2] at hq; exact List.mem_of_mem_take hq), hlitP⟩,
        fun h => hkeep (.inl h), fun h => by simpa using hlen h (Nat.zero_le _), hpre,
        hgIF, fun g0 h0 => hmonoF g0 (by rw [hg1]; exact h0), fun k hk => by simpa using hbfs k hk, fun k hk => by simpa using hpols k hk, qs, hqs,
        hpwQ, hvfq, fun hRty hPl hPA => ?_⟩
      -- A closed former gives a clean telescope walk.
      have hRw : RawScoped ck1.en.t.scope w (fun _ => False) :=
        hq1.scoped hclw hlt (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hRty
      obtain ⟨-, hLF, hRF, hTSC⟩ := hsc (fun _ => False) (fun _ h => h.elim)
        (fun _ _ _ _ h => h.elim) hRw hPl (fun hf => by simpa using (hPA hf).grow hq1.xN hq1.locals)
      refine ⟨?_, hTSC (fun _ h => h.elim), hRF, fun hf => ?_⟩
      rotate_left 1
      · have hpair : qs.Pairwise (fun a b => a.1.val < b.1.val) :=
          List.pairwise_iff_getElem.mpr fun i j hi hj hij => hpwQ i j hi hj hij
        obtain ⟨hpe, hpq'⟩ := hpq hf
        have h0 := ParamsAhead.of_locals ([] : List _) (qs := qs.take np.val) (rest := qs.drop np.val)
          (by rw [← hpq']; exact hp'.1)
          (by simp only [List.nil_append, List.take_append_drop]; exact hpair) (by simpa using hLF)
        exact ParamsAhead.mono (fun i hi => by simp [addQs] at hi) h0
      by_cases same : w = ty
      · exact .inl same
      have cert := hc.resolve_left same
      have shape := former_redex ho.store.terms.store hw same cert (fun _ h => hq1.xN.cells _ _ h) hRty (fun _ h => h.elim)
      refine .inr ⟨cert.mono hq2.wx hq2.ghost.locals, shape.grow (hq1.trans hq2).xN,
        fun V U S' F' ext grow => hclw V U S' F' (hq2.wx.trans ext)
          (fun c l v h => grow c l v (hq2.ghost.locals c l v h))⟩

/-- What `check_type_formers` certifies for one type former `ty` of arity `n` whose sort is `ul`: the
type infers to a type whose weak head is a sort; its reduct's telescope walk binds `n` locals and ends
at a reduct whose weak head normal form is a sort node of level `ul`. -/
def FormerCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (params : alloc.vec.Vec U32) (np : Nat) (ty : U32) (n : Nat) (ul : Lvl) : Prop :=
  ∃ τ u w xs tyF s l, Replays W T Δ (.infer .full CEnv.empty ty τ) ∧ Replays W T Δ (.whnf τ (.sort u)) ∧
    (w = ty ∨ WhnfCert W T Δ ty w) ∧ TeleSteps W T Δ (termCell en.t.scope) w xs tyF ∧ xs.length = n ∧
    (s = tyF ∨ WhnfCert W T Δ tyF s) ∧ termCell en.t.scope s.val = some (.«Sort» l) ∧
    LvlEval (arenaCell en.t.u.levels) l ul ∧
    (∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk)) ∧
    ∃ qs, List.Forall₂ (VarOK en.t.scope en.locals) (xs.map (·.1)) qs ∧
      ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val

theorem FormerCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {np : Nat} {ty : U32} {n : Nat}
    {ul : Lvl} (h : FormerCert W T Δ en gs params np ty n ul) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend en.t.scope en'.t.scope) (hl : ArenaExtends en.t.u.levels en'.t.u.levels)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    FormerCert W' T' Δ en' gs' params' np ty n ul := by
  obtain ⟨τ, u, w, xs, tyF, s, l, h1, h2, h3, h4, h5, h6, h7, h8, h9, qs, hqs, hpw⟩ := h
  exact ⟨τ, u, w, xs, tyF, s, l, h1.mono hX hg, h2.mono hX hg, h3.imp id (·.mono hX hg), h4.mono hX hg hn, h5,
    h6.imp id (·.mono hX hg), hn.cells _ _ h7, LvlEval.mono hl h8, fun k hk => (h9 k hk).mono hX hg hn hloc hp hgs,
    qs, hqs.imp fun _ _ hv => hv.grow hn hloc, hpw⟩

/-- Clean type-former certificate mirroring `FormerCert`: pairs the checker's actual
chosen WHNF reducts `(w, s)` and `TeleStepsClean` walk on binder list `xs` with their step-local
redex witnesses, cleanliness transfers and distinct binders. -/
def FormerCertCleanAt (W : World) (T : LocalTable) (Δ : Ctx)
    (en : nbe.Engine) (gs : Option inductive.Gadgets) (params : alloc.vec.Vec U32)
    (ty : U32) (np : Nat) (xs : List (U32 × U32)) (ul : Lvl) (l : U32) : Prop :=
  ∃ τ u w tyF s,
    Replays W T Δ (.infer .full CEnv.empty ty τ) ∧
    Replays W T Δ (.whnf τ (.sort u)) ∧
    (w = ty ∨ (WhnfCert W T Δ ty w ∧ FormerRedex (termCell en.t.scope) ty ∧
      (∀ V U S' F', WorldExtends W V → LocalTable.Grows T U →
        CleanWorld V U Δ.context S' F' → CleanTerm V S' F' ty → CleanTerm V S' F' w))) ∧
    TeleStepsClean W T Δ (termCell en.t.scope) w xs tyF ∧
    (s = tyF ∨ (WhnfCert W T Δ tyF s ∧ FormerRedex (termCell en.t.scope) tyF)) ∧
    termCell en.t.scope s.val = some (.«Sort» l) ∧
    LvlEval (arenaCell en.t.u.levels) l ul ∧
    (∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk)) ∧
    (∃ qs, List.Forall₂ (VarOK en.t.scope en.locals) (xs.map (·.1)) qs ∧
      ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' →
        (qs[k]'hk).1.val < (qs[k']'hk').1.val) ∧
    (∀ (k : Nat) (hk : k < xs.length),
      ∃ xi : U32, termCell en.t.scope (xs[k]'hk).1.val = some (.Free xi) ∧
        (∀ (j : Nat) (hj : j < k),
          ∀ xj, termCell en.t.scope (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
            xj ≠ xi))

/-- A clean walk whose final sort handle is irrelevant to its consumer. -/
def FormerCertClean (W : World) (T : LocalTable) (Δ : Ctx)
    (en : nbe.Engine) (gs : Option inductive.Gadgets) (params : alloc.vec.Vec U32)
    (ty : U32) (np : Nat) (xs : List (U32 × U32)) (ul : Lvl) : Prop :=
  ∃ l, FormerCertCleanAt W T Δ en gs params ty np xs ul l

/-- A clean type-former certificate stays valid as the engine grows over decoding cells. -/
theorem FormerCertCleanAt.mono {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {ty : U32} {np : Nat}
    {xs : List (U32 × U32)} {ul : Lvl} {l : U32}
    (h : FormerCertCleanAt (engineWorld en) T Δ en gs params ty np xs ul l)
    (hX : WorldExtends (engineWorld en) (engineWorld en')) (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend en.t.scope en'.t.scope) (hl : ArenaExtends en.t.u.levels en'.t.u.levels)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    FormerCertCleanAt (engineWorld en') T' Δ en' gs' params' ty np xs ul l := by
  obtain ⟨τ, u, w, tyF, s, hInf, hWh, hW, hTS, hS, hCs, hLv, hBfs, ⟨qs, hqs, hpw⟩, hdist⟩ := h
  refine ⟨τ, u, w, tyF, s, hInf.mono hX hg, hWh.mono hX hg,
    hW.imp id fun ⟨hc, shape, transfer⟩ => ⟨hc.mono hX hg, shape.grow hn,
      fun V U S' F' ext grow => transfer V U S' F' (hX.trans ext)
        (fun c l v h => grow c l v (hg c l v h))⟩,
    TeleStepsClean.mono hX hg hn hTS,
    hS.imp id fun ⟨hc, shape⟩ => ⟨hc.mono hX hg, shape.grow hn⟩,
    hn.cells _ _ hCs, LvlEval.mono hl hLv, fun k hk => (hBfs k hk).mono hX hg hn hloc hp hgs,
    ⟨qs, hqs.imp fun _ _ hv => hv.grow hn hloc, hpw⟩, fun k hk => ?_⟩
  obtain ⟨xi, hc, hne⟩ := hdist k hk
  refine ⟨xi, hn.cells _ _ hc, fun j hj xj hcj => ?_⟩
  obtain ⟨xj', hcj', -⟩ := hdist j (Nat.lt_trans hj hk)
  have h' := hn.cells _ _ hcj'
  rw [hcj] at h'
  cases h'
  exact hne j hj xj hcj'

/-- The binders of a clean former certificate are locals of the engine. -/
theorem FormerCertCleanAt.binder_cells {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine}
    {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32} {ty : U32} {np : Nat}
    {xs : List (U32 × U32)} {ul : Lvl} {l : U32} (h : FormerCertCleanAt W T Δ en gs params ty np xs ul l) :
    ∀ k (hk : k < xs.length), ∃ xi : U32, termCell en.t.scope (xs[k]'hk).1.val = some (.Free xi) ∧
      xi.val < en.locals.val.length := by
  intro k hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨qs, hqs, -⟩, -⟩ := h
  have hlen : (xs.map (·.1)).length = qs.length := hqs.length_eq
  have hkq : k < qs.length := by rw [← hlen]; simpa using hk
  obtain ⟨_, _, hc, hl, -⟩ := hqs.get (i := k) (by simpa using hk) hkq
  simp only [List.get_eq_getElem, List.getElem_map] at hc hl
  exact ⟨_, hc, (List.getElem?_eq_some_iff.mp hl).1⟩

/-- Binders whose locals carry no value keep carrying none as the engine grows. -/
theorem binders_valueFree_grow {a b : scope_backend.Storage} {L L' : alloc.vec.Vec (U32 × Option U32)}
    {xs : List (U32 × U32)}
    (h : ∀ k (hk : k < xs.length) xi, termCell a (xs[k]'hk).1.val = some (.Free xi) →
      ∀ ty val, L.val[xi.val]? = some (ty, val) → val = none)
    (hcells : ∀ k (hk : k < xs.length), ∃ xi : U32, termCell a (xs[k]'hk).1.val = some (.Free xi) ∧
      xi.val < L.val.length)
    (hx : TermArenasExtend a b) (hl : ∃ added, L'.val = L.val ++ added) :
    ∀ k (hk : k < xs.length) xi, termCell b (xs[k]'hk).1.val = some (.Free xi) →
      ∀ ty val, L'.val[xi.val]? = some (ty, val) → val = none := by
  intro k hk xi hc ty val hlk
  obtain ⟨xi', hc', hlt⟩ := hcells k hk
  rw [hx.cells _ _ hc'] at hc
  cases hc
  obtain ⟨added, hadd⟩ := hl
  rw [hadd, List.getElem?_append_left hlt] at hlk
  exact h k hk _ hc' ty val hlk

/-- A ghost local has a closed type, and carries no value when its engine local carries none. -/
theorem _root_.Layered.Nbe.Physical.Inv.ghost_local {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) {lid : Nat} {l : LocalCode} (hl : G.locals Δ.context lid = some l)
    (hnone : ∀ ty val, en.locals.val[l.index]? = some (ty, val) → val = none) : l.ty.Below 0 ∧ l.value = none := by
  obtain ⟨lidU, info, rfl, hslot, -, -, -, -, hhd⟩ := hinv.extra.localsBacked _ _ l hl
  obtain ⟨c, ty, -, hcl, -, -, hhd', hgl⟩ := hinv.localHead lidU info hslot
  rw [hhd] at hhd'
  cases hhd'
  rw [hl] at hgl
  cases hgl
  obtain ⟨tyExpr, hget, -⟩ := hinv.extra.openLocals _ _ hl
  exact ⟨hcl 0, hnone _ _ hget⟩

/-- `inductive::check_type_formers` loop (`inductive.rs:1453-1490`): every remaining type former is
certified, all with the sort level of the first family. -/
theorem check_type_formers_loop_ok (np : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)) (ck : check.Checker)
      (params : alloc.vec.Vec U32) (result : U32) (ils : alloc.vec.Vec U32)
      (out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
        check.Checker × alloc.vec.Vec U32),
      inductive.check_type_formers_loop iter ck np params result ils = Result.ok out →
      ∀ (G : Ghost) (Δ : Ctx) (ul : Lvl), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, ind.d.ty.val < termLen ck.en.t.scope) →
        ∀ pqs, OpenedRun ck.en.t.scope ck.en.locals params.val pqs → TeleScoped (fun _ => False) pqs →
        (0 < iter.count.val → ValueFree ck.en.locals pqs) →
        (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, RawScoped ck.en.t.scope ind.d.ty (fun _ => False)) →
        (iter.count.val = 0 → params.val = []) → (0 < iter.count.val → params.val.length = np.val) →
        LvlEval (arenaCell ck.en.t.u.levels) result ul → GadgetsInv ck.en.t rows ck.gadgets →
        ∀ res ils', out.1 = .Ok (res, ils') →
          ∃ G' ul', QuotePost rows G Δ ck.en out.2.1.en G' ∧ (0 < iter.count.val → ul' = ul ∧ res = result) ∧
            LvlEval (arenaCell out.2.1.en.t.u.levels) res ul' ∧
            (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i,
              FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
                ind.d.ty (np.val + ind.indices.val) ul') ∧
            (∃ pqs', OpenedRun out.2.1.en.t.scope out.2.1.en.locals out.2.2.val pqs' ∧
              TeleScoped (fun _ => False) pqs' ∧
              ((∀ q ∈ pqs, ¬ RawHasLit strGate q.2) →
                (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, RawLit ck.en.t.scope ind.d.ty) →
                (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck.en.t.scope root) →
                ∀ q ∈ pqs', ¬ RawHasLit strGate q.2) ∧
              ((0 < iter.count.val ∨ iter.iter.slice.val.drop iter.iter.i ≠ []) →
                ValueFree out.2.1.en.locals pqs')) ∧
            params.val <+: out.2.2.val ∧
            GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
            ((0 < iter.count.val ∨ iter.iter.slice.val.drop iter.iter.i ≠ []) → out.2.2.val.length = np.val) ∧
            ils'.val.length = ils.val.length + (iter.iter.slice.val.drop iter.iter.i).length ∧
              ((0 < iter.count.val → ParamsAhead ck.en.t.scope ck.en.locals (fun _ => False) params.val) →
              ∀ j (hj : iter.iter.i + j < iter.iter.slice.val.length), ∃ xs,
                xs.length = np.val + (iter.iter.slice.val[iter.iter.i + j]'hj).indices.val ∧
                ∃ l, (iter.count.val + j = 0 → l = res) ∧ FormerCertCleanAt (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2
                   (iter.iter.slice.val[iter.iter.i + j]'hj).d.ty np.val xs ul' l ∧
                (∀ k (hk : k < xs.length) xi, termCell out.2.1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
                  ∀ ty val, out.2.1.en.locals.val[xi.val]? = some (ty, val) → val = none) ∧
                ∀ k (hk : k < xs.length), BinderPolarity (engineWorld out.2.1.en) G'.locals Δ out.2.1.en
                  out.2.1.gadgets (decide (iter.count.val + j = 0)) np.val k (xs[k]'hk)) := by
  partial_induct inductive.check_type_formers_loop
  intro loop ih iter ck params result ils out h0 G Δ ul hinv ho htys pqs hparams hTP hvf0 hcls hp0 hpn hres hgI res ils'
    hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  rcases enumerate_next_cases hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi1, hc1⟩
  · cases Result.ok_injective hA
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    refine ⟨G, ul, QuotePost.refl hinv ho, fun _ => ⟨rfl, rfl⟩, hres, fun ind hind => ?_, ⟨pqs, hparams, hTP, fun h _ _ => h,
      fun h => h.elim hvf0 (fun hne => absurd (List.drop_eq_nil_of_le hge) hne)⟩,
      List.prefix_refl _, hgI, fun _ h => h, fun h => ?_, by rw [List.drop_eq_nil_of_le hge]; rfl,
      fun _ j hj => absurd hj (by omega)⟩
    · rw [List.drop_eq_nil_of_le hge] at hind
      cases hind
    · rcases h with h | h
      · exact hpn h
      · exact absurd (List.drop_eq_nil_of_le hge) h
  · have hrem : iter.iter.slice.val.drop iter.iter.i =
        iter.iter.slice.val[iter.iter.i] :: iter.iter.slice.val.drop (iter.iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    have hrem1 : iter1.iter.slice.val.drop iter1.iter.i = iter.iter.slice.val.drop (iter.iter.i + 1) := by
      rw [hsl, hi1]
    have hind : iter.iter.slice.val[iter.iter.i] ∈ iter.iter.slice.val.drop iter.iter.i := by
      rw [hrem]; exact List.mem_cons_self
    have htail : ∀ ind ∈ iter1.iter.slice.val.drop iter1.iter.i, ind ∈ iter.iter.slice.val.drop iter.iter.i := by
      intro ind hm; rw [hrem1] at hm; rw [hrem]; exact List.mem_cons_of_mem _ hm
    obtain ⟨⟨r, ck1⟩, hinf, hB⟩ := bind_eq_ok hA
    cases r with
    | Err _ =>
      cases Result.ok_injective hB
      cases hout
    | Ok _ =>
      obtain ⟨G1, hq1, hck1, τ, u, -, hre1, hre2, -⟩ := infer_sort_post hinv ho hinf
      have hg1 : ck1.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hck1).trans rfl
      obtain ⟨⟨r1, ck2, params1⟩, htel, hC⟩ := bind_eq_ok hB
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hC
        cases hout
      | Ok val =>
        obtain ⟨cnt, tyF, il⟩ := val
        obtain ⟨G2, w, xs, hq2, hcw, hts, hcnt, -, ⟨pqs2, hp2, hsc2, hvf2, hlit2⟩, hkeep2, hlen2, hpre2, hgI2, hmono2, hbfs2, hpols2, qsF, hqsF,
            hpwF, hvfF, hclean2⟩ :=
          former_tele_ok
          hq1.inv hq1.outer (hq1.lt ho (htys _ hind)) (hparams.grow hq1.xN hq1.locals)
          (fun hf => hp0 (by simp only [decide_eq_true_eq] at hf; rw [hf]; rfl))
          (fun hf => (hvf0 (by
            simp only [decide_eq_false_iff_not] at hf
            exact Nat.pos_of_ne_zero fun h => hf (UScalar.eq_of_val_eq (by simp [h])))).grow hq1.locals fun q hq => by
              obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
              exact hv.lt_len)
          (by rw [hg1]; exact hgI.mono hq1.xN hq1.xL) htel
        obtain ⟨ils1, hpush, hD⟩ := bind_eq_ok hC
        have hils : ∀ (o : alloc.vec.Vec U32),
            o.val.length = ils1.val.length + (iter1.iter.slice.val.drop iter1.iter.i).length →
            o.val.length = ils.val.length + (iter.iter.slice.val.drop iter.iter.i).length := fun o ho' => by
          rw [ho', hrem1, Layered.Nbe.vec_push hpush, hrem]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        split at hD
        · obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
          cases Result.ok_injective hD'
          cases hout
        · rename_i hcge
          obtain ⟨i1, hsub, hE⟩ := bind_eq_ok hD
          split at hE
          · obtain ⟨_, _, hE'⟩ := bind_eq_ok hE
            cases Result.ok_injective hE'
            cases hout
          · rename_i hidx
            obtain ⟨⟨r2, ck3⟩, hens, hG⟩ := bind_eq_ok hE
            cases r2 with
            | Err _ =>
              cases Result.ok_injective hG
              cases hout
            | Ok l =>
              obtain ⟨n0, hc0, -⟩ := hts.last_cell
              obtain ⟨G3, s, hq3, hck3, hcs, hscert, ⟨_, hwhSort⟩, hslt, hsclw⟩ := former_ensure_sort hq2.inv hq2.outer
                (termCell_some_lt hq2.outer.store.terms.store.packed hc0) hens
              obtain ⟨ul1, hul1⟩ : ∃ ul1, LvlEval (arenaCell ck3.en.t.u.levels) l ul1 := by
                obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hq3.inv.world.levelDefined s l hcs)
                exact ⟨x, engineWorld_level.mp hx⟩
              have hq13 := (hq1.trans hq2).trans hq3
              have hg3 : ck3.gadgets = ck2.gadgets := (congrArg check.Checker.gadgets hck3).trans rfl
              have hgI3 : GadgetsInv ck3.en.t rows ck3.gadgets := by rw [hg3]; exact hgI2.mono hq3.xN hq3.xL
              have hmono3 : ∀ g, ck.gadgets = some g → ck3.gadgets = some g := fun g0 h0 =>
                hg3.trans (hmono2 g0 (hg1.trans h0))
              have hge : np.val ≤ cnt.val := Nat.le_of_not_lt hcge
              have hlen : xs.length = np.val + (iter.iter.slice.val[iter.iter.i]).indices.val := by
                have hi1v := usize_sub_val hsub hge
                simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
                rw [hidx] at hi1v
                omega
              have hcert3 : FormerCert (engineWorld ck3.en) G3.locals Δ ck3.en ck3.gadgets params1 np.val
                  (iter.iter.slice.val[iter.iter.i]).d.ty (np.val + (iter.iter.slice.val[iter.iter.i]).indices.val) ul1 :=
                ⟨τ, u, w, xs, tyF, s, l, hre1.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hre2.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hcw.imp id (·.mono hq3.wx hq3.ghost.locals), hts.mono hq3.wx hq3.ghost.locals hq3.xN, hlen,
                  hscert, hcs, hul1, fun k hk => (hbfs2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                    (List.prefix_refl _) (fun g0 h0 => hg3.trans h0), qsF, hqsF.imp fun _ _ hv => hv.grow hq3.xN hq3.locals, hpwF⟩
              have hfirst : decide (iter.count = 0#usize) = decide (iter.count.val = 0) :=
                decide_eq_decide.mpr ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simp [h])⟩
              have hpos : decide (iter.count = 0#usize) = false → 0 < iter.count.val := fun hf => by
                simp only [decide_eq_false_iff_not] at hf
                exact Nat.pos_of_ne_zero fun h => hf (UScalar.eq_of_val_eq (by simp [h]))
              have hclean3 :
                  (0 < iter.count.val → ParamsAhead ck.en.t.scope ck.en.locals (fun _ => False) params.val) →
                  FormerCertCleanAt (engineWorld ck3.en) G3.locals Δ ck3.en ck3.gadgets params1
                    (iter.iter.slice.val[iter.iter.i]).d.ty np.val xs ul1 l ∧
                  ParamsAhead ck3.en.t.scope ck3.en.locals (fun _ => False) params1.val := by
                intro hPA
                obtain ⟨hwc, hTSC, hRF, hPA2⟩ := hclean2
                  ((hcls _ hind).mono hq1.xN fun _ h => h)
                  (fun hf => (hpn (hpos hf)).le) (fun hf => (hPA (hpos hf)).grow hq1.xN hq1.locals)
                have finalStep : s = tyF ∨ WhnfCert (engineWorld ck3.en) G3.locals Δ tyF s ∧
                    FormerRedex (termCell ck3.en.t.scope) tyF := by
                  by_cases same : s = tyF
                  · exact .inl same
                  have cert := hscert.resolve_left same
                  refine .inr ⟨cert, (former_redex hq2.outer.store.terms.store hwhSort same cert (fun _ h => hq3.xN.cells _ _ h) hRF ?_).grow hq3.xN⟩
                  rintro i (h | ⟨q, hq, rfl⟩)
                  · exact h.elim
                  obtain ⟨_, ty, val, -, hit, -⟩ := forall₂_mem_right hqsF hq
                  exact ⟨ty, by rw [hit, hvfF q hq ty val hit]⟩
                refine ⟨⟨τ, u, w, tyF, s, hre1.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hre2.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals, ?_,
                  TeleStepsClean.mono hq3.wx hq3.ghost.locals hq3.xN hTSC, finalStep,
                  hcs, hul1, fun k hk => (hbfs2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                    (List.prefix_refl _) (fun g0 h0 => hg3.trans h0),
                  ⟨qsF, hqsF.imp fun _ _ hv => hv.grow hq3.xN hq3.locals, hpwF⟩, fun k hk => ?_⟩, ?_⟩
                · rcases hwc with h | ⟨hc, shape, transfer⟩
                  · exact .inl h
                  · exact .inr ⟨hc.mono hq3.wx hq3.ghost.locals, shape.grow hq3.xN,
                      fun V U S' F' ext grow => transfer V U S' F' (hq3.wx.trans ext)
                        (fun c l v h => grow c l v (hq3.ghost.locals c l v h))⟩
                · have hlen' : (xs.map (·.1)).length = qsF.length := hqsF.length_eq
                  have hget : ∀ j (hj : j < xs.length), termCell ck3.en.t.scope (xs[j]'hj).1.val =
                      some (.Free (qsF[j]'(by rw [← hlen']; simpa using hj)).1) := fun j hj => by
                    obtain ⟨_, _, hc, -, -⟩ := hqsF.get (i := j) (by simpa using hj) (by rw [← hlen']; simpa using hj)
                    simpa using hq3.xN.cells _ _ hc
                  refine ⟨_, hget k hk, fun j hj xj hcj => ?_⟩
                  rw [hget j (Nat.lt_trans hj hk)] at hcj
                  cases hcj
                  exact fun h => absurd (hpwF j k _ _ hj) (by rw [h]; exact Nat.lt_irrefl _)
                · by_cases h0 : iter.count.val = 0
                  · have hf : decide (iter.count = 0#usize) = true := by
                      simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                    exact (hPA2 hf).grow hq3.xN hq3.locals
                  · have hf : decide (iter.count = 0#usize) = false := by
                      simp only [decide_eq_false_iff_not]
                      intro h; apply h0; rw [h]; rfl
                    rw [hkeep2 hf]
                    exact (((hPA (by omega)).grow hq1.xN hq1.locals).grow hq2.xN hq2.locals).grow hq3.xN hq3.locals
              have hltF : ∀ q ∈ qsF, q.1.val < ck2.en.locals.val.length := fun q hq => by
                obtain ⟨v, hv⟩ := forall₂_mem_right hqsF hq
                exact hv.lt_len
              have hvfF3 : ValueFree ck3.en.locals qsF := hvfF.grow hq3.locals hltF
              have hvf3 : ValueFree ck3.en.locals pqs2 := by
                have hlt2 : ∀ q ∈ pqs2, q.1.val < ck2.en.locals.val.length := fun q hq => by
                  obtain ⟨v, hv⟩ := forall₂_mem_right hp2.1 hq
                  exact hv.lt_len
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  exact (hvf2 hf).grow hq3.locals hlt2
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  have hpq : pqs2 = pqs := by
                    rw [hkeep2 hf] at hp2
                    exact forall₂_varOK_functional hp2.1 (hparams.grow (hq1.xN.trans hq2.xN) (hq1.trans hq2).locals).1
                  rw [hpq]
                  exact (hvf0 (by omega)).grow (hq13.locals) fun q hq => by
                    obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hq
                    exact hv.lt_len
              have hcount1 : 0 < iter1.count.val := by rw [hc1]; omega
              have hlenP : params1.val.length = np.val := by
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  rw [hlen2 hf, hp0 h0]
                  simp only [List.length_nil, Nat.zero_add]
                  omega
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  rw [hkeep2 hf]
                  exact hpn (by omega)
              have hTP2 : TeleScoped (fun _ => False) pqs2 := by
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  exact hsc2 hf ((hcls _ hind).mono hq1.xN fun _ h => h)
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  have hpq : pqs2 = pqs := by
                    rw [hkeep2 hf] at hp2
                    exact forall₂_varOK_functional hp2.1 (hparams.grow (hq1.xN.trans hq2.xN) (hq1.trans hq2).locals).1
                  rw [hpq]
                  exact hTP
              have hLP2 : (∀ q ∈ pqs, ¬ RawHasLit strGate q.2) →
                  (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, RawLit ck.en.t.scope ind.d.ty) →
                  (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck.en.t.scope root) →
                  ∀ q ∈ pqs2, ¬ RawHasLit strGate q.2 := fun hP hT hR => by
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  exact hlit2 hf ((hcls _ hind).mono hq1.xN fun _ h => h) ((hT _ hind).mono hq1.xN)
                    fun n d hd r hr => (hR n d hd r hr).mono hq1.xN
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  have hpq : pqs2 = pqs := by
                    rw [hkeep2 hf] at hp2
                    exact forall₂_varOK_functional hp2.1 (hparams.grow (hq1.xN.trans hq2.xN) (hq1.trans hq2).locals).1
                  rw [hpq]
                  exact hP
              split at hG
              · rename_i h0c
                obtain ⟨G4, ul', hq4, hul', hres', hall, ⟨pqsF, hpFo, hTPF, hlitF, hvfF⟩, hpreF, hgIF, hmonoF, hlenF, hilsF, hallC⟩ :=
                  ih iter1 ck3 params1 l ils1 out hG G3 Δ ul1 hq3.inv hq3.outer
                    (fun ind hm => hq13.lt ho (htys ind (htail ind hm))) pqs2 (hp2.grow hq3.xN hq3.locals) hTP2
                    (fun _ => hvf3)
                    (fun ind hm => (hcls ind (htail ind hm)).mono hq13.xN fun _ h => h)
                    (fun h => absurd h (by omega)) (fun _ => hlenP) hul1 hgI3 res ils' hout
                obtain ⟨hu, handle⟩ := hul' hcount1
                subst hu
                refine ⟨G4, ul', hq13.trans hq4, fun hc => ?_, hres', fun ind hm => ?_, ⟨pqsF, hpFo, hTPF, fun hP hT hR => hlitF (hLP2 hP hT hR)
                  (fun ind hm => (hT ind (htail ind hm)).mono hq13.xN) (fun n d hd r hr => (hR n d hd r hr).mono hq13.xN),
                  fun _ => hvfF (.inl hcount1)⟩,
                  hpre2.trans hpreF,
                  hgIF, fun g0 h0 => hmonoF g0 (hmono3 g0 h0), fun _ => hlenF (.inl hcount1), hils _ hilsF,
                  fun hPA j hj => ?_⟩
                · rw [h0c] at hc; simp at hc
                · rw [hrem] at hm
                  rcases List.mem_cons.mp hm with rfl | hm
                  · exact hcert3.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF
                  · exact hall ind (by rw [hrem1]; exact hm)
                · obtain ⟨hcc, hPA3⟩ := hclean3 hPA
                  cases j with
                  | zero =>
                    simp only [Nat.add_zero]
                    rw [← hfirst]
                    exact ⟨xs, hlen, l, fun _ => handle.symm, hcc.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF,
                      binders_valueFree (hqsF.imp fun _ _ hv => (hv.grow hq3.xN hq3.locals).grow hq4.xN hq4.locals)
                        (hvfF3.grow hq4.locals fun q hq => lt_of_lt_of_le (hltF q hq) hq3.locals_le),
                      fun k hk => ((hpols2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                        (fun g0 h0 => hg3.trans h0)).mono hq4.wx hq4.ghost.locals hq4.xN hq4.locals hmonoF⟩
                  | succ j =>
                    have hj1 : iter1.iter.i + j < iter1.iter.slice.val.length := by rw [hsl, hi1]; omega
                    obtain ⟨xs', hl', lvl, _, hc', hv', hp'⟩ := hallC (fun _ => hPA3) j hj1
                    have hidx : iter1.iter.i + j = iter.iter.i + (j + 1) := by rw [hi1]; omega
                    have he : iter1.iter.slice.val[iter1.iter.i + j]'hj1 =
                        iter.iter.slice.val[iter.iter.i + (j + 1)]'hj := by simp only [hsl, hidx]
                    have hfe : iter1.count.val + j = iter.count.val + (j + 1) := by rw [hc1]; omega
                    rw [he] at hl' hc'
                    rw [hfe] at hp'
                    exact ⟨xs', hl', lvl, by omega, hc', hv', hp'⟩
              · obtain ⟨b, hle, hH⟩ := bind_eq_ok hG
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hH
                  obtain ⟨_, _, hH'⟩ := bind_eq_ok hH
                  cases Result.ok_injective hH'
                  cases hout
                | true =>
                  simp only [↓reduceIte] at hH
                  have hresM := hq13.lvl hres
                  have hu1 : ul1 = ul := by
                    unfold universe.Terms.level_eq term.Universes.level_eq at hle
                    exact verified_universe_equivalent_sound_lvlEval hul1 hresM hle
                  subst hu1
                  obtain ⟨G4, ul', hq4, hul', hres', hall, ⟨pqsF, hpFo, hTPF, hlitF, hvfF⟩, hpreF, hgIF, hmonoF, hlenF, hilsF, hallC⟩ :=
                    ih iter1 ck3 params1 result ils1 out hH G3 Δ ul1 hq3.inv hq3.outer
                      (fun ind hm => hq13.lt ho (htys ind (htail ind hm))) pqs2 (hp2.grow hq3.xN hq3.locals) hTP2
                    (fun _ => hvf3)
                      (fun ind hm => (hcls ind (htail ind hm)).mono hq13.xN fun _ h => h)
                      (fun h => absurd h (by omega)) (fun _ => hlenP) hresM hgI3 res ils' hout
                  obtain ⟨hu, handle⟩ := hul' hcount1
                  subst hu
                  refine ⟨G4, ul', hq13.trans hq4, fun _ => ⟨rfl, handle⟩, hres', fun ind hm => ?_, ⟨pqsF, hpFo, hTPF, fun hP hT hR => hlitF (hLP2 hP hT hR)
                  (fun ind hm => (hT ind (htail ind hm)).mono hq13.xN) (fun n d hd r hr => (hR n d hd r hr).mono hq13.xN),
                  fun _ => hvfF (.inl hcount1)⟩,
                  hpre2.trans hpreF,
                    hgIF, fun g0 h0 => hmonoF g0 (hmono3 g0 h0), fun _ => hlenF (.inl hcount1), hils _ hilsF,
                    fun hPA j hj => ?_⟩
                  · rw [hrem] at hm
                    rcases List.mem_cons.mp hm with rfl | hm
                    · exact hcert3.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF
                    · exact hall ind (by rw [hrem1]; exact hm)
                  · obtain ⟨hcc, hPA3⟩ := hclean3 hPA
                    cases j with
                    | zero =>
                      simp only [Nat.add_zero]
                      rw [← hfirst]
                      exact ⟨xs, hlen, l, fun eq => by have := hpos (by simp [show iter.count ≠ 0#usize by assumption]); omega, hcc.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF,
                        binders_valueFree (hqsF.imp fun _ _ hv => (hv.grow hq3.xN hq3.locals).grow hq4.xN hq4.locals)
                          (hvfF3.grow hq4.locals fun q hq => lt_of_lt_of_le (hltF q hq) hq3.locals_le),
                        fun k hk => ((hpols2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                          (fun g0 h0 => hg3.trans h0)).mono hq4.wx hq4.ghost.locals hq4.xN hq4.locals hmonoF⟩
                    | succ j =>
                      have hj1 : iter1.iter.i + j < iter1.iter.slice.val.length := by rw [hsl, hi1]; omega
                      obtain ⟨xs', hl', lvl, _, hc', hv', hp'⟩ := hallC (fun _ => hPA3) j hj1
                      have hidx : iter1.iter.i + j = iter.iter.i + (j + 1) := by rw [hi1]; omega
                      have he : iter1.iter.slice.val[iter1.iter.i + j]'hj1 =
                          iter.iter.slice.val[iter.iter.i + (j + 1)]'hj := by simp only [hsl, hidx]
                      have hfe : iter1.count.val + j = iter.count.val + (j + 1) := by rw [hc1]; omega
                      rw [he] at hl' hc'
                      rw [hfe] at hp'
                      exact ⟨xs', hl', lvl, by omega, hc', hv', hp'⟩


/-- `inductive::check_type_formers` (`inductive.rs:1453-1490`): every type former of the block is
certified, all with the sort level the result denotes. -/
theorem check_type_formers_ok {G : Ghost} {Δ : Ctx} {ck : check.Checker} {inds : Slice inductive.Ind}
    {np : Usize} {params : alloc.vec.Vec U32}
    {out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
      check.Checker × alloc.vec.Vec U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ ind ∈ inds.val, ind.d.ty.val < termLen ck.en.t.scope)
    (hcls : ∀ ind ∈ inds.val, RawScoped ck.en.t.scope ind.d.ty (fun _ => False))
    (hparams : params.val = []) (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.check_type_formers ck inds np params = Result.ok out) :
    ∀ res ils, out.1 = .Ok (res, ils) →
      ∃ G' ul, QuotePost rows G Δ ck.en out.2.1.en G' ∧ LvlEval (arenaCell out.2.1.en.t.u.levels) res ul ∧
        (∀ ind ∈ inds.val,
          FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
            ind.d.ty (np.val + ind.indices.val) ul) ∧
        (∃ pqs, OpenedRun out.2.1.en.t.scope out.2.1.en.locals out.2.2.val pqs ∧
          TeleScoped (fun _ => False) pqs ∧
          ((∀ ind ∈ inds.val, RawLit ck.en.t.scope ind.d.ty) → (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck.en.t.scope root) →
            ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧
          (inds.val ≠ [] → ValueFree out.2.1.en.locals pqs)) ∧
        GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
        (inds.val ≠ [] → out.2.2.val.length = np.val) ∧ ils.val.length = inds.val.length ∧
          ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = np.val + (inds.val[s]'hs).indices.val ∧
            ∃ l, (s = 0 → l = res) ∧ FormerCertCleanAt (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2
               (inds.val[s]'hs).d.ty np.val xs ul l ∧
            (∀ k (hk : k < xs.length) xi, termCell out.2.1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
              ∀ ty val, out.2.1.en.locals.val[xi.val]? = some (ty, val) → val = none) ∧
            ∀ k (hk : k < xs.length), BinderPolarity (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets
              (decide (s = 0)) np.val k (xs[k]'hk) := by
  intro res ils hout
  unfold inductive.check_type_formers at h
  obtain ⟨it, hit, hA⟩ := bind_eq_ok h
  obtain ⟨it2, hit2, hB⟩ := bind_eq_ok hA
  simp only [core.slice.Slice.iter] at hit
  cases Result.ok_injective hit
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at hit2
  cases Result.ok_injective hit2
  obtain ⟨G', ul', hq, -, hres, hall, ⟨pqsF, hpFo, hTPF, hlitF, hvfF⟩, -, hgIF, hmonoF, hlenF, hilsF, hallC⟩ :=
    check_type_formers_loop_ok np _ ck params 0#u32 _ out hB
    G Δ Lvl.zero hinv ho (fun ind hm => htys ind (by simpa using hm)) ([] : List _) (by rw [hparams]; exact ⟨.nil, .nil⟩)
    trivial (fun h => by simp at h) (fun ind hm => hcls ind (by simpa using hm)) (fun _ => hparams) (fun h => by simp at h) (.zero ho.levels.zeroAt0) hgI res ils hout
  exact ⟨G', ul', hq, hres, fun ind hm => hall ind (by simpa using hm),
    ⟨pqsF, hpFo, hTPF, fun hT hR => hlitF (fun _ h => by cases h) (fun ind hm => hT ind (by simpa using hm)) hR,
      fun hne => hvfF (.inr (by simpa using hne))⟩,
    hgIF, hmonoF,
    fun hne => hlenF (.inr (by simpa using hne)), by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hilsF,
    fun s hs => by
      simpa using hallC (fun h => by simp at h) s
        (by simpa using hs)⟩


end Layered.Check
