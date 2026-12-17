import Layered.Check.RecursorClosed
import SessionTheory.ListLemmas
import Layered.Check.NestedRestore

/-!
# The four counts of a generated recursor

`inductive::recursor_rules_preserve_types` adds a recursor's four counts with `usize` arithmetic that wraps. In a
generation that `recursor_declarations` accepts, every count is below `2 ^ 32`, so neither sum wraps: the parameter
count is the length of the run of fresh parameter locals, each family's index count is checked equal to the length of
its index locals, the motive count is the number of families (each of which has a fresh motive local), and the minor
count is the length of the run of fresh minor locals. Fresh locals are strictly increasing `U32` handles.
`Nested::restore_recursors` copies the four counts of each generated recursor, so the bound carries to the restored
recursors of a nested block.
-/

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-- A declaration whose recursor counts, if it is a recursor, are at most `2 ^ 32`. -/
def CountsBelow (d : env.Decl) : Prop :=
  ∀ p i m n rules k ind, d.kind = .Recursor p i m n rules k ind →
    p.val ≤ 2 ^ 32 ∧ i.val < 2 ^ 32 ∧ m.val ≤ 2 ^ 32 ∧ n.val < 2 ^ 32

/-- Strictly increasing `U32` handles: at most `2 ^ 32` of them. -/
theorem length_le_of_pairwise_handles {qs : List (U32 × RawTerm)}
    (hp : qs.Pairwise (fun a b => a.1.val < b.1.val)) : qs.length ≤ 2 ^ 32 := by
  have hl := pairwise_lt_length_le (l := qs.map fun q => q.1.val) (N := 2 ^ 32)
    (by rw [List.pairwise_map]; exact hp)
    (by intro n hn; obtain ⟨q, -, rfl⟩ := List.mem_map.mp hn; scalar_tac)
  simpa using hl

theorem length_le_flatMap_info (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) :
    Is.length ≤ (Is.flatMap fun iq => iq.1 ++ [iq.2.1, iq.2.2]).length := by
  induction Is with
  | nil => simp
  | cons iq Is ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- The bound gives the value gate's `RecursorCountSite.PhysicalLength` premises (`n.val ≤ (2 ^ 63 - 1) / 4`) for the
four counts, under which the site's sums are exact. -/
theorem CountsBelow.physical {d : env.Decl} (h : CountsBelow d) {p i m n : Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {ind : U32} (hk : d.kind = .Recursor p i m n rules k ind) :
    p.val ≤ (2 ^ 63 - 1) / 4 ∧ i.val ≤ (2 ^ 63 - 1) / 4 ∧ m.val ≤ (2 ^ 63 - 1) / 4 ∧ n.val ≤ (2 ^ 63 - 1) / 4 := by
  obtain ⟨hp, hi, hm, hn⟩ := h p i m n rules k ind hk
  omega

/-- In an accepted `recursor_declarations` run, each generated recursor's parameter, index, motive and minor counts
are at most `2 ^ 32`. -/
theorem recursor_declarations_counts {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen ck.en.t.scope)
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length) (hnames : inds.val.length ≤ recnames.val.length)
    (hcls : ∀ i ∈ inds.val, RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∀ d ∈ decls.val, CountsBelow d := by
  obtain ⟨_, self, i0, pqs, infos, Is, qsM, _, ms, _, opens, Miv, _,
    -, -, -, -, -, -, -, -, hPvLen, -, -, -, hMC, hII, -, hqsM, hminEq, hMivVar, -, hMivLt, -, -, -,
    hpw, hDeclOut, -⟩ :=
    recursor_declarations_ok h hinv ho htys hcr hlen hnames hcls hgI
  intro d hd
  unfold CountsBelow
  intro p i m n rules kk ind hk
  obtain ⟨ik, hik, iq, -, -, -, -, -, -, rules', hkind, -⟩ := List.Forall₂.mem_left hDeclOut hd
  rw [hkind] at hk
  injection hk with hp hi hm hn
  subst hp hi hm hn
  have hP : pqs.Pairwise (fun a b => a.1.val < b.1.val) :=
    hpw.sublist ((List.sublist_append_left pqs qsM).trans (List.sublist_append_left _ _))
  have hQ : qsM.Pairwise (fun a b => a.1.val < b.1.val) :=
    hpw.sublist ((List.sublist_append_right pqs qsM).trans (List.sublist_append_left _ _))
  have hikm : ik.1 ∈ inds.val := List.fst_mem_of_mem_zipIdx hik
  obtain ⟨info, hinfo, n', hmc⟩ := List.Forall₂.mem_left hMC hikm
  obtain ⟨_, _, _, _, _, hilen, -⟩ := hmc
  obtain ⟨iq', -, hin⟩ := List.Forall₂.mem_left hII hinfo
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := length_le_of_pairwise_handles hP
    rw [hPvLen] at h1
    exact h1
  · have := hin.2.1
    omega
  · have h1 := hMC.length_eq
    have h2 := hII.length_eq
    have h3 : Is.length ≤ qsM.length := by rw [hqsM]; exact length_le_flatMap_info Is
    have h4 := length_le_of_pairwise_handles hQ
    have h5 := Slice.len_val inds
    scalar_tac
  · have h1 := hMivVar.length_eq
    have h6 : self.minors.val.length = ms.length := by rw [hminEq]
    have h5 := Slice.len_val self.minors
    scalar_tac
/-- `Nested::restore_recursor` keeps a recursor's four counts. -/
theorem restore_recursor_counts {nst : inductive.Nested} {inp inp' : parse.Input} {d d' : env.Decl}
    {recmap : Slice (U32 × U32)} {pqs : List (U32 × RawTerm)}
    (h : inductive.Nested.restore_recursor nst inp d recmap = Result.ok (.Ok d', inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope nst pqs)
    (hd : RowOK inp.t inp.env d) (hc : CountsBelow d) : CountsBelow d' := by
  unfold inductive.Nested.restore_recursor at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, -⟩ := restore_binders_ok hr1 hok hn (RawScoped.of_closed hd.1 (TermArenasExtend.refl _))
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    cases hk : d.kind with
    | Recursor params indices motives minors rules k induct =>
      rw [hk] at h
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      unfold alloc.vec.IntoIteratorVec.into_iter at hiter
      cases Result.ok_injective hiter
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hloop := restore_recursor_loop_ok recmap nst pqs _ _ _ _ hs hok1 (hn.mono hx1)
        (fun rl hrl => termClosed_mono (hd.2.2.1 params indices motives minors rules k induct rl hk hrl) hx1)
        (fun rl hrl => by simp [alloc.vec.Vec.new] at hrl)
      rcases s with ⟨self1, inp2, newrules⟩ | ⟨r2, inp2⟩
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨induct1, -, h⟩ := bind_eq_ok h
        obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
        cases h1
        unfold CountsBelow
        intro p i m n rls kk ind hk'
        simp only at hk'
        injection hk' with e1 e2 e3 e4
        subst e1 e2 e3 e4
        exact hc _ _ _ _ _ _ _ hk
      · obtain ⟨-, hne⟩ := hloop
        obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
        exact absurd h1 (hne d')
    | _ =>
      rw [hk] at h
      simp at h

/-- `Nested::restore_recursors`' loop keeps the counts bound of every recursor it restores. -/
theorem restore_recursors_loop_counts (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Decl) (input : parse.Input) (restored : alloc.vec.Vec env.Decl)
      (out : (core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.Nested.restore_recursors_loop recmap iter self input restored = Result.ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAt input.t.scope self pqs →
      (∀ p ∈ recmap.val, RecGood input.env p.2) →
      (∀ d ∈ iter.val, RowOK input.t input.env d) → (∀ d ∈ restored.val, RowOK input.t input.env d) →
      (∀ d ∈ iter.val, CountsBelow d) → (∀ d ∈ restored.val, CountsBelow d) →
      ∀ v, out.1 = .Ok v → ∀ d ∈ v.val, CountsBelow d := by
  partial_induct inductive.Nested.restore_recursors_loop
  intro loop ih iter input restored out h hok hn hrec hit hres hitc hresc
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, hval⟩
  · cases Result.ok_injective h
    intro v hv
    cases hv
    exact hresc
  · obtain ⟨⟨r, input1⟩, hr, h⟩ := bind_eq_ok h
    have hdm : d ∈ iter.val := by rw [hval]; exact List.mem_cons_self
    obtain ⟨hst1, hv1⟩ := restore_recursor_ok hr hok hn hrec (hit d hdm)
    have hg1 := hst1.grow
    have henv : input1.env = input.env := by have e := congrArg parse.Input.env hst1.1; exact e
    cases r with
    | Ok val =>
      obtain ⟨res1, hpush, h⟩ := bind_eq_ok h
      have hr1 := vec_push_val hpush
      have hcval : CountsBelow val := restore_recursor_counts hr hok hn (hit d hdm) (hitc d hdm)
      exact ih _ _ _ _ h hg1.1 (hn.mono hg1.2.1) (by rw [henv]; exact hrec)
        (fun d' hd' => by
          rw [henv]
          exact (hit d' (by rw [hval]; exact List.mem_cons_of_mem _ hd')).scope_grow hg1)
        (fun d' hd' => by
          rw [henv]
          rw [hr1] at hd'
          rcases List.mem_append.mp hd' with hd' | hd'
          · exact (hres d' hd').scope_grow hg1
          · rw [List.mem_singleton.mp hd']; exact hv1 val rfl)
        (fun d' hd' => hitc d' (by rw [hval]; exact List.mem_cons_of_mem _ hd'))
        (fun d' hd' => by
          rw [hr1] at hd'
          rcases List.mem_append.mp hd' with hd' | hd'
          · exact hresc d' hd'
          · rw [List.mem_singleton.mp hd']; exact hcval)
    | Err e =>
      cases Result.ok_injective h
      intro v hv
      cases hv

/-- `Nested::restore_recursors` keeps the counts bound: when every generated recursor's counts are at most
`2 ^ 32`, so are every restored recursor's. -/
theorem restore_recursors_counts {nst : inductive.Nested} {inp inp' : parse.Input}
    {generated restored : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)}
    (h : inductive.Nested.restore_recursors nst inp generated recmap = Result.ok (.Ok restored, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hnst : NestedRestoreOK inp.t nst)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hrows : ∀ d ∈ generated.val, RowOK inp.t inp.env d)
    (hc : ∀ d ∈ generated.val, CountsBelow d) : ∀ d ∈ restored.val, CountsBelow d := by
  obtain ⟨pqs, hn⟩ := hnst
  unfold inductive.Nested.restore_recursors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold alloc.vec.IntoIteratorVec.into_iter at hiter
  cases Result.ok_injective hiter
  exact restore_recursors_loop_counts recmap nst pqs _ _ _ _ h hok hn hrecmap hrows
    (fun d hd => by simp [alloc.vec.Vec.new] at hd) hc (fun d hd => by simp [alloc.vec.Vec.new] at hd) _ rfl

end Layered.Check
