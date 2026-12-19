import Layered.Check.GenerateInner
import Layered.Check.GenerateInnerCalls
import Layered.Check.MinorPremise
import Layered.Check.DeclarationCount
import Layered.Check.ValidateAllDeps
import Layered.Check.MemberFlags
import Layered.Check.GenerateInnerBasics
import Layered.Check.MutualDecls

/-!
# Declaration count and recursor heads of a generated block

An accepted `generate_inner` (`inductive.rs`) inserts one row per former, constructor and generated recursor, and
`install_rules` overwrites the recursor rows at their own names, so the declaration count grows by exactly the
number of inserted rows. Each generated recursor names a block former as its inductive and a block constructor in
each rule.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint

namespace Layered.Check

theorem declare_loop_count :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () → ∀ rows, EnvRows inp.env rows →
        DeclCountGrowth inp.env res.2.env (sliceRest iter).length ∧
        EnvRows res.2.env ((sliceRest iter).foldl (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hnx, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at hnx; simp at hnx
    rw [hnil]
    exact ⟨DeclCountGrowth.empty _, hrows⟩
  | some d =>
    simp only at h
    obtain ⟨d1, hd1, hA⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, hB⟩ := bind_eq_ok hA
    simp only [Aeneas.Std.uncurry_apply_pair] at hB
    have := decl_clone_eq hd1
    subst d1
    cases r with
    | Err _ => cases Result.ok_injective hB; cases hok
    | Ok u =>
      cases u
      have hins' := insert_decl_env hins
      obtain ⟨hnone, htab, -⟩ := env_insert_rows hrows hins'
      obtain ⟨count, table⟩ := ih iter1 input1 res hB hok _ htab
      have hcons : sliceRest iter = d :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at hnx; simp at hnx
        | cons x xs => rw [hr] at hnx hrest; simp at hnx; rw [hnx, hrest]; rfl
      rw [hcons, List.length_cons, List.foldl_cons, Nat.add_comm]
      exact ⟨(DeclCountGrowth.insert hrows hnone hins').trans count, table⟩

theorem declare_constructors_loop_count (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = Result.ok res → res.1 = .Ok () →
      ∀ rows, EnvRows inp.env rows →
        DeclCountGrowth inp.env res.2.env (sliceRest iter).length ∧ ∃ rows', EnvRows res.2.env rows' := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h hok rows hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨DeclCountGrowth.empty _, rows, hrows⟩
  | some c =>
    simp only at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd
    subst this
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases Result.ok_injective h; cases hok
    | Ok _ =>
      simp only at h
      have hcons : sliceRest iter = c :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at ho1; simp at ho1
        | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
      have hins' := insert_decl_env hins
      obtain ⟨hnone, htab, -⟩ := env_insert_rows hrows hins'
      obtain ⟨count, table⟩ := ih iter1 input1 res h hok _ htab
      rw [hcons, List.length_cons, Nat.add_comm]
      exact ⟨(DeclCountGrowth.insert hrows hnone hins').trans count, table⟩

theorem declare_checked_inductives_loop_count (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (recursive : Bool) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error
        error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok out →
      ∀ inp', out = .inl inp' → ∀ rows, EnvRows inp.env rows →
      DeclCountGrowth inp.env inp'.env ((sliceRest iter.fst).zip (sliceRest iter.snd)).length ∧
        ∃ rows', EnvRows inp'.env rows' := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out h inp' hout rows hrows
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h
    cases Result.ok_injective h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨DeclCountGrowth.empty _, rows, hrows⟩
  · simp only at h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨sres, hs, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨e, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨d, hd, hs⟩ := bind_eq_ok hs
      have := decl_clone_eq hd
      subst this
      obtain ⟨v1, -, hs⟩ := bind_eq_ok hs
      obtain ⟨v2, -, hs⟩ := bind_eq_ok hs
      obtain ⟨a, -, hs⟩ := bind_eq_ok hs
      obtain ⟨i2, -, hs⟩ := bind_eq_ok hs
      obtain ⟨kindCtors, -, hs⟩ := bind_eq_ok hs
      obtain ⟨v3, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r, input1⟩, hins, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      cases r with
      | Err _ =>
        cases Result.ok_injective hs
        simp only at h
        cases Result.ok_injective h
      | Ok _ =>
        cases Result.ok_injective hs
        simp only at h
        have henv := insert_decl_env hins
        obtain ⟨hnone, htab, -⟩ := env_insert_rows hrows henv
        obtain ⟨count, table⟩ := ih iter1 input1 _ h inp' rfl _ htab
        rw [hfst, hsnd, List.zip_cons_cons, List.length_cons, Nat.add_comm]
        exact ⟨(DeclCountGrowth.insert hrows hnone henv).trans count, table⟩

theorem install_rules_loop_count :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp res : parse.Input),
      inductive.install_rules_loop iter inp = Result.ok res →
      ∀ rows, EnvRows inp.env rows → (∀ d ∈ sliceRest iter, ∃ old, rows d.name = some old) →
      DeclCountGrowth inp.env res.env 0 := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp res h rows hrows present
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    exact DeclCountGrowth.empty _
  | some d =>
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    simp only at h
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd1
    subst d1
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    obtain ⟨old, hold⟩ := present d (by rw [hcons]; exact List.mem_cons_self)
    have step : DeclCountGrowth inp.env inp1.env 0 := by
      unfold inductive.replace at hrep
      simp only [lift, alloc.sync.Arc.new, bind_ok] at hrep
      obtain ⟨e1, hpu, hrep⟩ := bind_eq_ok hrep
      cases Result.ok_injective hrep
      exact DeclCountGrowth.put_present ((hrows.map d.name).trans (congrArg Result.ok hold)) hpu
    obtain ⟨htab, -⟩ := replace_rows hrows hrep
    have rest := ih iter1 inp1 res h _ htab (fun d' hd' => by
      obtain ⟨x, hx⟩ := present d' (by rw [hcons]; exact List.mem_cons_of_mem _ hd')
      by_cases he : d'.name = d.name
      · exact ⟨d, by rw [he]; simp⟩
      · exact ⟨x, by rw [Function.update_of_ne he]; exact hx⟩)
    exact step.trans rest

/-- An accepted `generate_inner` grows the declaration count by its formers (one per `(former, index level)` pair),
its constructors and its generated recursors. -/
theorem generate_inner_decl_count {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result : U32} {indexLevels : alloc.vec.Vec U32}
    {rows : U32 → Option env.Decl}
    (run : inductive.generate_inner inp cfg checks inds ctors names =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), out, checksOut))
    (table : EnvRows inp.env rows) :
    DeclCountGrowth inp.env out.env
      ((inds.val.zip indexLevels.val).length + ctors.val.length + decls.val.length) := by
  obtain ⟨t, i, ps, levels, formerParams, local1, binders1, local2, binders2, formCtorNames, shapes, onlyProp,
    k, recPs, elim, p1, ck1, end1, t2, checks1, before2, p2, ck2, end2, t4, checks2, before3, p3,
    ck3, end3, t6, checks3, t7, e7, p4, ck4, end4, t9, checks4, depCtx, known, without, declared, checked,
    rulesChecks, -, -, -, -, -, -, -, -, -, -, -, -, formers, -, -, -, -, -, -, -, ctorsDecl, huniv,
    -, -, -, -, -, -, hwithout, declare, rules, install⟩ := generate_inner_calls run
  -- formers
  unfold inductive.declare_checked_inductives at formers
  obtain ⟨_, _, formers⟩ := bind_eq_ok formers
  obtain ⟨o, _, formers⟩ := bind_eq_ok formers
  change (if core.option.Option.is_none o then _ else _) = _ at formers
  split at formers
  · obtain ⟨e, -, formers⟩ := bind_eq_ok formers
    cases (Prod.mk.inj (Result.ok_injective formers)).1
  obtain ⟨i1, hi1, formers⟩ := bind_eq_ok formers
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  obtain ⟨iter, hiter, formers⟩ := bind_eq_ok formers
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨sres, hs, formers⟩ := bind_eq_ok formers
  cases sres with
  | inr p =>
    cases Result.ok_injective formers
    obtain ⟨e, he⟩ := declare_checked_inductives_loop_err inds ctors _ _ _ _ _ _ hs _ _ rfl
    cases he
  | inl inp2 =>
    have h' := Result.ok_injective formers
    simp only [Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    obtain ⟨count1, rows2, table2⟩ := declare_checked_inductives_loop_count inds ctors _ _ _ _ _ _ hs inp2 rfl rows
      table
    -- constructors
    unfold inductive.declare_constructors at ctorsDecl
    obtain ⟨citer, hciter, ctorsDecl⟩ := bind_eq_ok ctorsDecl
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hciter
    cases Result.ok_injective hciter
    obtain ⟨count2, rows3, table3⟩ := declare_constructors_loop_count _ _ _ _ ctorsDecl rfl rows2 table2
    -- the recursor universe
    have kept7 : DeclsKept before3.env e7 := by
      split at huniv
      · cases Result.ok_injective huniv
        exact DeclsKept.refl _
      · obtain ⟨⟨n, nextEnv⟩, fresh, huniv⟩ := bind_eq_ok huniv
        obtain ⟨_, _, huniv⟩ := bind_eq_ok huniv
        obtain ⟨_, _, huniv⟩ := bind_eq_ok huniv
        cases Result.ok_injective huniv
        exact (fresh_universe_interns fresh).1
    have table7 : EnvRows e7 rows3 := table3.kept kept7
    -- the rule-free recursors
    have names' : without.val = decls.val.map clearRules := by
      simpa only [vec_deref_val] using without_rules_val hwithout
    unfold inductive.declare at declare
    obtain ⟨diter, hditer, declare⟩ := bind_eq_ok declare
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hditer
    cases Result.ok_injective hditer
    obtain ⟨count3, table8⟩ := declare_loop_count _ { before3 with t := t9, env := e7 } _ declare rfl rows3 table7
    simp only [sliceRest, List.drop_zero, vec_deref_val] at count3 table8
    -- the computation rules keep the environment
    have checkedEnv : checked.env = declared.env := by
      rw [check_computation_rules_frame rules]
    -- the full recursors overwrite their rule-free rows
    unfold inductive.install_rules at install
    obtain ⟨iiter, hiiter, install⟩ := bind_eq_ok install
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiiter
    cases Result.ok_injective hiiter
    obtain ⟨inp1, hloop, install⟩ := bind_eq_ok install
    obtain ⟨_, _, install⟩ := bind_eq_ok install
    have hout : out = inp1 := (Prod.mk.inj (Result.ok_injective install)).1.symm
    have present : ∀ d ∈ decls.val, ∃ x, (without.val.foldl
        (fun (r : U32 → Option env.Decl) (e : env.Decl) => Function.update r e.name (some e)) rows3) d.name =
        some x := by
      intro d hd
      have hmem : clearRules d ∈ without.val := by rw [names']; exact List.mem_map_of_mem hd
      obtain ⟨x, hx⟩ := foldl_update_member env.Decl.name id without.val rows3 _ hmem
      exact ⟨x, by rw [← clearRules_name d]; exact hx⟩
    have count4 := install_rules_loop_count _ checked inp1 hloop _ (checkedEnv ▸ table8)
      (fun d hd => present d (by simpa only [sliceRest, List.drop_zero, vec_deref_val] using hd))
    rw [checkedEnv] at count4
    rw [hout]
    have total := count1.trans (count2.trans ((DeclCountGrowth.of_decls kept7.1).trans (count3.trans count4)))
    simp only [sliceRest, List.drop_zero, vec_deref_val, names', List.length_map, Nat.add_zero, Nat.zero_add] at total
    convert total using 1
    omega


/-- `Recursors::rule` (`inductive.rs:1926-1955`) records the constructor it was called with. -/
theorem recursors_rule_ctor {self : inductive.Recursors} {ck ck' : check.Checker} {ctor minor : U32}
    {fields : Slice U32} {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)} {r : env.Rule}
    (h : inductive.Recursors.rule self ck ctor fields recursive minor = Result.ok (r, ck')) : r.ctor = ctor := by
  unfold inductive.Recursors.rule at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  iterate 7 (obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h; simp only [Aeneas.Std.uncurry_apply_pair] at h)
  cases (Prod.mk.inj (Result.ok_injective h)).1
  rfl

/-- `Recursors::rules`' loop gives each new rule a constructor of the remaining constructors. -/
theorem recursors_rules_loop_ctors (self : inductive.Recursors) (b : Bool) (induct : U32) (first : Usize) :
    ∀ iter ck rules out, inductive.Recursors.rules_loop self iter b ck induct first rules = Result.ok out →
      ∀ r ∈ out.1.val, r ∈ rules.val ∨ ∃ c ∈ sliceRest iter.fst, r.ctor = c.d.«name» := by
  partial_induct inductive.Recursors.rules_loop
  intro loop ih iter ck rules out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨c, a, rfl, hfst, -⟩
  · simp only at h
    cases Result.ok_injective h
    exact fun r hr => .inl hr
  · obtain ⟨fields, recursive⟩ := a
    change (if (c.induct != induct) = true then _ else _) = _ at h
    split at h
    · intro r hr
      rcases ih iter1 ck rules out h r hr with old | ⟨c', hc', eq⟩
      · exact .inl old
      · exact .inr ⟨c', by rw [hfst]; exact List.mem_cons_of_mem _ hc', eq⟩
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r0, ck1⟩, hrule, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨rules1, hpush, h⟩ := bind_eq_ok h
      have hrules1 := Layered.Nbe.vec_push hpush
      intro r hr
      rcases ih iter1 ck1 rules1 out h r hr with old | ⟨c', hc', eq⟩
      · rw [hrules1] at old
        rcases List.mem_append.mp old with old | new
        · exact .inl old
        · rw [List.mem_singleton.mp new]
          exact .inr ⟨c, by rw [hfst]; exact List.mem_cons_self, recursors_rule_ctor hrule⟩
      · exact .inr ⟨c', by rw [hfst]; exact List.mem_cons_of_mem _ hc', eq⟩

theorem recursors_rules_ctors {self : inductive.Recursors} {ck ck' : check.Checker} {induct : U32}
    {ctors : Slice inductive.Ctor}
    {ctor_args : Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (h : inductive.Recursors.rules self ck induct ctors ctor_args first = Result.ok (rules, ck')) :
    ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.«name») := by
  unfold inductive.Recursors.rules at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  intro r hr
  rcases recursors_rules_loop_ctors self _ induct first _ ck _ _ h r hr with old | ⟨c, hc, eq⟩
  · simp [alloc.vec.Vec.new] at old
  · rw [eq]
    exact List.mem_map_of_mem (by simpa [sliceRest] using hc)

/-- The heads a generated recursor names: its inductive and the constructor of each rule. -/
def RecursorHeadsIn (inds : List U32) (ctors : List U32) (d : env.Decl) : Prop :=
  ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
    ind ∈ inds ∧ ∀ r ∈ rules.val, r.ctor ∈ ctors

theorem declarations_loop_heads (self : inductive.Recursors) (inds : Slice inductive.Ind)
    (infos : Slice inductive.Info) (ctors : Slice inductive.Ctor) (ctor_args : Slice CtorArgsT) (b : Bool) :
    ∀ iter ck generated minor_idx out,
      inductive.Recursors.declarations_loop self inds infos ctors ctor_args iter b ck generated minor_idx =
        Result.ok out →
      iter.iter.slice = inds →
      (∀ d ∈ generated.val, RecursorHeadsIn (inds.val.map (·.d.«name»)) (ctors.val.map (·.d.«name»)) d) →
      ∀ d ∈ out.1.val, RecursorHeadsIn (inds.val.map (·.d.«name»)) (ctors.val.map (·.d.«name»)) d := by
  partial_induct inductive.Recursors.declarations_loop
  intro loop ih iter ck generated minor_idx out h hsl hg
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases Layered.Nbe.Physical.enumerate_next_cases hnext with ⟨-, rfl⟩ | ⟨hlt, rfl, hsl1, -, -⟩
  · cases Result.ok_injective h
    exact hg
  · dsimp only at h
    have hmem : iter.iter.slice.val[iter.iter.i] ∈ inds.val := by rw [← hsl]; exact List.getElem_mem hlt
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    iterate 5 (obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h; simp only [Aeneas.Std.uncurry_apply_pair] at h)
    obtain ⟨⟨rules, _⟩, hrules, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨gen1, hpush, h⟩ := bind_eq_ok h
    have hgen1 := Layered.Nbe.vec_push hpush
    refine ih _ _ _ _ _ h (by rw [hsl1, hsl]) fun d hd => ?_
    rw [hgen1] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hg d hd
    · simp only [List.mem_singleton] at hd
      subst hd
      intro np ni nm nmin rules' k ind hk
      simp only [env.Kind.Recursor.injEq] at hk
      obtain ⟨-, -, -, -, rfl, -, rfl⟩ := hk
      exact ⟨List.mem_map_of_mem hmem, recursors_rules_ctors hrules⟩

/-- `recursor_declarations` names a block former and block constructors in each recursor it generates. -/
theorem recursor_declarations_heads {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck')) :
    ∀ d ∈ decls.val, RecursorHeadsIn (inds.val.map (·.d.«name»)) (ctors.val.map (·.d.«name»)) d := by
  unfold inductive.recursor_declarations at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, _⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
  obtain ⟨⟨r1, _⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val1 =>
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r2, _⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val2 =>
  rcases val2 with ⟨minors, cargs⟩
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨v, _⟩, hdecl, h⟩ := bind_eq_ok h
  have hv := (Prod.mk.inj (Result.ok_injective h)).1
  simp only [core.result.Result.Ok.injEq] at hv
  subst hv
  unfold inductive.Recursors.declarations at hdecl
  obtain ⟨i, hi, hdecl⟩ := bind_eq_ok hdecl
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, hdecl⟩ := bind_eq_ok hdecl
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at hiter
  cases Result.ok_injective hiter
  exact declarations_loop_heads _ inds _ ctors _ _ _ _ _ _ _ hdecl rfl (by simp [alloc.vec.Vec.new])

end Layered.Check
