import Layered.Check.StageTrack
import Layered.Check.TypeFormers

/-!
# The flag of the rows an inductive block writes

`inductive::generate_inner` writes the block's families (`declare_checked_inductives`), constructors
(`declare_constructors`), recursors (`declare`, `inductive.rs:3014-3019`) and their rules (`install_rules`). Each row
copies the safety flag of a member: the families and constructors their own, the recursors their family's
(`Recursors::declarations`, `inductive.rs:1627-1666`). So when the members share one flag, every row the run writes
carries it (`WritesU`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- Every row of `ev'` is a row of `ev` or has flag `U`. -/
def WritesU (U : Bool) (ev ev' : env.Environment) : Prop :=
  ∀ n d, lookupDeclInMap ev'.decls n = Result.ok (some d) → lookupDeclInMap ev.decls n = Result.ok (some d) ∨ d.unsafe_ = U

theorem WritesU.refl (U : Bool) (ev : env.Environment) : WritesU U ev ev := fun _ _ h => .inl h

theorem WritesU.trans {U : Bool} {a b c : env.Environment} (h1 : WritesU U a b) (h2 : WritesU U b c) :
    WritesU U a c := fun n d h => by
  rcases h2 n d h with h | h
  · exact h1 n d h
  · exact .inr h

theorem WritesU.of_decls {U : Bool} {ev ev' : env.Environment} (h : ev'.decls = ev.decls) : WritesU U ev ev' :=
  fun _ _ hx => .inl (by rw [← h]; exact hx)

/-- A row update at `d.name` with flag `U` writes flag `U`. -/
theorem WritesU.update {U : Bool} {ev ev' : env.Environment} {R : U32 → Option env.Decl} {d : env.Decl}
    (hR : EnvRows ev R) (hR' : EnvRows ev' (Function.update R d.name (some d))) (hd : d.unsafe_ = U) :
    WritesU U ev ev' := fun n x hx => by
  have e := Result.ok_injective (hx.symm.trans (hR'.map n))
  by_cases hn : n = d.name
  · subst hn
    rw [Function.update_self] at e
    cases e
    exact .inr hd
  · rw [Function.update_of_ne hn] at e
    exact .inl (by rw [hR.map, e])

theorem WritesU.insert {U : Bool} {ev ev' : env.Environment} {R : U32 → Option env.Decl} {d : env.Decl}
    (hR : EnvRows ev R) (hi : env.Environment.insert ev d = Result.ok (.Ok (), ev')) (hd : d.unsafe_ = U) :
    WritesU U ev ev' ∧ EnvRows ev' (Function.update R d.name (some d)) ∧ ev'.names = ev.names := by
  obtain ⟨-, hR', hn, -⟩ := env_insert_rows hR hi
  exact ⟨WritesU.update hR hR' hd, hR', hn⟩

theorem WritesU.replace {U : Bool} {inp out : parse.Input} {R : U32 → Option env.Decl} {d : env.Decl}
    (hR : EnvRows inp.env R) (h : inductive.replace inp d = Result.ok out) (hd : d.unsafe_ = U) :
    WritesU U inp.env out.env ∧ EnvRows out.env (Function.update R d.name (some d)) ∧
      out.env.names = inp.env.names := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hpu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hR', hn, -⟩ := env_put_rows hR hpu rfl rfl rfl rfl rfl
  exact ⟨WritesU.update hR hR' hd, hR', hn⟩

/-- `declare_checked_inductives`' loop writes each family with its own flag. -/
theorem declare_checked_inductives_loop_flags (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (recursive : Bool) (result : U32) (U : Bool) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error
        error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok out →
      (∀ i ∈ sliceRest iter.fst, i.d.unsafe_ = U) → ∀ R, EnvRows inp.env R →
      (∀ i, out = .inl i → (∃ R', EnvRows i.env R') ∧ WritesU U inp.env i.env ∧ i.env.names = inp.env.names) ∧
        ∀ p, out = .inr p → ∃ e, p.1 = .Err e := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out h hU R hR
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, hfst, -⟩
  · cases Result.ok_injective h
    exact ⟨fun i hi => by cases hi; exact ⟨⟨R, hR⟩, WritesU.refl _ _, rfl⟩, fun p hp => (by cases hp)⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨sres, hs, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨e, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact ⟨fun i hi => (by cases hi), fun p hp => by cases hp; exact ⟨e, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨d, hd, hs⟩ := bind_eq_ok hs
      have hdd := decl_clone_eq hd
      subst hdd
      iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r, input1⟩, hins, hs⟩ := bind_eq_ok hs
      cases r with
      | Ok _ =>
        have hins' := insert_decl_env hins
        cases Result.ok_injective hs
        obtain ⟨hw, hR', hn⟩ := WritesU.insert hR hins' (hU i1 (by rw [hfst]; exact List.mem_cons_self))
        obtain ⟨hin, hout⟩ :=
          ih _ _ _ h (fun i hi => hU i (by rw [hfst]; exact List.mem_cons_of_mem _ hi)) _ hR'
        exact ⟨fun i hi => ⟨(hin i hi).1, hw.trans (hin i hi).2.1, (hin i hi).2.2.trans hn⟩, hout⟩
      | Err err =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact ⟨fun i hi => (by cases hi), fun p hp => by cases hp; exact ⟨err, rfl⟩⟩

theorem declare_checked_inductives_flags {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {index_levels : Slice U32}
    {U : Bool} {R : U32 → Option env.Decl} (hU : ∀ i ∈ inds.val, i.d.unsafe_ = U) (hR : EnvRows inp.env R)
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = Result.ok (.Ok (), out)) :
    (∃ R', EnvRows out.env R') ∧ WritesU U inp.env out.env ∧ out.env.names = inp.env.names := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  change (if core.option.Option.is_none o then _ else _) = _ at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at hi1
    cases Result.ok_injective hi1
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
    cases Result.ok_injective hiter
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨hin, hout⟩ := declare_checked_inductives_loop_flags inds ctors names recursive result U _ _ _ hs
      (fun i hi => hU i (by simpa [sliceRest] using hi)) R hR
    cases s with
    | inl i2 => cases Result.ok_injective h; exact hin _ rfl
    | inr p =>
      cases Result.ok_injective h
      obtain ⟨e, he⟩ := hout _ rfl
      cases he

/-- `declare_constructors`' loop writes each constructor with its own flag. -/
theorem declare_constructors_loop_flags (np : Usize) (U : Bool) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = Result.ok res → res.1 = .Ok () →
      (∀ c ∈ sliceRest iter, c.d.unsafe_ = U) → ∀ R, EnvRows inp.env R →
      (∃ R', EnvRows res.2.env R') ∧ WritesU U inp.env res.2.env ∧ res.2.env.names = inp.env.names := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h hok hU R hR
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hhd, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨⟨R, hR⟩, WritesU.refl _ _, rfl⟩
  | some c =>
    have hc : c ∈ sliceRest iter := List.mem_of_mem_head? hhd.symm
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have hdd := decl_clone_eq hd
    subst hdd
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    cases r with
    | Ok _ =>
      have hins' := insert_decl_env hins
      obtain ⟨hw, hR', hn⟩ := WritesU.insert hR hins' (hU c hc)
      obtain ⟨hr, hw', hn'⟩ := ih _ _ _ h hok (fun x hx => hU x (by
        rw [hrest] at hx; exact List.mem_of_mem_tail hx)) _ hR'
      exact ⟨hr, hw.trans hw', hn'.trans hn⟩
    | Err _ => cases Result.ok_injective h; cases hok
theorem declare_constructors_flags {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize} {U : Bool}
    {R : U32 → Option env.Decl} (hU : ∀ c ∈ ctors.val, c.d.unsafe_ = U) (hR : EnvRows inp.env R)
    (h : inductive.declare_constructors inp ctors np = Result.ok (.Ok (), out)) :
    (∃ R', EnvRows out.env R') ∧ WritesU U inp.env out.env ∧ out.env.names = inp.env.names := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact declare_constructors_loop_flags np U _ _ _ h rfl (fun c hc => hU c (by simpa [sliceRest] using hc)) R hR

/-- `inductive::declare`'s loop writes its declarations' flags. -/
theorem declare_loop_flags (U : Bool) :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () →
      (∀ d ∈ sliceRest iter, d.unsafe_ = U) → ∀ R, EnvRows inp.env R →
      (∃ R', EnvRows res.2.env R') ∧ WritesU U inp.env res.2.env ∧ res.2.env.names = inp.env.names := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok hU R hR
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hhd, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨⟨R, hR⟩, WritesU.refl _ _, rfl⟩
  | some d =>
    have hdm : d ∈ sliceRest iter := List.mem_of_mem_head? hhd.symm
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    rw [decl_clone_eq hd1] at h
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Ok _ =>
      have hins' := insert_decl_env hins
      obtain ⟨hw, hR', hn⟩ := WritesU.insert hR hins' (hU d hdm)
      obtain ⟨hr, hw', hn'⟩ := ih _ _ _ h hok (fun x hx => hU x (by
        rw [hrest] at hx; exact List.mem_of_mem_tail hx)) _ hR'
      exact ⟨hr, hw.trans hw', hn'.trans hn⟩
    | Err _ => cases Result.ok_injective h; cases hok
theorem declare_flags {inp out : parse.Input} {decls : Slice env.Decl} {U : Bool} {R : U32 → Option env.Decl}
    (hU : ∀ d ∈ decls.val, d.unsafe_ = U) (hR : EnvRows inp.env R)
    (h : inductive.declare inp decls = Result.ok (.Ok (), out)) :
    (∃ R', EnvRows out.env R') ∧ WritesU U inp.env out.env ∧ out.env.names = inp.env.names := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact declare_loop_flags U _ _ _ h rfl (fun d hd => hU d (by simpa [sliceRest] using hd)) R hR

/-- `install_rules`' loop writes its declarations' flags. -/
theorem install_rules_loop_flags (U : Bool) :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
      inductive.install_rules_loop iter inp = Result.ok out →
      (∀ d ∈ sliceRest iter, d.unsafe_ = U) → ∀ R, EnvRows inp.env R →
      (∃ R', EnvRows out.env R') ∧ WritesU U inp.env out.env ∧ out.env.names = inp.env.names := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out h hU R hR
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hhd, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨⟨R, hR⟩, WritesU.refl _ _, rfl⟩
  | some d =>
    have hdm : d ∈ sliceRest iter := List.mem_of_mem_head? hhd.symm
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    rw [decl_clone_eq hd1] at h
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    obtain ⟨hw, hR', hn⟩ := WritesU.replace hR hrep (hU d hdm)
    obtain ⟨hr, hw', hn'⟩ := ih _ _ _ h (fun x hx => hU x (by rw [hrest] at hx; exact List.mem_of_mem_tail hx)) _ hR'
    exact ⟨hr, hw.trans hw', hn'.trans hn⟩

theorem install_rules_flags {inp out : parse.Input} {decls : Slice env.Decl} {U : Bool} {R : U32 → Option env.Decl}
    (hU : ∀ d ∈ decls.val, d.unsafe_ = U) (hR : EnvRows inp.env R)
    {checks checks' : nbe.Store} (h : inductive.install_rules inp checks decls = Result.ok (out, checks')) :
    (∃ R', EnvRows out.env R') ∧ WritesU U inp.env out.env ∧ out.env.names = inp.env.names := by
  unfold inductive.install_rules at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨input1, hloop, h⟩ := bind_eq_ok h
  obtain ⟨checks1, -, h⟩ := bind_eq_ok h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  exact install_rules_loop_flags U _ inp input1 hloop (fun d hd => hU d (by simpa [sliceRest] using hd)) R hR
/-- `Recursors::declarations`' loop gives each recursor its family's flag. -/
theorem declarations_loop_flags (self : inductive.Recursors) (inds : Slice inductive.Ind)
    (infos : Slice inductive.Info) (ctors : Slice inductive.Ctor) (ctor_args : Slice CtorArgsT) (b : Bool) (U : Bool)
    (hU : ∀ i ∈ inds.val, i.d.unsafe_ = U) :
    ∀ iter ck generated minor_idx out,
      inductive.Recursors.declarations_loop self inds infos ctors ctor_args iter b ck generated minor_idx = Result.ok out →
      iter.iter.slice = inds → (∀ d ∈ generated.val, d.unsafe_ = U) → ∀ d ∈ out.1.val, d.unsafe_ = U := by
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
    iterate 6 (obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h; simp only [Aeneas.Std.uncurry_apply_pair] at h)
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨gen1, hpush, h⟩ := bind_eq_ok h
    have hgen1 := Layered.Nbe.vec_push hpush
    refine ih _ _ _ _ _ h (by rw [hsl1, hsl]) fun d hd => ?_
    rw [hgen1] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hg d hd
    · simp only [List.mem_singleton] at hd
      subst hd
      exact hU _ hmem

/-- `recursor_declarations` gives each recursor a member's flag. -/
theorem recursor_declarations_flags {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl} {U : Bool}
    (hU : ∀ i ∈ inds.val, i.d.unsafe_ = U)
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck')) :
    ∀ d ∈ decls.val, d.unsafe_ = U := by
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
  exact declarations_loop_flags _ inds _ ctors _ _ U hU _ _ _ _ _ hdecl rfl (by simp [alloc.vec.Vec.new])

theorem clearRules_unsafe (d : env.Decl) : (clearRules d).unsafe_ = d.unsafe_ := by
  unfold clearRules; split <;> rfl

/-- `inductive::generate_inner` (`inductive.rs:1001-1080`) on acceptance, when the members share flag `U`, writes only
rows with flag `U`, and keeps the name arena's cells. -/
theorem generate_inner_flags {cfg : limits.Config} {inp out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result : U32}
    {indexLevels : alloc.vec.Vec U32} {U : Bool} {R : U32 → Option env.Decl}
    (hU : ∀ i ∈ inds.val, i.d.unsafe_ = U) (hUc : ∀ c ∈ ctors.val, c.d.unsafe_ = U) (hR : EnvRows inp.env R)
    {checks checks' : nbe.Store}
    (run : inductive.generate_inner inp cfg checks inds ctors recnames =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), out, checks')) :
    WritesU U inp.env out.env ∧ NamesKeep inp.env out.env := by
  obtain ⟨t, i, ps, levels, formerParams, local1, binders1, local2, binders2, formCtorNames, shapes, onlyProp, k,
    recPs, elim, p1, ck1, end1, t2, checks1, before2, p2, ck2, end2, t4, checks2, before3, p3, ck3, end3, t6,
    checks3, t7, e7, p4, ck4, end4, t9, checks4, depCtx, known, without, declared, checked, rulesChecks, -, -, -,
    -, -, -, -, -, -, -, -, -, hdci, -, -, -, -, -, -, -, hdc, hbr, -, hrd, -, -, -, hdep, hwr, hdcl, hcr, hir⟩ :=
    generate_inner_calls run
  have hR1 : EnvRows { inp with t := t2 }.env R := hR
  obtain ⟨⟨R2, hR2⟩, hw2, hn2⟩ :=
    declare_checked_inductives_flags hU (R := R) hR1 hdci
  obtain ⟨⟨R3, hR3⟩, hw3, hn3⟩ :=
    declare_constructors_flags (inp := { before2 with t := t6 }) hUc (R := R2) hR2 hdc
  have hk4 : DeclsKept before3.env e7 ∧ NamesKeep before3.env e7 := by
    split at hbr
    · cases Result.ok_injective hbr
      exact ⟨DeclsKept.refl _, NamesKeep.refl _⟩
    · obtain ⟨⟨n, e1'⟩, hfu, hbr⟩ := bind_eq_ok hbr
      obtain ⟨_, -, hbr⟩ := bind_eq_ok hbr
      obtain ⟨⟨_, _⟩, -, hbr⟩ := bind_eq_ok hbr
      cases Result.ok_injective hbr
      obtain ⟨hd, -, hk, -⟩ := fresh_universe_interns hfu
      exact ⟨hd, hk⟩
  have hRd : EnvRows e7 R3 := hR3.kept hk4.1
  have hdecls := recursor_declarations_flags hU hrd
  obtain ⟨⟨R5, hR5⟩, hw5, hn5⟩ := declare_flags (U := U) (fun d hd => by
    rw [vec_deref_val, without_rules_val hwr] at hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    rw [clearRules_unsafe]; exact hdecls x (by simpa [alloc.vec.Vec.deref] using hx)) hRd hdcl
  have ec : checked.env = declared.env := by rw [check_computation_rules_frame hcr]
  obtain ⟨-, hw6, hn6⟩ := install_rules_flags (U := U) (fun d hd => hdecls d (by simpa [alloc.vec.Vec.deref] using hd))
    (by rw [ec]; exact hR5) hir
  refine ⟨(WritesU.refl U inp.env).trans (hw2.trans ((WritesU.refl U before2.env).trans
    (hw3.trans ((WritesU.of_decls hk4.1.1).trans (hw5.trans ((WritesU.of_decls (by rw [ec])).trans
    hw6)))))), fun hw => ?_⟩
  have n3 : before3.env.names = inp.env.names := hn3.trans hn2
  obtain ⟨hw4, hx4⟩ := hk4.2 (by rw [n3]; exact hw)
  have n6 : out.env.names = e7.names := by rw [hn6, ec, hn5]
  rw [n6]
  rw [n3] at hx4
  exact ⟨hw4, hx4⟩

/-- `install_inductive_metadata`'s loop writes each family's row with its own flag. -/
theorem install_inductive_metadata_loop_flags (recursive reflexive : Bool) (nested : Usize) (result : U32) (U : Bool) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok res →
      (∀ i ∈ sliceRest iter.fst, i.d.unsafe_ = U) → ∀ R, EnvRows inp.env R →
      (∃ R', EnvRows res.env R') ∧ WritesU U inp.env res.env ∧ res.env.names = inp.env.names := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h hU R hR
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, hfst, -⟩
  · simp only at h1
    cases Result.ok_injective h1
    exact ⟨⟨R, hR⟩, WritesU.refl _ _, rfl⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    iterate 5 obtain ⟨_, -, h2⟩ := bind_eq_ok h2
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h2
    have hdd := decl_clone_eq hd
    subst hdd
    obtain ⟨hw, hR', hn⟩ := WritesU.replace hR hrep (hU i1 (by rw [hfst]; exact List.mem_cons_self))
    obtain ⟨hr, hw', hn'⟩ :=
      ih _ _ _ h6 (fun i hi => hU i (by rw [hfst]; exact List.mem_cons_of_mem _ hi)) _ hR'
    exact ⟨hr, hw.trans hw', hn'.trans hn⟩

theorem install_inductive_metadata_flags {inp out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32} {U : Bool}
    {R : U32 → Option env.Decl} (hU : ∀ i ∈ inds.val, i.d.unsafe_ = U) (hR : EnvRows inp.env R)
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = Result.ok out) :
    (∃ R', EnvRows out.env R') ∧ WritesU U inp.env out.env ∧ out.env.names = inp.env.names := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  exact install_inductive_metadata_loop_flags recursive reflexive nested result U _ _ _ h2
    (fun i hi => hU i (by simpa [sliceRest] using hi)) R hR

end Layered.Check
