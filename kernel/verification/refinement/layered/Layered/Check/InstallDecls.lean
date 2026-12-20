import Layered.Check.RawReaders
import Layered.Check.Instantiate
import Layered.Check.DeclInsertDeps
import Layered.Check.DepForLiterals
import Layered.Check.InstallUninterpreted
import Layered.Session.Declare
import LeapRefinement.Models.Host
import LeapRefinement.Host.DiagnosticMapErr

/-!
# Closed Declarations across `install` (`parse.rs:1121-1239`)

`install` admits a row only after walking its type and its value: the dependency walk of a safe row checks every
constant and literal below each root against the marks, and the structural walk of an unsafe or partial row checks
them without marks, letting a definition's body name the row itself. So the installed row's constants are declared
once it is inserted and its literals' support names are spelled; every older row keeps its declarations and
spellings, and the marks stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### The structural walk (`check_uninterpreted_expr`, `parse.rs:1375-1457`) -/

/-- What the structural walk checks of a node it pops: each constant is declared or a member of the scope, and the
literal support is spelled. -/
abbrev UninterpGood (inp : parse.Input) (scope : List (U32 × Usize)) (x : expr_ast.Node) : Prop :=
  (∀ n ∈ nodeConsts x, Declared inp n ∨ ∃ p ∈ scope, p.1 = n) ∧ LitSpelled inp.env x

/-- Every visited node is a checked node whose children are visited or pending. -/
def UClosed (inp : parse.Input) (scope : List (U32 × Usize))
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) (todo : List U32) :
    Prop :=
  ∀ u, hashSetMem seen u → ∀ x, termCell inp.t.scope u.val = some x → UninterpGood inp scope x ∧
    ∀ c ∈ nodeChildren x, hashSetMem seen c ∨ c ∈ todo

abbrev USeen := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

theorem useen_insert {seen seen1 : USeen} {e : U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen e = Result.ok (b, seen1)) :
    (b = false → hashSetMem seen e) ∧ ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u := by
  obtain ⟨hfr, hmem, hother⟩ := hashSet_insert_spec _ _ _ eqSpec_u32 _ _ _ _ h
  refine ⟨fun hb => ?_, fun u => ?_⟩
  · subst hb
    unfold hashSetMem
    cases hl : (seen.map.contents.lookup e) with
    | none => rw [hl] at hfr; cases hfr
    | some _ => rfl
  · by_cases hu : u = e
    · subst hu; exact ⟨fun _ => .inl rfl, fun _ => hmem⟩
    · rw [hother u hu]; exact ⟨.inr, fun h => h.resolve_left hu⟩

/-- Popping a visited node keeps the walk closed. -/
theorem uclosed_skip {inp : parse.Input} {scope : List (U32 × Usize)} {seen seen1 : USeen} {tail : List U32}
    {e root : U32} (hcl : UClosed inp scope seen (tail ++ [e])) (he : hashSetMem seen e)
    (hmem : ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u)
    (hroot : hashSetMem seen root ∨ root ∈ tail ++ [e]) :
    UClosed inp scope seen1 tail ∧ (hashSetMem seen1 root ∨ root ∈ tail) := by
  have back : ∀ u, hashSetMem seen1 u → hashSetMem seen u := fun u hu =>
    ((hmem u).mp hu).elim (fun h => h ▸ he) id
  have fwd : ∀ u, hashSetMem seen u → hashSetMem seen1 u := fun u hu => (hmem u).mpr (.inr hu)
  have step : ∀ c, hashSetMem seen c ∨ c ∈ tail ++ [e] → hashSetMem seen1 c ∨ c ∈ tail := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl (fwd c hc)
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr hc
      · rw [List.mem_singleton.mp hc]; exact .inl (fwd e he)
  refine ⟨fun u hu x hx => ?_, step root hroot⟩
  obtain ⟨hg, hch⟩ := hcl u (back u hu) x hx
  exact ⟨hg, fun c hc => step c (hch c hc)⟩

/-- Checking a fresh node and pushing its children keeps the walk closed. -/
theorem uclosed_fresh {inp : parse.Input} {scope : List (U32 × Usize)} {seen seen1 : USeen} {tail todo' : List U32}
    {e root : U32} (hcl : UClosed inp scope seen (tail ++ [e]))
    (hmem : ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u)
    (hg : ∀ x, termCell inp.t.scope e.val = some x → UninterpGood inp scope x ∧ ∀ c ∈ nodeChildren x, c ∈ todo')
    (htail : ∀ c ∈ tail, c ∈ todo')
    (hroot : hashSetMem seen root ∨ root ∈ tail ++ [e]) :
    UClosed inp scope seen1 todo' ∧ (hashSetMem seen1 root ∨ root ∈ todo') := by
  have fwd : ∀ u, hashSetMem seen u → hashSetMem seen1 u := fun u hu => (hmem u).mpr (.inr hu)
  have step : ∀ c, hashSetMem seen c ∨ c ∈ tail ++ [e] → hashSetMem seen1 c ∨ c ∈ todo' := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl (fwd c hc)
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr (htail c hc)
      · rw [List.mem_singleton.mp hc]; exact .inl ((hmem e).mpr (.inl rfl))
  refine ⟨fun u hu x hx => ?_, step root hroot⟩
  rcases (hmem u).mp hu with rfl | hu
  · obtain ⟨hgx, hch⟩ := hg x hx
    exact ⟨hgx, fun c hc => .inr (hch c hc)⟩
  · obtain ⟨hg', hch'⟩ := hcl u hu x hx
    exact ⟨hg', fun c hc => step c (hch' c hc)⟩

/-- A closed walk with nothing pending: every constant below a visited node is declared or in scope. -/
theorem UClosed.reach {inp : parse.Input} {scope : List (U32 × Usize)} {seen : USeen}
    (h : UClosed inp scope seen ([])) {u n : U32} (hr : ConstReach (termCell inp.t.scope) u n) :
    hashSetMem seen u → Declared inp n ∨ ∃ p ∈ scope, p.1 = n := by
  induction hr with
  | here hx hn =>
    intro hm
    exact (h _ hm _ hx).1.1 _ hn
  | child hx hc _ ih =>
    intro hm
    exact ih (((h _ hm _ hx).2 _ hc).resolve_right List.not_mem_nil)

/-- A closed walk with nothing pending: every literal below a visited node has its support spelled. -/
theorem UClosed.literal {inp : parse.Input} {scope : List (U32 × Usize)} {seen : USeen}
    (h : UClosed inp scope seen ([])) {u : U32} (hm : hashSetMem seen u) {nm : Lean.Name}
    (hl : LiteralAt (termCell inp.t.scope) u nm) : Spelled inp.env nm := by
  obtain ⟨e, below, needs⟩ := hl
  have hit : hashSetMem seen e := by
    clear needs
    induction below with
    | root => exact hm
    | child _ cell mem ih =>
      exact (((h _ ih _ cell).2 _ mem).resolve_right List.not_mem_nil)
  rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
  · exact (h _ hit _ cell).1.2 nm mem
  · exact (h _ hit _ cell).1.2 nm mem

theorem scope_find {scope : Slice (U32 × Usize)} {nm : U32} {p : U32 × Usize} {it' : core.slice.iter.Iter (U32 × Usize)}
    {it : core.slice.iter.Iter (U32 × Usize)} (hit : core.slice.Slice.iter scope = Result.ok it)
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
      parse.Input.check_uninterpreted_expr.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32UsizeBool
      it nm = Result.ok (some p, it')) : ∃ q ∈ scope.val, q.1 = nm := by
  have hq := find_some_spec (Q := fun q : U32 × Usize => q.1 = nm) (fun x b p' hc => by
    simp only [parse.Input.check_uninterpreted_expr.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32UsizeBool.call_mut] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    exact ⟨rfl, fun hb => by simpa using hb⟩) h
  have hrest : sliceRest it = scope.val := by
    unfold core.slice.Slice.iter at hit
    cases Result.ok_injective hit
    simp [sliceRest]
  exact ⟨p, hrest ▸ hq.1, hq.2⟩

/-- The structural walk's loop returns an error input only with an error. -/
theorem uninterp_loop_inr (params : Slice U32) (scope : Slice (U32 × Usize)) (root : U32) (rej : Bool)
    (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (seen : USeen)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rej m seen = Result.ok res →
      ∀ p, res = .inr p → ∃ e, p.1 = .Err e := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h p hp
  obtain ⟨⟨o, ret1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    cases hp
  | some e =>
    obtain ⟨⟨b, seen1⟩, -, h⟩ := bind_eq_ok h
    cases b with
    | false => exact ih _ _ _ _ h p hp
    | true =>
      obtain ⟨s, -, h⟩ := bind_eq_ok h
      obtain ⟨nv, -, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
      rcases s1 with ⟨seen2, todo2, a, b1⟩ | ⟨self1, seen2, todo2⟩ | q
      · obtain ⟨t1, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨t2, -, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective hs3
        exact ih _ _ _ _ h p hp
      · cases Result.ok_injective hs2
        cases Result.ok_injective hs3
        exact ih _ _ _ _ h p hp
      · cases Result.ok_injective hs2
        cases Result.ok_injective hs3
        cases Result.ok_injective h
        cases hp
        cases nv with
        | «Sort» level =>
          obtain ⟨b1, -, hs1⟩ := bind_eq_ok hs1
          cases b1 with
          | true => cases Result.ok_injective hs1
          | false =>
            obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact ⟨_, rfl⟩
        | Const nm empty =>
          obtain ⟨a1, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨i1, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact ⟨_, rfl⟩
          · obtain ⟨it, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨o2, it2⟩, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨c2, hc2, hs1⟩ := bind_eq_ok hs1
            obtain ⟨c3, hc3, hs1⟩ := bind_eq_ok hs1
            rcases c3 with ⟨r, t⟩ | t
            · cases Result.ok_injective hs1
              rcases c2 with ⟨seen2, todo2, arity⟩ | p2
              · obtain ⟨levels, -, hc3⟩ := bind_eq_ok hc3
                obtain ⟨i2, -, hc3⟩ := bind_eq_ok hc3
                obtain ⟨c4, -, hc3⟩ := bind_eq_ok hc3
                rcases c4 with ⟨e4, t4⟩ | t4
                · cases Result.ok_injective hc3
                  exact ⟨_, rfl⟩
                · cases Result.ok_injective hc3
              · cases Result.ok_injective hc3
                cases o2 with
                | some p3 => cases Result.ok_injective hc2
                | none =>
                  obtain ⟨r0, -, hc2⟩ := bind_eq_ok hc2
                  obtain ⟨c5, hc5, hc2⟩ := bind_eq_ok hc2
                  rcases c5 with r1 | t5
                  · cases Result.ok_injective hc2
                    cases r0 with
                    | Err e0 =>
                      cases Result.ok_injective hc5
                      exact ⟨_, rfl⟩
                    | Ok val =>
                      obtain ⟨c6, hc6, hc5⟩ := bind_eq_ok hc5
                      rcases c6 with t6 | r6
                      · cases Result.ok_injective hc5
                      · cases Result.ok_injective hc5
                        split at hc6
                        · split at hc6
                          · iterate 8 obtain ⟨_, -, hc6⟩ := bind_eq_ok hc6
                            cases Result.ok_injective hc6
                            exact ⟨_, rfl⟩
                          · cases Result.ok_injective hc6
                        · cases Result.ok_injective hc6
                  · cases Result.ok_injective hc2
            · cases Result.ok_injective hs1
        | Proj nm k arg =>
          obtain ⟨a1, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨i1, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact ⟨_, rfl⟩
          · obtain ⟨r0, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨c2, hc2, hs1⟩ := bind_eq_ok hs1
            rcases c2 with r1 | t
            · cases Result.ok_injective hs1
              cases r0 with
              | Err e0 =>
                cases Result.ok_injective hc2
                exact ⟨_, rfl⟩
              | Ok val =>
                obtain ⟨c3, hc3, hc2⟩ := bind_eq_ok hc2
                rcases c3 with ⟨seen2, todo2⟩ | r3
                · obtain ⟨t3, -, hc2⟩ := bind_eq_ok hc2
                  cases Result.ok_injective hc2
                · cases Result.ok_injective hc2
                  split at hc3
                  · split at hc3
                    · iterate 8 obtain ⟨_, -, hc3⟩ := bind_eq_ok hc3
                      cases Result.ok_injective hc3
                      exact ⟨_, rfl⟩
                    · cases Result.ok_injective hc3
                  · cases Result.ok_injective hc3
            · cases Result.ok_injective hs1
        | Nat =>
          obtain ⟨sl, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r, -, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Ok u => cases Result.ok_injective hs1
          | Err e1 =>
            cases Result.ok_injective hs1
            exact ⟨_, rfl⟩
        | Str =>
          obtain ⟨⟨r, self1⟩, -, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Ok u => cases Result.ok_injective hs1
          | Err e1 =>
            cases Result.ok_injective hs1
            exact ⟨_, rfl⟩
        | Let a b1 c =>
          obtain ⟨r2, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r3, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r4, -, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
        | Bound _ | Free _ | App _ _ | Lam _ _ | Pi _ _ => cases Result.ok_injective hs1

/-- The structural walk's loop (`parse.rs:1391-1457`): when it returns, the visited set is closed, contains the
root, and the input differs from the start only in its string-package flag, which is set only after the string
support was checked. -/
theorem uninterp_loop_ok (inp0 : parse.Input) (params : Slice U32) (scope : Slice (U32 × Usize)) (root : U32)
    (rej : Bool) (m : scope_backend.Meta) (hnt : NameTablesOK inp0.env) (hwf : TermStoreWF inp0.t.scope) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (seen : USeen)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rej m seen = Result.ok res →
      ∀ out, res = .inl out → SPOnly self inp0 →
      (self.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) →
      UClosed inp0 scope.val seen todo.val → (hashSetMem seen root ∨ root ∈ todo.val) →
      SPOnly out inp0 ∧ (out.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) ∧
        ∃ seen' : USeen, UClosed inp0 scope.val seen' ([]) ∧ hashSetMem seen' root := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h out hout hsp hc hcl hroot
  obtain ⟨⟨o, ret1⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨htd, ho⟩ := vec_pop_last hpop
  obtain ⟨sp0, rfl⟩ := hsp
  cases o with
  | none =>
    cases Result.ok_injective h
    cases hout
    have hnil : todo.val = [] := List.getLast?_eq_none_iff.mp ho.symm
    rw [hnil] at hcl hroot
    exact ⟨⟨sp0, rfl⟩, hc, seen, hcl, hroot.resolve_right List.not_mem_nil⟩
  | some e =>
    have htodo : todo.val = ret1.val ++ [e] := by
      rw [htd]
      exact (List.dropLast_append_getLast? e ho.symm).symm
    rw [htodo] at hcl hroot
    obtain ⟨⟨b, seen1⟩, hins, h⟩ := bind_eq_ok h
    obtain ⟨hold, hmem⟩ := useen_insert hins
    cases b with
    | false =>
      simp only at h
      obtain ⟨hcl', hroot'⟩ := uclosed_skip hcl (hold rfl) hmem hroot
      exact ih ret1 _ seen1 res h out hout ⟨sp0, rfl⟩ hc hcl' hroot'
    | true =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs
      cases Result.ok_injective hs
      obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have fin : ∀ self' todo', s1 = .inr (.inl (self', seen1, todo')) →
          loop todo' self' root rej m seen1 = Result.ok res := by
        intro self' todo' he
        subst he
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs3
        exact h
      have fin2 : ∀ a b1, s1 = .inl (seen1, ret1, a, b1) → ∃ todo' : alloc.vec.Vec U32,
          todo'.val = ret1.val ++ [a, b1] ∧ loop todo' { inp0 with string_package := sp0 } root rej m seen1 = Result.ok res := by
        intro a b1 he
        subst he
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        obtain ⟨t1, hp1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs3
        exact ⟨t2, by rw [vec_push hp2, vec_push hp1, List.append_assoc]; rfl, h⟩
      have fin_err : ∀ p, s1 = .inr (.inr p) → False := by
        intro p he
        subst he
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs3
        cases Result.ok_injective h
        cases hout
      have close : ∀ (self' : parse.Input) (todo' : alloc.vec.Vec U32),
          loop todo' self' root rej m seen1 = Result.ok res → SPOnly self' inp0 →
          (self'.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) →
          (∀ x, termCell inp0.t.scope e.val = some x → UninterpGood inp0 scope.val x ∧ ∀ c ∈ nodeChildren x, c ∈ todo'.val) →
          (∀ c ∈ ret1.val, c ∈ todo'.val) →
          SPOnly out inp0 ∧ (out.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) ∧
            ∃ seen' : USeen, UClosed inp0 scope.val seen' ([]) ∧ hashSetMem seen' root := by
        intro self' todo' hl hsp' hc' hg ht
        obtain ⟨hcl', hroot'⟩ := uclosed_fresh hcl hmem hg ht hroot
        exact ih todo' self' seen1 res hl out hout hsp' hc' hcl' hroot'
      have hdecl : ∀ {n : U32} {d : env.Decl},
          parse.views.Input.get_dependency { inp0 with string_package := sp0 } n = Result.ok (.Ok d) → Declared inp0 n :=
        fun hr => (declared_congr (inp := inp0) (inp' := { inp0 with string_package := sp0 }) rfl rfl).mp ⟨_, hr⟩
      cases nv with
      | «Sort» level =>
        obtain ⟨b1, -, hs1⟩ := bind_eq_ok hs1
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hs1
          exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
            (fun x hx => by
              have hv := view_node_cell hwf.packed hwf.extra hnv hx; subst hv
              exact ⟨⟨fun _ hn => absurd hn List.not_mem_nil, trivial⟩, fun _ hn => absurd hn List.not_mem_nil⟩)
            (fun _ h => h)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
          exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Bound k | Free k =>
        exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
          (fun x hx => by
            have hv := view_node_cell hwf.packed hwf.extra hnv hx; subst hv
            exact ⟨⟨fun _ hn => absurd hn List.not_mem_nil, trivial⟩, fun _ hn => absurd hn List.not_mem_nil⟩)
          (fun _ h => h)
      | App a b1 | Lam a b1 | Pi a b1 =>
        obtain ⟨todo', hv, hl⟩ := fin2 a b1 (Result.ok_injective hs1).symm
        exact close _ todo' hl ⟨sp0, rfl⟩ hc
          (fun x hx => by
            have hvc := view_node_cell hwf.packed hwf.extra hnv hx; subst hvc
            exact ⟨⟨fun _ hn => absurd hn List.not_mem_nil, trivial⟩, fun c h => by rw [hv]; exact List.mem_append_right _ h⟩)
          (fun c h => by rw [hv]; exact List.mem_append_left _ h)
      | Let a b1 c =>
        obtain ⟨r2, hp2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r3, hp3, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r4, hp4, hs1⟩ := bind_eq_ok hs1
        have hv : r4.val = ret1.val ++ [a, b1, c] := by
          rw [vec_push hp4, vec_push hp3, vec_push hp2, List.append_assoc, List.append_assoc]; rfl
        exact close _ r4 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
          (fun x hx => by
            have hvc := view_node_cell hwf.packed hwf.extra hnv hx; subst hvc
            exact ⟨⟨fun _ hn => absurd hn List.not_mem_nil, trivial⟩, fun c h => by rw [hv]; exact List.mem_append_right _ h⟩)
          (fun c h => by rw [hv]; exact List.mem_append_left _ h)
      | Nat =>
        obtain ⟨sl, hsl, hs1⟩ := bind_eq_ok hs1
        simp only [lift] at hsl
        cases Result.ok_injective hsl
        obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok u =>
          cases u
          exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
            (fun x hx => by
              obtain ⟨k, rfl⟩ := view_node_cell hwf.packed hwf.extra hnv hx
              exact ⟨⟨fun _ hn => absurd hn List.not_mem_nil, nat_dependencies_spelled (input := { inp0 with string_package := sp0 }) hnt hr⟩,
                fun _ hn => absurd hn List.not_mem_nil⟩)
            (fun _ h => h)
        | Err e1 => exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Str =>
        obtain ⟨⟨r, self1⟩, hr, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok u =>
          cases u
          have hsp1 := string_literal_support_sp hr
          have hsup := string_support_spelled (input := { inp0 with string_package := sp0 }) hnt hc hr
          exact close self1 ret1 (fin _ _ (Result.ok_injective hs1).symm) (SPOnly.trans hsp1 ⟨sp0, rfl⟩)
            (fun _ => hsup)
            (fun x hx => by
              obtain ⟨k, rfl⟩ := view_node_cell hwf.packed hwf.extra hnv hx
              exact ⟨⟨fun _ hn => absurd hn List.not_mem_nil, hsup⟩, fun _ hn => absurd hn List.not_mem_nil⟩)
            (fun _ h => h)
        | Err e1 => exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Proj nm k arg =>
        obtain ⟨a', -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨i1, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
        split at hs1
        · obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
          exact (fin_err _ (Result.ok_injective hs1).symm).elim
        · obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2
            exact (fin_err _ (Result.ok_injective hs1).symm).elim
          | Ok val =>
            obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
            have hs3' : s3 = .inl (seen1, ret1) ∨ ∃ r1, s3 = .inr r1 := by
              unwind hs3
              all_goals first
                | (cases Result.ok_injective hs3; exact .inl rfl)
                | (cases Result.ok_injective hs3; exact .inr ⟨_, rfl⟩)
            rcases hs3' with rfl | ⟨r1, rfl⟩
            · obtain ⟨t1, hp1, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
              exact close _ t1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
                (fun x hx => by
                  have hvc := view_node_cell hwf.packed hwf.extra hnv hx; subst hvc
                  exact ⟨⟨fun n hn => by
                    obtain rfl := List.mem_singleton.mp hn
                    exact .inl (hdecl hr), trivial⟩,
                    fun c h => by rw [vec_push hp1]; exact List.mem_append_right _ h⟩)
                (fun c h => by rw [vec_push hp1]; exact List.mem_append_left _ h)
            · cases Result.ok_injective hs2
              exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Const nm empty =>
        replace hs1 := bind_eq_ok hs1
        obtain ⟨a', -, hs1⟩ := hs1
        replace hs1 := bind_eq_ok hs1
        obtain ⟨i1, -, hs1⟩ := hs1
        replace hs1 := bind_eq_ok hs1
        obtain ⟨o1, -, hs1⟩ := hs1
        split at hs1
        · replace hs1 := bind_eq_ok hs1
          obtain ⟨e1, -, hs1⟩ := hs1
          exact (fin_err _ (Result.ok_injective hs1).symm).elim
        · replace hs1 := bind_eq_ok hs1
          obtain ⟨it, hit, hs1⟩ := hs1
          replace hs1 := bind_eq_ok hs1
          obtain ⟨⟨o2, it2⟩, hfind, hs1⟩ := hs1
          replace hs1 := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := hs1
          have hs2' : (∃ ar, s2 = .inl (seen1, ret1, ar) ∧ (Declared inp0 nm ∨ ∃ p ∈ scope.val, p.1 = nm)) ∨
              ∃ p, s2 = .inr p := by
            cases o2 with
            | some p =>
              cases Result.ok_injective hs2
              exact .inl ⟨_, rfl, .inr (scope_find hit hfind)⟩
            | none =>
              replace hs2 := bind_eq_ok hs2
              obtain ⟨r, hr, hs2⟩ := hs2
              replace hs2 := bind_eq_ok hs2
              obtain ⟨s3', hs3', hs2⟩ := hs2
              rcases s3' with r1 | ⟨seen2, todo2, ar⟩
              · cases Result.ok_injective hs2
                exact .inr ⟨_, rfl⟩
              · cases Result.ok_injective hs2
                cases r with
                | Err e1 => cases Result.ok_injective hs3'
                | Ok val =>
                  obtain ⟨s4, hs4, hs5⟩ := bind_eq_ok hs3'
                  rcases s4 with ⟨seen3, todo3, d⟩ | r1
                  · have hst : seen3 = seen1 ∧ todo3 = ret1 := by
                      split at hs4
                      · split at hs4
                        · iterate 8 obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
                          cases Result.ok_injective hs4
                        · cases Result.ok_injective hs4
                          exact ⟨rfl, rfl⟩
                      · cases Result.ok_injective hs4
                        exact ⟨rfl, rfl⟩
                    obtain ⟨rfl, rfl⟩ := hst
                    cases Result.ok_injective hs5
                    exact .inl ⟨_, rfl, .inl (hdecl hr)⟩
                  · cases Result.ok_injective hs5
          rcases hs2' with ⟨ar, rfl, hd⟩ | ⟨p, rfl⟩
          · obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            have hs3' : s3 = .inr ({ inp0 with string_package := sp0 }, seen1, ret1) ∨ ∃ r0 t0, s3 = .inl (r0, t0) := by
              replace hs3 := bind_eq_ok hs3
              obtain ⟨levels, -, hs3⟩ := hs3
              replace hs3 := bind_eq_ok hs3
              obtain ⟨i2, -, hs3⟩ := hs3
              replace hs3 := bind_eq_ok hs3
              obtain ⟨s4, hs4, hs3⟩ := hs3
              rcases s4 with ⟨e0, t0⟩ | t1
              · cases Result.ok_injective hs3
                exact .inr ⟨_, _, rfl⟩
              · cases Result.ok_injective hs3
                split at hs4
                · obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
                  replace hs4 := bind_eq_ok hs4
                  obtain ⟨_, -, hs4⟩ := hs4
                  cases Result.ok_injective hs4
                · obtain ⟨s5, -, hs4⟩ := bind_eq_ok hs4
                  replace hs4 := bind_eq_ok hs4
                  obtain ⟨iter, -, hs4⟩ := hs4
                  replace hs4 := bind_eq_ok hs4
                  obtain ⟨s6, hs6, hs4⟩ := hs4
                  have hout := check_uninterpreted_expr_loop0_loop0_eq' hs6
                  rcases s6 with i3 | ⟨e3, i3⟩
                  · cases Result.ok_injective hs4
                    have hi : i3 = { inp0 with string_package := sp0 } := hout
                    subst hi
                    exact .inl rfl
                  · cases Result.ok_injective hs4
            rcases hs3' with rfl | ⟨r0, t0, rfl⟩
            · exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
                (fun x hx => by
                  obtain ⟨_, _, us, _, _, _, rfl, _⟩ := view_node_cell hwf.packed hwf.extra hnv hx
                  exact ⟨⟨fun n hn => by
                    obtain rfl := List.mem_singleton.mp hn
                    exact hd, trivial⟩, fun _ hn => absurd hn List.not_mem_nil⟩)
                (fun _ h => h)
            · exact (fin_err _ (Result.ok_injective hs1).symm).elim
          · obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs3
            exact (fin_err _ (Result.ok_injective hs1).symm).elim

/-- `check_uninterpreted_expr` (`parse.rs:1375-1457`): when it accepts, every constant below the root is declared or
a member of the scope, every literal below it has its support spelled, and only the string-package flag changes,
set only after the string support was checked. -/
theorem uninterp_ok {self self' : parse.Input} {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
    {rej : Bool} (hnt : NameTablesOK self.env) (hwf : TermStoreWF self.t.scope)
    (hc : self.string_package = true → ∀ nm ∈ strLitNames, Spelled self.env nm)
    (h : parse.Input.check_uninterpreted_expr self root params scope rej = Result.ok (.Ok (), self')) :
    SPOnly self' self ∧ (self'.string_package = true → ∀ nm ∈ strLitNames, Spelled self.env nm) ∧
      (∀ n, ConstReach (termCell self.t.scope) root n → Declared self n ∨ ∃ p ∈ scope.val, p.1 = n) ∧
      (∀ nm, LiteralAt (termCell self.t.scope) root nm → Spelled self.env nm) := by
  unfold parse.Input.check_uninterpreted_expr at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs
  cases Result.ok_injective hs
  obtain ⟨mt, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · obtain ⟨seen, hseen, h⟩ := bind_eq_ok h
    obtain ⟨y, hy, h⟩ := bind_eq_ok h
    obtain ⟨res, hres, h⟩ := bind_eq_ok h
    obtain ⟨s0, hs0, hemp⟩ := hashSet_default_spec (T := U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      (by unfold rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default; rfl)
    rw [hs0] at hseen
    have hss := Result.ok_injective hseen
    subst hss
    simp only [lift] at hy
    cases Result.ok_injective hy
    have hroot : root ∈ (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize ([root])))).val := by
      exact List.mem_singleton_self root
    cases res with
    | inr p =>
      obtain ⟨e, he⟩ := uninterp_loop_inr params scope root rej mt _ _ _ _ hres p rfl
      cases Result.ok_injective h
      cases he
    | inl self1 =>
      cases Result.ok_injective h
      obtain ⟨hsp, hc', seen', hcl, hm⟩ := uninterp_loop_ok self params scope root rej mt hnt hwf _ self s0 _ hres _ rfl
        (SPOnly.refl self) hc (fun u hu => absurd hu (hemp u)) (.inr hroot)
      exact ⟨hsp, hc', fun n hr => hcl.reach hr hm, fun nm hl => hcl.literal hm hl⟩

/-! ### The checks of `install` -/

/-- A root whose constants are declared or are the row `self` itself, and whose literals have their support
spelled. -/
def RootOK (inp : parse.Input) (self root : U32) : Prop :=
  (∀ n, ConstReach (termCell inp.t.scope) root n → Declared inp n ∨ n = self) ∧
    ∀ nm, LiteralAt (termCell inp.t.scope) root nm → Spelled inp.env nm

/-! ### Inserting the row -/

theorem map_err_ok_inv {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E}
    {f : O} {y : T} (h : core.result.Result.map_err inst r f = Result.ok (.Ok y)) : r = .Ok y := by
  cases r with
  | Ok v => cases Result.ok_injective h; rfl
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

theorem spelled_insert {a b : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl} {nm : Lean.Name}
    (hrows : EnvRows a rows) (call : Kernel.env.Environment.insert a d = Result.ok (.Ok (), b)) (sp : Spelled a nm) :
    Spelled b nm := by
  obtain ⟨n, x, lookup, denotes, row⟩ := sp
  obtain ⟨fresh, env', _, names, keys, _⟩ := env_insert_rows hrows call
  have found := Result.ok_injective ((hrows.map n).symm.trans row)
  have different : n ≠ d.name := by rintro rfl; rw [fresh] at found; cases found
  exact ⟨n, x, by simpa only [nameGet, names] using lookup, keys ▸ denotes, by
    rw [env'.map, Function.update_of_ne different, found]⟩

/-- Inserting a fresh plain row keeps the declarations closed when the row's constants are declared, or are the row
itself, and its literals are spelled. -/
theorem DeclsClosed.insert_row {t : term.Terms} {a b : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : DeclsClosed t a) (hrows : EnvRows a rows) (out : EnvRows b (Function.update rows d.name (some d)))
    (fresh : rows d.name = none) (map : b.name_map = a.name_map) (keys : b.name_keys = a.name_keys)
    (part : d.«partial» = true → plainKind d.kind) (hmeta : declMeta d = [])
    (consts : ∀ root ∈ declRoots d, ∀ n, ConstReach (termCell t.scope) root n →
      (∃ x, rows n = some x) ∨ n = d.name)
    (literals : ∀ root ∈ declRoots d, ∀ nm, LiteralAt (termCell t.scope) root nm → Spelled a nm) :
    DeclsClosed t b := by
  have keep {n x} (hw : rows n = some x) : lookupDeclInMap b.decls n = Result.ok (some x) := by
    have ne : n ≠ d.name := by rintro rfl; rw [fresh] at hw; cases hw
    rw [out.map, Function.update_of_ne ne, hw]
  have self_row : lookupDeclInMap b.decls d.name = Result.ok (some d) := by
    rw [out.map, Function.update_self]
  have liftRow {n x} (hit : lookupDeclInMap a.decls n = Result.ok (some x)) :=
    keep (Result.ok_injective ((hrows.map n).symm.trans hit))
  have liftExists {n} : (∃ x, lookupDeclInMap a.decls n = Result.ok (some x)) →
      ∃ x, lookupDeclInMap b.decls n = Result.ok (some x) :=
    fun ⟨x, hit⟩ => ⟨x, liftRow hit⟩
  have spell {nm} : Spelled a nm → Spelled b nm := by
    rintro ⟨n, x, text, den, row⟩
    exact ⟨n, x, by simpa only [nameGet, map] using text, keys ▸ den, liftRow row⟩
  have source {m x} (hit : lookupDeclInMap b.decls m = Result.ok (some x)) :
      x = d ∨ lookupDeclInMap a.decls m = Result.ok (some x) := by
    have hx := Result.ok_injective ((out.map m).symm.trans hit)
    by_cases ne : m = d.name
    · subst m; simp only [Function.update_self, Option.some.injEq] at hx; exact .inl hx.symm
    · exact .inr (by rw [hrows.map, ← Function.update_of_ne ne (some d) rows, hx])
  constructor
  · intro n x hit hp; rcases source hit with rfl | old
    · exact part hp
    · exact h.partialShape n x old hp
  · intro m x hit root mem n dep; rcases source hit with rfl | old
    · rcases consts root mem n dep with ⟨x', hx⟩ | rfl
      · exact ⟨x', keep hx⟩
      · exact ⟨_, self_row⟩
    · exact liftExists (h.consts m x old root mem n dep)
  · intro m x hit n mem; rcases source hit with rfl | old
    · rw [hmeta] at mem; cases mem
    · exact liftExists (h.blockMeta m x old n mem)
  · intro m x hit root mem e k below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inl ⟨⟨k, cell⟩, need⟩⟩
    · exact h.nat m x old root mem e k below cell nm need
  · intro m x hit root mem e val below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inr ⟨⟨val, cell⟩, need⟩⟩
    · exact h.str m x old root mem e val below cell nm need

end Layered.Check
