import Model.ProofParts
import LeapRefinement.Fixpoint
import Layered.Check.VerifierCalls
import SessionTheory.ListLemmas
import Layered.Stateful.Marks
import Layered.Stateful.HostBridge
import Layered.Check.QueryRead
import Layered.Check.QueryReclose
import Layered.Check.CtorFieldsWF
import Layered.Check.RowNodesCongr
import Layered.Session.DeclsCut
import Layered.Check.StageLit
import Model.Module.Rename
import Layered.Check.QueryRetry
import Layered.Check.Instantiate
import Layered.Check.PooledVerdicts
import Layered.Check.RawReaders
import Layered.Stateful.CallFrames
import Layered.Session.ValidateMap
import Layered.Check.VerifierNatRows

/-!
# Milestone 3 simulation blueprint: queries and inspections (`parse/query.rs`, `parse.rs`)

Decomposes the three query entry points (`whnf_under`, `infer_under`, `is_def_eq_under`) and the
read-only inspections (`get_decl`, `get_level`, `get_node`) into routine lemmas over `Rep`,
`RepFailed`, `Model.Step`, and `Model.Answers`:
- `check_string_literals` preservation of `Rep` (including `LiteralAdmission` when `string_package`
  flips from `false` to `true`);
- `live_known` + `pooled_verdicts` establishing `HolderOK` and `KnownNamesIn` for the query store;
- `parse.query.open` opening `n` λ/let binders and preserving `EnginePhysOK` + `TermsPrefix`;
- `parse.query.check_levels` guaranteeing universe-parameter membership;
- `parse.query.answer` physical frame (on `Ok` and `Err`) and soundness (`Model.Answers` on `Ok`);
- `parse.query.Input.query_loop0_loop0` on-demand native-verdict loop (combining `answer` with
  the verifier run frame and `rep_phys_after_refused_query`);
- `get_decl`, `get_level`, and `get_node`.

The entry points `whnf_under`, `infer_under` and `is_def_eq_under` run `flush` first; their
simulation theorems are in `Layered.Stateful.Flush`. `query` refuses invalid or duplicate parameters
and free locals (`parse/query.rs`) before `check_string_literals`, which gives `ps.Nodup`, the
parameter denotations and closedness on the `Ok` path.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Sim Layered.Stateful.HostBridge

namespace Layered.Stateful

/-! ### Query pre-checks and store setup -/

section

open Layered.Session

private theorem exprFp_string_flag {s : parse.Input} {flag : Bool} {e : U32} {h : U128}
    (fp : ExprFp s e h) : ExprFp { s with string_package := flag } e h := by
  induction fp with
  | bound cell hash => exact .bound cell hash
  | free cell hash => exact .free cell hash
  | sort cell level hash => exact .sort cell level hash
  | const cell args fp hash folded => exact .const cell args fp hash folded
  | app cell _ _ hash ihF ihA => exact .app cell ihF ihA hash
  | lam cell _ _ hash ihD ihB => exact .lam cell ihD ihB hash
  | pi cell _ _ hash ihD ihB => exact .pi cell ihD ihB hash
  | letE cell _ _ _ hash ihT ihV ihB => exact .letE cell ihT ihV ihB hash
  | proj cell owner _ hash ih => exact .proj cell owner ih hash
  | nat cell hash => exact .nat cell hash
  | str cell hash => exact .str cell hash

private theorem strSchema_all_mem {α T : Type} {n : Usize}
    (inst : core.ops.function.FnMut T α Bool) :
    ∀ (xs : List α) (p : T) (r : core.array.iter.IntoIter α n),
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all inst ⟨xs⟩ p = Result.ok (true, r) →
      ∀ x ∈ xs, ∃ p1 p2, inst.call_mut p1 x = Result.ok (true, p2) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ x hx; cases hx
  | cons y ys ih =>
    intro p r h
    unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all at h
    rw [StdModel.all] at h
    simp only [StdModel.arrayIterator, StdModel.arrayNext, bind_ok] at h
    obtain ⟨⟨b, p1⟩, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · intro x hx
      cases hx with
      | head => exact ⟨p, p1, hb⟩
      | tail _ hx =>
        unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all at ih
        exact ih p1 r h x hx

private theorem strSchema_arr_idx {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h <;> simp_all

private theorem strSchema_c_safe {d : env.Decl} {c c' : nbe.string_schema.matches_schema.closure}
    (h : nbe.string_schema.matches_schema.closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclBool.call_mut c d =
      Result.ok (true, c')) : d.unsafe_ = false ∧ d.«partial» = false := by
  unfold nbe.string_schema.matches_schema.closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclBool.call_mut at h
  cases hu : d.unsafe_ <;> cases hp : d.«partial» <;> simp [hu, hp] at h
  exact ⟨rfl, rfl⟩

private theorem strSchema_matches_safe {t : term.Terms} {bs : Array (Option env.Decl) 10#usize}
    (h : nbe.string_schema.matches_schema t bs = Result.ok true) :
    ∀ i < 10, ∃ d, bs.val[i]? = some (some d) ∧ d.unsafe_ = false ∧ d.«partial» = false := by
  unfold nbe.string_schema.matches_schema at h
  obtain ⟨s0, h0, h⟩ := bind_eq_ok h
  obtain ⟨s1, h1, h⟩ := bind_eq_ok h
  obtain ⟨s2, h2, h⟩ := bind_eq_ok h
  obtain ⟨s3, h3, h⟩ := bind_eq_ok h
  obtain ⟨s4, h4, h⟩ := bind_eq_ok h
  obtain ⟨s5, h5, h⟩ := bind_eq_ok h
  obtain ⟨s6, h6, h⟩ := bind_eq_ok h
  obtain ⟨s7, h7, h⟩ := bind_eq_ok h
  obtain ⟨s8, h8, h⟩ := bind_eq_ok h
  obtain ⟨s9, h9, h⟩ := bind_eq_ok h
  rcases s0 with _ | d0 <;> [cases Result.ok_injective h; skip]
  rcases s1 with _ | d1 <;> [cases Result.ok_injective h; skip]
  rcases s2 with _ | d2 <;> [cases Result.ok_injective h; skip]
  rcases s3 with _ | d3 <;> [cases Result.ok_injective h; skip]
  rcases s4 with _ | d4 <;> [cases Result.ok_injective h; skip]
  rcases s5 with _ | d5 <;> [cases Result.ok_injective h; skip]
  rcases s6 with _ | d6 <;> [cases Result.ok_injective h; skip]
  rcases s7 with _ | d7 <;> [cases Result.ok_injective h; skip]
  rcases s8 with _ | d8 <;> [cases Result.ok_injective h; skip]
  rcases s9 with _ | d9 <;> [cases Result.ok_injective h; skip]
  dsimp only at h
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok] at h
  obtain ⟨⟨safe, r0⟩, hsafe, h⟩ := bind_eq_ok h
  cases safe
  · cases Result.ok_injective h
  have hSafe : ∀ d ∈ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9], d.unsafe_ = false ∧ d.«partial» = false := by
    intro d hd
    obtain ⟨p', p'', hc⟩ := strSchema_all_mem
      nbe.string_schema.matches_schema.closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclBool
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]) () r0 (by simpa [Array.make] using hsafe) d hd
    exact @strSchema_c_safe d p' p'' hc
  intro i hi
  match i with
  | 0 => exact ⟨d0, strSchema_arr_idx h0, hSafe d0 (by simp)⟩
  | 1 => exact ⟨d1, strSchema_arr_idx h1, hSafe d1 (by simp)⟩
  | 2 => exact ⟨d2, strSchema_arr_idx h2, hSafe d2 (by simp)⟩
  | 3 => exact ⟨d3, strSchema_arr_idx h3, hSafe d3 (by simp)⟩
  | 4 => exact ⟨d4, strSchema_arr_idx h4, hSafe d4 (by simp)⟩
  | 5 => exact ⟨d5, strSchema_arr_idx h5, hSafe d5 (by simp)⟩
  | 6 => exact ⟨d6, strSchema_arr_idx h6, hSafe d6 (by simp)⟩
  | 7 => exact ⟨d7, strSchema_arr_idx h7, hSafe d7 (by simp)⟩
  | 8 => exact ⟨d8, strSchema_arr_idx h8, hSafe d8 (by simp)⟩
  | 9 => exact ⟨d9, strSchema_arr_idx h9, hSafe d9 (by simp)⟩
  | k + 10 => omega

private theorem strSchema_bindings_map (ev : env.Environment) :
    ∀ (xs : List (Option U32))
      (ys : {ys : List (Option (alloc.sync.Arc env.Decl)) // ys.length = xs.length}),
      StdModel.mapList
        nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl
        xs ev = Result.ok ys →
      ∀ (i : Nat) (d : env.Decl), ys.val[i]? = some (some d) →
        ∃ h, xs[i]? = some (some h) ∧ lookupDeclInMap ev.decls h = Result.ok (some d) := by
  intro xs
  induction xs with
  | nil =>
    intro ys hy i d hi
    unfold StdModel.mapList at hy
    cases Result.ok_injective hy
    simp at hi
  | cons x xs ih =>
    intro ys hy
    unfold StdModel.mapList at hy
    obtain ⟨⟨y, e1⟩, hy1, hy⟩ := bind_eq_ok hy
    obtain ⟨ys', hys', hy⟩ := bind_eq_ok hy
    cases Result.ok_injective hy
    have he1 : e1 = ev ∧
        (∀ d, y = some d → ∃ h, x = some h ∧ lookupDeclInMap ev.decls h = Result.ok (some d)) := by
      change nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut ev x = Result.ok (y, e1) at hy1
      unfold nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut at hy1
      cases x with
      | none =>
        simp only [core.option.Option.and_then, bind_ok] at hy1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hy1)
        exact ⟨rfl, fun _ hd => by cases hd⟩
      | some h =>
        simp only [core.option.Option.and_then,
          nbe.string_schema.supported.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once,
          env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at hy1
        obtain ⟨o, ho, hy1⟩ := bind_eq_ok hy1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hy1)
        exact ⟨rfl, fun d hd => ⟨h, rfl, by simpa [lookupDeclInMap, alloc.sync.Arc.deref, hd] using ho⟩⟩
    obtain ⟨rfl, hy'⟩ := he1
    intro i d hi
    cases i with
    | zero => simpa using hy' d (by simpa using hi)
    | succ j => exact ih ys' hys' j d (by simpa using hi)

private theorem strSchema_decls_map :
    ∀ (xs : List (Option (alloc.sync.Arc env.Decl)))
      (ys : {ys : List (Option env.Decl) // ys.length = xs.length}),
      StdModel.mapList
        nbe.string_schema.supported.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionShared0ArcDeclOptionShared1Decl
        xs () = Result.ok ys → ys.val = xs := by
  intro xs
  induction xs with
  | nil =>
    intro ys hy
    unfold StdModel.mapList at hy
    cases Result.ok_injective hy
    rfl
  | cons x xs ih =>
    intro ys hy
    unfold StdModel.mapList at hy
    obtain ⟨⟨y, f1⟩, hy1, hy⟩ := bind_eq_ok hy
    obtain ⟨ys', hys', hy⟩ := bind_eq_ok hy
    cases Result.ok_injective hy
    have hc :
        nbe.string_schema.supported.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionShared0ArcDeclOptionShared1Decl.call_mut
          () x = Result.ok (x, ()) := by
      unfold nbe.string_schema.supported.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionShared0ArcDeclOptionShared1Decl.call_mut
      cases x <;> simp [core.option.Option.map,
        alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hy1.symm.trans hc))
    simp only [ih ys' hys']

private theorem strSchema_supported_safe {t : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    (hs : nbe.string_schema.supported t ev kn = Result.ok true) :
    ∀ slot ∈ [kn.string, kn.string_of_list, kn.char_, kn.char_of_nat, kn.list,
              kn.list_nil, kn.list_cons, kn.nat, kn.nat_zero, kn.nat_succ],
      ∃ h d, slot = some h ∧ lookupDeclInMap ev.decls h = Result.ok (some d) ∧
        d.unsafe_ = false ∧ d.«partial» = false := by
  unfold nbe.string_schema.supported at hs
  obtain ⟨bs, hbs, hs⟩ := bind_eq_ok hs
  obtain ⟨ds, hds, hs⟩ := bind_eq_ok hs
  unfold core.array.Array.map at hbs hds
  obtain ⟨ys, hys, hbs⟩ := bind_eq_ok hbs
  cases Result.ok_injective hbs
  obtain ⟨zs, hzs, hds⟩ := bind_eq_ok hds
  cases Result.ok_injective hds
  obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
  cases b
  · cases Result.ok_injective hs
  have hsafe := strSchema_matches_safe hb
  have hzsEq : zs.val = ys.val := by
    simpa [Array.from_val] using strSchema_decls_map _ zs hzs
  have hys' := strSchema_bindings_map ev _ ys hys
  intro slot hslot
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hslot
  have hi10 : i < 10 := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp; omega)] at hget
    cases hget
  obtain ⟨d, hdZ, hu, hp⟩ := hsafe i hi10
  rw [Array.from_val, hzsEq] at hdZ
  obtain ⟨h, hslotAt, hdecl⟩ := hys' i d hdZ
  have hsame : slot = some h := Option.some.inj (hget.symm.trans (by simpa [Array.make] using hslotAt))
  exact ⟨h, d, hsame, hdecl, hu, hp⟩

/-- ASCII literal spelling matches the joined byte vector of the corresponding model name. -/
theorem lit_bv_eq (str : String) (nm : Model.Name)
    (hlen : str.length ≤ 1000) (hascii : ∀ c ∈ str.toList, c.toNat < 128)
    (hbytes : str.toList.map Char.toNat = joinBytes nm) :
    bv (toStr str) = joinBytes nm := by
  unfold bv
  rw [toStr_ascii (lit_fits str hlen) hascii, hbytes]

theorem string_literal_support_admitted {s out : parse.Input}
    (hnt : NameTablesOK s.env)
    (hfalse : s.string_package = false)
    (hcall : parse.Input.string_literal_support s = .ok (.Ok (), out)) :
    StringPackageAdmitted s := by
  unfold parse.Input.string_literal_support at hcall
  rw [hfalse] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hcall
  obtain ⟨r, hr, hcall⟩ := bind_eq_ok hcall
  cases r with
  | Err _ => cases Result.ok_injective hcall
  | Ok u =>
    cases u
    obtain ⟨kn, hkn, hcall⟩ := bind_eq_ok hcall
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
    | true =>
      have hsup := strSchema_supported_safe (by simpa [nbe.canonical_string_package] using hb)
      unfold nbe.Known.resolved at hkn
      simp only [parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call] at hkn
      obtain ⟨o0, ho0, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o1, ho1, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o2, ho2, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o3, ho3, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o4, ho4, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o5, ho5, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o6, ho6, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o7, ho7, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o8, ho8, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o9, ho9, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o10, _, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o11, _, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o12, _, hkn⟩ := bind_eq_ok hkn
      obtain ⟨o13, _, hkn⟩ := bind_eq_ok hkn
      have hknEq := Result.ok_injective hkn
      subst hknEq
      have finish : ∀ (nm : Model.Name) (str : String) (slot : Option U32) (idx : Nat),
          synthetic.SPELLINGS.val[idx]? = some (toStr str) →
          slot ∈ [o3, o4, o5, o6, o7, o8, o9, o0, o1, o2] →
          parse.views.Input.spelling s (toStr str) = Result.ok slot →
          nm ∈ fixedSpellings → bv (toStr str) = joinBytes nm →
          ∃ text h d, SpellingText text ∧ arenaCell s.env.names h.val = some text ∧
            parse.views.Input.spelling s text = Result.ok (some h) ∧
            lookupDeclInMap s.env.decls h = Result.ok (some d) ∧
            d.unsafe_ = false ∧ d.«partial» = false ∧ DenotesName s h nm := by
        intro nm str slot idx hspIdx hslot hsp hfix hbv
        obtain ⟨hplain, hne⟩ := Layered.Session.fixed_plain nm hfix
        obtain ⟨h, d, rfl, hdecl, hu, hp⟩ := hsup slot hslot
        have hlookup : nameGet s.env (toStr str) = Result.ok (some h) := by
          unfold parse.views.Input.spelling at hsp
          simp only [env.Environment.impl.name_map, bind_ok] at hsp
          obtain ⟨o, ho, hsp'⟩ := bind_eq_ok hsp
          cases o with
          | none => cases Result.ok_injective hsp'
          | some n =>
            obtain ⟨vis, _, hsp'⟩ := bind_eq_ok hsp'
            by_cases heq : vis = n
            · simp only [heq, ↓reduceIte, env.Environment.impl.decls, bind_ok] at hsp'
              obtain ⟨b1, _, hsp'⟩ := bind_eq_ok hsp'
              by_cases hb1 : b1 = true
              · simp only [hb1, ↓reduceIte] at hsp'
                obtain ⟨b2, _, hsp'⟩ := bind_eq_ok hsp'
                cases b2
                · simp [core.bool.Bool.then_some] at hsp'
                · simp only [core.bool.Bool.then_some, ↓reduceIte] at hsp'
                  have := Option.some.inj (Result.ok_injective hsp')
                  subst this
                  exact ho
              · simp [hb1, core.bool.Bool.then_some] at hsp'
            · simp [heq, core.bool.Bool.then_some] at hsp'
        have hcell : arenaCell s.env.names h.val = some (toStr str) :=
          hnt.2.2.2.2.2.1 (toStr str) h hlookup
        exact ⟨toStr str, h, d, ⟨idx, hspIdx⟩, hcell, hsp, hdecl, hu, hp,
          display_denotes hnt hplain hne hcell hbv⟩
      intro nm hnm
      simp only [Model.strLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish `String "String" o3 17 (by rw [spellings_val]; rfl) (by simp) ho3 (by decide) (lit_bv_eq "String" `String (by decide) (by simp) (by decide))
      · exact finish `String.ofList "String.ofList" o4 18 (by rw [spellings_val]; rfl) (by simp) ho4 (by decide) (lit_bv_eq "String.ofList" `String.ofList (by decide) (by simp) (by decide))
      · exact finish `Char "Char" o5 4 (by rw [spellings_val]; rfl) (by simp) ho5 (by decide) (lit_bv_eq "Char" `Char (by decide) (by simp) (by decide))
      · exact finish `Char.ofNat "Char.ofNat" o6 5 (by rw [spellings_val]; rfl) (by simp) ho6 (by decide) (lit_bv_eq "Char.ofNat" `Char.ofNat (by decide) (by simp) (by decide))
      · exact finish `List "List" o7 8 (by rw [spellings_val]; rfl) (by simp) ho7 (by decide) (lit_bv_eq "List" `List (by decide) (by simp) (by decide))
      · exact finish `List.nil "List.nil" o8 10 (by rw [spellings_val]; rfl) (by simp) ho8 (by decide) (lit_bv_eq "List.nil" `List.nil (by decide) (by simp) (by decide))
      · exact finish `List.cons "List.cons" o9 9 (by rw [spellings_val]; rfl) (by simp) ho9 (by decide) (lit_bv_eq "List.cons" `List.cons (by decide) (by simp) (by decide))
      · exact finish `Nat "Nat" o0 11 (by rw [spellings_val]; rfl) (by simp) ho0 (by decide) (lit_bv_eq "Nat" `Nat (by decide) (by simp) (by decide))
      · exact finish `Nat.zero "Nat.zero" o1 13 (by rw [spellings_val]; rfl) (by simp) ho1 (by decide) (lit_bv_eq "Nat.zero" `Nat.zero (by decide) (by simp) (by decide))
      · exact finish `Nat.succ "Nat.succ" o2 12 (by rw [spellings_val]; rfl) (by simp) ho2 (by decide) (lit_bv_eq "Nat.succ" `Nat.succ (by decide) (by simp) (by decide))

theorem string_support_receipt {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (admitted : s.string_package = true → StringPackageAdmitted s)
    (h : parse.Input.string_literal_support s = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧
      (s'.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) ∧
      (s'.string_package = true → StringPackageAdmitted s) ∧
      (s.string_package = true → s'.string_package = true) ∧
      (r = .Ok () → s'.string_package = true) := by
  have ⟨same, status, mono⟩ : s' = { s with string_package := s'.string_package } ∧
      (r = .Ok () ↔ s'.string_package = true) ∧
      (s.string_package = true → s'.string_package = true) := by
    have hr := h
    unfold parse.Input.string_literal_support at hr
    unwind hr
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
      refine ⟨rfl, ?_, ?_⟩
      · constructor <;> intro hx <;> first | assumption | rfl | contradiction
      · intro hx; first | exact hx | rfl
  refine ⟨same, fun hflag => ?_, fun hflag => ?_, mono, status.mp⟩
  · cases status.mpr hflag
    exact string_support_spelled tables cached h
  · cases hs : s.string_package
    · cases status.mpr hflag
      exact string_literal_support_admitted tables hs h
    · exact admitted hs

/-- `string_literal_support` receipt without the `StringPackageAdmitted` component: the frame in the flag and the
spelled-ness of the fixed literal names. `LiteralAdmission` needs only these, so a caller that holds
`LiteralAdmission` but not `Rep`'s string-package content can use this form. -/
theorem string_support_receipt_lit {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (h : parse.Input.string_literal_support s = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧
      (s'.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) := by
  have ⟨same, status, _⟩ : s' = { s with string_package := s'.string_package } ∧
      (r = .Ok () ↔ s'.string_package = true) ∧
      (s.string_package = true → s'.string_package = true) := by
    have hr := h
    unfold parse.Input.string_literal_support at hr
    unwind hr
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
      refine ⟨rfl, ?_, ?_⟩
      · constructor <;> intro hx <;> first | assumption | rfl | contradiction
      · intro hx; first | exact hx | rfl
  refine ⟨same, fun hflag => ?_⟩
  cases status.mpr hflag
  exact string_support_spelled tables cached h

theorem check_string_walk (s : parse.Input) (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (admitted : s.string_package = true → StringPackageAdmitted s) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_string_literals_loop todo s seen = .ok out →
        litOut out = { s with string_package := (litOut out).string_package } ∧
          ((litOut out).string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) ∧
          ((litOut out).string_package = true → StringPackageAdmitted s) ∧
          (s.string_package = true → (litOut out).string_package = true) ∧
          (match out with
          | .inl _ => True
          | .inr (r, out) => r = .Ok () → out.string_package = true) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen out h
  have receipt {r out} (hr : parse.Input.string_literal_support s = .ok (r, out)) :=
    string_support_receipt tables cached admitted hr
  unwind h using [receipt]
  all_goals first
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; exact ⟨rfl, cached, admitted, id, trivial⟩)
    | (cases Result.ok_injective h; assumption)

private theorem rep_string_flag {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (flag : Bool) (hrep : Rep s k g ctr)
    (cached : flag = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (admitted : flag = true → StringPackageAdmitted s)
    (mono : s.string_package = true → flag = true) :
    Rep { s with string_package := flag } k g ctr := by
  let out := { s with string_package := flag }
  have hx : ArenasExtend s out := ArenasExtend.refl s
  have fp : FingerprintsAgree s out := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun n d h => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact h⟩
  obtain ⟨hfalse, kfalse, phys, rows, marks, caches, jobs⟩ := hrep
  refine ⟨hfalse, kfalse, ?_, ?_, ?_, ?_, ?_⟩
  · reframe_rep phys with [hx, fp]
  · reframe_rep rows with [hx, fp]
  · reframe_rep marks with [hx, fp]
  · have lit : LiteralAdmission out := ⟨cached, caches.literals.memo⟩
    have spOK : StringPackageOK out :=
      ⟨fun hf => by
        intro nm hnm
        obtain ⟨text, h, d, hst, hcell, hspell, hdecl, hu, hp, hden⟩ := admitted hf nm hnm
        exact ⟨text, h, d, hst, hcell, hspell, hdecl, hu, hp, hden⟩,
       fun e x hdep hcell => mono (caches.stringPackageSafe.2 e x hdep hcell)⟩
    have natVis : NatLiteralVisibleOK out := caches.natLitVisible
    have fp' : FingerprintsValidFor out out.fingerprints :=
      ⟨caches.fingerprints.1, caches.fingerprints.2.1, caches.fingerprints.2.2.1,
        fun e h hit => exprFp_string_flag (caches.fingerprints.2.2.2 e h hit)⟩
    reframe_rep caches with [hx, lit, spOK, natVis, fp']
  · reframe_rep jobs with [hx, fp]

private theorem closedClean_no_string {N : Nat → Option expr_ast.Node} {F : U32 → Prop}
    (closed : ClosedClean N (NodeClean [] True False) F) {e : U32}
    (hasStr : Layered.Check.CTermHasStr (fun u => N u.val) e) : ¬ F e := by
  have atNode {u : U32} {nd : expr_ast.Node} (found : N u.val = some nd) (hu : F u) :
      NodeClean [] True False nd ∧ ∀ c ∈ nodeChildren nd, F c := by
    obtain ⟨other, cell, clean, children⟩ := closed u hu
    cases Option.some.inj (cell.symm.trans found)
    exact ⟨clean, children⟩
  induction hasStr <;> intro hx
  all_goals
    obtain ⟨clean, children⟩ := atNode (by assumption) hx
    first
    | exact clean
    | exact ‹¬ F _› (children _ (by simp [nodeChildren]))

private theorem check_string_walk_clean {s : parse.Input} {out : parse.Input}
    (hw : TermStoreOK s.t.u.levels s.t.scope) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      parse.Input.check_string_literals_loop todo s seen = .ok (.inl out) →
      WalkOK (termCell s.t.scope) (NodeClean [] True False) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell s.t.scope) (NodeClean [] True False) F := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen h inv
  peel h as ⟨popped, hpop⟩
  obtain ⟨head, rest⟩ := popped
  rcases vec_pop_spec hpop with ⟨rfl, htodo⟩ | ⟨expr, rfl, htodo⟩
  · refine ⟨SetMem seen, fun _ hx => hx, by simp [htodo], ?_⟩
    intro x hx
    obtain ⟨nd, hc, hgood, children⟩ := inv x hx
    exact ⟨nd, hc, hgood, fun c hc => (children c hc).resolve_right (by simp [htodo])⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨inserted, hins⟩
    obtain ⟨fresh, seen1⟩ := inserted
    have hm := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    have advance {next : alloc.vec.Vec U32}
        (restPending : ∀ x ∈ rest.val, x ∈ next.val)
        (newNode : ∃ nd, termCell s.t.scope expr.val = some nd ∧ NodeClean [] True False nd ∧
          ∀ c ∈ nodeChildren nd, SetMem seen1 c ∨ c ∈ next.val)
        (step : loop next seen1 = .ok (.inl out)) :
        ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
          ClosedClean (termCell s.t.scope) (NodeClean [] True False) F := by
      have oldSeen (x : U32) (hx : SetMem seen x) : SetMem seen1 x := (hm.2.2 x).2 (.inr hx)
      have oldPending (x : U32) (hx : x ∈ todo.val) : SetMem seen1 x ∨ x ∈ next.val := by
        rw [htodo, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun h => .inr (restPending x h)) (fun h => .inl ((hm.2.2 x).2 (.inl h)))
      have inv' : WalkOK (termCell s.t.scope) (NodeClean [] True False) seen1 next.val := by
        intro x hx
        rcases (hm.2.2 x).1 hx with rfl | hx
        · exact newNode
        · obtain ⟨nd, hc, hg, kids⟩ := inv x hx
          exact ⟨nd, hc, hg, fun c hc => (kids c hc).elim (fun hs => .inl (oldSeen c hs)) (oldPending c)⟩
      obtain ⟨F, visited, pending, closed⟩ := ih _ _ step inv'
      exact ⟨F, fun x hx => visited x (oldSeen x hx),
        fun x hx => (oldPending x hx).elim (visited x) (pending x), closed⟩
    cases fresh
    · apply advance (fun _ hx => hx) _ h
      obtain ⟨nd, hc, hg, kids⟩ := inv expr (hm.2.1 rfl)
      refine ⟨nd, hc, hg, fun c hc => ?_⟩
      rcases kids c hc with hs | hp
      · exact .inl ((hm.2.2 c).2 (.inr hs))
      · rw [htodo, List.mem_append, List.mem_singleton] at hp
        exact hp.elim Or.inr (fun hc => .inl ((hm.2.2 c).2 (.inl hc)))
    · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      have hex : ∃ nd, termCell s.t.scope expr.val = some nd := by
        unfold scope_backend.Storage.view_node at hv
        simp only [lift, bind_ok] at hv
        obtain ⟨p, hp, _⟩ := bind_eq_ok hv
        have hcell := hw.store.packed.arenaCell_of_packed_uncached hp
        rw [Layered.Terms.cast_usize_val] at hcell
        obtain ⟨raw, hraw⟩ := hw.decodes expr (hw.store.packed.some_lt hcell)
        exact rawTermDenotes_cell hraw
      obtain ⟨nd, hcell⟩ := hex
      have viewOK := view_node_cell hw.store.packed hw.store.extra hv hcell
      have visit {next : alloc.vec.Vec U32} (clean : NodeClean [] True False nd)
          (hnext : next.val = rest.val ++ nodeChildren nd)
          (step : loop next seen1 = .ok (.inl out)) :=
        advance (fun x hx => hnext ▸ List.mem_append_left _ hx)
          ⟨nd, hcell, clean, fun c hc => .inr (hnext ▸ List.mem_append_right _ hc)⟩ step
      cases view <;> simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at viewOK h
      case App | Lam | Pi =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        exact visit trivial (by rw [Layered.Check.vec_push_val hv2, Layered.Check.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Let =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        peel h as ⟨v3, hv3⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit trivial (by rw [Layered.Check.vec_push_val hv3, Layered.Check.vec_push_val hv2, Layered.Check.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Proj =>
        subst nd
        peel h as ⟨v1, hv1⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit (by simp [NodeClean]) (by rw [Layered.Check.vec_push_val hv1]; simp [nodeChildren]) h
      case Bound | Free | «Sort» =>
        subst nd
        exact visit trivial (by simp [nodeChildren]) h
      case Const =>
        obtain ⟨_, _, _, _, _, _, rfl, _⟩ := viewOK
        exact visit (by simp [NodeClean]) (by simp [nodeChildren]) h
      case Nat =>
        obtain ⟨_, rfl⟩ := viewOK
        exact visit trivial (by simp [nodeChildren]) h
      case Str =>
        peel h as ⟨p, hp⟩
        obtain ⟨r, input⟩ := p
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h

/-- `check_string_literals` mutates at most `s.string_package` (flipping `false → true` only when
the string literal package is admitted in `s.env`), preserving full `Rep`, leaving `t`/`env`
unchanged on both `Ok` and `Err`, and on `.Ok ()` ensuring any string literal in `e` implies
`s'.string_package = true`. -/
theorem check_string_literals_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.check_string_literals s e = .ok (r, s')) :
    Rep s' k g ctr ∧ s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () → Layered.Check.CTermHasStr (fun u => termCell s.t.scope u.val) e →
      s'.string_package = true) := by
  have ⟨_, _, phys, _, _, caches, _⟩ := hrep
  unfold parse.Input.check_string_literals at hcall
  by_cases hs : s.string_package = true
  · simp only [hs, ↓reduceIte] at hcall
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨hrep, rfl, rfl, fun _ _ => hs⟩
  · simp only [ite_eq_right hs, lift, bind_ok] at hcall
    obtain ⟨seen, hseen, hcall⟩ := bind_eq_ok hcall
    obtain ⟨out, hout, hcall⟩ := bind_eq_ok hcall
    obtain ⟨same, ready, admitted, mono, accepted⟩ :=
      check_string_walk s phys.core.keys.tables caches.literals.cached caches.stringPackageSafe.1 _ _ _ hout
    cases out with
    | inl input =>
      simp only [litOut] at same ready admitted mono
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have ht := congrArg parse.Input.t same
      have henv := congrArg parse.Input.env same
      refine ⟨same.symm ▸ rep_string_flag _ hrep ready admitted mono, ht, henv, fun _ hasStr => ?_⟩
      have empty : ∀ x, ¬ SetMem seen x := by
        simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
          std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
        unwind hseen
        (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
      obtain ⟨F, _, pending, closed⟩ := check_string_walk_clean phys.core.terms.store.terms _ _ hout
        (fun x hx => absurd hx (empty x))
      exact (closedClean_no_string closed hasStr (pending e (by change e ∈ [e]; simp))).elim
    | inr result =>
      obtain ⟨verdict, input⟩ := result
      simp only [litOut] at same ready admitted mono
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have ht := congrArg parse.Input.t same
      have henv := congrArg parse.Input.env same
      refine ⟨same.symm ▸ rep_string_flag _ hrep ready admitted mono, ht, henv, fun hr _ => ?_⟩
      exact accepted hr

/-- `check_string_literals` mutates at most `s.string_package` (flipping `false → true` only when
the string literal package is admitted in `s.env`), leaving all other fields of `s` unchanged, and
on `.Ok ()` ensuring any string literal in `e` implies `s'.string_package = true`. -/
theorem check_string_literals_flag {s s' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env) (terms : TermStoreOK s.t.u.levels s.t.scope)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (admitted : s.string_package = true → StringPackageAdmitted s)
    (hcall : parse.Input.check_string_literals s e = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧
    (s'.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) ∧
    (s'.string_package = true → StringPackageAdmitted s) ∧
    (s.string_package = true → s'.string_package = true) ∧
    (r = .Ok () → Layered.Check.CTermHasStr (fun u => termCell s.t.scope u.val) e →
      s'.string_package = true) := by
  unfold parse.Input.check_string_literals at hcall
  by_cases hs : s.string_package = true
  · simp only [hs, ↓reduceIte] at hcall
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨rfl, cached, admitted, fun _ => hs, fun _ _ => hs⟩
  · simp only [ite_eq_right hs, lift, bind_ok] at hcall
    obtain ⟨seen, hseen, hcall⟩ := bind_eq_ok hcall
    obtain ⟨out, hout, hcall⟩ := bind_eq_ok hcall
    obtain ⟨same, ready, adm, mono, accepted⟩ :=
      check_string_walk s tables cached admitted _ _ _ hout
    cases out with
    | inl input =>
      simp only [litOut] at same ready adm mono
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨same, ready, adm, mono, fun _ hasStr => ?_⟩
      have empty : ∀ x, ¬ SetMem seen x := by
        simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
          std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
        unwind hseen
        (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
      obtain ⟨F, _, pending, closed⟩ := check_string_walk_clean terms _ _ hout
        (fun x hx => absurd hx (empty x))
      exact (closedClean_no_string closed hasStr (pending e (by change e ∈ [e]; simp))).elim
    | inr result =>
      obtain ⟨verdict, input⟩ := result
      simp only [litOut] at same ready adm mono
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨same, ready, adm, mono, fun hr _ => accepted hr⟩

end

/-- `scope_backend.Storage.has_free_at` is preserved across any `TermArenasExtend` onto a
well-formed packed arena (transports the original-operand no-free guard across query retries). -/
theorem has_free_at_of_extends {s₁ s₂ : scope_backend.Storage} {e : U32} {b : Bool}
    (hw1 : ArenaWF s₁.packed) (hw2 : ArenaWF s₂.packed)
    (hx : TermArenasExtend s₁ s₂)
    (h : scope_backend.Storage.has_free_at s₁ e = .ok b) :
    scope_backend.Storage.has_free_at s₂ e = .ok b := by
  unfold scope_backend.Storage.has_free_at at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨pn, hpn, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hcell : arenaCell s₂.packed (UScalar.cast .Usize e).val = some pn :=
    hx.packed _ _ (hw1.arenaCell_of_packed_uncached hpn)
  rw [hw2.packed_uncached_of_arenaCell hcell, bind_ok]
  exact hf

/-- `live_known` and `pooled_verdicts` produce a `Store` satisfying `StorePhysOK`, `HolderOK`,
and `KnownNamesIn` against `s.env` at `Context::LIVE`. -/
theorem query_store_setup {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    (hrep : Rep s k g ctr)
    (hknown : parse.Input.live_known s = .ok known)
    (hpool : parse.Input.pooled_verdicts s known = .ok vs)
    (hst : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st s.t.scope s.env.names ∧
    HolderOK s.t s.env st.verdict_known st.native ∧
    KnownNamesIn known s.env.names := by
  obtain ⟨_, _, phys, _, _, caches, _⟩ := hrep
  obtain ⟨_, _, holder⟩ := query_store_verdicts caches.baseHolder
    (fun st hm => (caches.pool st hm).holder) hknown hpool hst
  refine ⟨storePhysOK_with_verdicts hst, holder, ?_⟩
  have resolutions := knownResolutions_of_live_known hknown
  have bound (n : U32) (hm : some n ∈ knownOptions known) : n.val < arenaLen s.env.names := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have bound : i < (knownTexts.map toStr).length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simpa [knownOptions, knownTexts] using this
    obtain ⟨txt, htxt⟩ : ∃ txt, (knownTexts.map toStr)[i]? = some txt :=
      ⟨_, List.getElem?_eq_getElem bound⟩
    have read := resolutions i txt (some n) htxt hi
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨_, lookup, ret⟩ := bind_eq_ok read
    cases Result.ok_injective ret
    exact phys.core.keys.tables.1.some_lt (phys.core.keys.tables.2.2.2.2.2.1 _ _ lookup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro n h <;> exact bound n (by simp [knownOptions, h])

/-! ### `open`, `check_levels`, `answer`, and the query retry loop (`query_loop0_loop0`) -/

private theorem query_local_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty out : U32} {value : Option U32}
    (phys : EnginePhysOK rows ck.en) (hTy : ty.val < termLen ck.en.t.scope)
    (hVal : ∀ v, value = some v → v.val < termLen ck.en.t.scope)
    (run : check.Checker.local ck ty value none = .ok (out, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ out.val < termLen ck'.en.t.scope := by
  obtain ⟨after, hPrefix, _, bound⟩ := checker_local_terms_phys_frame phys.terms hTy hVal run
  refine ⟨⟨after, ?_⟩, hPrefix, bound⟩
  unfold check.Checker.local at run
  peel run as ⟨pushed, hPush⟩
  obtain ⟨id, en⟩ := pushed
  unfold nbe.Engine.push_local at hPush
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hPush)
  peel run as ⟨node, hNode⟩
  obtain ⟨v, t⟩ := node
  have hNames := (terms_node_phys_frame (nd := .Free _) phys.terms.terms phys.names.tNames trivial hNode).2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨hNames, phys.names.storeNames, phys.names.envRows, phys.names.envNames, phys.names.keys,
    phys.names.known, phys.names.ctxNames, phys.names.params, phys.names.failureNames⟩

private theorem query_subst_frame {rows : U32 → Option env.Decl} {ck : check.Checker} {t : term.Terms}
    {e out : U32} {locals : alloc.vec.Vec U32}
    (phys : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hl : ∀ x ∈ locals.val, x.val < termLen ck.en.t.scope)
    (run : term.Terms.subst_many ck.en.t e (alloc.vec.Vec.deref locals) = .ok (out, t)) :
    EnginePhysOK rows { ck.en with t := t } ∧ TermsPrefix ck.en.t t ∧ out.val < termLen t.scope := by
  obtain ⟨ht, hn, hpre, hbound⟩ := terms_subst_many_phys_frame phys.terms.terms phys.names.tNames he
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hl) run
  exact ⟨⟨phys.terms.withTerms ht hpre, phys.names.withTerms hn⟩, hpre, hbound⟩

private theorem query_prefix_bound {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EnginePhysOK rows en) (hp' : EnginePhysOK rows en') (hx : TermsPrefix en.t en'.t)
    {e : U32} (he : e.val < termLen en.t.scope) : e.val < termLen en'.t.scope :=
  Nat.lt_of_lt_of_le he (termLen_le_of_prefix hp.terms.terms.store.terms.store hp'.terms.terms.store.terms.store hx)

private theorem query_view_child_bound {L : verified_arena.Arena level_ast.Univ}
    {sc : scope_backend.Storage} {e : U32} {node : expr_ast.Node}
    (hok : TermStoreOK L sc) (he : e.val < termLen sc) (hc : termCell sc e.val = some node)
    {child : U32} (hm : child ∈ nodeChildren node) : child.val < termLen sc := by
  obtain ⟨_, raw⟩ := hok.decodes e he
  obtain ⟨_, hchild⟩ := Layered.Check.RawTermDenotes.child_raw raw hc hm
  obtain ⟨_, hit⟩ := rawTermDenotes_cell hchild
  exact termCell_some_lt hok.store.packed hit

private theorem query_open_push_frame {rows : U32 → Option env.Decl} {ck after : check.Checker}
    {locals vars : alloc.vec.Vec U32} {q : Usize} {x body : U32}
    (hp : EnginePhysOK rows ck.en) (hl : ∀ x ∈ locals.val, x.val < termLen ck.en.t.scope)
    (hq : q = 0#usize) (hp' : EnginePhysOK rows after.en)
    (hx : TermsPrefix ck.en.t after.en.t) (hbody : body.val < termLen ck.en.t.scope)
    (hNew : x.val < termLen after.en.t.scope) (hPush : alloc.vec.Vec.push locals x = .ok vars) :
    EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
    vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
    (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
  refine ⟨hp', hx, by simp [Leap.Refinement.Models.vec_push_val hPush, hq], ?_, query_prefix_bound hp hp' hx hbody⟩
  intro y hy
  rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hy
  exact hy.elim (fun h => query_prefix_bound hp hp' hx (hl y h)) (fun eq => eq ▸ hNew)

open scoped Model.ProofParts

start_proof query_open_inner_frame {rows : U32 → Option env.Decl} (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
      EnginePhysOK rows ck.en →
      e.val < termLen ck.en.t.scope →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      match out with
      | .inl (_, after) => EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t
      | .inr (after, vars, body) =>
        EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
        vars.val.length = locals.val.length + (if q = 0#usize then n.val - i.val else 0) ∧
        (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h hp he hl
  by_cases hlt : i < n
  case neg =>
    simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hge : n.val ≤ i.val := Nat.le_of_not_gt hlt
    exact ⟨hp, TermsPrefix.refl _, by simp [Nat.sub_eq_zero_of_le hge], hl, he⟩
  simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨step, hstep, h⟩ := bind_eq_ok h
  suffices result :
    match step with
    | .inr (_, after) => after = ck
    | .inl (after, vars, body) =>
      EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
      vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
      (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope by
    cases step with
    | inr err =>
      obtain ⟨msg, after⟩ := err
      change after = ck at result
      subst after
      cases Result.ok_injective h
      exact ⟨hp, TermsPrefix.refl _⟩
    | inl success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hb⟩ := result
      have hi := Leap.Refinement.Models.usize_wrapping_succ_val i (show i.val < n.val from hlt) (by scalar_tac)
      have recur := ih _ _ _ _ _ h hp' hb hl'
      cases out with
      | inl err => exact ⟨recur.1, hx.trans recur.2⟩
      | inr success =>
        obtain ⟨post, postVars, postBody⟩ := success
        refine ⟨recur.1, hx.trans recur.2.1, ?_, recur.2.2.2⟩
        rw [recur.2.2.1, hlen]
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte, hi]
          have hi_lt : i.val < n.val := hlt
          omega
        · simp [hq]
  have viewOK := view_node_spec hp.terms.terms.store.terms.store.packed hp.terms.terms.store.terms.store.extra hv
  have childBound {nd : expr_ast.Node} (hc : termCell ck.en.t.scope e.val = some nd)
      {child : U32} (hm : child ∈ nodeChildren nd) : child.val < termLen ck.en.t.scope :=
    query_view_child_bound hp.terms.terms.store.terms he hc hm
  guard_hyp viewOK : _
  guard_hyp childBound : _

resume_proof query_open_inner_frame := by
  cases view
  case Bound | Free | «Sort» | Const | App | Pi | Proj | Nat | Str =>
    iterate 6 peel hstep as ⟨discard, _hDiscard⟩
    cases Result.ok_injective hstep
    rfl
  case' Let ty value body =>
    guard_hyp viewOK : termCell ck.en.t.scope e.val = some (.Let ty value body)
  case' Lam ty body =>
    guard_hyp viewOK : termCell ck.en.t.scope e.val = some (.Lam ty body)

resume_proof query_open_inner_frame := by
  have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
  have hb := childBound viewOK (child := body) (by simp [nodeChildren])
  by_cases hq : q = 0#usize
  · simp only [hq, ↓reduceIte] at hstep
    peel hstep as ⟨sub, hSub⟩
    obtain ⟨ty', t⟩ := sub
    peel hstep as ⟨loc, hLoc⟩
    obtain ⟨x, after⟩ := loc
    peel hstep as ⟨vars, hPush⟩
    cases Result.ok_injective hstep
    obtain ⟨hs, pre, bound⟩ := query_subst_frame hp ht hl hSub
    obtain ⟨hAfter, pre', hNew⟩ := query_local_frame hs bound (by simp) hLoc
    exact query_open_push_frame hp hl hq hAfter (pre.trans pre') hb hNew hPush
  · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
    cases Result.ok_injective hstep
    exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩

finish_proof query_open_inner_frame := by
  have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
  have hv := childBound viewOK (child := value) (by simp [nodeChildren])
  have hb := childBound viewOK (child := body) (by simp [nodeChildren])
  by_cases hq : q = 0#usize
  · simp only [hq, ↓reduceIte] at hstep
    peel hstep as ⟨subTy, hSubTy⟩
    obtain ⟨ty', t⟩ := subTy
    peel hstep as ⟨subVal, hSubVal⟩
    obtain ⟨v', t'⟩ := subVal
    peel hstep as ⟨loc, hLoc⟩
    obtain ⟨x, after⟩ := loc
    peel hstep as ⟨vars, hPush⟩
    cases Result.ok_injective hstep
    obtain ⟨p1, pre1, ht'⟩ := query_subst_frame hp ht hl hSubTy
    obtain ⟨p2, pre2, hv'⟩ := query_subst_frame (ck := { ck with en := { ck.en with t := t } }) p1
      (query_prefix_bound hp p1 pre1 hv)
      (fun v hm => query_prefix_bound hp p1 pre1 (hl v hm)) hSubVal
    obtain ⟨hAfter, pre3, hNew⟩ := query_local_frame (ck := { ck with en := { ck.en with t := t' } })
      (value := some v') p2 (query_prefix_bound p1 p2 pre2 ht')
      (fun v h => Option.some.inj h ▸ hv') hLoc
    exact query_open_push_frame hp hl hq hAfter ((pre1.trans pre2).trans pre3) hb hNew hPush
  · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
    cases Result.ok_injective hstep
    exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩


private theorem query_open_outer_frame {rows : U32 → Option env.Decl} (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter ck n locals bodies = .ok out →
      EnginePhysOK rows ck.en →
      (∀ e ∈ iter.iter.slice.val.drop iter.iter.i, e.val < termLen ck.en.t.scope) →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      (∀ x ∈ bodies.val, x.val < termLen ck.en.t.scope) →
      EnginePhysOK rows out.2.en ∧ TermsPrefix ck.en.t out.2.en.t ∧
      (∀ vars es, out.1 = .Ok (vars, es) →
        vars.val.length = locals.val.length +
          (if iter.count = 0#usize ∧ iter.iter.i < iter.iter.slice.val.length then n.val else 0) ∧
        es.val.length = bodies.val.length + (iter.iter.slice.val.length - iter.iter.i) ∧
        (∀ x ∈ vars.val, x.val < termLen out.2.en.t.scope) ∧
        (∀ x ∈ es.val, x.val < termLen out.2.en.t.scope)) := by
  partial_induct parse.query.open_loop0
  intro loop ih iter ck locals bodies out h hp hes hl hb
  peel h as ⟨step, hStep⟩
  obtain ⟨head, next⟩ := step
  rcases Layered.Nbe.Physical.enumerate_next_cases hStep with ⟨hend, rfl⟩ | ⟨hi, rfl, hslice, hindex, hcount⟩
  · cases Result.ok_injective h
    refine ⟨hp, TermsPrefix.refl _, ?_⟩
    intro vars es heq
    cases heq
    have hn : ¬ iter.iter.i < iter.iter.slice.val.length := by omega
    exact ⟨by simp [hn], by simp [Nat.sub_eq_zero_of_le hend], hl, hb⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨opened, hop⟩
    have hd := List.drop_eq_getElem_cons hi
    have he := hes _ (by rw [hd]; exact List.mem_cons_self ..)
    have frame := query_open_inner_frame n iter.count _ _ _ _ _ hop hp he hl
    cases opened with
    | inl err =>
      obtain ⟨msg, after⟩ := err
      cases Result.ok_injective h
      exact ⟨frame.1, frame.2, fun _ _ heq => by cases heq⟩
    | inr success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hbody⟩ := frame
      peel h as ⟨sub, hSub⟩
      obtain ⟨outBody, t⟩ := sub
      obtain ⟨hp'', hx', hOutBody⟩ := query_subst_frame hp' hbody hl' hSub
      peel h as ⟨bodies', hPush⟩
      have hpre := hx.trans hx'
      have hes' : ∀ e ∈ next.iter.slice.val.drop next.iter.i, e.val < termLen t.scope := by
        intro e hm
        rw [hslice, hindex] at hm
        exact query_prefix_bound hp hp'' hpre (hes e (by rw [hd]; exact List.mem_cons_of_mem _ hm))
      have hNewBodies : ∀ e ∈ bodies'.val, e.val < termLen t.scope := by
        intro e hm
        rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hm
        exact hm.elim (fun h => query_prefix_bound hp hp'' hpre (hb e h)) (fun eq => eq ▸ hOutBody)
      obtain ⟨hpOut, hxOut, hOut⟩ := ih _ _ _ _ _ h hp'' hes'
        (fun x hx => query_prefix_bound hp' hp'' hx' (hl' x hx)) hNewBodies
      refine ⟨hpOut, hpre.trans hxOut, fun xs es rr => ?_⟩
      obtain ⟨hvars, hbs, hxVars, hxBodies⟩ := hOut xs es rr
      have hNotZero : next.count ≠ 0#usize := by
        intro eq
        rw [eq] at hcount
        have hZero : (0#usize : Usize).val = 0 := rfl
        omega
      refine ⟨?_, ?_, hxVars, hxBodies⟩
      · rw [hvars, hlen]
        have hZero : (0#usize : Usize).val = 0 := rfl
        simp [hNotZero, hi, hZero]
      · rw [hbs, Leap.Refinement.Models.vec_push_val hPush, hslice, hindex]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega

/-- `parse.query.open` opens `n` λ/let binders from `es` into `ck`, preserving `EnginePhysOK` and
`TermsPrefix` on both `Ok` and `Err`, with all returned locals and bodies in range of `ck'.en.t`. On an empty `es`
nothing is opened, whatever `n`. -/
theorem query_open_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {es : Slice U32} {n : Usize}
    {r : core.result.Result ((alloc.vec.Vec U32) × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hes : ∀ e ∈ es.val, e.val < termLen ck.en.t.scope)
    (hcall : parse.query.open ck es n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ locals bodies, r = .Ok (locals, bodies) →
      locals.val.length = (if es.val.isEmpty then 0 else n.val) ∧ bodies.val.length = es.val.length ∧
      (∀ v ∈ locals.val, v.val < termLen ck'.en.t.scope) ∧
      (∀ b ∈ bodies.val, b.val < termLen ck'.en.t.scope)) := by
  unfold parse.query.open at hcall
  peel hcall as ⟨it, hit⟩
  peel hcall as ⟨en, hen⟩
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  have he := query_open_outer_frame n _ _ _ _ _ hcall hp (by simpa using hes) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new])
  refine ⟨he.1, he.2.1, fun locals bodies eq => ?_⟩
  obtain ⟨hl, hb, hvb, hbb⟩ := he.2.2 locals bodies eq
  refine ⟨?_, ?_, hvb, hbb⟩
  · cases eh : es.val <;> simpa [alloc.vec.Vec.new, eh] using hl
  · simpa [alloc.vec.Vec.new] using hb

/-- Decode a physical handle to the unique model name it denotes, when defined. -/
noncomputable def queryDecodeName (s : parse.Input) (n : U32) : Option Model.Name := by
  classical
  exact if h : ∃ nm, DenotesName s n nm then some (Classical.choose h) else none

/-- A denoted name is the result of decoding its handle. -/
theorem queryDecodeName_of {s : parse.Input} {n : U32} {nm : Model.Name}
    (h : DenotesName s n nm) : queryDecodeName s n = some nm := by
  classical
  unfold queryDecodeName
  split
  · rename_i hex
    exact congrArg some ((Classical.choose_spec hex).functional h)
  · rename_i hn
    exact (hn ⟨nm, h⟩).elim

/-- Read a denoted universe level in an engine over the same term store. -/
theorem queryLevelTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {l : U32} {u : Model.ULevel} (h : DenotesLevel s l u) :
    PhysLevelTree (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hc : arenaCell s.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (engineWorld en) p.val = some raw := by
    rw [srcLevelsOfWorld_u32]
    change arenaCell en.t.u.levels p.val = some raw
    rwa [ht]
  induction h with
  | zero hc => exact .zero (cell hc)
  | param hc hn => exact .param (cell hc) (queryDecodeName_of hn)
  | succ hc _ ih => exact .succ (cell hc) ih
  | max hc _ _ ih1 ih2 => exact .max (cell hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (cell hc) ih1 ih2

/-- Read a denoted term in an engine over the same term store. -/
theorem queryTermTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {e : U32} {tm : Model.Term} (h : DenotesTerm s e tm) :
    PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e tm := by
  have cell {p : U32} {raw : expr_ast.Node} (hc : termCell s.t.scope p.val = some raw) :
      nodesOfWorld (engineWorld en) p.val = some raw := by
    rw [nodesOfWorld_u32]
    change termCell en.t.scope p.val = some raw
    rwa [ht]
  induction h with
  | bound hc => exact .bound (cell hc)
  | free hc => exact .free (cell hc)
  | sort hc hl => exact .sort (cell hc) (queryLevelTree ht hl)
  | const hc hn hls => exact .const (cell hc) (queryDecodeName_of hn) (hls.imp fun _ _ h => queryLevelTree ht h)
  | app hc _ _ ih1 ih2 => exact .app (cell hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (cell hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (cell hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (cell hc) ih1 ih2 ih3
  | proj hc hn _ ih => exact .proj (cell hc) (queryDecodeName_of hn) ih
  | natLit hc => exact .natLit (cell hc)
  | strLit hc => exact .strLit (cell hc)

/-- `parse.query.check_levels` succeeds only when every universe parameter occurring in the denoted
term `tm` of `root` belongs to the query's parameter list `ps`. Route: `Check.check_levels_sound`, whose
`StoreOK`/`LevelArenaWF` premises come from `htp`. -/
theorem query_check_levels_sound {s : parse.Input} {ck : check.Checker} {root : U32}
    {ps : List Model.Name} {tm : Model.Term}
    (hckT : ck.en.t = s.t) (htp : TermsPhysOK s.t)
    (hps : List.Forall₂ (DenotesName s) ck.en.params.val ps)
    (hroot : DenotesTerm s root tm)
    (hcall : parse.query.check_levels ck root = .ok (.Ok ())) :
    tm.LevelsIn ps := by
  have scope := check_levels_sound (by rw [hckT]; exact htp.store) (by rw [hckT]; exact htp.levels) hcall
  exact physTermTree_levelsIn (hps.imp fun _ _ h => queryDecodeName_of h) (queryTermTree hckT hroot) scope

/-- `parse.query.answer` preserves `EnginePhysOK` and `TermsPrefix` on both `Ok` and `Err`, and
returns an in-range expression handle on `.Ok (.Term res)`. -/
theorem query_answer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen ck.en.t.scope
      | .DefEq a b => a.val < termLen ck.en.t.scope ∧ b.val < termLen ck.en.t.scope)
    (hcall : parse.query.answer ck q n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen ck'.en.t.scope) := by
  have ofIndex {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = .ok x) :
      x ∈ v.val := List.mem_of_getElem? (vec_index_usize_val read)
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at hcall
  case DefEq a b =>
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [a, b] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact hq.1
        · cases List.mem_singleton.mp mem
          exact hq.2) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      peel hcall as ⟨a', readA⟩
      peel hcall as ⟨b', readB⟩
      peel hcall as ⟨answer, defeq⟩
      obtain ⟨answer, ck2⟩ := answer
      obtain ⟨hp2, pre2, _⟩ := checker_defeq_phys_frame hp1 defeq
      cases answer <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall) <;>
        exact ⟨hp2, pre1.trans pre2, (fun _ eq => by cases eq)⟩
  all_goals
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [_] at mem
        cases List.mem_singleton.mp mem
        exact hq) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      obtain ⟨_, _, localsIn, bodiesIn⟩ := bounds locals bodies rfl
      peel hcall as ⟨body, readBody⟩
      peel hcall as ⟨answer, answerRun⟩
      obtain ⟨answer, ck2⟩ := answer
      have framed := by
        first
        | exact checker_reduce_phys_frame hp1 (bodiesIn _ (ofIndex readBody)) answerRun
        | exact checker_infer_phys_frame hp1 answerRun
      obtain ⟨hp2, pre2, answerIn, _⟩ := framed
      have pre12 := pre1.trans pre2
      cases answer with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
      | Ok v =>
        peel hcall as ⟨levels, checkLevels⟩
        cases levels with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
        | Ok _ =>
          peel hcall as ⟨empty, isEmpty⟩
          split at hcall
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp2, pre12, (fun _ eq => by cases eq; exact answerIn _ rfl)⟩
          · peel hcall as ⟨out, bind⟩
            obtain ⟨result, ck3⟩ := out
            obtain ⟨hp3, pre3, inRange⟩ := checker_bind_phys_frame (vars := alloc.vec.Vec.deref locals) hp2
              (fun u mem => lt_of_lt_of_le (localsIn u (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using mem))
                (termLen_le_of_prefix hp1.terms.terms.store.terms.store hp2.terms.terms.store.terms.store pre2))
              (answerIn v rfl) bind
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp3, pre12.trans pre3, (fun _ eq => by cases eq; exact inRange)⟩

section AnswerSoundness

open Layered.Nbe Layered.Session Layered.Stateful.Native Model.Native
open Metalean CategoryTheory
open Metalean.Checker.Value (punitEnv)

private theorem queryParamHandlesNodup {s : parse.Input} {handles : List U32} {names : List Model.Name}
    (aligned : List.Forall₂ (DenotesName s) handles names) (distinct : names.Nodup) : handles.Nodup := by
  induction aligned with
  | nil => exact List.nodup_nil
  | @cons a nm tail names den rest ih =>
    obtain ⟨avoid, unique⟩ := List.nodup_cons.mp distinct
    refine List.nodup_cons.mpr ⟨?_, ih unique⟩
    intro duplicate
    obtain ⟨other, mem, named⟩ := List.Forall₂.mem_left rest duplicate
    exact avoid (DenotesName.functional named den ▸ mem)

private theorem queryOperandBound {s : parse.Input} {t : term.Terms} {e : U32} {tm : Model.Term}
    (store : StoreOK t.u.levels t.scope) (ext : TermArenasExtend s.t.scope t.scope)
    (denotes : DenotesTerm s e tm) : e.val < termLen t.scope := by
  have root : ∃ nd, termCell s.t.scope e.val = some nd := by
    cases denotes <;> exact ⟨_, by assumption⟩
  obtain ⟨nd, read⟩ := root
  exact termCell_some_lt store.terms.store.packed (ext.cells _ nd read)

private noncomputable def queryResolve (ev : env.Environment) (nm : Model.Name) : Option U32 := by
  classical
  exact if nm ∈ fixedSpellings then
    if h : ∃ o, nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok o then h.choose else none
  else none

private theorem queryResolve_some {ev : env.Environment} {nm : Model.Name} {h : U32}
    (read : queryResolve ev nm = some h) :
    nm ∈ fixedSpellings ∧ nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok (some h) := by
  classical
  unfold queryResolve at read
  split at read
  · rename_i fixed
    split at read
    · rename_i hex
      exact ⟨fixed, hex.choose_spec.trans (congrArg Result.ok read)⟩
    · cases read
  · cases read

private theorem querySpellingBytes {nm : Model.Name} (fixed : nm ∈ fixedSpellings) :
    bv (toStr (nm.toStringWithSep "." false)) = joinBytes nm := by
  have short : ∀ n ∈ fixedSpellings, (joinBytes n).length ≤ 1000 := by decide
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  have bytes := plain_text_bytes plain nonempty
  have len : (nm.toStringWithSep "." false).length ≤ 1000 := by
    have eq := congrArg List.length bytes
    rw [List.length_map, String.length_toList] at eq
    rw [eq]
    exact short nm fixed
  have ascii : ∀ c ∈ (nm.toStringWithSep "." false).toList, c.toNat < 128 := fun c hc =>
    joinBytes_lt plain _ (bytes ▸ List.mem_map_of_mem (f := Char.toNat) hc)
  unfold bv
  rw [toStr_ascii (lit_fits _ len) ascii, bytes]

private theorem querySpellingDenotes {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32}
    (read : nameGet s.env (toStr (nm.toStringWithSep "." false)) = .ok (some h)) : DenotesName s h nm := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  exact display_denotes keys.tables plain nonempty (keys.tables.2.2.2.2.2.1 _ _ read) (querySpellingBytes fixed)

private noncomputable def queryGen (s : parse.Input) (keys : NameKeysOK s.env) : Layered.Nbe.GenContextC where
  resolve := queryResolve s.env
  domainOnly _ missing := by classical simp [queryResolve, missing]
  injective _ _ _ a b := by
    obtain ⟨fa, ra⟩ := queryResolve_some a
    obtain ⟨fb, rb⟩ := queryResolve_some b
    exact (querySpellingDenotes keys fa ra).functional (querySpellingDenotes keys fb rb)

private theorem queryTermsGrow {s : parse.Input} {t : term.Terms}
    (store : StoreOK s.t.u.levels s.t.scope) (store' : StoreOK t.u.levels t.scope)
    (ext : TermArenasExtend s.t.scope t.scope) (lev : ArenaExtends s.t.u.levels t.u.levels) :
    ArenasExtend s { s with t := t } := by
  have a := store.terms.store
  have b := store'.terms.store
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨List.prefix_refl _, List.prefix_refl _⟩,
    ext, lev, ArenaExtends.refl _, ArenaExtends.refl _⟩
  · exact arenaVals_prefix_of_extends a.packed b.packed ext.packed
  · exact arenaVals_prefix_of_extends a.extra b.extra ext.extra
  · exact arenaVals_prefix_of_extends a.level_args b.level_args ext.level_args
  · exact arenaVals_prefix_of_extends a.wide_masks b.wide_masks ext.wide_masks
  · exact arenaVals_prefix_of_extends a.nats b.nats ext.nats
  · exact arenaVals_prefix_of_extends a.strs b.strs ext.strs
  · exact arenaVals_prefix_of_extends store.terms.levelsWF store'.terms.levelsWF lev

private theorem queryResolve_eq {ev : env.Environment} {nm : Model.Name} (fixed : nm ∈ fixedSpellings)
    {o : Option U32} (read : nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok o) :
    queryResolve ev nm = o := by
  classical
  unfold queryResolve
  simp only [fixed, ↓reduceIte]
  split
  · rename_i hex
    exact Result.ok_injective (hex.choose_spec.symm.trans read)
  · rename_i missing
    exact (missing ⟨o, read⟩).elim

private theorem queryGen_known {s : parse.Input} (keys : NameKeysOK s.env)
    {W : Layered.Nbe.World} (known : KnownResolutions s.env synthetic.Context.LIVE W.known) :
    Layered.Nbe.GenKnownMatch W (queryGen s keys) := by
  have atSlot (i : Nat) (nm : Model.Name) (v : Option U32)
      (fixed : nm ∈ fixedSpellings)
      (ht : (knownTexts.map toStr)[i]? = some (toStr (nm.toStringWithSep "." false)))
      (hv : (knownOptions W.known)[i]? = some v) : v = (queryGen s keys).resolve nm := by
    have read := known i _ _ ht hv
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨o, ho, read⟩ := bind_eq_ok read
    cases Result.ok_injective read
    exact (queryResolve_eq fixed ho).symm
  exact ⟨atSlot 0 _ _ (by decide) rfl rfl, atSlot 1 _ _ (by decide) rfl rfl,
    atSlot 2 _ _ (by decide) rfl rfl, atSlot 3 _ _ (by decide) rfl rfl,
    atSlot 4 _ _ (by decide) rfl rfl, atSlot 5 _ _ (by decide) rfl rfl,
    atSlot 6 _ _ (by decide) rfl rfl, atSlot 7 _ _ (by decide) rfl rfl,
    atSlot 8 _ _ (by decide) rfl rfl, atSlot 9 _ _ (by decide) rfl rfl,
    atSlot 10 _ _ (by decide) rfl rfl, atSlot 11 _ _ (by decide) rfl rfl,
    atSlot 12 _ _ (by decide) rfl rfl, atSlot 13 _ _ (by decide) rfl rfl⟩

/-- Minimal safe-row view of an environment table needed by query soundness:
`envRows` plus completeness and soundness on `Model.logical k.entries`.
Constructed from `FlushInput` + `SafeRowsFor` along the query loop route. -/
structure QuerySafeRows (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  envRows : EnvRows s.env g.rows
  complete : ∀ r ∈ Model.logical k.entries, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  sound : ∀ h raw, g.rows h = some raw → raw.unsafe_ = false → raw.«partial» = false →
    ∃ r ∈ Model.logical k.entries, DenotesRow s raw r

private theorem QuerySafeRows.of_arenasExtend {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (grow : ArenasExtend s s') (envRows' : EnvRows s'.env g.rows)
    (rows : QuerySafeRows s k g) : QuerySafeRows s' k g where
  envRows := envRows'
  complete r hr := by
    obtain ⟨h, raw, hit, den⟩ := rows.complete r hr
    exact ⟨h, raw, hit, den.mono grow⟩
  sound h raw hit hu hp := by
    obtain ⟨r, mem, den⟩ := rows.sound h raw hit hu hp
    exact ⟨r, mem, den.mono grow⟩

private theorem querySafeRowInCone {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (rows : QuerySafeRows s k g) (envEq : en.env = s.env) {h : U32} {d : Layered.Nbe.DeclInfo}
    (present : (engineWorld en).decl h = some d) (safe : d.Safe) :
    ∃ r ∈ Model.logical k.entries, queryDecodeName s h = some r.name := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨raw, hit, rfl⟩ := engineWorld_decl_some table present
  obtain ⟨r, mem, den⟩ := rows.sound h raw hit safe.1 safe.2
  exact ⟨r, mem, queryDecodeName_of (rows.envRows.names h raw hit ▸ den.name)⟩

private theorem queryHeadMem {P : Model.Pred} {sp : Model.Name} {e : Metalean.Expr P.ζ 0 0}
    (head : P.ρ.head sp List.nil = some e) : sp ∈ P.rows.map (·.name) := by
  apply (P.denotes.dom sp).mp
  cases h : P.ρ.coord sp with
  | none => simp [Model.Roles.head, h] at head
  | some _ => exact ⟨_, rfl⟩

private theorem querySpellingLookup {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32} (den : DenotesName s h nm) :
    nameGet s.env (toStr (nm.toStringWithSep "." false)) = .ok (some h) := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  obtain ⟨q, cell, bytes⟩ := denotes_display keys.tables den plain nonempty
  have text : q = toStr (nm.toStringWithSep "." false) := by
    apply Slice.ext
    exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) (bytes.trans (querySpellingBytes fixed).symm)
  exact text ▸ keys.spelling nm fixed h q den cell

private theorem querySafeSpelling {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) (mem : nm ∈ (Model.logical k.entries).map (·.name)) :
    ∃ h d, (queryGen s keys).resolve nm = some h ∧ (engineWorld en).decl h = some d ∧ d.Safe ∧
      keepOfCone (Model.logical k.entries) (queryDecodeName s) h = true := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨r, inCone, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, safe⟩ := List.mem_filter.mp inCone
  obtain ⟨h, raw, hit, den⟩ := rows.complete r inCone
  have named : DenotesName s h r.name := rows.envRows.names h raw hit ▸ den.name
  have hs : r.unsafeFlag = false ∧ r.partialFlag = false := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using safe
  refine ⟨h, declInfo raw, queryResolve_eq fixed (querySpellingLookup keys fixed named), ?_,
    ⟨den.unsafeEq.trans hs.1, den.partialEq.trans hs.2⟩, keepOfCone_eq_true_iff.mpr ⟨r, inCone, queryDecodeName_of named⟩⟩
  rw [engineWorld_decl_rows table, hit]
  rfl

private theorem queryReservedSound {s : parse.Input} {en : nbe.Engine} {rows : U32 → Option env.Decl}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (envEq : en.env = s.env)
    (envOK : EnvOK en.t en.env en.context rows) {sp : Model.Name}
    (reserved : toStr (sp.toStringWithSep "." false) ∈ reservedTexts)
    {h : U32} {d : Layered.Nbe.DeclInfo}
    (resolved : queryResolve s.env sp = some h) (declared : (engineWorld en).decl h = some d) : d.Safe := by
  obtain ⟨_, lookup⟩ := queryResolve_some resolved
  obtain ⟨raw, present, rfl⟩ := engineWorld_decl_some envOK.table declared
  have named := envOK.reservedNamed _ h reserved (by
    rw [ctx, envEq, resolve_live_get _ _ _ (by simp [liveContext, synthetic.Context.LIVE]), lookup]
    simp only [bind_ok])
  exact envOK.reservedSafe h raw _ present named reserved

/-- Every successful name decoding has a physical denotation. -/
theorem queryDecodeName_denotes {s : parse.Input} {h : U32} {nm : Model.Name}
    (read : queryDecodeName s h = some nm) : DenotesName s h nm := by
  classical
  unfold queryDecodeName at read
  split at read
  · rename_i hex
    cases Option.some.inj read
    exact Classical.choose_spec hex
  · cases read

/-- Couple a denoted declaration to its model row in the engine world. -/
theorem queryRowCoupled {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {raw : env.Decl} {r : Model.Row} (den : DenotesRow s raw r) :
    PhysRowCoupled (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      (queryDecodeName s) (declInfo raw) r := by
  have kind := den.kind
  have params := den.params.imp fun _ _ h => queryDecodeName_of h
  have ty := queryTermTree ht den.type
  have hu := den.unsafeEq
  have hp := den.partialEq
  cases rawKind : raw.kind <;> cases modelKind : r.kind <;>
    rw [rawKind, modelKind] at kind <;> simp only [DenotesKind] at kind
  all_goals
    refine ⟨params, ty, hu, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (simp only [declInfo, rawKind, modelKind, reduceCtorEq,
        false_implies, forall_const, implies_true, iff_self]; done)
  case Definition.definition.refine_3 =>
    intro v h eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, _, modelKind, queryTermTree ht kind.1⟩
  case Definition.definition.refine_4 =>
    intro v h eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, rawKind, queryTermTree ht kind.1⟩
  case Inductive.former.refine_5 =>
    intro np ni ctors rec refl nst as_ res idx eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hCs, hRec, hRefl, hNst, hAs, hRes, hIdx⟩ := kind
    refine ⟨_, _, _, _, ?_, hCs.imp (fun _ _ h => queryDecodeName_of h),
      hAs.imp (fun _ _ h => queryDecodeName_of h), queryLevelTree ht hRes, queryLevelTree ht hIdx⟩
    simpa only [hNp, hNi, hRec, hRefl, hNst] using modelKind
  case Constructor.ctor.refine_6 =>
    intro ind np nf eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, by simpa only [kind.2.1, kind.2.2] using modelKind, queryDecodeName_of kind.1⟩
  case Constructor.ctor.refine_7 =>
    intro ind np nf eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, _, rawKind, queryDecodeName_of kind.1, kind.2⟩
  case Recursor.recursor.refine_8 =>
    intro np ni nm nmin rules k ind eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hNm, hNmin, hRules, hK, hInd⟩ := kind
    refine ⟨_, _, ?_, queryDecodeName_of hInd, hRules.imp fun _ _ h =>
      ⟨queryDecodeName_of h.1, h.2.1, queryTermTree ht h.2.2⟩⟩
    simpa only [hNp, hNi, hNm, hNmin, hK] using modelKind
  case Quot.quotient.refine_9 =>
    intro str eq
    simp only [declInfo, rawKind] at eq
    cases eq
    refine ⟨_, _, _, modelKind, ?_⟩
    unfold quotKindOfStr? at kind
    split at kind <;> cases kind <;> simp

private theorem queryConeRow {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (grow : ArenasExtend s { s with t := en.t }) {h : U32} {r : Model.Row}
    (mem : r ∈ Model.logical k.entries) (dec : queryDecodeName s h = some r.name) :
    ∃ d, (engineWorld en).decl h = some d ∧ PhysRowCoupled (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) d r := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨j, raw, present, denotes⟩ := rows.complete r mem
  have denJ : DenotesName s j r.name := rows.envRows.names j raw present ▸ denotes.name
  have same := DenotesName.inj keys denJ (queryDecodeName_denotes dec)
  subst j
  refine ⟨declInfo raw, ?_, ?_⟩
  · rw [engineWorld_decl_rows table, present]
    rfl
  · exact queryRowCoupled (s := { s with t := en.t }) (en := en) rfl (denotes.mono grow)

/-- A declaration in a well-formed engine has closed type, value and rule bodies. -/
theorem queryRowsNoFree {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hEnv : EnvOK en.t en.env en.context rows) {h : U32} {d : Layered.Nbe.DeclInfo}
    (hit : (engineWorld en).decl h = some d) :
    Layered.Nbe.NoFree (engineWorld en).node d.ty ∧
      (∀ val hints, d.kind = .Definition val hints → Layered.Nbe.NoFree (engineWorld en).node val) ∧
      (∀ np ni nm nmin rules k ind r', d.kind = .Recursor np ni nm nmin rules k ind →
        r' ∈ rules.val → Layered.Nbe.NoFree (engineWorld en).node r'.rhs) := by
  obtain ⟨raw, hraw, rfl⟩ := engineWorld_decl_some hEnv.table hit
  exact ⟨Layered.Check.TermClosed.noFree (hEnv.tyClosed h raw hraw),
    fun v hs hk => Layered.Check.TermClosed.noFree (hEnv.valueClosed h raw v hs hraw hk).toTermClosed,
    fun np ni nm nmin rules k ind r hk hr =>
      Layered.Check.TermClosed.noFree (hEnv.rhsClosed h raw np ni nm nmin rules k ind r hraw hk hr)⟩

/-- An engine level read agrees with evaluation over its source arena. -/
theorem queryLevelsAgree {en : nbe.Engine} {l : U32} {u : Layered.Nbe.Lvl}
    (read : (engineWorld en).level l = some u) : Layered.Nbe.RawUnivEval (srcLevelsOfWorld (engineWorld en)) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hit : arenaCell en.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (engineWorld en) p.val = some raw := (srcLevelsOfWorld_u32 _ _).trans hit
  have eval := engineWorld_level.mp read
  clear read
  induction eval with
  | zero h => exact .zero (cell h)
  | param h => exact .param (cell h)
  | succ h _ ih => exact .succ (cell h) ih
  | max h _ _ ih1 ih2 => exact .max (cell h) ih1 ih2
  | imax h _ _ ih1 ih2 => exact .imax (cell h) ih1 ih2

private theorem queryLevelParams {ps : List Lean.Name} {u : Model.ULevel} {lv : Level ps.length}
    (read : Model.ULevel.Denotes ps u lv) : u.ParamsIn ps := by
  induction read with
  | zero => trivial
  | param i => exact List.getElem_mem i.isLt
  | succ _ ih => exact ih
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem queryReadLevels {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {R : HeadRuleSet ζ}
    {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n} (read : Model.Reads E R ρ ps hnd Ξ φ t e) : t.LevelsIn ps := by
  induction read with
  | bound _ | free _ | natLit _ | strLit _ => trivial
  | sort hl => exact queryLevelParams hl
  | const hls hhead =>
    clear hhead
    intro l mem
    induction hls with
    | nil => cases mem
    | cons h _ ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact queryLevelParams h
      · exact ih mem
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem queryRowLevels {P : Model.Pred} {r : Model.Row} (row : r ∈ P.rows) :
    r.type.LevelsIn r.params ∧
      (∀ v hs, r.kind = .definition v hs → v.LevelsIn r.params) ∧
      (∀ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind →
        ∀ rl ∈ rules, rl.rhs.LevelsIn r.params) := by
  obtain ⟨_, _, _, _, _, ty, _, _, _, defn, _, _, recur, _⟩ := P.denotes.reads r row
  refine ⟨queryReadLevels ty, ?_, ?_⟩
  · intro v hs kind
    obtain ⟨hu, hp⟩ := P.denotes.safe r row
    obtain ⟨_, read, _⟩ := defn v hs kind hu hp
    exact queryReadLevels read
  · intro np ni nm nmin rules k ind kind rule mem
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, reads⟩ := recur np ni nm nmin rules k ind kind
    obtain ⟨_, _, _, _, read, _⟩ := reads rule mem
    exact queryReadLevels read

private theorem queryNatBelow {s : parse.Input} {e : U32} {t : Model.Term}
    (den : DenotesTerm s e t) (nat : TermHasNatTree t) :
    ∃ leaf k, NodeBelow (termCell s.t.scope) e leaf ∧ termCell s.t.scope leaf.val = some (.Nat k) := by
  induction den with
  | natLit cell => exact ⟨_, _, .root, cell⟩
  | bound _ | free _ | sort _ _ | const _ _ _ | strLit _ => exact nat.elim
  | app cell _ _ ih1 ih2 | lam cell _ _ ih1 ih2 | pi cell _ _ ih1 ih2 =>
    rcases nat with h | h
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih1 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih2 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
  | letE cell _ _ _ ih1 ih2 ih3 =>
    rcases nat with h | h | h
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih1 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih2 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih3 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
  | proj cell _ _ ih =>
    obtain ⟨leaf, k, below, atLeaf⟩ := ih nat
    exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩

private theorem queryRowNatSpelled {s : parse.Input} {rows : U32 → Option env.Decl}
    {h : U32} {raw : env.Decl} {r : Model.Row}
    (table : EnvRows s.env rows) (closed : DeclsClosed s.t s.env)
    (present : rows h = some raw) (den : DenotesRow s raw r) (hasNat : RowHasNatTree r)
    {sp : Model.Name} (member : sp ∈ natLitNames) : Spelled s.env sp := by
  have support {e : U32} {t : Model.Term} (root : e ∈ declRoots raw)
      (td : DenotesTerm s e t) (nat : TermHasNatTree t) : Spelled s.env sp := by
    obtain ⟨leaf, k, below, hit⟩ := queryNatBelow td nat
    exact closed.nat h raw ((table.map h).trans (congrArg Result.ok present)) e root leaf k below hit sp member
  rcases hasNat with ty | kind
  · exact support (by simp [declRoots]) den.type ty
  · have kindDen := den.kind
    generalize hk : raw.kind = tag at kindDen
    cases tag <;> cases modelKind : r.kind <;>
      simp only [DenotesKind, modelKind] at kindDen kind
    case Definition.definition =>
      exact support (by simp [declRoots, hk]) kindDen.1 kind
    case Recursor.recursor =>
      obtain ⟨rule, mem, hasNat⟩ := kind
      have rules := kindDen.2.2.2.2.1
      obtain ⟨rawRule, rawMember, ruleDen⟩ := List.Forall₂.mem_right rules _ mem
      exact support (by
        simp only [declRoots, hk, List.mem_cons, List.mem_map]
        exact .inr ⟨rawRule, rawMember, rfl⟩) ruleDen.2.2 hasNat

/-- The five reserved slots are safe whenever their spelling resolutions are safe. -/
theorem knownReservedSafe {W : Layered.Nbe.World} {gen : Layered.Nbe.GenContextC}
    (knownEq : Layered.Nbe.GenKnownMatch W gen)
    (reserved : ∀ {sp : Model.Name}, sp ∈ fixedSpellings →
      toStr (sp.toStringWithSep "." false) ∈ reservedTexts →
      ∀ {h d}, gen.resolve sp = some h → W.decl h = some d → d.Safe) :
    (∀ n d, W.known.nat = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.nat_zero = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.nat_succ = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.bool_true = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.bool_false = some n → W.decl n = some d → d.Safe) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ hk hd => reserved (sp := `Nat) (by decide) (by change toStr "Nat" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Nat.zero) (by decide) (by change toStr "Nat.zero" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat_zero.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Nat.succ) (by decide) (by change toStr "Nat.succ" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat_succ.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Bool.true) (by decide) (by change toStr "Bool.true" ∈ reservedTexts; simp [reservedTexts]) (knownEq.bool_true.symm.trans hk) hd
  · exact fun _ _ hk hd => reserved (sp := `Bool.false) (by decide) (by change toStr "Bool.false" ∈ reservedTexts; simp [reservedTexts]) (knownEq.bool_false.symm.trans hk) hd

private theorem queryWorldCoupled {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g)
    (envEq : en.env = s.env) {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (closed : DeclsClosed en.t s.env)
    (known : KnownResolutions s.env synthetic.Context.LIVE (engineWorld en).known)
    (grow : ArenasExtend s { s with t := en.t })
    (pred : P.rows = Model.logical k.entries) :
    PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) := by
  let W := engineWorld en
  let C := Model.logical k.entries
  let gen := queryGen s keys
  have knownEq : Layered.Nbe.GenKnownMatch W gen := queryGen_known keys known
  have spells {sp : Model.Name} {h : U32} (hr : gen.resolve sp = some h) : queryDecodeName s h = some sp := by
    obtain ⟨fixed, lookup⟩ := queryResolve_some hr
    exact queryDecodeName_of (querySpellingDenotes keys fixed lookup)
  have coneName {sp : Model.Name} {h : U32} {d : Layered.Nbe.DeclInfo}
      (hr : gen.resolve sp = some h) (hd : W.decl h = some d) (safe : d.Safe) :
      ∃ r ∈ C, r.name = sp := by
    obtain ⟨r, mem, dec⟩ := querySafeRowInCone rows envEq hd safe
    exact ⟨r, mem, Option.some.inj (dec.symm.trans (spells hr))⟩
  have headMem {sp : Model.Name} {e : Expr P.ζ 0 0}
      (read : P.ρ.head sp List.nil = some e) : sp ∈ C.map (·.name) := by
    rw [show C = Model.logical k.entries from rfl, ← pred]
    exact queryHeadMem read
  have resolved {sp : Model.Name} (fixed : sp ∈ fixedSpellings) (mem : sp ∈ C.map (·.name)) :
      ∃ h d, gen.resolve sp = some h ∧ W.decl h = some d ∧ d.Safe := by
    obtain ⟨h, d, hr, hd, safe, _⟩ := querySafeSpelling (en := en) keys rows envEq fixed mem
    exact ⟨h, d, hr, hd, safe⟩
  have reserved {sp : Model.Name} {h : U32} {d : Layered.Nbe.DeclInfo}
      (res : toStr (sp.toStringWithSep "." false) ∈ reservedTexts)
      (hr : gen.resolve sp = some h) (hd : W.decl h = some d) : d.Safe :=
    queryReservedSound ctx envEq envOK res hr hd
  refine
    { decodeInj := fun a b nm ha hb =>
        DenotesName.inj keys (queryDecodeName_denotes ha) (queryDecodeName_denotes hb)
      coneSafe := fun r mem => P.denotes.safe r (pred.symm ▸ mem)
      coneRow := fun h r mem dec => queryConeRow keys rows envEq grow mem dec
      coneNoFree := fun _ _ _ _ _ hit => queryRowsNoFree envOK hit
      knownMatch := knownEq
      spellingsDecode := fun _ _ _ hr => spells hr
      spellingsInCone := fun _ _ _ _ _ hr hd safe => coneName hr hd safe
      levelsAgree := fun _ _ => queryLevelsAgree
      knownReservedSafe := knownReservedSafe knownEq (fun _ res _ _ hr hd => reserved res hr hd)
      natCtorsResolved := ?_
      boolCtorsResolved := ?_
      coneLevelsScoped := fun r mem => queryRowLevels (P := P) (pred.symm ▸ mem)
      natLitInCone := ?_
      strLitInCone := ?_ }
  · intro _ _ hr hd safe
    obtain ⟨r, mem, spelling⟩ := coneName hr hd safe
    have inPred : `Nat ∈ P.rows.map (·.name) := pred.symm ▸ List.mem_map.mpr ⟨r, mem, spelling⟩
    obtain ⟨_, _, _, _, zero, succ, _, _⟩ := P.denotes.reserved.nat inPred
    exact ⟨resolved (by decide) (headMem zero), resolved (by decide) (headMem succ)⟩
  · intro _ _ hr hd safe
    obtain ⟨r, mem, spelling⟩ := coneName hr hd safe
    have inPred : `Bool ∈ P.rows.map (·.name) := pred.symm ▸ List.mem_map.mpr ⟨r, mem, spelling⟩
    obtain ⟨_, _, _, _, tru, fals, _, _⟩ := P.denotes.reserved.bool inPred
    exact ⟨resolved (by decide) (headMem tru), resolved (by decide) (headMem fals)⟩
  · rintro ⟨r, mem, nat⟩ sp member
    have rows := QuerySafeRows.of_arenasExtend grow rows.envRows rows
    obtain ⟨h, raw, present, den⟩ := rows.complete r mem
    obtain ⟨i, lit, lookup, named, installed⟩ := queryRowNatSpelled rows.envRows closed present den nat member
    have fixed : sp ∈ fixedSpellings := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    have res : toStr (sp.toStringWithSep "." false) ∈ reservedTexts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · change toStr "Nat" ∈ reservedTexts
        simp [reservedTexts]
      · change toStr "Nat.zero" ∈ reservedTexts
        simp [reservedTexts]
      · change toStr "Nat.succ" ∈ reservedTexts
        simp [reservedTexts]
    have hr : gen.resolve sp = some i := queryResolve_eq fixed lookup
    have row : g.rows i = some lit := Result.ok_injective ((rows.envRows.map i).symm.trans installed)
    have hd : W.decl i = some (declInfo lit) := by
      rw [engineWorld_decl_rows envOK.table, row]
      rfl
    have safe := reserved res hr hd
    obtain ⟨r', mem', dec⟩ := querySafeRowInCone rows envEq hd safe
    exact ⟨i, declInfo lit, hr, hd, safe, keepOfCone_eq_true_iff.mpr ⟨r', mem', dec⟩⟩

  · rintro text ⟨r, mem, contains⟩ sp head
    have coord := row_stringCoord (P := P) (pred.symm ▸ mem) contains sp head
    have inCone : sp ∈ C.map (·.name) := by
      simpa only [C, ← pred] using (P.denotes.dom sp).mp coord
    have fixed : sp ∈ fixedSpellings := by
      have support := stringLiteralHeads_mem_strLit head
      simp only [List.mem_cons, List.not_mem_nil, or_false] at support
      rcases support with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact querySafeSpelling (en := en) keys rows envEq fixed inCone

private theorem queryPassCoupled_of_rows {s : parse.Input} {k : Model.K} {g : RepGhost}
    {kn : nbe.Known} {t : term.Terms} {st : nbe.Store} {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = Result.ok kn)
    (initial : QueryState g.rows s.env kn t st)
    (toPass : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (envEq : en.env = s.env) {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (known : en.known = kn)
    (store : StoreOK en.t.u.levels en.t.scope)
    (nodes : TermArenasExtend t.scope en.t.scope) (levels : ArenaExtends t.u.levels en.t.u.levels)
    (pred : P.rows = Model.logical k.entries) :
    ArenasExtend s { s with t := en.t } ∧
      EnvOK en.t en.env en.context g.rows ∧
      PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) := by
  have envOK : EnvOK en.t en.env en.context g.rows := by
    rw [envEq, ctx]
    have grown := initial.env.grow nodes initial.store.terms.levelsWF store.terms.levelsWF levels
    exact { grown with reservedNamed := grown.reservedNamed }
  have resolve : KnownResolutions s.env synthetic.Context.LIVE (engineWorld en).known := by
    change KnownResolutions s.env synthetic.Context.LIVE en.known
    rw [known]
    exact knownResolutions_of_live_known hkn
  have ext := queryTermsGrow store0 store (toPass.1.trans nodes) (toPass.2.trans levels)
  exact ⟨ext, envOK, queryWorldCoupled keys rows envEq ctx envOK
    (initial.closed.grow initial.env nodes) resolve ext pred⟩

private theorem queryAgreement_unmask {W : Layered.Nbe.World} {g : Layered.Nbe.GenContextC}
    {L : Layered.Nbe.LogicalWorld} {K : U32 → Prop} {keep : U32 → Bool}
    (agree : Layered.Nbe.WorldAgreesC (restrictWorld W keep) g K L)
    (safeKept : ∀ n d, W.decl n = some d → d.Safe → keep n = true)
    (keptResolves : ∀ n, keep n = true → ∃ occ, L.B.resolve n = some occ) :
    Layered.Nbe.WorldAgreesC W g K L := by

  let Wm := restrictWorld W keep
  have knownMatch : Layered.Nbe.GenKnownMatch W g := by
    rcases agree.knownMatch with ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o⟩
    exact ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o⟩
  have keptRead {n : U32} {d : Layered.Nbe.DeclInfo} (read : W.decl n = some d)
      (safe : d.Safe) : Wm.decl n = some d := by
    simp [Wm, restrictWorld, safeKept n d read safe, read]
  have readUnmasked {n : U32} {d : Layered.Nbe.DeclInfo} (read : Wm.decl n = some d) :
      W.decl n = some d := by
    simpa [Wm, restrictWorld, show keep n = true from by
      cases h : keep n <;> simp [Wm, restrictWorld, h] at read ⊢] using read
  have resolvedDecl {n : U32} {d : Layered.Nbe.DeclInfo} {occ : Leap.EndStatement.Occurrence}
      (read : W.decl n = some d) (res : L.B.resolve n = some occ) : Wm.decl n = some d := by
    obtain ⟨d', named, _⟩ := agree.resolveSafe n occ res
    rw [readUnmasked named] at read
    cases Option.some.inj read
    exact named
  have nativeResult {op : native.Op} {x y : Nat} {r : Layered.Nbe.CVal}
      (returned : Layered.Nbe.NativeResult W op x y r) : Layered.Nbe.NativeResult Wm op x y r := by
    have boolResult {k : Option U32}
        (h : ∃ b, W.ReservedSafe k b ∧ W.Named b List.nil r) :
        ∃ b, Wm.ReservedSafe k b ∧ Wm.Named b List.nil r := by
      obtain ⟨b, ⟨resolved, d, read, safe⟩, c, fits, result⟩ := h
      have η : Wm.cls b = W.cls b := by
        unfold Layered.Nbe.World.cls
        rw [keptRead read safe, read]
      exact ⟨b, ⟨resolved, d, keptRead read safe, safe⟩, c,
        by simpa only [Layered.Nbe.World.ClassFits, η] using fits, result⟩
    cases op <;> simp only [Layered.Nbe.NativeResult] at returned ⊢
    all_goals first
      | exact returned
      | (split at returned <;> rename_i condition <;>
          simpa only [condition, Bool.false_eq_true, ↓reduceIte, show Wm.known = W.known from rfl]
            using boolResult returned)
  refine
    { declSound := fun n d occ read res => agree.declSound n d occ (resolvedDecl read res) res
      resolveSafe := fun n occ res => by
        obtain ⟨d, read, safe⟩ := agree.resolveSafe n occ res
        exact ⟨d, readUnmasked read, safe⟩
      resolvesSafeFoot := fun n d _ read safe => keptResolves n (safeKept n d read safe)
      spellingsAgree := ?_
      knownMatch := knownMatch
      nodesAgree := agree.nodesAgree
      nodesAgreeInv := agree.nodesAgreeInv
      ctorCoordKind := fun n d occ {_} η s c read res coord =>
        agree.ctorCoordKind n d occ η s c (resolvedDecl read res) res coord
      srcLevelsAgree := agree.srcLevelsAgree
      levelsAgree := agree.levelsAgree
      reservedBuiltins := ⟨fun n d hr hd hs => agree.reservedBuiltins.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.2.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.2.2 n d hr (keptRead hd hs) hs⟩
      nativeSound := ?_
      propProjMotiveOK := agree.propProjMotiveOK }
  · intro sp fixed
    have h := agree.spellingsAgree sp fixed
    cases hr : g.resolve sp with
    | none => simpa only [hr] using h
    | some n =>
      cases hd : W.decl n with
      | none => simpa [hr, restrictWorld, hd] using h
      | some d =>
        by_cases safe : d.Safe
        · have hm : (restrictWorld W keep).decl n = some d := keptRead hd safe
          simpa only [hr, hd, hm] using h
        · cases hk : keep n
          · simpa [hr, hd, restrictWorld, hk, show ¬ (d.unsafe_ = false ∧ d.partial_ = false) from safe] using h
          · simpa [hr, hd, restrictWorld, hk] using h
  · intro n op x y r occ rc cls nop auth result res coord
    obtain ⟨d, read, _⟩ := agree.resolveSafe n occ res
    have clEq : (restrictWorld W keep).cls n = W.cls n := by
      unfold Layered.Nbe.World.cls
      rw [read, readUnmasked read]
    exact agree.nativeSound n op x y r occ rc (by simpa only [Layered.Nbe.World.ClassIs, clEq] using cls)
      nop auth (nativeResult result) res coord

private theorem queryAgree {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {ps : List U32} {nd : ps.Nodup}
    (phys : QuerySafeRows s k g) (envEq : en.env = s.env) {gen : Layered.Nbe.GenContextC}
    (coupled : PhysWorldCoupled (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (nativeVerified : ConeNativeVerified P .id (engineWorld en) gen (queryDecodeName s)
      (Model.logical k.entries) coupled) :
    Layered.Nbe.WorldAgreesC (engineWorld en) gen (fun _ => True)
      (predLogicalWorld P .id (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries)
        coupled.decodeInj ps nd false false) := by
  apply queryAgreement_unmask (query_worldAgreesC_of_pred pred coupled (Model.rowRefsClosed_of_pred P pred inv.rows)
    nativeVerified)
  · intro h d hit safe
    exact keepOfCone_eq_true_iff.mpr (querySafeRowInCone phys envEq hit safe)
  · intro h kept
    refine ⟨handleOcc h, ?_⟩
    change (if keepOfCone (Model.logical k.entries) (queryDecodeName s) h = true
      then some (handleOcc h) else none) = some (handleOcc h)
    simp only [kept, ↓reduceIte]

private theorem queryCoordInCone {k : Model.K} {P : Model.Pred}
    (pred : P.rows = Model.logical k.entries) {nm : Model.Name}
    (coord : ∃ rc, P.ρ.coord nm = some rc) : ∃ r ∈ Model.logical k.entries, r.name = nm :=
  List.mem_map.mp (pred ▸ (P.denotes.dom nm).mp coord)

private theorem queryReadsMentions {k : Model.K} {P : Model.Pred}
    (pred : P.rows = Model.logical k.entries) {ps : List Model.Name} {nd : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ ps.length n m} {t : Model.Term} {x : Expr P.ζ ps.length n}
    (read : Model.Reads P.E .all P.ρ ps nd Ξ (fun _ => none) t x) :
    ∀ nm ∈ t.mentions, ∃ r ∈ Model.logical k.entries, r.name = nm :=
  fun nm mem => queryCoordInCone pred (Model.reads_mentions_in_dom read nm mem)

private theorem queryRowReserved {k : Model.K} (inv : Model.Inv k) {r : Model.Row}
    (mem : r ∈ Model.logical k.entries) : ∃ rows, Model.ReservedOK rows r := by
  obtain ⟨entry, entryMem, rowMem⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp entryMem
  exact Model.rowsOf_reservedOK (inv.rows i entry atEntry) r rowMem

private theorem queryNatOfZero {k : Model.K} {P : Model.Pred} (inv : Model.Inv k)
    (pred : P.rows = Model.logical k.entries) (zero : `Nat.zero ∈ P.rows.map (·.name)) :
    `Nat ∈ P.rows.map (·.name) := by
  have closed := Model.rowRefsClosed_of_pred P pred inv.rows
  obtain ⟨r, mem, named⟩ := List.mem_map.mp zero
  have inCone : r ∈ Model.logical k.entries := pred ▸ mem
  obtain ⟨before, schema⟩ := queryRowReserved inv inCone
  have shape : r.kind = .ctor `Nat 0 0 := by
    simp [Model.ReservedOK, named] at schema
    exact schema.2.2.2.1
  obtain ⟨parent, parentMem, nameEq⟩ := closed r inCone `Nat (by simp [Model.Row.refs, shape, Model.Kind.refs])
  exact List.mem_map.mpr ⟨parent, pred.symm ▸ parentMem, nameEq⟩

private theorem queryLitNZero {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {ℓ : Nat} :
    ∀ {k : Nat} {e : Expr ζ ℓ 0}, ρ.litN k = some e → ∃ rc, ρ.coord `Nat.zero = some rc
  | 0, e, read => by
    simp only [Model.Roles.litN, Model.Roles.head, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨rc, coord, _⟩ := read
    exact ⟨rc, coord⟩
  | k + 1, e, read => by
    simp only [Model.Roles.litN, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨succ, _, prev, readPrev, _⟩ := read
    exact queryLitNZero readPrev

private theorem queryReadsNatZero {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {R : HeadRuleSet ζ}
    {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n} (read : Model.Reads E R ρ ps hnd Ξ φ t e) :
    TermHasNatTree t → ∃ rc, ρ.coord `Nat.zero = some rc := by
  induction read with
  | bound _ | free _ | sort _ | const _ _ | strLit _ => exact False.elim
  | natLit read => intro _; exact queryLitNZero read
  | app _ _ f a | lam _ _ f a | pi _ _ f a => intro h; exact h.elim f a
  | letE _ _ _ t v b => intro h; exact h.elim t (fun h => h.elim v b)
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem queryReadsToDAG {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x)) :
    ExprDenotes P.E .all (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x := by
  refine reads_to_exprDenotes (hndN := nd) hc
    params Ξ tree (queryReadsMentions pred read) (queryReadLevels read) ?_ ?_ ?_
  · intro nativeLiteral nm member
    have natMem := queryNatOfZero inv pred ((P.denotes.dom _).mp (queryReadsNatZero read nativeLiteral))
    obtain ⟨_, _, _, nat, zero, succ, _, _⟩ := P.denotes.reserved.nat natMem
    have all : ∀ sp ∈ natLitNames, sp ∈ P.rows.map (·.name) := by
      intro sp mem
      change sp ∈ [`Nat, `Nat.zero, `Nat.succ] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact queryHeadMem nat
      · exact queryHeadMem zero
      · exact queryHeadMem succ
    have fixed : nm ∈ fixedSpellings := by
      change nm ∈ [`Nat, `Nat.zero, `Nat.succ] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    exact querySafeSpelling keys rows envEq fixed (pred ▸ all nm member)
  · intro str contains nm member
    have inCone := (P.denotes.dom nm).mp (reads_stringCoord read contains nm member)
    have fixed : nm ∈ fixedSpellings := by
      have support := stringLiteralHeads_mem_strLit member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at support
      rcases support with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact querySafeSpelling keys rows envEq fixed (pred ▸ inCone)
  · simpa only [Model.Term.rename_id] using read

private theorem queryReadWithProj {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x)) :
    let B := predBindingTable P .id (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) hc.decodeInj
    ExprDenotes P.E .all B (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x ∧
    Layered.Nbe.ExprProjTeleOK P.E B (nodesOfWorld (engineWorld en)) e x := by
  refine ⟨queryReadsToDAG keys rows envEq hc pred inv params tree read, ?_⟩
  apply (exprProjTeleOK_iff_projTeleOK hc
    tree (queryReadsMentions pred read)).2
  rw [Model.Term.rename_id]
  have transfer {a b : Nat} (h : a = b) {z : Expr P.ζ a n}
      (pr : Model.ProjTeleOK P.E P.ρ t (h ▸ z)) : Model.ProjTeleOK P.E P.ρ t z := by
    subst b
    exact pr
  exact transfer params.length_eq read.projTeleOK

private theorem queryTypingCast {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : Leap.EndStatement.LocalContext ζ a n m} {x : Expr ζ a n} {T : Expr ζ a m}
    (typing : E[Ξ.toCtx] ⊢ x.subst Ξ.letSubst : T) :
    E[(h ▸ Ξ).toCtx] ⊢ (h ▸ x).subst (h ▸ Ξ).letSubst : (h ▸ T) := by
  subst b
  exact typing

private theorem querySubstNil {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.subst (LocalContext.nil : Leap.EndStatement.LocalContext ζ ℓ 0 0).letSubst = e := by
  have eq : (LocalContext.nil : Leap.EndStatement.LocalContext ζ ℓ 0 0).letSubst = Subst.id := funext fun v => v.elim0
  rw [eq, Expr.subst_id]

private theorem queryDAGToReads {s : parse.Input} {k : Model.K}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup} {gen : Layered.Nbe.GenContextC}
    (hc : PhysWorldCoupled (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries))
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : ExprDenotes P.E .all (predBindingTable P .id gen (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x) :
    Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x) := by
  simpa only [Model.Term.rename_id] using exprDenotes_to_reads (P := P) (ν := .id) (hndN := nd) hc
    params Ξ tree read

private theorem queryDefeqCast {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : Leap.EndStatement.LocalContext ζ a n m} {x y : Expr ζ a n} {T : Expr ζ a m}
    (eq : E[Ξ.toCtx] ⊢ x.subst Ξ.letSubst ≡ y.subst Ξ.letSubst : T) :
    E[(h ▸ Ξ).toCtx] ⊢ (h ▸ x).subst (h ▸ Ξ).letSubst ≡ (h ▸ y).subst (h ▸ Ξ).letSubst : (h ▸ T) := by
  subst b
  exact eq

private theorem queryTypedToModel {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n} {T : Expr P.ζ psH.length m}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (typed : TypedRead P.E .all (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x T) :
    Model.TypedReads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t
      (params.length_eq ▸ x) (params.length_eq ▸ T) := by
  refine ⟨queryDAGToReads (nd := nd) hc params tree typed.1, queryTypingCast params.length_eq typed.2.1, ?_⟩
  intro y read
  let eq := params.length_eq
  have hy : Model.Reads P.E .all P.ρ ps nd (eq ▸ Ξ) (fun _ => none) t (eq ▸ (eq.symm ▸ y)) := by
    rwa [expr_cast_cancel eq y]
  have dag := queryReadsToDAG (ndH := ndH) keys rows envEq hc pred inv params tree hy
  have converted := queryDefeqCast eq (typed.2.2 _ dag)
  rw [expr_cast_cancel eq y] at converted
  exact converted

private def QueryBinderTree (nodes : Nat → Option expr_ast.Node)
    (levels : Nat → Option level_ast.Univ) (nameOf : U32 → Option Model.Name) :
    (U32 ⊕ (U32 × U32)) → (Model.Term ⊕ (Model.Term × Model.Term)) → Prop
  | .inl raw, .inl model => PhysTermTree nodes levels nameOf raw model
  | .inr (ty, value), .inr (modelTy, modelValue) =>
    PhysTermTree nodes levels nameOf ty modelTy ∧ PhysTermTree nodes levels nameOf value modelValue
  | _, _ => False

private theorem queryPeelBinders {nodes : Nat → Option expr_ast.Node}
    {levels : Nat → Option level_ast.Univ} {nameOf : U32 → Option Model.Name} :
    ∀ (n : Nat) {root : U32} {t rest : Model.Term} {bs : List (Model.Term ⊕ (Model.Term × Model.Term))},
      PhysTermTree nodes levels nameOf root t →
      Model.peelBinders n t = some (bs, rest) →
      ∃ rawBs rawRest, peelWrittenBinders nodes n root = some (rawBs, rawRest) ∧
        List.Forall₂ (QueryBinderTree nodes levels nameOf) rawBs bs ∧
        PhysTermTree nodes levels nameOf rawRest rest
  | 0, root, t, rest, bs, tree, peel => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    exact ⟨List.nil, root, rfl, .nil, tree⟩
  | n + 1, root, t, rest, bs, tree, peel => by
    cases tree <;> simp only [Model.peelBinders, Option.map_eq_some_iff] at peel <;> try contradiction
    case lam dom body cell =>
      rename_i d b td tb
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨rawBs, rawRest, physPeel, denBs, denBody⟩ := queryPeelBinders n body step
      refine ⟨.inl d :: rawBs, rawRest, ?_, ?_, denBody⟩
      · rw [peelWrittenBinders, cell]
        dsimp only
        rw [physPeel]
        rfl
      · exact .cons dom denBs
    case letE ty value body cell =>
      rename_i rt rv rb mt mv mb
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨rawBs, rawRest, physPeel, denBs, denBody⟩ := queryPeelBinders n body step
      refine ⟨.inr (rt, rv) :: rawBs, rawRest, ?_, ?_, denBody⟩
      · rw [peelWrittenBinders, cell]
        dsimp only
        rw [physPeel]
        rfl
      · exact .cons ⟨ty, value⟩ denBs

private theorem queryForall₂Snoc {α β : Type} {R : α → β → Prop} {y : β} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs (ys ++ [y]) →
      ∃ (xs₀ : List α) (x : α), xs = xs₀ ++ [x] ∧ List.Forall₂ R xs₀ ys ∧ R x y
  | xs, [], rel => by
    change List.Forall₂ R xs ([y]) at rel
    cases rel with
    | cons h ht => cases ht; exact ⟨[], _, rfl, .nil, h⟩
  | xs, a :: ys, rel => by
    change List.Forall₂ R xs (a :: (ys ++ [y])) at rel
    cases rel with
    | cons h ht =>
      obtain ⟨xs₀, x, rfl, rel, last⟩ := queryForall₂Snoc ht
      exact ⟨_ :: xs₀, x, rfl, .cons h rel, last⟩

private theorem queryTeleCastVar {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : Leap.EndStatement.LocalContext ζ a n m) (A : Expr ζ a n) :
    (h ▸ Ξ.snocVar A : Leap.EndStatement.LocalContext ζ b (n + 1) (m + 1)) = (h ▸ Ξ).snocVar (h ▸ A) := by
  subst b
  rfl

private theorem queryTeleCastCancel {ζ : Sigs} {a b n m : Nat} (h : a = b) (Ξ : Leap.EndStatement.LocalContext ζ b n m) :
    (h ▸ (h.symm ▸ Ξ : Leap.EndStatement.LocalContext ζ a n m) : Leap.EndStatement.LocalContext ζ b n m) = Ξ := by
  subst b
  rfl

private theorem queryTeleCastLet {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : Leap.EndStatement.LocalContext ζ a n m) (A v : Expr ζ a n) :
    (h ▸ Ξ.snocLet A v : Leap.EndStatement.LocalContext ζ b (n + 1) m) = (h ▸ Ξ).snocLet (h ▸ A) (h ▸ v) := by
  subst b
  rfl

private theorem queryPeelToDAG {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {bs : List (Model.Term ⊕ (Model.Term × Model.Term))} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ ps.length n m}
    (read : Model.PeelTeleReads P ps nd bs Ξ)
    {raw : List (U32 ⊕ (U32 × U32))}
    (rel : List.Forall₂ (QueryBinderTree (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s)) raw bs) :
    PeelTeleReads (predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj psH ndH false false) raw (params.length_eq.symm ▸ Ξ) := by
  let eq := params.length_eq
  induction read generalizing raw with
  | nil =>
    cases rel
    rw [tele_nil_cast]
    exact .nil
  | snocVar _ ty ih =>
    obtain ⟨raw₀, top, rfl, pre, tree⟩ := queryForall₂Snoc rel
    cases top with
    | inr _ => exact False.elim tree
    | inl t =>
      rw [queryTeleCastVar]
      have converted := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      exact .snocVar (ih pre) converted.1 converted.2
  | snocLet _ ty val ih =>
    obtain ⟨raw₀, top, rfl, pre, tree⟩ := queryForall₂Snoc rel
    cases top with
    | inl _ => exact False.elim tree
    | inr tv =>
      obtain ⟨t, v⟩ := tv
      rw [queryTeleCastLet]
      have d := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree.1
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      have w := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree.2
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      exact .snocLet (ih pre) d.1 d.2 w.1 w.2

private theorem queryTeleWF {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : Leap.EndStatement.LocalContext ζ a n m} (wf : Model.LocalTeleWF E Ξ) : LocalContextWF E (h ▸ Ξ) := by
  subst b
  induction wf with
  | nil => exact .nil
  | snocVar _ ty ih =>
    obtain ⟨u, hu⟩ := ty
    exact .snocVar ih hu
  | snocLet _ ty val ih =>
    obtain ⟨u, hu⟩ := ty
    exact .snocLet ih hu val

private theorem queryPeelResult {nodes : Nat → Option expr_ast.Node}
    {levels : Nat → Option level_ast.Univ} {nameOf : U32 → Option Model.Name} (lam : Bool) :
    ∀ (n : Nat) {root : U32} {t : Model.Term} {bs : List U32} {rest : U32},
      PhysTermTree nodes levels nameOf root t →
      (if lam then peelWrittenLams nodes else peelWrittenPis nodes) n root = some (bs, rest) →
      ∃ modelBs modelRest,
        (if lam then Model.peelLams else Model.peelPis) n t = some (modelBs, modelRest) ∧
        List.Forall₂ (PhysTermTree nodes levels nameOf) bs modelBs ∧
        PhysTermTree nodes levels nameOf rest modelRest
  | 0, root, t, bs, rest, tree, peel => by
    cases lam <;> simp only [Bool.false_eq_true, ↓reduceIte, peelWrittenLams, peelWrittenPis] at peel
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
      exact ⟨List.nil, t, rfl, .nil, tree⟩
  | n + 1, root, t, bs, rest, tree, peel => by
    cases lam <;> cases tree <;>
      rename_i cell <;>
      simp only [Bool.false_eq_true, ↓reduceIte, peelWrittenLams, peelWrittenPis, cell, Option.map_eq_some_iff] at peel <;>
      try contradiction
    all_goals
      rename_i rawDom rawBody modelDom modelBody domTree bodyTree
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have sub := by
        first
        | exact queryPeelResult false n (by assumption) step
        | exact queryPeelResult true n (by assumption) step
      obtain ⟨modelBs, modelRest, modelPeel, denBs, denBody⟩ := sub
      exact ⟨modelDom :: modelBs, modelRest, by simp_all only [Bool.false_eq_true, ↓reduceIte, Model.peelLams, Model.peelPis, Option.map_some],
        .cons domTree denBs, denBody⟩

private theorem queryForall₂SnocLeft {α β : Type} {R : α → β → Prop} {x : α}
    {xs : List α} {ys : List β} (rel : List.Forall₂ R (xs ++ [x]) ys) :
    ∃ (ys₀ : List β) (y : β), ys = ys₀ ++ [y] ∧ List.Forall₂ R xs ys₀ ∧ R x y := by
  obtain ⟨ys₀, y, eq, pre, last⟩ := queryForall₂Snoc rel.flip
  exact ⟨ys₀, y, eq, pre.flip, last⟩

private theorem querySortCast {ζ : Sigs} {a b n : Nat} (h : a = b) (u : Level a) :
    (h ▸ (Expr.sort u : Expr ζ a n) : Expr ζ b n) = .sort (h ▸ u) := by
  subst b
  rfl

private theorem queryReturnedDomainsToModel {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {A : CapturedArenas} (nodesEq : A.nodes = nodesOfWorld (engineWorld en))
    (levelsEq : A.levels = srcLevelsOfWorld (engineWorld en))
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m} {handles : List U32} {ts : List Model.Term}
    (domains : ReturnedDomainsMatch P.E (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) A psH ndH Ξ handles)
    (rel : List.Forall₂ (PhysTermTree (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s)) handles ts) :
    Model.ReturnedDomainsMatch P ps nd (params.length_eq ▸ Ξ) ts := by
  let eq := params.length_eq
  induction domains generalizing ts with
  | nil =>
    cases rel
    rw [tele_nil_cast]
    exact .nil
  | snocVar _ typed same ih =>
    obtain ⟨ts₀, t, rfl, pre, tree⟩ := queryForall₂SnocLeft rel
    rw [queryTeleCastVar]
    rw [TypedRead, nodesEq, levelsEq] at typed
    have read := queryTypedToModel (nd := nd) keys rows envEq hc pred inv params tree typed
    have converted := queryDefeqCast eq same
    rw [querySortCast] at read converted
    exact .snocVar (ih pre) read converted
  | snocLet _ typed same ih =>
    obtain ⟨ts₀, t, rfl, pre, tree⟩ := queryForall₂SnocLeft rel
    rw [queryTeleCastLet]
    rw [TypedRead, nodesEq, levelsEq] at typed
    have read := queryTypedToModel (nd := nd) keys rows envEq hc pred inv params tree typed
    have converted := queryDefeqCast eq same
    rw [querySortCast] at read converted
    exact .snocLet (ih pre) read converted

private theorem queryGuardNoFree {s : scope_backend.Storage} {L : verified_arena.Arena level_ast.Univ}
    {e : U32} {raw : RawTerm} (store : TermStoreOK L s)
    (guard : scope_backend.Storage.has_free_at s e = .ok false)
    (read : RawTermDenotes (termCell s) e raw) : raw.freeBound = 0 := by
  unfold scope_backend.Storage.has_free_at at guard
  simp only [lift, bind_ok] at guard
  obtain ⟨p, readP, noFree⟩ := bind_eq_ok guard
  have cell := store.store.packed.arenaCell_of_packed_uncached readP
  rw [cast_usize_val] at cell
  simp only [scope_backend.PackedNode.has_free, lift, bind_ok] at noFree
  change Result.ok (inlineFree p != 0#u8) = Result.ok false at noFree
  have zero : inlineFree p = 0#u8 := by simpa using Result.ok_injective noFree
  have inline : inlineFree p < scope_backend.FREE_SAT := by rw [zero, free_sat_val]; decide
  rw [← (store.cells e p raw cell read).freeInline inline, zero]
  rfl

private theorem queryPeeledNoFrees {nodes : Nat → Option expr_ast.Node} :
    ∀ (n : Nat) {e body : U32} {bs : List (U32 ⊕ (U32 × U32))},
      peelWrittenBinders nodes n e = some (bs, body) →
      ∀ i, CTermFrees (fun u => nodes u.val) body i → CTermFrees (fun u => nodes u.val) e i
  | 0, e, body, bs, peel, i, free => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    exact free
  | n + 1, e, body, bs, peel, i, free => by
    simp only [peelWrittenBinders] at peel
    split at peel <;> try contradiction
    · rename_i cell
      obtain ⟨⟨tail, root⟩, step, eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact .lamBody cell (queryPeeledNoFrees n step i free)
    · rename_i cell
      obtain ⟨⟨tail, root⟩, step, eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact .letBody cell (queryPeeledNoFrees n step i free)

private theorem querySubstCast {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : Leap.EndStatement.LocalContext ζ a n m) (x : Expr ζ a n) :
    (h ▸ x.subst Ξ.letSubst : Expr ζ b m) = (h ▸ x).subst (h ▸ Ξ).letSubst := by
  subst b
  rfl

private theorem queryAgreementNoNative {P : Model.Pred} {W : Layered.Nbe.World} {gen : GenContextC}
    {decodeName : U32 → Option Model.Name} {es : List Model.Entry}
    (hc : PhysWorldCoupled W gen decodeName (Model.logical es))
    (pred : P.rows = Model.logical es) (closed : ConeRefsClosed (Model.logical es))
    (safe : ∀ n d, W.decl n = some d → d.Safe → keepOfCone (Model.logical es) decodeName n = true) :
    WorldAgreesC { W with authorized := fun _ => False } gen (fun _ => True)
      (predLogicalWorld P .id W gen decodeName (Model.logical es) hc.decodeInj List.nil List.nodup_nil false false) := by
  let W₀ : Layered.Nbe.World := { W with authorized := fun _ => False }
  have coupled : PhysWorldCoupled W₀ gen decodeName (Model.logical es) := by
    obtain ⟨a, b, d, e, f, g, h, i, j, l, m, n, o, p⟩ := hc
    rcases f with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
    exact ⟨a, b, d, e, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩, g, h, i, j, l, m, n, o, p⟩
  apply queryAgreement_unmask (query_worldAgreesC_of_pred pred coupled closed (by
    rintro ⟨n, op, cls, spell, auth⟩
    exact auth.elim)) safe
  intro h keep
  refine ⟨handleOcc h, ?_⟩
  change (if keepOfCone (Model.logical es) decodeName h = true then some (handleOcc h) else none) = some (handleOcc h)
  simp only [keep, ↓reduceIte]

private theorem queryViewNameCell {en : nbe.Engine} (n : U32) (s : Str) :
    nbe.View.name (engineView en) n = .ok s ↔ arenaCell en.env.names n.val = some s := by
  unfold nbe.View.name env.Environment.impl.names
  simp only [engineView, bind_ok, lift, alloc.sync.Arc.deref]
  constructor
  · intro h
    obtain ⟨nm, read, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simpa only [cast_usize_val] using arenaCell_of_index read
  · intro h
    have read := Terms.arena_index_of_cell (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
    change (do
      let a ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record
        en.env.names (UScalar.cast .Usize n)
      Result.ok a) = Result.ok s
    rw [read, bind_ok]

private theorem queryNatFreeEq {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (table : EnvRows en.env rows) :
    natFreeWorld en.t en.env en.known = { engineWorld en with authorized := fun _ => False } := by
  have decl (n : U32) (d : env.Decl) : env.Environment.get en.env n = Result.ok (.Ok d) ↔
      nbe.View.decl (engineView en) n = Result.ok (some d) :=
    (env_get_rows table n d).trans (view_decl_rows table n d).symm
  unfold natFreeWorld engineWorld
  congr 1
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · have eq := Result.ok_injective (((decl n _).mp left.choose_spec).symm.trans right.choose_spec)
      exact congrArg (fun d => some (declInfo d)) (Option.some.inj eq)
    · exact (right ⟨_, (decl n _).mp left.choose_spec⟩).elim
    · exact (left ⟨_, (decl n _).mpr right.choose_spec⟩).elim
    · rfl
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · obtain ⟨sl, readl, opl⟩ := left.choose_spec
      obtain ⟨sr, readr, opr⟩ := right.choose_spec
      have eq := Result.ok_injective (((queryViewNameCell n _).mpr readl).symm.trans readr)
      cases eq
      exact congrArg some (Option.some.inj (Result.ok_injective (opl.symm.trans opr)))
    · obtain ⟨s, read, spell⟩ := left.choose_spec
      exact (right ⟨_, s, (queryViewNameCell n _).mpr read, spell⟩).elim
    · obtain ⟨s, read, spell⟩ := right.choose_spec
      exact (left ⟨_, s, (queryViewNameCell n _).mp read, spell⟩).elim
    · rfl

/-- Expression denotation depends on level cells only at handles representable by the checker. -/
theorem queryExprDenotesLevels {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {src₀ src₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} (hS : ∀ l : U32, src₁ l.val = src₀ l.val)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes src₀ ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes src₁ ps hnodup Ξ φ e t := by
  have levels {l : U32} {u : Level ps.length} (h : UnivDenotes src₀ ps hnodup l u) :
      UnivDenotes src₁ ps hnodup l u := by
    obtain ⟨r, hr, hden⟩ := h
    exact ⟨r, rawUnivDenotes_congr_u32 hS hr, hden⟩
  induction h with
  | bound hlt hc => exact .bound hlt hc
  | free hc hφ => exact .free hc hφ
  | sort hc hu => exact .sort hc (levels hu)
  | const hc hres hco hus hden => exact .const hc hres hco (hus.imp fun _ _ h => levels h) hden
  | app hc _ _ ih1 ih2 => exact .app hc ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam hc ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi hc ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE hc ih1 ih2 ih3
  | natLit hc hlit => exact .natLit hc hlit
  | strLit hc hlit => exact .strLit hc hlit
  | proj hc hres hco hdec hcu hlt hf _ hty hst hgp ih =>
    exact .proj hc hres hco hdec hcu hlt hf ih hty hst hgp

private theorem queryRowWithCells {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {src : Nat → Option level_ast.Univ}
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val)
    {d : DeclInfo} {occ : Occurrence} (row : RowReadsAsC L d occ) :
    RowReadsAsC { L with nodes := nodes, srcLevels := src } d occ := by
  obtain ⟨rc, nd, ty, u, coord, read, proj, typed, den, body, former, ctor, recursor, quot⟩ := row
  refine ⟨rc, nd, ty, u, coord, queryExprDenotesLevels hS (read.mono_nodes hGrow),
    proj.mono_nodes hGrow, typed, den, ?_, ?_, ?_, ?_, quot⟩
  · intro v hints shape safe
    obtain ⟨vt, read, proj, typing, eq⟩ := body v hints shape safe
    exact ⟨vt, queryExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, typing, eq⟩
  · intro np ni ctors rec refl nst all res idx shape
    obtain ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, levels, ul, eq, ev, den⟩ :=
      former np ni ctors rec refl nst all res idx shape
    exact ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, levels, ul, eq,
      rawUnivEval_congr_u32 hS ev, den⟩
  · intro ind np nf shape
    obtain ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, tele⟩ := ctor ind np nf shape
    refine ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, fun hz hc hi dec hdec => ?_⟩
    obtain ⟨eq, hTele⟩ := tele hz hc hi dec hdec
    exact ⟨eq, writtenCtorTele_of_nodes (fun h => by simp only [Layered.Session.nodesV, Layered.Session.index, hN h]) hTele⟩
  · intro np ni nm nmin rules k ind shape
    obtain ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, rule⟩ :=
      recursor np ni nm nmin rules k ind shape
    refine ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, ?_⟩
    intro _ _ r mem
    obtain ⟨c, oc, rhs, fields, resolve, ctorCoord, read, proj, type, eq⟩ := rule r mem
    exact ⟨c, oc, rhs, fields, resolve, ctorCoord,
      queryExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, type, eq⟩

/-- Transport world agreement to an extending node arena and matching level cells at checker handles. -/
theorem queryAgreeWithCells {W : Layered.Nbe.World} {gen : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node} {src : Nat → Option level_ast.Univ}
    (agree : WorldAgreesC W gen K L)
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val) :
    WorldAgreesC W gen K { L with nodes := nodes, srcLevels := src } :=
  { declSound := fun n d occ read eq => queryRowWithCells hN hGrow hS (agree.declSound n d occ read eq)
    resolveSafe := agree.resolveSafe
    resolvesSafeFoot := agree.resolvesSafeFoot
    spellingsAgree := agree.spellingsAgree
    knownMatch := agree.knownMatch
    nodesAgree := fun e nd h => (hN e).trans (agree.nodesAgree e nd h)
    nodesAgreeInv := fun e nd h => agree.nodesAgreeInv e nd ((hN e).symm.trans h)
    ctorCoordKind := agree.ctorCoordKind
    srcLevelsAgree := fun l u h => (hS l).trans (agree.srcLevelsAgree l u h)
    levelsAgree := fun l u h => rawUnivEval_congr_u32 hS (agree.levelsAgree l u h)
    reservedBuiltins := agree.reservedBuiltins
    nativeSound := agree.nativeSound
    propProjMotiveOK := agree.propProjMotiveOK }

private theorem queryHeadAt {P : Model.Pred} {W : Layered.Nbe.World} {gen : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W gen decodeName C) {sp : Model.Name}
    (fixed : sp ∈ fixedSpellings) (fixedModel : sp ∈ Model.fixedNames)
    {h : U32} {d : DeclInfo} (resolve : gen.resolve sp = some h)
    (decl : W.decl h = some d) (safe : d.Safe) {x : Expr P.ζ 0 0}
    (head : P.ρ.head sp List.nil = some x) :
    DenotesHead (predLogicalWorld P .id W gen decodeName C hc.decodeInj List.nil List.nodup_nil false false) h 0 x := by
  obtain ⟨r, mem, named⟩ := hc.spellingsInCone sp fixed fixedModel h d resolve decl safe
  have dec : decodeName h = some r.name := named ▸ hc.spellingsDecode sp fixed h resolve
  have keep := keepOfCone_eq_true_iff.mpr ⟨r, mem, dec⟩
  have hLit := (predBindingTable_litC_eq (P := P) (ν := .id) hc fixed fixedModel resolve decl safe List.nil).trans head
  let B := predBindingTable P .id gen decodeName C hc.decodeInj
  have hr : B.resolve h = some (handleOcc h) := by simp [B, predBindingTable, keep]
  have hs : B.support sp = some (handleOcc h) := by simp [B, predBindingTable, resolve, keep]
  change litC P.E B sp List.nil = some x at hLit
  unfold litC at hLit
  rw [hs] at hLit
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hLit
  obtain ⟨rc, coord, reading⟩ := hLit
  exact ⟨handleOcc h, rc, hr, coord, reading⟩

private theorem queryPeano {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (natMem : `Nat ∈ P.rows.map (·.name)) :
    let L := predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj List.nil List.nodup_nil false false
    ∃ Pe : Peano P.E, (∀ j, litN P.E L.B j = some (Pe.lit j)) ∧
      (∀ h, en.known.nat = some h → DenotesHead L h 0 Pe.nat) ∧
      (∀ h, en.known.nat_zero = some h → DenotesHead L h 0 Pe.zero) ∧
      (∀ h, en.known.nat_succ = some h → DenotesHead L h 0 Pe.succ) := by
  obtain ⟨N, Z, S, nat, zero, succ, zeroTy, succTy⟩ := P.denotes.reserved.nat natMem
  obtain ⟨hNat, dNat, rNat, dN, safeN, _⟩ := querySafeSpelling keys rows envEq (by decide : `Nat ∈ fixedSpellings)
    (pred ▸ natMem)
  obtain ⟨hZero, dZero, rZero, dZ, safeZ, _⟩ := querySafeSpelling keys rows envEq
    (by decide : `Nat.zero ∈ fixedSpellings) (pred ▸ queryHeadMem zero)
  obtain ⟨hSucc, dSucc, rSucc, dS, safeS, _⟩ := querySafeSpelling keys rows envEq
    (by decide : `Nat.succ ∈ fixedSpellings) (pred ▸ queryHeadMem succ)
  let Pe : Peano P.E := ⟨N, Z, S, peano_of_typing P.wf zeroTy succTy⟩
  refine ⟨Pe, ?_, ?_, ?_, ?_⟩
  · intro j
    have eq : Nat.rec Z (fun _ acc => .app S acc) j = Pe.lit j := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg (Expr.app S) ih
    have read := predBindingTable_litN_eq (P := P) (ν := .id) hc rZero dZ safeZ rSucc dS safeS zero succ j
    exact read.trans (congrArg some eq)
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat.trans rNat))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rNat dN safeN nat
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat_zero.trans rZero))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rZero dZ safeZ zero
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat_succ.trans rSucc))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rSucc dS safeS succ

private theorem queryBooleanSlots {ev : env.Environment} {kn : nbe.Known} {b ff tt : U32}
    (map : DeclsMapAgree ev) (run : native.boolean ev kn = .ok (some (b, ff, tt))) :
    kn.bool_false = some ff ∧ kn.bool_true = some tt ∧
      ∃ (d : env.Decl) (np nf : Usize), env.Environment.get ev tt = .ok (.Ok d) ∧
        d.kind = .Constructor b np nf := by
  unfold native.boolean at run
  cases hF : kn.bool_false with
  | none => rw [hF] at run; cases Result.ok_injective run
  | some f =>
    cases hT : kn.bool_true with
    | none => rw [hF, hT] at run; cases Result.ok_injective run
    | some t =>
      rw [hF, hT] at run
      peel run as ⟨ds, dsRead⟩
      peel run as ⟨ot, lookupT⟩
      cases ot with
      | none => cases Result.ok_injective run
      | some d =>
        simp only [alloc.sync.Arc.deref] at run
        split at run
        · rename_i parent np nf kind
          peel run as ⟨ds', dsRead'⟩
          peel run as ⟨of_, lookupF⟩
          cases of_ with
          | none => cases Result.ok_injective run
          | some fDecl =>
            simp only at run
            split at run
            · rename_i other np' nf' kind'
              by_cases eq : (parent != other) = true
              · rw [ite_eq_left eq] at run; cases Result.ok_injective run
              · rw [ite_eq_right eq] at run
                obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj (Result.ok_injective run)
                refine ⟨rfl, rfl, d, np, nf, (map _ _).mp ?_, kind⟩
                rw [dsRead, bind_ok]
                exact lookupT
            · cases Result.ok_injective run
        · cases Result.ok_injective run

private theorem queryBoolOfCtor {k : Model.K} {P : Model.Pred} (inv : Model.Inv k)
    (pred : P.rows = Model.logical k.entries) {nm : Model.Name}
    (ctor : nm = `Bool.true ∨ nm = `Bool.false) (mem : nm ∈ P.rows.map (·.name)) :
    `Bool ∈ P.rows.map (·.name) := by
  have closed := Model.rowRefsClosed_of_pred P pred inv.rows
  obtain ⟨r, mem, named⟩ := List.mem_map.mp mem
  have inCone : r ∈ Model.logical k.entries := pred ▸ mem
  obtain ⟨before, schema⟩ := queryRowReserved inv inCone
  have shape : r.kind = .ctor `Bool 0 0 := by
    rcases ctor with rfl | rfl <;> simp [Model.ReservedOK, named] at schema
    all_goals exact schema.2.2.2.1
  obtain ⟨parent, parentMem, nameEq⟩ := closed r inCone `Bool (by simp [Model.Row.refs, shape, Model.Kind.refs])
  exact List.mem_map.mpr ⟨parent, pred.symm ▸ parentMem, nameEq⟩

private theorem queryBoolCtor {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {rowsKeys : NameKeysOK s.env} (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s rowsKeys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) {sp : Model.Name}
    (which : sp = `Bool.true ∨ sp = `Bool.false) {h : U32} {d : DeclInfo}
    (resolved : (queryGen s rowsKeys).resolve sp = some h) (read : (engineWorld en).decl h = some d) (safe : d.Safe) :
    `Bool ∈ P.rows.map (·.name) ∧
      ∃ parent np nf, d.kind = .Constructor parent np nf ∧ queryDecodeName s parent = some `Bool := by
  have fixed : sp ∈ fixedSpellings := by rcases which with rfl | rfl <;> decide
  obtain ⟨r, mem, dec⟩ := querySafeRowInCone rows envEq read safe
  have head : r.name = sp := Option.some.inj (dec.symm.trans (hc.spellingsDecode sp fixed h resolved))
  have spMem : sp ∈ P.rows.map (·.name) := List.mem_map.mpr ⟨r, pred.symm ▸ mem, head⟩
  have boolMem := queryBoolOfCtor inv pred which spMem
  obtain ⟨before, schema⟩ := queryRowReserved inv mem
  have shape : r.kind = .ctor `Bool 0 0 := by
    rcases which with rfl | rfl <;> simp [Model.ReservedOK, head] at schema
    all_goals exact schema.2.2.2.1
  obtain ⟨d', read', phys⟩ := hc.coneRow h r mem dec
  rw [read] at read'
  cases read'
  obtain ⟨parent, np, nf, kind, parentDec, _, _⟩ := phys.kindCtorRev `Bool 0 0 shape
  exact ⟨boolMem, parent, np, nf, kind, parentDec⟩

private theorem queryBools {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g)
    (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) :
    let L := predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj List.nil List.nodup_nil false false
    let Wm := restrictWorld (engineWorld en) (keepOfCone (Model.logical k.entries) (queryDecodeName s))
    ∃ Bl : Option (Bools P.E),
      (∀ h, Wm.ReservedSafe en.known.bool_true h →
        ∃ B, Bl = some B ∧ DenotesHead L h 0 B.tt) ∧
      (∀ h, Wm.ReservedSafe en.known.bool_false h →
        ∃ B, Bl = some B ∧ DenotesHead L h 0 B.ff) ∧
      (∀ b ff tt, native.boolean en.env en.known = .ok (some (b, ff, tt)) →
        ∃ B, Bl = some B ∧ DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  have witness {b ff tt : U32} (run : native.boolean en.env en.known = .ok (some (b, ff, tt))) :
      `Bool ∈ P.rows.map (·.name) ∧ queryDecodeName s b = some `Bool ∧
        en.known.bool_false = some ff ∧ en.known.bool_true = some tt := by
    obtain ⟨eqF, eqT, d, np, nf, get, kind⟩ := queryBooleanSlots (declsMapAgree_of_envRows table) run
    have read : (engineWorld en).decl tt = some (declInfo d) := by
      rw [engineWorld_decl_rows table, (env_get_rows table _ _).mp get]
      rfl
    obtain ⟨mem, parent, np', nf', shape, dec⟩ := queryBoolCtor rows envEq hc pred inv (.inl rfl)
      (hc.knownMatch.bool_true.symm.trans eqT) read (hc.knownReservedSafe.2.2.2.1 tt _ eqT read)
    change d.kind = .Constructor parent np' nf' at shape
    rw [kind] at shape
    cases shape
    exact ⟨mem, dec, eqF, eqT⟩
  by_cases mem : `Bool ∈ P.rows.map (·.name)
  · obtain ⟨B, T, F, hb, ht, hf, _, _⟩ := P.denotes.reserved.bool mem
    let bools : Bools P.E := ⟨B, F, T⟩
    obtain ⟨b, db, rb, readB, safeB, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool ∈ fixedSpellings) (pred ▸ mem)
    obtain ⟨tt, dtt, rt, readT, safeT, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool.true ∈ fixedSpellings) (pred ▸ queryHeadMem ht)
    obtain ⟨ff, dff, rf, readF, safeF, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool.false ∈ fixedSpellings) (pred ▸ queryHeadMem hf)
    have ttDen := queryHeadAt hc (by decide) (by decide) rt readT safeT ht
    have ffDen := queryHeadAt hc (by decide) (by decide) rf readF safeF hf
    have bDen := queryHeadAt hc (by decide) (by decide) rb readB safeB hb
    have trueAt {h : U32} (hk : en.known.bool_true = some h) : h = tt :=
      Option.some.inj (hk.symm.trans (hc.knownMatch.bool_true.trans rt))
    have falseAt {h : U32} (hk : en.known.bool_false = some h) : h = ff :=
      Option.some.inj (hk.symm.trans (hc.knownMatch.bool_false.trans rf))
    refine ⟨some bools, ?_, ?_, ?_⟩
    · intro h safe
      have eq := trueAt safe.1
      subst h
      exact ⟨bools, rfl, ttDen⟩
    · intro h safe
      have eq := falseAt safe.1
      subst h
      exact ⟨bools, rfl, ffDen⟩
    · intro b' ff' tt' run
      obtain ⟨_, decode, ht', hf'⟩ := witness run
      have eq := hc.decodeInj b' b `Bool decode (hc.spellingsDecode _ (by decide) _ rb)
      subst b'
      rw [falseAt ht', trueAt hf']
      exact ⟨bools, rfl, bDen, ffDen, ttDen⟩
  · refine ⟨none, ?_, ?_, ?_⟩
    · rintro h ⟨resolved, d, read, safe⟩
      exact (mem (queryBoolCtor rows envEq hc pred inv (.inl rfl)
        (hc.knownMatch.bool_true.symm.trans resolved) (restrict_decl_some read).2 safe).1).elim
    · rintro h ⟨resolved, d, read, safe⟩
      exact (mem (queryBoolCtor rows envEq hc pred inv (.inr rfl)
        (hc.knownMatch.bool_false.symm.trans resolved) (restrict_decl_some read).2 safe).1).elim
    · intro _ _ _ run
      exact (mem (witness run).1).elim

private theorem queryConeNative {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g) (envEq : en.env = s.env)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (known : nbe.Known.new en.env en.context = .ok en.known)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (spell : ∀ n op, (engineWorld en).natOp n = some op →
      NativeMatch en.t en.env en.context n → opOfSpelling en.env n op) :
    ConeNativeVerified P .id (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) hc := by
  let W := engineWorld en
  let world := natFreeWorld en.t en.env en.known
  let gen := queryGen s keys
  let C := Model.logical k.entries
  let L := predLogicalWorld P .id W gen (queryDecodeName s) C hc.decodeInj List.nil List.nodup_nil false false
  let N := { L with srcLevels := arenaCell en.t.u.levels }
  have keepSafe : ∀ n d, W.decl n = some d → d.Safe → keepOfCone C (queryDecodeName s) n = true :=
    fun _ _ h safe => keepOfCone_eq_true_iff.mpr (querySafeRowInCone rows envEq h safe)
  have noNative := queryAgreementNoNative hc pred (Model.rowRefsClosed_of_pred P pred inv.rows) keepSafe
  rw [← queryNatFreeEq envOK.table] at noNative
  have agrees : WorldAgreesC world gen (fun _ => True) (withTerms N en.t) :=
    queryAgreeWithCells (L := L) (nodes := termCell en.t.scope) (src := arenaCell en.t.u.levels) noNative
      (fun e => (nodesOfWorld_u32 W e).symm)
      (fun i nd read => by
        change nodesOfWorld W i = some nd at read
        unfold nodesOfWorld at read
        split at read
        · rename_i hi
          change termCell en.t.scope (⟨BitVec.ofNat 32 i⟩ : U32).val = some nd at read
          have bound : i < 4294967296 := hi
          rwa [show (⟨BitVec.ofNat 32 i⟩ : U32).val = i from by
            simp [UScalar.val, Nat.mod_eq_of_lt bound]] at read
        · contradiction)
      (fun u => (srcLevelsOfWorld_u32 W u).symm)
  have liveKnown : nbe.Known.new en.env synthetic.Context.LIVE = .ok en.known := by rw [ctx] at known; exact known
  have kres : KnownResolutions en.env en.context en.known := by
    rw [ctx]
    exact knownResolutions_of_live_known (inp := { s with env := en.env }) liveKnown
  have vf : VerifyPhysOK en.t en.env en.context en.known :=
    ⟨store, levels, inst, ⟨g.rows, envOK⟩, envEq ▸ keys.tables.2.1.base, kres, declsMapAgree_of_envRows envOK.table⟩
  rintro ⟨witness, op, cls, opRead, auth⟩
  obtain ⟨z, resolve⟩ := auth.2.natZero
  have zKnown : en.known.nat_zero = some z :=
    Result.ok_injective ((kres 1 (toStr "Nat.zero") en.known.nat_zero rfl rfl).symm.trans resolve)
  have natSafe := auth.2.natReservedOK envOK kres.knownOK
  obtain ⟨_, d, read, safe⟩ := natSafe.1 z zKnown
  have zeroMem := hc.spellingsInCone `Nat.zero (by decide) (by decide) z d (hc.knownMatch.nat_zero.symm.trans zKnown) read safe
  obtain ⟨r, hr, hname⟩ := zeroMem
  have natMem := queryNatOfZero inv pred (List.mem_map.mpr ⟨r, pred.symm ▸ hr, hname⟩)
  obtain ⟨Pe, literals, natHead, zeroHead, succHead⟩ := queryPeano keys rows envEq hc pred natMem
  obtain ⟨Bl, trueHead, falseHead, boolHeads⟩ := queryBools keys rows envEq hc pred inv
  refine ⟨Pe, Bl, literals, ?_, ?_, ?_⟩
  · intro j safe
    obtain ⟨B, eq, o, coord, res, rc, den⟩ := trueHead j safe
    exact ⟨B, o, coord, eq, res, rc, den⟩
  · intro j safe
    obtain ⟨B, eq, o, coord, res, rc, den⟩ := falseHead j safe
    exact ⟨B, o, coord, eq, res, rc, den⟩
  · intro n op occ rc cls opRead auth res co
    obtain ⟨d, read, arity, safe⟩ := auth.2.queryRow
    have hrow : g.rows n = some d := Result.ok_injective ((envOK.table.map n).symm.trans read)
    have readW : W.decl n = some (declInfo d) := by
      rw [engineWorld_decl_rows envOK.table, hrow]
      rfl
    have readN : world.decl n = some (declInfo d) := by
      dsimp only [world]
      rw [queryNatFreeEq envOK.table]
      exact readW
    obtain ⟨coord, nd, ty, u, coordRead, rd, proj, typed, head, rest⟩ := agrees.declSound n _ occ readN res
    have eq : rc = coord := Option.some.inj (co.symm.trans coordRead)
    subst rc
    obtain ⟨hOp, hden, htype⟩ := head (ℓ := 0) List.nil (by simp [declInfo, arity])
    have atHead : DenotesHead N n 0 hOp := ⟨occ, coord, res, co, hden⟩
    have hsubW : Layered.Check.WorldSubClosed
        (Layered.Check.maskWorld world (fun _ => false)) world (fun _ => false) := by
      rw [Layered.Check.maskWorld_false]
      have hEng := Layered.Check.worldSubClosed_engine envOK
      have hEq : world = { engineWorld en with authorized := fun _ => False } :=
        queryNatFreeEq envOK.table
      exact {
        node_eq := rfl
        srcLevel_eq := rfl
        level_eq := rfl
        known_eq := rfl
        natOp_eq := rfl
        authorized_clean := fun _ _ => Iff.rfl
        decl_clean := fun _ _ => rfl
        decl_new := fun _ h => by cases h
        row_closed := fun _ _ _ _ _ => rfl
        decl_ty_clean := fun m dm hdm => by
          rw [hEq] at hdm ⊢
          exact hEng.decl_ty_clean m dm hdm
        decl_def_clean := fun m dm val hints hdm hsf hkd => by
          rw [hEq] at hdm ⊢
          exact hEng.decl_def_clean m dm val hints hdm hsf hkd
        decl_rec_clean := fun m dm np ni nm nmin rules k ind rl hdm hkd hmem => by
          rw [hEq] at hdm ⊢
          exact hEng.decl_rec_clean m dm np ni nm nmin rules k ind rl hdm hkd hmem }
    refine ⟨hOp, hden, nativeMatch_verifiedClosed (S_drop := fun _ => false) (L := N) (P := Pe) (Bl := Bl)
      auth.2 vf known (fun sp hsp m₁ m₂ hden hres => by
        rw [envEq] at hden
        exact hc.decodeInj m₁ m₂ sp (queryDecodeName_of hden)
          (hc.spellingsDecode sp (Layered.Session.strLit_fixed sp hsp) m₂ hres))
      rfl rfl rfl hsubW (Layered.Check.knownClean_none _) rfl
      (by rw [Layered.Check.maskWorld_false]; exact agrees)
      (spell n op opRead auth.2)
      (by rw [Layered.Check.maskWorld_false]; exact .ofKey trivial) ?_ atHead ?_ ?_⟩
    · intro d' read'
      rw [Layered.Check.maskWorld_false, readN] at read'
      cases read'
      exact safe
    · intro na ze su hn hz hs
      rw [Layered.Check.maskWorld_false]
      exact ⟨.ofKey trivial, .ofKey trivial, .ofKey trivial, natHead na hn, zeroHead ze hz, succHead su hs, literals⟩
    · intro b ff tt run
      obtain ⟨B, eq, hb, hf, ht⟩ := boolHeads b ff tt run
      rw [Layered.Check.maskWorld_false]
      exact ⟨B, eq, .ofKey trivial, .ofKey trivial, .ofKey trivial, hb, hf, ht⟩

private theorem queryStringOfStr {bytes : Str} {text : String}
    (utf : strToUTF8? bytes = some text) : StdModel.stringOfStr bytes = .ok text := by
  unfold strToUTF8? at utf
  have ba : ByteArray.mk (bytes.val.map fun b => UInt8.ofNat b.val).toArray =
      ByteArray.mk (bytes.val.toArray.map fun b => b.val.toUInt8) := by
    congr 1
    simp [Nat.toUInt8]
  simp only [StdModel.stringOfStr, ba, utf]

private theorem querySpellingTwoStrings {ev : env.Environment} {n : U32} {label : String}
    (denotes : NameKeyDenotes (arenaCell ev.name_keys) n (.str (.str .anonymous "Nat") label))
    :
    native.spelling ev n = .ok ("Nat." ++ label) := by
  cases denotes with
  | str outer bytes outerPrefix =>
    rename_i middle piece
    cases outerPrefix with
    | str inner natBytes root =>
      rename_i rootId natPart
      cases root with
      | root rootCell =>
        have readOuter := Terms.arena_index_of_cell (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
        have readInner := Terms.arena_index_of_cell (i := UScalar.cast .Usize middle) (by rwa [cast_usize_val])
        have readRoot := Terms.arena_index_of_cell (i := UScalar.cast .Usize rootId) (by rwa [cast_usize_val])
        have fp : alloc.string.String.Insts.CoreConvertFromShared0Str.from piece = .ok label :=
          queryStringOfStr bytes
        have fn : alloc.string.String.Insts.CoreConvertFromShared0Str.from natPart = .ok "Nat" :=
          queryStringOfStr natBytes
        have max2 : 2 ≤ Usize.max := by
          have := Layered.Terms.u32_max_le_usize_max
          rw [U32.max_eq] at this
          omega
        let parts1 : alloc.vec.Vec (Bool × String) := .from [(false, label)] (by simp; omega)
        let parts2 : alloc.vec.Vec (Bool × String) := .from [(false, label), (false, "Nat")] (by simpa using max2)
        have push1 : alloc.vec.Vec.push (alloc.vec.Vec.new (Bool × String)) (false, label) = .ok parts1 := by
          unfold alloc.vec.Vec.push
          simp [alloc.vec.Vec.new, parts1, U32.max_eq]
        have push2 : alloc.vec.Vec.push parts1 (false, "Nat") = .ok parts2 := by
          unfold alloc.vec.Vec.push
          simp [parts1, parts2, U32.max_eq, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
        have readKeys : native.spelling_loop0 n ev.name_keys (alloc.vec.Vec.new (Bool × String)) = .ok (rootId, parts2) := by
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize n) = _ at readOuter
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize middle) = _ at readInner
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize rootId) = _ at readRoot
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readOuter, alloc.sync.Arc.as_ref, fp, push1]
          change native.spelling_loop0 middle ev.name_keys parts1 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readInner, alloc.sync.Arc.as_ref, fn, push2]
          change native.spelling_loop0 rootId ev.name_keys parts2 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readRoot]
        unfold native.spelling env.Environment.impl.name_keys
        simp only [bind_ok, readKeys, Aeneas.Std.uncurry_apply_pair]
        have len : alloc.vec.Vec.len parts2 = 2#usize := by
          apply UScalar.eq_of_val_eq
          rfl
        have one : Usize.wrapping_sub 2#usize 1#usize = 1#usize := by
          apply UScalar.eq_of_val_eq
          exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have zero : Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
          apply UScalar.eq_of_val_eq
          exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have gt2 : (2#usize : Usize) > 0#usize := by scalar_tac
        have gt1 : (1#usize : Usize) > 0#usize := by scalar_tac
        have ngt0 : ¬ (0#usize : Usize) > 0#usize := by scalar_tac
        have read1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 1#usize =
            .ok (false, "Nat") := by rfl
        have read0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 0#usize =
            .ok (false, label) := by rfl
        have noPrivate : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq "Nat" (toStr "_private") = .ok false := by
          unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq alloc.string.String.Insts.CoreCmpPartialEqStr.eq
          rw [strOfString_stringOfStr (queryStringOfStr natBytes), bind_ok]
          have named : natPart = toStr "Nat" :=
            strOfString_eq_toStr (strOfString_stringOfStr (queryStringOfStr natBytes))
              (lit_fits "Nat" (by decide)) |>.2 rfl
          rw [named]
          have different : toStr "Nat" ≠ toStr "_private" := by
            intro eq
            have bytes := congrArg bv eq
            simp only [bv, toStr_ascii (s := "Nat") (lit_fits _ (by decide)) (by simp),
              toStr_ascii (s := "_private") (lit_fits _ (by decide)) (by simp)] at bytes
            cases bytes
          simp [different]
        simp only [len, gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          Bool.false_eq_true, noPrivate, alloc.string.String.new]
        rw [native.spelling_loop2]
        simp only [gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (queryStringOfStr natBytes),
          alloc.string.String.push_str, queryStringOfStr natBytes, gt1, alloc.string.String.push]
        change native.spelling_loop2 parts2 1#usize "Nat." = _
        rw [native.spelling_loop2]
        simp only [gt1, ↓reduceIte, lift, bind_ok, zero, read0, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (queryStringOfStr bytes),
          alloc.string.String.push_str, queryStringOfStr bytes, ngt0]
        rw [native.spelling_loop2]
        simp

private def queryOpSuffix : native.Op → String
  | .Add => "add"
  | .Sub => "sub"
  | .Mul => "mul"
  | .Pow => "pow"
  | .Div => "div"
  | .Mod => "mod"
  | .Gcd => "gcd"
  | .Beq => "beq"
  | .Ble => "ble"
  | .Land => "land"
  | .Lor => "lor"
  | .Xor => "xor"
  | .ShiftLeft => "shiftLeft"
  | .ShiftRight => "shiftRight"

private theorem queryOpPrefix {s : Slice U8}
    (run : core.slice.Slice.starts_with core.cmp.PartialEqU8 s
      (Array.to_slice (Array.make 4#usize ([78#u8, 97#u8, 116#u8, 46#u8]))) = .ok true) :
    s.val.take 4 = [78#u8, 97#u8, 116#u8, 46#u8] := by
  simp only [core.slice.Slice.starts_with, to_slice_make_val, List.length_cons, List.length_nil] at run
  generalize hs : s.val = data at run ⊢
  match data with
  | a :: b :: c :: d :: rest =>
    simp [List.allM, pure] at run
    aesop
  | [] | [_] | [_, _] | [_, _, _] => simp at run

private theorem queryOpPrinted (op : native.Op) : (toStr ("Nat." ++ queryOpSuffix op)).val =
    [78#u8, 97#u8, 116#u8, 46#u8] ++ (toStr (queryOpSuffix op)).val := by
  have short : (queryOpSuffix op).length ≤ 990 := by cases op <;> decide
  have full : ("Nat." ++ queryOpSuffix op).length ≤ 1000 := by
    rw [String.length_append]
    change 4 + (queryOpSuffix op).length ≤ 1000
    omega
  rw [toStr_eq _ (lit_fits _ full), toStr_eq _ (lit_fits _ (by omega))]
  simp only [toStrOfLe, Slice.from_val, String.toByteArray_append, byteArray_toList,
    ByteArray.toList_data_append, List.map_append]
  rfl

private theorem queryOpRecognize {text : Str} {op : native.Op} (call : native.Op.of text = .ok (some op)) :
    text = toStr ("Nat." ++ queryOpSuffix op) := by
  unfold native.Op.of at call
  peel call as ⟨bytes, getBytes⟩
  peel call as ⟨started, starts⟩
  by_cases pre : started = true
  · rw [ite_eq_left pre] at call
    peel call as ⟨i, len⟩
    peel call as ⟨tail, slice⟩
    have take := queryOpPrefix (pre ▸ starts)
    have bytesEq : bytes = text := by
      simpa only [core.str.Str.as_bytes] using (Result.ok_injective getBytes).symm
    have dropBytes : tail.val = text.val.drop 4 := by
      have iEq : i = 4#usize := by
        have litLen : core.str.Str.len (toStr "Nat.") = .ok 4#usize := by
          apply congrArg Result.ok
          apply UScalar.eq_of_val_eq
          have bytes := toStr_ascii (s := "Nat.") (lit_fits _ (by decide)) (by simp)
          simpa [Slice.len] using congrArg List.length bytes
        exact Result.ok_injective (len.symm.trans litLen)
      subst i
      change (do
        let res ← StdModel.strGet { start := 4#usize, «end» := text.len } text
        match res with | none => Result.fail .panic | some sub => Result.ok sub) = Result.ok tail at slice
      unfold StdModel.strGet at slice
      split at slice <;> simp only [bind_ok] at slice
      · cases Result.ok_injective slice
        simp [Slice.len, Slice.from_val]
      · simp at slice
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at call
    have finish {found : native.Op} (ret : Result.ok (some found) = Result.ok (some op))
        (eq : tail = toStr (queryOpSuffix found)) : text = toStr ("Nat." ++ queryOpSuffix op) := by
      cases Option.some.inj (Result.ok_injective ret)
      apply Slice.ext
      have orig := List.take_append_drop 4 text.val
      rw [← bytesEq] at orig dropBytes
      rw [take, ← dropBytes, eq] at orig
      exact (congrArg Slice.val bytesEq).symm.trans (orig.symm.trans (queryOpPrinted _).symm)
    by_cases same : tail = toStr "add"
    · exact finish (found := .Add) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "sub"
    · exact finish (found := .Sub) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mul"
    · exact finish (found := .Mul) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "pow"
    · exact finish (found := .Pow) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "div"
    · exact finish (found := .Div) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mod"
    · exact finish (found := .Mod) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "gcd"
    · exact finish (found := .Gcd) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "beq"
    · exact finish (found := .Beq) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "ble"
    · exact finish (found := .Ble) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "land"
    · exact finish (found := .Land) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "lor"
    · exact finish (found := .Lor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "xor"
    · exact finish (found := .Xor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftLeft"
    · exact finish (found := .ShiftLeft) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftRight"
    · exact finish (found := .ShiftRight) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call
  · rw [ite_eq_right pre] at call
    cases Result.ok_injective call

private theorem engineWorld_natOp_to_opOfSpelling {en : nbe.Engine} (keys : NameKeysOK en.env)
    {n : U32} {op : native.Op} (read : (engineWorld en).natOp n = some op) :
    opOfSpelling en.env n op := by
  classical
  simp only [engineWorld] at read
  split at read
  · rename_i h
    cases Option.some.inj read
    obtain ⟨text, readName, readOp⟩ := h.choose_spec
    have nameAt : arenaCell en.env.names n.val = some text := by
      simp only [nbe.View.name, engineView, env.Environment.impl.names, bind_ok, lift] at readName
      peel readName as ⟨entry, getEntry⟩
      change Result.ok entry = Result.ok text at readName
      cases Result.ok_injective readName
      have cell := arenaCell_of_index (α := alloc.sync.Arc Str) getEntry
      rwa [cast_usize_val] at cell
    have txt := queryOpRecognize readOp
    have plain : PlainName (.str (.str .anonymous "Nat") (queryOpSuffix h.choose)) := by
      generalize h.choose = op
      apply (plainName_of ?_).1
      cases op <;> rfl
    have bytes : bv text = joinBytes (.str (.str .anonymous "Nat") (queryOpSuffix h.choose)) := by
      rw [txt]
      generalize h.choose = op
      cases op <;> simp only [queryOpSuffix, bv] <;>
        rw [toStr_ascii (lit_fits _ (by decide)) (by simp)] <;> rfl
    have den := display_denotes keys.tables plain (by simp) nameAt bytes
    exact ⟨_, querySpellingTwoStrings den, txt ▸ readOp⟩
  · cases read

/-- Reserved safety at the world read off a pass's terms. -/
theorem _root_.Layered.Check.QueryState.nat {rows : U32 → Option env.Decl} {ev : env.Environment} {kn : nbe.Known}
    {t : term.Terms} {s : nbe.Store} (st : QueryState rows ev kn t s)
    (hK : nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn) :
    ∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
      Layered.Nbe.Physical.NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn) := by
  intro m auth
  exact auth.2.natReservedOK st.env (knownOK_live hK)

private theorem queryPassNative {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {kn : nbe.Known}
    (keys : NameKeysOK s.env) (rows : QuerySafeRows s k g)
    (envEq : en.env = s.env) {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (ctx : en.context = liveContext mask) (knownEq : en.known = kn)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (coupled : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) :
    ConeNativeVerified P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled := by
  have known : nbe.Known.new en.env en.context = .ok en.known := by
    rw [envEq, ctx, knownEq]
    exact hkn
  have nameKeys : NameKeysOK en.env := envEq.symm ▸ keys
  exact queryConeNative keys rows envEq ctx known store levels inst envOK coupled pred inv
    (fun _ _ read _ => engineWorld_natOp_to_opOfSpelling nameKeys read)

/-- Zero-binder `whnf` model soundness from `Check.whnf_zero_of_reduce` semantics. -/
theorem query_answer_whnf_zero_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hn : n.val = 0)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => CTermNames (engineWorld ck'.en).node e c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∀ (e₀ T : Expr L.ζ L.ps.length 0),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ →
          ExprProjTeleOK L.E L.B L.nodes e e₀ → (L.E[.nil] ⊢ e₀ : T) →
          ∃ w' : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE w' ∧
            ExprProjTeleOK L.E L.B L.nodes ansE w' ∧ (L.E[.nil] ⊢ w' : T) ∧ (L.E[.nil] ⊢ e₀ ≡ w' : T) ∧
            ∀ w₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE w₂ →
              L.E[.nil] ⊢ w' ≡ w₂ : T)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  rw [hn]
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  simp only [Model.Query.params, Model.Query.n, Model.Query.arg1, Model.peelBinders]
  intro bs body peel m Ξ readTele wf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
  cases Ξ
  intro x T read ty
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  have den := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned tree
    (Ξ := .nil) (x := eq.symm ▸ x) (by rwa [tele_nil_cast, expr_cast_cancel eq])
  have tyH := queryTypingCast eq.symm ty
  rw [tele_nil_cast, querySubstNil] at tyH
  obtain ⟨w, dw, pw, wt, converts, unique⟩ := sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl
    (eq.symm ▸ x) (eq.symm ▸ T) den.1 den.2 tyH
  dsimp only [L, predLogicalWorld] at w wt converts unique
  have treeW := queryTermTree (en := ck'.en) rfl hdenAns
  have wt' : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) ansE w (eq.symm ▸ T) := by
    refine ⟨dw, ?_, fun y readY => ?_⟩
    · simpa only [querySubstNil, LocalContext.toCtx] using wt
    · simpa only [querySubstNil, LocalContext.toCtx] using unique y readY
  have readW := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned treeW wt'
  rw [tele_nil_cast, expr_cast_cancel eq T] at readW
  have c0 : P.E[(.nil : Ctx P.ζ params.val.length 0 0)] ⊢
      (eq.symm ▸ x : Expr P.ζ params.val.length 0).subst LocalContext.nil.letSubst ≡
      w.subst LocalContext.nil.letSubst : (eq.symm ▸ T) := by
    simpa only [querySubstNil] using converts
  have convert := queryDefeqCast eq (Ξ := .nil) c0
  rw [tele_nil_cast, expr_cast_cancel eq x, expr_cast_cancel eq T] at convert
  exact ⟨List.nil, ansTm, eq ▸ w, rfl, .nil, readW, convert⟩

/-- Positive-binder `whnf` model soundness from `Check.whnf_pos_of_reduce` semantics. -/
theorem query_answer_whnf_pos_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e r ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) ∨
          ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
          peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
        ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
        ∀ (e₁ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
          ExprProjTeleOK L.E L.B L.nodes body₁ e₁ → (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
          ∃ (lamDoms : List U32) (resBody : U32) (w' : Expr L.ζ L.ps.length n.val),
            peelWrittenLams L.nodes n.val ansE = some (lamDoms, resBody) ∧
            (∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
              ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ lamDoms) ∧
            TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody w' T ∧
            ExprProjTeleOK L.E L.B L.nodes resBody w' ∧
            (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ w'.subst Ξ.letSubst : T))
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  intro bs body peel m Ξ readTele wf x T read ty
  dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peel Ξ x T read ty ⊢
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  obtain ⟨rawBs, rawBody, rawPeel, binderTrees, bodyTree⟩ := queryPeelBinders n.val tree peel
  let ΞH : Leap.EndStatement.LocalContext P.ζ params.val.length n.val m := eq.symm ▸ Ξ
  have tele : PeelTeleReads L rawBs ΞH :=
    queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
  have wfH : LocalContextWF P.E ΞH := queryTeleWF eq.symm wf
  have eH := queryReadWithProj (ndH := ndH) (nd := hnd) keys rows envEq coupled pred hinv aligned bodyTree
    (Ξ := ΞH) (x := eq.symm ▸ x) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
  obtain ⟨ds, w, wH, peelW, domains, typed, proj, conv⟩ := sound L (agrees.of_sub (fun _ _ => trivial))
    rfl rfl rawBs rawBody rawPeel m ΞH tele wfH (eq.symm ▸ x) (eq.symm ▸ T) eH.1 eH.2 (queryTypingCast eq.symm ty)
  have treeW := queryTermTree (en := ck'.en) rfl hdenAns
  obtain ⟨domainsTm, wTm, peelModel, domainTrees, wTree⟩ := queryPeelResult true n.val treeW peelW
  let A := { captureArenas { s with t := ck'.en.t } with nodes := L.nodes, levels := L.srcLevels }
  have modelDomains := queryReturnedDomainsToModel (nd := hnd) keys rows envEq coupled pred hinv aligned
    (A := A) rfl rfl (domains A rfl rfl) domainTrees
  have readW := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned wTree typed
  have converted := queryDefeqCast eq conv
  rw [queryTeleCastCancel eq] at modelDomains
  dsimp only [L, predLogicalWorld, ΞH] at readW converted
  rw [queryTeleCastCancel eq, expr_cast_cancel eq T] at readW
  rw [queryTeleCastCancel eq, expr_cast_cancel eq x, expr_cast_cancel eq T] at converted
  exact ⟨domainsTm, wTm, eq ▸ wH, peelModel, modelDomains, readW, converted⟩

/-- Zero-binder `infer` model soundness from `Check.infer_zero_of_infer` semantics. -/
theorem query_answer_infer_zero_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hn : n.val = 0)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => CTermNames (engineWorld ck'.en).node e c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∃ (e₀ T : Expr L.ζ L.ps.length 0) (u : Level L.ps.length),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ ∧
          ExprProjTeleOK L.E L.B L.nodes e e₀ ∧
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE T ∧
          ExprProjTeleOK L.E L.B L.nodes ansE T ∧
          (L.E[.nil] ⊢ e₀ : T) ∧ (L.E[.nil] ⊢ T : .sort u) ∧
          (∀ e₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
            L.E[.nil] ⊢ e₀ ≡ e₂ : T) ∧
          ∀ T₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ansE T₂ →
            L.E[.nil] ⊢ T ≡ T₂ : .sort u)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  rw [hn]
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  simp only [Model.Query.params, Model.Query.n, Model.Query.arg1, Model.peelBinders]
  intro bs body peel m Ξ readTele wf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
  cases Ξ
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  obtain ⟨x, T, u, dx, px, dt, pt, tx, tT, ux, uT⟩ := sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl
  dsimp only [L, predLogicalWorld] at x T u
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  have treeT := queryTermTree (en := ck'.en) rfl hdenAns
  have typedX : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) e x T := by
    refine ⟨dx, ?_, fun y readY => ?_⟩
    · rw [querySubstNil]; exact tx
    · rw [querySubstNil, querySubstNil]; exact ux y readY
  have typedT : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) ansE T (.sort u) := by
    refine ⟨dt, ?_, fun y readY => ?_⟩
    · rw [querySubstNil]; exact tT
    · rw [querySubstNil, querySubstNil]; exact uT y readY
  have readX := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned tree typedX
  have readT := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned treeT typedT
  rw [tele_nil_cast] at readX readT
  rw [querySortCast] at readT
  refine ⟨List.nil, ansTm, eq ▸ x, eq ▸ T, eq ▸ u, rfl, .nil, readT, ?_, readT.2.1, ?_⟩
  · simpa only [querySubstNil] using readX
  · simpa only [querySubstNil] using readX.2.1

/-- Positive-binder `infer` model soundness from `Check.infer_pos_of_infer` semantics. -/
theorem query_answer_infer_pos_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck' : check.Checker} {e r ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : ck'.en.env = s.env ∧ ck'.en.context = liveContext mask ∧ ck'.en.known = kn ∧
      TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
          CCtxNames (engineWorld ck'.en).node Δfin c) ∨
          ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
        L.ps = params.val → L.unsafe_ = false →
        ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
          peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          (∀ raw, RawTermDenotes L.nodes body₁ raw → ∀ i, ¬ FreeIn i raw) →
        ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
          ∃ (piDoms : List U32) (resBody : U32) (e₀ T : Expr L.ζ L.ps.length n.val) (uT : Level L.ps.length),
            peelWrittenPis L.nodes n.val ansE = some (piDoms, resBody) ∧
            (∀ A' : CapturedArenas, A'.nodes = L.nodes → A'.levels = L.srcLevels →
              ReturnedDomainsMatch L.E L.B A' L.ps L.hnodup Ξ piDoms) ∧
            TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody T (.sort uT) ∧
            ExprProjTeleOK L.E L.B L.nodes resBody T ∧
            TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₀
              (T.subst Ξ.letSubst) ∧
            ExprProjTeleOK L.E L.B L.nodes body₁ e₀ ∧
            (L.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
            (L.E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T.subst Ξ.letSubst))
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  intro bs body peel m Ξ readTele wf
  dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peel Ξ ⊢
  obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
  obtain ⟨rawBs, rawBody, rawPeel, binderTrees, bodyTree⟩ := queryPeelBinders n.val tree peel
  let ΞH : Leap.EndStatement.LocalContext P.ζ params.val.length n.val m := eq.symm ▸ Ξ
  have tele : PeelTeleReads L rawBs ΞH :=
    queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
  have wfH : LocalContextWF P.E ΞH := queryTeleWF eq.symm wf
  have noFree : ∀ raw, RawTermDenotes L.nodes rawBody raw → ∀ i, ¬ FreeIn i raw := by
    obtain ⟨root, readRoot⟩ := store.terms.decodes e (queryOperandBound store grow.2.2.1 hdenE)
    have guard := has_free_at_of_extends store0.terms.store.packed store.terms.store.packed grow.2.2.1 hnoFree
    have zero := queryGuardNoFree store.terms guard readRoot
    intro raw readRaw i hi
    have r : CTermFrees (fun u => L.nodes u.val) rawBody i.val := cTermFrees_of_freeIn (fun _ => rfl) readRaw hi
    have f := queryPeeledNoFrees n.val rawPeel i.val r
    exact (freeBound_zero_iff_noFrees (nodes := termCell ck'.en.t.scope) (nodesOfWorld_u32 (engineWorld ck'.en)) readRoot).mp zero _ f
  obtain ⟨ds, w, x, T, u, peelW, domains, typedT, projT, typedX, projX, tT, tX⟩ :=
    sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl rawBs rawBody rawPeel noFree m ΞH tele wfH
  dsimp only [L, predLogicalWorld] at x T u
  have treeW := queryTermTree (en := ck'.en) rfl hdenAns
  obtain ⟨domainsTm, wTm, peelModel, domainTrees, wTree⟩ := queryPeelResult false n.val treeW peelW
  let A := { captureArenas { s with t := ck'.en.t } with nodes := L.nodes, levels := L.srcLevels }
  have modelDomains := queryReturnedDomainsToModel (nd := hnd) keys rows envEq coupled pred hinv aligned
    (A := A) rfl rfl (domains A rfl rfl) domainTrees
  have readT := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned wTree typedT
  have readX := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned bodyTree typedX
  dsimp only [L, predLogicalWorld, ΞH] at modelDomains readT readX
  rw [queryTeleCastCancel eq, querySortCast] at readT
  rw [queryTeleCastCancel eq] at modelDomains
  rw [querySubstCast, queryTeleCastCancel eq] at readX
  exact ⟨domainsTm, wTm, eq ▸ x, eq ▸ T, eq ▸ u, peelModel, modelDomains, readT, readX, readT.2.1, readX.2.1⟩

/-- `defeq = true` model soundness from `Check.defeq_of_true` semantics. -/
theorem query_answer_defeq_true_of_sem {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {opened ck' : check.Checker} {a b ra rb : U32} {n : Usize}
    {ps : List Model.Name} {aTm bTm : Model.Term}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinv : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hdenA : DenotesTerm s a aTm) (hdenB : DenotesTerm s b bTm)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hsem : opened.en.env = s.env ∧ opened.en.context = liveContext mask ∧ opened.en.known = kn ∧
      TermArenasExtend t.scope opened.en.t.scope ∧ ArenaExtends t.u.levels opened.en.t.u.levels ∧
      ck'.en.t = opened.en.t ∧ StoreOK opened.en.t.u.levels opened.en.t.scope ∧
      LevelArenaWF opened.en.t.u.levels ∧ InstOK opened.en.t ∧
      ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
        WorldAgreesC (engineWorld opened.en) (queryGen s keys) (fun c => OpenPairNames (engineWorld opened.en) Δfin ra rb c ∨
          ∃ z ∈ opened.en.locals.val, CTermNames (engineWorld opened.en).node z.1 c) L →
        ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
          peelWrittenBinders L.nodes n.val a = some (bs₁, body₁) →
        ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
        ∀ (bs₂ : List (U32 ⊕ (U32 × U32))) (body₂ : U32),
          peelWrittenBinders L.nodes n.val b = some (bs₂, body₂) →
        ∀ (e₁ e₂ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
          ExprProjTeleOK L.E L.B L.nodes body₁ e₁ →
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₂ e₂ →
          ExprProjTeleOK L.E L.B L.nodes body₂ e₂ →
          (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) → (L.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
          L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T) :
    Model.Answers k.entries (.defEq ps aTm bTm n.val) (.flag true) := by
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  intro bindersA bodyA peelA m Ξ readTele wf
  dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peelA Ξ ⊢
  intro bindersB bodyB peelB x y T readA readB tyA tyB
  obtain ⟨envEq, ctx, known, nodes, levels, _, store, levelWF, inst, Δ, sound⟩ := hsem
  obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled_of_rows keys store0 rows hkn hstate hext envEq ctx known store nodes levels pred
  let ndH := queryParamHandlesNodup hps hnd
  let L := predLogicalWorld P .id (engineWorld opened.en) (queryGen s keys) (queryDecodeName s)
    (Model.logical k.entries) coupled.decodeInj params.val ndH false false
  have agrees : Layered.Nbe.WorldAgreesC (engineWorld opened.en) (queryGen s keys) (fun _ => True) L :=
    queryAgree rows envEq coupled pred hinv
      (queryPassNative keys rows envEq ctx known hkn store levelWF inst envOK coupled pred hinv)
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  let ΞH : Leap.EndStatement.LocalContext P.ζ params.val.length n.val m := eq.symm ▸ Ξ
  have treeA := queryTermTree (en := opened.en) rfl (hdenA.mono grow)
  have treeB := queryTermTree (en := opened.en) rfl (hdenB.mono grow)
  obtain ⟨rawA, rawBodyA, rawPeelA, binderTrees, bodyTreeA⟩ := queryPeelBinders n.val treeA peelA
  obtain ⟨rawB, rawBodyB, rawPeelB, _, bodyTreeB⟩ := queryPeelBinders n.val treeB peelB
  have tele : PeelTeleReads L rawA ΞH :=
    queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
  have wfH : LocalContextWF P.E ΞH := queryTeleWF eq.symm wf
  have rA := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned bodyTreeA
    (Ξ := ΞH) (x := eq.symm ▸ x) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
  have rB := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned bodyTreeB
    (Ξ := ΞH) (x := eq.symm ▸ y) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
  have equal := sound L (agrees.of_sub (fun _ _ => trivial)) rawA rawBodyA rawPeelA m ΞH tele wfH
    rawB rawBodyB rawPeelB _ _ _ rA.1 rA.2 rB.1 rB.2
    (queryTypingCast eq.symm tyA) (queryTypingCast eq.symm tyB)
  have castBack := queryDefeqCast eq equal
  dsimp only [ΞH, L, predLogicalWorld] at castBack
  rwa [queryTeleCastCancel eq, expr_cast_cancel eq, expr_cast_cancel eq, expr_cast_cancel eq] at castBack

end AnswerSoundness

section QueryBacking

local macro "query_key_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all only [NamesKey.of, NamesKey.mk.injEq, and_self]))

private theorem queryReduceKey {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.reduce ck e = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.reduce at run
  wind_using run [engine_eval_term_keeps_key, engine_weak_head_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryInferKey {ck ck' : check.Checker} {e : U32} {checked : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.infer ck e checked = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.infer at run
  wind_using run [engine_infer_term_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryDefEqKey {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (run : check.Checker.defeq ck a b = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.defeq at run
  wind_using run [engine_eval_term_keeps_key, engine_types_agree_keeps_key]
  all_goals query_key_return run

private theorem queryCheckerLocalKey {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.local nbe.Engine.push_local at run
  wind_using run []
  all_goals query_key_return run

private def queryOpenInnerChecker :
    (error_ast.Error error.Diagnostic × check.Checker) ⊕ (check.Checker × alloc.vec.Vec U32 × U32) →
      check.Checker
  | .inl out => out.2
  | .inr out => out.1

private theorem queryOpenInnerKey (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        NamesKey.of (queryOpenInnerChecker out).en = NamesKey.of ck.en := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : (match step with | .inl out => NamesKey.of out.1.en | .inr out => NamesKey.of out.2.en) =
        NamesKey.of ck.en := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        rfl
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact (ih ck1 ls body _ out h).trans backing
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    rfl

private theorem queryOpenKey {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → NamesKey.of out.2.en = NamesKey.of ck.en := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      rfl
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerKey n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h).trans innerBacking
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryBindKey {ck ck' : check.Checker} {args : Slice U32} {b w : U32} {useLam : Bool}
    (run : check.Checker.bind ck args b useLam = .ok (w, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.bind at run
  obtain ⟨first, -, run⟩ := bind_eq_ok run
  obtain ⟨last, -, run⟩ := bind_eq_ok run
  obtain ⟨branch, front, run⟩ := bind_eq_ok run
  cases branch with
  | inl _ =>
    obtain ⟨iter, -, run⟩ := bind_eq_ok run
    obtain ⟨rev, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨t, body⟩, -, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    rfl
  | inr out =>
    cases Result.ok_injective run
    cases first with
    | none => cases Result.ok_injective front
    | some first =>
      obtain ⟨mid, step, front⟩ := bind_eq_ok front
      cases mid with
      | inl _ => cases Result.ok_injective front
      | inr got =>
        cases Result.ok_injective front
        cases last with
        | none => cases Result.ok_injective step
        | some last =>
          obtain ⟨consecutive, -, step⟩ := bind_eq_ok step
          cases consecutive with
          | false => cases Result.ok_injective step
          | true =>
            simp only [↓reduceIte] at step
            wind_using step []
            cases Result.ok_injective step
            rfl

private theorem queryAnswerKey {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at run <;>
    wind_using run [queryOpenKey, queryReduceKey, queryInferKey, queryDefEqKey, queryBindKey]
  all_goals query_key_return run

private theorem queryBackingRefl (t : term.Terms) : TermsBackingKept t t := by
  simp [TermsBackingKept]

/-! Universe substitution and rebinding update term caches and append to the arenas. -/

private def UniverseBacking (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) (b : verified_arena.Arena level_ast.Univ)
    (k : verified_interner.Interner level_ast.Univ U32) : Prop :=
  b.leases = a.leases ∧ b.base = a.base ∧ k.leases = h.leases ∧ k.base.flat = h.base.flat

private theorem UniverseBacking.refl (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) : UniverseBacking a h a h :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem UniverseBacking.trans {a b c : verified_arena.Arena level_ast.Univ}
    {h j k : verified_interner.Interner level_ast.Univ U32}
    (ab : UniverseBacking a h b j) (bc : UniverseBacking b j c k) : UniverseBacking a h c k := by
  obtain ⟨a1, a2, a3, a4⟩ := ab
  obtain ⟨b1, b2, b3, b4⟩ := bc
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

private theorem terms_backing_of_universes {t t' : term.Terms}
    (keep : UniverseBacking t.u.levels t.u.map t'.u.levels t'.u.map)
    (scope : t'.scope = t.scope) :
    TermsBackingKept t t' ∧ Layered.Session.TermsFlatBasesKept t t' := by
  obtain ⟨levelLease, levelBase, mapLease, mapFlat⟩ := keep
  refine ⟨?_, ?_⟩
  · simp [TermsBackingKept, scope, levelLease, levelBase, mapLease, mapFlat]
  · exact ⟨congrArg (·.packed.base.flat) scope, congrArg (·.extra.base.flat) scope,
      congrArg (·.level_args.base.flat) scope, congrArg (·.wide_masks.base.flat) scope,
      congrArg (·.nats.base.flat) scope, congrArg (·.strs.base.flat) scope,
      congrArg (·.free_bounds.base.flat) scope, congrArg storage.Base.flat levelBase, mapFlat⟩

private theorem level_intern_universe_backing {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (call : verified_level_store.intern a m n = .ok (o, a', m')) :
    UniverseBacking a m a' m' := by
  obtain ⟨aLeases, aBase, mLeases, _⟩ := level_intern_backing call
  exact ⟨aLeases, aBase, mLeases, Layered.Session.level_store_intern_flat call⟩

private theorem backing_of_store_eq {a b : term.Terms}
    (scope : b.scope = a.scope) (levels : b.u = a.u) : TermsBackingKept a b := by
  simp [TermsBackingKept, scope, levels]

open Lean Elab Tactic Meta in
private def chainTermFrame (frame same trans : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  unless type.getAppFn == frame && type.getAppNumArgs == 2 do
    throwError "expected a term backing goal, got {type}"
  let #[src, dst] := type.getAppArgs | throwError "expected endpoints"
  let mut facts := #[]
  for d in ← getLCtx do
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.getAppFn == frame && ty.getAppNumArgs == 2 then
      let args := ty.getAppArgs
      facts := facts.push (args[0]!, args[1]!, d.toExpr)
  let bridge (a b : Expr) : MetaM (Option Expr) := do
    let ascope ← mkAppM ``term.Terms.scope #[a]
    let bscope ← mkAppM ``term.Terms.scope #[b]
    let au ← mkAppM ``term.Terms.u #[a]
    let bu ← mkAppM ``term.Terms.u #[b]
    let sameScope ← withReducible (isDefEq ascope bscope)
    let sameUniverses ← withReducible (isDefEq au bu)
    if sameScope && sameUniverses then
      return some (← mkAppOptM' same #[some a, some b,
        some (← mkEqRefl ascope), some (← mkEqRefl au)])
    return none
  let rec search (src : Expr) (used : Array Expr) (fuel : Nat) : MetaM (Option Expr) := do
    if let some proof ← bridge src dst then return some proof
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (a, b, step) in facts do
        if !used.contains step then
          if let some head ← bridge src a then
            if let some tail ← search b (used.push step) fuel then
              let middle ← mkAppM' trans #[head, step]
              return some (← mkAppM' trans #[middle, tail])
      return none
  let some proof ← search src #[] facts.size | throwError "the recorded calls do not connect {src} to {dst}"
  goal.assign proof
  replaceMainGoal []

open Lean Elab Tactic Meta in
local elab "chain_term_backing" : tactic =>
  chainTermFrame (mkConst ``TermsBackingKept) (mkConst ``backing_of_store_eq)
    (mkConst ``TermsBackingKept.trans)

local macro "term_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  chain_term_backing))

private theorem max_level_backing {a h x y o b k} (call : verified_level_store.make_max a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact level_intern_universe_backing call | cases Result.ok_injective call; exact UniverseBacking.refl _ _

private theorem imax_level_backing {a h x y o b k} (call : verified_level_store.make_imax a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact UniverseBacking.refl _ _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact max_level_backing call
  · exact level_intern_universe_backing call

private theorem level_substitute_backing (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = Result.ok out → UniverseBacking a h out.2.1 out.2.2 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact UniverseBacking.refl _ _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact UniverseBacking.refl _ _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (level_intern_universe_backing intern)
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have first := ih _ _ _ _ left
    cases v with
    | none => cases Result.ok_injective call; exact first
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have both := first.trans (ih _ _ _ _ right)
      cases w with
      | none => cases Result.ok_injective call; exact both
      | some v => first | exact both.trans (max_level_backing call) | exact both.trans (imax_level_backing call)

/-- Substituting a level preserves the term scope, leases and exact flat bases. -/
theorem terms_subst_level_packed_backing {t b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.subst_level t e ps us = .ok (i, b)) :
    b.scope = t.scope ∧ TermsBackingKept t b ∧ Layered.Session.TermsFlatBasesKept t b := by
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective call
    exact ⟨rfl, terms_backing_of_universes (level_substitute_backing _ _ _ _ _ _ run) rfl⟩
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

private theorem subst_level_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    (call : term.Terms.subst_level t e ps us = Result.ok r) : TermsBackingKept t r.2 :=
  (terms_subst_level_packed_backing (i := r.1) call).2.1

private theorem subst_levels_loop_backing (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out →
      TermsBackingKept t out.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact queryBackingRefl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (terms_subst_level_packed_backing sub).2.1.trans (ih next t' v' out call)

private theorem subst_levels_backing {t : term.Terms} {ls ps us : Slice U32}
    {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r) : TermsBackingKept t r.2 := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨t1, v1⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact subst_levels_loop_backing ps us iter t _ (t1, v1) loop

private theorem term_node_arena_backing' {t : term.Terms} {nd : expr_ast.Node} {r : U32 × term.Terms}
    (call : term.Terms.node t nd = Result.ok r) : TermsBackingKept t r.2 :=
  (terms_node_backing (e := r.1) call).2

private theorem instantiate_go_backing (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      TermsBackingKept t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h
  obtain ⟨store, -, h⟩ := bind_eq_ok h
  obtain ⟨poly, -, h⟩ := bind_eq_ok h
  cases poly with
  | false =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨hit, -, h⟩ := bind_eq_ok h
    cases hit with
    | some result =>
      cases Result.ok_injective h
      exact queryBackingRefl _
    | none =>
      obtain ⟨store, -, h⟩ := bind_eq_ok h
      obtain ⟨view, -, h⟩ := bind_eq_ok h
      obtain ⟨step, branch, h⟩ := bind_eq_ok h
      suffices front : TermsBackingKept t
          (match step with | .inl x => x.1 | .inr x => x.2.1) by
        cases step with
        | inr result =>
          cases Result.ok_injective h
          exact front
        | inl result =>
          obtain ⟨u, cache, node⟩ := result
          unwind h using [term_node_arena_backing']
          all_goals term_backing_return h
      cases view
      all_goals
        unwind branch using [subst_level_backing', subst_levels_backing]
      all_goals steps_with (ih _ _ _ _)
      all_goals term_backing_return branch

private theorem instantiate_go_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = Result.ok out) : TermsBackingKept t out.2.1 :=
  instantiate_go_backing ps us t e cache out call

theorem terms_instantiate_levels_backing {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) :
    TermsBackingKept a b := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [instantiate_go_backing']
  all_goals term_backing_return call



private theorem bind_loop0_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {lambda : Bool}
    {first last first1 last1 lo : U32} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some i =>
    obtain ⟨locals, read, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at read
    cases Result.ok_injective read
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, ty'⟩, openDomain, h⟩ := bind_eq_ok h
    have domainBacking : TermsBackingKept t t1 := by
      split at openDomain
      · obtain ⟨⟨e, terms⟩, abstract, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact terms_abstract_range_backing abstract
      · cases Result.ok_injective openDomain
        exact queryBackingRefl _
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
    exact domainBacking.trans ((terms_node_backing built).2.trans (ih h))

private theorem bind_loop1_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {lambda : Bool} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some var =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Free index =>
      obtain ⟨⟨abstracted, t1⟩, abstract, h⟩ := bind_eq_ok h
      have opened : term.Terms.abstract_free t body index 0#u32 = .ok (abstracted, t1) := by
        unfold term.Terms.abstract_free
        exact abstract
      simp only [nbe.Engine.impl.locals, lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨nd, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
      exact (terms_abstract_free_backing opened).trans ((terms_node_backing built).2.trans (ih h))
    | _ => simp at h

theorem checker_bind_backing {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals steps_with bind_loop0_backing
  all_goals steps_with bind_loop1_backing
  all_goals steps_with (fun h => terms_abstract_range_backing h)
  all_goals term_backing_return h

/-- A relation on terms preserved by each write used during readback and diagnostics. -/
structure CheckerTermFrame (keeps : term.Terms → term.Terms → Prop) : Prop where
  sameStores : ∀ {a b : term.Terms}, b.scope = a.scope → b.u = a.u → keeps a b
  trans : ∀ {a b c}, keeps a b → keeps b c → keeps a c
  node : ∀ {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms},
    term.Terms.node t node = .ok out → keeps t out.2
  level : ∀ {t : term.Terms} {node : level_ast.Univ} {out : U32 × term.Terms},
    term.Terms.level t node = .ok out → keeps t out.2
  instantiate : ∀ {t t' : term.Terms} {e i : U32} {ps us : Slice U32},
    term.Terms.instantiate_levels t e ps us = .ok (i, t') → keeps t t'
  substMany : ∀ {t t' : term.Terms} {e i : U32} {vs : Slice U32},
    term.Terms.subst_many t e vs = .ok (i, t') → keeps t t'

private theorem CheckerTermFrame.refl {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (t : term.Terms) : keeps t t := laws.sameStores rfl rfl

private theorem CheckerTermFrame.of_eq {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {a b : term.Terms} (same : b = a) : keeps a b := by
  subst b
  exact laws.refl a

theorem checkerBackingFrame : CheckerTermFrame TermsBackingKept where
  sameStores := backing_of_store_eq
  trans := TermsBackingKept.trans
  node := fun run => (terms_node_backing run).2
  level := fun run => (terms_level_backing run).2
  instantiate := terms_instantiate_levels_backing
  substMany := terms_subst_many_backing

/-- A relation on terms preserved by `check.Checker.bind`. `bind` abstracts the bound locals out of
the body with `abstract_range`/`abstract_free` and builds binder nodes: it writes only the scope
store and leaves the universes unchanged. -/
def CheckerBindFrame (keeps : term.Terms → term.Terms → Prop) : Prop :=
  ∀ {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool} {out : U32 × check.Checker},
    check.Checker.bind ck vars body lam = .ok out → keeps ck.en.t out.2.en.t

private theorem CheckerBindFrame.step {keeps : term.Terms → term.Terms → Prop}
    (binds : CheckerBindFrame keeps) {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker} (h : check.Checker.bind ck vars body lam = .ok out) :
    keeps ck.en.t out.2.en.t :=
  binds h

private theorem checkerBindBacking : CheckerBindFrame TermsBackingKept :=
  fun h => checker_bind_backing (res := _) h

open Lean Elab Tactic Meta in
local elab "chain_checker_term_frame" frame:ident laws:ident : tactic => do
  let rel := (← getFVarFromUserName frame.getId)
  let law := (← getFVarFromUserName laws.getId)
  chainTermFrame rel (← mkAppM ``CheckerTermFrame.sameStores #[law])
    (← mkAppM ``CheckerTermFrame.trans #[law])

section DiagnosticFrame
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
theorem checkerExportLevelFrame :
    ∀ (e : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level e l = .ok out → keeps e.t out.2.t := by
  partial_induct nbe.Engine.export_level
  intro go ih e l out run
  peel run as ⟨u, _ignored⟩
  cases u with
  | Zero | Param _ =>
    peel run as ⟨out', step⟩
    obtain ⟨l', t⟩ := out'
    cases Result.ok_injective run
    exact laws.level step
  | Succ _ =>
    peel run as ⟨out', recurse⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨done, step⟩
    obtain ⟨l'', t⟩ := done
    cases Result.ok_injective run
    exact laws.trans (ih _ _ _ recurse) (laws.level step)
  | Max _ _ | IMax _ _ =>
    peel run as ⟨out', left⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨out'', right⟩
    obtain ⟨l'', en'⟩ := out''
    peel run as ⟨done, step⟩
    obtain ⟨l''', t⟩ := done
    cases Result.ok_injective run
    exact laws.trans (laws.trans (ih _ _ _ left) (ih _ _ _ right)) (laws.level step)

include laws in
private theorem checkerQuoteExportLevelsFrame (v : nbe.V) (head : nbe.Head) (sp n : U32)
    (l : nbe.List) (c : nbe.Class) (sp1 n1 : U32) (l1 : nbe.List)
    (env : env.Environment) (ctx : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en head sp n l c sp1 n1 l1 levels env ctx = .ok out → keeps en.t out.1.t := by
  partial_induct nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out h
  peel h as ⟨next, _ignored⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact laws.refl _
  | some i =>
    peel h as ⟨level, _ignored⟩
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨entry, _ignored⟩
    obtain ⟨_, back⟩ := entry
    exact laws.trans (checkerExportLevelFrame laws _ _ _ hexport) (ih iter' en' (back l') out h)

private theorem queryLamDomainTerms {en out : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.lam_domain en v = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.lam_domain.eq_functions] at call
  terms_from_core call

private theorem queryApplyTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.apply en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.apply.eq_functions] at call
  terms_from_core call

private theorem queryApplySpineTerms {en out : nbe.Engine} {f : nbe.V} {sp : U32} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.apply_spine en f sp = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.apply_spine.eq_functions] at call
  terms_from_core call

private theorem queryInstantiateTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.instantiate en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.instantiate.eq_functions] at call
  terms_from_core call

private theorem queryFreshTerms {en out : nbe.Engine} {level : U32} {ty idx : nbe.V}
    (call : nbe.Engine.fresh en level ty = .ok (idx, out)) : out.t = en.t := by
  obtain ⟨_, _, rfl, _⟩ := fresh_store_fields call
  rfl

private theorem queryFailStrTerms {en out : nbe.Engine} {msg : Str} {f : nbe.Fail}
    (call : nbe.Engine.fail_str en msg = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_str at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryFailDepthTerms {en out : nbe.Engine} {f : nbe.Fail}
    (call : nbe.Engine.fail_depth_limit en = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_depth_limit at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryBinderFailureTerms {en out : nbe.Engine} {d : nbe.V} {f : nbe.Fail}
    (call : nbe.diagnostic.Engine.binder_failure en d = .ok (f, out)) : out.t = en.t := by
  unfold nbe.diagnostic.Engine.binder_failure at call
  unwind call
  all_goals
    cases Result.ok_injective call
    rfl

open Leap.Refinement.Fixpoint

private abbrev QuoteBackingResult := core.result.Result U32 nbe.Fail × nbe.Engine

private def quoteSpineOutput : (nbe.Engine × U32) ⊕ QuoteBackingResult → nbe.Engine
  | .inl out => out.1
  | .inr out => out.2

-- The mutual frame unfolds each readback branch and the spine loop.
local macro "finish_query_quote_binder " laws:ident v:ident h:ident ihQuote:ident ihBody:ident : tactic => `(tactic| (
  peel $h:ident as ⟨domain, hdomain⟩
  obtain ⟨r, en1⟩ := domain
  have dBack := ($laws:ident).of_eq (queryLamDomainTerms hdomain)
  cases r with
  | Err _ =>
    cases Result.ok_injective $h:ident
    exact dBack
  | Ok dom =>
    peel $h:ident as ⟨quoted, hquote⟩
    obtain ⟨r, en2⟩ := quoted
    have qBack := ($laws:ident).trans dBack ($ihQuote:ident en1 dom (r, en2) hquote)
    cases r with
    | Err _ =>
      cases Result.ok_injective $h:ident
      exact qBack
    | Ok domExpr =>
      peel $h:ident as ⟨fresh, hfresh⟩
      obtain ⟨x, en3⟩ := fresh
      peel $h:ident as ⟨quotedBody, hbody⟩
      obtain ⟨r, en4⟩ := quotedBody
      have bodyBack := $ihBody:ident _ $v:ident x (r, en4) hbody
      have bBack := ($laws:ident).trans (($laws:ident).trans qBack (($laws:ident).of_eq (queryFreshTerms hfresh))) bodyBack
      cases r with
      | Err _ =>
        peel $h:ident as ⟨failed, hfail⟩
        obtain ⟨f, en5⟩ := failed
        cases Result.ok_injective $h:ident
        have kept := queryBinderFailureTerms hfail
        exact ($laws:ident).trans bBack (($laws:ident).of_eq kept)
      | Ok bodyExpr =>
        peel $h:ident as ⟨view', _ignored⟩
        peel $h:ident as ⟨val', _ignored⟩
        cases val' <;>
          (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at $h:ident
           peel $h:ident as ⟨built, hnode⟩
           obtain ⟨e, t⟩ := built
           cases Result.ok_injective $h:ident
           exact ($laws:ident).trans bBack (($laws:ident).node hnode))))

-- The mutual frame unfolds each readback branch and the spine loop.
start_proof quote_terms_frame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) :
    ∀ en v out, nbe.Engine.quote en v = .ok out → keeps en.t out.2.t := by
  guard_hyp laws : _
  let Q : (nbe.Engine → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v out, f en v = .ok out → keeps en.t out.2.t
  let C : (nbe.Engine.quote.closure → nbe.Engine → Result QuoteBackingResult) → Prop :=
    fun f => ∀ v en out, f v en = .ok out → keeps en.t out.2.t
  let B : (nbe.Engine → nbe.V → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v x out, f en v x = .ok out → keeps en.t out.2.t
  let L : (core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result ((nbe.Engine × U32) ⊕ QuoteBackingResult)) → Prop :=
    fun f => ∀ iter en e start out, f iter en e start = .ok out → keeps en.t (quoteSpineOutput out).t
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_

resume_proof quote_terms_frame := by
  intro en v out h
  unfold nbe.Engine.guarded at h
  simp only [lift, bind_ok] at h
  split at h
  · peel h as ⟨failure, hfail⟩
    obtain ⟨f, en'⟩ := failure
    cases Result.ok_injective h
    have kept := queryFailDepthTerms hfail
    exact laws.of_eq kept
  · peel h as ⟨called, hcall⟩
    obtain ⟨r, en'⟩ := called
    cases Result.ok_injective h
    have kept := ih v _ (r, en') hcall
    exact kept

resume_proof quote_terms_frame := by
  rename_i ihQuote ihBody
  have ihLoop := ih
  clear ih
  intro v en out h
  guard_hyp ihQuote : _
  guard_hyp ihBody : _
  guard_hyp ihLoop : _
  peel h as ⟨view, _ignored⟩
  peel h as ⟨val, _ignored⟩
  cases val
  case «Sort» l =>
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨built, hnode⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective h
    exact laws.trans (checkerExportLevelFrame laws _ _ _ hexport) (laws.node hnode)
  case Nat n =>
    peel h as ⟨a, _ignored⟩
    peel h as ⟨built, hnode⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective h
    exact (laws.node hnode)
  case Str e =>
    cases Result.ok_injective h
    exact laws.of_eq rfl
  case Unused =>
    peel h as ⟨failed, hfail⟩
    obtain ⟨f, en'⟩ := failed
    cases Result.ok_injective h
    exact laws.of_eq (queryFailStrTerms hfail)
  case' Neutral head sp =>
    guard_hyp h : _

resume_proof quote_terms_frame := by
  obtain ⟨step, hstep, h⟩ := bind_eq_ok h
  suffices stepBacking : match step with
      | .inl (en', _, _, _) => keeps en.t en'.t
      | .inr pair => keeps en.t pair.2.t by
    cases step with
    | inr pair =>
      cases Result.ok_injective h
      exact stepBacking
    | inl state =>
      obtain ⟨en', head', sp', e⟩ := state
      peel h as ⟨spine, _ignored⟩
      peel h as ⟨result, hloop⟩
      have hresult := ihLoop _ en' e spine.start result hloop
      cases result with
      | inl finished =>
        obtain ⟨en'', e'⟩ := finished
        cases Result.ok_injective h
        exact laws.trans stepBacking hresult
      | inr pair =>
        cases Result.ok_injective h
        exact laws.trans stepBacking hresult
  cases head
  case Var level ty =>
    simp only at hstep
    peel hstep as ⟨branch, hbranch⟩
    · peel hstep as ⟨failed, hfail⟩
      obtain ⟨f, en'⟩ := failed
      cases Result.ok_injective hstep
      exact laws.of_eq (queryFailStrTerms hfail)
    · peel hstep as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective hstep
      exact (laws.node hnode)
  case Local id =>
    peel hstep as ⟨li, _ignored⟩
    peel hstep as ⟨built, hnode⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective hstep
    exact (laws.node hnode)
  case Let val0 _ =>
    peel hstep as ⟨applied, happ⟩
    obtain ⟨r, en'⟩ := applied
    have kept : en'.t = en.t := queryApplySpineTerms happ
    cases r with
    | Err _ =>
      cases Result.ok_injective hstep
      exact laws.of_eq kept
    | Ok v' =>
      peel hstep as ⟨quoted, hquote⟩
      cases Result.ok_injective hstep
      exact laws.trans (laws.of_eq kept) (ihQuote en' v' quoted hquote)
  case Proj n i base =>
    peel hstep as ⟨quoted, hquote⟩
    obtain ⟨r, en'⟩ := quoted
    have hq := ihQuote en base (r, en') hquote
    cases r with
    | Err _ =>
      cases Result.ok_injective hstep
      exact hq
    | Ok e =>
      peel hstep as ⟨built, hnode⟩
      obtain ⟨e', t⟩ := built
      cases Result.ok_injective hstep
      exact laws.trans hq (laws.node hnode)
  case Stuck f =>
    peel hstep as ⟨quoted, hquote⟩
    obtain ⟨r, en'⟩ := quoted
    have hq := ihQuote en f (r, en') hquote
    cases r with
    | Err _ =>
      cases Result.ok_injective hstep
      exact hq
    | Ok e =>
      cases Result.ok_injective hstep
      exact hq

resume_proof quote_terms_frame := by
  peel hstep as ⟨view', _ignored⟩
  peel hstep as ⟨slice, _ignored⟩
  peel hstep as ⟨levels, _ignored⟩
  peel hstep as ⟨exported, hexport⟩
  obtain ⟨en', levels'⟩ := exported
  have backing := checkerQuoteExportLevelsFrame laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hexport
  peel hstep as ⟨built, hconst⟩
  obtain ⟨e, t⟩ := built
  cases Result.ok_injective hstep
  unfold term.Terms.constant at hconst
  peel hconst as ⟨args, _ignored⟩
  exact laws.trans backing (laws.node hconst)

resume_proof quote_terms_frame := by
  finish_query_quote_binder laws v h ihQuote ihBody

resume_proof quote_terms_frame := by
  finish_query_quote_binder laws v h ihQuote ihBody

resume_proof quote_terms_frame := by
  finish_query_quote_binder laws v h ihQuote ihBody

resume_proof quote_terms_frame := by
  intro en v x out h
  peel h as ⟨view, _ignored⟩
  peel h as ⟨val, _ignored⟩
  cases val <;>
    (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
     peel h as ⟨called, hcall⟩
     obtain ⟨r, en'⟩ := called
     have kept : en'.t = en.t := by first | exact queryApplyTerms hcall | exact queryInstantiateTerms hcall
     cases r with
     | Err _ =>
       cases Result.ok_injective h
       exact laws.of_eq kept
     | Ok v' => exact laws.trans (laws.of_eq kept) (ih en' v' out h))

finish_proof quote_terms_frame := by
  rename_i ihQuote
  have ihLoop := ih
  clear ih
  intro iter en e start out h
  peel h as ⟨next, _ignored⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact laws.of_eq rfl
  | some i =>
    peel h as ⟨arg, _ignored⟩
    peel h as ⟨quoted, hquote⟩
    obtain ⟨r, en'⟩ := quoted
    have hq := ihQuote en arg (r, en') hquote
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact hq
    | Ok a =>
      peel h as ⟨built, happ⟩
      obtain ⟨e', t⟩ := built
      exact laws.trans (laws.trans hq (laws.node happ)) (ihLoop iter' _ e' start out h)

end DiagnosticFrame

theorem queryExportLevelBacking :
    ∀ (e : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level e l = .ok out → TermsBackingKept e.t out.2.t :=
  checkerExportLevelFrame checkerBackingFrame

private theorem quote_terms_backing :
    ∀ en v out, nbe.Engine.quote en v = .ok out → TermsBackingKept en.t out.2.t :=
  quote_terms_frame checkerBackingFrame

private theorem queryBackingOfEqual {a b : term.Terms} (eq : b = a) : TermsBackingKept a b :=
  checkerBackingFrame.of_eq eq

private theorem queryPushLocalTerms {en en' : nbe.Engine} {ty i : U32} {value : Option U32}
    (call : nbe.Engine.push_local en ty value = .ok (i, en')) :
    en'.t = en.t := by
  unfold nbe.Engine.push_local at call
  unwind call
  cases Result.ok_injective call
  rfl

theorem checkerLocalFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {ty : U32}
    {value binder : Option U32} {out : U32 × check.Checker}
    (run : check.Checker.local ck ty value binder = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.local at run
  peel run as ⟨step, pushed⟩
  obtain ⟨i, en⟩ := step
  have eq := queryPushLocalTerms pushed
  cases binder
  · peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ laws.node node
  · peel run as ⟨locals, _ignored⟩
    peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ laws.node node

theorem queryCheckerLocalBacking {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : TermsBackingKept ck.en.t ck'.en.t :=
  checkerLocalFrame checkerBackingFrame run

private theorem queryOpenInnerBacking (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        TermsBackingKept ck.en.t (queryOpenInnerChecker out).en.t := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : TermsBackingKept ck.en.t (match step with | .inl out => out.1.en.t | .inr out => out.2.en.t) := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact (terms_subst_many_backing substType).trans (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact ((terms_subst_many_backing substType).trans (terms_subst_many_backing substValue)).trans
            (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        exact queryBackingRefl _
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact backing.trans (ih ck1 ls body _ out h)
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    exact queryBackingRefl _

private theorem queryOpenBacking {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → TermsBackingKept ck.en.t out.2.en.t := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      exact queryBackingRefl _
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerBacking n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (innerBacking.trans (terms_subst_many_backing subst)).trans
          (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h)
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryLookupTerms {en en' : nbe.Engine} {envId : nbe.EnvId} {i : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.lookup en envId i = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.lookup.terms_kept _ _ _ _ h).2

private theorem queryExactVarsTerms {en en' : nbe.Engine} {envId : nbe.EnvId}
    (h : nbe.Engine.exact_vars en envId = .ok en') : en'.t = en.t :=
  (nbe.Engine.exact_vars.terms_kept _ _ _ h)

private abbrev QueryLevelIter := core.slice.iter.IterMut U32

section DiagnosticFrame
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
private theorem queryDiagnosticExport (i e len : U32) (vars : alloc.vec.Vec U32)
    (mentioned : Usize) (values : alloc.vec.Vec U32) (subst : U32)
    (params : alloc.sync.Arc (Slice U32)) (i1 : U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev' : env.Environment) (ctx' : synthetic.Context) :
    ∀ (it : QueryLevelIter) back en out,
      nbe.diagnostic.diagnostic_expr_loop0_loop0 it back en i e len vars mentioned values
        subst params i1 packed extra declMeta ev ctx packed' extra' declMeta' ev' ctx' = .ok out →
      keeps en.t out.1.t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0_loop0
  intro loop ih it back en out h
  peel h as ⟨step, stepRun⟩
  unfold core.slice.iter.IteratorIterMut.next at stepRun
  split at stepRun
  · cases Result.ok_injective stepRun
    peel h as ⟨exported, exportRun⟩
    obtain ⟨_, en'⟩ := exported
    exact laws.trans (checkerExportLevelFrame laws _ _ _ exportRun) (ih _ _ en' out h)
  · cases Result.ok_injective stepRun
    cases Result.ok_injective h
    exact laws.refl _

private def queryDiagExprOutput :
    (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine ×
      core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
      (core.iter.adapters.rev.Rev (core.ops.range.Range U32) →
        core.iter.adapters.rev.Rev (core.ops.range.Range U32))) → nbe.Engine
  | .inl out => out.2
  | .inr out => out.2.1

include laws in
private theorem queryDiagnosticExprLoop (envId e len : U32) (vars : alloc.vec.Vec U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ iter en mentioned values out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        packed extra declMeta ev ctx = .ok out → keeps en.t (queryDiagExprOutput out).t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0
  intro loop ih iter en mentioned values out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    peel h as ⟨envNode, _ignored⟩
    obtain ⟨⟨en1, e1⟩, subst, h⟩ := bind_eq_ok h
    have backing : keeps en.t en1.t := by
      peel subst as ⟨branch, _ignored⟩
      · cases Result.ok_injective subst
        exact laws.refl _
      · iterate 5 peel subst as ⟨unused, _ignored⟩
        peel subst as ⟨iterator, iteratorRun⟩
        obtain ⟨it, set⟩ := iterator
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at iteratorRun
        simp only [bind_ok] at iteratorRun
        cases Result.ok_injective iteratorRun
        peel subst as ⟨exported, exportedRun⟩
        obtain ⟨en2, it', set⟩ := exported
        have back := queryDiagnosticExport laws envId e len vars mentioned values envNode.subst _
          nbe.NONE packed extra declMeta ev ctx en.packed en.extra en.decl_meta en.env en.context
          _ _ _ _ exportedRun
        peel subst as ⟨inst, instRun⟩
        obtain ⟨e2, t⟩ := inst
        cases Result.ok_injective subst
        exact laws.trans back (laws.instantiate instRun)
    peel h as ⟨sub, subRun⟩
    obtain ⟨e2, t⟩ := sub
    cases Result.ok_injective h
    exact laws.trans backing (laws.substMany subRun)
  | some i =>
    obtain ⟨step, stepRun, h⟩ := bind_eq_ok h
    have backing : match step with
        | .inl _ => True
        | .inr (.inl (en', _, _, _)) => keeps en.t en'.t
        | .inr (.inr (r, en', _, _)) => keeps en.t en'.t := by
      peel stepRun as ⟨branch, _ignored⟩
      · peel stepRun as ⟨var, _ignored⟩
        peel stepRun as ⟨branch, _ignored⟩
        · peel stepRun as ⟨found, findRun⟩
          obtain ⟨r, en'⟩ := found
          have kept := queryLookupTerms findRun
          cases r with
          | Err _ =>
            cases Result.ok_injective stepRun
            exact laws.of_eq kept
          | Ok v =>
            peel stepRun as ⟨quoted, quoteRun⟩
            obtain ⟨r, en''⟩ := quoted
            have back := laws.trans (laws.of_eq kept) (quote_terms_frame laws _ _ _ quoteRun)
            cases r <;> (cases Result.ok_injective stepRun; exact back)
        · cases Result.ok_injective stepRun
          trivial
      · cases Result.ok_injective stepRun
        trivial
    obtain ⟨next, nextRun, h⟩ := bind_eq_ok h
    have back : match next with
        | .inl (en', _, _, _) => keeps en.t en'.t
        | .inr (_, en', _, _) => keeps en.t en'.t := by
      cases step with
      | inl iter'' =>
        peel nextRun as ⟨node, nodeRun⟩
        obtain ⟨id, t⟩ := node
        cases Result.ok_injective nextRun
        exact laws.node nodeRun
      | inr step =>
        cases Result.ok_injective nextRun
        cases next <;> exact backing
    cases next with
    | inr refused =>
      obtain ⟨r, en', rest, put⟩ := refused
      cases Result.ok_injective h
      exact back
    | inl state =>
      obtain ⟨en', mentioned', iter'', term⟩ := state
      peel h as ⟨values', _ignored⟩
      exact laws.trans back (ih iter'' en' mentioned' values' out h)

private theorem queryFailTerms {en en' : nbe.Engine} {T : Type} {convert : core.convert.Into T nbe.Failure} {f : T} {r : nbe.Fail}
    (h : nbe.Engine.fail convert en f = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.fail.terms_kept convert _ _ _ h).2

include laws in
private theorem queryDiagnosticExprBacking {en : nbe.Engine} {envId : nbe.EnvId} {e : U32}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok out) :
    keeps en.t out.2.t := by
  unfold nbe.diagnostic.diagnostic_expr at h
  peel h as ⟨env, _ignored⟩
  peel h as ⟨en1, varsRun⟩
  have kept := queryExactVarsTerms varsRun
  iterate 4 peel h as ⟨unused, _ignored⟩
  peel h as ⟨branch, _ignored⟩
  · peel h as ⟨failed, failRun⟩
    obtain ⟨f, out⟩ := failed
    cases Result.ok_injective h
    exact laws.of_eq ((queryFailTerms failRun).trans kept)
  · peel h as ⟨iter, _ignored⟩
    peel h as ⟨step, stepRun⟩
    have back := laws.trans (laws.of_eq kept) (queryDiagnosticExprLoop laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ stepRun)
    cases step with
    | inl pair =>
      obtain ⟨e', en'⟩ := pair
      cases Result.ok_injective h
      exact back
    | inr pair =>
      obtain ⟨r, en', _, _⟩ := pair
      cases Result.ok_injective h
      exact back

include laws in
private theorem checkerQuoteFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.Engine.quote en v = .ok out) : keeps en.t out.2.t :=
  quote_terms_frame laws _ _ _ h

include laws in
private theorem checkerAppFrame {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} (h : term.Terms.app t f a = .ok out) : keeps t out.2 := by
  unfold term.Terms.app at h
  exact laws.node h

local macro "checker_frame_return " h:ident frame:ident tr:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  first
  | exact CheckerTermFrame.refl $tr:ident _
  | chain_checker_term_frame $frame:ident $tr:ident))

include laws in
private theorem queryDiagnosticTermBacking {en : nbe.Engine} {expr : nbe.diagnostic.DiagnosticExpr}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_term en expr = .ok out) : keeps en.t out.2.t := by
  let quote := @checkerQuoteFrame keeps laws
  let app := @checkerAppFrame keeps laws
  let node := @CheckerTermFrame.node keeps laws
  unfold nbe.diagnostic.diagnostic_term at h
  cases expr <;> simp only at h
  all_goals
    first
    | exact quote h
    | exact queryDiagnosticExprBacking laws h
    | (unwind h using [quote, app, node]
       all_goals checker_frame_return h keeps laws)

private theorem queryTyValueTerms {en en' : nbe.Engine} {ty : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.ty_value en ty = .ok (r, en')) : en'.t = en.t := by
  rw [nbe.Engine.ty_value.eq_def] at h
  cases ty with
  | Value _ =>
    cases Result.ok_injective h
    rfl
  | Term _ _ => exact engine_eval_terms_frame h

include laws in
private theorem queryTyValueBacking {en : nbe.Engine} {ty : nbe.Ty}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.ty_value en ty = .ok out) : keeps en.t out.2.t :=
  laws.of_eq (queryTyValueTerms (r := out.1) h)

private abbrev QueryDiagnosticResult := core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail

include laws in
private theorem queryBuildDiagnosticBacking {en : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {out : QueryDiagnosticResult × nbe.Engine}
    (h : nbe.diagnostic.build_diagnostic en kind = .ok out) :
    keeps en.t out.2.t := by
  let quote := @checkerQuoteFrame keeps laws
  let ty := @queryTyValueBacking keeps laws
  let expr := @queryDiagnosticExprBacking keeps laws
  let term := @queryDiagnosticTermBacking keeps laws
  unfold nbe.diagnostic.build_diagnostic at h
  cases kind <;> simp only at h <;>
    unwind h using [quote, ty, expr, term]
  all_goals checker_frame_return h keeps laws

private theorem queryRestoreDiagnosticTerms {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') : en'.t = en.t := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  rfl

private theorem querySourceBinderTerms {en en' : nbe.Engine} {source : U32} {r : nbe.Fail}
    (h : nbe.diagnostic.Engine.source_binder en source = .ok (r, en')) : en'.t = en.t :=
  (nbe.diagnostic.Engine.source_binder.terms_kept _ _ _ h).2

include laws in
private theorem queryBinderFailureBacking {en : nbe.Engine} {d : nbe.V}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.binder_failure en d = .ok out) :
    keeps en.t out.2.t :=
  laws.of_eq (queryBinderFailureTerms (f := out.1) h)

include laws in
private theorem querySourceBinderBacking {en : nbe.Engine} {source : U32}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.source_binder en source = .ok out) :
    keeps en.t out.2.t :=
  laws.of_eq (querySourceBinderTerms (r := out.1) h)

include laws in
private theorem queryExceptionBindersBacking (ds saved : nbe.diagnostic.DiagnosticState)
    (ev : env.Environment) (ctx : synthetic.Context)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev1 : env.Environment) (ctx1 : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev2 : env.Environment) (ctx2 : synthetic.Context) :
    ∀ iter en r out,
      nbe.diagnostic.exception_loop0_loop0 iter en ds saved r ev ctx packed extra declMeta ev1 ctx1
        packed' extra' declMeta' ev2 ctx2 = .ok out → keeps en.t out.1.t := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter en r out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    cases Result.ok_injective h
    exact laws.refl _
  | some binder =>
    obtain ⟨state, domain, source⟩ := binder
    peel h as ⟨en1, restore⟩
    obtain ⟨⟨en2, r2⟩, stepRun, h⟩ := bind_eq_ok h
    have back : keeps en1.t en2.t := by
      let quote := @checkerQuoteFrame keeps laws
      let binder := @queryBinderFailureBacking keeps laws
      let source := @querySourceBinderBacking keeps laws
      cases r <;> simp only at stepRun <;>
        unwind stepRun using [quote, binder, source]
      all_goals checker_frame_return stepRun keeps laws
    exact laws.trans (laws.of_eq (queryRestoreDiagnosticTerms restore))
      (laws.trans back (ih iter' en2 r2 out h))

private theorem queryTakeFailureTerms {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.take_failure en = .ok (f, en')) : en'.t = en.t :=
  (nbe.Engine.take_failure.terms_kept _ _ h).2

include laws in
private theorem queryExceptionLoopBacking (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ en f out, nbe.diagnostic.exception_loop0 en f ev ctx = .ok out →
      keeps en.t out.2.t := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih en f out h
  cases f with
  | Error err =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact laws.refl _
  | Diagnostic pending =>
    peel h as ⟨saved, _ignored⟩
    peel h as ⟨en1, restore⟩
    peel h as ⟨built, buildRun⟩
    obtain ⟨r, en2⟩ := built
    peel h as ⟨iter, _ignored⟩
    peel h as ⟨bound, bindRun⟩
    obtain ⟨en3, r'⟩ := bound
    peel h as ⟨en4, restoreSaved⟩
    have back := laws.trans (laws.of_eq (queryRestoreDiagnosticTerms restore))
      (laws.trans (queryBuildDiagnosticBacking laws buildRun)
        (laws.trans (queryExceptionBindersBacking laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bindRun)
          (laws.of_eq (queryRestoreDiagnosticTerms restoreSaved))))
    cases r' with
    | Ok err =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact back
    | Err _ =>
      peel h as ⟨failed, failRun⟩
      obtain ⟨f', en5⟩ := failed
      unwind h
      exact laws.trans back (laws.trans (laws.of_eq (queryTakeFailureTerms failRun)) (ih en5 f' out h))

include laws in
private theorem queryExceptionBacking {en : nbe.Engine} {f : nbe.Failure}
    {out : error_ast.Error error.Diagnostic × nbe.Engine}
    (h : nbe.diagnostic.exception en f = .ok out) : keeps en.t out.2.t :=
  queryExceptionLoopBacking laws en.env en.context en f out h

include laws in
private theorem queryTakeFailureBacking {en : nbe.Engine} {out : nbe.Failure × nbe.Engine}
    (h : nbe.Engine.take_failure en = .ok out) : keeps en.t out.2.t :=
  laws.of_eq (queryTakeFailureTerms (f := out.1) h)

include laws in
theorem checkerVerdictFrame {T : Type} {en : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {out : core.result.Result T (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.diagnostic.verdict en r = .ok out) : keeps en.t out.2.t := by
  let take := @queryTakeFailureBacking keeps laws
  let exc := @queryExceptionBacking keeps laws
  unfold nbe.diagnostic.verdict at h
  cases r <;> simp only at h <;> unwind h using [take, exc]
  all_goals checker_frame_return h keeps laws

include laws in
/-- Inference preserves the checker term frame through the diagnostic verdict. -/
theorem checkerInferTermFrame {en : nbe.Engine} {e : U32} {checked : Bool}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.infer_term en checked e = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨step, inferred, verdict⟩ := bind_eq_ok call
  exact laws.trans (laws.of_eq (Layered.Check.engine_infer_terms_frame (result := step.1) inferred))
    (checkerVerdictFrame laws verdict)

include laws in
private theorem checkerSortLevelFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.level_of_sort en v = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.level_of_sort at call
  obtain ⟨step, sorted, verdict⟩ := bind_eq_ok call
  exact laws.trans (laws.of_eq (engine_sort_level_terms_frame (r := step.1) sorted))
    (checkerVerdictFrame laws verdict)

include laws in
/-- Sort checking preserves the frame through both readback and universe export. -/
theorem checkerInferSortFrame {ck checked : check.Checker} {e : U32} {checkFlag : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (call : check.Checker.infer_sort ck e checkFlag = .ok (r, checked)) :
    keeps ck.en.t checked.en.t := by
  unfold check.Checker.infer_sort at call
  obtain ⟨⟨r, inferred⟩, infer, call⟩ := bind_eq_ok call
  have kept := checkerInferTermFrame laws infer
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact kept
  | Ok ty =>
    obtain ⟨⟨_, sorted⟩, sort, call⟩ := bind_eq_ok call
    have kept := laws.trans kept (checkerSortLevelFrame laws sort)
    obtain ⟨result, _, call⟩ := bind_eq_ok call
    cases result with
    | Err err =>
      cases Result.ok_injective call
      exact kept
    | Ok lv =>
      obtain ⟨⟨_, exported⟩, exportAt, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact laws.trans kept (checkerExportLevelFrame laws sorted lv (_, exported) exportAt)

end DiagnosticFrame

local macro "rec_terms_return " call:ident frame:ident law:ident : tactic =>
  `(tactic| (subst_pairs; cases Result.ok_injective $call:ident; chain_checker_term_frame $frame:ident $law:ident))

private theorem recTermsOfEq {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {a b : term.Terms} (eq : b = a) : keeps a b :=
  eq ▸ laws.sameStores rfl rfl

section
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
private theorem recursorEvalFrame {en : nbe.Engine} {e : U32}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.eval_term en e = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.eval_term at call
  obtain ⟨step, evaluated, call⟩ := bind_eq_ok call
  exact laws.trans (recTermsOfEq laws (engine_eval_terms_frame (r := step.1) evaluated))
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorWeakHeadFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.weak_head en v = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.weak_head at call
  obtain ⟨step, normalized, call⟩ := bind_eq_ok call
  exact laws.trans (recTermsOfEq laws (Layered.Check.engine_whnf_terms_frame (result := step.1) normalized))
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorReadBackFrame {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.read_back en v = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.read_back at call
  obtain ⟨step, quoted, call⟩ := bind_eq_ok call
  exact laws.trans
    (checkerQuoteFrame laws quoted)
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorTypesAgreeFrame {en : nbe.Engine} {x y : nbe.V}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (call : nbe.Engine.types_agree en x y = .ok out) : keeps en.t out.2.t := by
  unfold nbe.Engine.types_agree at call
  obtain ⟨step, compared, call⟩ := bind_eq_ok call
  exact laws.trans (recTermsOfEq laws (engine_conv_entry_terms_frame (r := step.1) compared))
    (checkerVerdictFrame laws call)

include laws in
private theorem recursorCheckerReduceFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.reduce ck e = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.reduce at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; exact laws.sameStores rfl rfl
  · obtain ⟨⟨value, mid⟩, eval, call⟩ := bind_eq_ok call
    have first := recursorEvalFrame laws eval
    cases value with
    | Err err => cases Result.ok_injective call; exact first
    | Ok value =>
      obtain ⟨⟨answer, next⟩, whnf, call⟩ := bind_eq_ok call
      have second := laws.trans first (recursorWeakHeadFrame laws whnf)
      cases answer with
      | Err err => cases Result.ok_injective call; exact second
      | Ok answer =>
        obtain ⟨⟨_, _⟩, quote, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact laws.trans second (recursorReadBackFrame laws quote)

include laws in
theorem recursorCheckerInferFrame {ck : check.Checker} {e : U32} {checked : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.infer ck e checked = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.infer nbe.Engine.infer_term at call
  simp only [Aeneas.Std.bind_assoc] at call
  obtain ⟨step, inferred, call⟩ := bind_eq_ok call
  obtain ⟨⟨verdict, mid⟩, accepted, call⟩ := bind_eq_ok call
  have first := laws.trans (recTermsOfEq laws (Layered.Check.engine_infer_terms_frame (result := step.1) inferred))
    (checkerVerdictFrame laws accepted)
  cases verdict with
  | Err err => cases Result.ok_injective call; exact first
  | Ok value =>
    obtain ⟨⟨_, _⟩, quote, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact laws.trans first (recursorReadBackFrame laws quote)

include laws in
theorem recursorCheckerDefeqFrame {ck : check.Checker} {a b : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.defeq ck a b = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.defeq at call
  obtain ⟨⟨left, mid⟩, evaluated, call⟩ := bind_eq_ok call
  have first := recursorEvalFrame laws evaluated
  cases left with
  | Err err => cases Result.ok_injective call; exact first
  | Ok left =>
    obtain ⟨⟨right, next⟩, evaluated, call⟩ := bind_eq_ok call
    have second := laws.trans first (recursorEvalFrame laws evaluated)
    cases right with
    | Err err => cases Result.ok_injective call; exact second
    | Ok right =>
      obtain ⟨⟨_, _⟩, compared, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact laws.trans second (recursorTypesAgreeFrame laws compared)

include laws in
private theorem recursorAppTermFrame {t : term.Terms} {f a : U32} {out : U32 × term.Terms}
    (call : term.Terms.app t f a = .ok out) : keeps t out.2 := laws.node call

include laws in
private theorem recursorConstantFrame {t : term.Terms} {n : U32} {ls : Slice U32} {out : U32 × term.Terms}
    (call : term.Terms.constant t n ls = .ok out) : keeps t out.2 := by
  unfold term.Terms.constant at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact laws.node call

include laws in
private theorem recursorAppsFrame {t : term.Terms} {f : U32} {args : Slice U32} {out : U32 × term.Terms}
    (call : term.Terms.apps t f args = .ok out) : keeps t out.2 := by
  have work : ∀ it a f (out : U32 × term.Terms),
      term.Terms.apps_loop it a f = .ok out → keeps a out.2 := by
    partial_induct term.Terms.apps_loop
    intro loop ih it a f out call
    obtain ⟨⟨arg, tail⟩, _, call⟩ := bind_eq_ok call
    cases arg with
    | none => cases Result.ok_injective call; exact laws.sameStores rfl rfl
    | some arg =>
      obtain ⟨⟨next, mid⟩, build, call⟩ := bind_eq_ok call
      exact laws.trans (recursorAppTermFrame laws build) (ih tail mid next out call)
  unfold term.Terms.apps at call
  obtain ⟨it, _, call⟩ := bind_eq_ok call
  exact work it t f out call

include laws in
private theorem ruleInferSortFrame {ck : check.Checker} {e : U32} {checkType : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.infer_sort ck e checkType = .ok out) : keeps ck.en.t out.2.en.t :=
  checkerInferSortFrame laws (r := out.1) call

include laws in
private theorem ruleCertifyFrame {ck : check.Checker} {e w : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.certify ck e w = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.certify at h
  let ruleInferSort := @ruleInferSortFrame keeps laws
  let queryCheckerDefeq := @recursorCheckerDefeqFrame keeps laws
  unwind h using [ruleInferSort, queryCheckerDefeq]
  all_goals rec_terms_return h keeps laws

include laws in
/-- Weak-head normalization preserves the checker term frame on every verdict. -/
theorem ruleWhnfFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.whnf ck e = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.whnf at h
  let queryCheckerReduce := @recursorCheckerReduceFrame keeps laws
  let ruleCertify := @ruleCertifyFrame keeps laws
  unwind h using [queryCheckerReduce, ruleCertify]
  all_goals rec_terms_return h keeps laws

include laws in
private theorem rulePiFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.pi ck e = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.pi at h
  let ruleWhnf := @ruleWhnfFrame keeps laws
  unwind h using [ruleWhnf]
  all_goals rec_terms_return h keeps laws

private def RuleTelescopeFrameCallback (keeps : term.Terms → term.Terms → Prop) {T : Type}
    (inst : core.ops.function.FnMut T (check.Checker × Usize × U32 × U32)
      (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker)) : Prop :=
  ∀ c ck i a b out, inst.call_mut c (ck, i, a, b) = .ok out → keeps ck.en.t out.1.2.en.t

include laws in
private theorem ruleTelescopeLoopFrame {T : Type}
    (inst : core.ops.function.FnMut T (check.Checker × Usize × U32 × U32)
      (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker))
    (callback : RuleTelescopeFrameCallback keeps inst) :
    ∀ ck c values body out, check.Checker.telescope_loop inst ck c values body = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct check.Checker.telescope_loop
  intro loop ih ck c values body out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  case Pi dom body' viewCall =>
    obtain ⟨⟨a, t⟩, substitute, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨r, mid⟩, c'⟩, call, h⟩ := bind_eq_ok h
    have first := laws.trans (laws.substMany substitute) (callback _ _ _ _ _ _ call)
    cases r with
    | Err error => cases Result.ok_injective h; exact first
    | Ok value =>
      cases value with
      | none =>
        obtain ⟨⟨_, _⟩, subst, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact laws.trans first (laws.substMany subst)
      | some x =>
        obtain ⟨values', _, h⟩ := bind_eq_ok h
        exact laws.trans first (ih mid c' values' body' out h)
  all_goals
    obtain ⟨⟨_, _⟩, subst, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact laws.substMany subst

include laws in
private theorem ruleFieldCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro c ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, c'⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  obtain ⟨⟨ty, mid⟩, strip, callback⟩ := bind_eq_ok callback
  obtain ⟨⟨e, last⟩, make, callback⟩ := bind_eq_ok callback
  cases Result.ok_injective callback
  unfold inductive.unannotated at strip
  obtain ⟨_, _, strip⟩ := bind_eq_ok strip
  obtain ⟨_, _, strip⟩ := bind_eq_ok strip
  cases Result.ok_injective strip
  have kept := checkerLocalFrame laws make
  exact kept

include laws in
private theorem ruleFieldTelescopeFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e () = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (ruleFieldCallbackFrame laws) _ _ _ _ _ h

include laws in
private theorem ruleWhnfFieldsLoopFrame :
    ∀ ck e fields ev ctx out, inductive.whnf_fields_loop ck e fields ev ctx = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.whnf_fields_loop
  intro loop ih ck e fields ev ctx out h
  let ruleFieldTelescope := @ruleFieldTelescopeFrame keeps laws
  let ruleWhnf := @ruleWhnfFrame keeps laws
  unwind h using [ruleFieldTelescope, ruleWhnf]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem ruleWhnfFieldsFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : inductive.whnf_fields ck e = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleWhnfFieldsLoopFrame laws _ _ _ _ _ _ h

include laws in
private theorem ruleParamCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro c ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, c', finish⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  obtain ⟨ps, n⟩ := c
  iterate 3 obtain ⟨_, _, callback⟩ := bind_eq_ok callback
  cases Result.ok_injective callback
  exact laws.sameStores rfl rfl

include laws in
private theorem ruleParamTelescopeFrame {ck : check.Checker} {e : U32}
    {c : inductive.RecursorApp.check_rule.closure}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e c = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (ruleParamCallbackFrame laws) _ _ _ _ _ h

include laws in
private theorem ruleInstantiateFrame {t : term.Terms} {e : U32} {ps us : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.instantiate_levels t e ps us = .ok out) :
    keeps t out.2 := laws.instantiate h

start_proof ruleAppFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {app : inductive.RecursorApp} {rule : env.Rule}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : inductive.RecursorApp.check_rule app ck rule = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold inductive.RecursorApp.check_rule at h
  peel h as ⟨ctorResult, _ctorRead⟩
  cases ctorResult
  case Err err =>
    cases Result.ok_injective h
    exact laws.sameStores rfl rfl
  case' Ok ctor =>
    cases ctorKind : ctor.kind
    case Axiom | Definition | Opaque | Inductive | Recursor | Quot =>
      simp only [ctorKind] at h
      unwind h
      rec_terms_return h keeps laws
    case' Constructor parent ctorParams ctorFields =>
      simp only [ctorKind] at h
      split at h
      · unwind h
        rec_terms_return h keeps laws
      case' isFalse =>
        split at h
        case isTrue =>
          unwind h
          rec_terms_return h keeps laws
        clear * - h laws

finish_proof ruleAppFrame := by
  let ruleInstantiate := @ruleInstantiateFrame keeps laws
  let ruleParamTelescope := @ruleParamTelescopeFrame keeps laws
  let ruleWhnfFields := @ruleWhnfFieldsFrame keeps laws
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let queryCheckerInfer := @recursorCheckerInferFrame keeps laws
  let queryCheckerDefeq := @recursorCheckerDefeqFrame keeps laws
  unwind h using [ruleInstantiate, ruleParamTelescope, ruleWhnfFields, verifierConst, verifierApps, queryApp, queryCheckerInfer, queryCheckerDefeq]
  all_goals rec_terms_return h keeps laws

include laws in
private theorem rulePreserveTypesCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro c ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, c'⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  let validation_local_backing := @checkerLocalFrame keeps laws
  unwind callback using [validation_local_backing]
  all_goals rec_terms_return callback keeps laws

include laws in
private theorem rulePreserveTypesTelescopeFrame {ck : check.Checker} {e : U32}
    {c : inductive.recursor_rules_preserve_types.closure}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e c = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (rulePreserveTypesCallbackFrame laws) _ _ _ _ _ h

private abbrev RuleTypesOut :=
  check.Checker ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)

private def ruleTypesOutTerms (out : RuleTypesOut) : term.Terms :=
  match out with
  | .inl ck | .inr (_, ck) => ck.en.t

include laws in
private theorem rulePreserveTypesLoopFrame (app : inductive.RecursorApp) :
    ∀ it ck out, inductive.recursor_rules_preserve_types_loop it ck app = .ok out →
      keeps ck.en.t (ruleTypesOutTerms out) := by
  partial_induct inductive.recursor_rules_preserve_types_loop
  intro loop ih it ck out h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact laws.sameStores rfl rfl
  | some rule =>
    obtain ⟨⟨r, mid⟩, call, h⟩ := bind_eq_ok h
    have step := ruleAppFrame laws call
    cases r with
    | Err error => cases Result.ok_injective h; exact step
    | Ok value => exact laws.trans step (ih it' mid out h)

include laws in
private theorem rulePreserveTypesLoopFrame' {it : core.slice.iter.Iter env.Rule}
    {ck : check.Checker} {app : inductive.RecursorApp} {out : RuleTypesOut}
    (h : inductive.recursor_rules_preserve_types_loop it ck app = .ok out) :
    keeps ck.en.t (ruleTypesOutTerms out) :=
  rulePreserveTypesLoopFrame laws app it ck out h

include laws in
theorem termsParamLevelsFrame {t : term.Terms} {ps : Slice U32}
    {out : alloc.vec.Vec U32 × term.Terms}
    (call : term.Terms.param_levels t ps = .ok out) : keeps t out.2 := by
  have work (base : term.Terms) : ∀ it u acc out,
      term.Universes.param_levels_loop it u acc = .ok out →
        keeps { base with u } { base with u := out.2 } := by
    partial_induct term.Universes.param_levels_loop
    intro loop ih it u acc out call
    obtain ⟨⟨item, it'⟩, _, call⟩ := bind_eq_ok call
    cases item with
    | none => cases Result.ok_injective call; exact laws.sameStores rfl rfl
    | some p =>
      obtain ⟨⟨idx, after⟩, made, call⟩ := bind_eq_ok call
      obtain ⟨acc', _, call⟩ := bind_eq_ok call
      have write : term.Terms.level { base with u } (.Param p) = .ok (idx, { base with u := after }) := by
        unfold term.Terms.level
        rw [made, bind_ok]
        rfl
      exact laws.trans (laws.level write) (ih it' after acc' out call)
  unfold term.Terms.param_levels at call
  obtain ⟨⟨_, u⟩, made, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.param_levels at made
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  exact work t _ _ _ _ made

include laws in
theorem recursorRulesPreserveTypesFrame {ck : check.Checker} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (call : inductive.recursor_rules_preserve_types ck d = .ok out) : keeps ck.en.t out.2.en.t := by
  let levels := @termsParamLevelsFrame keeps laws
  let infer := @ruleInferSortFrame keeps laws
  let telescope := @rulePreserveTypesTelescopeFrame keeps laws
  let piStep := @rulePiFrame keeps laws
  let rules := @rulePreserveTypesLoopFrame' keeps laws
  unfold inductive.recursor_rules_preserve_types at call
  cases kind : d.kind <;> simp only [kind] at call
  all_goals try exact (fail_not_ok call).elim
  obtain ⟨⟨us, t⟩, hlevels, call⟩ := bind_eq_ok call
  have kept := levels hlevels
  unwind call using [infer, telescope, piStep, rules]
  all_goals simp only [ruleTypesOutTerms] at *
  all_goals rec_terms_return call keeps laws

end

/-- Allocating parameter levels preserves the backing of the term store. -/
theorem termsParamLevelsBacking {t : term.Terms} {ps : Slice U32} {out : alloc.vec.Vec U32 × term.Terms}
    (call : term.Terms.param_levels t ps = .ok out) : TermsBackingKept t out.2 :=
  termsParamLevelsFrame checkerBackingFrame call

/-- Checking recursor rules preserves the leases and backing of the checker term store. -/
theorem recursorRulesPreserveTypesBacking {ck : check.Checker} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (call : inductive.recursor_rules_preserve_types ck d = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorRulesPreserveTypesFrame checkerBackingFrame call

theorem queryVerdictBacking {T : Type} {en : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {out : core.result.Result T (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.diagnostic.verdict en r = .ok out) : TermsBackingKept en.t out.2.t :=
  checkerVerdictFrame checkerBackingFrame h

private theorem queryQuoteBacking' {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.Engine.quote en v = .ok out) : TermsBackingKept en.t out.2.t :=
  quote_terms_backing _ _ _ h

private theorem queryNodeBacking {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} (h : term.Terms.node t node = .ok out) :
    TermsBackingKept t out.2 :=
  (terms_node_backing (e := out.1) h).2

private theorem queryAppBacking {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} (h : term.Terms.app t f a = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.app at h
  exact queryNodeBacking h

local macro "query_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  first
  | exact queryBackingRefl _
  | chain_term_backing))

theorem queryInferTermBacking {en : nbe.Engine} {e : U32} {checked : Bool}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.infer_term en checked e = .ok out) : TermsBackingKept en.t out.2.t :=
  checkerInferTermFrame checkerBackingFrame h

private theorem queryCheckerReduceBacking {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.reduce ck e = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorCheckerReduceFrame checkerBackingFrame h

private theorem queryCheckerInferBacking {ck : check.Checker} {e : U32} {checked : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.infer ck e checked = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorCheckerInferFrame checkerBackingFrame h

private theorem queryCheckerDefeqBacking {ck : check.Checker} {a b : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.defeq ck a b = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  recursorCheckerDefeqFrame checkerBackingFrame h

private theorem queryOpenBacking' {ck : check.Checker} {args : Slice U32} {n : Usize}
    {out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic) × check.Checker}
    (h : parse.query.open ck args n = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  queryOpenBacking (r := out.1) h

private theorem queryBindBacking {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker}
    (h : check.Checker.bind ck vars body lam = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  checker_bind_backing (res := out.1) h

private theorem queryAnswerBacking {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (h : parse.query.answer ck q n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at h <;>
    unwind h using [queryOpenBacking', queryCheckerReduceBacking, queryCheckerInferBacking,
      queryCheckerDefeqBacking, queryBindBacking]
  all_goals query_backing_return h

private theorem queryAnswerKeeps {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) :
    ck'.en.env = ck.en.env ∧ TermsBackingKept ck.en.t ck'.en.t :=
  ⟨congrArg NamesKey.env (queryAnswerKey run), queryAnswerBacking run⟩

private theorem verifierConstBacking {t : term.Terms} {nm : U32} {levels : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.constant t nm levels = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.constant at h
  peel h as ⟨unused, _ignored⟩
  exact queryNodeBacking h

private theorem verifierAppsBacking {t : term.Terms} {fn : U32} {args : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.apps t fn args = .ok out) :
    TermsBackingKept t out.2 := by
  have apps : ∀ it src f out, term.Terms.apps_loop it src f = .ok out →
      TermsBackingKept src out.2 := by
    partial_induct term.Terms.apps_loop
    intro loop ih it src f out h
    obtain ⟨⟨arg, it'⟩, _, h⟩ := bind_eq_ok h
    cases arg with
    | none => cases Result.ok_injective h; exact queryBackingRefl _
    | some a =>
      obtain ⟨⟨f', src'⟩, step, h⟩ := bind_eq_ok h
      exact (queryAppBacking step).trans (ih it' src' f' out h)
  unfold term.Terms.apps at h
  peel h as ⟨it, _ignored⟩
  exact apps it _ _ _ h

private theorem verifierSuccBacking {t t' : term.Terms} {l out : U32}
    (h : term.Terms.succ t l = .ok (out, t')) : TermsBackingKept t t' := by
  unfold term.Terms.succ term.Universes.succ at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  obtain ⟨i, u⟩ := step
  have leveled : term.Terms.level t (.Succ l) = .ok (i, { t with u }) := by
    simp only [term.Terms.level, call, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have kept := (terms_level_backing leveled).2
  cases Result.ok_injective h
  exact kept

private theorem validationNamedConstFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.named_const ck nm us = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold check.Checker.named_const at h
  let verifierConst := @recursorConstantFrame keeps laws
  unwind h using [verifierConst]
  all_goals rec_terms_return h keeps laws

private theorem validationSuccFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {t : term.Terms} {l : U32} {out : U32 × term.Terms}
    (h : term.Terms.succ t l = .ok out) : keeps t out.2 := by
  unfold term.Terms.succ term.Universes.succ at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  obtain ⟨i, u⟩ := step
  have leveled : term.Terms.level t (.Succ l) = .ok (i, { t with u }) := by
    simp only [term.Terms.level, call, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases Result.ok_injective h
  exact laws.level leveled

open Layered.Session.ValidateHelpers

-- Follow the reserved-name tests in ValidateMap. At each nested sum, retain the
-- outstanding return equations and the backing frame up to the common sort nodes.

start_proof validationExpectedTypeFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = .ok (r, ck')) : keeps ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : keeps ck.en.t t3 :=
    (laws.trans ((laws.trans (validationSuccFrame laws h0) (laws.node h1'))) ((laws.trans (laws.node h2') (laws.node h3'))))
  by_cases h1 : nm = toStr "False"
  · subst h1; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h1 h
  by_cases h2 : nm = toStr "True"
  · subst h2; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h2 h
  by_cases h3 : nm = toStr "Nat"
  · subst h3; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h3 h
  by_cases h4 : nm = toStr "Bool"
  · subst h4; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h4 h
  by_cases h5 : nm = toStr "True.intro"
  · subst h5; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have h := peel_str_ne h5 h
  by_cases h6 : nm = toStr "Nat.zero"
  · subst h6; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have h := peel_str_ne h6 h
  by_cases h7 : nm = toStr "Nat.succ"
  · subst h7; have h := peel_str_eq h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, ck1⟩, hnc, h⟩ := bind_eq_ok h
    have hck1 : keeps ck.en.t ck1.en.t := (laws.trans ht3 (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck1
    | Ok val =>
      obtain ⟨⟨_, ck2⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, ck3⟩, hb, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans hck1 (checkerLocalFrame laws hl))) (CheckerBindFrame.step binds hb))
  clear * - laws binds ht3 h h7

resume_proof validationExpectedTypeFrame := by
  have h := peel_str_ne h7 h
  by_cases h8 : nm = toStr "Bool.false"
  · subst h8; have h := peel_str_sum_eq h; rw [bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have h := peel_str_sum_ne h8 h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases h9 : nm = toStr "Bool.true"
  · subst h9; have hs := peel_str_eq hs; cases Result.ok_injective hs
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact (laws.trans ht3 (validationNamedConstFrame laws h))
  have hs := peel_str_ne h9 hs
  by_cases h10 : nm = toStr "Eq"
  · subst h10; have hs := peel_str_sum_eq hs; rw [bind_ok] at hs
    obtain ⟨⟨_, ck1⟩, hl1, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck2⟩, hl2, hs⟩ := bind_eq_ok hs
    have hs := peel_str_eq hs
    obtain ⟨⟨_, ck3⟩, hl3, hs⟩ := bind_eq_ok hs
    obtain ⟨_, -, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck4⟩, hb, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ((laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb))
  have hs := peel_str_sum_ne h10 hs
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  by_cases h11 : nm = toStr "Eq.refl"
  · subst h11; have hs1 := peel_str_eq hs1; cases Result.ok_injective hs1
    obtain ⟨⟨_, ck1⟩, hl1, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck2⟩, hl2, hs⟩ := bind_eq_ok hs
    have hs := peel_str_ne h10 hs
    obtain ⟨_, -, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨r0, ck3⟩, hnc, hs⟩ := bind_eq_ok hs
    have hck3 := (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, t5⟩, happs, hs⟩ := bind_eq_ok hs
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, ck4⟩, hb, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans hck3 (recursorAppsFrame laws happs))) (CheckerBindFrame.step binds hb))
  clear * - laws binds ht3 h hs hs1 h11

resume_proof validationExpectedTypeFrame := by
  have hs1 := peel_str_ne h11 hs1
  by_cases h12 : nm = toStr "Nonempty"
  · subst h12; have hs1 := peel_str_sum_eq hs1; rw [bind_ok] at hs1
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_eq hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨_, ck2⟩, hb, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (CheckerBindFrame.step binds hb))
  have hs1 := peel_str_sum_ne h12 hs1
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  by_cases h13 : nm = toStr "Nonempty.intro"
  · subst h13; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck2
    | Ok val =>
      obtain ⟨⟨_, t5⟩, happ, hs1⟩ := bind_eq_ok hs1
      have hs1 := peel_str_eq hs1
      obtain ⟨⟨_, ck3⟩, hl3, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨_, ck4⟩, hb, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans ((laws.trans hck2 (recursorAppTermFrame laws happ))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb))
  have hs2 := peel_str_ne h13 hs2
  by_cases h14 : nm = toStr "Classical.choice"
  · subst h14; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck2
    | Ok val =>
      obtain ⟨⟨_, t5⟩, happ, hs1⟩ := bind_eq_ok hs1
      have hs1 := peel_str_ne h13 hs1
      obtain ⟨⟨_, ck3⟩, hl3, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨_, ck4⟩, hb, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans ((laws.trans hck2 (recursorAppTermFrame laws happ))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb))
  clear * - laws binds ht3 h hs hs1 hs2 h14

resume_proof validationExpectedTypeFrame := by
  have hs2 := peel_str_ne h14 hs2
  by_cases h15 : nm = toStr "Iff"
  · subst h15; have hs2 := peel_str_sum_eq hs2; rw [bind_ok] at hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_eq hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck3⟩, hb, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (CheckerBindFrame.step binds hb))
  have hs2 := peel_str_sum_ne h15 hs2
  obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
  by_cases h16 : nm = toStr "Iff.intro"
  · subst h16; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, t5⟩, happs, hs2⟩ := bind_eq_ok hs2
      have hs2 := peel_str_eq hs2
      obtain ⟨⟨_, ck4⟩, hl4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck5⟩, hb5, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck6⟩, hl6, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck7⟩, hb7, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck8⟩, hl8, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck9⟩, hl9, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck10⟩, hb10, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans hck3 (recursorAppsFrame laws happs))) (checkerLocalFrame laws hl4))) (CheckerBindFrame.step binds hb5))) (checkerLocalFrame laws hl6))) (CheckerBindFrame.step binds hb7))) (checkerLocalFrame laws hl8))) (checkerLocalFrame laws hl9))) (CheckerBindFrame.step binds hb10))
  have hs3 := peel_str_ne h16 hs3
  by_cases h17 : nm = toStr "propext"
  · subst h17; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := (laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (validationNamedConstFrame laws hnc))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, t5⟩, happs, hs2⟩ := bind_eq_ok hs2
      have hs2 := peel_str_ne h16 hs2
      obtain ⟨⟨_, ck4⟩, hl4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨r1, ck5⟩, hnc1, hs2⟩ := bind_eq_ok hs2
      have hck5 := (laws.trans ((laws.trans ((laws.trans hck3 (recursorAppsFrame laws happs))) (checkerLocalFrame laws hl4))) (validationNamedConstFrame laws hnc1))
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck5
      | Ok val1 =>
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, t6⟩, happs1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, ck6⟩, hb6, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact (laws.trans ((laws.trans hck5 (recursorAppsFrame laws happs1))) (CheckerBindFrame.step binds hb6))
  clear * - laws binds ht3 h hs hs1 hs2 hs3 h17

finish_proof validationExpectedTypeFrame := by
  have hs3 := peel_str_ne h17 hs3
  by_cases h18 : nm = toStr "Quot.sound"
  · subst h18
    have hs3 := peel_str_eq hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck2⟩, hl2, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck3⟩, hl3, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck4⟩, hb4, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck5⟩, hl5, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, t4⟩, ha4, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck6⟩, hl6, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨r0, ck7⟩, hnc7, hs3⟩ := bind_eq_ok hs3
    have hck7 := (laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ((laws.trans ht3 (checkerLocalFrame laws hl1))) (checkerLocalFrame laws hl2))) (checkerLocalFrame laws hl3))) (CheckerBindFrame.step binds hb4))) (checkerLocalFrame laws hl5))) (recursorAppsFrame laws ha4))) (checkerLocalFrame laws hl6))) (validationNamedConstFrame laws hnc7))
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck7
    | Ok val =>
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨_, t5⟩, ha5, hs3⟩ := bind_eq_ok hs3
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨r1, ck8⟩, hnc8, hs3⟩ := bind_eq_ok hs3
      have hck8 := (laws.trans ((laws.trans hck7 (recursorAppsFrame laws ha5))) (validationNamedConstFrame laws hnc8))
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck8
      | Ok val1 =>
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨_, t6⟩, ha6, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨_, t7⟩, ha7, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r2, ck9⟩, hnc9, hs3⟩ := bind_eq_ok hs3
        have hck9 := (laws.trans ((laws.trans ((laws.trans hck8 (recursorAppsFrame laws ha6))) (recursorAppsFrame laws ha7))) (validationNamedConstFrame laws hnc9))
        cases r2 with
        | Err _ =>
          cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck9
        | Ok val2 =>
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨_, t8⟩, ha8, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨_, ck10⟩, hb10, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact (laws.trans ((laws.trans hck9 (recursorAppsFrame laws ha8))) (CheckerBindFrame.step binds hb10))
  · have hs3 := peel_str_ne h18 hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨p, hnc, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (laws.trans ht3 (validationNamedConstFrame laws hnc))

private theorem validationCheckSignatureFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : builtins.check_signature ck nm u ty = .ok out) : keeps ck.en.t out.2.en.t := by
  unfold builtins.check_signature at h
  obtain ⟨⟨r, ck1⟩, expected, h⟩ := bind_eq_ok h
  have kept := validationExpectedTypeFrame laws binds expected
  cases r <;> simp only at h
  all_goals unwind h
  all_goals rec_terms_return h keeps laws

private theorem validateCheckerFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {ps : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new cfg t ev ctx s ps = .ok ck) : keeps t ck.en.t :=
  laws.of_eq (checker_new_terms h)

private theorem validateIntoPartsFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {out : term.Terms × nbe.Store}
    (h : check.Checker.into_parts ck = .ok out) : keeps ck.en.t out.1 :=
  laws.of_eq (Layered.Session.into_parts_terms (s := out.2) h)

private theorem validateTakeFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {t : term.Terms} {out : term.Terms × term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault t = .ok out) : keeps t out.1 :=
  laws.of_eq (Layered.Session.mem_take_terms (z := out.2) h)

start_proof builtins_validate_frame_proof {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : keeps t out.2 := by
  unfold builtins.validate at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nm, -, h⟩ := bind_eq_ok h
  obtain ⟨quotient, -, h⟩ := bind_eq_ok h
  obtain ⟨shape, -, h⟩ := bind_eq_ok h
  obtain ⟨selected, selectRun, selectedTail⟩ := bind_eq_ok h
  cases selected
  case inr early =>
    by_cases hq : quotient = true
    · simp only [hq, ↓reduceIte] at selectRun
      cases Result.ok_injective selectRun
    · rw [ite_eq_right hq] at selectRun
      cases shape with
      | none =>
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at selectRun
        cases Result.ok_injective selectRun
        rec_terms_return selectedTail keeps laws
      | some shape =>
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at selectRun
        cases Result.ok_injective selectRun
  case' inl shape =>
    clear * - laws binds nm d shape selectedTail t ev ctx out

resume_proof builtins_validate_frame_proof := by
  dsimp only at selectedTail
  ite_split selectedTail
  case pos =>
    unwind selectedTail
    rec_terms_return selectedTail keeps laws
  ite_split selectedTail
  case pos =>
    unwind selectedTail
    rec_terms_return selectedTail keeps laws
  cases shape
  case none =>
    dsimp only at selectedTail
    obtain ⟨isQuot, -, quotTail⟩ := bind_eq_ok selectedTail
    cases isQuot <;> simp only [Bool.false_eq_true, ↓reduceIte] at quotTail
    all_goals unwind quotTail
    all_goals rec_terms_return quotTail keeps laws
  case' some reserved =>
    obtain ⟨arity, reservedShape⟩ := reserved
    change (if (d.params.len != arity) = true then _ else _) = Result.ok out at selectedTail
    ite_split selectedTail
    case pos =>
      unwind selectedTail
      rec_terms_return selectedTail keeps laws
    obtain ⟨checkedShape, shapeRun, signatureTail⟩ := bind_eq_ok selectedTail
    cases checkedShape
    case' inl pass =>
      clear * - laws binds arity signatureTail
    case' inr error =>
      cases Result.ok_injective signatureTail
      apply laws.of_eq
      clear * - reservedShape shapeRun

  swap

resume_proof builtins_validate_frame_proof := by
  dsimp only at signatureTail
  obtain ⟨levelPair, levelRun, afterLevel⟩ := bind_eq_ok signatureTail
  obtain ⟨levelTerms, u⟩ := levelPair
  have kept : keeps t levelTerms := by
    ite_split levelRun
    case pos =>
      obtain ⟨i, -, afterIndex⟩ := bind_eq_ok levelRun
      obtain ⟨levelResult, makeLevel, returnLevel⟩ := bind_eq_ok afterIndex
      obtain ⟨newLevel, store⟩ := levelResult
      cases Result.ok_injective returnLevel
      exact laws.level makeLevel
    case neg =>
      rec_terms_return levelRun keeps laws
  let checkSignature := @validationCheckSignatureFrame keeps laws binds
  let newChecker := @validateCheckerFrame keeps laws
  let intoParts := @validateIntoPartsFrame keeps laws
  let take := @validateTakeFrame keeps laws
  unwind afterLevel using [checkSignature, newChecker, intoParts, take]
  rec_terms_return afterLevel keeps laws

finish_proof builtins_validate_frame_proof := by
  cases reservedShape
  all_goals
    repeat' (first | ite_split shapeRun | unwind_step shapeRun)
  all_goals cases Result.ok_injective shapeRun
  all_goals rfl

/-- Built-in signature validation preserves any checker term frame that `bind` also preserves, on both verdicts. -/
theorem builtins_validate_frame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) (binds : CheckerBindFrame keeps) {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : keeps t out.2 :=
  builtins_validate_frame_proof laws binds h

/-- Built-in signature validation preserves the leases and backing of the caller's term store. -/
theorem builtins_validate_backing {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : TermsBackingKept t out.2 :=
  builtins_validate_frame checkerBackingFrame checkerBindBacking h

private theorem termsSubstFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {t t' : term.Terms} {body value result : U32}
    (call : term.Terms.subst t body value = .ok (result, t')) :
    keeps t t' := by
  let single := Slice.from [value] (by scalar_tac)
  apply laws.substMany (vs := single)
  change term.scope_adapter.many t body single = _
  unfold term.scope_adapter.many
  have step : Slice.index_usize single 0#usize = .ok value := rfl
  change (if (1#usize : Usize) = 1#usize then _ else _) = _
  simp only [↓reduceIte, step, bind_ok]
  exact call

private theorem unannotatedTerms {ck : check.Checker} {e : U32} {out : U32 × check.Checker}
    (h : inductive.unannotated ck e = .ok out) : out.2.en.t = ck.en.t := by
  unfold inductive.unannotated at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

theorem unannotatedFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {e : U32} {out : U32 × check.Checker}
    (call : inductive.unannotated ck e = .ok out) : keeps ck.en.t out.2.en.t :=
  laws.of_eq (unannotatedTerms call)

/-- Opening a checked local preserves the checker term frame on every verdict. -/
theorem checkedLocalFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {e : U32} {binder : Option U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.checked_local ck e binder = .ok out) :
    keeps ck.en.t out.2.en.t := by
  unfold check.Checker.checked_local at h
  obtain ⟨⟨r, en⟩, infer, h⟩ := bind_eq_ok h
  have first := checkerInferTermFrame laws infer
  cases r
  case Err =>
    cases Result.ok_injective h
    exact first
  case Ok =>
    obtain ⟨⟨_, _⟩, add, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact laws.trans first (checkerLocalFrame laws add)

private theorem paramLocalsLoopFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) :
    ∀ iter ck ty params out, inductive.param_locals_loop iter ck ty params = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.param_locals_loop
  intro loop ih iter ck ty params out run
  obtain ⟨⟨next, _⟩, _, run⟩ := bind_eq_ok run
  cases next with
  | none =>
    cases Result.ok_injective run
    exact laws.refl _
  | some _ =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨view, _, run⟩ := bind_eq_ok run
    cases view with
    | Pi _ _ =>
      obtain ⟨⟨_, mid⟩, strip, run⟩ := bind_eq_ok run
      obtain ⟨⟨verdict, checked⟩, localRun, run⟩ := bind_eq_ok run
      have kept := laws.trans (laws.of_eq (unannotatedTerms strip)) (checkedLocalFrame laws localRun)
      cases verdict with
      | Err _ =>
        cases Result.ok_injective run
        exact kept
      | Ok _ =>
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, sub, run⟩ := bind_eq_ok run
        exact laws.trans (laws.trans kept (termsSubstFrame laws sub)) (ih _ _ _ _ _ run)
    | _ =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact laws.refl _

/-- Opening parameter locals preserves any checker term frame on both verdicts. -/
theorem paramLocalsFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck : check.Checker} {ty : U32} {count : Usize} {out}
    (h : inductive.param_locals ck ty count = .ok out) : keeps ck.en.t out.2.en.t :=
  paramLocalsLoopFrame laws _ _ _ _ _ h

/-- Opening parameter locals preserves the backing of the term store on both verdicts. -/
theorem paramLocalsBacking {ck : check.Checker} {ty : U32} {count : Usize} {out}
    (h : inductive.param_locals ck ty count = .ok out) :
    TermsBackingKept ck.en.t out.2.en.t :=
  paramLocalsFrame checkerBackingFrame h

private theorem formerInferKey {ck ck' : check.Checker} {e : U32} {checked : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.infer_sort ck e checked = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.infer_sort at run
  wind_using run [engine_infer_term_keeps_key, engine_level_of_sort_keeps_key, engine_export_level_keeps_key]
  all_goals query_key_return run

private theorem formerCertifyKey {ck ck' : check.Checker} {e w : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : check.Checker.certify ck e w = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.certify at run
  wind_using run [formerInferKey, queryDefEqKey]
  all_goals query_key_return run

private theorem formerWhnfKey {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.whnf ck e = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.whnf at run
  wind_using run [queryReduceKey, formerCertifyKey]
  all_goals query_key_return run

private theorem formerCheckedKey {ck ck' : check.Checker} {e : U32} {binder : Option U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.checked_local ck e binder = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.checked_local at run
  wind_using run [engine_infer_term_keeps_key, queryCheckerLocalKey]
  all_goals query_key_return run

private theorem formerStripKey {ck : check.Checker} {e : U32} {out : U32 × check.Checker}
    (h : inductive.unannotated ck e = .ok out) : out.2.en.context = ck.en.context := by
  unfold inductive.unannotated at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

open Lean Elab Tactic Meta in
local elab "former_context" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "expected context equality {← goal.getType}"
  let mut cur := lhs
  let mut proof ← mkEqRefl lhs
  let mut steps := #[]
  for d in ← getLCtx do
    let some (ty, _, _) := (← instantiateMVars d.type).consumeMData.eq? | continue
    if ty.isConstOf ``NamesKey then
      steps := steps.push (← mkAppM ``congrArg #[mkConst ``NamesKey.context, d.toExpr])
    else if ty.isConstOf ``synthetic.Context then
      steps := steps.push d.toExpr
  for _ in [:steps.size] do
    if ← withTransparency .default (isDefEq cur rhs) then break
    for step in steps.reverse do
      let some (_, a, b) := (← instantiateMVars (← inferType step)).consumeMData.eq? | continue
      if ← withTransparency .default (isDefEq cur a) then
        proof ← mkEqTrans proof step
        cur := b
        break
  unless ← withTransparency .default (isDefEq cur rhs) do throwError "missing context step from {cur} to {rhs} via {steps}"
  goal.assign proof
  replaceMainGoal []

local macro "former_finish " frame:ident law:ident : tactic =>
  `(tactic| (
    try casesm* _ ∧ _
    constructor
    · chain_checker_term_frame $frame:ident $law:ident
    · first | trivial | former_context))

section FormerFrames
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

include laws in
private theorem formerMaxFrame {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (call : term.Terms.max t a b = .ok out) : keeps t out.2 := by
  unfold term.Terms.max term.Universes.max verified_level_store.make_max at call
  split_ifs at call
  all_goals
    first
    | (simp only [bind_ok] at call
       obtain ⟨⟨i, u⟩, step, call⟩ := bind_eq_ok call
       obtain ⟨_, _, step⟩ := bind_eq_ok step
       cases Result.ok_injective step
       cases Result.ok_injective call
       exact laws.sameStores rfl rfl)
    | (apply laws.level (node := .Max a b)
       unfold term.Terms.level term.Universes.level
       simpa only [core.option.Option.expect] using call)

include laws in
private theorem formerEnsureFrame {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.ensure_sort ck e = .ok out) : keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold check.Checker.ensure_sort at h
  let whnf := @ruleWhnfFrame keeps laws
  unwind h using [whnf, formerWhnfKey]
  all_goals (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem formerDomainCallback :
    ∀ cap (ck : check.Checker) (i : Usize) (a b : U32) out,
      core.ops.function.FnMut.call_mut
        inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        cap (ck, i, a, b) = .ok out →
        keeps ck.en.t out.1.2.en.t ∧ out.1.2.en.context = ck.en.context := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, c'⟩, callback, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
  obtain ⟨np, ps, c⟩ := cap
  dsimp only at callback
  let inferSort := @ruleInferSortFrame keeps laws
  let defeq := @recursorCheckerDefeqFrame keeps laws
  unwind callback using [inferSort, defeq, formerInferKey, queryDefEqKey]
  all_goals (cases Result.ok_injective callback; former_finish keeps laws)

include laws in
private theorem formerDomainContext :
    ∀ ck cap values body out, check.Checker.telescope_loop
      inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck cap values body = .ok out → out.2.en.context = ck.en.context := by
  partial_induct check.Checker.telescope_loop
  intro loop ih ck cap values body out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  case Pi =>
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨r, mid⟩, cap'⟩, call, h⟩ := bind_eq_ok h
    have same := (formerDomainCallback laws _ _ _ _ _ _ call).2
    cases r with
    | Err _ => cases Result.ok_injective h; exact same
    | Ok value =>
      cases value with
      | none =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact same
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact (ih _ _ _ _ _ h).trans same
  all_goals
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

include laws in
private theorem formerDomainTelescope {ck : check.Checker} {e : U32}
    {cap : inductive.check_ctor_param_domains.closure}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.telescope
      inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck e cap = .ok out) : keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context :=
  ⟨ruleTelescopeLoopFrame laws _ (fun _ _ _ _ _ _ run => (formerDomainCallback laws _ _ _ _ _ _ run).1)
    _ _ _ _ _ h, formerDomainContext laws _ _ _ _ _ h⟩

include laws in
private theorem formerDomainLoop (params : Slice U32) (np : Usize) :
    ∀ it ck out, inductive.check_ctor_param_domains_loop params it ck np = .ok out →
      keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.check_ctor_param_domains_loop
  intro loop ih it ck out h
  let telescope := @formerDomainTelescope keeps laws
  unwind h using [telescope]
  all_goals first
    | (have := ih _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem formerDomainsFrame {params : Slice U32} {np : Usize} {ctors : Slice inductive.Ctor}
    {ck : check.Checker} {out}
    (h : inductive.check_ctor_param_domains ck ctors params np = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.check_ctor_param_domains at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact formerDomainLoop laws params np _ _ _ h

include laws in
private theorem formerOpenLoop (ty : U32) (np : Usize) (first : Bool) :
    ∀ ck params head count lvl out,
      inductive.type_former_telescope_loop ck ty np first params head count lvl = .ok out →
        match out with
        | .inl p => keeps ck.en.t p.2.2.2.1.en.t ∧ p.2.2.2.1.en.context = ck.en.context
        | .inr p => keeps ck.en.t p.2.1.en.t ∧ p.2.1.en.context = ck.en.context := by
  partial_induct inductive.type_former_telescope_loop
  intro loop ih ck params head count lvl out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  all_goals try
    simp only [lift, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨laws.sameStores rfl rfl, rfl⟩
  let strip := @unannotatedFrame keeps laws
  let checked := @checkedLocalFrame keeps laws
  let inferSort := @ruleInferSortFrame keeps laws
  let defeq := @recursorCheckerDefeqFrame keeps laws
  let maxLevel := @formerMaxFrame keeps laws
  let make := @checkerLocalFrame keeps laws
  let sub := @termsSubstFrame keeps laws
  let whnf := @ruleWhnfFrame keeps laws
  obtain ⟨step, choose, h⟩ := bind_eq_ok h
  have frame : match step with
    | .inl p => keeps ck.en.t p.1.en.t ∧ p.1.en.context = ck.en.context
    | .inr p => keeps ck.en.t p.2.en.t ∧ p.2.en.context = ck.en.context := by
    unwind choose using [strip, checked, inferSort, defeq, maxLevel, make,
      formerStripKey, formerCheckedKey, formerInferKey, queryDefEqKey, queryCheckerLocalKey]
    all_goals cases Result.ok_injective choose; simp only; former_finish keeps laws
  cases step with
  | inr p =>
    obtain ⟨err, mid⟩ := p
    unwind h
    cases Result.ok_injective h; exact frame
  | inl p =>
    obtain ⟨mid, params', index', body', localId⟩ := p
    obtain ⟨pre, ctx⟩ := frame
    unwind h using [sub, whnf, formerWhnfKey]
    all_goals first
      | (have next := ih _ _ _ _ _ _ h
         cases out <;> simp only at next ⊢ <;> former_finish keeps laws)
      | (cases Result.ok_injective h; simp only; former_finish keeps laws)

include laws in
private theorem formerOpenFrame {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool}
    {params : alloc.vec.Vec U32} {out}
    (h : inductive.type_former_telescope ck ty np first params = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  unfold inductive.type_former_telescope at h
  obtain ⟨⟨r, mid⟩, whnf, h⟩ := bind_eq_ok h
  have pre := ruleWhnfFrame laws whnf
  have ctx := congrArg NamesKey.context (formerWhnfKey whnf)
  cases r with
  | Err _ => cases Result.ok_injective h; exact ⟨pre, ctx⟩
  | Ok _ =>
    obtain ⟨result, opened, h⟩ := bind_eq_ok h
    have post := formerOpenLoop laws ty np first _ _ _ _ _ _ opened
    cases result <;> cases Result.ok_injective h <;> exact ⟨laws.trans pre post.1, post.2.trans ctx⟩

include laws in
private theorem formerTypeLoop (np : Usize) :
    ∀ it ck params res indices out,
      inductive.check_type_formers_loop it ck np params res indices = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  partial_induct inductive.check_type_formers_loop
  intro loop ih it ck params res indices out h
  let inferSort := @ruleInferSortFrame keeps laws
  let telescope := @formerOpenFrame keeps laws
  let ensure := @formerEnsureFrame keeps laws
  unwind h using [inferSort, telescope, ensure, formerInferKey]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem formerTypesFrame {ck : check.Checker} {inds : Slice inductive.Ind} {np : Usize}
    {params : alloc.vec.Vec U32} {out}
    (h : inductive.check_type_formers ck inds np params = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  unfold inductive.check_type_formers at h
  iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact formerTypeLoop laws np _ _ _ _ _ _ h

include laws in
/-- Checking the type formers and constructor parameter domains preserves the checker
term frame and context on both successful and rejected declarations. -/
theorem checkFormersAndDomainsFrame {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32} {out}
    (h : inductive.check_formers_and_domains ck inds ctors np params = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  unfold inductive.check_formers_and_domains at h
  let types := @formerTypesFrame keeps laws
  let domains := @formerDomainsFrame keeps laws
  unwind h using [types, domains]
  all_goals (cases Result.ok_injective h; former_finish keeps laws)

end FormerFrames

section RecursorFrames
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
  (binds : CheckerBindFrame keeps)

include laws binds in
private theorem recursorRuleLoopFrame (self : inductive.Recursors) :
    ∀ iter ck ihs out, inductive.Recursors.rule_loop self iter ck ihs = .ok out →
      keeps ck.en.t out.1.en.t := by
  partial_induct inductive.Recursors.rule_loop
  intro loop ih iter ck ihs out h
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  unwind h using [verifierConst, verifierApps, queryApp, queryBind]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem recursorRuleLoopFrame' {self : inductive.Recursors} {iter} {ck : check.Checker}
    {ihs : alloc.vec.Vec U32} {out : check.Checker × alloc.vec.Vec U32}
    (h : inductive.Recursors.rule_loop self iter ck ihs = .ok out) : keeps ck.en.t out.1.en.t :=
  recursorRuleLoopFrame laws binds self _ _ _ _ h

include laws binds in
private theorem recursorRuleFrame {self : inductive.Recursors} {ck : check.Checker}
    {ctor minor : U32} {fields : Slice U32} {recursive} {out : env.Rule × check.Checker}
    (h : inductive.Recursors.rule self ck ctor fields recursive minor = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.Recursors.rule.eq_def] at h
  let ruleLoop := @recursorRuleLoopFrame' keeps laws binds
  let verifierApps := @recursorAppsFrame keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  unwind h using [ruleLoop, verifierApps, queryBind]
  rec_terms_return h keeps laws

include laws binds in
private theorem recursorRulesLoopFrame (self : inductive.Recursors) (flag : Bool)
    (owner : U32) (first : Usize) :
    ∀ iter ck rules out,
      inductive.Recursors.rules_loop self iter flag ck owner first rules = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.Recursors.rules_loop
  intro loop ih iter ck rules out h
  let rule := @recursorRuleFrame keeps laws binds
  unwind h using [rule]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem recursorRulesFrame {self : inductive.Recursors} {ck : check.Checker}
    {owner : U32} {ctors : Slice inductive.Ctor} {args} {first : Usize}
    {out : alloc.vec.Vec env.Rule × check.Checker}
    (h : inductive.Recursors.rules self ck owner ctors args first = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.Recursors.rules.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact recursorRulesLoopFrame laws binds _ _ _ _ _ _ _ _ h

include laws binds in
private theorem recursorDeclsLoopFrame (self : inductive.Recursors)
    (inds : Slice inductive.Ind) (infos : Slice inductive.Info)
    (ctors : Slice inductive.Ctor) (args : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))) (flag : Bool) :
    ∀ iter ck decls minor out,
      inductive.Recursors.declarations_loop self inds infos ctors args iter flag ck decls minor =
        .ok out → keeps ck.en.t out.2.en.t := by
  partial_induct inductive.Recursors.declarations_loop
  intro loop ih iter ck decls minor out h
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  let rules := @recursorRulesFrame keeps laws binds
  unwind h using [verifierApps, queryApp, queryBind, rules]
  all_goals first
    | (have := ih _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem recursorDeclsFrame {self : inductive.Recursors} {ck : check.Checker}
    {inds : Slice inductive.Ind} {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor}
    {args} {out : alloc.vec.Vec env.Decl × check.Checker}
    (h : inductive.Recursors.declarations self ck inds infos ctors args = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.Recursors.declarations.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact recursorDeclsLoopFrame laws binds _ _ _ _ _ _ _ _ _ _ _ h

include laws in
private theorem binderLocalsLoopFrame :
    ∀ iter ck ty locals out, inductive.binder_locals_loop iter ck ty locals = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.binder_locals_loop
  intro loop ih iter ck ty locals out h
  let rulePi := @rulePiFrame keeps laws
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  let termsSubst := @termsSubstFrame keeps laws
  unwind h using [rulePi, unannotated, checkedLocal, termsSubst]
  all_goals first
    | (have := ih _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem binderLocalsFrame {ck : check.Checker} {ty : U32} {count : Usize} {out}
    (h : inductive.binder_locals ck ty count = .ok out) : keeps ck.en.t out.2.en.t :=
  binderLocalsLoopFrame laws _ _ _ _ _ h

include laws in
private theorem instantiatePisLoopFrame :
    ∀ iter ck ty out, inductive.instantiate_pis_loop iter ck ty = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.instantiate_pis_loop
  intro loop ih iter ck ty out h
  let rulePi := @rulePiFrame keeps laws
  let termsSubst := @termsSubstFrame keeps laws
  unwind h using [rulePi, termsSubst]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem instantiatePisFrame {ck : check.Checker} {ty : U32} {vals : Slice U32} {out}
    (h : inductive.instantiate_pis ck ty vals = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.instantiate_pis.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact instantiatePisLoopFrame laws _ _ _ _ h

include laws in
private theorem indexLocalsLoopFrame :
    ∀ ck ty indices ev ctx out, inductive.index_locals_loop ck ty indices ev ctx = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.index_locals_loop
  intro loop ih ck ty indices ev ctx out h
  let ruleWhnf := @ruleWhnfFrame keeps laws
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  let termsSubst := @termsSubstFrame keeps laws
  unwind h using [ruleWhnf, unannotated, checkedLocal, termsSubst]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws in
private theorem indexLocalsFrame {ck : check.Checker} {ty : U32} {out}
    (h : inductive.index_locals ck ty = .ok out) : keeps ck.en.t out.2.en.t :=
  indexLocalsLoopFrame laws _ _ _ _ _ _ h

include laws binds in
private theorem motiveInfoFrame {ck : check.Checker} {ind : inductive.Ind}
    {params levels : Slice U32} {elim : U32} {out}
    (h : inductive.motive_info ck ind params levels elim = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.motive_info.eq_def] at h
  let instantiatePis := @instantiatePisFrame keeps laws
  let indexLocals := @indexLocalsFrame keeps laws
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  let queryNode := @CheckerTermFrame.node keeps laws
  let queryBind := @CheckerBindFrame.step keeps binds
  unwind h using [instantiatePis, indexLocals, verifierConst, verifierApps, checkedLocal, queryNode,
    queryBind]
  all_goals rec_terms_return h keeps laws

include laws binds in
private theorem motiveInfosLoopFrame (params levels : Slice U32) (elim : U32) :
    ∀ iter ck infos out, inductive.motive_infos_loop params levels iter ck elim infos = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.motive_infos_loop
  intro loop ih iter ck infos out h
  let motiveInfo := @motiveInfoFrame keeps laws binds
  unwind h using [motiveInfo]
  all_goals first
    | (have := ih _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem motiveInfosFrame {ck : check.Checker} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {elim : U32} {out}
    (h : inductive.motive_infos ck inds params levels elim = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.motive_infos.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact motiveInfosLoopFrame laws binds _ _ _ _ _ _ _ h

include laws in
private theorem ctorParamsCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, cap'⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  erw [inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at call
  unwind call
  rec_terms_return call keeps laws

include laws in
private theorem ctorFieldsCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, cap'⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  erw [inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at call
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  unwind call using [unannotated, checkedLocal]
  all_goals rec_terms_return call keeps laws

include laws in
private theorem minorCallbackFrame : RuleTelescopeFrameCallback keeps
    inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic := by
  intro cap ck i a b out h
  change (_ >>= _) = _ at h
  obtain ⟨⟨r, finish, cap'⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  erw [inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at call
  let unannotated := @unannotatedFrame keeps laws
  let checkedLocal := @checkedLocalFrame keeps laws
  unwind call using [unannotated, checkedLocal]
  all_goals rec_terms_return call keeps laws

include laws in
/-- Opening constructor parameters and fields preserves the checker term frame. -/
theorem ctorFieldsFrame {ck : check.Checker} {ctor : inductive.Ctor}
    {params : Slice U32} {out}
    (h : inductive.ctor_fields ck ctor params = .ok out) : keeps ck.en.t out.2.en.t := by
  rw [inductive.ctor_fields.eq_def] at h
  obtain ⟨⟨r, mid⟩, call, h⟩ := bind_eq_ok h
  have kept := ruleTelescopeLoopFrame laws _ (ctorParamsCallbackFrame laws) _ _ _ _ _ call
  cases r with
  | Err err => cases Result.ok_injective h; exact kept
  | Ok val =>
    obtain ⟨ps, ty⟩ := val
    change (if alloc.vec.Vec.len ps < Slice.len params then _ else _) = _ at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact kept
    · exact laws.trans kept (ruleTelescopeLoopFrame laws _ (ctorFieldsCallbackFrame laws) _ _ _ _ _ h)

include laws in
private theorem minorTelescopeFrame {ck : check.Checker} {shape : U32}
    {opened : inductive.minor_premise.closure} {out}
    (h : check.Checker.telescope
      inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      ck shape opened = .ok out) : keeps ck.en.t out.2.en.t :=
  ruleTelescopeLoopFrame laws _ (minorCallbackFrame laws) _ _ _ _ _ h

include laws in
private theorem indAppFrame {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {out}
    (h : inductive.ind_app ck e inds params levels = .ok out) : keeps ck.en.t out.2.en.t :=
  laws.of_eq (congrArg (fun c : check.Checker => c.en.t)
    (Layered.Check.ind_app_checker (o := out.1) h))

private abbrev MinorEntry := U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32
private abbrev MinorOut :=
  (core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec MinorEntry)
    (error_ast.Error error.Diagnostic) × check.Checker) ⊕
      (U32 × alloc.vec.Vec MinorEntry × check.Checker)

private def minorOutTerms (out : MinorOut) : term.Terms :=
  match out with
  | .inl (_, ck) | .inr (_, _, ck) => ck.en.t

include laws binds in
private theorem minorPremiseLoopFrame (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ ck ctor fields ret idx indices cf cv cv1 mt mt1 ihs recs opened slice iter i msg
      packed extra metas ev ctx packed' extra' metas' ev' ctx' out,
      inductive.minor_premise_loop inds params levels motives ck ctor fields ret idx indices cf cv cv1 mt
        mt1 ihs recs opened slice iter i msg packed extra metas ev ctx packed' extra' metas' ev' ctx' = .ok out →
        keeps ck.en.t (minorOutTerms out) := by
  partial_induct inductive.minor_premise_loop
  intro loop ih ck ctor fields ret idx indices cf cv cv1 mt mt1 ihs recs opened slice iter i msg
    packed extra metas ev ctx packed' extra' metas' ev' ctx' out h
  let queryBind := @CheckerBindFrame.step keeps binds
  let checkedLocal := @checkedLocalFrame keeps laws
  let minorTelescope := @minorTelescopeFrame keeps laws
  let indApp := @indAppFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  unwind h using [queryBind, checkedLocal, minorTelescope, indApp, verifierApps, queryApp]
  all_goals first
    | (have := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h;
        chain_checker_term_frame keeps laws)
    | (subst_pairs; cases Result.ok_injective h; simp only [minorOutTerms];
        chain_checker_term_frame keeps laws)

include laws binds in
private theorem minorPremiseLoopFrame' {inds params levels motives ck ctor fields ret idx indices
    cf cv cv1 mt mt1 ihs recs opened slice iter i msg packed extra metas ev ctx packed' extra' metas' ev' ctx' out}
    (h : inductive.minor_premise_loop inds params levels motives ck ctor fields ret idx indices cf cv cv1 mt
      mt1 ihs recs opened slice iter i msg packed extra metas ev ctx packed' extra' metas' ev' ctx' = .ok out) :
    keeps ck.en.t (minorOutTerms out) :=
  minorPremiseLoopFrame laws binds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

include laws binds in
private theorem minorPremiseFrame {ck : check.Checker} {ctor : inductive.Ctor}
    {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} {out}
    (h : inductive.minor_premise ck ctor shapes inds params levels motives = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.minor_premise.eq_def] at h
  let ctorFields := @ctorFieldsFrame keeps laws
  let indApp := @indAppFrame keeps laws
  let verifierConst := @recursorConstantFrame keeps laws
  let verifierApps := @recursorAppsFrame keeps laws
  let queryApp := @recursorAppTermFrame keeps laws
  let minorLoop := @minorPremiseLoopFrame' keeps laws binds
  unwind h using [ctorFields, indApp, verifierConst, verifierApps, queryApp, minorLoop]
  all_goals
    subst_pairs
    cases Result.ok_injective h
    simp only [minorOutTerms] at *
    chain_checker_term_frame keeps laws

include laws binds in
private theorem minorPremisesLoopFrame (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ iter ck minors args out,
      inductive.minor_premises_loop inds params levels motives iter ck minors args = .ok out →
      keeps ck.en.t out.2.en.t := by
  partial_induct inductive.minor_premises_loop
  intro loop ih iter ck minors args out h
  let minorPremise := @minorPremiseFrame keeps laws binds
  unwind h using [minorPremise]
  all_goals first
    | (have := ih _ _ _ _ _ h; chain_checker_term_frame keeps laws)
    | rec_terms_return h keeps laws

include laws binds in
private theorem minorPremisesFrame {ck : check.Checker} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} {out}
    (h : inductive.minor_premises ck ctors shapes inds params levels motives = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.minor_premises.eq_def] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact minorPremisesLoopFrame laws binds _ _ _ _ _ _ _ _ _ h

include laws binds in
/-- Recursor generation preserves any checker term frame that `bind` also preserves, on every
returned verdict. -/
theorem recursorDeclarationsFrame {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {flag : Bool} {elim : U32} {out}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels flag elim = .ok out) :
    keeps ck.en.t out.2.en.t := by
  rw [inductive.recursor_declarations.eq_def] at h
  let termsParamLevels := @termsParamLevelsFrame keeps laws
  let binderLocals := @binderLocalsFrame keeps laws
  let motiveInfos := @motiveInfosFrame keeps laws binds
  let minorPremises := @minorPremisesFrame keeps laws binds
  let recursorDecls := @recursorDeclsFrame keeps laws binds
  unwind h using [termsParamLevels, binderLocals, motiveInfos, minorPremises, recursorDecls]
  all_goals rec_terms_return h keeps laws

end RecursorFrames

/-- Both tail exits keep the checker. The early exit carries an error. -/
theorem checkCtorTailChecker (inds : Slice inductive.Ind) :
    ∀ (ck : check.Checker) (c : inductive.Ctor) (result : U32) (fields : inductive.Fields) (np : Usize)
      (reflexive : Bool) (rf opened : alloc.vec.Vec U32) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
      (values : alloc.vec.Vec U32) (ty : U32) (count idx : Usize) (indices : alloc.vec.Vec U32)
      (iter : core.slice.iter.Iter U32) (i : inductive.Ind) (s : Slice scope_backend.PackedNode)
      (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta) (e : env.Environment) (c1 : synthetic.Context)
      (s3 : Slice scope_backend.PackedNode) (s4 : Slice (Array U32 2#usize)) (s5 : Slice env.DeclMeta)
      (e1 : env.Environment) (c2 : synthetic.Context) (out : (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize)))
        (error_ast.Error error.Diagnostic) × check.Checker) ⊕ (Bool × check.Checker)),
      inductive.check_ctor_loop inds ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2 = .ok out →
        match out with
        | .inl (r, ck') => ck' = ck ∧ ∃ err, r = .Err err
        | .inr (_, ck') => ck' = ck := by
  partial_induct inductive.check_ctor_loop
  intro loop ih ck c result fields np reflexive rf opened shapes values ty count idx indices iter i s s1 s2 e c1
    s3 s4 s5 e1 c2 out call
  obtain ⟨⟨next, nextIt⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨branch, branchCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases branch with
  | inl result =>
    cases Result.ok_injective call
    unwind branchCall
    all_goals cases Result.ok_injective branchCall
    all_goals exact ⟨rfl, _, rfl⟩
  | inr sum =>
    cases sum with
    | inl args =>
      have same : args.1 = ck := by
        unwind branchCall
        all_goals cases Result.ok_injective branchCall
        rfl
      obtain ⟨nextCk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := args
      dsimp only at same
      subst nextCk
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
    | inr pair =>
      cases Result.ok_injective call
      unwind branchCall
      all_goals cases Result.ok_injective branchCall
      rfl

/-- Discard the intermediate values of three successful binds, retaining the final call. -/
theorem bind_drop3 {α₁ α₂ α₃ β : Type} {a : Result α₁}
    {f₂ : α₁ → Result α₂} {f₃ : α₁ → α₂ → Result α₃}
    {k : α₁ → α₂ → α₃ → Result β} {v : β}
    (h : (a >>= fun x₁ => f₂ x₁ >>= fun x₂ => f₃ x₁ x₂ >>= fun x₃ => k x₁ x₂ x₃) = .ok v) :
    ∃ x₁ x₂ x₃, k x₁ x₂ x₃ = .ok v := by
  obtain ⟨x₁, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨x₂, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨x₃, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact ⟨x₁, x₂, x₃, h⟩

private theorem positiveExposeHeadFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck ck' : check.Checker} {e : U32} {res : Option U32}
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ keeps ck.en.t ck'.en.t := by
  have noExp : (none, ck) = (res, ck') →
      ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ keeps ck.en.t ck'.en.t := by
    intro h
    cases (Prod.mk.inj h).2
    exact ⟨rfl, laws.sameStores rfl rfl⟩
  unfold inductive.expose_head at hcall
  obtain ⟨⟨head, args⟩, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨store, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨view, _, hcall⟩ := bind_eq_ok hcall
  cases view with
  | Const nm empty =>
    obtain ⟨hidden, _, hcall⟩ := bind_eq_ok hcall
    cases hidden
    case true => exact noExp (Result.ok_injective hcall)
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨o, _, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact noExp (Result.ok_injective hcall)
    | some val =>
      obtain ⟨d0, _, hcall⟩ := bind_eq_ok hcall
      cases hkd : d0.kind with
      | Definition _ _ =>
        rw [hkd] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨d1, _, hcall⟩ := bind_eq_ok hcall
        by_cases h1 : d1.unsafe_ = true
        · simp only [h1, ↓reduceIte] at hcall
          exact noExp (Result.ok_injective hcall)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcall
          obtain ⟨d2, _, hcall⟩ := bind_eq_ok hcall
          by_cases h2 : d2.«partial» = true
          · simp only [h2, ↓reduceIte] at hcall
            exact noExp (Result.ok_injective hcall)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcall
            obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
            obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
            split at hcall
            · exact noExp (Result.ok_injective hcall)
            · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨_, mid⟩, hinst, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨_, t2⟩, happs, hcall⟩ := bind_eq_ok hcall
              cases (Prod.mk.inj (Result.ok_injective hcall)).2
              exact ⟨rfl, laws.trans (laws.instantiate hinst) (recursorAppsFrame laws happs)⟩
      | _ =>
        rw [hkd] at hcall
        exact noExp (Result.ok_injective hcall)
  | Lam _ _ =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨first, _, hcall⟩ := bind_eq_ok hcall
    cases first with
    | none => exact noExp (Result.ok_injective hcall)
    | some _ =>
      obtain ⟨⟨_, _⟩, hsub, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨_, _⟩, happs, hcall⟩ := bind_eq_ok hcall
      cases (Prod.mk.inj (Result.ok_injective hcall)).2
      exact ⟨rfl, laws.trans (termsSubstFrame laws hsub) (recursorAppsFrame laws happs)⟩
  | Let _ _ _ =>
    obtain ⟨⟨_, _⟩, hsub, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨_, _⟩, happs, hcall⟩ := bind_eq_ok hcall
    cases (Prod.mk.inj (Result.ok_injective hcall)).2
    exact ⟨rfl, laws.trans (termsSubstFrame laws hsub) (recursorAppsFrame laws happs)⟩
  | _ => exact noExp (Result.ok_injective hcall)

private theorem positiveExposeHeadCtx {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) {ck ck' : check.Checker} {e : U32} {res : Option U32}
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    ck'.en.context = ck.en.context := by
  have eq := (positiveExposeHeadFrame laws hcall).1
  rw [eq]

private theorem positiveCheckedCtx {ck ck' : check.Checker} {e : U32} {binder : Option U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.checked_local ck e binder = .ok (r, ck')) :
    ck'.en.context = ck.en.context := by
  have h := congrArg NamesKey.context (formerCheckedKey run)
  simpa [NamesKey.of] using h

private theorem positiveLoopFrame {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps)
    (inds : Slice inductive.Ind) (params levels earlier : Slice U32)
    (arg : U32 × Usize) (names : alloc.vec.Vec U32) :
    ∀ (ck : check.Checker) (e : U32) (xs : alloc.vec.Vec U32) out,
      inductive.positive_loop inds params levels earlier ck e xs arg names = .ok out →
      keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.positive_loop
  intro loop ih ck e xs out call
  obtain ⟨occurs, _, call⟩ := bind_eq_ok call
  obtain ⟨first, select, call⟩ := bind_eq_ok call
  have firstShape : match first with
      | .inl _ => True
      | .inr p => p.2 = ck ∧ p.1 = .Ok none := by
    split at select
    · cases Result.ok_injective select; trivial
    · iterate 2 obtain ⟨_, _, select⟩ := bind_eq_ok select
      split at select <;> cases Result.ok_injective select <;> first | exact ⟨rfl, rfl⟩ | trivial
  cases first with
  | inr out' =>
    cases Result.ok_injective call
    obtain ⟨same, _⟩ := firstShape
    rw [same]
    exact ⟨laws.refl _, rfl⟩
  | inl u =>
    obtain ⟨⟨contractum, mid⟩, expose, call⟩ := bind_eq_ok call
    have hmidKeep : keeps ck.en.t mid.en.t := (positiveExposeHeadFrame laws expose).2
    have hmidCtx : mid.en.context = ck.en.context := positiveExposeHeadCtx laws expose
    obtain ⟨branch, choose, call⟩ := bind_eq_ok call
    have frame : match branch with
        | .inl p => keeps mid.en.t p.1.en.t ∧ p.1.en.context = mid.en.context
        | .inr p => keeps mid.en.t p.2.en.t ∧ p.2.en.context = mid.en.context := by
      cases contractum with
      | some head =>
        obtain ⟨⟨r, budget⟩, _, choose⟩ := bind_eq_ok choose
        cases r with
        | Err error =>
          cases Result.ok_injective choose
          exact ⟨laws.sameStores rfl rfl, rfl⟩
        | Ok value =>
          cases Result.ok_injective choose
          exact ⟨laws.sameStores rfl rfl, rfl⟩
      | none =>
        obtain ⟨store, deref, choose⟩ := bind_eq_ok choose
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
        cases Result.ok_injective deref
        obtain ⟨view, read, choose⟩ := bind_eq_ok choose
        by_cases hpi : ∃ a b, view = .Pi a b
        · obtain ⟨a, b, rfl⟩ := hpi
          obtain ⟨_, _, choose⟩ := bind_eq_ok choose
          split at choose
          · simp only [lift, bind_ok] at choose
            obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
            obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
            obtain ⟨_, _, choose⟩ := bind_eq_ok choose
            obtain ⟨_, _, choose⟩ := bind_eq_ok choose
            cases Result.ok_injective choose
            exact ⟨laws.refl _, rfl⟩
          · obtain ⟨r, _, choose⟩ := bind_eq_ok choose
            cases r with
            | Err error =>
              cases Result.ok_injective choose
              exact ⟨laws.refl _, rfl⟩
            | Ok done =>
              obtain ⟨⟨domain, ck1⟩, unannotated, choose⟩ := bind_eq_ok choose
              obtain ⟨⟨localR, ck2⟩, create, choose⟩ := bind_eq_ok choose
              have kept12 : keeps mid.en.t ck2.en.t :=
                laws.trans (unannotatedFrame laws unannotated) (checkedLocalFrame laws create)
              have ctx12 : ck2.en.context = mid.en.context :=
                (positiveCheckedCtx create).trans (formerStripKey unannotated)
              cases localR with
              | Err error =>
                cases Result.ok_injective choose
                exact ⟨kept12, ctx12⟩
              | Ok value =>
                obtain ⟨_, push, choose⟩ := bind_eq_ok choose
                obtain ⟨⟨term, store⟩, substitute, choose⟩ := bind_eq_ok choose
                cases Result.ok_injective choose
                refine ⟨laws.trans kept12 (termsSubstFrame laws substitute), ?_⟩
                simpa using ctx12
        · split at choose
          · exact (hpi ⟨_, _, rfl⟩).elim
          obtain ⟨⟨app, after⟩, indApp, choose⟩ := bind_eq_ok choose
          have hck1 : after = mid := Layered.Check.ind_app_checker (o := app) indApp
          subst after
          dsimp! only at choose
          split at choose
          · obtain ⟨r, _, choose⟩ := bind_eq_ok choose
            cases r with
            | Err error => cases Result.ok_injective choose; exact ⟨laws.refl _, rfl⟩
            | Ok done => cases Result.ok_injective choose; exact ⟨laws.refl _, rfl⟩
          · obtain ⟨_, _, choose⟩ := bind_eq_ok choose
            split at choose
            · simp only [lift, bind_ok] at choose
              obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
              obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
              obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
              cases Result.ok_injective choose
              exact ⟨laws.refl _, rfl⟩
            · split at choose
              · simp only [lift, bind_ok] at choose
                obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                cases Result.ok_injective choose
                exact ⟨laws.refl _, rfl⟩
              · obtain ⟨r, _, choose⟩ := bind_eq_ok choose
                cases r with
                | Err error =>
                  cases Result.ok_injective choose
                  exact ⟨laws.refl _, rfl⟩
                | Ok done =>
                  simp only [lift, bind_ok] at choose
                  obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                  obtain ⟨_, _, _, choose⟩ := bind_drop3 choose
                  obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                  obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                  cases Result.ok_injective choose
                  exact ⟨laws.refl _, rfl⟩
    cases branch with
    | inr out' =>
      cases Result.ok_injective call
      exact ⟨laws.trans hmidKeep frame.1, frame.2.trans hmidCtx⟩
    | inl p =>
      obtain ⟨next, nextExpr, values⟩ := p
      have total : keeps ck.en.t next.en.t := laws.trans hmidKeep frame.1
      have totalCtx : next.en.context = ck.en.context := frame.2.trans hmidCtx
      obtain ⟨tail, tailCtx⟩ := ih next nextExpr values out call
      exact ⟨laws.trans total tail, tailCtx.trans totalCtx⟩

private theorem positiveFrame {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels earlier : Slice U32}
    {xs : alloc.vec.Vec U32} {arg : U32 × Usize} {out}
    (h : inductive.positive ck e inds params levels earlier xs arg = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.positive at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact positiveLoopFrame laws inds params levels earlier arg _ ck e xs out h

section CtorFrames
variable {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)

private theorem ctorIndAppContext {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {out} (h : inductive.ind_app ck e inds params levels = .ok out) :
    out.2.en.context = ck.en.context :=
  congrArg (fun c : check.Checker => c.en.context) (Layered.Check.ind_app_checker (o := out.1) h)

include laws in
private theorem ctorRecursiveLoop (inds : Slice inductive.Ind) (params levels : Slice U32) :
    ∀ ck e xs ev ctx out, inductive.recursive_argument_loop inds params levels ck e xs ev ctx = .ok out →
      keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.recursive_argument_loop
  intro loop ih ck e xs ev ctx out h
  let whnf := @ruleWhnfFrame keeps laws
  let strip := @unannotatedFrame keeps laws
  let checked := @checkedLocalFrame keeps laws
  let subst := @termsSubstFrame keeps laws
  let app := @indAppFrame keeps laws
  unwind h using [whnf, strip, checked, subst, app, formerWhnfKey, formerStripKey, formerCheckedKey, ctorIndAppContext]
  all_goals first
    | (have := ih _ _ _ _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem ctorRecursiveFrame {ck : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {out} (h : inductive.recursive_argument ck e inds params levels = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context :=
  ctorRecursiveLoop laws inds params levels _ _ _ _ _ _ h

variable (binds : CheckerBindFrame keeps)

include laws in
private theorem ctorParamFrame :
    ∀ c i s c1 v i1 f s1 s2 v1 s3 b v2 ck count a out,
      CtorStep.parameter c i s c1 v i1 f s1 s2 v1 s3 b v2 ck count a = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  intro c i s c1 v i1 f s1 s2 v1 s3 b v2 ck count a out h
  unfold CtorStep.parameter at h
  let inferSort := @ruleInferSortFrame keeps laws
  let defeq := @recursorCheckerDefeqFrame keeps laws
  unwind h using [inferSort, defeq, formerInferKey, queryDefEqKey]
  all_goals (cases Result.ok_injective h; former_finish keeps laws)

include laws in
private theorem ctorShapeFrame :
    ∀ c i s c1 v i1 f s1 s2 v1 s3 b v2 count a ck out,
      CtorStep.fieldShape c i s c1 v i1 f s1 s2 v1 s3 b v2 count a ck = .ok out →
        match out with
        | .inl (_, _, mid, _) => keeps ck.en.t mid.en.t ∧ mid.en.context = ck.en.context
        | .inr (_, mid, _) => keeps ck.en.t mid.en.t ∧ mid.en.context = ck.en.context := by
  intro c i s c1 v i1 f s1 s2 v1 s3 b v2 count a ck out h
  unfold CtorStep.fieldShape at h
  let recursive := @ctorRecursiveFrame keeps laws
  let positive := @positiveFrame keeps laws
  unwind h using [recursive, positive]
  all_goals (cases Result.ok_injective h; dsimp only; former_finish keeps laws)

include laws binds in
private theorem ctorFieldFrame :
    ∀ c i s c1 v i1 f s1 s2 v1 s3 b v2 ck count a binder out,
      CtorStep.field c i s c1 v i1 f s1 s2 v1 s3 b v2 ck count a binder = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  intro c i s c1 v i1 f s1 s2 v1 s3 b v2 ck count a binder out h
  rw [CtorStep.fieldSplit] at h
  obtain ⟨⟨r, mid⟩, infer, h⟩ := bind_eq_ok h
  have pre := ruleInferSortFrame laws infer
  have key := formerInferKey infer
  cases r with
  | Err _ => cases Result.ok_injective h; former_finish keeps laws
  | Ok _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨branch, chose, h⟩ := bind_eq_ok h
    cases branch with
    | inr _ =>
      cases Result.ok_injective h
      unwind chose
      all_goals cases Result.ok_injective chose
      former_finish keeps laws
    | inl _ =>
      obtain ⟨status, select, h⟩ := bind_eq_ok h
      have step := ctorShapeFrame laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ select
      cases status with
      | inr failure =>
        obtain ⟨_, _, _⟩ := failure
        cases Result.ok_injective h
        dsimp only at step
        former_finish keeps laws
      | inl success =>
        obtain ⟨_, _, _, _⟩ := success
        dsimp only at step
        iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, strip, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, localRun, h⟩ := bind_eq_ok h
        have clean := unannotatedFrame laws strip
        have ctx := formerStripKey strip
        have loc := checkerLocalFrame laws localRun
        have lk := queryCheckerLocalKey localRun
        let bindStep := @CheckerBindFrame.step keeps binds
        unwind h using [bindStep, queryBindKey]
        all_goals (cases Result.ok_injective h; former_finish keeps laws)

include laws binds in
private theorem ctorCallbackTerms {cap : inductive.check_ctor.closure} {ck : check.Checker}
    {i : Usize} {a b : U32} {out}
    (h : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cap (ck, i, a, b) = .ok out) :
    keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  rw [CtorStep.split] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := cap
  dsimp! only at h
  split at h
  · exact ctorParamFrame laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · exact ctorFieldFrame laws binds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

include laws binds in
private theorem ctorTeleTerms :
    ∀ k0 k1 k2 k3 ck cap xs body out,
      check.Checker.telescope01check_ctorclosure_loop k0 k1 k2 k3 ck cap xs body = .ok out →
        keeps ck.en.t out.2.1.en.t ∧ out.2.1.en.context = ck.en.context := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro loop ih k0 k1 k2 k3 ck cap xs body out h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  cases view
  case Pi =>
    obtain ⟨⟨_, _⟩, sub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, mid, _⟩, call, h⟩ := bind_eq_ok h
    obtain ⟨step, same⟩ := ctorCallbackTerms laws binds call
    have grow := laws.trans (laws.substMany sub) step
    cases r with
    | Err _ => cases Result.ok_injective h; exact ⟨grow, same⟩
    | Ok value =>
      cases value with
      | none =>
        obtain ⟨⟨_, _⟩, tail, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨laws.trans grow (laws.substMany tail), same⟩
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rest, ctx⟩ := ih _ _ _ _ _ _ _ _ _ h
        exact ⟨laws.trans grow rest, ctx.trans same⟩
  all_goals
    obtain ⟨⟨_, _⟩, sub, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨laws.substMany sub, rfl⟩

include laws binds in
private theorem ctorSingleTerms {ck : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {res : U32} {fields : inductive.Fields} {out}
    (h : inductive.check_ctor ck c inds params levels res names fields = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.check_ctor at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨init, mid⟩, infer, h⟩ := bind_eq_ok h
  have pre := ruleInferSortFrame laws infer
  have key := formerInferKey infer
  cases init with
  | Err _ => cases Result.ok_injective h; former_finish keeps laws
  | Ok _ =>
    obtain ⟨⟨r, opened, _⟩, tele, h⟩ := bind_eq_ok h
    erw [check.Checker.telescope01check_ctorclosure.eq_def] at tele
    dsimp! only at tele
    obtain ⟨⟨_, _, _⟩, body, tele⟩ := bind_eq_ok tele
    have same := congrArg (fun p => p.2.1) (Result.ok_injective tele)
    dsimp only at same
    subst opened
    obtain ⟨keep, ctx⟩ := ctorTeleTerms laws binds _ _ _ _ _ _ _ _ _ body
    have frame := laws.trans pre keep
    have eq := ctx.trans (congrArg NamesKey.context key)
    cases r with
    | Err _ => cases Result.ok_injective h; exact ⟨frame, eq⟩
    | Ok value =>
      obtain ⟨_, _⟩ := value
      dsimp! only at h
      obtain ⟨⟨app, after⟩, read, h⟩ := bind_eq_ok h
      cases Layered.Check.ind_app_checker read
      cases app with
      | none =>
        simp only [lift, bind_ok] at h
        iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨frame, eq⟩
      | some found =>
        obtain ⟨_, _⟩ := found
        dsimp! only at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨exit, run, h⟩ := bind_eq_ok h
        have tail := checkCtorTailChecker inds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run
        cases exit with
        | inl pair =>
          obtain ⟨_, _⟩ := pair
          obtain ⟨rfl, _, rfl⟩ := tail
          cases Result.ok_injective h
          exact ⟨frame, eq⟩
        | inr pair =>
          obtain ⟨_, _⟩ := pair
          cases tail
          cases Result.ok_injective h
          exact ⟨frame, eq⟩

include laws binds in
private theorem ctorListTerms (inds : Slice inductive.Ind) (params levels names : Slice U32) (res : U32) (fields : inductive.Fields) :
    ∀ it ck refl shapes out,
      inductive.check_ctors_loop inds params levels names it ck res fields refl shapes = .ok out →
        keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  partial_induct inductive.check_ctors_loop
  intro loop ih it ck refl shapes out h
  let single := @ctorSingleTerms keeps laws binds
  unwind h using [single]
  all_goals first
    | (have := ih _ _ _ _ _ h; former_finish keeps laws)
    | (cases Result.ok_injective h; former_finish keeps laws)

include laws binds in
/-- Checking constructors in positive or restored mode preserves the term frame and
the checker context on both verdicts. -/
theorem checkCtorsFrame {ck : check.Checker} {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {res : U32} {fields : inductive.Fields} {out}
    (h : inductive.check_ctors ck ctors inds params levels res names fields = .ok out) :
    keeps ck.en.t out.2.en.t ∧ out.2.en.context = ck.en.context := by
  unfold inductive.check_ctors at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ctorListTerms laws binds inds params levels names res fields _ _ _ _ _ h

end CtorFrames

/-- Recursor generation preserves the leases and backing of the checker term store. -/
theorem recursorDeclarationsBacking {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {flag : Bool} {elim : U32} {out}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels flag elim = .ok out) :
    TermsBackingKept ck.en.t out.2.en.t :=
  recursorDeclarationsFrame checkerBackingFrame checkerBindBacking h

end QueryBacking

/-- `get_decl` on an unpoisoned input (`Rep`) returns an installed row whose handle `n` denotes
`nm` and which denotes an entry in `allRows k.entries` matching `nm`. -/
theorem get_decl_rep_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm, DenotesName s n nm ∧
      ∃ row ∈ Model.allRows k.entries, DenotesRow s raw row ∧ row.name = nm := by
  obtain ⟨_, _, _, rows, _⟩ := hrep
  have hit := (env_get_rows rows.envRows n raw).mp hcall
  obtain ⟨row, mem, den⟩ := rows.sound n raw hit
  exact ⟨row.name, rows.envRows.names n raw hit ▸ den.name, row, mem, den, rfl⟩

/-- `get_decl` on a failed input (`RepFailed`, co-signed Flag 2a-4): returns an installed row whose
handle `n` denotes `nm`, denoting some `row : Model.Row` with `row.name = nm` that agrees with
every accepted row `r ∈ allRows k.entries` sharing `nm`. -/
theorem get_decl_failed_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hfail : RepFailed s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm row, DenotesName s n nm ∧ DenotesRow s raw row ∧ row.name = nm ∧
      ∀ r ∈ Model.allRows k.entries, r.name = nm → DenotesRow s raw r := by
  obtain ⟨_, _, phys, rows, _⟩ := hfail
  have hit := (env_get_rows phys.envRows n raw).mp hcall
  obtain ⟨row, den⟩ := denotesRow_total_of_wf phys hit
  have dn : DenotesName s n row.name := phys.envRows.names n raw hit ▸ den.name
  refine ⟨row.name, row, dn, den, rfl, ?_⟩
  intro r mem ename
  obtain ⟨handle, other, hother, dr⟩ := rows r mem
  have dh : DenotesName s handle row.name := by
    rw [← ename, ← phys.envRows.names handle other hother]
    exact dr.name
  rw [DenotesName.inj phys.keys dh dn, hit] at hother
  rw [Option.some.inj hother]
  exact dr

/-- `name_key` returns the exact cell in `s.env.name_keys` at `n` (forcing `n` in-range). -/
theorem name_key_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {n : U32} {nk : env.NameKey}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.name_key s n = .ok nk) :
    arenaCell s.env.name_keys n.val = some nk ∧ n.val < arenaLen s.env.name_keys := by
  unfold parse.Input.name_key env.Environment.name_key at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := env.NameKey) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.keys.tables.2.1.some_lt hcell⟩

/-- `get_level` returns the exact cell in `s.t.u.levels` at `l`. -/
theorem get_level_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {l : U32} {u : level_ast.Univ}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_level s l = .ok u) :
    arenaCell s.t.u.levels l.val = some u ∧ UnivNamesIn (arenaLen s.env.names) u := by
  unfold parse.Input.get_level at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := level_ast.Univ) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.termNames.levels _ _ hcell⟩

private theorem getElem?_of_index_usize {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : a.index_usize i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem query_unpack_cell {sc : scope_backend.Storage} {e : U32}
    {n : expr_ast.Node} {L : verified_arena.Arena level_ast.Univ} (hw : TermStoreOK L sc) (h : scope_backend.Storage.unpack sc e = Result.ok n) : termCell sc e.val = some n := by
  unfold scope_backend.Storage.unpack at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := hw.store.packed.arenaCell_of_packed_uncached hp
    rwa [Layered.Terms.cast_usize_val] at this
  obtain ⟨raw, hraw⟩ := hw.decodes e (hw.store.packed.some_lt hcell)
  obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hraw
  rw [termCell_eq, hcell, Option.bind_some] at hnd ⊢
  unfold packedTerm at hnd ⊢
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view at h
  cases hk : p.kind <;> simp only [hk, bind_ok] at h hnd ⊢
  case Bound | Free | «Sort» | App | Lam | Pi => cases Result.ok_injective h; rfl
  case Const =>
    obtain ⟨us, hus, h⟩ := bind_eq_ok h
    obtain ⟨levels, hl, _⟩ := Option.bind_eq_some_iff.mp hnd
    have hl' := const_universe_args_spec hw.store.level_args hw.store.levelArgsBound hl hus
    rw [hl, ← hl']
    simp only [smallvec.SmallVec.into_vec, bind_ok] at h
    unfold expr_ast.universe_args.UniverseArgs.new at h
    simp only [alloc.vec.Vec.is_empty, bind_ok, lift] at h
    unfold universeArgsOfList
    by_cases he : us.data.val = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, bind_ok] at h ⊢
      cases Result.ok_injective h
      simp
    · have hne : us.data.val.isEmpty = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      simp only [Option.bind_eq_bind, Option.bind_some, he, ↓reduceIte, dite_eq_left (alloc.vec.Vec.property us.data)]
      congr
      exact Slice.ext _ _ (by rw [Slice.from_val]; rfl)
  case Let | Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b, hb, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    dsimp only at h
    cases Result.ok_injective h
    unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once at ha
    simp only [lift, bind_ok] at ha
    have hx := hw.store.extra.arenaCell_of_extra_uncached ha
    rw [Layered.Terms.cast_usize_val] at hx
    have h0 := getElem?_of_index_usize hv
    have h1 := getElem?_of_index_usize hb
    have hz0 : (0#usize).val = 0 := rfl
    have hz1 : (1#usize).val = 1 := rfl
    rw [hz0] at h0
    rw [hz1] at h1
    simp only [hx, Option.bind_eq_bind, Option.bind_some, h0, h1]
  case Nat =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.nats) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]
  case Str =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.strs) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]

/-- `get_node` returns the node `s.t.scope` decodes at `e`. -/
theorem get_node_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {e : U32} {nd : expr_ast.Node}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_node s e = .ok nd) :
    termCell s.t.scope e.val = some nd ∧ NodeNamesIn (arenaLen s.env.names) nd := by
  simp only [parse.Input.get_node, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  have hc := query_unpack_cell hp.terms.store.terms hcall
  exact ⟨hc, hp.termNames.nodes _ _ hc⟩

end Layered.Stateful
