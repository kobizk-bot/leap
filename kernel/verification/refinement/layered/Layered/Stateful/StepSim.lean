import Layered.Stateful.Inductive
import Layered.Stateful.Flush
import LeapRefinement.Statement.AnswerSim
import LeapRefinement.Statement.NonVacuous
import LeapRefinement.Host.Concurrent
import LeapRefinement.Host.Transfer.Exclusive

/-!
# Milestone 5 simulation-to-trace bridge (`Layered.Stateful.StepSim`)

Connects Milestones 2–4 (`Layered.Stateful.{Marks,Query,Declare,Inductive,Flush}`) and the
concurrent host layer (`LeapRefinement.Host.Concurrent`) to `Leap.Statement.kernel_sound`:
1. Handle-meaning extraction (`defaultMeaning`, `meaningOfInput`, freeze-on-drop `meaningAt`) and
   exact equivalences between `Meaning` decoding and `Layered.Sim.Denotes*` (including 2a-6
   `eraseQuotMetaRow` for `Meaning.readRow`).
2. Process-wide host simulation invariant (`HostTokensOK`, `HostSim` with per-input `ctr : InputId → Nat`
   so concurrent out-of-return-order `checkpoint` draws on distinct inputs remain sound), drop
   persistence (`input_absent_after_drop`, `meaningAt_frozen_after_drop`), framing across
   `HostFrameBetween`, and `OwnsActiveCheckpoint ↔ inp.transaction = some cp.owner`.
3. Per-step `StepGraph` simulation for `newInput` and the 8 pure `Implementation.lift` arms
   (builders, all 11 `InspectOp`s, both `ViewCallOp`s, memory release); the effectful arms are
   simulated directly on `σ.replay`.
The concurrent bridge over the derived kernel cores is `Layered.Host.Refinement`; the end assembly
(`kernel_sound_assembled`) is `Layered.Stateful.KernelSound`.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Leap.Refinement.Fixpoint
  Leap.Refinement.Terms Layered.Sim Layered.Check Layered.Session

/-! ### 1. Handle meaning extraction (`defaultMeaning`, `meaningOfInput`, `meaningAt`) -/

/-- Default handle meaning for unallocated or empty inputs: handle `0` denotes `.anonymous` and
`.zero`, and all other handles are undefined. -/
def defaultMeaning : HandleInterp where
  «name» := fun h => if h = 0#u32 then some .anonymous else none
  level := fun h => if h = 0#u32 then some .zero else none
  term := fun _ => none

/-- Extract the handle `Meaning` of a concrete `parse.Input` from its arena denotation relations.
Under `RepPhysFailed`, `DenotesName`, `DenotesLevel`, and `DenotesTerm` are functional (unique
when defined), so each field returns `some v` iff the corresponding `Denotes*` relation holds. -/
noncomputable def meaningOfInput (s : parse.Input) : HandleInterp where
  «name» := fun h =>
    open Classical in
    if hex : ∃ nm, DenotesName s h nm then some hex.choose else none
  level := fun h =>
    open Classical in
    if hex : ∃ u, DenotesLevel s h u then some hex.choose else none
  term := fun h =>
    open Classical in
    if hex : ∃ t, DenotesTerm s h t then some hex.choose else none

/-- Freeze-on-drop handle meaning across a sequence of host states:
at step `0`, `defaultMeaning`; at step `i + 1`, `meaningOfInput inp` if `iid` is live in `st (i + 1)`,
otherwise frozen at `meaningAt st i iid`. -/
noncomputable def meaningAt (st : Nat → HostState) : Nat → InputId → HandleInterp
  | 0, _ => defaultMeaning
  | i + 1, iid =>
      match (st (i + 1)).inputs iid with
      | some inp => meaningOfInput inp
      | none => meaningAt st i iid

private theorem list_mapM_option_iff {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys
  | [], [] => by simp
  | [], _ :: _ => by simp
  | x :: xs, ys => by
    simp only [List.mapM_cons, Bind.bind, Option.bind]
    cases hfx : f x with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with
      | cons h1 _ => rw [hfx] at h1; cases h1
    | some y =>
      cases hxs : xs.mapM f with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro h; cases h with
        | cons _ h2 =>
          have := (list_mapM_option_iff f).mpr h2
          rw [hxs] at this; cases this
      | some ys' =>
        simp only [Pure.pure, Option.some.injEq]
        constructor
        · rintro rfl
          exact .cons hfx ((list_mapM_option_iff f).mp hxs)
        · intro h; cases h with
          | cons h1 h2 =>
            rw [hfx] at h1; cases h1
            have := (list_mapM_option_iff f).mpr h2
            rw [hxs] at this; cases this; rfl

theorem meaningOfInput_name_iff {s : parse.Input} {h : U32} {nm : Model.Name} :
    (meaningOfInput s).name h = some nm ↔ DenotesName s h nm := by
  unfold meaningOfInput; dsimp only
  split
  · rename_i hex
    exact ⟨fun heq => by cases heq; exact hex.choose_spec,
      fun hden => by congr 1; exact DenotesName.functional hex.choose_spec hden⟩
  · rename_i hnex
    exact ⟨(fun heq => nomatch heq), fun hden => absurd ⟨nm, hden⟩ hnex⟩

theorem meaningOfInput_level_iff {s : parse.Input} {h : U32} {u : Model.ULevel} :
    (meaningOfInput s).level h = some u ↔ DenotesLevel s h u := by
  unfold meaningOfInput; dsimp only
  split
  · rename_i hex
    exact ⟨fun heq => by cases heq; exact hex.choose_spec,
      fun hden => by congr 1; exact DenotesLevel.functional hex.choose_spec hden⟩
  · rename_i hnex
    exact ⟨(fun heq => nomatch heq), fun hden => absurd ⟨u, hden⟩ hnex⟩

theorem meaningOfInput_term_iff {s : parse.Input} {h : U32} {t : Model.Term} :
    (meaningOfInput s).term h = some t ↔ DenotesTerm s h t := by
  unfold meaningOfInput; dsimp only
  split
  · rename_i hex
    exact ⟨fun heq => by cases heq; exact hex.choose_spec,
      fun hden => by congr 1; exact DenotesTerm.functional hex.choose_spec hden⟩
  · rename_i hnex
    exact ⟨(fun heq => nomatch heq), fun hden => absurd ⟨t, hden⟩ hnex⟩

theorem meaningOfInput_base {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) :
    (meaningOfInput s).name 0#u32 = some .anonymous ∧
    (meaningOfInput s).level 0#u32 = some .zero := by
  refine ⟨meaningOfInput_name_iff.mpr ?_, meaningOfInput_level_iff.mpr ?_⟩
  · exact .root hp.keys.tables.2.2.2.1
  · exact .zero hp.terms.levels.zeroAt0

theorem meaningOfInput_readNameKey_iff {s : parse.Input} {nk : env.NameKey} {nm : Model.Name} :
    (meaningOfInput s).readNameKey nk = some nm ↔
      match nk with
      | .Root => nm = .anonymous
      | .Str pfx str => ∃ p s', DenotesName s pfx p ∧ strToUTF8? str = some s' ∧ nm = .str p s'
      | .Num pfx k => ∃ p, DenotesName s pfx p ∧ nm = .num p k.val := by
  cases nk with
  | Root =>
    simp only [HandleInterp.readNameKey, Option.some.injEq]
    exact eq_comm
  | Str pfx str =>
    simp only [HandleInterp.readNameKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, meaningOfInput_name_iff]
    exact ⟨fun ⟨p, h1, s', h2, h3⟩ => ⟨p, s', h1, h2, h3.symm⟩,
      fun ⟨p, s', h1, h2, h3⟩ => ⟨p, h1, s', h2, h3.symm⟩⟩
  | Num pfx k =>
    simp only [HandleInterp.readNameKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, meaningOfInput_name_iff]
    exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1, h2.symm⟩, fun ⟨p, h1, h2⟩ => ⟨p, h1, h2.symm⟩⟩

theorem meaningOfInput_readUniv_iff {s : parse.Input} {u : level_ast.Univ} {l : Model.ULevel} :
    (meaningOfInput s).readUniv u = some l ↔
      match u with
      | .Zero => l = .zero
      | .Param n => ∃ nm, DenotesName s n nm ∧ l = .param nm
      | .Succ a => ∃ la, DenotesLevel s a la ∧ l = .succ la
      | .Max a b => ∃ la lb, DenotesLevel s a la ∧ DenotesLevel s b lb ∧ l = .max la lb
      | .IMax a b => ∃ la lb, DenotesLevel s a la ∧ DenotesLevel s b lb ∧ l = .imax la lb := by
  cases u with
  | Zero => simp only [HandleInterp.readUniv, Option.some.injEq]; exact eq_comm
  | Param n =>
    simp only [HandleInterp.readUniv, Option.map_eq_some_iff, meaningOfInput_name_iff]
    exact ⟨fun ⟨nm, h1, h2⟩ => ⟨nm, h1, h2.symm⟩, fun ⟨nm, h1, h2⟩ => ⟨nm, h1, h2.symm⟩⟩
  | Succ a =>
    simp only [HandleInterp.readUniv, Option.map_eq_some_iff, meaningOfInput_level_iff]
    exact ⟨fun ⟨la, h1, h2⟩ => ⟨la, h1, h2.symm⟩, fun ⟨la, h1, h2⟩ => ⟨la, h1, h2.symm⟩⟩
  | Max a b =>
    simp only [HandleInterp.readUniv, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_level_iff]
    exact ⟨fun ⟨la, h1, lb, h2, h3⟩ => ⟨la, lb, h1, h2, h3.symm⟩,
      fun ⟨la, lb, h1, h2, h3⟩ => ⟨la, h1, lb, h2, h3.symm⟩⟩
  | IMax a b =>
    simp only [HandleInterp.readUniv, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_level_iff]
    exact ⟨fun ⟨la, h1, lb, h2, h3⟩ => ⟨la, lb, h1, h2, h3.symm⟩,
      fun ⟨la, lb, h1, h2, h3⟩ => ⟨la, h1, lb, h2, h3.symm⟩⟩

theorem meaningOfInput_readNode_iff {s : parse.Input} {nd : expr_ast.Node} {t : Model.Term} :
    (meaningOfInput s).readNode nd = some t ↔
      match nd with
      | .Bound i => t = .bound i.val
      | .Free i => t = .free i.val
      | .«Sort» l => ∃ u, DenotesLevel s l u ∧ t = .sort u
      | .Const n us =>
          ∃ nm ls, DenotesName s n nm ∧
            List.Forall₂ (DenotesLevel s) (UniverseArgs.toList us) ls ∧ t = .const nm ls
      | .App f a => ∃ tf ta, DenotesTerm s f tf ∧ DenotesTerm s a ta ∧ t = .app tf ta
      | .Lam d b => ∃ td tb, DenotesTerm s d td ∧ DenotesTerm s b tb ∧ t = .lam td tb
      | .Pi d b => ∃ td tb, DenotesTerm s d td ∧ DenotesTerm s b tb ∧ t = .pi td tb
      | .Let ty v b =>
          ∃ tty tv tb, DenotesTerm s ty tty ∧ DenotesTerm s v tv ∧ DenotesTerm s b tb ∧
            t = .letE tty tv tb
      | .Proj owner idx a =>
          ∃ nm ta, DenotesName s owner nm ∧ DenotesTerm s a ta ∧ t = .proj nm idx.val ta
      | .Nat k => t = .natLit k.val
      | .Str str => t = .strLit str := by
  cases nd with
  | Bound i => simp only [HandleInterp.readNode, Option.some.injEq]; exact eq_comm
  | Free i => simp only [HandleInterp.readNode, Option.some.injEq]; exact eq_comm
  | «Sort» l =>
    simp only [HandleInterp.readNode, Option.map_eq_some_iff, meaningOfInput_level_iff]
    exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, h1, h2.symm⟩, fun ⟨u, h1, h2⟩ => ⟨u, h1, h2.symm⟩⟩
  | Const n us =>
    simp only [HandleInterp.readNode, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_name_iff, list_mapM_option_iff, meaningOfInput_level_iff]
    exact ⟨fun ⟨nm, h1, ls, h2, h3⟩ => ⟨nm, ls, h1, h2, h3.symm⟩,
      fun ⟨nm, ls, h1, h2, h3⟩ => ⟨nm, h1, ls, h2, h3.symm⟩⟩
  | App f a =>
    simp only [HandleInterp.readNode, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_term_iff]
    exact ⟨fun ⟨tf, h1, ta, h2, h3⟩ => ⟨tf, ta, h1, h2, h3.symm⟩,
      fun ⟨tf, ta, h1, h2, h3⟩ => ⟨tf, h1, ta, h2, h3.symm⟩⟩
  | Lam d b =>
    simp only [HandleInterp.readNode, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_term_iff]
    exact ⟨fun ⟨td, h1, tb, h2, h3⟩ => ⟨td, tb, h1, h2, h3.symm⟩,
      fun ⟨td, tb, h1, h2, h3⟩ => ⟨td, h1, tb, h2, h3.symm⟩⟩
  | Pi d b =>
    simp only [HandleInterp.readNode, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_term_iff]
    exact ⟨fun ⟨td, h1, tb, h2, h3⟩ => ⟨td, tb, h1, h2, h3.symm⟩,
      fun ⟨td, tb, h1, h2, h3⟩ => ⟨td, h1, tb, h2, h3.symm⟩⟩
  | Let ty v b =>
    simp only [HandleInterp.readNode, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_term_iff]
    exact ⟨fun ⟨tty, h1, tv, h2, tb, h3, h4⟩ => ⟨tty, tv, tb, h1, h2, h3, h4.symm⟩,
      fun ⟨tty, tv, tb, h1, h2, h3, h4⟩ => ⟨tty, h1, tv, h2, tb, h3, h4.symm⟩⟩
  | Proj owner idx a =>
    simp only [HandleInterp.readNode, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      meaningOfInput_name_iff, meaningOfInput_term_iff]
    exact ⟨fun ⟨nm, h1, ta, h2, h3⟩ => ⟨nm, ta, h1, h2, h3.symm⟩,
      fun ⟨nm, ta, h1, h2, h3⟩ => ⟨nm, h1, ta, h2, h3.symm⟩⟩
  | Nat k => simp only [HandleInterp.readNode, Option.some.injEq]; exact eq_comm
  | Str str => simp only [HandleInterp.readNode, Option.some.injEq]; exact eq_comm

private theorem readHints_eq (h : env.Hints) : HandleInterp.readHints h = hintsOfRaw h := by
  cases h <;> rfl

private theorem readSafety_eq (sf : declaration.Safety) : HandleInterp.readSafety sf = safetyOfRaw sf := by
  cases sf <;> rfl

private theorem readQuotKind_eq (qk : declaration.QuotientKind) :
    HandleInterp.readQuotKind qk = quotKindOfRaw qk := by
  cases qk <;> rfl

private theorem readQuotStr_eq (str : String) : HandleInterp.readQuotStr str = quotKindOfStr? str := by
  unfold HandleInterp.readQuotStr quotKindOfStr?
  rfl

private theorem meaningOfInput_readSig_iff {s : parse.Input}
    {raw : declaration.Signature} {sig : Model.Signature} :
    (meaningOfInput s).readSig raw = some sig ↔ DenotesDeclSig s raw sig := by
  cases sig with
  | mk nm ps ty =>
    simp only [HandleInterp.readSig, DenotesDeclSig, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Model.Signature.mk.injEq, meaningOfInput_name_iff,
      meaningOfInput_term_iff, list_mapM_option_iff]
    constructor
    · rintro ⟨nm', h1, ps', h2, ty', h3, rfl, rfl, rfl⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨nm, h1, ps, h2, ty, h3, rfl, rfl, rfl⟩

private theorem meaningOfInput_readCtorDecl_iff {s : parse.Input}
    {raw : declaration.Constructor} {c : Model.CtorDecl} :
    (meaningOfInput s).readCtorDecl raw = some c ↔ DenotesCtorDecl s raw c := by
  cases c with
  | mk sig fields uf =>
    simp only [HandleInterp.readCtorDecl, DenotesCtorDecl, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Model.CtorDecl.mk.injEq, meaningOfInput_readSig_iff]
    constructor
    · rintro ⟨sig', h1, rfl, h2, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨sig, h1, rfl, h2, h3⟩

private theorem meaningOfInput_readIndDecl_iff {s : parse.Input}
    {raw : declaration.Inductive} {t : Model.IndDecl} :
    (meaningOfInput s).readIndDecl raw = some t ↔ DenotesIndDecl s raw t := by
  cases t with
  | mk sig idx ctors uf =>
    simp only [HandleInterp.readIndDecl, DenotesIndDecl, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Model.IndDecl.mk.injEq, meaningOfInput_readSig_iff,
      list_mapM_option_iff, meaningOfInput_readCtorDecl_iff]
    constructor
    · rintro ⟨sig', h1, ctors', h2, rfl, h3, rfl, h4⟩; exact ⟨h1, h3, h2, h4⟩
    · rintro ⟨h1, h3, h2, h4⟩; exact ⟨sig, h1, ctors, h2, rfl, h3, rfl, h4⟩

private theorem meaningOfInput_readMutualDef_iff {s : parse.Input}
    {raw : declaration.MutualDefinition} {md : Model.MutualDef} :
    (meaningOfInput s).readMutualDef raw = some md ↔ DenotesMutualDef s raw md := by
  cases md with
  | mk sig val h =>
    simp only [HandleInterp.readMutualDef, DenotesMutualDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Model.MutualDef.mk.injEq, meaningOfInput_readSig_iff,
      meaningOfInput_term_iff, readHints_eq]
    constructor
    · rintro ⟨sig', h1, val', h2, rfl, rfl, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨sig, h1, val, h2, rfl, rfl, h3⟩

theorem meaningOfInput_readDecl_iff {s : parse.Input}
    {raw : declaration.Declaration} {d : Model.Decl} :
    (meaningOfInput s).readDecl raw = some d ↔ DenotesDeclaration s raw d := by
  cases raw <;> cases d <;>
    simp only [HandleInterp.readDecl, DenotesDeclaration, DenotesInductiveBlock, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Pure.pure, Option.some.injEq, reduceCtorEq,
      meaningOfInput_readSig_iff, meaningOfInput_term_iff, list_mapM_option_iff,
      meaningOfInput_readIndDecl_iff, meaningOfInput_readMutualDef_iff,
      readHints_eq, readSafety_eq, readQuotKind_eq,
      Model.Decl.axiom.injEq, Model.Decl.definition.injEq, Model.Decl.theorem.injEq,
      Model.Decl.opaque.injEq, Model.Decl.inductive.injEq, Model.Decl.quotient.injEq,
      Model.Decl.mutualDefs.injEq, iff_false]
  all_goals first
    | (rintro ⟨_, _, h⟩; exact h.elim)
    | (rintro ⟨_, _, _, _, h⟩; exact h.elim)
    | (constructor
       · first
         | (rintro ⟨_, h1, rfl, h2⟩; exact ⟨h1, h2⟩)
         | (rintro ⟨_, h1, _, h2, rfl, rfl, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩)
         | (rintro ⟨_, h1, _, h2, rfl, rfl⟩; exact ⟨h1, h2⟩)
         | (rintro ⟨_, h1, _, h2, rfl, rfl, h3⟩; exact ⟨h1, h2, h3⟩)
         | (rintro ⟨_, h1, h2, rfl⟩; exact ⟨h2, h1⟩)
       · first
         | (rintro ⟨h1, h2⟩; exact ⟨_, h1, rfl, h2⟩)
         | (rintro ⟨h1, h2, h3, h4⟩; exact ⟨_, h1, _, h2, rfl, rfl, h3, h4⟩)
         | (rintro ⟨h1, h2⟩; exact ⟨_, h1, _, h2, rfl, rfl⟩)
         | (rintro ⟨h1, h2, h3⟩; exact ⟨_, h1, _, h2, rfl, rfl, h3⟩)
         | (rintro ⟨h2, h1⟩; exact ⟨_, h1, h2, rfl⟩))

private theorem meaningOfInput_readRule_of_denotes {s : parse.Input}
    {raw : env.Rule} {r : Model.Rule} (hd : DenotesRule s raw r) :
    (meaningOfInput s).readRule raw = some r := by
  cases r with
  | mk ctor nf rhs =>
    obtain ⟨h1, h2, h3⟩ := hd
    simp only [HandleInterp.readRule, Bind.bind, Option.bind, Pure.pure,
      meaningOfInput_name_iff.mpr h1, meaningOfInput_term_iff.mpr h3, h2]

private theorem meaningOfInput_readKind_of_denotes {s : parse.Input}
    {raw : env.Kind} {k : Model.Kind} (hd : DenotesKind s raw k) :
    (meaningOfInput s).readKind raw = some (eraseQuotMetaKind k) := by
  cases raw <;> cases k <;> simp only [DenotesKind] at hd
  · rfl
  · obtain ⟨h1, h2⟩ := hd
    simp only [HandleInterp.readKind, eraseQuotMetaKind, Bind.bind, Option.bind, Pure.pure,
      meaningOfInput_term_iff.mpr h1, readHints_eq, h2]
  · rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hd
    have hctors := (list_mapM_option_iff (meaningOfInput s).name).mpr
      (h3.imp fun _ _ hn => meaningOfInput_name_iff.mpr hn)
    have hall := (list_mapM_option_iff (meaningOfInput s).name).mpr
      (h7.imp fun _ _ hn => meaningOfInput_name_iff.mpr hn)
    simp only [HandleInterp.readKind, eraseQuotMetaKind, Bind.bind, Option.bind, Pure.pure,
      h1, h2, hctors, h4, h5, h6, hall, meaningOfInput_level_iff.mpr h8,
      meaningOfInput_level_iff.mpr h9]
  · obtain ⟨h1, h2, h3⟩ := hd
    simp only [HandleInterp.readKind, eraseQuotMetaKind, Bind.bind, Option.bind, Pure.pure,
      meaningOfInput_name_iff.mpr h1, h2, h3]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
    have hrules := (list_mapM_option_iff (meaningOfInput s).readRule).mpr
      (h5.imp fun _ _ hr => meaningOfInput_readRule_of_denotes hr)
    simp only [HandleInterp.readKind, eraseQuotMetaKind, Bind.bind, Option.bind, Pure.pure,
      h1, h2, h3, h4, hrules, h6, meaningOfInput_name_iff.mpr h7]
  · simp only [HandleInterp.readKind, eraseQuotMetaKind, Bind.bind, Option.bind, Pure.pure,
      readQuotStr_eq, hd]

/-- `DenotesRow` yields exact `Meaning.readRow` up to `eraseQuotMetaRow` (Flag 2a-6):
`Kernel.env.Kind.Quot` stores only the quotient kind string, not `family`/`eqName`. -/
theorem meaningOfInput_readRow_of_denotes {s : parse.Input}
    {raw : env.Decl} {r : Model.Row} (hd : DenotesRow s raw r) :
    (meaningOfInput s).readRow raw = some (eraseQuotMetaRow r) := by
  have hps := (list_mapM_option_iff (meaningOfInput s).name).mpr
    (hd.params.imp fun _ _ hn => meaningOfInput_name_iff.mpr hn)
  simp only [HandleInterp.readRow, eraseQuotMetaRow, Bind.bind, Option.bind, Pure.pure,
    meaningOfInput_name_iff.mpr hd.name, hps,
    meaningOfInput_term_iff.mpr hd.type,
    meaningOfInput_readKind_of_denotes hd.kind, hd.unsafeEq, hd.partialEq]

theorem meaningOfInput_le_of_arenasExtend {s₀ s : parse.Input}
    (hext : ArenasExtend s₀ s) :
    meaningOfInput s₀ ≤ meaningOfInput s :=
  ⟨fun _ _ h => meaningOfInput_name_iff.mpr (DenotesName.mono hext (meaningOfInput_name_iff.mp h)),
   fun _ _ h => meaningOfInput_level_iff.mpr (DenotesLevel.mono hext (meaningOfInput_level_iff.mp h)),
   fun _ _ h => meaningOfInput_term_iff.mpr (DenotesTerm.mono hext (meaningOfInput_term_iff.mp h))⟩

theorem meaningOfInput_eq_of_mutual_arenasExtend {s₀ s : parse.Input}
    (hext₁ : ArenasExtend s₀ s) (hext₂ : ArenasExtend s s₀) :
    meaningOfInput s₀ = meaningOfInput s := by
  have h₁ := meaningOfInput_le_of_arenasExtend hext₁
  have h₂ := meaningOfInput_le_of_arenasExtend hext₂
  have optEq : ∀ {α : Type} {f g : U32 → Option α},
      (∀ h v, f h = some v → g h = some v) →
      (∀ h v, g h = some v → f h = some v) → f = g := by
    intro α f g hfg hgf
    funext h
    cases hf : f h with
    | none =>
      cases hg : g h with
      | none => rfl
      | some v => rw [hgf h v hg] at hf; cases hf
    | some v => exact (hfg h v hf).symm
  cases hm₀ : meaningOfInput s₀ with
  | mk n₀ l₀ t₀ =>
    cases hm : meaningOfInput s with
    | mk n l t =>
      rw [hm₀, hm] at h₁ h₂
      congr 1
      · exact optEq h₁.1 h₂.1
      · exact optEq h₁.2.1 h₂.2.1
      · exact optEq h₁.2.2 h₂.2.2

private theorem env_new_name_keys_only_root {e : env.Environment}
    (he : env.Environment.new = Result.ok e) :
    ∀ i k, arenaCell e.name_keys i = some k → i = 0 ∧ k = .Root := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
  obtain ⟨a1, -, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨m, -, he⟩ := bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hmut, he⟩ := bind_eq_ok he
  obtain ⟨m2, -, he⟩ := bind_eq_ok he
  have hev := Result.ok_injective he
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨nks, hnks, he0⟩ := bind_eq_ok he0
  iterate 6 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  have he0' := Result.ok_injective he0
  have hE0keys : e0.name_keys = nks := by rw [← he0']
  rw [hE0keys] at ha2
  unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmut
  obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
  simp only [bind_ok] at hmut
  obtain ⟨-, hback⟩ := Prod.mk.inj (Result.ok_injective hmut)
  have hEkeys : e.name_keys = a2 := by rw [← hev, ← hback]
  obtain ⟨wK, lK, cK⟩ := arena_default_wf_empty hnks
  obtain ⟨wK', -, lK', cK0, oK⟩ := arena_push_wf wK (by rw [lK]; scalar_tac) ha2
  rw [lK] at lK' cK0
  intro i k hk
  rw [hEkeys] at hk
  by_cases hi : i = 0
  · subst hi; rw [cK0] at hk; cases hk; exact ⟨rfl, rfl⟩
  · have hlt := wK'.some_lt hk
    omega

theorem meaningOfInput_new {threads : NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new threads = .ok s) :
    meaningOfInput s = defaultMeaning := by
  have hrep := rep_init (ctr := 0) hcall
  have hp : RepPhysFailed s (fun _ => none) := hrep.2.2.1.core
  obtain ⟨ht, he, -⟩ := input_new_rep hcall
  obtain ⟨-, -, -, hnodes, hlevels⟩ := Layered.Check.terms_new_invariants ht
  have hkeys := env_new_name_keys_only_root he
  have hbase := meaningOfInput_base hp
  have hn : (meaningOfInput s).name = defaultMeaning.name := by
    funext h
    by_cases hh : h = 0#u32
    · subst hh; simpa [defaultMeaning] using hbase.1
    · simp only [defaultMeaning, hh, ↓reduceIte]
      cases hres : (meaningOfInput s).name h with
      | none => rfl
      | some nm =>
        have hden := meaningOfInput_name_iff.mp hres
        have hcell : ∃ k, arenaCell s.env.name_keys h.val = some k := by
          cases hden with
          | root hc => exact ⟨_, hc⟩
          | str hc _ _ => exact ⟨_, hc⟩
          | num hc _ => exact ⟨_, hc⟩
        obtain ⟨k, hk⟩ := hcell
        have h0 := (hkeys h.val k hk).1
        exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) hh
  have hl : (meaningOfInput s).level = defaultMeaning.level := by
    funext h
    by_cases hh : h = 0#u32
    · subst hh; simpa [defaultMeaning] using hbase.2
    · simp only [defaultMeaning, hh, ↓reduceIte]
      cases hres : (meaningOfInput s).level h with
      | none => rfl
      | some u =>
        have hden := meaningOfInput_level_iff.mp hres
        have hcell : ∃ lv, arenaCell s.t.u.levels h.val = some lv := by
          cases hden with
          | zero hc => exact ⟨_, hc⟩
          | param hc _ => exact ⟨_, hc⟩
          | succ hc _ => exact ⟨_, hc⟩
          | max hc _ _ => exact ⟨_, hc⟩
          | imax hc _ _ => exact ⟨_, hc⟩
        obtain ⟨lv, hlv⟩ := hcell
        rw [hlevels h.val] at hlv
        unfold Layered.Check.inputNewSrcLevels at hlv
        split at hlv
        · rename_i h0
          exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) hh
        · cases hlv
  have htm : (meaningOfInput s).term = defaultMeaning.term := by
    funext h
    simp only [defaultMeaning]
    cases hres : (meaningOfInput s).term h with
    | none => rfl
    | some t =>
      have hden := meaningOfInput_term_iff.mp hres
      have hcell : ∃ nd, termCell s.t.scope h.val = some nd := by
        cases hden <;> exact ⟨_, by assumption⟩
      obtain ⟨nd, hnd⟩ := hcell
      rw [hnodes h.val] at hnd; cases hnd
  cases hm : meaningOfInput s with
  | mk n l t =>
    cases hd : defaultMeaning with
    | mk n' l' t' =>
      rw [hm, hd] at hn hl htm
      congr 1

/-! ### 2. Process-wide host simulation invariant (`HostTokensOK`, `HostSim`, drop persistence) -/

/-- Cross-input checkpoint token ownership invariant tying `HostState`'s logical owner IDs
(`nextTokenEvent`, `activeOwnerIds`, `tokenOwnerIds`, `tokens`) to the physical `Checkpoint.owner`
`U64` values drawn by `next_checkpoint` and stored in each live input's `RepGhost.marks`.
`ownerInj` is maintained without global monotonicity in `leaveABI` return order, because concurrent
`checkpoint` calls on distinct inputs may linearize in opposite order from their returns (discharged
by `Host.DrawReplay.ordered_return_owners_ne`). -/
structure HostTokensOK (st : HostState) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) : Prop where
  ownerInj : ∀ oid₁ oid₂, oid₁ < st.nextTokenEvent → oid₂ < st.nextTokenEvent →
    ownerOf oid₁ = ownerOf oid₂ → oid₁ = oid₂
  liveTokens : ∀ tid cp, st.tokens tid = some cp →
    ∃ oid, oid < st.nextTokenEvent ∧ tid = (oid, 0) ∧
      st.tokenOwnerIds tid = some oid ∧ cp.owner = ownerOf oid
  tokenIdsMatch : ∀ tid oid, st.tokenOwnerIds tid = some oid →
    ∃ cp, st.tokens tid = some cp ∧ tid = (oid, 0) ∧ oid < st.nextTokenEvent
  inputMarks : ∀ iid inp, st.inputs iid = some inp →
    tids iid = (st.activeOwnerIds iid).map (fun oid => (oid, 0)) ∧
    (st.activeOwnerIds iid).length = (g iid).marks.length ∧
    (∀ oid ∈ st.activeOwnerIds iid, oid < st.nextTokenEvent) ∧
    (∀ (pos oid : Nat) (m : SavedMark),
      (st.activeOwnerIds iid)[pos]? = some oid →
      (g iid).marks[pos]? = some m →
      m.cp.owner = ownerOf oid ∧
      m.tokenId = (oid, 0) ∧
      (∀ cp, st.tokens (oid, 0) = some cp → cp = m.cp))

/-- Process-wide simulation invariant across all live and retired `InputId`s in `HostState`.
`ctr : InputId → Nat` is per-input: the caller's `Borrowing` serializes all `&mut Input` calls on a
single `iid`, so `ctr iid` strictly increases on every `Ok` `checkpoint` of `iid`, while distinct
inputs may return concurrent checkpoints out of draw order. -/
structure HostSim (st : HostState) (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop where
  freshInputs : ∀ iid, st.nextInputId ≤ iid →
    st.inputs iid = none ∧ st.activeOwnerIds iid = [] ∧ k iid = Model.K.init ∧
    (g iid).marks = [] ∧ tids iid = [] ∧ ctr iid = 0
  liveInv : ∀ iid inp, st.inputs iid = some inp →
    if (k iid).failed then RepFailed inp (k iid) (g iid) (ctr iid)
    else Rep inp (k iid) (g iid) (ctr iid)
  allInv : ∀ iid, Model.Inv (k iid) ∧ StandardQuots (k iid).entries
  tokens : HostTokensOK st g tids ownerOf

/-- `RepMarks` only bounds the open checkpoint owners by `ctr`, so it survives raising `ctr`. -/
theorem repMarks_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hm : RepMarks s k g ctr) (hle : ctr ≤ ctr') : RepMarks s k g ctr' :=
  { hm with owners := ⟨hm.owners.1, fun m hm' => (hm.owners.2 m hm').trans hle⟩ }

theorem rep_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hrep : Rep s k g ctr) (hle : ctr ≤ ctr') : Rep s k g ctr' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrep
  exact ⟨h1, h2, h3, h4, repMarks_ctr_mono h5 hle, h6, h7⟩

theorem repFailed_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hfail : RepFailed s k g ctr) (hle : ctr ≤ ctr') : RepFailed s k g ctr' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfail
  exact ⟨h1, h2, h3, h4, repMarks_ctr_mono h5 hle, h6, h7⟩

theorem hostSim_empty :
    HostSim HostState.empty (fun _ => Model.K.init) (fun _ => ⟨fun _ => none, []⟩)
      (fun _ => []) (fun _ => 0#u64) (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => by simp [HostState.empty] at h,
    fun _ => ⟨Model.inv_init, standardQuots_init⟩,
    ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => by simp [HostState.empty] at h,
      fun _ _ h => by simp [HostState.empty] at h, fun _ _ h => by simp [HostState.empty] at h⟩⟩

/-- Caller-owned drops of inputs or tokens and thread-limit changes preserve `HostSim`. -/
theorem hostSim_frame_between {c : Call} {st pre : HostState} {obs : HostObs c}
    {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hsim : HostSim st k g tids ownerOf ctr)
    (hframe : HostFrameBetween st obs pre) :
    HostSim pre k g tids ownerOf ctr := by
  obtain ⟨hin, hnext, htok, hnte, hact, hown, -⟩ := hframe
  obtain ⟨hfresh, hlive, hall, ⟨hinj, hlt, hmatch, hmarks⟩⟩ := hsim
  refine ⟨fun iid hle => ?_, fun iid inp h => ?_, hall, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hnext] at hle
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfresh iid hle
    refine ⟨?_, ?_, h3, h4, h5, h6⟩
    · rw [hin, h1]; split <;> rfl
    · rw [hact, h2]; split <;> rfl
  · rw [hin] at h
    split at h
    · cases h
    · exact hlive iid inp h
  · rw [hnte]; exact hinj
  · intro tid cp h
    rw [htok] at h
    split at h
    · cases h
    · rename_i hnd
      obtain ⟨oid, h1, h2, h3, h4⟩ := hlt tid cp h
      refine ⟨oid, by rw [hnte]; exact h1, h2, ?_, h4⟩
      rw [hown]; simp [hnd, h3]
  · intro tid oid h
    rw [hown] at h
    split at h
    · cases h
    · rename_i hnd
      obtain ⟨cp, h1, h2, h3⟩ := hmatch tid oid h
      refine ⟨cp, ?_, h2, by rw [hnte]; exact h3⟩
      rw [htok]; simp [hnd, h1]
  · intro iid inp h
    rw [hin] at h
    split at h
    · cases h
    · rename_i hnd
      obtain ⟨h1, h2, h3, h4⟩ := hmarks iid inp h
      have hA : pre.activeOwnerIds iid = st.activeOwnerIds iid := by rw [hact]; simp [hnd]
      refine ⟨by rw [hA]; exact h1, by rw [hA]; exact h2, by rw [hA, hnte]; exact h3, ?_⟩
      intro pos oid m hp hm
      rw [hA] at hp
      obtain ⟨a, b, c⟩ := h4 pos oid m hp hm
      refine ⟨a, b, fun cp hcp => c cp ?_⟩
      rw [htok] at hcp
      split at hcp
      · cases hcp
      · exact hcp

/-- Under `HostSim`, `HostState`'s logical value-ID ownership predicate `OwnsActiveCheckpoint`
agrees exactly with the Rust `owns_checkpoint` check `inp.transaction = some cp.owner`, and
when it holds, `tid` is the head of `tids iid` and `cp` is the head mark's `SavedMark.cp`. -/
theorem ownsActiveCheckpoint_iff_transaction {st : HostState}
    {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp : parse.Input} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    (hsim : HostSim st k g tids ownerOf ctr)
    (hinp : st.inputs iid = some inp) (htok : st.tokens tid = some cp) :
    (OwnsActiveCheckpoint st iid tid ↔ inp.transaction = some cp.owner) ∧
    (OwnsActiveCheckpoint st iid tid →
      ∃ m mrest trests, (g iid).marks = m :: mrest ∧ tids iid = tid :: trests ∧ cp = m.cp) := by
  have hmarks : RepMarks inp (k iid) (g iid) (ctr iid) := by
    have hlive := hsim.liveInv iid inp hinp
    split at hlive
    · exact hlive.2.2.2.2.1
    · exact hlive.2.2.2.2.1
  obtain ⟨oid, hoid_lt, htid_eq, htid_own, hcp_own⟩ := hsim.tokens.liveTokens tid cp htok
  obtain ⟨htids_eq, hlen_eq, hact_lt, hpos⟩ := hsim.tokens.inputMarks iid inp hinp
  have htx := hmarks.transaction
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨oid', rest, hto, hact⟩
    rw [htid_own] at hto; cases hto
    cases hms : (g iid).marks with
    | nil => rw [hact, hms] at hlen_eq; simp at hlen_eq
    | cons m mrest =>
      obtain ⟨hm_own, -, -⟩ := hpos 0 oid m (by rw [hact]; rfl) (by rw [hms]; rfl)
      rw [htx, hms, List.head?_cons, Option.map_some, hm_own, hcp_own]
  · intro htx_eq
    rw [htx] at htx_eq
    cases hms : (g iid).marks with
    | nil => rw [hms] at htx_eq; simp at htx_eq
    | cons m mrest =>
      rw [hms, List.head?_cons, Option.map_some, Option.some.injEq] at htx_eq
      cases hact : st.activeOwnerIds iid with
      | nil => rw [hact, hms] at hlen_eq; simp at hlen_eq
      | cons oid₀ rest =>
        obtain ⟨hm_own, -, -⟩ := hpos 0 oid₀ m (by rw [hact]; rfl) (by rw [hms]; rfl)
        have hoid₀_lt : oid₀ < st.nextTokenEvent := hact_lt oid₀ (by rw [hact]; exact List.mem_cons_self ..)
        have heq_oid : oid₀ = oid :=
          hsim.tokens.ownerInj oid₀ oid hoid₀_lt hoid_lt (hm_own.symm.trans (htx_eq.trans hcp_own))
        subst heq_oid
        exact ⟨oid₀, rest, htid_own, hact⟩
  · rintro ⟨oid', rest, hto, hact⟩
    rw [htid_own] at hto; cases hto
    cases hms : (g iid).marks with
    | nil => rw [hact, hms] at hlen_eq; simp at hlen_eq
    | cons m mrest =>
      obtain ⟨-, -, hcp_eq⟩ := hpos 0 oid m (by rw [hact]; rfl) (by rw [hms]; rfl)
      refine ⟨m, mrest, rest.map (fun o => (o, 0)), rfl, ?_, hcp_eq cp (htid_eq ▸ htok)⟩
      rw [htids_eq, hact, List.map_cons, htid_eq]

/-- The end state after `k + 1` events is the post state of event `k`. -/
theorem endState_take_succ {pref : RustPrefix} {k : Nat} (hk : k < pref.length) :
    endState (pref.take (k + 1)) = (pref[k]'hk).post := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  change endState (pref.take k ++ [pref[k]]) = _
  unfold endState
  rw [List.getLast?_concat]

/-- Updating a present input leaves every absent input absent and keeps the input counter. -/
theorem frameUpdateInput_absent {pre post : HostState} {iid : InputId} {inp inp' : parse.Input}
    (hin : pre.inputs iid = some inp) (hf : FrameUpdateInput pre post iid inp') {x : InputId}
    (hx : pre.inputs x = none) : post.inputs x = none ∧ pre.nextInputId ≤ post.nextInputId := by
  have hne : x ≠ iid := by rintro rfl; rw [hx] at hin; cases hin
  exact ⟨by simp only [hf.1 x, hne, ↓reduceIte, hx], hf.2.1.ge⟩

/-- Every retained frame leaves an absent, already allocated input absent and never lowers the input
counter. -/
theorem retainedFrame_input_absent {ev : CallEvent} {w : ArmWitness ev.call}
    (h : RetainedFrame ev w) {x : InputId} (hx : ev.pre.inputs x = none)
    (hlt : x < ev.pre.nextInputId) :
    ev.post.inputs x = none ∧ ev.pre.nextInputId ≤ ev.post.nextInputId := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  change pre.inputs x = none at hx
  change x < pre.nextInputId at hlt
  change post.inputs x = none ∧ pre.nextInputId ≤ post.nextInputId
  cases c with
  | newInput =>
    obtain ⟨-, hin, hn, -⟩ := h
    have hne : x ≠ pre.nextInputId := Nat.ne_of_lt hlt
    exact ⟨by simp only [hin x, hne, ↓reduceIte, hx], by rw [hn]; exact Nat.le_succ _⟩
  | mkStrName | whnfUnder | inferUnder | defEqUnder =>
    obtain ⟨⟨inp, inp'⟩, _⟩ := w; obtain ⟨hin, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | mkNumName | level | node | flush | viewOp | releaseCheckingMemory | takeRelease =>
    obtain ⟨inp, inp'⟩ := w; obtain ⟨hin, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | inspect => obtain ⟨hin, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | declare =>
    obtain ⟨inp, inp'⟩ := w; obtain ⟨hin, -, -, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | commitCheckpoint iid _ | rollbackCheckpoint iid _ =>
    obtain ⟨inp, inp', cp⟩ := w
    obtain ⟨hin, -, -, hpost, hn, -⟩ := h
    have hne : x ≠ iid := by rintro rfl; rw [hx] at hin; cases hin
    exact ⟨by simp only [hpost x, hne, ↓reduceIte, hx], hn.ge⟩
  | checkpoint iid =>
    obtain ⟨inp, inp', rawRet⟩ := w
    obtain ⟨hin, hm⟩ := h
    have hne : x ≠ iid := by rintro rfl; rw [hx] at hin; cases hin
    cases rawRet <;> cases ret
    · obtain ⟨-, hpost, hn, -⟩ := hm
      exact ⟨by simp only [hpost x, hne, ↓reduceIte, hx], hn.ge⟩
    · exact hm.elim
    · exact hm.elim
    · obtain ⟨-, hf⟩ := hm; exact frameUpdateInput_absent hin hf hx

/-- Drop persistence along any `ExecToConcurrent` prefix: once `iid < st.nextInputId` is absent
from `st.inputs` (because it was dropped via `HostFrameBetween`), `nextInputId` never decreases
and no subsequent call can re-allocate or restore `inputs iid`. -/
theorem input_absent_after_drop {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hconc : ExecToConcurrent b pref σ) {i j : Nat} {iid : InputId}
    (hij : i ≤ j) (hj : j ≤ pref.length)
    (hlt : iid < (endState (pref.take i)).nextInputId)
    (hnone : (endState (pref.take i)).inputs iid = none) :
    (endState (pref.take j)).inputs iid = none := by
  suffices h : (endState (pref.take j)).inputs iid = none ∧
      iid < (endState (pref.take j)).nextInputId from h.1
  induction j, hij using Nat.le_induction with
  | base => exact ⟨hnone, hlt⟩
  | succ c hc ih =>
    have hk : c < pref.length := by omega
    obtain ⟨hn, hl⟩ := ih (by omega)
    obtain ⟨w, -, hframe, hret, -⟩ := hconc.to_bodyEq hk
    obtain ⟨hfin, hfnext, -⟩ := hframe
    have hpre : (pref[c]'hk).pre.inputs iid = none := by
      rw [hfin iid, hn]; split <;> rfl
    have hplt : iid < (pref[c]'hk).pre.nextInputId := by rw [hfnext]; exact hl
    obtain ⟨h1, h2⟩ := retainedFrame_input_absent hret hpre hplt
    rw [endState_take_succ hk]
    exact ⟨h1, Nat.lt_of_lt_of_le hplt h2⟩

/-- Freeze-on-drop persistence: once an allocated `iid` is dropped at index `i`, `meaningAt`
remains identically frozen at `meaningAt _ i iid` for all `j ≥ i`. -/
theorem meaningAt_frozen_after_drop {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hconc : ExecToConcurrent b pref σ) {i j : Nat} {iid : InputId}
    (hij : i ≤ j) (hj : j ≤ pref.length)
    (hlt : iid < (endState (pref.take i)).nextInputId)
    (hnone : (endState (pref.take i)).inputs iid = none) :
    meaningAt (fun t => endState (pref.take t)) j iid =
      meaningAt (fun t => endState (pref.take t)) i iid := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ c hc ih =>
    have habs := input_absent_after_drop hconc (Nat.le_succ_of_le hc) hj hlt hnone
    rw [← ih (by omega)]
    simp only [meaningAt, habs]

/-! ### 3. Per-step `StepGraph` simulation decomposed by arm group -/

/-- Single-step `Readable` obligations between pre-step meaning `msPre` and post-step meaning
`msPost` for event `ev`. -/
structure StepReadable (msPre msPost : InputId → HandleInterp) (ev : Event) : Prop where
  built : BuilderAgrees msPre ev msPost
  inspected : InspectionAgrees msPost ev
  kept : ∀ iid, (ev.input ≠ iid ∨ ¬ ev.IsOkRollback) → msPre iid ≤ msPost iid
  otherInput : ∀ iid, ev.input ≠ iid → msPost iid = msPre iid
  declared : match ev.call, ev.ret with
    | .declare iid raw, .Ok () => ((msPre iid).readDecl raw).isSome
    | _, _ => True
  checkpointEq : match ev.call, ev.ret with
    | .checkpoint iid, .Ok _ => msPost iid = msPre iid
    | _, _ => True

/-- Per-step post-state relation between `(k, g, tids, ownerOf, ctr)` and
`(k', g', tids', ownerOf', ctr')` for one simulated `CallEvent`. -/
def StepSimStep (st : HostState) (ev : CallEvent)
    (msPre msPost : InputId → HandleInterp)
    (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat)
    (k' : InputId → Model.K) (g' : InputId → RepGhost)
    (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat) : Prop :=
  HostSim ev.post k' g' tids' ownerOf' ctr' ∧
  (∀ iid, ctr iid ≤ ctr' iid) ∧
  (∀ iid', (∀ tid, (⟨ev.call, ev.ret⟩ : Event) ≠ ⟨.checkpoint iid', .Ok tid⟩) → ctr' iid' = ctr iid') ∧
  (∀ oid, oid < st.nextTokenEvent → ownerOf' oid = ownerOf oid) ∧
  (∀ (i : Nat) (iid : InputId),
    ModelEventSim (fun t => if t ≤ i then msPre else msPost) iid i ⟨ev.call, ev.ret⟩
      (k iid) (k' iid) (tids iid) (tids' iid)) ∧
  StepReadable msPre msPost ⟨ev.call, ev.ret⟩ ∧
  (match ev.call, ev.ret with
    | .checkpoint iid, .Ok tid =>
        ∃ m, (g' iid).marks = m :: (g iid).marks ∧
          m.tokenId = tid ∧ meaningOfInput m.inpC = msPre iid
    | .rollbackCheckpoint iid tid, .Ok () =>
        ∃ m rest, (g iid).marks = m :: rest ∧ (g' iid).marks = rest ∧
          m.tokenId = tid ∧ msPost iid = meaningOfInput m.inpC
    | .commitCheckpoint iid _, .Ok () =>
        ∃ m rest, (g iid).marks = m :: rest ∧ (g' iid).marks = rest
    | _, _ =>
        ∀ iid, (g' iid).marks = (g iid).marks) ∧
  (∀ iid, (⟨ev.call, ev.ret⟩ : Event).input ≠ iid → (g' iid).marks = (g iid).marks)

/-- Uniform post-step witness of one simulated `CallEvent` from `HostSim st k g tids ownerOf ctr`. -/
def StepSimPost (st : HostState) (ev : CallEvent)
    (msPre msPost : InputId → HandleInterp)
    (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  ∃ (k' : InputId → Model.K) (g' : InputId → RepGhost)
    (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
    StepSimStep st ev msPre msPost k g tids ownerOf ctr k' g' tids' ownerOf' ctr'

/-- Helper computing the freeze-on-drop post-step meaning map from `msPre` and `post`. -/
noncomputable def stepMeaningPost (msPre : InputId → HandleInterp) (post : HostState) :
    InputId → HandleInterp :=
  fun iid =>
    match post.inputs iid with
    | some inp => meaningOfInput inp
    | none => msPre iid

/-- Consistency of `msPre` with `st`: every live input in `st` has `msPre iid = meaningOfInput inp`,
every unallocated input (`st.nextInputId ≤ iid`) is still `defaultMeaning` (needed for
`StepReadable.kept` on `newInput`), and every input carries `defaultMeaning`'s base handles
(`0 ↦ .anonymous`, `0 ↦ .zero`). -/
def MeaningMatchesState (st : HostState) (ms : InputId → HandleInterp) : Prop :=
  (∀ iid inp, st.inputs iid = some inp → ms iid = meaningOfInput inp) ∧
  (∀ iid, st.nextInputId ≤ iid → ms iid = defaultMeaning) ∧
  (∀ iid, (ms iid).name 0#u32 = some .anonymous ∧ (ms iid).level 0#u32 = some .zero)

private theorem meaning_le_refl (m : HandleInterp) : m ≤ m :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem hostSim_frameUpdateInput {pre post : HostState}
    {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {inp inp' : parse.Input}
    (hsim : HostSim pre k g tids ownerOf ctr)
    (hinp : pre.inputs iid = some inp)
    (hf : FrameUpdateInput pre post iid inp')
    (hinv' : if (k iid).failed then RepFailed inp' (k iid) (g iid) (ctr iid)
             else Rep inp' (k iid) (g iid) (ctr iid)) :
    HostSim post k g tids ownerOf ctr := by
  obtain ⟨hinputs, hnext, htok, hnte, hact, hown, -⟩ := hf
  refine ⟨fun j hj => ?_, fun j x hx => ?_, hsim.allInv, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hnext] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsim.freshInputs j hj
    have hne : j ≠ iid := by rintro rfl; rw [h1] at hinp; cases hinp
    exact ⟨by simp only [hinputs j, hne, ↓reduceIte, h1], by rw [hact]; exact h2, h3, h4, h5, h6⟩
  · rw [hinputs j] at hx
    by_cases hj : j = iid
    · subst hj; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; exact hinv'
    · simp only [hj, ↓reduceIte] at hx; exact hsim.liveInv j x hx
  · rw [hnte]; exact hsim.tokens.ownerInj
  · intro tid cp hcp
    rw [htok] at hcp
    obtain ⟨oid, h1, h2, h3, h4⟩ := hsim.tokens.liveTokens tid cp hcp
    exact ⟨oid, by rw [hnte]; exact h1, h2, by rw [hown]; exact h3, h4⟩
  · intro tid oid hoid
    rw [hown] at hoid
    obtain ⟨cp, h1, h2, h3⟩ := hsim.tokens.tokenIdsMatch tid oid hoid
    exact ⟨cp, by rw [htok]; exact h1, h2, by rw [hnte]; exact h3⟩
  · intro j x hx
    rw [hinputs j] at hx
    have hex : ∃ y, pre.inputs j = some y := by
      by_cases hj : j = iid
      · subst hj; exact ⟨inp, hinp⟩
      · simp only [hj, ↓reduceIte] at hx; exact ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hex
    obtain ⟨h1, h2, h3, h4⟩ := hsim.tokens.inputMarks j y hy
    exact ⟨by rw [hact]; exact h1, by rw [hact]; exact h2, by rw [hact, hnte]; exact h3,
      fun pos oid m hp hm => by
        rw [hact] at hp
        obtain ⟨a, b, c⟩ := h4 pos oid m hp hm
        exact ⟨a, b, fun cp hcp => c cp (by rw [← htok]; exact hcp)⟩⟩

private theorem msPre_eq_of_pre_input {c : Call} {st pre : HostState} {obs : HostObs c}
    {msPre : InputId → HandleInterp} {iid : InputId} {inp : parse.Input}
    (hframe : HostFrameBetween st obs pre) (hms : MeaningMatchesState st msPre)
    (hinp : pre.inputs iid = some inp) : msPre iid = meaningOfInput inp := by
  have h1 := hframe.1 iid
  rw [hinp] at h1
  split at h1
  · cases h1
  · exact hms.1 iid inp h1.symm

private theorem stepMeaningPost_other_of_frame {c : Call} {st pre post : HostState} {obs : HostObs c}
    {msPre : InputId → HandleInterp} {iid j : InputId} {inp' : parse.Input}
    (hframe : HostFrameBetween st obs pre) (hms : MeaningMatchesState st msPre)
    (hf : FrameUpdateInput pre post iid inp') (hne : j ≠ iid) :
    stepMeaningPost msPre post j = msPre j := by
  unfold stepMeaningPost
  rw [hf.1 j, ite_eq_right hne]
  cases hp : pre.inputs j with
  | none => rfl
  | some x => exact (msPre_eq_of_pre_input hframe hms hp).symm

private theorem stepMeaningPost_eq_of_same_meaning {c : Call} {st pre post : HostState} {obs : HostObs c}
    {msPre : InputId → HandleInterp} {iid : InputId} {inp inp' : parse.Input}
    (hframe : HostFrameBetween st obs pre) (hms : MeaningMatchesState st msPre)
    (hinp : pre.inputs iid = some inp) (hf : FrameUpdateInput pre post iid inp')
    (hmeq : meaningOfInput inp' = meaningOfInput inp) :
    stepMeaningPost msPre post = msPre := by
  funext j
  by_cases hj : j = iid
  · subst hj
    unfold stepMeaningPost
    rw [hf.1 j]; simp only [↓reduceIte, hmeq, ← msPre_eq_of_pre_input hframe hms hinp]
  · exact stepMeaningPost_other_of_frame hframe hms hf hj

theorem stepGraph_sim_newInput {st : HostState} {ev : CallEvent}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {threads : NonZeroUsize}
    (hcall : ev.call = .newInput threads)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  dsimp only at hcall
  subst hcall
  obtain ⟨hframe, inp', hnew, hret, hinputs, hnext, htok, hnte, hact, hown, -⟩ := hstep
  dsimp only at hframe
  have hsimPre := hostSim_frame_between hsim hframe
  set id0 := pre.nextInputId
  let g' : InputId → RepGhost := fun j => if j = id0 then ⟨fun _ => none, []⟩ else g j
  have hfresh0 := hsimPre.freshInputs id0 (Nat.le_refl _)
  have hgMarks : ∀ j, (g' j).marks = (g j).marks := by
    intro j; dsimp only [g']
    split
    · rename_i hj; subst hj; exact hfresh0.2.2.2.1.symm
    · rfl
  have hmsEq : stepMeaningPost msPre post = msPre := by
    funext j
    unfold stepMeaningPost
    rw [hinputs j]
    by_cases hj : j = id0
    · subst hj
      simp only [↓reduceIte]
      rw [meaningOfInput_new hnew, hms.2.1 id0 (by rw [← hframe.2.1])]
    · simp only [hj, ↓reduceIte]
      cases hp : pre.inputs j with
      | none => rfl
      | some x => exact (msPre_eq_of_pre_input hframe hms hp).symm
  have hsimPost : HostSim post k g' tids ownerOf ctr := by
    refine ⟨fun j hj => ?_, fun j x hx => ?_, hsimPre.allInv, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hnext] at hj
      have hj' : id0 ≤ j := Nat.le_of_succ_le hj
      have hne : j ≠ id0 := Nat.ne_of_gt hj
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsimPre.freshInputs j hj'
      exact ⟨by simp only [hinputs j, hne, ↓reduceIte, h1], by rw [hact]; exact h2, h3,
        by rw [hgMarks]; exact h4, h5, h6⟩
    · rw [hinputs j] at hx
      by_cases hj : j = id0
      · subst hj
        simp only [↓reduceIte, Option.some.injEq] at hx
        subst hx
        rw [hfresh0.2.2.1, hfresh0.2.2.2.2.2]
        dsimp only [Model.K.init, g']
        simp only [↓reduceIte, Bool.false_eq_true]
        exact rep_init (ctr := 0) hnew
      · simp only [hj, ↓reduceIte] at hx
        dsimp only [g']; simp only [hj, ↓reduceIte]
        exact hsimPre.liveInv j x hx
    · rw [hnte]; exact hsimPre.tokens.ownerInj
    · intro tid cp hcp
      rw [htok] at hcp
      obtain ⟨oid, h1, h2, h3, h4⟩ := hsimPre.tokens.liveTokens tid cp hcp
      exact ⟨oid, by rw [hnte]; exact h1, h2, by rw [hown]; exact h3, h4⟩
    · intro tid oid hoid
      rw [hown] at hoid
      obtain ⟨cp, h1, h2, h3⟩ := hsimPre.tokens.tokenIdsMatch tid oid hoid
      exact ⟨cp, by rw [htok]; exact h1, h2, by rw [hnte]; exact h3⟩
    · intro j x hx
      rw [hinputs j] at hx
      by_cases hj : j = id0
      · subst hj
        rw [hact, hfresh0.2.1, hfresh0.2.2.2.2.1, hgMarks, hfresh0.2.2.2.1]
        exact ⟨rfl, rfl, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      · simp only [hj, ↓reduceIte] at hx
        obtain ⟨h1, h2, h3, h4⟩ := hsimPre.tokens.inputMarks j x hx
        dsimp only [g']; simp only [hj, ↓reduceIte]
        exact ⟨by rw [hact]; exact h1, by rw [hact]; exact h2, by rw [hact, hnte]; exact h3,
          fun pos oid m hp hm => by
            rw [hact] at hp
            obtain ⟨a, b, c⟩ := h4 pos oid m hp hm
            exact ⟨a, b, fun cp hcp => c cp (by rw [← htok]; exact hcp)⟩⟩
  refine ⟨k, g', tids, ownerOf, ctr, hsimPost, fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
    fun i j => by simp [ModelEventSim, Call.targetInput], ?_, hgMarks, fun j _ => hgMarks j⟩
  rw [hmsEq]
  exact ⟨trivial, trivial, fun _ _ => meaning_le_refl _, fun _ _ => rfl, trivial, trivial⟩

theorem abi_strToUTF8_eq (s : String) (hs : s.toUTF8.size ≤ Usize.max) :
    strToUTF8? (stringToStr s hs) = some s := by
  apply Layered.Session.strToUTF8_of_bytes
  simp only [stringToStr, Layered.Session.bv, Layered.Session.sbv, Slice.from_val,
    List.map_map, String.toUTF8_eq_toByteArray, Layered.Check.byteArray_toList]
  exact List.map_congr_left (fun _ _ => rfl)

private theorem intern_name_in_prefix_lt {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (hk : NameKeysOK ev)
    (h : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    (∀ pre part, key = .Str pre part → pre.val < arenaLen ev.names) ∧
    (∀ pre num, key = .Num pre num → pre.val < arenaLen ev.names) := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  obtain ⟨_, -, h2⟩ := bind_eq_ok h1
  obtain ⟨_, -, h3⟩ := bind_eq_ok h2
  obtain ⟨⟨e, entry_back⟩, hentry, h4⟩ := bind_eq_ok h3
  have hzero : 0 < arenaLen ev.names := by
    rw [hk.tables.2.2.1]
    exact hk.tables.2.1.some_lt hk.tables.2.2.2.1
  cases e with
  | Occupied found =>
    have hget : internGet ev key = Result.ok (some found) :=
      map_get_entry_occupied_val (H := _) (E := _) (S := _) (P := _)
        (C := env.NameKey.Insts.CoreCloneClone) (CV := core.clone.CloneU32)
        (fun _ => rfl) lawfulEq_nameKey hentry
    have hcell : arenaCell ev.name_keys found.val = some key :=
      hk.tables.2.2.2.2.2.2.1 key found hget
    have hflt : found.val < arenaLen ev.names := by
      rw [hk.tables.2.2.1]
      exact hk.tables.2.1.some_lt hcell
    exact ⟨fun pre part heq => by
        subst heq; exact Nat.lt_trans (hk.strParent _ _ _ hcell) hflt,
      fun pre num heq => by
        subst heq; exact Nat.lt_trans (hk.numParent _ _ _ hcell) hflt⟩
  | Vacant ve =>
    obtain ⟨⟨⟨key1, ve1⟩, wkb⟩, hwk, h5⟩ := bind_eq_ok h4
    have hkeyEq : key1 = key :=
      map_entry_with_key (H := _) (E := _) (S := _) (P := _)
        (C := env.NameKey.Insts.CoreCloneClone) (CV := core.clone.CloneU32)
        nameKey_clone hentry hwk
    subst hkeyEq
    constructor
    · intro pre part heq
      subst heq
      obtain ⟨s, hs, -⟩ := bind_eq_ok h5
      obtain ⟨⟨disp, buf1⟩, hfmt, -⟩ := bind_eq_ok hs
      by_cases h0 : pre = 0#u32
      · subst h0; exact hzero
      · unfold env.format_str_display at hfmt
        simp only [h0, ↓reduceIte, lift, bind_ok] at hfmt
        obtain ⟨x, hidx, -⟩ := bind_eq_ok hfmt
        have hcell : arenaCell ev.names pre.val = some x := by
          simpa only [U32.cast_Usize_val_eq] using index_cell_iff.mp hidx
        exact hk.tables.1.some_lt hcell
    · intro pre num heq
      subst heq
      obtain ⟨s, hs, -⟩ := bind_eq_ok h5
      obtain ⟨⟨disp, buf1⟩, hfmt, -⟩ := bind_eq_ok hs
      by_cases h0 : pre = 0#u32
      · subst h0; exact hzero
      · unfold env.format_num_display at hfmt
        obtain ⟨_, -, hfmt⟩ := bind_eq_ok hfmt
        simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, lift, bind_ok] at hfmt
        obtain ⟨x, hidx, -⟩ := bind_eq_ok hfmt
        have hcell : arenaCell ev.names pre.val = some x := by
          simpa only [U32.cast_Usize_val_eq] using index_cell_iff.mp hidx
        exact hk.tables.1.some_lt hcell


theorem input_level_univNamesIn {s s' : parse.Input}
    {u : level_ast.Univ} {res : U32} (hp : DenotationArenasOK s)
    (hcall : parse.Input.level s u = Result.ok (res, s')) :
    UnivNamesIn (arenaLen s.env.names) u ∧
    term.Terms.level s.t u = Result.ok (res, s'.t) ∧
    s' = { s with t := s'.t } := by
  unfold parse.Input.level at hcall
  cases u with
  | Param nm =>
    simp only [lift, bind_ok] at hcall
    obtain ⟨cnt, hcnt, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, hassert, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨i, t'⟩, htl, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    unfold parse.Input.name_count env.Environment.impl.names at hcnt
    simp only [bind_ok] at hcnt
    have hlen : cnt.val = arenaLen s.env.names := arena_len_of_bounded hp.keys.tables.1.bounded hcnt
    have hlt : nm.val < cnt.val := by
      unfold massert at hassert
      split at hassert
      · rename_i hlt; simpa [U32.cast_Usize_val_eq] using hlt
      · simp at hassert
    exact ⟨hlen ▸ hlt, htl, rfl⟩
  | Zero | Succ _ | Max _ _ | IMax _ _ =>
    obtain ⟨⟨i, t'⟩, htl, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨trivial, htl, rfl⟩

theorem input_node_nodeNamesIn {s s' : parse.Input}
    {nd : expr_ast.Node} {res : U32} (hp : DenotationArenasOK s)
    (hcall : parse.Input.node s nd = Result.ok (res, s')) :
    NodeNamesIn (arenaLen s.env.names) nd ∧
    term.Terms.node s.t nd = Result.ok (res, s'.t) ∧
    s' = { s with t := s'.t } := by
  have hnamed : ∀ (nm : U32) (n1 : expr_ast.Node),
      (do
        let i ← lift (UScalar.cast .Usize nm)
        let i1 ← parse.Input.name_count s
        massert (i < i1)
        let (i2, t) ← term.Terms.node s.t n1
        Result.ok (i2, { s with t })) = Result.ok (res, s') →
      nm.val < arenaLen s.env.names ∧ term.Terms.node s.t n1 = Result.ok (res, s'.t) ∧
      s' = { s with t := s'.t } := by
    intro nm n1 h
    simp only [lift, bind_ok] at h
    obtain ⟨cnt, hcnt, h⟩ := bind_eq_ok h
    obtain ⟨_, hassert, h⟩ := bind_eq_ok h
    obtain ⟨⟨i, t'⟩, htn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold parse.Input.name_count env.Environment.impl.names at hcnt
    simp only [bind_ok] at hcnt
    have hlen : cnt.val = arenaLen s.env.names := arena_len_of_bounded hp.keys.tables.1.bounded hcnt
    have hlt : nm.val < cnt.val := by
      unfold massert at hassert
      split at hassert
      · rename_i hlt; simpa [U32.cast_Usize_val_eq] using hlt
      · simp at hassert
    exact ⟨hlen ▸ hlt, htn, rfl⟩
  unfold parse.Input.node at hcall
  cases nd with
  | Const nm us =>
    simp only [bind_ok] at hcall
    exact hnamed nm (.Const nm us) hcall
  | Proj nm idx a =>
    simp only [bind_ok] at hcall
    exact hnamed nm (.Proj nm idx a) hcall
  | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ =>
    obtain ⟨x, hx, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨i, t'⟩, htn, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    simp only at hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨trivial, htn, rfl⟩

private theorem level_fits_children {u : level_ast.Univ} {len : Usize}
    (h : verified_level_store.fits u len = Result.ok true) :
    match u with
    | .Succ a => a.val < len.val
    | .Max a b => a.val < len.val ∧ b.val < len.val
    | .IMax a b => a.val < len.val ∧ b.val < len.val
    | _ => True := by
  unfold verified_level_store.fits at h
  cases u with
  | Zero | Param _ => trivial
  | Succ a =>
    simp only [lift, bind_ok] at h
    have := Result.ok_injective h
    simpa [U32.cast_Usize_val_eq] using this
  | Max a b | IMax a b =>
    simp only [lift, bind_ok] at h
    change (if UScalar.cast .Usize a < len then Result.ok (decide (UScalar.cast .Usize b < len))
      else Result.ok false) = Result.ok true at h
    split at h
    · rename_i ha
      have hb := Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using ha, by simpa [U32.cast_Usize_val_eq] using hb⟩
    · cases Result.ok_injective h

theorem terms_level_builder_agrees {s s' : parse.Input}
    {u : level_ast.Univ} {res : U32}
    (hp : DenotationArenasOK s) (hext : ArenasExtend s s')
    (hu : UnivNamesIn (arenaLen s.env.names) u)
    (hl : term.Terms.level s.t u = Result.ok (res, s'.t)) :
    ∃ l, (meaningOfInput s).readUniv u = some l ∧ (meaningOfInput s').level res = some l := by
  obtain ⟨-, -, -, -, -, hcell⟩ := terms_level_ok hp.terms.store hp.terms.levels hp.terms.inst hl
  have hfits : ∃ len : Usize, len.val = arenaLen s.t.u.levels ∧
      verified_level_store.fits u len = Result.ok true := by
    unfold term.Terms.level at hl
    obtain ⟨⟨i, u'⟩, hu', hl⟩ := bind_eq_ok hl
    unfold term.Universes.level at hu'
    obtain ⟨⟨o, a', m'⟩, hint, hu'⟩ := bind_eq_ok hu'
    obtain ⟨i1, hi1, hu'⟩ := bind_eq_ok hu'
    cases o with
    | none => simp [core.option.Option.expect, Result.ofOption] at hi1
    | some idx =>
      unfold verified_level_store.intern at hint
      obtain ⟨len, hlen, hint⟩ := bind_eq_ok hint
      obtain ⟨bf, hbf, hint⟩ := bind_eq_ok hint
      cases bf with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hint
        cases Result.ok_injective hint
      | true =>
        exact ⟨len, arena_len_of_bounded hp.terms.levels.mem.bounded hlen, hbf⟩
  obtain ⟨len, hlenEq, hfits⟩ := hfits
  have hch := level_fits_children hfits
  rw [hlenEq] at hch
  cases u with
  | Zero =>
    exact ⟨.zero, meaningOfInput_readUniv_iff.mpr rfl,
      meaningOfInput_level_iff.mpr (.zero hcell)⟩
  | Param nm =>
    obtain ⟨p, hpn⟩ := denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hu)
    exact ⟨.param p, meaningOfInput_readUniv_iff.mpr ⟨p, hpn, rfl⟩,
      meaningOfInput_level_iff.mpr (.param hcell (DenotesName.mono hext hpn))⟩
  | Succ a =>
    obtain ⟨la, hla⟩ := denotesLevel_total_of_arenas hp hch
    exact ⟨.succ la, meaningOfInput_readUniv_iff.mpr ⟨la, hla, rfl⟩,
      meaningOfInput_level_iff.mpr (.succ hcell (DenotesLevel.mono hext hla))⟩
  | Max a b =>
    obtain ⟨la, hla⟩ := denotesLevel_total_of_arenas hp hch.1
    obtain ⟨lb, hlb⟩ := denotesLevel_total_of_arenas hp hch.2
    exact ⟨.max la lb, meaningOfInput_readUniv_iff.mpr ⟨la, lb, hla, hlb, rfl⟩,
      meaningOfInput_level_iff.mpr (.max hcell (DenotesLevel.mono hext hla) (DenotesLevel.mono hext hlb))⟩
  | IMax a b =>
    obtain ⟨la, hla⟩ := denotesLevel_total_of_arenas hp hch.1
    obtain ⟨lb, hlb⟩ := denotesLevel_total_of_arenas hp hch.2
    exact ⟨.imax la lb, meaningOfInput_readUniv_iff.mpr ⟨la, lb, hla, hlb, rfl⟩,
      meaningOfInput_level_iff.mpr (.imax hcell (DenotesLevel.mono hext hla) (DenotesLevel.mono hext hlb))⟩

private theorem children_before_true {nd : expr_ast.Node} {len : Usize}
    (h : verified_node_eq.children_before nd len = Result.ok true) :
    match nd with
    | .App a b | .Lam a b | .Pi a b => a.val < len.val ∧ b.val < len.val
    | .Let a v b => a.val < len.val ∧ v.val < len.val ∧ b.val < len.val
    | .Proj _ _ a => a.val < len.val
    | _ => True := by
  unfold verified_node_eq.children_before at h
  cases nd with
  | App a b | Lam a b | Pi a b =>
    simp only [lift, bind_ok] at h
    change (if UScalar.cast .Usize a < len then Result.ok (decide (UScalar.cast .Usize b < len))
      else Result.ok false) = Result.ok true at h
    split at h
    · rename_i ha
      have hb := Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using ha, by simpa [U32.cast_Usize_val_eq] using hb⟩
    · cases Result.ok_injective h
  | Let a v b =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i ha
      split at h
      · rename_i hv
        simp only [bind_ok] at h
        have hb := Result.ok_injective h
        exact ⟨by simpa [U32.cast_Usize_val_eq] using ha,
          by simpa [U32.cast_Usize_val_eq] using hv,
          by simpa [U32.cast_Usize_val_eq] using hb⟩
      · simp only [bind_ok] at h; cases Result.ok_injective h
    · simp only [bind_ok] at h; cases Result.ok_injective h
  | Proj _ _ a =>
    simp only [lift, bind_ok] at h
    have ha := Result.ok_injective h
    simpa [U32.cast_Usize_val_eq] using ha
  | Bound _ | Free _ | «Sort» _ | Const _ _ | Nat _ | Str _ => trivial

theorem terms_node_builder_agrees {s s' : parse.Input}
    {nd : expr_ast.Node} {res : U32}
    (hp : DenotationArenasOK s) (hext : ArenasExtend s s')
    (hnd : NodeNamesIn (arenaLen s.env.names) nd)
    (hn : term.Terms.node s.t nd = Result.ok (res, s'.t)) :
    ∃ t, (meaningOfInput s).readNode nd = some t ∧ (meaningOfInput s').term res = some t := by
  obtain ⟨-, -, -, ⟨old, hcell, hsame⟩⟩ := Layered.Terms.terms_node_store_ok hp.terms.store hn
  have hbounds : Layered.Terms.NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) nd ∧
      match nd with
      | .App a b | .Lam a b | .Pi a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope
      | .Let a v b => a.val < termLen s.t.scope ∧ v.val < termLen s.t.scope ∧ b.val < termLen s.t.scope
      | .Proj _ _ a => a.val < termLen s.t.scope
      | _ => True := by
    unfold term.Terms.node at hn
    obtain ⟨⟨o, sc⟩, hc, hn⟩ := bind_eq_ok hn
    obtain ⟨i', hi', hn⟩ := bind_eq_ok hn
    cases o with
    | none => simp [core.option.Option.expect, Result.ofOption] at hi'
    | some j =>
      unfold scope_backend.Storage.construct at hc
      obtain ⟨llen, hllen, hc⟩ := bind_eq_ok hc
      obtain ⟨bl, hbl, hc⟩ := bind_eq_ok hc
      split at hc
      · rename_i hblt
        obtain ⟨leaf, -, hnode⟩ := bind_eq_ok hc
        have hlv : Layered.Terms.NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) nd := by
          have := Layered.Terms.levels_before_true (hblt ▸ hbl)
          rwa [arena_len_of_bounded hp.terms.levels.mem.bounded hllen] at this
        refine ⟨hlv, ?_⟩
        unfold scope_backend.Storage.node at hnode
        cases nd with
        | Free _ => trivial
        | Bound _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
          obtain ⟨tlen, htlen, hnode⟩ := bind_eq_ok hnode
          obtain ⟨bc, hbc, hnode⟩ := bind_eq_ok hnode
          split at hnode
          · rename_i hbct
            have hcb := children_before_true (hbct ▸ hbc)
            have htlenEq : tlen.val = termLen s.t.scope :=
              arena_len_of_bounded hp.terms.store.terms.store.packed.bounded htlen
            rw [← htlenEq]; exact hcb
          · cases Result.ok_injective hnode
      · cases Result.ok_injective hc
  obtain ⟨hlv, hch⟩ := hbounds
  cases nd <;> cases old <;> simp only [NodeSame] at hsame
  · subst hsame
    exact ⟨.bound _, meaningOfInput_readNode_iff.mpr rfl,
      meaningOfInput_term_iff.mpr (.bound hcell)⟩
  · subst hsame
    exact ⟨.free _, meaningOfInput_readNode_iff.mpr rfl,
      meaningOfInput_term_iff.mpr (.free hcell)⟩
  · subst hsame
    obtain ⟨u, hu⟩ := denotesLevel_total_of_arenas hp hlv
    exact ⟨.sort u, meaningOfInput_readNode_iff.mpr ⟨u, hu, rfl⟩,
      meaningOfInput_term_iff.mpr (.sort hcell (DenotesLevel.mono hext hu))⟩
  · obtain ⟨rfl, hus⟩ := hsame
    rename_i ndUs nm oldUs
    obtain ⟨nmM, hnm⟩ := denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hnd)
    have hall : ∀ l ∈ UniverseArgs.toList ndUs, ∃ u, DenotesLevel s l u := fun l hl =>
      denotesLevel_total_of_arenas hp (hlv l hl)
    have hfor : ∃ ls, List.Forall₂ (DenotesLevel s) (UniverseArgs.toList ndUs) ls := by
      generalize UniverseArgs.toList ndUs = xs at hall ⊢
      induction xs with
      | nil => exact ⟨[], .nil⟩
      | cons a tl ih =>
        obtain ⟨u, hu⟩ := hall a (List.mem_cons_self ..)
        obtain ⟨ls, hls⟩ := ih (fun l hl => hall l (List.mem_cons_of_mem _ hl))
        exact ⟨u :: ls, .cons hu hls⟩
    obtain ⟨ls, hls⟩ := hfor
    have hls' : List.Forall₂ (DenotesLevel s') (UniverseArgs.toList oldUs) ls := by
      rw [hus]
      exact hls.imp (fun _ _ h => DenotesLevel.mono hext h)
    exact ⟨.const nmM ls, meaningOfInput_readNode_iff.mpr ⟨nmM, ls, hnm, hls, rfl⟩,
      meaningOfInput_term_iff.mpr (.const hcell (DenotesName.mono hext hnm) hls')⟩
  · obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨tf, htf⟩ := denotesTerm_total_of_arenas hp hch.1
    obtain ⟨ta, hta⟩ := denotesTerm_total_of_arenas hp hch.2
    exact ⟨.app tf ta, meaningOfInput_readNode_iff.mpr ⟨tf, ta, htf, hta, rfl⟩,
      meaningOfInput_term_iff.mpr (.app hcell (DenotesTerm.mono hext htf) (DenotesTerm.mono hext hta))⟩
  · obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨td, htd⟩ := denotesTerm_total_of_arenas hp hch.1
    obtain ⟨tb, htb⟩ := denotesTerm_total_of_arenas hp hch.2
    exact ⟨.lam td tb, meaningOfInput_readNode_iff.mpr ⟨td, tb, htd, htb, rfl⟩,
      meaningOfInput_term_iff.mpr (.lam hcell (DenotesTerm.mono hext htd) (DenotesTerm.mono hext htb))⟩
  · obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨td, htd⟩ := denotesTerm_total_of_arenas hp hch.1
    obtain ⟨tb, htb⟩ := denotesTerm_total_of_arenas hp hch.2
    exact ⟨.pi td tb, meaningOfInput_readNode_iff.mpr ⟨td, tb, htd, htb, rfl⟩,
      meaningOfInput_term_iff.mpr (.pi hcell (DenotesTerm.mono hext htd) (DenotesTerm.mono hext htb))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hsame
    obtain ⟨tty, htty⟩ := denotesTerm_total_of_arenas hp hch.1
    obtain ⟨tv, htv⟩ := denotesTerm_total_of_arenas hp hch.2.1
    obtain ⟨tb, htb⟩ := denotesTerm_total_of_arenas hp hch.2.2
    exact ⟨.letE tty tv tb, meaningOfInput_readNode_iff.mpr ⟨tty, tv, tb, htty, htv, htb, rfl⟩,
      meaningOfInput_term_iff.mpr (.letE hcell (DenotesTerm.mono hext htty)
        (DenotesTerm.mono hext htv) (DenotesTerm.mono hext htb))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hsame
    obtain ⟨nm, hnm⟩ := denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hnd)
    obtain ⟨ta, hta⟩ := denotesTerm_total_of_arenas hp hch
    exact ⟨.proj nm _ ta, meaningOfInput_readNode_iff.mpr ⟨nm, ta, hnm, hta, rfl⟩,
      meaningOfInput_term_iff.mpr (.proj hcell (DenotesName.mono hext hnm) (DenotesTerm.mono hext hta))⟩
  · exact ⟨.natLit _, meaningOfInput_readNode_iff.mpr rfl,
      meaningOfInput_term_iff.mpr (by rw [← hsame]; exact .natLit hcell)⟩
  · exact ⟨.strLit _, meaningOfInput_readNode_iff.mpr rfl,
      meaningOfInput_term_iff.mpr (by rw [← hsame]; exact .strLit hcell)⟩

private theorem stepSimPost_of_builder {c : Call} {st pre post : HostState}
    {ret : CallReturn c} {obs : HostObs c}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp inp' : parse.Input}
    (htarget : (⟨c, ret⟩ : Event).input = iid)
    (hnotrb : ¬ (⟨c, ret⟩ : Event).IsOkRollback)
    (hcall : match c with | .mkStrName .. | .mkNumName .. | .level .. | .node .. => True | _ => False)
    (hframe : HostFrameBetween st obs pre) (hms : MeaningMatchesState st msPre)
    (hsimPre : HostSim pre k g tids ownerOf ctr)
    (hinp : pre.inputs iid = some inp) (hf : FrameUpdateInput pre post iid inp')
    (hext : ArenasExtend inp inp')
    (hlive' : if (k iid).failed then RepFailed inp' (k iid) (g iid) (ctr iid)
              else Rep inp' (k iid) (g iid) (ctr iid))
    (hbuilt : BuilderAgrees msPre ⟨c, ret⟩ (stepMeaningPost msPre post)) :
    StepSimPost st ⟨c, pre, ret, post, obs⟩ msPre (stepMeaningPost msPre post) k g tids ownerOf ctr := by
  have hsimPost := hostSim_frameUpdateInput hsimPre hinp hf hlive'
  have hkept : ∀ j, ((⟨c, ret⟩ : Event).input ≠ j ∨ ¬ (⟨c, ret⟩ : Event).IsOkRollback) →
      msPre j ≤ stepMeaningPost msPre post j := by
    intro j _
    by_cases hj : j = iid
    · subst hj
      have hpre := msPre_eq_of_pre_input hframe hms hinp
      have hpost : stepMeaningPost msPre post j = meaningOfInput inp' := by
        unfold stepMeaningPost; rw [hf.1 j]; simp
      rw [hpre, hpost]
      exact meaningOfInput_le_of_arenasExtend hext
    · rw [stepMeaningPost_other_of_frame hframe hms hf hj]
      exact meaning_le_refl _
  have hother : ∀ j, (⟨c, ret⟩ : Event).input ≠ j → stepMeaningPost msPre post j = msPre j := by
    intro j hne
    rw [htarget] at hne
    exact stepMeaningPost_other_of_frame hframe hms hf hne.symm
  cases c with
  | mkStrName _ _ _ | mkNumName _ _ _ | level _ _ | node _ _ =>
    refine ⟨k, g, tids, ownerOf, ctr, hsimPost, fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
      fun i j => by unfold ModelEventSim; split <;> exact ⟨rfl, rfl⟩,
      ⟨hbuilt, trivial, hkept, hother, trivial, trivial⟩, fun _ => rfl, fun _ _ => rfl⟩
  | _ => exact hcall.elim

theorem stepGraph_sim_builders {st : HostState} {ev : CallEvent}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hcall : match ev.call with
      | .mkStrName .. | .mkNumName .. | .level .. | .node .. => True
      | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | mkStrName iid pfx str =>
    obtain ⟨hframe, inp, inp', hs, hinp, hop, hf⟩ := hstep
    have hsimPre := hostSim_frame_between hsim hframe
    have hlive := hsimPre.liveInv iid inp hinp
    have hp : RepPhysFailed inp (g iid).rows := by
      split at hlive
      · exact hlive.2.2.1
      · exact hlive.2.2.1.core
    have hhop := hop
    unfold parse.Input.str_name at hhop
    obtain ⟨⟨i0, ev'⟩, hsn, hhop⟩ := bind_eq_ok hhop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hhop)
    obtain ⟨buf, buf', hint⟩ := str_name_intern hp.compactNone hsn
    have hpfxLt : pfx.val < arenaLen inp.env.names :=
      (intern_name_in_prefix_lt hp.keys hint).1 pfx _ rfl
    obtain ⟨p, hpfx⟩ := denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hpfxLt)
    have hutf := abi_strToUTF8_eq str hs
    obtain ⟨hpf', hext, -, hden', hrepPhys⟩ := rep_phys_strName hp hutf hpfx hop
    obtain ⟨_, _, _, _, _, _, _, hevEq, hcache, -⟩ := str_name_frame hp.compactNone hsn
    have hdecls : ev'.decls = inp.env.decls := by rw [hevEq]
    have hcache' : ev'.checking_cache = inp.env.checking_cache ∨ ev'.checking_cache = none := by
      rw [hevEq]; exact hcache
    have hwritten : ev'.written = inp.env.written := by rw [hevEq]
    have hkeys' := str_name_keys hp.keys hp.compactNone hpfxLt ⟨str, hutf⟩ hsn
    have hgrow : NamesGrow inp.env ev' :=
      Layered.Check.intern_name_grow hint
    have hrep := rep_after_name_builder (k := k iid) (g := g iid) (ctr := ctr iid)
      (s := inp) (s' := { inp with env := ev' }) rfl hpf' hext hdecls hcache' hwritten
      (fun hj => str_name_journaled hj hp.keys.tables.1 hp.keys.tables.2.1 hsn)
      hrepPhys hgrow hkeys'.2.2.2.2.2
      (fun rows ctx hE => (input_str_name_sound hp.keys.tables hp.compactNone hE hop).2.2.2.2.2.2.2.1)
    have hlive' : if (k iid).failed then RepFailed { inp with env := ev' } (k iid) (g iid) (ctr iid)
                  else Rep { inp with env := ev' } (k iid) (g iid) (ctr iid) := by
      cases hfk : (k iid).failed with
      | true => simp only [hfk, ↓reduceIte] at hlive ⊢; exact hrep.1 hlive
      | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hlive ⊢; exact hrep.2 hlive
    have hbuilt : BuilderAgrees msPre ⟨.mkStrName iid pfx str, i0⟩ (stepMeaningPost msPre post) := by
      have hpre := msPre_eq_of_pre_input hframe hms hinp
      have hpost : stepMeaningPost msPre post iid = meaningOfInput { inp with env := ev' } := by
        unfold stepMeaningPost; rw [hf.1 iid]; simp
      dsimp only [BuilderAgrees]
      rw [hpre, hpost]
      exact ⟨p, meaningOfInput_name_iff.mpr hpfx, meaningOfInput_name_iff.mpr hden'⟩
    exact stepSimPost_of_builder rfl (by simp [Event.IsOkRollback]) trivial hframe hms hsimPre hinp hf
      hext hlive' hbuilt
  | mkNumName iid pfx num =>
    obtain ⟨hframe, inp, inp', hinp, hop, hf⟩ := hstep
    have hsimPre := hostSim_frame_between hsim hframe
    have hlive := hsimPre.liveInv iid inp hinp
    have hp : RepPhysFailed inp (g iid).rows := by
      split at hlive
      · exact hlive.2.2.1
      · exact hlive.2.2.1.core
    have hhop := hop
    unfold parse.Input.num_name at hhop
    obtain ⟨⟨i0, ev'⟩, hnn, hhop⟩ := bind_eq_ok hhop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hhop)
    obtain ⟨buf, buf', hint⟩ := num_name_intern hp.compactNone hnn
    have hpfxLt : pfx.val < arenaLen inp.env.names :=
      (intern_name_in_prefix_lt hp.keys hint).2 pfx num rfl
    obtain ⟨p, hpfx⟩ := denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hpfxLt)
    obtain ⟨hpf', hext, -, hden', hrepPhys⟩ := rep_phys_numName hp hpfx hop
    obtain ⟨_, _, _, _, _, _, _, hevEq, hcache, -⟩ := num_name_frame hp.compactNone hnn
    have hdecls : ev'.decls = inp.env.decls := by rw [hevEq]
    have hcache' : ev'.checking_cache = inp.env.checking_cache ∨ ev'.checking_cache = none := by
      rw [hevEq]; exact hcache
    have hwritten : ev'.written = inp.env.written := by rw [hevEq]
    have hkeys' := num_name_keys hp.keys hp.compactNone hpfxLt hnn
    have hgrow : NamesGrow inp.env ev' :=
      Layered.Check.intern_name_grow hint
    have hrep := rep_after_name_builder (k := k iid) (g := g iid) (ctr := ctr iid)
      (s := inp) (s' := { inp with env := ev' }) rfl hpf' hext hdecls hcache' hwritten
      (fun hj => num_name_journaled hj hp.keys.tables.1 hp.keys.tables.2.1 hnn)
      hrepPhys hgrow hkeys'.2.2.2.2.2
      (fun rows ctx hE => (input_num_name_sound hp.keys.tables hp.compactNone hE hop).2.2.2.2.2.2.2.1)
    have hlive' : if (k iid).failed then RepFailed { inp with env := ev' } (k iid) (g iid) (ctr iid)
                  else Rep { inp with env := ev' } (k iid) (g iid) (ctr iid) := by
      cases hfk : (k iid).failed with
      | true => simp only [hfk, ↓reduceIte] at hlive ⊢; exact hrep.1 hlive
      | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hlive ⊢; exact hrep.2 hlive
    have hbuilt : BuilderAgrees msPre ⟨.mkNumName iid pfx num, i0⟩ (stepMeaningPost msPre post) := by
      have hpre := msPre_eq_of_pre_input hframe hms hinp
      have hpost : stepMeaningPost msPre post iid = meaningOfInput { inp with env := ev' } := by
        unfold stepMeaningPost; rw [hf.1 iid]; simp
      dsimp only [BuilderAgrees]
      rw [hpre, hpost]
      exact ⟨p, meaningOfInput_name_iff.mpr hpfx, meaningOfInput_name_iff.mpr hden'⟩
    exact stepSimPost_of_builder rfl (by simp [Event.IsOkRollback]) trivial hframe hms hsimPre hinp hf
      hext hlive' hbuilt
  | level iid u =>
    obtain ⟨hframe, inp, inp', hinp, hop, hf⟩ := hstep
    have hsimPre := hostSim_frame_between hsim hframe
    have hlive := hsimPre.liveInv iid inp hinp
    have hp : RepPhysFailed inp (g iid).rows := by
      split at hlive
      · exact hlive.2.2.1
      · exact hlive.2.2.1.core
    obtain ⟨hu, htl, hshape⟩ := input_level_univNamesIn ⟨hp.keys, hp.terms, hp.termNames⟩ hop
    obtain ⟨hpf', hext, -, -, -⟩ := rep_phys_level hp hu hop
    have hrep := rep_after_term_builder (k := k iid) (g := g iid) (ctr := ctr iid)
      (s := inp) (t' := inp'.t) (by rw [← hshape]; exact hpf') (by rw [← hshape]; exact hext)
    have hlive' : if (k iid).failed then RepFailed inp' (k iid) (g iid) (ctr iid)
                  else Rep inp' (k iid) (g iid) (ctr iid) := by
      rw [hshape]
      cases hfk : (k iid).failed with
      | true => simp only [hfk, ↓reduceIte] at hlive ⊢; exact hrep.1 hlive
      | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hlive ⊢; exact hrep.2 hlive
    have hbuilt : BuilderAgrees msPre ⟨.level iid u, ret⟩ (stepMeaningPost msPre post) := by
      have hpre := msPre_eq_of_pre_input hframe hms hinp
      have hpost : stepMeaningPost msPre post iid = meaningOfInput inp' := by
        unfold stepMeaningPost; rw [hf.1 iid]; simp
      dsimp only [BuilderAgrees]
      rw [hpre, hpost]
      exact terms_level_builder_agrees ⟨hp.keys, hp.terms, hp.termNames⟩ hext hu htl
    exact stepSimPost_of_builder rfl (by simp [Event.IsOkRollback]) trivial hframe hms hsimPre hinp hf
      hext hlive' hbuilt
  | node iid nd =>
    obtain ⟨hframe, inp, inp', hinp, hop, hf⟩ := hstep
    have hsimPre := hostSim_frame_between hsim hframe
    have hlive := hsimPre.liveInv iid inp hinp
    have hp : RepPhysFailed inp (g iid).rows := by
      split at hlive
      · exact hlive.2.2.1
      · exact hlive.2.2.1.core
    obtain ⟨hnd, htn, hshape⟩ := input_node_nodeNamesIn ⟨hp.keys, hp.terms, hp.termNames⟩ hop
    obtain ⟨hpf', hext, -, -, -⟩ := rep_phys_node hp hnd hop
    have hrep := rep_after_term_builder (k := k iid) (g := g iid) (ctr := ctr iid)
      (s := inp) (t' := inp'.t) (by rw [← hshape]; exact hpf') (by rw [← hshape]; exact hext)
    have hlive' : if (k iid).failed then RepFailed inp' (k iid) (g iid) (ctr iid)
                  else Rep inp' (k iid) (g iid) (ctr iid) := by
      rw [hshape]
      cases hfk : (k iid).failed with
      | true => simp only [hfk, ↓reduceIte] at hlive ⊢; exact hrep.1 hlive
      | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hlive ⊢; exact hrep.2 hlive
    have hbuilt : BuilderAgrees msPre ⟨.node iid nd, ret⟩ (stepMeaningPost msPre post) := by
      have hpre := msPre_eq_of_pre_input hframe hms hinp
      have hpost : stepMeaningPost msPre post iid = meaningOfInput inp' := by
        unfold stepMeaningPost; rw [hf.1 iid]; simp
      dsimp only [BuilderAgrees]
      rw [hpre, hpost]
      exact terms_node_builder_agrees ⟨hp.keys, hp.terms, hp.termNames⟩ hext hnd htn
    exact stepSimPost_of_builder rfl (by simp [Event.IsOkRollback]) trivial hframe hms hsimPre hinp hf
      hext hlive' hbuilt
  | _ => exact hcall.elim

/-- All 11 `InspectOp` arms: `getDecl` (via `get_decl_rep_sim`/`get_decl_failed_sim` + 2a-6
`meaningOfInput_readRow_of_denotes`), `nameKey`/`getLevel`/`getNode` (`InspectionAgrees`), and
the 7 read-only metadata ops (`nameText`, `nameCount`, `termCounts`, `visibleConstant`,
`declared`, `repeated`, `viewGeneration`). -/
theorem stepGraph_sim_inspect {st : HostState} {ev : CallEvent}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {op : InspectOp}
    (hcall : ev.call = .inspect iid op)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  dsimp only at hcall
  subst hcall
  obtain ⟨hframe, inp, hinp, hop, hf⟩ := hstep
  have hsimPre := hostSim_frame_between hsim hframe
  have hlive := hsimPre.liveInv iid inp hinp
  have hsimPost := hostSim_frameUpdateInput hsimPre hinp hf hlive
  have hmsEq : stepMeaningPost msPre post = msPre :=
    stepMeaningPost_eq_of_same_meaning hframe hms hinp hf rfl
  have hmsIid : msPre iid = meaningOfInput inp := msPre_eq_of_pre_input hframe hms hinp
  have hp : RepPhysFailed inp (g iid).rows := by
    split at hlive
    · exact hlive.2.2.1
    · exact hlive.2.2.1.core
  refine ⟨k, g, tids, ownerOf, ctr, hsimPost, fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, fun _ => rfl, fun _ _ => rfl⟩
  · intro i j
    by_cases hj : j = iid
    · subst hj
      cases op with
      | getDecl rawName =>
        cases ret with
        | Err _ => simp [ModelEventSim, Call.targetInput]
        | Ok rawRow =>
          simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
          have hmsNext : (if i + 1 ≤ i then msPre else stepMeaningPost msPre post) j = meaningOfInput inp := by
            rw [ite_eq_right (by omega), hmsEq, hmsIid]
          rw [hmsNext]
          refine ⟨trivial, trivial, ?_⟩
          cases hfail : (k j).failed with
          | false =>
            simp only [hfail, Bool.false_eq_true, ↓reduceIte] at hlive
            obtain ⟨nm, hdn, row, hmem, hden, hnm⟩ := get_decl_rep_sim hlive hop
            refine ⟨nm, eraseQuotMetaRow row, meaningOfInput_name_iff.mpr hdn,
              meaningOfInput_readRow_of_denotes hden, hnm, ?_, fun _ => ⟨row, hmem, hnm⟩⟩
            intro r hr hrnm
            obtain ⟨h, raw', hraw', hden'⟩ := hlive.2.2.2.1.complete r hr
            have hdh : DenotesName inp h nm := by
              rw [← hrnm, ← hlive.2.2.2.1.envRows.names h raw' hraw']; exact hden'.name
            have hhit := (env_get_rows hlive.2.2.2.1.envRows rawName rawRow).mp hop
            rw [DenotesName.inj hp.keys hdh hdn, hhit] at hraw'
            cases Option.some.inj hraw'
            have h1 := meaningOfInput_readRow_of_denotes hden
            have h2 := meaningOfInput_readRow_of_denotes hden'
            exact Option.some.inj (h1.symm.trans h2)
          | true =>
            simp only [hfail, ↓reduceIte] at hlive
            obtain ⟨nm, row, hdn, hden, hnm, hall⟩ := get_decl_failed_sim hlive hop
            refine ⟨nm, eraseQuotMetaRow row, meaningOfInput_name_iff.mpr hdn,
              meaningOfInput_readRow_of_denotes hden, hnm, ?_, fun h => by cases h⟩
            intro r hr hrnm
            have h1 := meaningOfInput_readRow_of_denotes hden
            have h2 := meaningOfInput_readRow_of_denotes (hall r hr hrnm)
            exact Option.some.inj (h1.symm.trans h2)
      | _ => simp [ModelEventSim, Call.targetInput]
    · simp only [ModelEventSim, Call.targetInput, ne_eq, Option.some.injEq, Ne.symm hj,
        not_false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial⟩
  · rw [hmsEq]
    refine ⟨trivial, ?_, fun _ _ => meaning_le_refl _, fun _ _ => rfl, trivial, trivial⟩
    cases op with
    | nameKey h =>
      simp only [InspectionAgrees, hmsIid]
      obtain ⟨hcell, hlt⟩ := name_key_phys_sim hp hop
      obtain ⟨nm, hdn⟩ := denotesName_total_of_wf hp.keys hlt
      refine ⟨nm, meaningOfInput_readNameKey_iff.mpr ?_, meaningOfInput_name_iff.mpr hdn⟩
      cases hdn with
      | root hc => rw [hcell] at hc; cases hc; rfl
      | str hc hs hp' => rw [hcell] at hc; cases hc; exact ⟨_, _, hp', hs, rfl⟩
      | num hc hp' => rw [hcell] at hc; cases hc; exact ⟨_, hp', rfl⟩
    | getLevel h =>
      simp only [InspectionAgrees, hmsIid]
      obtain ⟨hcell, -⟩ := get_level_phys_sim hp hop
      obtain ⟨lv, hdl⟩ := denotesLevel_total_of_wf hp (hp.terms.levels.mem.some_lt hcell)
      refine ⟨lv, meaningOfInput_readUniv_iff.mpr ?_, meaningOfInput_level_iff.mpr hdl⟩
      cases hdl with
      | zero hc => rw [hcell] at hc; cases hc; rfl
      | param hc hn => rw [hcell] at hc; cases hc; exact ⟨_, hn, rfl⟩
      | succ hc ha => rw [hcell] at hc; cases hc; exact ⟨_, ha, rfl⟩
      | max hc ha hb => rw [hcell] at hc; cases hc; exact ⟨_, _, ha, hb, rfl⟩
      | imax hc ha hb => rw [hcell] at hc; cases hc; exact ⟨_, _, ha, hb, rfl⟩
    | getNode h =>
      simp only [InspectionAgrees, hmsIid]
      obtain ⟨hcell, -⟩ := get_node_phys_sim hp hop
      obtain ⟨tm, hdt⟩ := denotesTerm_total_of_wf hp (termCell_some_lt hp.terms.store.terms.store.packed hcell)
      refine ⟨tm, meaningOfInput_readNode_iff.mpr ?_, meaningOfInput_term_iff.mpr hdt⟩
      cases hdt with
      | bound hc => rw [hcell] at hc; cases hc; rfl
      | free hc => rw [hcell] at hc; cases hc; rfl
      | sort hc hl => rw [hcell] at hc; cases hc; exact ⟨_, hl, rfl⟩
      | const hc hn hls => rw [hcell] at hc; cases hc; exact ⟨_, _, hn, hls, rfl⟩
      | app hc hf' ha => rw [hcell] at hc; cases hc; exact ⟨_, _, hf', ha, rfl⟩
      | lam hc hd hb => rw [hcell] at hc; cases hc; exact ⟨_, _, hd, hb, rfl⟩
      | pi hc hd hb => rw [hcell] at hc; cases hc; exact ⟨_, _, hd, hb, rfl⟩
      | letE hc hty hv hb => rw [hcell] at hc; cases hc; exact ⟨_, _, _, hty, hv, hb, rfl⟩
      | proj hc hn ha => rw [hcell] at hc; cases hc; exact ⟨_, _, hn, ha, rfl⟩
      | natLit hc => rw [hcell] at hc; cases hc; rfl
      | strLit hc => rw [hcell] at hc; cases hc; rfl
    | _ => simp only [InspectionAgrees]

/-- Both `ViewCallOp` arms (`declarationName`, `displayName`) under `ViewsIdle` (`rep_view_op_idle`). -/
theorem stepGraph_sim_viewOp {st : HostState} {ev : CallEvent}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {op : ViewCallOp}
    (hcall : ev.call = .viewOp iid op)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  dsimp only at hcall
  subst hcall
  obtain ⟨hframe, inp, inp', hinp, hop, hf⟩ := hstep
  have hsimPre := hostSim_frame_between hsim hframe
  have hlive := hsimPre.liveInv iid inp hinp
  have hmarks : RepMarks inp (k iid) (g iid) (ctr iid) := by
    split at hlive
    · exact hlive.2.2.2.2.1
    · exact hlive.2.2.2.2.1
  have heq : inp' = inp := rep_view_op_idle hmarks.views hop
  subst heq
  have hsimPost := hostSim_frameUpdateInput hsimPre hinp hf hlive
  have hmsEq : stepMeaningPost msPre post = msPre :=
    stepMeaningPost_eq_of_same_meaning hframe hms hinp hf rfl
  refine ⟨k, g, tids, ownerOf, ctr, hsimPost, fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
    fun i j => by unfold ModelEventSim; split <;> exact ⟨rfl, rfl⟩, ?_, fun _ => rfl, fun _ _ => rfl⟩
  rw [hmsEq]
  exact ⟨trivial, trivial, fun _ _ => meaning_le_refl _, fun _ _ => rfl, trivial, trivial⟩

private theorem release_checking_memory_err_eq {s s' : parse.Input} {e : error_ast.Error error.Diagnostic}
    (h : parse.Input.release_checking_memory s = .ok (.Err e, s')) : s' = s := by
  unfold parse.Input.release_checking_memory at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  | Ok _ =>
    simp only at h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem release_checking_memory_ok_shape {s s' : parse.Input}
    (hu : InputUnpacked s)
    (h : parse.Input.release_checking_memory s = .ok (.Ok (), s')) :
    s.transaction_failed = false ∧ s' = { s with stores := s'.stores } := by
  unfold parse.Input.release_checking_memory at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    have htf : s.transaction_failed = false := by
      unfold parse.transaction.Input.transaction_ready at hr
      cases hflag : s.transaction_failed with
      | false => rfl
      | true =>
        rw [hflag] at hr; simp only [↓reduceIte] at hr
        obtain ⟨_, -, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
    simp only at h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hfr := Layered.Session.release_loop_frame s 0#usize i hi
      have hui : InputUnpacked i := by
        have h0 : InputUnpacked { i with stores := s.stores } := by rw [hfr]; exact hu
        exact h0
      obtain rfl : i = s1 := (trim_decoded_pages_unpacked hui hs1).symm
      exact ⟨htf, by rw [← hfr]⟩
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1

theorem stepGraph_sim_memory {st : HostState} {ev : CallEvent}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hcall : match ev.call with | .releaseCheckingMemory _ | .takeRelease _ => True | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | takeRelease iid =>
    obtain ⟨hframe, inp, inp', hinp, hop, hf⟩ := hstep
    have hsimPre := hostSim_frame_between hsim hframe
    have hlive := hsimPre.liveInv iid inp hinp
    have htr := rep_take_large_checking_release (k := k iid) (g := g iid) (ctr := ctr iid) hop
    have hlive' : if (k iid).failed then RepFailed inp' (k iid) (g iid) (ctr iid)
                  else Rep inp' (k iid) (g iid) (ctr iid) := by
      cases hfk : (k iid).failed with
      | true => simp only [hfk, ↓reduceIte] at hlive ⊢; exact htr.2 hlive
      | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hlive ⊢; exact htr.1 hlive
    have hshape : inp' = { inp with large_checking_release := false } := by
      unfold parse.Input.take_large_checking_release core.mem.take Bool.Insts.CoreDefaultDefault at hop
      simp only [core.default.DefaultBool.default, bind_ok] at hop
      exact (Prod.mk.inj (Result.ok_injective hop)).2.symm
    have hmeq : meaningOfInput inp' = meaningOfInput inp :=
      meaningOfInput_eq_of_mutual_arenasExtend
        (by rw [hshape]; exact ArenasExtend.refl inp)
        (by rw [hshape]; exact ArenasExtend.refl inp)
    have hsimPost := hostSim_frameUpdateInput hsimPre hinp hf hlive'
    have hmsEq := stepMeaningPost_eq_of_same_meaning hframe hms hinp hf hmeq
    refine ⟨k, g, tids, ownerOf, ctr, hsimPost, fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
      fun i j => by unfold ModelEventSim; split <;> exact ⟨rfl, rfl⟩, ?_, fun _ => rfl, fun _ _ => rfl⟩
    rw [hmsEq]
    exact ⟨trivial, trivial, fun _ _ => meaning_le_refl _, fun _ _ => rfl, trivial, trivial⟩
  | releaseCheckingMemory iid =>
    obtain ⟨hframe, inp, inp', hinp, hop, hf⟩ := hstep
    have hsimPre := hostSim_frame_between hsim hframe
    have hlive := hsimPre.liveInv iid inp hinp
    have hpair : (if (k iid).failed then RepFailed inp' (k iid) (g iid) (ctr iid)
                  else Rep inp' (k iid) (g iid) (ctr iid)) ∧
                 meaningOfInput inp' = meaningOfInput inp := by
      cases ret with
      | Err e =>
        have heq := release_checking_memory_err_eq hop
        subst heq
        exact ⟨hlive, rfl⟩
      | Ok u =>
        cases u
        have hu : InputUnpacked inp := by
          split at hlive
          · exact hlive.2.2.1.unpacked
          · exact hlive.2.2.1.core.unpacked
        obtain ⟨htf, hshape⟩ := release_checking_memory_ok_shape hu hop
        cases hfk : (k iid).failed with
        | true =>
          simp only [hfk, ↓reduceIte] at hlive
          rw [hlive.1] at htf; cases htf
        | false =>
          simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hlive ⊢
          obtain ⟨hp', hc', -⟩ := rep_phys_releaseMem hlive.2.2.1 hlive.2.2.2.2.2.1 hop
          have hrep' : Rep inp' (k iid) (g iid) (ctr iid) := by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hlive
            refine ⟨by rw [hshape]; exact h1, h2, hp', ?_, ?_, hc', ?_⟩
            · rw [hshape]; reframe_rep h4 with [ArenasExtend.refl inp]
            · rw [hshape]; reframe_rep h5 with [ArenasExtend.refl inp]
            · rw [hshape]; reframe_rep h7 with [ArenasExtend.refl inp]
          have hmeq : meaningOfInput inp' = meaningOfInput inp :=
            meaningOfInput_eq_of_mutual_arenasExtend
              (by rw [hshape]; exact ArenasExtend.refl inp)
              (by rw [hshape]; exact ArenasExtend.refl inp)
          exact ⟨hrep', hmeq⟩
    have hsimPost := hostSim_frameUpdateInput hsimPre hinp hf hpair.1
    have hmsEq := stepMeaningPost_eq_of_same_meaning hframe hms hinp hf hpair.2
    refine ⟨k, g, tids, ownerOf, ctr, hsimPost, fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
      fun i j => by unfold ModelEventSim; split <;> exact ⟨rfl, rfl⟩, ?_, fun _ => rfl, fun _ _ => rfl⟩
    rw [hmsEq]
    exact ⟨trivial, trivial, fun _ _ => meaning_le_refl _, fun _ _ => rfl, trivial, trivial⟩
  | _ => exact hcall.elim

/-- Single-step `StepGraph` simulation assembling the 8 pure `Implementation.lift` arms
(`strName`, `numName`, `level`, `node`, `inspect`, `viewOp`, `releaseMem`, `takeRelease`). The
effectful arms (`newInput`, `declare`, `flush`, `checkpoint`, `commitCp`, `rollbackCp`, queries)
are simulated directly on `σ.replay`. -/
theorem stepGraph_sim {st : HostState} {ev : CallEvent}
    {msPre : InputId → HandleInterp} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hpure : match ev.call with
      | .mkStrName .. | .mkNumName .. | .level .. | .node ..
      | .inspect .. | .viewOp .. | .releaseCheckingMemory _ | .takeRelease _ => True
      | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  match hc : ev.call with
  | .mkStrName .. | .mkNumName .. | .level .. | .node .. =>
    exact stepGraph_sim_builders (by rw [hc]; trivial) hsim hms hstep
  | .inspect iid op =>
    exact stepGraph_sim_inspect hc hsim hms hstep
  | .viewOp iid op =>
    exact stepGraph_sim_viewOp hc hsim hms hstep
  | .releaseCheckingMemory _ | .takeRelease _ =>
    exact stepGraph_sim_memory (by rw [hc]; trivial) hsim hms hstep
  | .newInput _ | .declare _ _ | .flush _ | .checkpoint _ | .commitCheckpoint _ _ | .rollbackCheckpoint _ _
  | .whnfUnder .. | .inferUnder .. | .defEqUnder .. =>
    rw [hc] at hpure
    exact hpure.elim

end Layered.Stateful
