import Layered.Check.NestedRestoreBasics
import SessionTheory.ListLemmas
import Layered.Check.InputShape
import Layered.Check.PackageVerdicts

/-!
# Restoring the Nested Recursors (`inductive.rs:2330-2843`)

`Nested::restore_recursors` rewrites the recursors generated for the auxiliary block back to the nested
types: each auxiliary type applied to the parameters becomes its container application, each auxiliary
constructor the container's constructor, and each auxiliary recursor name the restored one. Every step
writes only the term scope (`Nested::bind` also runs a fresh checker, whose checking store it keeps), so
the terms grow and keep their invariants. A term that mentions only the nested pass's parameters restores
to a term that mentions only them, so binding the parameters back over a restored type or rule closes it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### `Nested::bind` -/

/-- `Nested::bind` (`inductive.rs:2392-2405`) binds the nested pass's parameters over `rb` on a
fresh checker over its saved locals, returning `bindRaw lambda pqs rb`. -/
theorem nested_bind_raw {nst : inductive.Nested} {inp inp' : parse.Input} {e r : U32} {lambda : Bool}
    {pqs : List (U32 × RawTerm)} {rb : RawTerm} (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hsmall : nst.params.val.length < 2 ^ 32)
    (hopen : List.Forall₂ (VarOK inp.t.scope nst.locals) nst.params.val pqs)
    (hrb : RawTermDenotes (termCell inp.t.scope) e rb)
    (h : inductive.Nested.bind nst inp e lambda = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ RawTermDenotes (termCell inp'.t.scope) r (bindRaw lambda pqs rb) := by
  unfold inductive.Nested.bind at h
  obtain ⟨ctx, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t, rest⟩, ht, h⟩ := bind_eq_ok h
  cases take_terms ht
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨store, _, h⟩ := bind_eq_ok h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨ck, hck, h⟩ := bind_eq_ok h
  have hckt : ck.en.t = inp.t := checker_new_terms hck
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  rw [vec_clone_ok (fun _ => rfl)] at hv1
  cases Result.ok_injective hv1
  obtain ⟨e1, he1, h⟩ := bind_eq_ok h
  unfold nbe.Engine.initialize_locals at he1
  obtain ⟨b, -, he1⟩ := bind_eq_ok he1
  obtain ⟨_, -, he1⟩ := bind_eq_ok he1
  cases Result.ok_injective he1
  obtain ⟨v2, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨e2, ck1⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s2⟩, hip, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold check.Checker.into_parts nbe.Engine.into_parts at hip
  cases Result.ok_injective hip
  obtain ⟨t', hck1, hok', hx, -, hr⟩ := checker_bind_ok (by simpa [hckt] using hok)
    (by simpa [hckt, alloc.vec.Vec.deref] using hopen) (by simpa [alloc.vec.Vec.deref] using hsmall)
    (by simpa [hckt] using hrb) hb
  have hs := checker_bind_scopeOnly hb
  subst hck1
  simp only [hckt] at hx hs hr
  exact ⟨⟨rfl, hok', hx, hs⟩, hr⟩

/-- `Nested::bind` (`inductive.rs:2392-2405`) binds the nested pass's parameters over a `gL`-literal-free
term mentioning only them, producing a closed `gL`-literal-free term. -/
theorem nested_bind_lit {gL : LitGate} {nst : inductive.Nested} {inp inp' : parse.Input} {e r : U32}
    {lambda : Bool} {pqs : List (U32 × RawTerm)} (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hn : NestedRestoreAtLit inp.t.scope gL nst pqs) (he : RawScopedLit inp.t.scope gL e (paramsF pqs))
    (h : inductive.Nested.bind nst inp e lambda = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ RawScopedLit inp'.t.scope gL r (fun _ => False) := by
  obtain ⟨rb, hrb, hfb, hnlb⟩ := he
  obtain ⟨hst, hr⟩ := nested_bind_raw hok hn.1 hn.2.1.1 hrb h
  refine ⟨hst, ⟨_, hr, fun i hi => bindRaw_scoped hn.2.2.1 (fun j hj => hfb j hj) i hi, ?_⟩⟩
  intro hl
  rcases rawHasLit_bindRaw hl with ⟨q, hq, hlq⟩ | hlb
  · exact hn.2.2.2.1 q hq hlq
  · exact hnlb hlb

/-- `Nested::bind` (`inductive.rs:2392-2405`) binds the nested pass's parameters over a term that
mentions only them, on a fresh checker over its saved locals: the result is closed. -/
theorem nested_bind_ok {nst : inductive.Nested} {inp inp' : parse.Input} {e r : U32} {lambda : Bool}
    {pqs : List (U32 × RawTerm)} (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hn : NestedRestoreAt inp.t.scope nst pqs) (he : RawScoped inp.t.scope e (paramsF pqs))
    (h : inductive.Nested.bind nst inp e lambda = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ RawScoped inp'.t.scope r (fun _ => False) :=
  let ⟨hst, hr⟩ := nested_bind_lit hok hn.toLitOff (RawScopedLit.of_off he) h
  ⟨hst, hr.toScoped⟩

/-! ### The `restore` block -/

/-- `restore_all`'s loop: the elements still to restore and those restored mention only parameters. -/
private def RestoreAllLoopSpec (gL : LitGate)
    (fn : core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 →
      Result ((core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × parse.Input)) :
    Prop :=
  ∀ {iter : core.slice.iter.Iter U32} {nst : inductive.Nested} {inp : parse.Input} {out : alloc.vec.Vec U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {inp' : parse.Input}
    {pqs : List (U32 × RawTerm)},
    fn iter nst inp out = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAtLit inp.t.scope gL nst pqs →
    (∀ x ∈ sliceRest iter, RawScopedLit inp.t.scope gL x (paramsF pqs)) →
    (∀ x ∈ out.val, RawScopedLit inp.t.scope gL x (paramsF pqs)) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → ∀ x ∈ v.val, RawScopedLit inp'.t.scope gL x (paramsF pqs)

/-- `restore`: a term that mentions only parameters restores to one. -/
private def RestoreSpec (gL : LitGate)
    (fn : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)) : Prop :=
  ∀ {nst : inductive.Nested} {inp : parse.Input} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {inp' : parse.Input} {pqs : List (U32 × RawTerm)},
    fn nst inp e = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAtLit inp.t.scope gL nst pqs →
    RawScopedLit inp.t.scope gL e (paramsF pqs) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs)

/-- `restore_all`. -/
private def RestoreAllSpec (gL : LitGate)
    (fn : inductive.Nested → parse.Input → Slice U32 →
      Result ((core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × parse.Input)) :
    Prop :=
  ∀ {nst : inductive.Nested} {inp : parse.Input} {es : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {inp' : parse.Input}
    {pqs : List (U32 × RawTerm)},
    fn nst inp es = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAtLit inp.t.scope gL nst pqs →
    (∀ x ∈ es.val, RawScopedLit inp.t.scope gL x (paramsF pqs)) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → ∀ x ∈ v.val, RawScopedLit inp'.t.scope gL x (paramsF pqs)

/-- `restore`'s loop instantiating a container template with the restored parameter arguments. -/
private def RestoreLoopSpec (gL : LitGate)
    (fn : inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments → U32 → Bool → U32 → Bool →
      U32 → U32 → U32 → U32 → Slice U32 → Slice U32 →
      core.slice.iter.Iter U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)) : Prop :=
  ∀ {n : inductive.Nested} {inp : parse.Input} {e f : U32} {args : small_args.Arguments} {n1 : U32} {empty : Bool} {n2 : U32}
    {empty1 : Bool} {aux nf template template1 : U32} {s s1 : Slice U32}
    {iter : core.slice.iter.Iter U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {inp' : parse.Input} {pqs : List (U32 × RawTerm)},
    fn n inp e f args n1 empty n2 empty1 aux nf template template1 s s1 iter = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAtLit inp.t.scope gL n pqs →
    ArgsOK args → (∀ x ∈ argsVal args, RawScopedLit inp.t.scope gL x (paramsF pqs)) →
    (∀ x ∈ sliceRest iter, RawScopedLit inp.t.scope gL x (paramsF pqs)) →
    RawScopedLit inp.t.scope gL template1 (paramsF pqs) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs)

theorem sliceRest_tail_mem {α : Type} {it it' : core.slice.iter.Iter α} {x : α}
    (hrest : sliceRest it' = (sliceRest it).tail) (hx : x ∈ sliceRest it') : x ∈ sliceRest it := by
  rw [hrest] at hx
  exact List.mem_of_mem_tail hx

/-- A node of two restored children. -/
private theorem restore_pair {gL : LitGate}
    {restore : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)}
    (hr : RestoreSpec gL restore) (mk : U32 → U32 → expr_ast.Node) (rmk : RawTerm → RawTerm → RawTerm)
    (hmk : ∀ (nodes : Nat → Option expr_ast.Node) x y rx ry, RawTermDenotes nodes x rx → RawTermDenotes nodes y ry →
      RawOfNode nodes (mk x y) (rmk rx ry))
    (hfr : ∀ i rx ry, FreeIn i (rmk rx ry) → FreeIn i rx ∨ FreeIn i ry)
    (hlit : ∀ rx ry, RawHasLit gL (rmk rx ry) → RawHasLit gL rx ∨ RawHasLit gL ry)
    {nst : inductive.Nested} {inp inp' : parse.Input} {a b : U32} {pqs : List (U32 × RawTerm)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAtLit inp.t.scope gL nst pqs)
    (ha : RawScopedLit inp.t.scope gL a (paramsF pqs)) (hb : RawScopedLit inp.t.scope gL b (paramsF pqs))
    (h : (do
      let (r, input1) ← restore nst inp a
      match r with
      | core.result.Result.Ok val =>
        let (r1, input2) ← restore nst input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i2, t1) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i2, { input2 with t := t1 })
        | core.result.Result.Err _ => Result.ok (r1, input2)
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, hv1⟩ := hr hr1 hok hn ha
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hst1, fun v hv => by cases hv⟩
  | Ok val =>
    obtain ⟨⟨r2, inp2⟩, hr2, h⟩ := bind_eq_ok h
    obtain ⟨hst2, hv2⟩ := hr hr2 hok1 (hn.mono hx1) (hb.mono hx1 fun _ h => h)
    obtain ⟨hok2, hx2, -⟩ := hst2.grow
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hst1.trans hst2, fun v hv => by cases hv⟩
    | Ok val1 =>
      obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rv, hrv, hfv, hnlv⟩ := hv1 val rfl
      obtain ⟨rv1, hrv1, hfv1, hnlv1⟩ := hv2 val1 rfl
      obtain ⟨hok3, hx3, -, hfound⟩ := terms_node_store_ok hok2 hnode
      have hraw := found_raw hfound ((hmk _ _ _ _ _ (hrv.mono hx2.cells) hrv1).mono hx3.cells)
      refine ⟨(hst1.trans hst2).trans (RestoreStep.terms ⟨hok3, hx3, terms_node_scope hnode⟩), fun v hv => ?_⟩
      cases hv
      refine ⟨_, hraw, fun i hi => (hfr i _ _ hi).elim (hfv i) (hfv1 i), fun hl => (hlit _ _ hl).elim hnlv hnlv1⟩

/-- A node copied as it is. -/
private theorem restore_leaf {gL : LitGate} {inp inp' : parse.Input} {t : term.Terms} {n : expr_ast.Node} {raw : RawTerm}
    {pqs : List (U32 × RawTerm)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hg : ScopeGrow inp.t t) (hraw : RawOfNode (termCell t.scope) n raw)
    (hf : ∀ i, FreeIn i raw → paramsF pqs i.val) (hnl : ¬ RawHasLit gL raw)
    (h : (do
      let (i2, t1) ← term.Terms.node t n
      Result.ok (core.result.Result.Ok i2, { inp with t := t1 })) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hok1, hx1, -, hfound⟩ := terms_node_store_ok hg.1 hnode
  have hr1 := found_raw hfound (hraw.mono hx1.cells)
  refine ⟨(RestoreStep.terms hg).trans (RestoreStep.terms ⟨hok1, hx1, terms_node_scope hnode⟩), fun v hv => ?_⟩
  cases hv
  exact ⟨raw, hr1, hf, hnl⟩

private theorem restore_ite_elim {α : Type} {c : Prop} [Decidable c] {t e : Result α} {r : α} {P : Prop}
    (h : (if c then t else e) = Result.ok r)
    (ht : c → t = Result.ok r → P)
    (he : ¬ c → e = Result.ok r → P) : P := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ht hc h
  · rw [ite_eq_right hc] at h; exact he hc h

private theorem restore_const_err_arm {α : Type} {t1 : term.Terms} {inp : parse.Input}
    {s1 : Sum α (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)}
    {f1 : Result core.fmt.rt.Argument} {f2 : core.fmt.rt.Argument → Result core.fmt.Arguments}
    (h : (do
      let a ← f1
      let a1 ← f2 a
      let s6 ← alloc.fmt.format a1
      let s7 ← core.hint.must_use s6
      let e1 ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s7
      Result.ok (Sum.inr (core.result.Result.Err e1, { inp with t := t1 }))) = Result.ok s1) :
    ∃ e1, s1 = .inr (.Err e1, { inp with t := t1 }) := by
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨e1, -, h⟩ := bind_eq_ok h
  exact ⟨e1, (Result.ok_injective h).symm⟩

private theorem restore_let_ok {gL : LitGate}
    {restore : inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)}
    (hr : RestoreSpec gL restore)
    {nst : inductive.Nested} {inp inp' : parse.Input} {t : term.Terms} {a b c : U32}
    {pqs : List (U32 × RawTerm)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {ra rb rc : RawTerm}
    (hg : ScopeGrow inp.t t) (hn' : NestedRestoreAtLit t.scope gL nst pqs)
    (hra : RawTermDenotes (termCell t.scope) a ra)
    (hrb : RawTermDenotes (termCell t.scope) b rb)
    (hrc : RawTermDenotes (termCell t.scope) c rc)
    (hfe : ∀ i, FreeIn i (.letE ra rb rc) → paramsF pqs i.val)
    (hnl : ¬ RawHasLit gL (.letE ra rb rc))
    (h : (do
      let (r1, inp1) ← restore nst { inp with t := t } a
      match r1 with
      | core.result.Result.Ok val =>
        let (r2, inp2) ← restore nst inp1 b
        match r2 with
        | core.result.Result.Ok val1 =>
          let (r3, inp3) ← restore nst inp2 c
          match r3 with
          | core.result.Result.Ok val2 =>
            let (i2, t1) ← term.Terms.node inp3.t (expr_ast.Node.Let val val1 val2)
            Result.ok (core.result.Result.Ok i2, { inp3 with t := t1 })
          | core.result.Result.Err _ => Result.ok (r3, inp3)
        | core.result.Result.Err _ => Result.ok (r2, inp2)
      | core.result.Result.Err _ => Result.ok (r1, inp1)) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  have hst0 := RestoreStep.terms hg
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, hv1⟩ := hr hr1 hg.1 hn' ⟨ra, hra, fun i hi => hfe i (.inl hi), fun hl => hnl (.inl hl)⟩
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hst0.trans hst1, fun v hv => by cases hv⟩
  | Ok val =>
    obtain ⟨⟨r2, inp2⟩, hr2, h⟩ := bind_eq_ok h
    obtain ⟨hst2, hv2⟩ := hr hr2 hok1 (hn'.mono hx1)
      ⟨rb, hrb.mono hx1.cells, fun i hi => hfe i (.inr (.inl hi)), fun hl => hnl (.inr (.inl hl))⟩
    obtain ⟨hok2, hx2, -⟩ := hst2.grow
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(hst0.trans hst1).trans hst2, fun v hv => by cases hv⟩
    | Ok val1 =>
      obtain ⟨⟨r3, inp3⟩, hr3, h⟩ := bind_eq_ok h
      obtain ⟨hst3, hv3⟩ := hr hr3 hok2 ((hn'.mono hx1).mono hx2)
        ⟨rc, (hrc.mono hx1.cells).mono hx2.cells, fun i hi => hfe i (.inr (.inr hi)), fun hl => hnl (.inr (.inr hl))⟩
      obtain ⟨hok3, hx3, -⟩ := hst3.grow
      cases r3 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨((hst0.trans hst1).trans hst2).trans hst3, fun v hv => by cases hv⟩
      | Ok val2 =>
        obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨rv, hrv, hfv, hnlv⟩ := hv1 val rfl
        obtain ⟨rv1, hrv1, hfv1, hnlv1⟩ := hv2 val1 rfl
        obtain ⟨rv2, hrv2, hfv2, hnlv2⟩ := hv3 val2 rfl
        obtain ⟨hok4, hx4, -, hfound⟩ := terms_node_store_ok hok3 hnode
        have children : RawOfNode (termCell inp3.t.scope) (.Let val val1 val2) (.letE rv rv1 rv2) :=
          ⟨_, _, _, rfl, (hrv.mono hx2.cells).mono hx3.cells, hrv1.mono hx3.cells, hrv2⟩
        have hraw4 := found_raw hfound (children.mono hx4.cells)
        refine ⟨(((hst0.trans hst1).trans hst2).trans hst3).trans
          (RestoreStep.terms ⟨hok4, hx4, terms_node_scope hnode⟩), fun v hv => ?_⟩
        cases hv
        refine ⟨_, hraw4, fun i hi => by rcases hi with hi | hi | hi; exacts [hfv i hi, hfv1 i hi, hfv2 i hi],
          fun hl => by rcases hl with hl | hl | hl; exacts [hnlv hl, hnlv1 hl, hnlv2 hl]⟩

private theorem restore_const_some_ok {gL : LitGate}
    {restore_all : inductive.Nested → parse.Input → Slice U32 →
      Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)}
    (hal : RestoreAllSpec gL restore_all)
    {nst : inductive.Nested} {inp : parse.Input} {f new : U32} {empty : Bool}
    {args : small_args.Arguments} {pqs : List (U32 × RawTerm)}
    {s1 : Sum (inductive.Nested × term.Terms)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAtLit inp.t.scope gL nst pqs)
    (hargs : ArgsOK args)
    (hargS : ∀ x ∈ argsVal args, RawScopedLit inp.t.scope gL x (paramsF pqs))
    (hs1 : (do
      let us ←
        if empty
        then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray Std.U32)
        else
          do
          let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
          scope_backend.Storage.const_universe_args s2 f
      let s2 ←
        smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
          (ArrayT4.Insts.SmallvecArray Std.U32) us
      let (nf, t) ← term.Terms.constant inp.t new s2
      let s3 ←
        small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
      let (r, input1) ← restore_all nst { inp with t } s3
      match r with
      | core.result.Result.Ok val =>
        let s4 := alloc.vec.Vec.deref val
        let (i1, t1) ← term.Terms.apps input1.t nf s4
        Result.ok (Sum.inr (core.result.Result.Ok i1, { input1 with t := t1 }))
      | core.result.Result.Err e1 =>
        Result.ok (Sum.inr (core.result.Result.Err e1, input1))) = Result.ok s1) :
    ∃ r1 inp1, s1 = .inr (r1, inp1) ∧ RestoreStep inp inp1 ∧
      ∀ v, r1 = .Ok v → RawScopedLit inp1.t.scope gL v (paramsF pqs) := by
  obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
  obtain ⟨s2, -, hs1⟩ := bind_eq_ok hs1
  obtain ⟨⟨nf, t⟩, hcon, hs1⟩ := bind_eq_ok hs1
  obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
  have hs3v := args_deref hargs hs3
  obtain ⟨⟨r1, inp1⟩, hr1, hs1⟩ := bind_eq_ok hs1
  obtain ⟨hokc, hxc, -, hrc⟩ := constant_store_ok hok hcon
  have hgc : ScopeGrow inp.t t := ⟨hokc, hxc, constant_scope hcon⟩
  obtain ⟨hst1, hv1⟩ := hal hr1 hokc (hn.mono hxc)
    (fun x hx => (hargS x (by rw [← hs3v]; exact hx)).mono hxc fun _ h => h)
  have hst1' := (RestoreStep.terms hgc).trans hst1
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Ok val =>
    obtain ⟨⟨i2, t1⟩, happs, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    obtain ⟨ras, hras, hrasF⟩ := forall₂_choose
      (R := fun x y => RawTermDenotes (termCell inp1.t.scope) x y)
      (Q := fun y => (∀ i, FreeIn i y → paramsF pqs i.val) ∧ ¬ RawHasLit gL y) (hv1 val rfl)
    obtain ⟨hok2, hx2, -, hraw⟩ :=
      apps_store_ok hok1 (hrc.mono hx1.cells) (by simpa [alloc.vec.Vec.deref] using hras) happs
    refine ⟨_, _, rfl, hst1'.trans (RestoreStep.terms ⟨hok2, hx2, apps_scope happs⟩), fun v hv => ?_⟩
    cases hv
    refine ⟨_, hraw, fun i hi => ?_, fun hl => ?_⟩
    · rcases freeIn_foldl_app hi with hi | ⟨x, hx, hi⟩
      · simp [FreeIn] at hi
      · exact (hrasF x hx).1 i hi
    · rcases rawHasLit_foldl_app hl with hl | ⟨x, hx, hl⟩
      · exact hl
      · exact (hrasF x hx).2 hl
  | Err e1 =>
    cases Result.ok_injective hs1
    exact ⟨_, _, rfl, hst1', fun v hv => by cases hv⟩

private theorem restore_dispatch_other_ok {gL : LitGate}
    {inp inp' : parse.Input} {t : term.Terms} {e : U32}
    {pqs : List (U32 × RawTerm)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {re : RawTerm}
    (hg : ScopeGrow inp.t t)
    (hre' : RawTermDenotes (termCell t.scope) e re)
    (hfe : ∀ i, FreeIn i re → paramsF pqs i.val) (hnl : ¬ RawHasLit gL re)
    (h : (do
      let s3 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t
      let node ← scope_backend.Storage.unpack s3 e
      let (i, t1) ← term.Terms.node t node
      Result.ok (core.result.Result.Ok i, { inp with t := t1 })) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs3
  cases Result.ok_injective hs3
  obtain ⟨decoded, hdecode, h⟩ := bind_eq_ok h
  have hdecoded := termCell_of_unpack_wf hg.1.terms.store hdecode
  exact restore_leaf hg (raw_inv hdecoded hre') hfe hnl h

private theorem restore_loop_inr_ok {gL : LitGate}
    {inp inp' : parse.Input} {pqs : List (U32 × RawTerm)}
    {e1 : error_ast.Error error.Diagnostic}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (h : Result.ok (core.result.Result.Err e1, inp) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨RestoreStep.refl hok, fun v hv => by cases hv⟩

private theorem restore_loop_none_ok {gL : LitGate}
    {restore_all : inductive.Nested → parse.Input → Slice U32 →
      Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)}
    (hal : RestoreAllSpec gL restore_all)
    {n : inductive.Nested} {inp inp1 inp' : parse.Input} {args : small_args.Arguments}
    {s3 s4 : Slice U32} {r1 : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {nf : U32} {pqs : List (U32 × RawTerm)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAtLit inp.t.scope gL n pqs)
    (hargs : ArgsOK args)
    (harg : ∀ x ∈ argsVal args, RawScopedLit inp.t.scope gL x (paramsF pqs))
    (htm : RawScopedLit inp.t.scope gL nf (paramsF pqs))
    (hs3 : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = Result.ok s3)
    (hs4 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s3 { start := n.np } = Result.ok s4)
    (hr2 : (match r1 with
      | core.result.Result.Ok val => do
        let (i, t) ← term.Terms.apps inp1.t nf (alloc.vec.Vec.deref val)
        Result.ok (core.result.Result.Ok i, { inp1 with t })
      | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, inp1)) = Result.ok (r, inp'))
    (hr1 : restore_all n inp s4 = Result.ok (r1, inp1)) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  have hs3v := args_deref hargs hs3
  have hs4m := slice_index_from_mem hs4
  obtain ⟨hst1, hv1⟩ := hal hr1 hok hn (fun x hx => harg x (by rw [← hs3v]; exact hs4m x hx))
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Ok val =>
    obtain ⟨⟨i, t⟩, happs, hr2⟩ := bind_eq_ok hr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr2)
    obtain ⟨ras, hras, hrasF⟩ := forall₂_choose
      (R := fun x y => RawTermDenotes (termCell inp1.t.scope) x y)
      (Q := fun y => (∀ i, FreeIn i y → paramsF pqs i.val) ∧ ¬ RawHasLit gL y) (hv1 val rfl)
    obtain ⟨rt, hrt, hft, hnlt⟩ := htm.mono hx1 (fun _ h => h)
    obtain ⟨hok2, hx2, -, hraw⟩ := apps_store_ok hok1 hrt (by simpa [alloc.vec.Vec.deref] using hras) happs
    refine ⟨hst1.trans (RestoreStep.terms ⟨hok2, hx2, apps_scope happs⟩), fun v hv => ?_⟩
    cases hv
    refine ⟨_, hraw, fun i hi => ?_, fun hl => ?_⟩
    · rcases freeIn_foldl_app hi with hi | ⟨x, hx, hi⟩
      · exact hft i hi
      · exact (hrasF x hx).1 i hi
    · rcases rawHasLit_foldl_app hl with hl | ⟨x, hx, hl⟩
      · exact hnlt hl
      · exact (hrasF x hx).2 hl
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr2)
    exact ⟨hst1, fun v hv => by cases hv⟩

private theorem restore_dispatch_node_ok {gL : LitGate}
    {restore : inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)}
    (hr : RestoreSpec gL restore)
    {nst : inductive.Nested} {inp inp' : parse.Input} {t : term.Terms} {e : U32}
    {pqs : List (U32 × RawTerm)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {re : RawTerm}
    (hg : ScopeGrow inp.t t) (hn : NestedRestoreAtLit inp.t.scope gL nst pqs)
    (hre : RawTermDenotes (termCell inp.t.scope) e re)
    (hfe : ∀ i, FreeIn i re → paramsF pqs i.val) (hnl : ¬ RawHasLit gL re)
    (h : (do
      let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t
      let nv1 ← scope_backend.Storage.view_node s2 e
      match nv1 with
      | scope_backend.NodeView.App a b =>
        let (r, input1) ← restore nst { inp with t } a
        match r with
        | core.result.Result.Ok val =>
          let (r1, input2) ← restore nst input1 b
          match r1 with
          | core.result.Result.Ok val1 =>
            let (i, t1) ← term.Terms.node input2.t (expr_ast.Node.App val val1)
            Result.ok (core.result.Result.Ok i, { input2 with t := t1 })
          | core.result.Result.Err _ => Result.ok (r1, input2)
        | core.result.Result.Err _ => Result.ok (r, input1)
      | scope_backend.NodeView.Lam a b =>
        let (r, input1) ← restore nst { inp with t } a
        match r with
        | core.result.Result.Ok val =>
          let (r1, input2) ← restore nst input1 b
          match r1 with
          | core.result.Result.Ok val1 =>
            let (i, t1) ← term.Terms.node input2.t (expr_ast.Node.Lam val val1)
            Result.ok (core.result.Result.Ok i, { input2 with t := t1 })
          | core.result.Result.Err _ => Result.ok (r1, input2)
        | core.result.Result.Err _ => Result.ok (r, input1)
      | scope_backend.NodeView.Pi a b =>
        let (r, input1) ← restore nst { inp with t } a
        match r with
        | core.result.Result.Ok val =>
          let (r1, input2) ← restore nst input1 b
          match r1 with
          | core.result.Result.Ok val1 =>
            let (i, t1) ← term.Terms.node input2.t (expr_ast.Node.Pi val val1)
            Result.ok (core.result.Result.Ok i, { input2 with t := t1 })
          | core.result.Result.Err _ => Result.ok (r1, input2)
        | core.result.Result.Err _ => Result.ok (r, input1)
      | scope_backend.NodeView.Let a b c =>
        let (r, input1) ← restore nst { inp with t } a
        match r with
        | core.result.Result.Ok val =>
          let (r1, input2) ← restore nst input1 b
          match r1 with
          | core.result.Result.Ok val1 =>
            let (r2, input3) ← restore nst input2 c
            match r2 with
            | core.result.Result.Ok val2 =>
              let (i, t1) ← term.Terms.node input3.t (expr_ast.Node.Let val val1 val2)
              Result.ok (core.result.Result.Ok i, { input3 with t := t1 })
            | core.result.Result.Err _ => Result.ok (r2, input3)
          | core.result.Result.Err _ => Result.ok (r1, input2)
        | core.result.Result.Err _ => Result.ok (r, input1)
      | scope_backend.NodeView.Proj n1 i a =>
        let (r, input1) ← restore nst { inp with t } a
        match r with
        | core.result.Result.Ok val =>
          let (i1, t1) ← term.Terms.node input1.t (expr_ast.Node.Proj n1 i val)
          Result.ok (core.result.Result.Ok i1, { input1 with t := t1 })
        | core.result.Result.Err _ => Result.ok (r, input1)
      | _ =>
        let s3 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t
        let node ← scope_backend.Storage.unpack s3 e
        let (i, t1) ← term.Terms.node t node
        Result.ok (core.result.Result.Ok i, { inp with t := t1 })) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
  cases Result.ok_injective hs2
  obtain ⟨n3, hview, h⟩ := bind_eq_ok h
  have hre' := hre.mono hg.2.1.cells
  obtain ⟨node, hcell⟩ := rawTermDenotes_cell hre'
  have hst0 := RestoreStep.terms hg
  have hn' : NestedRestoreAtLit t.scope gL nst pqs := hn.mono hg.2.1
  cases n3 with
  | App a b =>
    have shape := view_node_cell hg.1.terms.store.packed hg.1.terms.store.extra hview hcell
    subst node
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hre'
    obtain ⟨hst, hv⟩ := restore_pair (inp := { inp with t }) hr .App .app (fun _ _ _ _ _ hx hy => ⟨_, _, rfl, hx, hy⟩)
      (fun _ _ _ h => h) (fun _ _ h => h) hg.1 hn'
      ⟨ra, hra, fun i hi => hfe i (.inl hi), fun hl => hnl (.inl hl)⟩
      ⟨rb, hrb, fun i hi => hfe i (.inr hi), fun hl => hnl (.inr hl)⟩ h
    exact ⟨hst0.trans hst, hv⟩
  | Lam a b =>
    have shape := view_node_cell hg.1.terms.store.packed hg.1.terms.store.extra hview hcell
    subst node
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hre'
    obtain ⟨hst, hv⟩ := restore_pair (inp := { inp with t }) hr .Lam .lam (fun _ _ _ _ _ hx hy => ⟨_, _, rfl, hx, hy⟩)
      (fun _ _ _ h => h) (fun _ _ h => h) hg.1 hn'
      ⟨ra, hra, fun i hi => hfe i (.inl hi), fun hl => hnl (.inl hl)⟩
      ⟨rb, hrb, fun i hi => hfe i (.inr hi), fun hl => hnl (.inr hl)⟩ h
    exact ⟨hst0.trans hst, hv⟩
  | Pi a b =>
    have shape := view_node_cell hg.1.terms.store.packed hg.1.terms.store.extra hview hcell
    subst node
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hre'
    obtain ⟨hst, hv⟩ := restore_pair (inp := { inp with t }) hr .Pi .pi (fun _ _ _ _ _ hx hy => ⟨_, _, rfl, hx, hy⟩)
      (fun _ _ _ h => h) (fun _ _ h => h) hg.1 hn'
      ⟨ra, hra, fun i hi => hfe i (.inl hi), fun hl => hnl (.inl hl)⟩
      ⟨rb, hrb, fun i hi => hfe i (.inr hi), fun hl => hnl (.inr hl)⟩ h
    exact ⟨hst0.trans hst, hv⟩
  | Let a b c =>
    have shape := view_node_cell hg.1.terms.store.packed hg.1.terms.store.extra hview hcell
    subst node
    obtain ⟨ra, rb, rc, rfl, hra, hrb, hrc⟩ := raw_inv hcell hre'
    exact restore_let_ok hr hg hn' hra hrb hrc hfe hnl h
  | Proj nm idx a =>
    have shape := view_node_cell hg.1.terms.store.packed hg.1.terms.store.extra hview hcell
    subst node
    obtain ⟨ra, rfl, hra⟩ := raw_inv hcell hre'
    obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
    obtain ⟨hst1, hv1⟩ := hr hr1 hg.1 hn' ⟨ra, hra, fun i hi => hfe i hi, hnl⟩
    obtain ⟨hok1, hx1, -⟩ := hst1.grow
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hst0.trans hst1, fun v hv => by cases hv⟩
    | Ok val =>
      obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rv, hrv, hfv, hnlv⟩ := hv1 val rfl
      obtain ⟨hok2, hx2, -, hfound⟩ := terms_node_store_ok hok1 hnode
      have hraw2 := found_raw (r := .proj nm idx rv) hfound ⟨_, rfl, hrv.mono hx2.cells⟩
      refine ⟨(hst0.trans hst1).trans (RestoreStep.terms ⟨hok2, hx2, terms_node_scope hnode⟩), fun v hv => ?_⟩
      cases hv
      exact ⟨_, hraw2, hfv, hnlv⟩
  | _ => exact restore_dispatch_other_ok hg hre' hfe hnl h

private theorem restore_loop_lam_val_ok {gL : LitGate}
    {restore : inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)}
    {restore_loop : inductive.Nested → parse.Input → U32 → U32 →
      small_args.Arguments → U32 → Bool → U32 → Bool → U32 → U32 → U32 → U32 →
      Slice U32 → Slice U32 → core.slice.iter.Iter U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)}
    (hr : RestoreSpec gL restore) (hl : RestoreLoopSpec gL restore_loop)
    {n : inductive.Nested} {inp inp1 inp' : parse.Input} {t : term.Terms} {e f : U32}
    {args : small_args.Arguments}
    {n1 : U32} {empty : Bool} {n2 : U32} {empty1 : Bool} {aux nf template template1 nf1 : U32}
    {s s1 : Slice U32} {iter iter1 : core.slice.iter.Iter U32} {a x body val : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {pqs : List (U32 × RawTerm)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAtLit inp.t.scope gL n pqs)
    (hargs : ArgsOK args)
    (harg : ∀ y ∈ argsVal args, RawScopedLit inp.t.scope gL y (paramsF pqs))
    (hit : ∀ y ∈ sliceRest iter, RawScopedLit inp.t.scope gL y (paramsF pqs))
    (htm : RawScopedLit inp.t.scope gL template1 (paramsF pqs))
    (ha : a ∈ sliceRest iter) (hrest : sliceRest iter1 = (sliceRest iter).tail)
    (hview : scope_backend.Storage.view_node inp.t.scope template1 = Result.ok (.Lam x body))
    (hr1 : restore n inp a = Result.ok (.Ok val, inp1))
    (hsub : term.Terms.subst inp1.t body val = Result.ok (nf1, t))
    (h : restore_loop n { inp1 with t } e f args n1 empty n2 empty1 aux nf template nf1 s s1 iter1 =
      Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (paramsF pqs) := by
  obtain ⟨hst1, hv1⟩ := hr hr1 hok hn (hit a ha)
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  obtain ⟨rt, hrt, hft, hnlt⟩ := htm
  obtain ⟨node, hcell⟩ := rawTermDenotes_cell hrt
  have shape := view_node_cell hok.terms.store.packed hok.terms.store.extra hview hcell
  subst node
  obtain ⟨rx, ry, rfl, -, hry⟩ := raw_inv hcell hrt
  obtain ⟨rv, hrv, hfv, hnlv⟩ := hv1 val rfl
  obtain ⟨hst, hok2, hx2, hraw⟩ := terms_subst_ok hok1 (hry.mono hx1.cells) hrv hsub
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hv3⟩ := hl h hok2 (hn.mono hx12) hargs
    (fun y hy => (harg y hy).mono hx12 fun _ h => h)
    (fun y hy => (hit y (sliceRest_tail_mem hrest hy)).mono hx12 fun _ h => h)
    ⟨_, hraw, fun i hi => by
      rcases freeIn_substBlock hi with hi | ⟨w, hw, hi⟩
      · exact hft i (Or.inr hi)
      · rw [List.mem_singleton.mp hw] at hi; exact hfv i hi,
    fun hl => by
      rcases rawHasLit_substBlock hl with hl | ⟨w, hw, hl⟩
      · exact hnlt (.inr hl)
      · rw [List.mem_singleton.mp hw] at hl; exact hnlv hl⟩
  exact ⟨(hst1.trans (RestoreStep.terms ⟨hok2, hx2, hst⟩)).trans hst3, hv3⟩

private theorem restore_ok_lit (gL : LitGate) (recmap : Slice (U32 × U32)) :
    RestoreSpec gL fun nst inp e => inductive.Nested.restore nst inp e recmap := by
  refine inductive.Nested.restore.fixpoint_induct recmap (RestoreAllLoopSpec gL) (RestoreSpec gL) (RestoreAllSpec gL)
    (RestoreLoopSpec gL) (by unfold RestoreAllLoopSpec; admissible_call_eq_ok) (by unfold RestoreSpec; admissible_call_eq_ok)
    (by unfold RestoreAllSpec; admissible_call_eq_ok) (by unfold RestoreLoopSpec; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro restore_all_loop restore hal hr iter nst inp out r inp' pqs h hok hn hit hout
    dsimp only at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨RestoreStep.refl hok, fun v hv => by cases hv; exact hout⟩
    | some x =>
      have hx : x ∈ sliceRest iter := List.mem_of_mem_head? ho.symm
      obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
      obtain ⟨hst1, hv1⟩ := hr hr1 hok hn (hit x hx)
      obtain ⟨hok1, hx1, -⟩ := hst1.grow
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hst1, fun v hv => by cases hv⟩
      | Ok val =>
        obtain ⟨out1, hpush, h⟩ := bind_eq_ok h
        have hout1 := vec_push_val hpush
        obtain ⟨hst2, hv2⟩ := hal h hok1 (hn.mono hx1)
          (fun y hy => (hit y (sliceRest_tail_mem hrest hy)).mono hx1 fun _ h => h)
          (fun y hy => by
            rw [hout1] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact (hout y hy).mono hx1 fun _ h => h
            · rw [List.mem_singleton.mp hy]; exact hv1 val rfl)
        exact ⟨hst1.trans hst2, hv2⟩
  · intro restore restore_all restore_loop hr hal hl nst inp e r inp' pqs h hok hn he
    dsimp only at h
    obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨re, hre, hfe, hnl⟩ := he
    obtain ⟨hargs, -, hargsR⟩ := terms_spine_spec hok.terms.store.packed hok.terms.store.extra hre hsp
    have hargS : ∀ x ∈ argsVal args, RawScopedLit inp.t.scope gL x (paramsF pqs) := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := List.Forall₂.mem_left hargsR hx
      exact ⟨y, hxy, fun i hi => hfe i (freeIn_spine_arg hy hi), fun hl => hnl (rawHasLit_spine_arg hy hl)⟩
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    obtain ⟨n, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have key : (∃ t, s1 = .inl (nst, t) ∧ ScopeGrow inp.t t) ∨
        (∃ r1 inp1, s1 = .inr (r1, inp1) ∧ RestoreStep inp inp1 ∧
          ∀ v, r1 = .Ok v → RawScopedLit inp1.t.scope gL v (paramsF pqs)) := by
      cases n with
      | Const n2 empty =>
        obtain ⟨i1, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨o, it⟩, -, hs1⟩ := bind_eq_ok hs1
        cases o with
        | some p =>
          obtain ⟨old, new⟩ := p
          exact .inr (restore_const_some_ok hal hok hn hargs hargS hs1)
        | none =>
          obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨o1, it1⟩, hfind1, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
          have key3 : (∃ t1 aux nf, s3 = .inl (t1, aux, nf) ∧ ScopeGrow inp.t t1 ∧
              RawScopedLit t1.scope gL nf (paramsF pqs)) ∨ (∃ e2, s3 = .inr (.Err e2, inp)) := by
            cases o1 with
            | some p =>
              obtain ⟨k, base⟩ := p
              cases Result.ok_injective hs3
              have hmem : (k, base) ∈ nst.mapping.val := by
                have := slice_find_mem hfind1
                rwa [slice_iter_rest hi2] at this
              exact .inl ⟨inp.t, n2, base, rfl, ScopeGrow.refl hok, hn.2.2.2.2 _ hmem⟩
            | none =>
              obtain ⟨i3, -, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨o2, it2⟩, -, hs3⟩ := bind_eq_ok hs3
              cases o2 with
              | none =>
                cases Result.ok_injective hs3
                exact .inl ⟨inp.t, 0#u32, e, rfl, ScopeGrow.refl hok, ⟨re, hre, hfe, hnl⟩⟩
              | some t3 =>
                obtain ⟨c, old, aux⟩ := t3
                obtain ⟨i4, hi4, hs3⟩ := bind_eq_ok hs3
                obtain ⟨⟨o3, it3⟩, hfind3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨r3, hr3, hs3⟩ := bind_eq_ok hs3
                unfold core.option.Option.ok_or at hr3
                cases o3 with
                | none =>
                  cases Result.ok_injective hr3
                  obtain ⟨e2, -, hs3⟩ := bind_eq_ok hs3
                  cases Result.ok_injective hs3
                  exact .inr ⟨e2, rfl⟩
                | some p =>
                  obtain ⟨k, base⟩ := p
                  cases Result.ok_injective hr3
                  have hmem : (k, base) ∈ nst.mapping.val := by
                    have := slice_find_mem hfind3
                    rwa [slice_iter_rest hi4] at this
                  obtain ⟨rb, hrb, hfb, hnlb⟩ := hn.2.2.2.2 _ hmem
                  obtain ⟨⟨f1, args1⟩, hsp1, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨hargs1, -, hargsR1⟩ := terms_spine_spec hok.terms.store.packed hok.terms.store.extra hrb hsp1
                  obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨n3, -, hs3⟩ := bind_eq_ok hs3
                  cases n3 with
                  | Const _ baseEmpty =>
                    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨s6, -, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨⟨cf, t1⟩, hcon, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨s7, hs7, hs3⟩ := bind_eq_ok hs3
                    have hs7v := args_deref hargs1 hs7
                    obtain ⟨⟨i6, t2⟩, happs, hs3⟩ := bind_eq_ok hs3
                    cases Result.ok_injective hs3
                    obtain ⟨hokc, hxc, -, hrc⟩ := constant_store_ok hok hcon
                    obtain ⟨hok2, hx2, -, hraw⟩ := apps_store_ok hokc hrc
                      (by rw [hs7v]; exact hargsR1.imp fun _ _ h => h.mono hxc.cells) happs
                    refine .inl ⟨t2, aux, i6, rfl,
                      ⟨hok2, hxc.trans hx2, (constant_scope hcon).trans (apps_scope happs)⟩, _, hraw, fun i hi => ?_, fun hl => ?_⟩
                    · rcases freeIn_foldl_app hi with hi | ⟨x, hx, hi⟩
                      · simp [FreeIn] at hi
                      · exact hfb i (freeIn_spine_arg hx hi)
                    · rcases rawHasLit_foldl_app hl with hl | ⟨x, hx, hl⟩
                      · exact hl
                      · exact hnlb (rawHasLit_spine_arg hx hl)
                  | _ => simp at hs3
          cases s3 with
          | inl p =>
            obtain ⟨t1, aux, nf⟩ := p
            dsimp only at hs1
            obtain ⟨hg1, hnf⟩ : ScopeGrow inp.t t1 ∧ RawScopedLit t1.scope gL nf (paramsF pqs) := by
              rcases key3 with ⟨t1', aux', nf', hk, hg1, hnf⟩ | ⟨e2, hk⟩
              · cases hk; exact ⟨hg1, hnf⟩
              · cases hk
            refine restore_ite_elim hs1 (fun _ hs1 => ?_) (fun _ hs1 => ?_)
            · obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
              refine restore_ite_elim hs1 (fun _ hs1 => ?_) (fun _ hs1 => ?_)
              · obtain ⟨i4, -, hs1⟩ := bind_eq_ok hs1
                obtain ⟨⟨b, it4⟩, -, hs1⟩ := bind_eq_ok hs1
                have : ∃ e1, s1 = .inr (.Err e1, { inp with t := t1 }) :=
                  restore_ite_elim hs1 (fun _ h => restore_const_err_arm h) (fun _ h => restore_const_err_arm h)
                obtain ⟨e1, rfl⟩ := this
                exact .inr ⟨_, _, rfl, RestoreStep.terms hg1, fun v hv => by cases hv⟩
              · obtain ⟨⟨template, inp1⟩, hb, hs1⟩ := bind_eq_ok hs1
                obtain ⟨hstb, htmpl⟩ := nested_bind_lit hg1.1 (hn.mono hg1.2.1) hnf hb
                obtain ⟨s5, hs5, hs1⟩ := bind_eq_ok hs1
                have hs5v := args_deref hargs hs5
                obtain ⟨s6, hs6, hs1⟩ := bind_eq_ok hs1
                obtain ⟨iter, hiter, hs1⟩ := bind_eq_ok hs1
                unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
                cases Result.ok_injective hiter
                obtain ⟨⟨r2, inp2⟩, hr2, hs1⟩ := bind_eq_ok hs1
                cases Result.ok_injective hs1
                have hst1 := (RestoreStep.terms hg1).trans hstb
                obtain ⟨hok1, hx1, -⟩ := hst1.grow
                obtain ⟨hst2, hv2⟩ := hl hr2 hok1 (hn.mono hx1) hargs
                  (fun x hx => (hargS x hx).mono hx1 fun _ h => h)
                  (fun x hx => (hargS x (by
                    rw [← hs5v]
                    exact slice_index_to_mem hs6 x (by simpa [sliceRest] using hx))).mono hx1 fun _ h => h)
                  (htmpl.mono (TermArenasExtend.refl _) fun _ h => h.elim)
                exact .inr ⟨_, _, rfl, hst1.trans hst2, hv2⟩
            · cases Result.ok_injective hs1
              exact .inl ⟨t1, rfl, hg1⟩
          | inr p =>
            cases Result.ok_injective hs1
            rcases key3 with ⟨t1', aux', nf', hk, -, -⟩ | ⟨e2, hk⟩
            · cases hk
            · cases hk
              exact .inr ⟨_, _, rfl, RestoreStep.refl hok, fun v hv => by cases hv⟩
      | _ => exact .inl ⟨inp.t, (Result.ok_injective hs1).symm, ScopeGrow.refl hok⟩
    rcases key with ⟨t, rfl, hg⟩ | ⟨r1, inp1, rfl, hst, hv⟩
    · exact restore_dispatch_node_ok hr hg hn hre hfe hnl h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hst, hv⟩
  · intro restore_all_loop hal nst inp es r inp' pqs h hok hn hes
    dsimp only at h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
    cases Result.ok_injective hiter
    exact hal h hok hn (fun x hx => hes x (by simpa [sliceRest] using hx))
      (fun x hx => by simp [alloc.vec.Vec.with_capacity] at hx)
  · intro restore restore_all restore_loop hr hal hl n inp e f args n1 empty n2 empty1 aux nf template template1 s s1 iter
      r inp' pqs h hok hn hargs harg hit htm
    dsimp only at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨r1, inp1⟩, hr1, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨r2, inp2⟩, hr2, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact restore_loop_none_ok hal hok hn hargs harg htm hs3 hs4 hr2 hr1
    | some a =>
      have ha : a ∈ sliceRest iter := List.mem_of_mem_head? ho.symm
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs3
      cases Result.ok_injective hs3
      obtain ⟨n3, hview, hs2⟩ := bind_eq_ok hs2
      obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
      have hs42 : s4 = s2 := by cases s4 <;> exact Result.ok_injective hs2
      subst hs42
      cases n3 with
      | Lam x body =>
        obtain ⟨⟨r1, inp1⟩, hr1, hs4⟩ := bind_eq_ok hs4
        cases r1 with
        | Ok val =>
          obtain ⟨⟨nf1, t⟩, hsub, hs4⟩ := bind_eq_ok hs4
          rw [← Result.ok_injective hs4] at h
          dsimp only at h
          exact restore_loop_lam_val_ok (e := e) (f := f) (n1 := n1) (empty := empty)
            (n2 := n2) (empty1 := empty1) (aux := aux) (nf := nf) (template := template) (s := s) (s1 := s1)
            hr hl hok hn hargs harg hit htm ha hrest hview hr1 hsub h
        | Err e1 =>
          obtain ⟨hst1, _⟩ := hr hr1 hok hn (hit a ha)
          rw [← Result.ok_injective hs4] at h
          dsimp only at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hst1, fun v hv => by cases hv⟩
      | _ =>
        obtain ⟨e1, -, hs4⟩ := bind_eq_ok hs4
        rw [← Result.ok_injective hs4] at h
        dsimp only at h
        exact restore_loop_inr_ok hok h

/-! ### Restoring the recursors -/

theorem termClosed_of_scoped {t : term.Terms} {e : U32} (h : RawScoped t.scope e (fun _ => False)) :
    TermClosed t e := by
  obtain ⟨raw, hr, hf⟩ := h
  exact ⟨raw, hr, freeBound_eq_zero_iff.mpr fun i hi => hf i hi⟩

theorem termClosed_mono {t t' : term.Terms} {e : U32} (h : TermClosed t e)
    (hx : TermArenasExtend t.scope t'.scope) : TermClosed t' e :=
  termClosed_of_scoped (RawScoped.of_closed h hx)

theorem RowOK.scope_grow {t t' : term.Terms} {ev : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hg : ScopeGrow t t') : RowOK t' ev d := by
  obtain ⟨-, hx, hs⟩ := hg
  have hu : t'.u = t.u := by rw [hs]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨termClosed_mono h1 hx, fun val hints hk => (h2 val hints hk).mono hx.cells,
    fun np ni nm nmin rules k ind r hk hm => termClosed_mono (h3 np ni nm nmin rules k ind r hk hm) hx,
    fun np ni ctors rec refl nst all res idx hk => by rw [hu]; exact h4 np ni ctors rec refl nst all res idx hk,
    h5, h6, h7, h8⟩

theorem varOK_scoped {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} {pqs : List (U32 × RawTerm)} (hv : VarOK nodes locals v q) (hq : q ∈ pqs) :
    RawScoped nodes v (paramsF pqs) := by
  obtain ⟨ty, val, hc, -, -⟩ := hv
  refine ⟨.free q.1, .free hc, fun i hi => .inr ⟨q, hq, ?_⟩⟩
  change q.1 = i at hi
  rw [hi]

/-- `Nested::restore_binders`' loop (`inductive.rs:2833-2842`) opens the parameter binders with the
parameters, restores the body and binds the parameters back, preserving `gL`-literal freedom. -/
private theorem restore_binders_loop_lit (gL : LitGate) (recmap : Slice (U32 × U32)) (n : inductive.Nested) (lambda : Bool) :
    ∀ (iter : core.slice.iter.Iter U32) (i : parse.Input) (e : U32)
      (out : (core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.Nested.restore_binders_loop recmap iter n i e lambda = Result.ok out →
      ∀ pqs, StoreOK i.t.u.levels i.t.scope → NestedRestoreAtLit i.t.scope gL n pqs →
      (∀ x ∈ sliceRest iter, x ∈ n.params.val) → RawScopedLit i.t.scope gL e (paramsF pqs) →
      RestoreStep i out.2 ∧ ∀ v, out.1 = .Ok v → RawScopedLit out.2.t.scope gL v (fun _ => False) := by
  partial_induct inductive.Nested.restore_binders_loop
  intro loop ih iter i e out h pqs hok hn hit he
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    obtain ⟨⟨r, inp1⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨hst1, hv1⟩ := restore_ok_lit gL recmap hr hok hn he
    obtain ⟨hok1, hx1, -⟩ := hst1.grow
    cases r with
    | Ok val =>
      obtain ⟨⟨i1, inp2⟩, hb, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hst2, hcl⟩ := nested_bind_lit hok1 (hn.mono hx1) (hv1 val rfl) hb
      exact ⟨hst1.trans hst2, fun v hv => by cases hv; exact hcl⟩
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hst1, fun v hv => by cases hv⟩
  | some p =>
    have hp : p ∈ n.params.val := hit p (List.mem_of_mem_head? ho.symm)
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    obtain ⟨n1, hview, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨re, hre, hfe, hnl⟩ := he
    obtain ⟨node, hcell⟩ := rawTermDenotes_cell hre
    obtain ⟨q, hq, hvq⟩ := List.Forall₂.mem_left hn.2.1.1 hp
    obtain ⟨ty0, val0, hpc, -, -⟩ := hvq
    have hfp : ∀ j, FreeIn j (.free q.1) → paramsF pqs j.val := fun j hj => by
      change q.1 = j at hj; rw [← hj]; exact .inr ⟨q, hq, rfl⟩
    have step : ∀ b rb, s1 = .inl (iter1, b) → RawTermDenotes (termCell i.t.scope) b rb →
        (∀ j, FreeIn j rb → paramsF pqs j.val) → ¬ RawHasLit gL rb →
        RestoreStep i out.2 ∧ ∀ v, out.1 = .Ok v → RawScopedLit out.2.t.scope gL v (fun _ => False) := by
      intro b rb hs1' hrb hfb hnlb
      subst hs1'
      obtain ⟨⟨e1, t⟩, hsub, h⟩ := bind_eq_ok h
      obtain ⟨hst, hok1, hx1, hraw⟩ := terms_subst_ok hok hrb (.free hpc) hsub
      obtain ⟨hst2, hv2⟩ := ih _ _ _ _ h pqs hok1 (hn.mono hx1) (fun x hx => hit x (sliceRest_tail_mem hrest hx))
        ⟨_, hraw, fun j hj => by
          rcases freeIn_substBlock hj with hj | ⟨w, hw, hj⟩
          · exact hfb j hj
          · rw [List.mem_singleton.mp hw] at hj; exact hfp j hj,
        fun hl => by
          rcases rawHasLit_substBlock hl with hl | ⟨w, hw, hl⟩
          · exact hnlb hl
          · rw [List.mem_singleton.mp hw] at hl; exact hl⟩
      exact ⟨(RestoreStep.terms ⟨hok1, hx1, hst⟩).trans hst2, hv2⟩
    cases n1 with
    | Lam x b =>
      have hshape := view_node_cell hok.terms.store.packed hok.terms.store.extra hview hcell
      subst node
      obtain ⟨rx, rb, rfl, -, hrb⟩ := raw_inv hcell hre
      exact step b rb (Result.ok_injective hs1).symm hrb (fun j hj => hfe j (.inr hj)) (fun hl => hnl (.inr hl))
    | Pi x b =>
      have hshape := view_node_cell hok.terms.store.packed hok.terms.store.extra hview hcell
      subst node
      obtain ⟨rx, rb, rfl, -, hrb⟩ := raw_inv hcell hre
      exact step b rb (Result.ok_injective hs1).symm hrb (fun j hj => hfe j (.inr hj)) (fun hl => hnl (.inr hl))
    | _ =>
      obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      exact ⟨RestoreStep.refl hok, fun v hv => by cases hv⟩

/-- `Nested::restore_binders` (`inductive.rs:2826-2842`) restores a `gL`-literal-free term mentioning
only parameters to a closed `gL`-literal-free term. -/
private theorem restore_binders_lit {gL : LitGate} {nst : inductive.Nested} {inp inp' : parse.Input} {e : U32}
    {recmap : Slice (U32 × U32)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_binders nst inp e recmap = Result.ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAtLit inp.t.scope gL nst pqs)
    (he : RawScopedLit inp.t.scope gL e (paramsF pqs)) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScopedLit inp'.t.scope gL v (fun _ => False) := by
  unfold inductive.Nested.restore_binders at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨lam, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hiter
  cases Result.ok_injective hiter
  exact restore_binders_loop_lit gL recmap nst lam _ _ _ _ h pqs hok hn
    (fun x hx => by simp only [sliceRest, List.drop_zero] at hx; exact hx) he

/-- `Nested::restore_binders` (`inductive.rs:2826-2842`) restores a term that mentions only parameters to
a closed term. -/
theorem restore_binders_ok {nst : inductive.Nested} {inp inp' : parse.Input} {e : U32}
    {recmap : Slice (U32 × U32)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_binders nst inp e recmap = Result.ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope nst pqs)
    (he : RawScoped inp.t.scope e (paramsF pqs)) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope v (fun _ => False) :=
  let ⟨hst, hv⟩ := restore_binders_lit h hok hn.toLitOff (RawScopedLit.of_off he)
  ⟨hst, fun v eq => (hv v eq).toScoped⟩

private theorem restore_recursor_loop_lit (gL : LitGate) (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Rule) (input : parse.Input) (newrules : alloc.vec.Vec env.Rule)
      (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
        ((core.result.Result env.Decl (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.Nested.restore_recursor_loop recmap iter self input newrules = Result.ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAtLit input.t.scope gL self pqs →
      (∀ rule ∈ iter.val, TermClosed input.t rule.rhs ∧
        ∀ r, RawTermDenotes (termCell input.t.scope) rule.rhs r → ¬ RawHasLit gL r) →
      (∀ rule ∈ newrules.val, TermClosed input.t rule.rhs ∧
        ∀ r, RawTermDenotes (termCell input.t.scope) rule.rhs r → ¬ RawHasLit gL r) →
      match out with
      | .inl (_, input2, newrules') => RestoreStep input input2 ∧
          ∀ rule ∈ newrules'.val, TermClosed input2.t rule.rhs ∧
            ∀ r, RawTermDenotes (termCell input2.t.scope) rule.rhs r → ¬ RawHasLit gL r
      | .inr (r, input2) => RestoreStep input input2 ∧ ∀ d, r ≠ .Ok d := by
  partial_induct inductive.Nested.restore_recursor_loop
  intro loop ih iter input newrules out h hok hn hit hnew
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨rule, rfl, hval⟩
  · cases Result.ok_injective h
    exact ⟨RestoreStep.refl hok, hnew⟩
  · obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, it1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨ctor, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hr, h⟩ := bind_eq_ok h
    have hmem : rule ∈ iter.val := by rw [hval]; exact List.mem_cons_self
    obtain ⟨hclR, hnlR⟩ := hit rule hmem
    obtain ⟨hst1, hv1⟩ := restore_binders_lit hr hok hn
      (RawScopedLit.of_scoped_noLit (RawScoped.of_closed hclR (TermArenasExtend.refl _)) hnlR)
    obtain ⟨hok1, hx1, -⟩ := hst1.grow
    cases r with
    | Ok val =>
      obtain ⟨nr1, hpush, h⟩ := bind_eq_ok h
      have hnr := vec_push_val hpush
      have hrec := ih _ _ _ _ h hok1 (hn.mono hx1)
        (fun rl hrl => by
          obtain ⟨hc, hl⟩ := hit rl (by rw [hval]; exact List.mem_cons_of_mem _ hrl)
          obtain ⟨r0, hr0, _⟩ := hc
          exact ⟨termClosed_mono ⟨r0, hr0, by assumption⟩ hx1, fun r' hr' => by
            rw [RawTermDenotes.functional hr' (hr0.mono hx1.cells)]; exact hl r0 hr0⟩)
        (fun rl hrl => by
          rw [hnr] at hrl
          rcases List.mem_append.mp hrl with hrl | hrl
          · obtain ⟨hc, hl⟩ := hnew rl hrl
            obtain ⟨r0, hr0, _⟩ := hc
            exact ⟨termClosed_mono ⟨r0, hr0, by assumption⟩ hx1, fun r' hr' => by
              rw [RawTermDenotes.functional hr' (hr0.mono hx1.cells)]; exact hl r0 hr0⟩
          · rw [List.mem_singleton.mp hrl]
            obtain ⟨rv, hrv, hfv, hnlv⟩ := hv1 val rfl
            exact ⟨termClosed_of_scoped ⟨rv, hrv, hfv⟩, fun r' hr' => by
              rw [RawTermDenotes.functional hr' hrv]; exact hnlv⟩)
      rcases out with ⟨_, inp2, nr2⟩ | ⟨r2, inp2⟩
      · obtain ⟨hst2, hnr2⟩ := hrec
        exact ⟨hst1.trans hst2, hnr2⟩
      · obtain ⟨hst2, hne⟩ := hrec
        exact ⟨hst1.trans hst2, hne⟩
    | Err e =>
      cases Result.ok_injective h
      exact ⟨hst1, fun d hd => by cases hd⟩

/-- `Nested::restore_recursor`'s loop (`inductive.rs:2783-2825`) restores each rule's right-hand side. -/
theorem restore_recursor_loop_ok (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Rule) (input : parse.Input) (newrules : alloc.vec.Vec env.Rule)
      (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
        ((core.result.Result env.Decl (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.Nested.restore_recursor_loop recmap iter self input newrules = Result.ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAt input.t.scope self pqs →
      (∀ rule ∈ iter.val, TermClosed input.t rule.rhs) → (∀ rule ∈ newrules.val, TermClosed input.t rule.rhs) →
      match out with
      | .inl (_, input2, newrules') => RestoreStep input input2 ∧ ∀ rule ∈ newrules'.val, TermClosed input2.t rule.rhs
      | .inr (r, input2) => RestoreStep input input2 ∧ ∀ d, r ≠ .Ok d := by
  intro iter input newrules out h hok hn hit hnew
  have hres := restore_recursor_loop_lit ⟨false, false⟩ recmap self pqs iter input newrules out h hok hn.toLitOff
    (fun rl hrl => ⟨hit rl hrl, fun _ _ => rawHasLit_off⟩) (fun rl hrl => ⟨hnew rl hrl, fun _ _ => rawHasLit_off⟩)
  cases out with
  | inl v => exact ⟨hres.1, fun rl hrl => (hres.2 rl hrl).1⟩
  | inr v => exact hres

private theorem restore_recursor_lit {gL : LitGate} {nst : inductive.Nested} {inp inp' : parse.Input} {d : env.Decl}
    {recmap : Slice (U32 × U32)} {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_recursor nst inp d recmap = Result.ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAtLit inp.t.scope gL nst pqs)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hd : RowOK inp.t inp.env d)
    (hnl : RowNoLit inp.t.scope gL d) :
    RestoreStep inp inp' ∧ ∀ d', r = .Ok d' → RowOK inp'.t inp.env d' ∧ RowNoLit inp'.t.scope gL d' := by
  unfold inductive.Nested.restore_recursor at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, it⟩, hfind, h⟩ := bind_eq_ok h
  obtain ⟨nm, hname, h⟩ := bind_eq_ok h
  have hnm : nm = d.name ∨ ∃ p ∈ recmap.val, nm = p.2 := by
    cases o with
    | none => exact .inl (Result.ok_injective hname).symm
    | some p =>
      have hp := slice_find_mem hfind
      unfold core.slice.Slice.iter at hi
      cases Result.ok_injective hi
      obtain ⟨k, new⟩ := p
      exact .inr ⟨(k, new), by simpa [sliceRest] using hp, (Result.ok_injective hname).symm⟩
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, hv1⟩ := restore_binders_lit hr1 hok hn
    (RawScopedLit.of_scoped_noLit (RawScoped.of_closed hd.1 (TermArenasExtend.refl _)) hnl.1)
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨hst1, fun d hd => by cases hd⟩
  | Ok val =>
    cases hk : d.kind with
    | Recursor params indices motives minors rules k induct =>
      rw [hk] at h
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      unfold alloc.vec.IntoIteratorVec.into_iter at hiter
      cases Result.ok_injective hiter
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hloop := restore_recursor_loop_lit gL recmap nst pqs _ _ _ _ hs hok1 (hn.mono hx1)
        (fun rl hrl => by
          have hcl := hd.2.2.1 params indices motives minors rules k induct rl hk hrl
          have ⟨r0, hr0, _⟩ := hcl
          exact ⟨termClosed_mono hcl hx1, fun r' hr' => by
            rw [RawTermDenotes.functional hr' (hr0.mono hx1.cells)]
            exact hnl.2 params indices motives minors rules k induct hk rl hrl r0 hr0⟩)
        (fun rl hrl => by simp [alloc.vec.Vec.new] at hrl)
      rcases s with ⟨self1, inp2, newrules⟩ | ⟨r2, inp2⟩
      · obtain ⟨hst2, hnr⟩ := hloop
        obtain ⟨hok2, hx2, -⟩ := hst2.grow
        obtain ⟨i1, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨o1, it1⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨induct1, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨hst1.trans hst2, fun d' hd' => ?_⟩
        cases hd'
        obtain ⟨rv, hrv, hfv, hnlv⟩ := (hv1 val rfl).mono hx2 fun _ h => h
        refine ⟨⟨termClosed_of_scoped ⟨rv, hrv, hfv⟩, fun val hints hk' => (by cases hk'),
          fun np ni nm' nmin rls k' ind rl hk' hrl => by cases hk'; exact (hnr rl hrl).1,
          fun np ni ctors rec refl nst' all res idx hk' => (by cases hk'),
          fun parent cparams fields hk' => (by cases hk'), fun text htext hres => ?_, ?_, fun q hk' => (by cases hk')⟩,
          ⟨fun r' hr' => by rw [RawTermDenotes.functional hr' hrv]; exact hnlv,
            fun np ni nm' nmin rls k' ind hk' rl hrl r' hr' => by cases hk'; exact (hnr rl hrl).2 r' hr'⟩⟩
        · rcases hnm with rfl | ⟨p, hp, rfl⟩
          · exact ⟨(hd.2.2.2.2.2.1 text htext hres).1, rfl⟩
          · exact absurd hres ((hrecmap p hp).2 text htext)
        · rcases hnm with rfl | ⟨p, hp, rfl⟩
          · exact hd.2.2.2.2.2.2.1
          · exact (hrecmap p hp).1
      · obtain ⟨hst2, hne⟩ := hloop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hst1.trans hst2, fun d' hd' => absurd hd' (hne d')⟩
    | _ =>
      rw [hk] at h
      simp at h

/-- `Nested::restore_recursor` (`inductive.rs:2759-2825`) restores an admissible generated recursor to an
admissible recursor over the grown terms, renamed to an unreserved interned name. -/
theorem restore_recursor_ok {nst : inductive.Nested} {inp inp' : parse.Input} {d : env.Decl}
    {recmap : Slice (U32 × U32)} {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_recursor nst inp d recmap = Result.ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope nst pqs)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hd : RowOK inp.t inp.env d) :
    RestoreStep inp inp' ∧ ∀ d', r = .Ok d' → RowOK inp'.t inp.env d' :=
  let ⟨hst, hd'⟩ := restore_recursor_lit h hok hn.toLitOff hrecmap hd RowNoLit.of_off
  ⟨hst, fun d' eq => (hd' d' eq).1⟩

private theorem restore_recursors_loop_lit (gL : LitGate) (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Decl) (input : parse.Input) (restored : alloc.vec.Vec env.Decl)
      (out : (core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.Nested.restore_recursors_loop recmap iter self input restored = Result.ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAtLit input.t.scope gL self pqs →
      (∀ p ∈ recmap.val, RecGood input.env p.2) →
      (∀ d ∈ iter.val, RowOK input.t input.env d ∧ RowNoLit input.t.scope gL d) →
      (∀ d ∈ restored.val, RowOK input.t input.env d ∧ RowNoLit input.t.scope gL d) →
      RestoreStep input out.2 ∧ ∀ v, out.1 = .Ok v → ∀ d ∈ v.val, RowOK out.2.t input.env d ∧ RowNoLit out.2.t.scope gL d := by
  partial_induct inductive.Nested.restore_recursors_loop
  intro loop ih iter input restored out h hok hn hrec hit hres
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, hval⟩
  · cases Result.ok_injective h
    exact ⟨RestoreStep.refl hok, fun v hv => by cases hv; exact hres⟩
  · obtain ⟨⟨r, input1⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨hdOK, hdNL⟩ := hit d (by rw [hval]; exact List.mem_cons_self)
    obtain ⟨hst1, hv1⟩ := restore_recursor_lit hr hok hn hrec hdOK hdNL
    have hg1 := hst1.grow
    have henv : input1.env = input.env := by have e := congrArg parse.Input.env hst1.1; exact e
    have liftNL : ∀ d', RowOK input.t input.env d' → RowNoLit input.t.scope gL d' →
        RowNoLit input1.t.scope gL d' := fun d' hokD hnlD => by
      refine ⟨fun r' hr' => ?_, fun np ni nm nmin rls k ind hk rl hrl r' hr' => ?_⟩
      · obtain ⟨r0, hr0, _⟩ := hokD.1
        rw [RawTermDenotes.functional hr' (hr0.mono hg1.2.1.cells)]; exact hnlD.1 r0 hr0
      · obtain ⟨r0, hr0, _⟩ := hokD.2.2.1 np ni nm nmin rls k ind rl hk hrl
        rw [RawTermDenotes.functional hr' (hr0.mono hg1.2.1.cells)]
        exact hnlD.2 np ni nm nmin rls k ind hk rl hrl r0 hr0
    cases r with
    | Ok val =>
      obtain ⟨res1, hpush, h⟩ := bind_eq_ok h
      have hr1 := vec_push_val hpush
      obtain ⟨hst2, hv2⟩ := ih _ _ _ _ h hg1.1 (hn.mono hg1.2.1) (by rw [henv]; exact hrec)
        (fun d' hd' => by
          obtain ⟨h1, h2⟩ := hit d' (by rw [hval]; exact List.mem_cons_of_mem _ hd')
          exact ⟨by rw [henv]; exact h1.scope_grow hg1, liftNL d' h1 h2⟩)
        (fun d' hd' => by
          rw [hr1] at hd'
          rcases List.mem_append.mp hd' with hd' | hd'
          · obtain ⟨h1, h2⟩ := hres d' hd'
            exact ⟨by rw [henv]; exact h1.scope_grow hg1, liftNL d' h1 h2⟩
          · rw [List.mem_singleton.mp hd']; rw [henv]; exact hv1 val rfl)
      refine ⟨hst1.trans hst2, fun v hv d' hd' => ?_⟩
      have h2 := hv2 v hv d' hd'
      exact ⟨by rw [← henv]; exact h2.1, h2.2⟩
    | Err e =>
      cases Result.ok_injective h
      exact ⟨hst1, fun v hv => by cases hv⟩

/-- The nested pass's state over the terms `t`: its parameters and container applications are scoped as
`NestedRestoreAt` states for some parameter telescope. -/
def NestedRestoreOK (t : term.Terms) (nst : inductive.Nested) : Prop :=
  ∃ pqs, NestedRestoreAt t.scope nst pqs

theorem NestedRestoreOK.mono {t t' : term.Terms} {nst : inductive.Nested} (h : NestedRestoreOK t nst)
    (hx : TermArenasExtend t.scope t'.scope) : NestedRestoreOK t' nst := by
  obtain ⟨pqs, hn⟩ := h
  exact ⟨pqs, hn.mono hx⟩

/-- `Nested::restore_recursors` (`inductive.rs:2330-2341`) preserves `RowOK` and `RowNoLit gL` when the
nested pass state and generated recursors hold no `gL`-gated literals. -/
theorem restore_recursors_lit {gL : LitGate} {nst : inductive.Nested} {inp inp' : parse.Input}
    {generated restored : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)}
    (h : inductive.Nested.restore_recursors nst inp generated recmap = Result.ok (.Ok restored, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hnst : NestedRestoreOKLit inp.t gL nst)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2)
    (hrows : ∀ d ∈ generated.val, RowOK inp.t inp.env d ∧ RowNoLit inp.t.scope gL d) :
    inp' = { inp with t := inp'.t } ∧ TermsGrow inp.t inp'.t ∧
      ∀ d ∈ restored.val, RowOK inp'.t inp.env d ∧ RowNoLit inp'.t.scope gL d := by
  obtain ⟨pqs, hn⟩ := hnst
  unfold inductive.Nested.restore_recursors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold alloc.vec.IntoIteratorVec.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hst, hv⟩ := restore_recursors_loop_lit gL recmap nst pqs _ _ _ _ h hok hn hrecmap hrows
    (fun d hd => by simp [alloc.vec.Vec.new] at hd)
  obtain ⟨he, hg⟩ := hst
  exact ⟨he, hg.termsGrow, fun d hd => hv _ rfl d hd⟩

/-- `Nested::restore_recursors` (`inductive.rs:2330-2341`) rewrites the generated recursors back to the
nested types: only the terms change, growing and keeping their invariants, and
admissible generated recursors restore to admissible recursors over the grown terms, renamed to
unreserved interned names. -/
theorem restore_recursors_ok {nst : inductive.Nested} {inp inp' : parse.Input}
    {generated restored : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)}
    (h : inductive.Nested.restore_recursors nst inp generated recmap = Result.ok (.Ok restored, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hnst : NestedRestoreOK inp.t nst)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hrows : ∀ d ∈ generated.val, RowOK inp.t inp.env d) :
    inp' = { inp with t := inp'.t } ∧ TermsGrow inp.t inp'.t ∧
      ∀ d ∈ restored.val, RowOK inp'.t inp.env d := by
  obtain ⟨pqs, hn⟩ := hnst
  obtain ⟨he, hg, hres⟩ := restore_recursors_lit (gL := ⟨false, false⟩) h hok ⟨pqs, hn.toLitOff⟩ hrecmap
    (fun d hd => ⟨hrows d hd, RowNoLit.of_off⟩)
  exact ⟨he, hg, fun d hd => (hres d hd).1⟩


end Layered.Check
