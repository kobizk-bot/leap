import Layered.Check.ValidateFrameProof
import Layered.Check.RecordedStore
import Layered.Check.CheckBlockBasics
import Layered.Check.HolderTransport
import Layered.Check.ValidateAllDeps
import Layered.Check.BlockNameMap

/-!
# Checking an Inductive Block

Verdict recording supplies the input for the block's closedness and literal checks. Recursor name reservation preserves the recorded map. After generation, the inductive metadata rows replace the formers' rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The recursor records a block supplies. -/
private theorem string_support_context {a b : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support a = Result.ok (r, b)) :
    b.context = a.context := by
  obtain ⟨_, rfl⟩ := string_literal_support_package h
  rfl

private theorem dependency_walk_context :
    ∀ todo a out, parse.Input.check_dependencies_loop_loop todo a = Result.ok out →
      out.2.1.context = a.context := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo a out h
  obtain ⟨⟨o, todo1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some e =>
    obtain ⟨s, -, h⟩ := bind_eq_ok h
    obtain ⟨nv, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1_ctx : match s1 with
        | .inl _ => True
        | .inr (.inl p) => p.1.context = a.context
        | .inr (.inr p) => p.2.1.context = a.context := by
      cases nv with
      | Let a1 b1 c1 =>
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _⟩, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _, _⟩, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _⟩, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _, _⟩, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨b3, _⟩, -, hs1⟩ := bind_eq_ok hs1
        cases b3 with
        | true => cases Result.ok_injective hs1; rfl
        | false =>
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1; rfl
      | Proj n _ a1 =>
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _⟩, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _, _⟩, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r, -, hs1⟩ := bind_eq_ok hs1
        cases r <;> (cases Result.ok_injective hs1; rfl)
      | _ =>
        unwind hs1 using [string_support_context]
        all_goals (cases Result.ok_injective hs1; trivial)
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hs2_ctx : match s2 with
        | .inl p => p.1.context = a.context
        | .inr t => t.2.1.context = a.context := by
      cases s1 with
      | inr s3 =>
        cases Result.ok_injective hs2
        cases s2 <;> exact hs1_ctx
      | inl t =>
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, _⟩, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨b2, _⟩, -, hs2⟩ := bind_eq_ok hs2
        cases b2 with
        | true => cases Result.ok_injective hs2; rfl
        | false =>
          obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2; rfl
    cases s2 with
    | inl p => exact (ih _ _ _ h).trans hs2_ctx
    | inr t => cases Result.ok_injective h; exact hs2_ctx

private theorem monotonic_walk_context :
    ∀ todo a out, parse.Input.check_dependencies_monotonic_loop_loop todo a = Result.ok out →
      out.2.1.context = a.context := by
  partial_induct parse.Input.check_dependencies_monotonic_loop_loop
  intro loop ih todo a out h
  unwind h using [string_support_context]
  all_goals first
    | (cases Result.ok_injective h; first | rfl | assumption)
    | (have same := ih _ _ _ h; first | exact same | exact same.trans ‹_›)

private theorem mark_dependency_context {a b : parse.Input} {root : U32} {old : Bool}
    (h : parse.Input.mark_dependency a root = Result.ok (old, b)) :
    b.context = a.context := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem check_dependency_context {a b : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies a root = Result.ok (r, b)) :
    b.context = a.context := by
  unfold parse.Input.check_dependencies at h
  cases hrec : a.recording_deps with
  | false =>
    simp only [hrec, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨old, marked⟩, hmark, h⟩ := bind_eq_ok h
    have same := mark_dependency_context hmark
    cases old with
    | true => cases Result.ok_injective h; exact same
    | false =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _, _⟩, hwalk, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact (dependency_walk_context _ _ _ hwalk).trans same
  | true =>
    simp only [hrec, ↓reduceIte] at h
    obtain ⟨old, -, h⟩ := bind_eq_ok h
    cases old with
    | true => cases Result.ok_injective h; rfl
    | false =>
      unfold parse.Input.check_dependencies_monotonic at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, _, _⟩, hwalk, h⟩ := bind_eq_ok h
      have same := monotonic_walk_context _ _ _ hwalk
      cases res <;> simp only [core.result.Result.is_err, bind_ok] at h
      · cases Result.ok_injective h; exact same
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact same

private theorem validate_rules_context {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (inp : parse.Input) out,
      inductive.validate_all_loop0_loop0 iter inp n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o = Result.ok out →
      (litOut out).context = inp.context := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter inp out h
  unwind h using [check_dependency_context]
  all_goals first
    | (cases Result.ok_injective h; first | rfl | assumption)
    | (have same := ih _ _ _ h; exact same.trans ‹_›)

private theorem validate_rules_context' {n0 : U32}
    {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {iter : core.slice.iter.Iter env.Rule} {inp : parse.Input} {out}
    (h : inductive.validate_all_loop0_loop0 iter inp n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o = Result.ok out) :
    (litOut out).context = inp.context :=
  validate_rules_context _ _ _ h

private theorem validate_loop_context :
    ∀ iter inp out, inductive.validate_all_loop0 iter inp = Result.ok out → out.2.context = inp.context := by
  partial_induct inductive.validate_all_loop0
  intro loop ih iter inp out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
      have h1 := check_dependency_context hdep
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact h1
      | Ok _ =>
        obtain ⟨d1, -, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hsCtx : match s with
            | .inl p => p.1.context = input1.context
            | .inr p => p.2.context = input1.context := by
          rcases d1 with ⟨_, _, _, kind, _, _, _⟩
          cases kind with
          | Recursor _ _ _ _ _ _ _ =>
            obtain ⟨_, -, hs⟩ := bind_eq_ok hs
            obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
            have hr := validate_rules_context' hs1
            cases s1 <;> (cases Result.ok_injective hs; exact hr)
          | _ => cases Result.ok_injective hs; rfl
        cases s with
        | inr p => cases Result.ok_injective h; exact hsCtx.trans h1
        | inl p =>
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r2, _⟩, -, h⟩ := bind_eq_ok h
          cases r2 with
          | Ok _ => exact (ih _ _ _ h).trans (hsCtx.trans h1)
          | Err _ => cases Result.ok_injective h; exact hsCtx.trans h1

/-- Validating the block keeps its captured context. -/
theorem validate_all_context {a b : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all a used = Result.ok (r, b)) : b.context = a.context := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  exact validate_loop_context _ _ _ h

/-- The tail of `inductive::check_block` (`inductive.rs:593-602`): the metadata rows replace the
formers' and `validate_all` revisits the names `used`. Once the input satisfies the environment
invariant over some rows, the metadata rows keep it, and every name of `used` has a row that is safe
when its text is reserved. -/
theorem block_tail_ok {inX input5 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinst : inductive.install_inductive_metadata inX (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input5)
    (hval : inductive.validate_all input5 used = Result.ok (.Ok (), out)) :
    ∀ R : U32 → Option env.Decl, StoreOK inX.t.u.levels inX.t.scope → LevelArenaWF inX.t.u.levels →
      InstOK inX.t → EnvOK inX.t inX.env inX.context R →
      res.val < arenaLen inX.t.u.levels → (∀ i ∈ inds.val, DeclFacts inX.t inX.env i.d) →
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
        out.package_verdicts = inX.package_verdicts ∧ out.env.names = inX.env.names ∧ out.env.name_map = inX.env.name_map ∧
        out.env.name_keys = inX.env.name_keys ∧ out.env.name_intern = inX.env.name_intern ∧
        (NameTablesOK inX.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧
        LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
        TermArenasExtend inX.t.scope out.t.scope ∧ ArenaExtends inX.t.u.levels out.t.u.levels ∧
        EnvOK out.t out.env out.context
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
        (DepClosed inX → DepClosed out ∧ out.recording_deps = inX.recording_deps ∧
          (inX.recording_deps = false → out.stream_memo = inX.stream_memo)) ∧
        ∀ n, SetMem used n →
          ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
            = some d ∧ (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
              d.unsafe_ = false ∧ d.«partial» = false) ∧
              ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t out.env ctx d = Result.ok (.Ok (), t') := by
  intro R hokR hlwR hinstR hER hres' hfsR
  obtain ⟨hinp5, hn5, hm5, hk5, hi5, ds, hds, hE5⟩ := install_inductive_metadata_ok hinst hER hres'
    (fun i hi => hfsR i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hds
  obtain ⟨hev6, hck6, hch6, hsafe6, hvalid6⟩ := validate_all_safe hval hE5.table hE5.namesWF
  have ht5 : input5.t = inX.t := by rw [hinp5]
  have hc5 : input5.package_verdicts = inX.package_verdicts := by rw [hinp5]
  obtain ⟨hok6, hlw6, hinst6, hxN6, hxL6⟩ :=
    hch6.grow (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR) (by rw [ht5]; exact hinstR)
  rw [ht5] at hxN6 hxL6
  have hE6 : EnvOK out.t out.env out.context
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) := by
    have hctx : out.context = inX.context := (validate_all_context hval).trans (by rw [hinp5])
    rw [hev6, hctx]
    exact hE5.grow hxN6 hlwR.mem hlw6.mem hxL6
  refine ⟨ds, hds, by rw [hck6, hc5], by rw [hev6, hn5], by rw [hev6, hm5], by rw [hev6, hk5],
    by rw [hev6, hi5], fun hnt => hnt.congr (by rw [hev6, hn5]) (by rw [hev6, hm5]) (by rw [hev6, hk5])
      (by rw [hev6, hi5]), hok6, hlw6, hinst6, hxN6, hxL6, hE6, fun hdc4 => ?_, fun n hmem => ?_⟩
  · have hdc5 : DepClosed input5 :=
      DepClosed.grow hdc4 (by rw [ht5]; exact TermArenasExtend.refl _)
        (fun n hn => declared_of_rows hE5.table (by rw [hinp5]) hn (foldl_update_isSome _ _ _ (declared_rows hER.table hn)))
        (by rw [hinp5]) (by rw [hinp5]) (by rw [hinp5])
    obtain ⟨hdcO, hrO, hgO⟩ := validate_all_frame hval hE5.table (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR)
      (by rw [ht5]; exact hinstR) hdc5
    have hr5 : input5.recording_deps = inX.recording_deps := by rw [hinp5]
    have ho5 : input5.stream_memo = inX.stream_memo := by rw [hinp5]
    exact ⟨hdcO, hrO.trans hr5, fun h0 => (hgO (hr5.trans h0)).trans ho5⟩
  obtain ⟨d, hd, hs⟩ := hsafe6 n hmem
  obtain ⟨d', hd', t, t', c, hv⟩ := hvalid6 n hmem
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  exact ⟨d, hd, fun text hc ht => hs text (by rw [← hev6]; exact hc) ht, t, t', c, by rw [hev6]; exact hv⟩


/-- A successful block check with generated recursors preserves total name-map lookups. -/
theorem check_block_generated_name_map_total {input out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} (total : NameMapTotal input.env)
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    NameMapTotal out.env := by
  unfold inductive.check_block at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨store, recorded⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, checkedInput, checkedStore⟩, hcheck, h⟩ := bind_eq_ok h
  obtain ⟨after, hreturn, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have he : recorded.env = input.env := by
    unfold parse.Input.take_package_store at htake
    unwind htake
    cases Result.ok_injective htake
    rfl
  have hout : after.env = checkedInput.env := by
    unfold parse.Input.return_package_verdicts at hreturn
    unwind hreturn
    cases Result.ok_injective hreturn
    rfl
  rw [hout]
  exact check_block_store_generated_total hcheck (he.symm ▸ total)

end Layered.Check
