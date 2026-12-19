import Layered.Check.PackageVerdicts
import Layered.Check.GenerateInnerBasics
import Layered.Check.InductiveClosed
import Layered.Check.ReserveNames
import Layered.Check.Uniform
import Layered.Check.EnvTransaction
import Layered.Check.SpellTrack

/-!
# Inductive Block Frames

The metadata rows, recursor name reservation, the literal checks' input frame, the dependency fields an input carries,
and the frames the passes around block generation provide.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The metadata row `install_inductive_metadata` installs for the family `ik.1` with index level `ik.2`. -/
def MetaRow (recursive reflexive : Bool) (nested : Usize) (result : U32) (ik : inductive.Ind × U32)
    (d : env.Decl) : Prop :=
  ∃ ident : alloc.sync.Arc env.Identity, d = { ik.1.d with
    kind := (env.Kind.Inductive ik.1.params ik.1.indices ik.1.ctors recursive reflexive nested ik.1.all result ik.2),
    identity := some ident }

theorem RowOK.metaRow {t : term.Terms} {ev : env.Environment} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {ik : inductive.Ind × U32} {d : env.Decl} (hd : MetaRow recursive reflexive nested result ik d)
    (hf : DeclFacts t ev ik.1.d) (hres : result.val < arenaLen t.u.levels) : RowOK t ev d := by
  obtain ⟨ident, rfl⟩ := hd
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk; exact hres
  · intro _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- `inductive::install_inductive_metadata` loop (`inductive.rs:2925-2955`): each family's row is
replaced by its metadata row, keeping the environment invariant. -/
theorem install_inductive_metadata_loop_ok (recursive reflexive : Bool) (nested : Usize) (result : U32)
    {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok res →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
      res.env.name_keys = inp.env.name_keys ∧ res.env.name_intern = inp.env.name_intern ∧
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        EnvOK t res.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h rows hE hres hfs
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h1
    cases Result.ok_injective h1
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, [], .nil, hE⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
    obtain ⟨a, -, h5⟩ := bind_eq_ok h4
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h5
    have hdd := decl_clone_eq hd
    subst d
    rw [vec_clone_ok (fun _ => rfl)] at hv hv1
    have hvv := Result.ok_injective hv
    have hvv1 := Result.ok_injective hv1
    subst v v1
    rw [hfst] at hfs
    have hrowd : MetaRow recursive reflexive nested result (i1, index)
        { i1.d with
          kind := (env.Kind.Inductive i1.params i1.indices i1.ctors recursive reflexive nested i1.all result index),
          identity := some a } := ⟨a, rfl⟩
    have hrow := RowOK.metaRow hrowd (hfs i1 List.mem_cons_self) hres
    obtain ⟨hE1, hinp1⟩ := EnvOK.replace hE hrep hrow
    obtain ⟨-, hnames, hmap, hkeys, hint, -⟩ := replace_rows hE.table hrep
    obtain ⟨hres', hn2, hm2, hk2, hi2, ds, hds, hE2⟩ := ih iter1 inp1 res h6 _ hE1 hres (fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hfs i (List.mem_cons_of_mem _ hi)
      exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
    refine ⟨by rw [hres', hinp1], by rw [hn2, hnames], by rw [hm2, hmap], by rw [hk2, hkeys], by rw [hi2, hint], _ :: ds,
      by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds, by simpa using hE2⟩

/-- `inductive::install_inductive_metadata` (`inductive.rs:2925-2955`): the formers' rows are replaced by
their metadata rows, keeping the environment invariant, and only the environment changes. -/
theorem install_inductive_metadata_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {index_levels : Slice U32} {rows : U32 → Option env.Decl}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = Result.ok inp')
    (hE : EnvOK t inp.env ctx rows) (hres : result.val < arenaLen t.u.levels)
    (hfs : ∀ i ∈ inds.val, DeclFacts t inp.env i.d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      inp'.env.name_intern = inp.env.name_intern ∧ ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) (inds.val.zip index_levels.val) ds ∧
        EnvOK t inp'.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨hinp, hn, hm, hk, hi, ds, hds, hE2⟩ :=
    install_inductive_metadata_loop_ok recursive reflexive nested result _ inp inp' h2 rows hE hres
      (by simpa [sliceRest] using hfs)
  exact ⟨hinp, hn, hm, hk, hi, ds, by simpa [sliceRest] using hds, hE2⟩


/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`): each type gets a recursor name,
interned into the environment, and only the environment changes. -/
theorem reserved_recursor_names_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out →
      out.1.val.length = recnames.val.length + (sliceRest iter).length ∧ out.2 = { inp with env := out.2.env } ∧
      DeclsKept inp.env out.2.env ∧ NamesGrow inp.env out.2.env ∧ NamesKeep inp.env out.2.env ∧
      NewCells inp.env out.2.env ∧ out.2.env.name_map.flat = inp.env.name_map.flat := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, DeclsKept.refl _, NamesGrow.refl _, NamesKeep.refl _, NewCells.refl _, rfl⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hsn
    have hmf1 : e.name_map.flat = inp.env.name_map.flat := str_name_map_flat hsn
    obtain ⟨hlen, hout, hk2, hg2, hkeep2, hc2, hmf2⟩ := ih iter1 { inp with env := e } recnames1 out h3
    refine ⟨?_, by rw [hout], hk.trans hk2, hg.trans hg2, hkeep.trans hkeep2, hc.trans hkeep hc2 hkeep2,
      hmf2.trans hmf1⟩
    rw [hlen, Layered.Nbe.vec_push hpush, hcons]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`): one recursor name per type, interned
into the environment, which keeps the environment invariant; only the environment changes. -/
theorem reserved_recursor_names_ok {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) (hE : EnvOK t inp.env ctx rows) :
    recnames.val.length = names.val.length ∧ inp' = { inp with env := inp'.env } ∧
      ArenaExtends inp.env.names inp'.env.names ∧ EnvOK t inp'.env ctx rows := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hlen, hout, hk, hg, hkeep, hc, hmf⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  exact ⟨by simpa [sliceRest, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hlen, hout,
    (hkeep hE.namesWF).2, hE.intern hk hg hkeep hc hmf⟩


/-- The input an early-exit loop over an input ends with. -/
def litOut : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) →
    parse.Input
  | .inl i => i
  | .inr p => p.2

/-- The fields the dependency check reads beside the environment and the terms: the views, the recording
flag, the dependency memo and the stream memo. -/
def DepFields (a b : parse.Input) : Prop :=
  a.views = b.views ∧ a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧
    a.stream_memo = b.stream_memo

theorem DepFields.refl (a : parse.Input) : DepFields a a := ⟨rfl, rfl, rfl, rfl⟩

theorem DepFields.trans {a b c : parse.Input} (h1 : DepFields a b) (h2 : DepFields b c) : DepFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- An input step keeps the environment, the terms, the checking store and the dependency fields. -/
def InputFrame (i i' : parse.Input) : Prop :=
  i'.env = i.env ∧ i'.t = i.t ∧ i'.package_verdicts = i.package_verdicts ∧ DepFields i' i ∧
    (i'.context = i.context ∧ i'.generations = i.generations ∧ i'.base_verdicts = i.base_verdicts)

theorem InputFrame.refl (i : parse.Input) : InputFrame i i :=
  ⟨rfl, rfl, rfl, DepFields.refl i, rfl, rfl, rfl⟩

theorem InputFrame.trans {a b c : parse.Input} (h1 : InputFrame a b) (h2 : InputFrame b c) : InputFrame a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

theorem string_literal_support_input {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputFrame.refl _)

theorem check_string_literals_loop_input (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → InputFrame i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact InputFrame.refl _ | exact string_literal_support_input ‹_›)
    | exact ih _ _ _ h

/-- `Input::check_string_literals` keeps the environment, the terms and the checking store. -/
theorem check_string_literals_input {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = Result.ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact InputFrame.refl _
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_input _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_input :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_input (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputFrame.refl _)
    | exact (check_string_literals_input ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_input ‹_›)

theorem check_block_literals_loop1_input :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h3
      exact hf
    | Ok _ =>
      simp only at hs1
      split at hs1
      · obtain ⟨_, -, hs2⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2', hs3⟩ := bind_eq_ok hs2
        have hf2 := check_block_literals_rules_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s2 hs2'
        cases s2 with
        | inl input2 =>
          cases Result.ok_injective hs3
          exact hf.trans (hf2.trans (ih _ _ _ s h3))
        | inr p =>
          cases Result.ok_injective hs3
          cases Result.ok_injective h3
          exact hf.trans hf2
      · cases Result.ok_injective hs1
        exact hf.trans (ih _ _ _ s h3)

/-- `inductive::check_block_literals` (`inductive.rs:640-655`) keeps the environment, the terms and the
checking store. -/
theorem check_block_literals_input {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = Result.ok (r, input')) : InputFrame input input' := by
  unfold inductive.check_block_literals at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hf := check_block_literals_loop0_input _ _ s hs
  cases s with
  | inr p => cases Result.ok_injective h1; exact hf
  | inl input1 =>
    simp only at h1
    cases recursors with
    | Generated => cases Result.ok_injective h1; exact hf
    | Export recs =>
      simp only at h1
      obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hf1 := check_block_literals_loop1_input _ _ _ s1 hs1
      cases s1 with
      | inl input2 => cases Result.ok_injective h3; exact hf.trans hf1
      | inr p => cases Result.ok_injective h3; exact hf.trans hf1


/-- `inductive::generate` (`inductive.rs`) accepts what `generate_inner` accepts. -/
theorem generate_ok {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {x : alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32}
    (h : inductive.generate inp cfg checks inds ctors recnames = Result.ok (.Ok x, out, checksOut)) :
    inductive.generate_inner inp cfg checks inds ctors recnames = Result.ok (.Ok x, out, checksOut) := by
  unfold inductive.generate at h
  obtain ⟨⟨r, inp1, ck1⟩, hgi, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  obtain ⟨r1, hme, h2⟩ := bind_eq_ok h1
  have h3 := Result.ok_injective h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  cases r with
  | Err _ =>
    unfold core.result.Result.map_err at hme
    obtain ⟨_, _, hme⟩ := bind_eq_ok hme
    cases Result.ok_injective hme
  | Ok v =>
    unfold core.result.Result.map_err at hme
    cases Result.ok_injective hme
    exact hgi

/-- `inductive::generate_nested` (`inductive.rs`) accepts a block with no nested types only when
`may_have_nested` rules them out: a nested pass that finds no nested occurrence refuses the block. On that route the
block is generated by `generate` on the input as given. -/
theorem generate_nested_flat {cfg : limits.Config} {input out : parse.Input} {checks checksOut : nbe.Store} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {records : inductive.BlockRecords}
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32}
    (h : inductive.generate_nested input cfg checks inds ctors recnames records =
      Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out, checksOut))
    (flat : nested = 0#usize) :
    inductive.may_have_nested input inds ctors records = Result.ok false ∧
      inductive.generate input cfg checks inds ctors recnames =
        Result.ok (.Ok (decls, recursive, reflexive, res, ils), out, checksOut) := by
  unfold inductive.generate_nested at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r, inp1, ck1⟩, hg, h1⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h1)).1
    | Ok val =>
      obtain ⟨g1, g2, g3, g4, g5⟩ := val
      have h2 := Result.ok_injective h1
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h2
      obtain ⟨⟨rfl, rfl, rfl, -, rfl, rfl⟩, rfl, rfl⟩ := h2
      exact ⟨hb, hg⟩
  | true =>
    exfalso
    simp only [↓reduceIte] at h
    obtain ⟨⟨created, inp1, store1⟩, -, h⟩ := bind_eq_ok h
    cases created with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok nst =>
      obtain ⟨⟨replaced, nst1, inp2⟩, -, h⟩ := bind_eq_ok h
      cases replaced with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok _ =>
        obtain ⟨grouped, -, h⟩ := bind_eq_ok h
        cases grouped with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          obtain ⟨selected, hselected, h⟩ := bind_eq_ok h
          cases selected with
          | inr _ =>
            cases records with
            | Generated => cases Result.ok_injective hselected
            | Export _ =>
              obtain ⟨_, -, hselected⟩ := bind_eq_ok hselected
              obtain ⟨⟨mismatch, _⟩, -, hselected⟩ := bind_eq_ok hselected
              cases mismatch with
              | false => cases Result.ok_injective hselected
              | true =>
                obtain ⟨_, -, hselected⟩ := bind_eq_ok hselected
                cases Result.ok_injective hselected
                cases (Prod.mk.inj (Result.ok_injective h)).1
          | inl store2 =>
            change (if nst1.mapping.len = 0#usize then _ else _) = _ at h
            split at h
            · obtain ⟨_, -, h⟩ := bind_eq_ok h
              cases (Prod.mk.inj (Result.ok_injective h)).1
            · rename_i nonzero
              obtain ⟨nst2, -, h⟩ := bind_eq_ok h
              obtain ⟨⟨named, inp3⟩, -, h⟩ := bind_eq_ok h
              cases named with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
              | Ok named =>
                obtain ⟨_, _⟩ := named
                obtain ⟨⟨checked, inp4, saved⟩, -, h⟩ := bind_eq_ok h
                obtain ⟨_, _, _, _, _, _⟩ := saved
                cases checked with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok checked =>
                  obtain ⟨_, _, _, _, _⟩ := checked
                  obtain ⟨⟨rank, _⟩, -, h⟩ := bind_eq_ok h
                  cases rank with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    unwind h
                    all_goals
                      have returned := (Prod.mk.inj (Result.ok_injective h)).1
                      first
                      | (have fields := core.result.Result.Ok.inj returned
                         exact nonzero ((congrArg (fun x => x.2.2.2.1) fields).trans flat))
                      | cases returned


/-- `inductive::reserved_recursor_names` interns the structural names `X.rec` over environments whose
name tables are consistent: a name already interned is found again without touching the name map, and a
new one gets a fresh name and its display text, which is none of the known constants' texts. So the
name tables stay consistent, the known constants are unchanged, native authorization persists, and the
recursor names are interned names whose texts are not reserved. -/
def RecursorNamesFrame : Prop :=
  ∀ (ctx : synthetic.Context),
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inp.env.compact_name_intern = none →
    inductive.reserved_recursor_names inp names = Result.ok (recnames, inp') →
    nbe.Known.new inp'.env ctx = nbe.Known.new inp.env ctx ∧
    NameTablesOK inp'.env ∧
    (∀ rn ∈ recnames.val, rn.val < arenaLen inp'.env.names ∧
      ∀ text, arenaCell inp'.env.names rn.val = some text → text ∉ reservedTexts) ∧
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env ctx rs →
      EnvOK t' inp'.env ctx rs' →
      TermArenasExtend t.scope t'.scope → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env ctx m →
      NativeMatch t' inp'.env ctx m

/-- A recursor name: an interned name whose text is not reserved. -/
def RecGood (ev : env.Environment) (rn : U32) : Prop :=
  rn.val < arenaLen ev.names ∧ ∀ text, arenaCell ev.names rn.val = some text → text ∉ reservedTexts

theorem RecGood.mono {ev ev' : env.Environment} {rn : U32} (h : RecGood ev rn) (hw : ArenaWF ev.names)
    (hw' : ArenaWF ev'.names) (hx : ArenaExtends ev.names ev'.names) : RecGood ev' rn := by
  obtain ⟨hlt, hs⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hlt (arenaLen_le_of_extends hw hw' hx), fun text hc => ?_⟩
  obtain ⟨x, hx0⟩ := arenaCell_of_lt hw hlt
  obtain rfl := Option.some.inj (hc.symm.trans (hx _ _ hx0))
  exact hs text hx0

/-- A spelling reads the same result in views with the same route,
declarations and raw lookup at that text. -/
theorem spelling_eq_of_name_lookup {inp inp' : parse.Input} (views : inp'.views = inp.views)
    (decls : inp'.env.decls = inp.env.decls) {text : Str}
    (lookup : nameGet inp'.env text = nameGet inp.env text) :
    parse.views.Input.spelling inp' text = parse.views.Input.spelling inp text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  simp only [env.Environment.impl.name_map, env.Environment.impl.decls, bind_ok]
  unfold nameGet at lookup
  rw [lookup, views, decls]

/-- The spelling texts of `synthetic::SPELLINGS`. -/
def spellingStrings : List String :=
  ["And", "Bool", "Bool.false", "Bool.true", "Char", "Char.ofNat", "Eq", "Iff", "List", "List.cons", "List.nil",
    "Nat", "Nat.succ", "Nat.zero", "Nonempty", "Quot", "Quot.mk", "String", "String.ofList", "True", "autoParam",
    "eagerReduce", "optParam", "outParam", "semiOutParam"]

theorem spellingText_mem {text : Str} (h : SpellingText text) : ∃ K ∈ spellingStrings, text = toStr K := by
  obtain ⟨i, hi⟩ := h
  have hv : synthetic.SPELLINGS.val = spellingStrings.map toStr := by
    unfold synthetic.SPELLINGS spellingStrings
    simp [Aeneas.Std.Array.make]
  rw [hv, List.getElem?_map] at hi
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨K, List.mem_of_getElem? hK, rfl⟩

theorem rec_safe_spellings : ∀ K ∈ spellingStrings, K.length ≤ 1000 ∧ K ≠ "rec" ∧ K ≠ "«rec»" ∧
    ¬ ('.' :: "rec".toList) <:+ K.toList ∧ ¬ ('.' :: "«rec»".toList) <:+ K.toList := by
  decide

/-- The recursor-name loop keeps the name-map answer of every spelling text, on consistent name tables. -/
theorem reserved_recursor_names_loop_spellings :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env → inp.env.compact_name_intern = none →
      ∀ text, SpellingText text → nameGet out.2.env text = nameGet inp.env text := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt hc text hsp
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    rfl
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', hget, -, -⟩ := str_name_tables hnt hc hsn
    rw [ih iter1 { inp with env := e } recnames1 out h3 hnt' (str_name_compact hc hsn) text hsp]
    obtain ⟨K, hK, rfl⟩ := spellingText_mem hsp
    rcases hget (toStr K) with he | ⟨d, hd, hdK, -⟩
    · exact he
    · obtain ⟨a, b, c, e', f⟩ := rec_safe_spellings K hK
      exact absurd hdK.symm (recDisplay_ne hd a b c e' f)

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`) on consistent name tables keeps
them consistent, leaves the known texts' lookups as they were, grows the key arena, and interns recursor
names. -/
theorem reserved_recursor_names_loop_tables :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env → inp.env.compact_name_intern = none →
      NameTablesOK out.2.env ∧ (∀ K ∈ knownTexts, nameGet out.2.env (toStr K) = nameGet inp.env (toStr K)) ∧
      ArenaExtends inp.env.name_keys out.2.env.name_keys ∧
      ((∀ rn ∈ recnames.val, RecGood inp.env rn) → ∀ rn ∈ out.1.val, RecGood out.2.env rn) := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt hc
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    exact ⟨hnt, fun _ _ => rfl, ArenaExtends.refl _, fun h => h⟩
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', hget, hcell, hxk⟩ := str_name_tables hnt hc hsn
    obtain ⟨-, -, hkeep, -⟩ := str_name_interns hsn
    obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := ih iter1 { inp with env := e } recnames1 out h3 hnt' (str_name_compact hc hsn)
    refine ⟨hntO, fun K hK => ?_, hxk.trans hxkO, fun hgood => hgoodO fun rn hrn => ?_⟩
    · rw [hknO K hK]
      rcases hget (toStr K) with he | ⟨d, hd, hdK, -⟩
      · exact he
      · exact absurd hdK.symm (recDisplay_safe hd (List.mem_append_left _ hK))
    · rw [Layered.Nbe.vec_push hpush, List.mem_append, List.mem_singleton] at hrn
      rcases hrn with hrn | rfl
      · exact (hgood rn hrn).mono hnt.1 hnt'.1 (hkeep hnt.1).2
      · exact rec_name_unreserved hnt' hcell

/-- Interning the recursor names keeps a clean context cache: the cached context resolves as before, the
views stay, and no spelling text changes its spelling. -/
theorem reserved_recursor_names_cached {inp inp' : parse.Input} {names : Slice U32}
    {recnames : alloc.vec.Vec U32} (hc : CachedContextOK inp) (hnt : NameTablesOK inp.env)
    (hcn : inp.env.compact_name_intern = none)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) :
    CachedContextOK inp' ∧ inp' = { inp with env := inp'.env } ∧ inp'.env.name_map.flat = inp.env.name_map.flat ∧
      inp'.env.decls = inp.env.decls ∧ ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨-, hout, hk, -, -, -⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  have hflat := reserved_recursor_names_loop_fixed _ inp _ (recnames, inp') h1
  have hsp := reserved_recursor_names_loop_spellings _ inp _ (recnames, inp') h1 hnt hcn
  obtain ⟨-, -, hxk, -⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt hcn
  simp only at hout hflat hsp hxk
  obtain ⟨hres, hlive, hgen, hspell⟩ := hc
  have hctx : inp'.context = inp.context := by rw [hout]
  have hviews : inp'.views = inp.views := by rw [hout]
  refine ⟨⟨?_, by rw [hctx]; exact hlive, by rw [hctx, show inp'.generations = inp.generations by rw [hout]]; exact hgen,
    fun text hst o hso => ?_⟩, hout, hflat, hk.1, hxk⟩
  · intro i text o ht hk'
    rw [hctx, resolve_nonlive_env hlive]
    exact hres i text o ht (by rw [← hctx]; exact hk')
  · have hseq := spelling_eq_of_name_lookup (inp := inp) (inp' := inp') hviews hk.1 (hsp text hst)
    rw [hctx, resolve_nonlive_env hlive]
    exact hspell text hst o (by rw [← hseq]; exact hso)

/-- The recursor names do not change any fixed raw spelling lookup or
the view route those keys take. -/
theorem reserved_recursor_names_route {inp inp' : parse.Input} {names : Slice U32}
    {recnames : alloc.vec.Vec U32} (route : SpellingRouteTotal inp) (hnt : NameTablesOK inp.env)
    (hc : inp.env.compact_name_intern = none) (call : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) :
    SpellingRouteTotal inp' := by
  unfold inductive.reserved_recursor_names at call
  obtain ⟨iter, iterAt, next⟩ := bind_eq_ok call
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iterAt
  cases Result.ok_injective iterAt
  obtain ⟨_, shape, _, _, _, _⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') next
  change inp' = { inp with env := inp'.env } at shape
  exact route.of_frame (by rw [shape]) (reserved_recursor_names_loop_spellings _ inp _ (recnames, inp') next hnt hc)

/-- `inductive::reserved_recursor_names` keeps native authorization: interning the recursor names over
consistent name tables leaves an authorized name authorized over grown terms and rows. -/
def RecursorNamesAuthFrame : Prop :=
  ∀ (ctx : synthetic.Context),
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inp.env.compact_name_intern = none →
    inductive.reserved_recursor_names inp names = Result.ok (recnames, inp') →
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env ctx rs →
      EnvOK t' inp'.env ctx rs' →
      TermArenasExtend t.scope t'.scope → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env ctx m →
      NativeMatch t' inp'.env ctx m

theorem recursorNamesAuthFrame : RecursorNamesAuthFrame := by
  intro ctx inp inp' names recnames hnt hc h t t' rs rs' m _ _ hE hE' hxN hxL hrows hn
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨_, _, _, _, hkeep, _⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h
  obtain ⟨_, hlookup, hkeys, _⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h hnt hc
  refine NativeMatch.grow hxN hxL (.of_extends hkeys)
    (.of_extends (hkeep hE.namesWF).2) ?_ ?_ hn
  · intro text htext n hread
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp htext
    cases hl : ctx.live
    · rw [resolve_dead inp.env inp'.env ctx (toStr key) hl]
      exact hread
    · rw [resolve_live_get inp'.env ctx (toStr key) hl, hlookup key hkey,
        ← resolve_live_get inp.env ctx (toStr key) hl]
      exact hread
  · intro n d hread
    have hr := Result.ok_injective ((hE.table.map n).symm.trans hread)
    exact ⟨d, (hE'.table.map n).trans (congrArg Result.ok (hrows n d hr)), .refl d⟩

/-- `inductive::reserved_recursor_names` keeps the lookups of the known texts. -/
theorem reserved_recursor_names_texts {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) :
    ∀ K ∈ knownTexts, nameGet inp'.env (toStr K) = nameGet inp.env (toStr K) := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact (reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt hc).2.1

private theorem reservedNamesLoopCompact :
    ∀ (it : core.slice.iter.Iter U32) (inp : parse.Input) (names : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop it inp names = Result.ok out →
      inp.env.compact_name_intern = none → out.2.env.compact_name_intern = none := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih it inp names out h hc
  obtain ⟨⟨next, _⟩, -, h⟩ := bind_eq_ok h
  cases next with
  | none => cases Result.ok_injective h; exact hc
  | some _ =>
    obtain ⟨⟨_, _⟩, hname, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact ih _ _ _ _ h (str_name_compact hc hname)

/-- The reserved recursor names are interned without enabling the compact name table. -/
theorem reserved_recursor_names_compact {inp out : parse.Input} {names : Slice U32} {ns : alloc.vec.Vec U32}
    (hc : inp.env.compact_name_intern = none)
    (h : inductive.reserved_recursor_names inp names = Result.ok (ns, out)) : out.env.compact_name_intern = none := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨it, -, h⟩ := bind_eq_ok h
  exact reservedNamesLoopCompact it inp _ _ h hc

/-- `inductive::reserved_recursor_names`' loop (`inductive.rs:796-802`) gives each name the structural
name `X.rec` keyed by it. -/
theorem reserved_recursor_names_loop_keys :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env →
      inp.env.compact_name_intern = none →
      ∃ new : List U32, out.1.val = recnames.val ++ new ∧
        List.Forall₂ (fun n rn => arenaCell out.2.env.name_keys rn.val = some (.Str n (toStr "rec")))
          (sliceRest iter) new ∧ ArenaExtends inp.env.name_keys out.2.env.name_keys := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt hc
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho1.symm
    rw [hnil]
    exact ⟨[], by simp, .nil, ArenaExtends.refl _⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho1.symm).symm
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', -, hcell, hxk⟩ := str_name_tables hnt hc hsn
    obtain ⟨new, heq, hf, hx⟩ :=
      ih iter1 { inp with env := e } recnames1 out h3 hnt' (str_name_compact hc hsn)
    refine ⟨i :: new, by rw [heq, Layered.Nbe.vec_push hpush]; simp, ?_, hxk.trans hx⟩
    rw [hcons]
    exact .cons (hx _ _ hcell) hf

theorem forall₂_key_nodup {α β γ : Type} {f : β → Option γ} {g : α → γ} (hg : ∀ a a', g a = g a' → a = a') :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun a b => f b = some (g a)) xs ys → xs.Nodup → ys.Nodup
  | _, _, .nil, _ => .nil
  | _, _, @List.Forall₂.cons _ _ _ a b as' bs' hab hrest, hnd => by
    refine .cons (fun hb' => ?_) (forall₂_key_nodup hg hrest (List.nodup_cons.mp hnd).2)
    obtain ⟨a', ha', hab'⟩ := forall₂_left_exists hrest.flip _ hb'
    rw [hab] at hab'
    exact (List.nodup_cons.mp hnd).1 (hg _ _ (Option.some.inj hab') ▸ ha')

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`) gives distinct names distinct recursor
names. -/
theorem reserved_recursor_names_nodup {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none) (hnd : names.val.Nodup)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) : recnames.val.Nodup := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, heq, hf, -⟩ := reserved_recursor_names_loop_keys _ inp _ (recnames, inp') h1 hnt hc
  have hnew : recnames.val = new := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using heq
  rw [hnew]
  have hsr : sliceRest ({ slice := names, i := 0 } : core.slice.iter.Iter U32) = names.val := by simp [sliceRest]
  rw [hsr] at hf
  exact forall₂_key_nodup (fun a a' h => by cases h; rfl) hf hnd

/-- `inductive::reserved_recursor_names` keeps consistent name tables consistent and the known constants,
and interns names whose texts are not reserved. -/
theorem recursorNamesFrame : RecursorNamesFrame := by
  intro ctx inp inp' names recnames hnt hc h
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt hc
  refine ⟨known_new_of_texts hknO _, hntO, fun rn hrn => hgoodO (fun r hr => by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hr) rn hrn, ?_⟩
  have hfull : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp') := by
    unfold inductive.reserved_recursor_names
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    exact h1
  exact recursorNamesAuthFrame ctx inp inp' names recnames hnt hc hfull


/-- The world of an engine over the environment with the recursor names interned extends the world of
the same engine over the environment before. -/
theorem recursor_names_world {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hE : EnvOK inp.t inp.env ctx rows) {en : nbe.Engine} (ht : en.t = inp.t)
    (hev : en.env = inp'.env) (hctx : en.context = ctx) :
    WorldExtends (engineWorld { en with env := inp.env }) (engineWorld en) := by
  obtain ⟨-, -, hnx, hE'⟩ := reserved_recursor_names_ok h hE
  obtain ⟨-, -, -, hauth⟩ := recursorNamesFrame _ _ _ _ _ hnt hc h
  exact engineWorld_extends_grow (by rw [ht]; exact TermArenasExtend.refl _) (by rw [ht]; exact ArenaExtends.refl _)
    hE.table (by rw [hev]; exact hE'.table) (fun _ _ h => h)
    (by rw [hev]; exact hnx) rfl
    (fun n ha => by
      change NativeMatch en.t inp.env en.context n at ha
      rw [ht, hctx] at ha
      rw [ht, hev, hctx]
      exact hauth _ _ _ _ n hok hlw hE hE' (TermArenasExtend.refl _) (ArenaExtends.refl _) (fun _ _ h => h) ha)

/-- The store invariant carries across the interning of the recursor names. The store's own verdict map is checked at the environment, so the grown store invariant reads it at the new one. -/
theorem StoreInvAt.recursor_names {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32} {kn : nbe.Known} {s : nbe.Store}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hE : EnvOK inp.t inp.env ctx rows) (hst : StoreInvAt ctx inp.t inp.env kn s)
    (hv : VerdictsOK inp.t inp.env ctx inp.package_verdicts.2) (hvs : VerdictsOK inp.t inp.env ctx s.native) :
    VerdictsOK inp.t inp'.env ctx inp.package_verdicts.2 ∧
    StoreInvAt ctx inp.t inp'.env kn s := by
  obtain ⟨_, _, _, hE'⟩ := reserved_recursor_names_ok h hE
  obtain ⟨_, _, _, ha⟩ := recursorNamesFrame _ _ _ _ _ hnt hc h
  have hvs' : VerdictsOK inp.t inp'.env ctx s.native := fun n hn =>
    ha _ _ _ _ n hok hlw hE hE' (TermArenasExtend.refl _) (ArenaExtends.refl _) (fun _ _ h => h) (hvs n hn)
  have hv' : VerdictsOK inp.t inp'.env ctx inp.package_verdicts.2 := fun n hn =>
    ha _ _ _ _ n hok hlw hE hE' (TermArenasExtend.refl _) (ArenaExtends.refl _) (fun _ _ h => h) (hv n hn)
  refine ⟨hv', ?_⟩
  intro en ht hev hctx hkn
  obtain ⟨G, hG⟩ := hst { en with env := inp.env } ht rfl hctx hkn
  exact ⟨G, (StoreInv.env_grow hG hE hE' (fun _ _ h => h)).mono_world_of_native
    (recursor_names_world hnt hc h hok hlw hE ht hev hctx)
    (VerdictsOK.nativeOK_for (by rw [ht, hev, hctx]; exact hvs'))⟩

/-- `builtins::validate` (`builtins.rs:68-137`) grows the term store, keeping its invariants: it checks a
reserved declaration's signature on a fresh checker over the terms. -/
def BuiltinsValidateFrame : Prop :=
  ∀ (t t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
    builtins.validate t ev ctx d = Result.ok (r, t') →
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels

/-- The term store of an input grows, keeping its invariants. -/
def TermsGrow (t t' : term.Terms) : Prop :=
  StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels

theorem TermsGrow.refl (t : term.Terms) : TermsGrow t t := by
  intro hok hlw hinst
  exact ⟨hok, hlw, hinst, TermArenasExtend.refl _, ArenaExtends.refl _⟩

theorem TermsGrow.trans {a b c : term.Terms} (h1 : TermsGrow a b) (h2 : TermsGrow b c) : TermsGrow a c :=
  fun hok hlw hinst =>
    let ⟨hok1, hlw1, hinst1, hn1, hl1⟩ := h1 hok hlw hinst
    let ⟨hok2, hlw2, hinst2, hn2, hl2⟩ := h2 hok1 hlw1 hinst1
    ⟨hok2, hlw2, hinst2, hn1.trans hn2, hl1.trans hl2⟩

/-- `inductive::check_block_with_store` loop (`inductive.rs`): the used names gain the generated ones. -/
theorem check_block_with_store_loop_mem :
    ∀ (iter : core.slice.iter.Iter env.Decl)
      (used used' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.check_block_with_store_loop iter used = Result.ok used' →
      ∀ q, SetMem used' q ↔ SetMem used q ∨ q ∈ (sliceRest iter).map (·.name) := by
  partial_induct inductive.check_block_with_store_loop
  intro loop ih iter used used' h q
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho; simp at ho
    simp [hnil]
  | some d =>
    obtain ⟨⟨b, used1⟩, hins, h2⟩ := bind_eq_ok h1
    have hm := (hashset_insert_mem _ _ _ lawfulEq_u32 hins).2.2
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons x xs => rw [hr] at ho hrest; simp at ho; rw [ho, hrest]; rfl
    rw [ih _ _ _ h2 q, hm q, hcons, List.map_cons, List.mem_cons]
    tauto



end Layered.Check
