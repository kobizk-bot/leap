import Layered.Check.KnownResolutions
import Layered.Check.InputPrefix
import Layered.Check.Iter
import Layered.Check.EnvOKSteps
import Layered.Check.ViewRoutes

/-! # The spelling cache at a package context capture -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement

namespace Layered.Check

private theorem matching_names {ctx : synthetic.Context} {names : Array (Option U32) spellingSlotCount}
    (h : synthetic.Context.resolves_as ctx names = Result.ok true) : ctx.names = names := by
  unfold synthetic.Context.resolves_as core.array.equality.PartialEqArray.eq at h
  have hl := ctx.names.property.trans names.property.symm
  simp only [hl, ↓reduceIte] at h
  apply Std.Array.ext
  generalize hx : ctx.names.val = xs at hl h ⊢
  generalize hy : names.val = ys at hl h ⊢
  clear hx hy
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM] at h
      obtain ⟨same, hs, h⟩ := bind_eq_ok h
      cases same with
      | false => cases Result.ok_injective h
      | true =>
        have hxy : x = y := by
          cases x <;> cases y <;> simp_all [
            core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
            liftFun2, core.cmp.impls.PartialEqU32.eq]
        exact List.cons.injEq _ _ _ _ |>.mpr ⟨hxy, ih ys (by simpa using hl) h⟩

theorem spelling_position {text : Str} (member : SpellingText text) :
    ∃ i : Usize, synthetic.position text = Result.ok (some i) ∧ synthetic.SPELLINGS.val[i.val]? = some text := by
  obtain ⟨j, hj⟩ := member
  have bound : j < 25 := by
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hj
    simpa [synthetic.SPELLINGS.property] using hl
  have small : 25 < 2 ^ UScalarTy.Usize.numBits := (25#usize).hBounds
  obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp hj
  subst text
  refine ⟨(UScalar.ofNatCore j (Nat.lt_trans bound small) : Usize), ?_, hj⟩
  unfold synthetic.position core.slice.Slice.binary_search
  simp only [lift, bind_ok, Array.to_slice, Slice.from_val, synthetic.SPELLINGS.property]
  have found := spelling_search_indexed ⟨j, bound⟩
  dsimp only [Fin.val, Shared0A.Insts.CoreCmpOrd] at found
  simp only [show (25#usize).val = 25 from rfl, found, bind_ok]
  have fits : j < 2 ^ System.Platform.numBits := Nat.lt_trans bound small
  simp [fits, core.result.Result.ok]
  exact UScalar.eq_of_val_eq rfl

/-- `names` records the exact `parse.views.Input.spelling inp` resolution for every entry of
`synthetic.SPELLINGS` (`parse/views.rs:806-809`). -/
def SpellingNames (inp : parse.Input) (names : Array (Option U32) spellingSlotCount) : Prop :=
  ∀ (i : Nat) (text : Str),
    synthetic.SPELLINGS.val[i]? = some text →
    ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling inp text = Result.ok o

private theorem refresh_context_loop_spellings (self : parse.Input) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names names1 : Array (Option U32) spellingSlotCount),
      (∀ (i : Nat) (text : Str), i < iter.count.val →
        synthetic.SPELLINGS.val[i]? = some text →
        ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling self text = Result.ok o) →
      iter.count.val + (sliceRest iter.iter).length = spellingSlotCount.val →
      (∀ (k : Nat) text, (sliceRest iter.iter)[k]? = some text →
        synthetic.SPELLINGS.val[iter.count.val + k]? = some text) →
      parse.views.Input.refresh_context_loop iter self names = Result.ok names1 →
      SpellingNames self names1 := by
  partial_induct parse.views.Input.refresh_context_loop
  intro loop ih iter names names1 hSp hSum hIter h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, it1⟩, hnext0, hnext⟩ := bind_eq_ok hnext
  cases o0 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hrestNil : sliceRest iter.iter = [] := by
      obtain ⟨h1, _⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rfl
      | cons _ _ => rw [hsr] at h1; cases h1
    have hcount : iter.count.val = spellingSlotCount.val := by rw [hrestNil] at hSum; simpa using hSum
    intro i text hti
    have hilt : i < spellingSlotCount.val := by
      have hlen : synthetic.SPELLINGS.val.length = spellingSlotCount.val := synthetic.SPELLINGS.property
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hti; cases hti
    exact hSp i text (by omega) hti
  | some text =>
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hrest : sliceRest iter.iter = text :: sliceRest it1 := by
      obtain ⟨h1, h2⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rw [hsr] at h1; cases h1
      | cons hd tl =>
        rw [hsr] at h1 h2; cases Option.some.inj h1; exact congrArg (text :: ·) h2.symm
    have hc1Val : c1.val = iter.count.val + 1 := by
      have ha := UScalar.add_equiv iter.count 1#usize
      have h1 : (1#usize).val = 1 := rfl
      rw [hc1] at ha; simp only [Result.match.ok] at ha; omega
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have haVal : a.val = names.val.set iter.count.val o1 := by
      unfold Array.update at ha
      split at ha
      · simp at ha
      · cases Result.ok_injective ha; simp
    have ht0 : synthetic.SPELLINGS.val[iter.count.val]? = some text := by
      have := hIter 0 text (by rw [hrest]; rfl)
      simpa using this
    have hcntLt : iter.count.val < names.val.length := by
      have hlen : names.val.length = spellingSlotCount.val := names.property
      rw [hrest, List.length_cons] at hSum; omega
    have hSpA : ∀ (i : Nat) (t : Str), i < c1.val →
        synthetic.SPELLINGS.val[i]? = some t →
        ∃ o, a.val[i]? = some o ∧ parse.views.Input.spelling self t = Result.ok o := by
      intro i t hi hti
      rw [haVal]
      by_cases heq : i = iter.count.val
      · subst heq
        rw [List.getElem?_set_self hcntLt]
        have hteq : t = text := Option.some.inj (hti.symm.trans ht0)
        subst hteq
        exact ⟨o1, rfl, ho1⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)]
        exact hSp i t (by omega) hti
    have hSum1 : c1.val + (sliceRest it1).length = spellingSlotCount.val := by
      rw [hrest, List.length_cons] at hSum; omega
    have hIter1 : ∀ k t, (sliceRest it1)[k]? = some t →
        synthetic.SPELLINGS.val[c1.val + k]? = some t := by
      intro k t hk
      have := hIter (k + 1) t (by rw [hrest]; exact hk)
      simpa [hc1Val, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact ih _ a names1 hSpA hSum1 hIter1 h

private theorem resolve_from_slots {inp : parse.Input} {ctx : synthetic.Context} (dead : ctx.live = false)
    (slots : SpellingNames inp ctx.names) {text : Str} (member : SpellingText text)
    {o : Option U32} (spelling : parse.views.Input.spelling inp text = Result.ok o) :
    synthetic.resolve inp.env ctx text = Result.ok o := by
  obtain ⟨i, pos, atText⟩ := spelling_position member
  obtain ⟨value, read, hvalue⟩ := slots _ _ atText
  cases Result.ok_injective (hvalue.symm.trans spelling)
  unfold synthetic.resolve
  rw [pos, bind_ok, dead]
  simp [core.option.Option.and_then, synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
    Array.index_usize, read]

private theorem cached_of_spelling_slots {inp : parse.Input}
    (built : ContextBuilt inp) (slots : SpellingNames inp inp.context.names) : CachedContextOK inp := by
  obtain ⟨created, bounded⟩ := built
  have known := knownResolutions_of_context_new (ev := inp.env) created
  have dead : inp.context.live = false := by
    unfold synthetic.Context.new at created
    obtain ⟨_, _, created⟩ := bind_eq_ok created
    exact (congrArg synthetic.Context.live (Result.ok_injective created)).symm
  exact ⟨known, dead, bounded, fun _ mem _ h => resolve_from_slots dead slots mem h⟩

private theorem refresh_context_capture {inp out : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context inp force = Result.ok out) :
    ∃ names, SpellingNames inp names ∧
      ((force = false ∧ out = inp ∧ synthetic.Context.resolves_as inp.context names = Result.ok true) ∨
       ∃ gen ctx, synthetic.Context.new gen names (if force then inp.views.current_opaque else inp.context.«opaque») = Result.ok ctx ∧
         out = { inp with context := alloc.sync.Arc.new ctx, generations := gen }) := by
  unfold parse.views.Input.refresh_context at h
  simp only [lift, bind_ok, refreshed_mask_eq, alloc.sync.Arc.deref] at h
  peel h as ⟨it, hit⟩
  peel h as ⟨iter, hiter⟩
  peel h as ⟨names, hloop⟩
  have slots : SpellingNames inp names := by
    cases Result.ok_injective hit
    cases Result.ok_injective hiter
    apply refresh_context_loop_spellings _ _ _ _ _ _ _ hloop
    · simp
    · simp [sliceRest, Array.to_slice]
    · intro k text hread; simpa [sliceRest, Array.to_slice] using hread
  refine ⟨names, slots, ?_⟩
  cases force
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    peel h as ⟨same, hmatches⟩
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      peel h as ⟨gen, hgen⟩
      peel h as ⟨ctx, hctx⟩
      exact .inr ⟨gen, ctx, hctx, (Result.ok_injective h).symm⟩
    · simp only [↓reduceIte] at h
      exact .inl ⟨rfl, (Result.ok_injective h).symm, hmatches⟩
  · simp only [↓reduceIte] at h
    peel h as ⟨gen, hgen⟩
    peel h as ⟨ctx, hctx⟩
    exact .inr ⟨gen, ctx, hctx, (Result.ok_injective h).symm⟩

private theorem fresh_cached {inp : parse.Input} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} {gen : U64} {ctx : synthetic.Context} {names}
    (slots : SpellingNames inp names) (hc : synthetic.Context.new gen names mask = Result.ok ctx) :
    let out := { inp with context := alloc.sync.Arc.new ctx, generations := gen }
    ContextBuilt out ∧ CachedContextOK out := by
  have fields : ctx.generation = gen ∧ ctx.names = names ∧ ctx.«opaque» = mask := by
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    exact ⟨rfl, rfl, rfl⟩
  intro out
  have built : ContextBuilt out := by
    change synthetic.Context.new ctx.generation ctx.names ctx.«opaque» = Result.ok ctx ∧ ctx.generation.val ≤ gen.val
    rw [fields.1, fields.2.1, fields.2.2]
    exact ⟨hc, le_refl _⟩
  refine ⟨built, cached_of_spelling_slots built ?_⟩
  change SpellingNames out ctx.names
  rw [fields.2.1]
  exact slots

/-- `refresh_context` (`parse/views.rs`) changes only the context and the generation counter, never
lowers the counter, and leaves a built context whose cache is clean: it reuses the previous context when
that resolves the current spellings, and builds a fresh one otherwise. -/
theorem refresh_context_cached {inp out : parse.Input} {force : Bool} (built : ContextBuilt inp)
    (h : parse.views.Input.refresh_context inp force = Result.ok out) :
    out = { inp with context := out.context, generations := out.generations } ∧
      inp.generations.val ≤ out.generations.val ∧ ContextBuilt out ∧ CachedContextOK out := by
  obtain ⟨shape, _, le, _⟩ := refresh_context_progress h
  refine ⟨shape, le, ?_⟩
  obtain ⟨names, slots, reused | fresh⟩ := refresh_context_capture h
  · obtain ⟨_, rfl, hm⟩ := reused
    exact ⟨built, cached_of_spelling_slots built (matching_names hm ▸ slots)⟩
  · obtain ⟨gen, ctx, hc, rfl⟩ := fresh
    exact fresh_cached slots hc

/-- `refresh_context` (`parse/views.rs`) leaves a clean cache whenever the input's context is well formed apart from
the environment: its known resolutions hold at every environment, it is not live, and its generation has been issued.
The environment it reads may be newer than the one the context was built for. Route: `refresh_context_progress` for
the record. A reused context (`resolves_as` true) has the scanned slots, so `refresh_context_loop_spellings` and
`resolve_from_slots` give the spelling agreement, and `hkr out.env` the known resolutions. A rebuilt one is as in
`refresh_context_cached`. -/
theorem refresh_context_cached_of_wf {inp out : parse.Input} {force : Bool}
    (hkr : ∀ ev, KnownResolutions ev inp.context inp.context.known) (hlive : inp.context.live = false)
    (hgen : inp.context.generation.val ≤ inp.generations.val)
    (h : parse.views.Input.refresh_context inp force = Result.ok out) : CachedContextOK out := by
  unfold parse.views.Input.refresh_context at h
  simp only [lift, bind_ok, refreshed_mask_eq, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at h
  obtain ⟨names, hnames, h⟩ := bind_eq_ok h
  have slots : SpellingNames inp names := by
    apply refresh_context_loop_spellings inp _ _ names _ _ _ hnames
    · intro i text hi
      have : ¬ i < 0 := Nat.not_lt_zero i
      exact (this hi).elim
    · simp [sliceRest, Array.val_to_slice, synthetic.SPELLINGS.property]
    · intro k text htext
      simpa [sliceRest, Array.val_to_slice] using htext
  have fresh {gen : U64} {ctx : synthetic.Context} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
      (hc : synthetic.Context.new gen names mask = Result.ok ctx) :
      CachedContextOK { inp with context := alloc.sync.Arc.new ctx, generations := gen } := by
    have known := knownResolutions_of_context_new (ev := inp.env) hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    exact ⟨known, rfl, Nat.le_refl _, fun text ht o ho => resolve_from_slots rfl slots ht ho⟩
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fresh hc
  · obtain ⟨same, hs, h⟩ := bind_eq_ok h
    by_cases hsame : same = true
    · simp only [hsame, ↓reduceIte] at h
      cases Result.ok_injective h
      have heq := matching_names (hsame ▸ hs)
      exact ⟨hkr inp.env, hlive, hgen, fun text ht o ho =>
        resolve_from_slots hlive (heq.symm ▸ slots) ht ho⟩
    · simp only [hsame] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, hc, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact fresh hc

/-- An `Input::insert_decl`, accepted or refused, changes only the environment and the context fields, and the context
progresses: without a refresh the context and counter stay, and a refresh after a spelling progresses them. Route: unfold
to `insert_arc` as in `insert_decl_env`; `rfl` and `ContextProgress.refl` without a refresh,
`refresh_context_progress` (its record and its progress) at one. -/
theorem insert_decl_context_frame {inp out : parse.Input} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.insert_decl inp d = Result.ok (r, out)) :
    out = { inp with env := out.env, context := out.context, generations := out.generations } ∧
      ContextProgress out inp ∧
      ((out.context = inp.context ∧ out.generations = inp.generations) ∨
       parse.views.Input.refresh_context { inp with env := out.env } false = .ok out) := by
  unfold parse.Input.insert_decl at h
  simp only [lift, bind_ok] at h
  unfold parse.Input.insert_decl_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨rfl, ContextProgress.refl _, .inl ⟨rfl, rfl⟩⟩
  | Ok u =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b
    · cases (Prod.mk.inj (Result.ok_injective h)).2
      exact ⟨rfl, ContextProgress.refl _, .inl ⟨rfl, rfl⟩⟩
    · simp only [↓reduceIte] at h
      obtain ⟨self1, hr, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      obtain ⟨hrec, -, hgen, hctx⟩ := refresh_context_progress hr
      refine ⟨?_, ⟨hgen, hctx⟩, .inr ?_⟩
      · rw [hrec]
      · have environment := congrArg (·.env) hrec
        rw [environment]
        exact hr


/-- A spelling refresh within a checking view carries the same body visibility. -/
theorem refresh_context_visibility {inp out : parse.Input}
    (h : parse.views.Input.refresh_context inp false = .ok out) :
    out.context.«opaque» = inp.context.«opaque» := by
  obtain ⟨_, _, ⟨_, eq, _⟩ | ⟨gen, ctx, made, eq⟩⟩ := refresh_context_capture h
  · rw [eq]
  rw [eq]
  unfold synthetic.Context.new at made
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  cases Result.ok_injective made
  rfl

/-- Installing a declaration may refresh spellings but preserves visibility. -/
theorem insert_decl_visibility {inp out : parse.Input} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.insert_decl inp d = Result.ok (r, out)) :
    out.context.«opaque» = inp.context.«opaque» := by
  rcases (insert_decl_context_frame h).2.2 with ⟨eq, _⟩ | fresh
  · rw [eq]
  exact refresh_context_visibility (inp := { inp with env := out.env }) fresh

theorem insert_decl_frame {inp out : parse.Input} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.insert_decl inp d = Result.ok (r, out)) :
    out = { inp with env := out.env, context := out.context, generations := out.generations } ∧
      ContextProgress out inp := by
  obtain ⟨shape, progress, _⟩ := insert_decl_context_frame h
  exact ⟨shape, progress⟩

/-- A forced refresh (`refresh_context(true)`) always builds a fresh context, which resolves the current spellings.
Route: as the fresh branch of `refresh_context_cached`; with `force = true` the reuse branch is not taken. -/
theorem refresh_context_forced_cached {inp out : parse.Input}
    (h : parse.views.Input.refresh_context inp true = Result.ok out) : CachedContextOK out := by
  obtain ⟨names, slots, reused | fresh⟩ := refresh_context_capture h
  · cases reused.1
  · obtain ⟨gen, ctx, hc, rfl⟩ := fresh
    exact (fresh_cached slots hc).2

private theorem reserved_spelling {text : Str} (member : text ∈ reservedTexts) : SpellingText text := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨13, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨12, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨3, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨2, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl

theorem nameGet_total {ev : env.Environment} (unpacked : ev.name_map.flat = none) (text : Str) :
    ∃ o, nameGet ev text = Result.ok o := by
  unfold nameGet storage.Map.get
  simp only [alloc.sync.Arc.deref]
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str _ text, bind_ok]
  cases ((ev.name_map.local.contents.entries.find? (fun p => decide (id p.1 = text))).map Prod.snd) with
  | none => exact ⟨none, by simp [unpacked, core.option.Option.is_none]⟩
  | some v => exact ⟨some v, rfl⟩

/-- The name map answers every lookup, in memory or through a mapped index. -/
def NameMapTotal (ev : env.Environment) : Prop := ∀ text, ∃ o, nameGet ev text = Result.ok o

theorem NameMapTotal.of_unpacked {ev : env.Environment} (unpacked : ev.name_map.flat = none) :
    NameMapTotal ev :=
  nameGet_total unpacked

/-- All fixed raw spelling keys have a returning view route. Requiring
visibility even for an absent identity-routed key makes this fact
independent of the row table while provisional declarations are added. -/
def SpellingRouteTotal (inp : parse.Input) : Prop :=
  ∀ text, SpellingText text → ∀ key, nameGet inp.env text = Result.ok (some key) →
    ∃ routed, parse.views.Input.visible_constant inp key = Result.ok routed ∧
      (routed = key → ∃ visible, parse.views.ModuleViews.visible inp.views key = Result.ok visible)

theorem SpellingRouteTotal.idle {inp : parse.Input} (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = Result.ok 0#usize) :
    SpellingRouteTotal inp := by
  intro _ _ key _
  exact ⟨key, by simp [parse.views.Input.visible_constant, localLen, bind_ok],
    fun _ => ⟨true, by simp [parse.views.ModuleViews.visible, idle]⟩⟩

/-- The active view's route is total when the local routing map is unpacked
and the owner lookup and occupied closure read return at each needed key. -/
theorem SpellingRouteTotal.of_owner_lookup {inp : parse.Input} (localMap : inp.views.local.flat = none)
    (ownerLookup : ∀ text, SpellingText text → ∀ key, nameGet inp.env text = Result.ok (some key) →
      ∃ entry, storage.packed.OwnerMap.lookup_entry inp.views.owners key = Result.ok entry)
    (closure : ∀ current, inp.views.current = some current →
      ∃ words, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord inp.views.closures
        (UScalar.cast .Usize current) = Result.ok words) :
    SpellingRouteTotal inp := by
  intro text fixed key raw
  obtain ⟨routed, read⟩ := visible_constant_total localMap key
  exact ⟨routed, read, fun _ => visible_total (ownerLookup text fixed key raw) closure⟩

theorem SpellingRouteTotal.of_frame {before after : parse.Input} (route : SpellingRouteTotal before)
    (views : after.views = before.views)
    (lookupFrame : ∀ text, SpellingText text → nameGet after.env text = nameGet before.env text) :
    SpellingRouteTotal after := by
  intro text fixed key lookup
  obtain ⟨routed, atRoute, atVisibility⟩ := route text fixed key (by rw [← lookupFrame text fixed]; exact lookup)
  refine ⟨routed, ?_, fun same => views.symm ▸ atVisibility same⟩
  unfold parse.views.Input.visible_constant at atRoute ⊢
  rwa [views]

/-- Resolve a raw spelling key in the actual view and declaration table. -/
noncomputable def spellingWithRows (inp : parse.Input) (rows : U32 → Option env.Decl) :
    Option U32 → Result (Option U32)
  | none => Result.ok none
  | some key => do
    let routed ← parse.views.Input.visible_constant inp key
    if routed = key then
      if (rows key).isSome then
        let visible ← parse.views.ModuleViews.visible inp.views key
        core.bool.Bool.then_some visible key
      else Result.ok none
    else Result.ok none

/-- Spelling returns the exact raw key when the view routes it to itself
and the declaration exists and is visible. -/
theorem spelling_rows {inp : parse.Input} {text : Str} {rows : U32 → Option env.Decl} {raw : Option U32}
    (table : EnvRows inp.env rows) (lookup : nameGet inp.env text = Result.ok raw) :
    parse.views.Input.spelling inp text = spellingWithRows inp rows raw := by
  unfold parse.views.Input.spelling
  simp only [env.Environment.impl.name_map, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
  have hlookup :
      storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
        (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        inp.env.name_map text = Result.ok raw := lookup
  rw [hlookup, bind_ok]
  cases raw with
  | none => rfl
  | some key =>
    dsimp only
    unfold spellingWithRows
    congr 1; funext routed
    by_cases heq : routed = key
    · simp only [heq, ↓reduceIte]
      have hck :
          storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
            PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord inp.env.decls key =
          Result.ok (rows key).isSome := by
        unfold storage.Map.contains_key
        have hmap := table.map key
        unfold lookupDeclInMap at hmap
        rw [hmap, bind_ok]
        cases rows key <;> rfl
      rw [hck, bind_ok]
      cases rows key <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ↓reduceIte, core.bool.Bool.then_some]
    · simp only [heq, ↓reduceIte, core.bool.Bool.then_some, Bool.false_eq_true]

theorem spelling_positive {inp : parse.Input} {text : Str} {rows : U32 → Option env.Decl} {key : U32}
    (table : EnvRows inp.env rows) (read : parse.views.Input.spelling inp text = Result.ok (some key)) :
    nameGet inp.env text = Result.ok (some key) ∧ (rows key).isSome ∧
      parse.views.Input.visible_constant inp key = Result.ok key ∧ parse.views.ModuleViews.visible inp.views key = Result.ok true := by
  have observed := read
  unfold parse.views.Input.spelling at observed
  simp only [env.Environment.impl.name_map, bind_ok] at observed
  obtain ⟨raw, atRaw, _⟩ := bind_eq_ok observed
  change nameGet inp.env text = Result.ok raw at atRaw
  rw [spelling_rows table atRaw] at read
  cases raw with
  | none => cases Result.ok_injective read
  | some n =>
    unfold spellingWithRows at read
    obtain ⟨routed, route, read⟩ := bind_eq_ok read
    split at read
    · rename_i same
      subst routed
      split at read
      · rename_i present
        obtain ⟨visible, atVisible, read⟩ := bind_eq_ok read
        cases visible
        · cases Result.ok_injective read
        · cases Option.some.inj (Result.ok_injective read)
          exact ⟨atRaw, present, route, atVisible⟩
      · cases Result.ok_injective read
    · cases Result.ok_injective read

theorem spelling_returns {inp : parse.Input} {rows : U32 → Option env.Decl}
    (table : EnvRows inp.env rows) (names : NameMapTotal inp.env) (route : SpellingRouteTotal inp)
    {text : Str} (fixed : SpellingText text) :
    ∃ result, parse.views.Input.spelling inp text = Result.ok result := by
  obtain ⟨raw, lookup⟩ := names text
  rw [spelling_rows table lookup]
  cases raw with
  | none => exact ⟨none, rfl⟩
  | some key =>
    obtain ⟨routed, atRoute, atVisibility⟩ := route text fixed key lookup
    simp only [spellingWithRows, atRoute, bind_ok]
    split
    · rename_i same
      split
      · obtain ⟨visible, atVisible⟩ := atVisibility same
        simp only [atVisible, bind_ok, core.bool.Bool.then_some]
        exact ⟨_, rfl⟩
      · exact ⟨none, rfl⟩
    · exact ⟨none, rfl⟩

/-- `refresh_context` (`parse/views.rs`) keeps the environment invariant at the input's context: a kept
context keeps `reservedNamed`, and a fresh one resolves a reserved text to the handle the name map gives
it, which `EnvOK` at `LIVE` names. Route: `refresh_context_progress` for the record; in the fresh branch,
`refresh_context_loop_spellings` and `resolve_from_slots` turn a resolution into `spelling inp text = ok
(some n)`, whose `some` branch reads `nameGet inp.env text = ok (some n)`, i.e. `synthetic.resolve inp.env
LIVE text`; then `hL.reservedNamed`. The other fields do not read the context. -/
theorem refresh_context_envOK {t : term.Terms} {rows : U32 → Option env.Decl} {inp out : parse.Input}
    {force : Bool} (h : parse.views.Input.refresh_context inp force = Result.ok out)
    (hE : EnvOK t inp.env inp.context rows) (hL : EnvOK t inp.env synthetic.Context.LIVE rows) :
    EnvOK t out.env out.context rows := by
  obtain ⟨names, slots, ⟨-, rfl, -⟩ | ⟨gen, ctx, hc, rfl⟩⟩ := refresh_context_capture h
  · exact hE
  · have cache := (fresh_cached slots hc).2
    refine { hE with reservedNamed := ?_ }
    intro text n member resolves
    obtain ⟨i, pos⟩ := reserved_spelling member
    obtain ⟨o, -, spelled⟩ := slots i text pos
    have same := Result.ok_injective ((cache.2.2.2 text (reserved_spelling member) o spelled).symm.trans resolves)
    have read := (spelling_positive hL.table (same ▸ spelled)).1
    apply hL.reservedNamed text n member
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), read, Std.bind_ok]

/-- One accepted `Input::insert_decl` of an admissible row keeps the environment invariant at the input's own
context, given it at that context and at `LIVE`. Route: `insert_decl_env h` for the `Environment.insert`; without a
refresh the context stays and `hE.insert` closes it; at a spelling refresh, `refresh_context_envOK` at the
intermediate input `{ inp with env := e }` from `hE.insert` and `hL.insert` (the fixed-context steps). -/
theorem insert_decl_envOK_context {t : term.Terms} {rows : U32 → Option env.Decl} {inp out : parse.Input}
    {d : env.Decl} (h : parse.Input.insert_decl inp d = Result.ok (.Ok (), out)) (hrow : RowOK t inp.env d)
    (hE : EnvOK t inp.env inp.context rows) (hL : EnvOK t inp.env synthetic.Context.LIVE rows) :
    EnvOK t out.env out.context (Function.update rows d.name (some d)) := by
  have henv := insert_decl_env h
  unfold parse.Input.insert_decl at h
  simp only [lift, bind_ok] at h
  unfold parse.Input.insert_decl_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨r, e⟩, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b
    · cases (Prod.mk.inj (Result.ok_injective h)).2
      exact hE.insert henv hrow
    · simp only [↓reduceIte] at h
      obtain ⟨self1, hr, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      have he : out.env = e := by rw [(refresh_context_progress hr).1]
      rw [he] at henv
      exact refresh_context_envOK hr (hE.insert henv hrow) (hL.insert henv hrow)

/-- At the input's context, positive reserved slots have the same names as in the live environment. -/
theorem input_context_envOK {inp : parse.Input} {ctx : synthetic.Context} {t : term.Terms} {rows}
    (live : EnvOK t inp.env synthetic.Context.LIVE rows) (cache : CachedContextOK inp)
    (names : NameMapTotal inp.env) (route : SpellingRouteTotal inp)
    (capture : parse.views.Input.context inp = Result.ok ctx) : EnvOK t inp.env ctx rows := by
  have context := input_context_eq capture
  subst ctx
  refine { live with reservedNamed := ?_ }
  intro text n member resolves
  obtain ⟨o, spelled⟩ := spelling_returns live.table names route (reserved_spelling member)
  have out := Result.ok_injective ((cache.2.2.2 text (reserved_spelling member) o spelled).symm.trans resolves)
  have read := (spelling_positive live.table (out ▸ spelled)).1
  apply live.reservedNamed text n member
  rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), read, Std.bind_ok]

end Layered.Check
