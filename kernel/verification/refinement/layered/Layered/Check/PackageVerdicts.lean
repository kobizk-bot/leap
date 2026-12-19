import Layered.Check.PackageContext
import Layered.Check.PooledVerdicts
import Layered.Check.NativeVerdicts
import Layered.Nbe.Physical.InitEngine
import LeapRefinement.Transfer.Twin.NbeStore

/-! # The checking store a package takes and the verdict map it returns -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical

open Leap.Host Leap.Host.PureRun Leap.Statement

namespace Layered.Check

private theorem seedNativeMembership {m : NativeVerdicts} {key : U32} {value : Bool}
    {entry : std.collections.hash.map.Entry U32 Bool alloc.alloc.Global}
    {back : std.collections.hash.map.Entry U32 Bool alloc.alloc.Global → NativeVerdicts}
    {selected : Bool}
    {write : Bool → std.collections.hash.map.Entry U32 Bool alloc.alloc.Global}
    (read : std.collections.hash.map.HashMap.entry core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m key = Result.ok (entry, back))
    (insert : std.collections.hash.map.Entry.or_insert entry value = Result.ok (selected, write)) :
    ∀ x ∈ (back (write selected)).contents.entries, x ∈ m.contents.entries ∨ x = (key, value) := by
  classical
  unfold std.collections.hash.map.HashMap.entry at read
  rw [KernelModel.search_identity _ Leap.Refinement.Models.eqSpec_u32] at read
  simp only [bind_ok] at read
  split at read
  · rename_i stored old found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
    unfold std.collections.hash.map.Entry.or_insert at insert
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective insert)
    intro x hx
    apply Or.inl
    change x ∈ (KernelModel.updateValue m.contents stored old).entries at hx
    simp only [KernelModel.updateValue, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    by_cases same : p.1 = stored
    · simp only [same, ↓reduceIte]
      exact List.mem_of_find?_eq_some found
    · simpa only [same, ↓reduceIte] using hp
  · split at read
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
      unfold std.collections.hash.map.Entry.or_insert at insert
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective insert)
      intro x hx
      change x ∈ (m.contents.put key value).entries at hx
      simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.mem_cons,
        List.mem_filter] at hx
      exact hx.elim Or.inr (fun old => Or.inl old.1)
    · exact (vis_not_ok read).elim

/-- The base-seeding loop of `stage_store` (`parse.rs`) changes only the native map, and every positive verdict
it leaves comes from the store or from the base map. -/
private theorem stage_seed_loop (P : U32 → Prop)
    (xs : List (U32 × Bool)) (store out : nbe.Store)
    (h : parse.Input.stage_store_loop ⟨xs⟩ store = Result.ok out)
    (hc : ∀ n, (n, true) ∈ store.native.contents.entries → P n)
    (hb : ∀ n, (n, true) ∈ xs → P n) :
    out = { store with native := out.native } ∧ (∀ n, (n, true) ∈ out.native.contents.entries → P n) := by
  induction xs generalizing store out with
  | nil =>
    unfold parse.Input.stage_store_loop at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, hc⟩
  | cons item rest ih =>
    obtain ⟨key, value⟩ := item
    unfold parse.Input.stage_store_loop at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      nbe.Store.verdicts, bind_ok] at h
    obtain ⟨⟨entry, back⟩, read, h⟩ := bind_eq_ok h
    obtain ⟨⟨selected, write⟩, inserted, h⟩ := bind_eq_ok h
    have step : ∀ n, (n, true) ∈ (back (write selected)).contents.entries → P n := by
      intro n hn
      rcases seedNativeMembership read inserted _ hn with old | new
      · exact hc n old
      · exact hb n (List.mem_cons.mpr (.inl new))
    obtain ⟨frame, receipts⟩ := ih _ out h step (fun n hn => hb n (List.mem_cons_of_mem _ hn))
    exact ⟨frame, receipts⟩

/-- Every positive verdict of `s'` comes from `s` or from the base verdicts `base`, each under a key equal to
`s'`'s. Negative verdicts are unconstrained: receipts are owed only for positive entries (`VerdictsOK`). -/
def VerdictsFrom (s' s : nbe.Store) (base : nbe.Known × NativeVerdicts) : Prop :=
  ∀ m, (m, true) ∈ s'.native.contents.entries →
    ((m, true) ∈ s.native.contents.entries ∧ s'.verdict_known = s.verdict_known) ∨
    ((m, true) ∈ base.2.contents.entries ∧ s'.verdict_known = base.1)

theorem VerdictsFrom.refl (s : nbe.Store) (base : nbe.Known × NativeVerdicts) : VerdictsFrom s s base :=
  fun _ hm => .inl ⟨hm, rfl⟩

theorem VerdictsFrom.trans {s'' s' s : nbe.Store} {base : nbe.Known × NativeVerdicts}
    (h2 : VerdictsFrom s'' s' base) (h1 : VerdictsFrom s' s base) : VerdictsFrom s'' s base := fun m hm => by
  rcases h2 m hm with ⟨hm', hk⟩ | hb
  · rcases h1 m hm' with ⟨hm0, hk'⟩ | ⟨hb0, hk'⟩
    · exact .inl ⟨hm0, hk.trans hk'⟩
    · exact .inr ⟨hb0, hk.trans hk'⟩
  · exact .inr hb

theorem VerdictsFrom.of_eq {s' s : nbe.Store} (base : nbe.Known × NativeVerdicts) (hn : s'.native = s.native)
    (hk : s'.verdict_known = s.verdict_known) : VerdictsFrom s' s base := fun _ hm => .inl ⟨by rw [← hn]; exact hm, hk⟩

private theorem stageStoreResult {inp : parse.Input} {checks store rest : nbe.Store} {ctx : synthetic.Context}
    (run : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    ∃ selected, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok rest ∧
      nbe.Store.for_context checks ctx = Result.ok selected ∧
      (store = selected ∨
        (inp.base_verdicts.1 = ctx.known ∧
          parse.Input.stage_store_loop ⟨KernelModel.mapOrder inp.base_verdicts.2⟩ selected = Result.ok store)) := by
  classical
  unfold parse.Input.stage_store at run
  obtain ⟨⟨before, default⟩, take, run⟩ := bind_eq_ok run
  unfold core.mem.take at take
  obtain ⟨_, fresh, take⟩ := bind_eq_ok take
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
  obtain ⟨selected, hselected, run⟩ := bind_eq_ok run
  obtain ⟨key, known, run⟩ := bind_eq_ok run
  have keyIs : key = ctx.known := by
    unfold synthetic.Context.impl.known at known
    obtain ⟨_, _, known⟩ := bind_eq_ok known
    exact (Result.ok_injective known).symm
  cases keyIs
  simp only [Layered.Nbe.verdict_known_eq, bind_ok] at run
  change (if decide (ctx.known = inp.base_verdicts.1) = true then _ else _) = _ at run
  split at run
  · rename_i hkey
    obtain ⟨iter, iterator, run⟩ := bind_eq_ok run
    obtain ⟨seeded, seed, run⟩ := bind_eq_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    simp only [SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
      std.collections.hash.map.HashMap.iter] at iterator
    cases Result.ok_injective iterator
    exact ⟨selected, fresh, hselected, .inr ⟨(of_decide_eq_true hkey).symm, seed⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨selected, fresh, hselected, .inl rfl⟩

private theorem stageSelectedSource {checks selected : nbe.Store} {ctx : synthetic.Context}
    (run : nbe.Store.for_context checks ctx = Result.ok selected) :
    selected.verdict_known = ctx.known ∧
      (∀ n, (n, true) ∈ selected.native.contents.entries →
        (n, true) ∈ checks.native.contents.entries ∧ checks.verdict_known = ctx.known) := by
  obtain ⟨key, before, vs, known, _, _, kept, cleared, rfl⟩ := Layered.Nbe.store_for_context_spec run
  have keyIs : key = ctx.known := by
    unfold synthetic.Context.impl.known at known
    obtain ⟨_, _, known⟩ := bind_eq_ok known
    exact (Result.ok_injective known).symm
  cases keyIs
  refine ⟨rfl, ?_⟩
  intro n hn
  by_cases same : checks.verdict_known = ctx.known
  · exact ⟨kept same ▸ hn, same⟩
  · have empty := cleared same
    unfold std.collections.hash.map.HashMap.clear at empty
    cases Result.ok_injective empty
    cases hn

/-- The store `stage_store` (`parse.rs`) selects has the context's key, and its positive verdicts come from the
store it is given under an equal key, or from the base verdicts under the base key. -/
theorem stage_store_from {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {store rest : nbe.Store} (h : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    store.verdict_known = ctx.known ∧ VerdictsFrom store checks inp.base_verdicts := by
  obtain ⟨selected, _, select, done⟩ := stageStoreResult h
  obtain ⟨key, source⟩ := stageSelectedSource select
  rcases done with rfl | ⟨baseKey, seeded⟩
  · exact ⟨key, fun n hn => let orig := source n hn; .inl ⟨orig.1, key.trans orig.2.symm⟩⟩
  · let P := fun n =>
      ((n, true) ∈ checks.native.contents.entries ∧ checks.verdict_known = ctx.known) ∨
        (n, true) ∈ inp.base_verdicts.2.contents.entries
    obtain ⟨frame, positive⟩ := stage_seed_loop P _ _ _ seeded
      (fun n hn => .inl (source n hn)) (fun _ hm => .inr ((KernelModel.mapOrder_perm _).mem_iff.mp hm))
    have key' : store.verdict_known = ctx.known := (congrArg nbe.Store.verdict_known frame).trans key
    exact ⟨key', fun n hn => (positive n hn).elim
      (fun orig => .inl ⟨orig.1, key'.trans orig.2.symm⟩) (fun orig => .inr ⟨orig, key'.trans baseKey.symm⟩)⟩

/-- `stage_store` leaves the default store behind; base seeding changes only the native map of the selected
store. -/
theorem stage_store_fields {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {store rest : nbe.Store} (h : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    ∃ selected, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok rest ∧
      nbe.Store.for_context checks ctx = Result.ok selected ∧ store = { selected with native := store.native } := by
  obtain ⟨selected, fresh, select, done⟩ := stageStoreResult h
  rcases done with rfl | ⟨_, seed⟩
  · exact ⟨store, fresh, select, rfl⟩
  · exact ⟨selected, fresh, select, (stage_seed_loop (fun _ => True) _ _ _ seed (fun _ _ => trivial)
      (fun _ _ => trivial)).1⟩

/-- `stage_store` (`parse.rs`) selects the checking store for the context, leaving the default store behind;
the base supplies missing verdicts only when its key is the context's. The selected store has the context's
key and verdicts valid at the input. -/
theorem stage_store_frame {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {store rest : nbe.Store}
    (res : KnownResolutions inp.env ctx ctx.known)
    (holder : HolderOK inp.t inp.env checks.verdict_known checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    ∃ selected, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok rest ∧
      nbe.Store.for_context checks ctx = Result.ok selected ∧
      store = { selected with native := store.native } ∧ store.verdict_known = ctx.known ∧
      VerdictsOK inp.t inp.env ctx store.native ∧ HolderOK inp.t inp.env store.verdict_known store.native := by
  obtain ⟨selected, fresh, select, shape⟩ := stage_store_fields h
  obtain ⟨key, source⟩ := stage_store_from h
  have valid : VerdictsOK inp.t inp.env ctx store.native := by
    intro n positive
    rcases source n positive with ⟨member, same⟩ | ⟨member, same⟩
    · exact holder ctx ((key.symm.trans same) ▸ res.headsAt) n member
    · exact base ctx ((key.symm.trans same) ▸ res.headsAt) n member
  exact ⟨selected, fresh, select, shape, key, valid, key.symm ▸ valid.holder res⟩

/-- Taking the package store exposes the recorder on the selected store and writes back its exact terms and map. -/
theorem take_package_store_fieldsP {inp out : parse.Input} {store : nbe.Store}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store inp
      body.eval body.entry q = .ok ((store, out), rest)) :
    ∃ (ctx : alloc.sync.Arc synthetic.Context) (empty : NativeVerdicts)
      (withV staged vacant : nbe.Store) (ops : Slice U32)
      (selectStart selectRest recordStart recordRest : Cursor pureSignature),
      parse.views.Input.context inp = .ok ctx ∧
      (let seed := Twin.Body.Kernel.nbe.Store.with_verdicts inp.package_verdicts.1 inp.package_verdicts.2
       ∃ afterSeed, seed.eval seed.entry q = .ok (withV, afterSeed)) ∧
      (let select := Twin.Body.Kernel.parse.Input.stage_store
          ({ inp with package_verdicts := (nbe.Known.NONE, empty) }) withV ctx.deref
       select.eval select.entry selectStart = .ok ((staged, vacant), selectRest)) ∧
      AllReplies (LegalReply pureClosures owner) selectStart ∧
      AllReplies (LegalReply pureClosures owner) recordStart ∧
      (let record := Twin.Body.Kernel.native.record inp.t inp.env ctx.deref staged.native ops
       record.eval record.entry recordStart = .ok ((out.t, store.native), recordRest)) ∧
      store = { staged with native := store.native } ∧
      out = { inp with t := out.t, package_verdicts := (nbe.Known.NONE, empty) } := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.Input.take_package_store.eq_body] at run
  obtain ⟨ctx, context, run⟩ := body_bind_lift_ok run
  obtain ⟨empty, _, run⟩ := body_bind_lift_ok run
  obtain ⟨withV, selectStart, seeded, run⟩ := body_bind_ok run
  obtain ⟨_, seedCut⟩ := body_prefix _ _ seeded
  have selectLegal := allReplies_suffix (seedCut ▸ legal)
  obtain ⟨_, deref, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective deref
  obtain ⟨⟨staged, vacant⟩, selectRest, selected, run⟩ := body_bind_ok run
  obtain ⟨_, selectCut⟩ := body_prefix _ _ selected
  have legal := allReplies_suffix (selectCut ▸ selectLegal)
  obtain ⟨ops, recordStart, visible, run⟩ := body_bind_ok run
  obtain ⟨_, visibleCut⟩ := body_prefix _ _ visible
  have recordLegal := allReplies_suffix (visibleCut ▸ legal)
  obtain ⟨_, deref, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective deref
  obtain ⟨⟨vs, write⟩, parts, run⟩ := body_bind_lift_ok run
  unfold nbe.Store.verdicts at parts
  cases Result.ok_injective parts
  obtain ⟨⟨t, after⟩, recordRest, recorded, finish⟩ := body_bind_ok run
  obtain ⟨done, _⟩ := body_lift_ok finish
  cases Result.ok_injective done
  exact ⟨ctx, empty, withV, staged, vacant, ops.deref, selectStart, selectRest, recordStart, recordRest,
    context, ⟨selectStart, seeded⟩, selected, selectLegal, recordLegal, recorded, rfl, rfl⟩

/-- The selected store and the fresh replacement are the source outputs on legal replies. -/
theorem stage_store_replayP {inp : parse.Input} {ctx : synthetic.Context}
    {seeded staged vacant : nbe.Store} {owner : Option InputId}
    {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let select := Twin.Body.Kernel.parse.Input.stage_store inp seeded ctx
      select.eval select.entry q = .ok ((staged, vacant), rest)) :
    parse.Input.stage_store inp seeded ctx = .ok (staged, vacant) := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.Input.stage_store.eq_body] at run
  obtain ⟨⟨old, default⟩, _, defaultRun, run⟩ := body_bind_ok run
  obtain ⟨fresh, _, freshRun, shape⟩ := body_bind_ok defaultRun
  obtain ⟨pair, _⟩ := body_lift_ok shape
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pair)
  have freshSrc := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src legal freshRun
  obtain ⟨_, cut⟩ := body_prefix _ _ defaultRun
  obtain ⟨selected, _, select, done⟩ := body_bind_ok run
  have selectSrc := Leap.Host.Transfer.nbe.Store.for_context_src (allReplies_suffix (cut ▸ legal)) select
  unfold parse.Input.stage_store core.mem.take
  simp only [freshSrc, bind_ok]
  change Aeneas.Std.bind (nbe.Store.for_context seeded ctx) _ = _
  rw [selectSrc, bind_ok]
  exact (body_lift_ok done).1

/-- Selection and base seeding edit only the verdict fields and tag of a fresh store. -/
theorem stage_store_fresh_fieldsP {inp : parse.Input} {ctx : synthetic.Context}
    {known : nbe.Known} {native : NativeVerdicts} {seeded staged vacant : nbe.Store}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (seedRun : let seed := Twin.Body.Kernel.nbe.Store.with_verdicts known native
      seed.eval seed.entry q = .ok (seeded, rest))
    (select : parse.Input.stage_store inp seeded ctx = .ok (staged, vacant)) :
    ∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = .ok fresh ∧
      staged = { fresh with
        native := staged.native
        verdict_known := staged.verdict_known
        generation := staged.generation } := by
  dsimp only at seedRun
  rw [Twin.Body.Kernel.nbe.Store.with_verdicts.eq_body] at seedRun
  obtain ⟨fresh, _, freshRun, tail⟩ := body_bind_ok seedRun
  have freshSrc := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src legal freshRun
  have seededShape := (Result.ok_injective (body_lift_ok tail).1).symm
  obtain ⟨selected, _, select, stagedShape⟩ := stage_store_fields select
  have generation := (Layered.Nbe.store_default_spec freshSrc).2.2.2
  rw [seededShape] at select
  unfold nbe.Store.for_context at select
  simp only [generation, core.option.Option.is_some_and, bind_ok, Bool.false_eq_true, ↓reduceIte] at select
  obtain ⟨current, _, select⟩ := bind_eq_ok select
  obtain ⟨kept, keep, select⟩ := bind_eq_ok select
  have selectedShape := (Result.ok_injective select).symm
  have keepShape : kept = { fresh with
      native := kept.native
      verdict_known := kept.verdict_known
      generation := none } := by
    unfold nbe.Store.keep_verdicts_for at keep
    obtain ⟨different, _, keep⟩ := bind_eq_ok keep
    split at keep
    · obtain ⟨_, _, keep⟩ := bind_eq_ok keep
      cases Result.ok_injective keep
      rfl
    · cases Result.ok_injective keep
      rfl
  refine ⟨fresh, freshSrc, ?_⟩
  rw [stagedShape, selectedShape, keepShape]

/-- The selected package store retains only receipts keyed to the captured context. -/
private theorem package_store_selected_holderP {inp : parse.Input} {ctx : alloc.sync.Arc synthetic.Context}
    {empty : NativeVerdicts} {seeded staged vacant : nbe.Store}
    {owner : Option InputId} {q seedRest selectStart selectRest : Cursor pureSignature}
    (package : HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (selectLegal : AllReplies (LegalReply pureClosures owner) selectStart)
    (seedRun : let seed := Twin.Body.Kernel.nbe.Store.with_verdicts inp.package_verdicts.1 inp.package_verdicts.2
      seed.eval seed.entry q = .ok (seeded, seedRest))
    (selectRun : let stagedInput := { inp with package_verdicts := (nbe.Known.NONE, empty) }
      let select := Twin.Body.Kernel.parse.Input.stage_store stagedInput seeded ctx.deref
      select.eval select.entry selectStart = .ok ((staged, vacant), selectRest)) :
    staged.verdict_known = ctx.deref.known ∧ HolderOK inp.t inp.env staged.verdict_known staged.native := by
  dsimp only at seedRun selectRun
  rw [Twin.Body.Kernel.nbe.Store.with_verdicts.eq_body] at seedRun
  obtain ⟨default, _, _, seededFields⟩ := body_bind_ok seedRun
  have shape := (Result.ok_injective (body_lift_ok seededFields).1).symm
  have holder : HolderOK inp.t inp.env seeded.verdict_known seeded.native := by
    rw [shape]
    exact package
  have source := stage_store_replayP selectLegal selectRun
  obtain ⟨key, provenance⟩ := stage_store_from source
  refine ⟨key, fun current resolved n positive => ?_⟩
  rcases provenance n positive with ⟨member, same⟩ | ⟨member, same⟩
  · exact holder current (same ▸ resolved) n member
  · exact base current (same ▸ resolved) n member

/-- The package store records onto the selected store and returns its updated verdicts at the captured context. -/
theorem take_package_store_frameP {inp out : parse.Input} {store : nbe.Store}
    {rows : U32 → Option env.Decl} {owner : Option InputId} {q rest : Cursor pureSignature}
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (envOK : EnvOK inp.t inp.env inp.context rows)
    (keysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (cached : CachedContextOK inp)
    (closed : DeclsClosed inp.t inp.env)
    (package : HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store inp
      body.eval body.entry q = .ok ((store, out), rest)) :
    out.env = inp.env ∧ out.context = inp.context ∧ out.generations = inp.generations ∧
      store.verdict_known = inp.context.known ∧
      NativeRecordPost inp.t out.t inp.env inp.context rows store.native ∧
      HolderOK out.t inp.env store.verdict_known store.native := by
  obtain ⟨ctx, empty, seeded, stage, vacant, ops, q₁, q₂, q₃, q₄, capture, ⟨mid, seededRun⟩,
    select, selectLegal, recordLegal, recorded, storeEq, outEq⟩ := take_package_store_fieldsP legal run
  have ⟨key, selectedHolder⟩ :=
    package_store_selected_holderP package base selectLegal seededRun select
  have sameCtx := input_context_eq capture
  subst ctx
  have dead := cached.2.1
  have known : nbe.Known.new inp.env inp.context = .ok inp.context.known := by
    simp [nbe.Known.new, synthetic.known, dead]
  have resolved := cached.1
  have post := record_frame_verdictsP hs hl hi envOK keysBase known resolved closed
    (selectedHolder inp.context (key.symm ▸ resolved.headsAt)) recordLegal recorded
  have returnedKey : store.verdict_known = inp.context.known := (congrArg nbe.Store.verdict_known storeEq).trans key
  exact ⟨by rw [outEq], by rw [outEq], by rw [outEq], returnedKey, post, returnedKey.symm ▸ post.verdicts.holder resolved⟩

/-- At the front of a returning generated block check, the actual package-store run supplies its recorder's
postcondition and the holder at the exact store passed to the block checker. -/
theorem check_block_recorded_holderP {inp out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {recursors : inductive.BlockRecords}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {owner : Option InputId} {q rest : Cursor pureSignature}
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (envOK : EnvOK inp.t inp.env inp.context rows)
    (keysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (cached : CachedContextOK inp)
    (closed : DeclsClosed inp.t inp.env)
    (package : HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.inductive.check_block inp inds ctors header recursors
      body.eval body.entry q = .ok ((result, out), rest)) :
    ∃ (store : nbe.Store) (recorded : parse.Input) (start cursor : Cursor pureSignature),
      AllReplies (LegalReply pureClosures owner) start ∧
      (let body := Twin.Body.Kernel.parse.Input.take_package_store inp
       body.eval body.entry start = .ok ((store, recorded), cursor)) ∧
      AllReplies (LegalReply pureClosures owner) cursor ∧
      recorded.env = inp.env ∧ recorded.context = inp.context ∧ recorded.generations = inp.generations ∧
      store.verdict_known = inp.context.known ∧
      NativeRecordPost inp.t recorded.t inp.env inp.context rows store.native ∧
      HolderOK recorded.t inp.env store.verdict_known store.native := by
  dsimp only at run
  rw [Twin.Body.Kernel.inductive.check_block.eq_body] at run
  obtain ⟨_, start, read, cont⟩ := body_bind_ok run
  obtain ⟨_, rfl⟩ := body_read_ok read
  replace legal := allReplies_suffix (u := [_]) legal
  obtain ⟨⟨store, recorded⟩, cursor, taken, _⟩ := body_bind_ok cont
  obtain ⟨_, cut⟩ := body_prefix _ _ taken
  exact ⟨store, recorded, start, cursor, legal, taken, allReplies_suffix (cut ▸ legal),
    take_package_store_frameP hs hl hi envOK keysBase cached closed package base legal taken⟩

/-- Every engine at the context `ctx` over the terms `t`, the environment `ev` and the known names `kn` has a ghost under
which the store `s` satisfies the store invariant in the engine's world. -/
def StoreInvAt (ctx : synthetic.Context) (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) (s : nbe.Store) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = ctx → en.known = kn →
    ∃ G, StoreInv (engineWorld en) G s ev

/-- A reset starts fresh value storage and copies both fields identifying the native receipts. -/
theorem reset_keeping_verdicts_spec {before after : nbe.Store}
    (hs : nbe.Store.reset_keeping_verdicts before = Result.ok after) :
    (∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok fresh ∧
      after = { fresh with native := before.native, verdict_known := before.verdict_known }) ∧
    (∀ W ev, NativeOK W ⟨after, ev⟩ → StoreInv W Ghost.init after ev) := by
  unfold nbe.Store.reset_keeping_verdicts at hs
  obtain ⟨⟨old, replacement⟩, htake, hs⟩ := bind_eq_ok hs
  unfold core.mem.take at htake
  obtain ⟨_, _, htake⟩ := bind_eq_ok htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
  obtain ⟨fresh, hf, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  refine ⟨⟨fresh, hf, rfl⟩, ?_⟩
  intro W ev hn
  have hs0 := (store_default_inv (W := W) (env := ev) hf).1
  exact hs0.transport (hnat := hn) (by cases hs0.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) hs0.cache.scopes hs0.scopesValid hs0.scopesBound hs0.lastScopeValid


end Layered.Check
