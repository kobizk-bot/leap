import LeapRefinement.Transfer.Twin.BuiltinsM4
import LeapRefinement.Transfer.Twin.ParseArtifact
import Layered.Stateful.Module
import Layered.Stateful.ModuleCheckpoint

/-!
# Module artifact begin simulation (`begin_module_artifact_sim`)

Twin-to-source rollback and active-view entry transfers and the simulation proof for
`parse.artifact.Input.begin_module_artifact`.
-/

namespace Layered.Stateful

open ModuleRollbackProof (rollbackModel)

section

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical
open Leap.Statement Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
/-! ### 2. Shared helpers for `begin_module_artifact_sim` and rollback -/

theorem simpleReplies_draws_sub {c : PureClosures} {o : Option InputId} {σ σ' : ReplyState}
    {q : Cursor pureSignature} (h : SimpleReplies c o σ q σ') : ∀ p ∈ σ.draws, p ∈ σ'.draws := by
  induction h using SimpleReplies.rec
    (motive_1 := fun before _ after _ => ∀ p ∈ before.draws, p ∈ after.draws)
  all_goals try intro p hp
  all_goals first
    | assumption
    | exact List.mem_cons_of_mem _ (by assumption)
    | rwa [‹FileStep _ _ _ _›.1]
    | solve_by_elim

theorem ensure_publishes_root {s : parse.Input}
    (h : parse.Input.ensure_publishes s = .ok (.Ok ())) : s.root = false := by
  unfold parse.Input.ensure_publishes at h
  cases hr : s.root with
  | false => rfl
  | true =>
    simp only [hr, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

private theorem option_arcstr_ne_false_local {o : Option Str} {x : Str}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) o (some x) = Result.ok false) :
    o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  cases o <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqShared.eq, Str.Insts.CoreCmpPartialEqStr.eq]

private theorem denotesPartialAxiom_transport {s s' : parse.Input}
    (hf : ArenasExtend s s') (hb : ArenasExtend s' s)
    (hsel : ∀ p h, SelectedPartialHandle s'.views p h ↔ SelectedPartialHandle s.views p h)
    {p : U32 × U32} {q : Model.ModIdx × Model.Name}
    (h : DenotesPartialAxiom s p q) : DenotesPartialAxiom s' p q := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨x, hx, hdn⟩ | ⟨hno, hrest⟩
  · exact .inl ⟨x, (hsel p x).mpr hx, hdn.mono hf⟩
  · refine .inr ⟨fun ⟨x, hx⟩ => hno ⟨x, (hsel p x).mp hx⟩, ?_⟩
    rcases hrest with hdn | ⟨hnone, hq⟩
    · exact .inl (hdn.mono hf)
    · exact .inr ⟨fun ⟨nm, hdn⟩ => hnone ⟨nm, hdn.mono hb⟩, hq⟩

private theorem repM_rekind_marks {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mks : List Model.Mark}
    (hrep : RepM s k g ctr)
    (hlen : mks.length = k.marks.length)
    (hsame : ∀ i (hi : i < mks.length),
      let a := mks[i]'hi
      let b := k.marks[i]'(hlen ▸ hi)
      a.len = b.len ∧ a.artLen = b.artLen ∧ a.view = b.view ∧ a.masked = b.masked) :
    RepM s { k with marks := mks } g ctr := by
  have hmapLen : mks.map (·.len) = k.marks.map (·.len) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    exact (hsame i (by simpa using hi1)).1
  have hmapArtLen : mks.map (·.artLen) = k.marks.map (·.artLen) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    exact (hsame i (by simpa using hi1)).2.1
  have hmem : ∀ mk ∈ mks, ∃ mk0 ∈ k.marks,
      mk.len = mk0.len ∧ mk.artLen = mk0.artLen ∧ mk.view = mk0.view ∧ mk.masked = mk0.masked := by
    intro mk hmk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmk
    exact ⟨k.marks[i]'(hlen ▸ hi), List.getElem_mem _, hsame i hi⟩
  have hviews : RepViews s { k with marks := mks } g.rows :=
    { hrep.views with rootEq := hrep.views.rootEq }
  have hmodel : RepMarksModelM { k with marks := mks } g :=
    { lenEq := hrep.marks.model.lenEq.trans hlen.symm
      markBounds := fun mk hmk => by
        obtain ⟨mk0, hmk0, hl, _, _, _⟩ := hmem mk hmk
        rw [hl]; exact hrep.marks.model.markBounds mk0 hmk0
      markDesc := hmapLen ▸ hrep.marks.model.markDesc
      markArtBounds := fun mk hmk => by
        obtain ⟨mk0, hmk0, _, hal, _, _⟩ := hmem mk hmk
        rw [hal]; exact hrep.marks.model.markArtBounds mk0 hmk0
      markArtDesc := hmapArtLen ▸ hrep.marks.model.markArtDesc
      markIdentity := fun i hi => by
        have hi' : i < k.marks.length := hrep.marks.model.lenEq ▸ hi
        have hiM : i < mks.length := hlen.symm ▸ hi'
        have hl := (hsame i hiM).1
        have h0 := hrep.marks.model.markIdentity i hi
        dsimp only at h0 ⊢
        change DeclIdentityOK (g.marks[i]'hi).inpC (k.toK.entries.take (mks[i]'hiM).len) (g.marks[i]'hi).rowsC
        rw [hl]; exact h0
      markChecked := fun i hi => by
        have hi' : i < k.marks.length := hrep.marks.model.lenEq ▸ hi
        have hiM : i < mks.length := hlen.symm ▸ hi'
        have hl := (hsame i hiM).1
        have h0 := hrep.marks.model.markChecked i hi
        dsimp only at h0 ⊢
        rw [hl]; exact h0 }
  have hmarks : RepMarksM s { k with marks := mks } g ctr :=
    { hrep.marks with
      model := hmodel
      markViews := fun i m mk hm hmk => by
        have hiM : i < mks.length := (List.getElem?_eq_some_iff.mp hmk).1
        have hiK : i < k.marks.length := hlen ▸ hiM
        have hmkEq : mks[i]'hiM = mk := Option.some.inj ((List.getElem?_eq_getElem hiM).symm.trans hmk)
        have h0 := hrep.marks.markViews i m (k.marks[i]'hiK) hm (List.getElem?_eq_getElem hiK)
        obtain ⟨hl, hal, hv, hms⟩ := hsame i hiM
        rw [hmkEq] at hl hal hv hms
        refine ⟨by rw [hv]; exact h0.1, ?_⟩
        have hEq : ({ k with
            entries := k.entries.take mk.len
            artifacts := k.artifactsAt mk.artLen
            view := mk.view
            masked := mk.masked
            marks := mks } : Model.KM) =
          ({ k with
            entries := k.entries.take (k.marks[i]'hiK).len
            artifacts := k.artifactsAt (k.marks[i]'hiK).artLen
            view := (k.marks[i]'hiK).view
            masked := (k.marks[i]'hiK).masked
            marks := mks } : Model.KM) := by
          simp only [hl, hal, hv, hms]
        change RepViews m.inpC ({ k with
          entries := k.entries.take mk.len
          artifacts := k.artifactsAt mk.artLen
          view := mk.view
          masked := mk.masked
          marks := mks } : Model.KM) m.rowsC
        rw [hEq]
        exact { h0.2 with rootEq := h0.2.rootEq }
      rootView := fun i m mk hm hmk hv => by
        have hiM : i < mks.length := (List.getElem?_eq_some_iff.mp hmk).1
        have hiK : i < k.marks.length := hlen ▸ hiM
        have hmkEq : mks[i]'hiM = mk := Option.some.inj ((List.getElem?_eq_getElem hiM).symm.trans hmk)
        have hve := (hsame i hiM).2.2.1
        rw [hmkEq] at hve
        exact hrep.marks.rootView i m (k.marks[i]'hiK) hm (List.getElem?_eq_getElem hiK) (hve ▸ hv) }
  have htoK : ({ k with marks := mks } : Model.KM).toK = k.toK := by
    simp only [Model.KM.toK, hmapLen]
  exact ⟨hrep.notFailed, hrep.packed, hrep.partialShape, hrep.live, hviews, hmarks,
    hrep.caches, htoK.symm ▸ hrep.jobs, hrep.identityOK, hrep.prefixSafeRowRefs⟩

private theorem repM_replace_view_closure {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {v : Model.View} {cl' : List Model.ModIdx}
    (hrep : RepM s k g ctr) (hv : k.view = some v)
    (hcl : ∀ o, o ∈ cl' ↔ o ∈ v.closure) :
    RepM s { k with view := some { v with closure := cl' } } g ctr := by
  let k' : Model.KM := { k with view := some { v with closure := cl' } }
  have hclosAt : ∀ o x, x ∈ Model.closureOfAt k' o ↔ x ∈ Model.closureOfAt k o := by
    intro o x
    rw [Model.closureOfAt_of_view_some (k := k') rfl, Model.closureOfAt_of_view_some (k := k) hv]
    by_cases ho : v.module = o
    · simp only [ho, ↓reduceIte]; exact hcl x
    · simp only [ho, ↓reduceIte]; rfl
  have hvis : ∀ nm, Model.Visible k' nm ↔ Model.Visible k nm := by
    intro nm
    simp only [Model.Visible, k', hv, Model.KM.ownerOf]
    cases (k.entries.find? (fun e => e.rows.any (·.name == nm))).bind (·.owner) with
    | none => rfl
    | some o => exact hcl o
  have hviews : RepViews s k' g.rows :=
    { hrep.views with
      rootQuotEqTether := fun hrt fam eqN hlog hown =>
        hrep.views.rootQuotEqTether hrt fam eqN hlog (by simpa [k', hv, Model.KM.ownerOf] using hown)
      fixedSupportCopyOwner := fun disp actual nm route distinct known fixed => by
        obtain ⟨view, copiedName, active, copied, owned⟩ :=
          hrep.views.fixedSupportCopyOwner disp actual nm route distinct known fixed
        have sameView := Option.some.inj (active.symm.trans hv)
        exact ⟨{ v with closure := cl' }, copiedName, rfl, copied, sameView ▸ owned⟩
      registryMatch := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hrep.views.registryMatch
        refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, a8, ?_⟩
        · simpa [k', hv] using a5
        · intro idx
          have hartEq : k'.artifactOf (UInt32.ofNat idx.val) = k.artifactOf (UInt32.ofNat idx.val) := rfl
          simpa [k', hv, hartEq] using a6 idx
        · intro idx1 idx2 ord1 ord2 h1 h2
          have h0 := a7 idx1 idx2 ord1 ord2 h1 h2
          exact ⟨h0.1, h0.2.trans (hclosAt _ _).symm⟩
        · intro v' nm idx curOrd hv' hnat hidx hmod
          simp only [k', Option.some.injEq] at hv'
          subst hv'
          exact a9 v nm idx curOrd hv hnat hidx hmod
      viewMatch := by
        obtain ⟨b1, b2, b3, b4⟩ := hrep.views.viewMatch
        refine ⟨by simpa [k', hv] using b1, fun hn => by simp [k'] at hn, ?_, ?_⟩
        · intro v' hv'
          simp only [k', Option.some.injEq] at hv'
          subst hv'
          obtain ⟨curOrd, idx, c1, c2, c3, c4, c5, c6, c7⟩ := b3 v hv
          refine ⟨curOrd, idx, c1, c2, c3, ?_, c5, ?_, c7⟩
          · intro ord
            rw [c4 ord]
            exact ⟨fun ⟨mIdx, hm, hmem⟩ => ⟨mIdx, hm, (hcl _).mpr hmem⟩,
                   fun ⟨mIdx, hm, hmem⟩ => ⟨mIdx, hm, (hcl _).mp hmem⟩⟩
          · intro hnat o
            rw [hcl o]
            exact c6 hnat o
        · intro h nm his hdn
          rw [b4 h nm his hdn, hvis nm]
      maskOwners := fun v' hv' m hm => by
        simp only [k', Option.some.injEq] at hv'
        subst hv'
        exact hrep.views.maskOwners v hv m hm
      writerDisplay := fun v' hv' hnat => by
        simp only [k', Option.some.injEq] at hv'
        subst hv'
        exact hrep.views.writerDisplay v hv hnat
      closureSupport := fun idx1 ord1 ord2 h1 h2 => by
        obtain ⟨idx2, h3, h4⟩ := hrep.views.closureSupport idx1 ord1 ord2 h1 h2
        exact ⟨idx2, h3, (hclosAt _ _).mpr h4⟩
      activeIdentity := fun v' ord hv' hcur => by
        simp only [k', Option.some.injEq] at hv'
        subst hv'
        exact hrep.views.activeIdentity v ord hv hcur
      rootViewMatch := fun v' hv' hrt => by
        simp only [k', Option.some.injEq] at hv'
        subst hv'
        exact hrep.views.rootViewMatch v hv hrt }
  have hmarks : RepMarksM s k' g ctr :=
    { hrep.marks with
      model := hrep.marks.model.of_same_entries_marks rfl rfl rfl
      markViews := fun i m mk hm hmk => hrep.marks.markViews i m mk hm hmk
      rootView := fun i m mk hm hmk hvm => hrep.marks.rootView i m mk hm hmk hvm }
  exact ⟨hrep.notFailed, hrep.packed, hrep.partialShape, hrep.live, hviews, hmarks,
    hrep.caches, hrep.jobs, hrep.identityOK, hrep.prefixSafeRowRefs⟩

private theorem repM_lower_ctr {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr ctr' : Nat}
    (hrep : RepM s k g ctr) (hle : ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr') :
    RepM s k g ctr' :=
  { hrep with marks := { hrep.marks with owners := ⟨hrep.marks.owners.1, hle⟩ } }


private theorem repM_of_views_change_marks {s : parse.Input} {mv' : parse.views.ModuleViews}
    {k : Model.KM} {g g' : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr)
    (hgRows : g'.rows = g.rows)
    (hown : mv'.owners = s.views.owners)
    (hcur : mv'.current = s.views.current)
    (hloc : mv'.«local» = s.views.«local»)
    (hclo : mv'.closures = s.views.closures)
    (hviews : RepViews { s with views := mv' } k g'.rows)
    (hmarks : RepMarksM { s with views := mv' } k g' ctr)
    (hfp : FingerprintsValidFor { s with views := mv' } s.fingerprints) :
    RepM { s with views := mv' } k g' ctr := by
  cases g with | mk rows0 marks0 =>
  cases g' with | mk rows marks' =>
  dsimp only at hgRows; subst hgRows
  let s' : parse.Input := { s with views := mv' }
  have hExtF : ArenasExtend s s' :=
    ⟨Layered.Check.TermsPrefix.refl _, NamesPrefix.refl _, TermArenasExtend.refl _,
      ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have hExtB : ArenasExtend s' s :=
    ⟨Layered.Check.TermsPrefix.refl _, NamesPrefix.refl _, TermArenasExtend.refl _,
      ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have hpacked : RepPacked s' rows :=
    { hrep.packed with
      bounded := ⟨hrep.packed.bounded.packed, hrep.packed.bounded.extra,
        hrep.packed.bounded.levelArgs, hrep.packed.bounded.wideMasks,
        hrep.packed.bounded.nats, hrep.packed.bounded.strs,
        hrep.packed.bounded.freeBounds, hrep.packed.bounded.levels,
        hrep.packed.bounded.names, hrep.packed.bounded.nameKeys⟩
      unleased := hrep.packed.unleased
      baseCoherence := by
        obtain ⟨img, hsb, hext⟩ := hrep.packed.baseCoherence
        refine ⟨img, hsb, fun img1 himg => ?_⟩
        obtain ⟨w⟩ := hext img1 himg
        exact ⟨{ w with packedLe := w.packedLe }⟩
      ownerMapOK := hown ▸ hrep.packed.ownerMapOK }
  have hpool : ∀ st ∈ s'.stores.val, StorePoolEntryOK s' rows st := by
    intro st hst
    rcases hrep.caches.pool st hst with ⟨h1, h2, h3⟩ | ⟨tag, h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨h1, h2, h3⟩
    · refine .inr ⟨tag, h1, h2, h3, h4, h5, fun reader ctx hel hgen0 => ?_⟩
      cases hel with
      | captured => exact h6 s.env s.context .captured hgen0
      | queued hj => exact h6 s.env _ (.queued hj) hgen0
  have hinc : ∀ a b, mv'.includes a b = s.views.includes a b := by
    intro a b
    unfold parse.views.ModuleViews.includes
    simp only [hclo]
  have hspell : ∀ text, parse.views.Input.spelling s' text = parse.views.Input.spelling s text := by
    intro text
    unfold parse.views.Input.spelling parse.views.Input.visible_constant parse.views.ModuleViews.visible
    simp only [s', hcur, hloc, hown, hinc]
  have hcached : CachedContextOK s' := by
    obtain ⟨h1, h2, h3, h4⟩ := hrep.caches.cached
    refine ⟨h1, h2, h3, fun text ht o ho => h4 text ht o (by rwa [hspell text] at ho)⟩
  have hdeclEq : Layered.Check.Declared s' = Layered.Check.Declared s := by
    funext u
    simp only [Layered.Check.Declared, parse.views.Input.get_dependency,
      parse.views.Input.check_dependency_visibility, parse.views.ModuleViews.visible,
      s', hcur, hown, hinc]
  have hentry : EntryPhys s' := by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hrep.caches.entry
    refine ⟨⟨h1, h2, ?_⟩, h4⟩
    simpa only [Layered.Check.DepClosed, s', hdeclEq] using h3
  have hcaches : RepCaches s' ⟨rows, marks'⟩ :=
    { cached := hcached
      packageHolder := hrep.caches.packageHolder
      baseHolder := hrep.caches.baseHolder
      pool := hpool
      poolPhys := hrep.caches.poolPhys
      entry := hentry
      literals := ⟨hrep.caches.literals.cached, hrep.caches.literals.memo⟩
      stringPackageSafe :=
        ⟨fun hsp0 nm hnm => by
          obtain ⟨text, h, d, hst, hcell, hsp1, hdecl, huns, hpart0, hdn⟩ := hrep.caches.stringPackageSafe.1 hsp0 nm hnm
          exact ⟨text, h, d, hst, hcell, (hspell text).trans hsp1, hdecl, huns, hpart0, hdn.mono hExtF⟩,
         fun e x hdm htc => hrep.caches.stringPackageSafe.2 e x hdm htc⟩
      natLitVisible := hrep.caches.natLitVisible.of_transport (ArenaExtends.refl _) (fun _ h => h)
        (fun _ _ _ hc => hc) (fun _ d hd => ⟨d, hd⟩)
        (fun x _ _ hv => by
          unfold parse.views.ModuleViews.visible at hv ⊢
          simp only [s', hcur, hown, hinc]
          exact hv)
      declsClosed := hrep.caches.declsClosed
      fingerprints := hfp
      constant := hrep.caches.constant }
  have hjobs : RepJobs s' k.toK ⟨rows, marks'⟩ :=
    { jobs := fun job hj =>
        let j := hrep.jobs.jobs job hj
        ⟨j.row, j.safe, j.params, j.dead, j.known, j.env, j.closed⟩
      gens := hrep.jobs.gens
      gensCached := hrep.jobs.gensCached
      model := {
        lenEq := hrep.jobs.model.lenEq
        entries := fun j hj => by
          obtain ⟨e, he, hchk, ⟨r, her, hgr, hden⟩, hbody, hment, hres, hsp⟩ := hrep.jobs.model.entries j hj
          refine ⟨e, he, hchk, ⟨r, her, hgr, hden.mono hExtF⟩, ?_, hment, hres, hsp⟩
          · cases hd : e.decl with
            | «axiom» sig u => rw [hd] at hbody; cases u <;> exact hbody
            | definition sig v hs sf =>
              rw [hd] at hbody
              cases sf
              · obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, h2.mono hExtF, h3⟩
              · exact hbody
              · exact hbody
            | «theorem» sig v =>
              rw [hd] at hbody; obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, h2.mono hExtF, h3⟩
            | «opaque» sig v u =>
              rw [hd] at hbody
              cases u
              · obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, h2.mono hExtF, h3⟩
              · exact hbody
            | quotient sig qk => rw [hd] at hbody; exact hbody
            | «inductive» np types => rw [hd] at hbody; exact hbody
            | mutualDefs defs sf => rw [hd] at hbody; exact hbody } }
  exact ⟨hrep.notFailed, hpacked, hrep.partialShape, hrep.live, hviews, hmarks, hcaches, hjobs,
    DeclIdentityOK.of_arenasExtend hExtF hrep.identityOK, hrep.prefixSafeRowRefs⟩

/-! ### 4. Unconditional panic-decoder Twin-to-source transfer helpers -/

private theorem decode_panic_VecU32 :
    ∀ img i, (Leap.Host.Accessors.GetKind.VecU32).kind.record.decode img i = .fail .panic :=
  fun _ _ => rfl

private theorem mapContainsKey_unpacked_PairArcStrU32_L000_6
    {m : storage.Map (alloc.sync.Arc Str) U32} {key : Str} {q rest : Cursor pureSignature} {b : Bool}
    (hflat : m.flat = none)
    (h : (Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m key).eval
      (Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m key).entry q =
      .ok (b, rest)) :
    storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
      (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = .ok b := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at h
  unfold storage.Map.contains_key
  obtain ⟨o, _, hg, h⟩ := body_bind_ok h
  rw [Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at hg
  obtain ⟨oloc, hloc, hg⟩ := body_bind_lift_ok hg
  have hgSrc : storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
      (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = .ok o := by
    unfold storage.Map.get
    rw [hloc, bind_ok]
    cases oloc with
    | some v => exact (body_lift_ok hg).1
    | none =>
      have hnone : core.option.Option.is_none m.flat = true := by simp [hflat, core.option.Option.is_none]
      replace hg := (body_dite_pos hnone).symm.trans hg
      simp only [hnone, ↓reduceIte]
      exact (body_lift_ok hg).1
  rw [hgSrc, bind_ok]
  exact (body_lift_ok h).1

/-- On a poisoned input (`transaction_failed = true`), `name_native_module` refuses at
`transaction_ready` and leaves the input unchanged. -/
theorem name_native_module_failed_twin {s s' : parse.Input} {modIdx : U32} {modName : Str}
    {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfail : s.transaction_failed = true)
    (h : (Twin.Body.Kernel.parse.views.Input.name_native_module s modIdx modName).eval
      (Twin.Body.Kernel.parse.views.Input.name_native_module s modIdx modName).entry q =
      .ok ((r, s'), rest)) :
    (∃ e, r = .Err e) ∧ s' = s := by
  rw [Twin.Body.Kernel.parse.views.Input.name_native_module.eq_body] at h
  obtain ⟨rReady, hReady, h⟩ := body_bind_lift_ok h
  unfold parse.transaction.Input.transaction_ready at hReady
  simp only [hfail, ↓reduceIte] at hReady
  obtain ⟨e, _, hReady⟩ := bind_eq_ok hReady
  have hrReady : rReady = .Err e := (Result.ok_injective hReady).symm
  subst hrReady
  obtain ⟨hr, hs⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok h).1)
  exact ⟨⟨e, hr.symm⟩, hs.symm⟩

section Registration
open NameNativeModuleProof

/-- Visibility registration can only update the three registry fields, even when the
lookup uses a mapped page. A failed transaction refuses before reading the registry. -/
theorem register_unexposed_defs_twin_sim
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {idx : U32} {names : Slice U32} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (inv : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (run : (Twin.Body.Kernel.parse.views.Input.register_unexposed_defs s idx names).eval
      (Twin.Body.Kernel.parse.views.Input.register_unexposed_defs s idx names).entry q =
        .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧
      (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) := by
  rw [Twin.Body.Kernel.parse.views.Input.register_unexposed_defs.eq_body] at run
  obtain ⟨ready, guardRun, run⟩ := body_bind_lift_ok run
  cases ready with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2
    exact ⟨ArenasExtend.refl _, ArenasExtend.refl _, inv⟩
  | Ok _ =>
    split at inv
    · unfold parse.transaction.Input.transaction_ready at guardRun
      simp only [inv.failed.1, ↓reduceIte] at guardRun
      obtain ⟨_, _, guardRun⟩ := bind_eq_ok guardRun
      cases Result.ok_injective guardRun
    next healthy =>
      rw [ite_eq_right healthy]
      suffices frame : s' = registered s s'.views by
        rw [frame]
        exact ⟨arenas_extend_of_views, arenas_extend_of_views_rev,
          registered_rep inv _⟩
      by_cases active : core.option.Option.is_some s.views.current = true
      · have result := (body_lift_ok ((body_dite_pos active).symm.trans run)).1
        unwind result
        cases (Prod.mk.inj (Result.ok_injective result)).2
        rfl
      replace run := (body_dite_neg active).symm.trans run
      obtain ⟨empty, _, run⟩ := body_bind_lift_ok run
      by_cases drained : empty = true
      case neg =>
        have result := (body_lift_ok ((body_dite_neg drained).symm.trans run)).1
        obtain ⟨_, _, result⟩ := bind_eq_ok result
        cases (Prod.mk.inj (Result.ok_injective result)).2
        rfl
      replace run := (body_dite_pos drained).symm.trans run
      obtain ⟨noneGiven, _, run⟩ := body_bind_lift_ok run
      by_cases noNames : noneGiven = true
      · have result := (body_lift_ok ((body_dite_pos noNames).symm.trans run)).1
        cases (Prod.mk.inj (Result.ok_injective result)).2
        rfl
      replace run := (body_dite_neg noNames).symm.trans run
      obtain ⟨resolved, _, _, run⟩ := body_bind_ok run
      cases resolved with
      | Err _ =>
        cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2
        rfl
      | Ok entry =>
        obtain ⟨tag, rows, maxName⟩ := entry
        have result := (body_lift_ok run).1
        obtain ⟨⟨_, _⟩, _, result⟩ := bind_eq_ok result
        iterate 2 obtain ⟨_, _, result⟩ := bind_eq_ok result
        obtain ⟨⟨_, _, _⟩, _, result⟩ := bind_eq_ok result
        cases (Prod.mk.inj (Result.ok_injective result)).2
        rfl

end Registration

private theorem native_module_name_twin_src {own : Option InputId}
    {s : parse.Input} {modIdx : U32} {q rest : Cursor pureSignature} {o : Option Str}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.Input.native_module_name s modIdx).eval
      (Twin.Body.Kernel.parse.views.Input.native_module_name s modIdx).entry q = .ok (o, rest)) :
    parse.views.Input.native_module_name s modIdx = .ok o := by
  rw [Twin.Body.Kernel.parse.views.Input.native_module_name.eq_body] at h
  unfold parse.views.Input.native_module_name
  obtain ⟨a, _, hg, h⟩ := body_bind_ok h
  rw [Leap.Host.Accessors.mapGet_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr hq hg, bind_ok]
  exact (body_lift_ok h).1

theorem resolve_imports_twin_src {own : Option InputId}
    {rawMod : parse.artifact.Module} {s : parse.Input} {q rest : Cursor pureSignature}
    {r : core.result.Result parse.artifact.ResolvedImports (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.artifact.Module.resolve_imports rawMod s).eval
      (Twin.Body.Kernel.parse.artifact.Module.resolve_imports rawMod s).entry q = .ok (r, rest)) :
    parse.artifact.Module.resolve_imports rawMod s = .ok r := by
  rw [Twin.Body.Kernel.parse.artifact.Module.resolve_imports.eq_body] at h
  unfold parse.artifact.Module.resolve_imports
  exact Leap.Host.Transfer.parse.artifact.ResolvedImports.new_src hq h

theorem artifact_commit_imports_twin_src {own : Option InputId}
    {s : parse.Input} {rawMod : parse.artifact.Module} {q rest : Cursor pureSignature}
    {r : core.result.Result parse.artifact.ResolvedImports (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.artifact.Input.artifact_commit_imports s rawMod).eval
      (Twin.Body.Kernel.parse.artifact.Input.artifact_commit_imports s rawMod).entry q = .ok (r, rest)) :
    parse.artifact.Input.artifact_commit_imports s rawMod = .ok r := by
  rw [Twin.Body.Kernel.parse.artifact.Input.artifact_commit_imports.eq_body] at h
  unfold parse.artifact.Input.artifact_commit_imports
  obtain ⟨b, mid, hcm, h⟩ := body_bind_ok h
  rw [Leap.Host.Transfer.parse.views.Input.current_module_is_src hq hcm, bind_ok]
  obtain ⟨_, hpre1⟩ := body_prefix _ _ hcm
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    obtain ⟨o, mid2, hnm, h⟩ := body_bind_ok h
    rw [native_module_name_twin_src hq1 hnm, bind_ok]
    obtain ⟨_, hpre2⟩ := body_prefix _ _ hnm
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
    rw [hb1, bind_ok]
    by_cases hne : b1 = true
    · replace h := (body_dite_pos hne).symm.trans h
      simp only [hne, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hne).symm.trans h
      simp only [hne]
      obtain ⟨r1, _, hres, h⟩ := body_bind_ok h
      rw [resolve_imports_twin_src hq2 hres, bind_ok]
      exact (body_lift_ok h).1
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb]
    exact (body_lift_ok h).1

/-! ### 5. Exact Rollback and Packed Rollback Twin-to-Source -/

private theorem exclusive_source {α : Type} (a : alloc.sync.Arc α) :
    verified_exclusive.arc_exclusive_mut a = .ok (a, id) := by
  unfold verified_exclusive.arc_exclusive_mut
  rw [alloc.sync.Arc.get_mut.eq_source]
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0,
    core.option.Option.unwrapMut0T0, bind_ok]
  rfl

private theorem cursor_after {o : Option InputId} {α : Type} {q rest : Cursor pureSignature}
    {b : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : b.eval b.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureSessionProgram.closures o) rest := by
  obtain ⟨_, rfl⟩ := body_prefix _ _ run
  exact allReplies_suffix legal

private theorem append_to_empty {A : Type} {α : Type} {dst tail : alloc.vec.Vec α}
    (empty : dst.val = []) : alloc.vec.Vec.append A dst tail = .ok (tail, dst) := by
  unfold alloc.vec.Vec.append
  have fits : dst.val.length + tail.val.length ≤ Usize.max := by simp [empty]
  rw [dite_eq_left fits]
  congr 1
  apply Prod.ext
  · apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.from_val, empty, List.nil_append]
  · apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.new] using empty.symm

private def appendBaseValues {α : Type} (values tail : alloc.vec.Vec α) (len : Usize)
    (back : alloc.vec.Vec α → alloc.vec.Vec α × Option (storage.Flat α)) :
    Result (storage.Base α × alloc.vec.Vec α) :=
  Std.bind (alloc.vec.Vec.append alloc.alloc.Global values tail) fun result =>
    let p := back result.1
    Result.ok (⟨p.1, len, p.2⟩, result.2)

private noncomputable def appendBaseBody (k : PureVecKind) (values tail : alloc.vec.Vec k.Elem)
    (len : Usize)
    (back : alloc.vec.Vec k.Elem → alloc.vec.Vec k.Elem × Option (storage.Flat k.Elem)) :
    Body pureSignature (storage.Base k.Elem × alloc.vec.Vec k.Elem) :=
  if _ : values.val.isEmpty = true then
    (Body.read (σ := pureSignature) (PureSite.vecCapacity k) tail).bind fun tailCap =>
      (Body.read (σ := pureSignature) (PureSite.vecCapacity k) values).bind fun valuesCap =>
        Body.lift (if (show Usize from tailCap) ≥ (show Usize from valuesCap) then
          let p := back tail
          Result.ok (⟨p.1, len, p.2⟩, values)
        else appendBaseValues values tail len back)
  else
    Body.lift (appendBaseValues values tail len back)

private theorem appendBaseBody_result {k : PureVecKind} {values tail : alloc.vec.Vec k.Elem}
    {len : Usize}
    {back : alloc.vec.Vec k.Elem → alloc.vec.Vec k.Elem × Option (storage.Flat k.Elem)}
    {q rest : Cursor pureSignature} {out : storage.Base k.Elem × alloc.vec.Vec k.Elem}
    (run : (appendBaseBody k values tail len back).eval
      (appendBaseBody k values tail len back).entry q = .ok (out, rest)) :
    appendBaseValues values tail len back = .ok out := by
  unfold appendBaseBody at run
  by_cases empty : values.val.isEmpty = true
  · replace run := (body_dite_pos empty).symm.trans run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨eq, _⟩ := body_lift_ok run
    have vals : values.val = [] := List.isEmpty_iff.mp empty
    have hEq : appendBaseValues values tail len back =
        Result.ok (⟨(back tail).1, len, (back tail).2⟩, values) := by
      unfold appendBaseValues
      rw [append_to_empty vals, bind_ok]
    simpa only [hEq, ite_self] using eq
  · exact (body_lift_ok ((body_dite_neg empty).symm.trans run)).1

private theorem base_append_normal {α : Type} (base : storage.Base α) (tail : alloc.vec.Vec α) :
    storage.Base.append base tail =
      match base.flat with
      | none =>
        appendBaseValues base.values tail (base.len.wrapping_add tail.len) (fun v => (v, none))
      | some flat1 =>
        appendBaseValues flat1.tail tail (base.len.wrapping_add tail.len)
          (fun v => (base.values, some { flat1 with tail := v })) := by
  unfold storage.Base.append
  cases hf : base.flat with
  | none =>
    simp only [bind_ok, lift, alloc.vec.Vec.is_empty, Aeneas.Std.uncurry_apply_pair]
    by_cases empty : base.values.val.isEmpty = true
    · rw [ite_eq_left empty]
      have vals : base.values.val = [] := List.isEmpty_iff.mp empty
      rw [appendBaseValues, append_to_empty vals, bind_ok]
      rw [alloc.vec.Vec.capacity.eq_source]
      simp [alloc.vec.Vec.capacity.source, core.mem.swap, bind_ok]
    · rw [ite_eq_right empty]
      rfl
  | some flat1 =>
    simp only [bind_ok, lift, alloc.vec.Vec.is_empty, Aeneas.Std.uncurry_apply_pair]
    by_cases empty : flat1.tail.val.isEmpty = true
    · rw [ite_eq_left empty]
      have vals : flat1.tail.val = [] := List.isEmpty_iff.mp empty
      rw [appendBaseValues, append_to_empty vals, bind_ok]
      rw [alloc.vec.Vec.capacity.eq_source]
      simp [alloc.vec.Vec.capacity.source, core.mem.swap, bind_ok]
    · rw [ite_eq_right empty]
      rfl

set_option hygiene false in
local macro "replay_base_append_packed" kind:term " using " equation:ident : tactic => `(tactic| (
  dsimp only at run
  rw [$equation:ident] at run
  obtain ⟨len, hlen, run⟩ := body_bind_lift_ok run
  have hlen : base.len.wrapping_add tail.len = len := Result.ok_injective hlen
  subst len
  obtain ⟨dst, hdst, run⟩ := body_bind_lift_ok run
  rw [base_append_normal base tail]
  cases hf : base.flat with
  | none =>
    rw [hf] at hdst
    cases Result.ok_injective hdst
    obtain ⟨empty, hempty, run⟩ := body_bind_lift_ok run
    have he : base.values.val.isEmpty = empty := Result.ok_injective hempty
    subst empty
    exact appendBaseBody_result (k := $kind) (q := q) run
  | some flat1 =>
    rw [hf] at hdst
    cases Result.ok_injective hdst
    obtain ⟨empty, hempty, run⟩ := body_bind_lift_ok run
    have he : flat1.tail.val.isEmpty = empty := Result.ok_injective hempty
    subst empty
    exact appendBaseBody_result (k := $kind) (q := q) run))

set_option hygiene false in
local macro "replay_arena_freeze_packed" kind:term " with " appendSource:ident " using " equation:ident : tactic =>
  `(tactic| (
    dsimp only at run
    rw [$equation:ident] at run
    obtain ⟨empty, hEmpty, run⟩ := body_bind_lift_ok run
    unfold verified_arena.Arena.freeze
    rw [hEmpty, bind_ok]
    by_cases h : empty = true
    · rw [ite_eq_left h]
      exact (body_lift_ok ((body_dite_pos h).symm.trans run)).1
    rw [ite_eq_right h]
    replace run := (body_dite_neg h).symm.trans run
    by_cases privateBase : a.private = true
    · rw [ite_eq_left privateBase]
      exact (body_lift_ok ((body_dite_pos privateBase).symm.trans run)).1
    rw [ite_eq_right privateBase]
    replace run := (body_dite_neg privateBase).symm.trans run
    by_cases leased : a.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨view, _, borrow, run⟩ := body_bind_ok run
    have borrowed := Leap.Host.Accessors.arc_exclusive_mut_transfer $kind legal borrow
    have hview := Result.ok_injective (borrowed.symm.trans (exclusive_source a.base))
    subst view
    obtain ⟨append, _, happend, run⟩ := body_bind_ok run
    have eq := $appendSource:ident happend
    dsimp only at eq
    rw [exclusive_source a.base, bind_ok]
    change ((storage.Base.append a.base a.tail) >>= _) = .ok out
    rw [eq, bind_tc_ok]
    exact (body_lift_ok run).1))

set_option hygiene false in
local macro "replay_arena_truncate_packed" kind:term " using " equation:ident : tactic => `(tactic| (
  dsimp only at run
  rw [$equation:ident] at run
  unfold verified_arena.Arena.truncate
  obtain ⟨_, base, run⟩ := body_bind_lift_ok run
  obtain ⟨length, len, run⟩ := body_bind_lift_ok run
  simp only [base, len, bind_ok]
  by_cases tailOnly : n ≥ length
  · rw [ite_eq_left tailOnly]
    simpa only [base, len, bind_ok] using (body_lift_ok ((body_dite_pos tailOnly).symm.trans run)).1
  rw [ite_eq_right tailOnly]
  replace run := (body_dite_neg tailOnly).symm.trans run
  by_cases isPrivate : s.private = true
  · rw [ite_eq_left isPrivate]
    exact (body_lift_ok ((body_dite_pos isPrivate).symm.trans run)).1
  rw [ite_eq_right isPrivate]
  replace run := (body_dite_neg isPrivate).symm.trans run
  obtain ⟨empty, test, run⟩ := body_bind_lift_ok run
  rw [test, bind_ok]
  by_cases isEmpty : empty = true
  · rw [ite_eq_left isEmpty]
    replace run := (body_dite_pos isEmpty).symm.trans run
    by_cases leased : s.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨_, _, borrow, run⟩ := body_bind_ok run
    rw [Leap.Host.Accessors.arc_exclusive_mut_transfer $kind legal borrow, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right isEmpty]
    exact (body_lift_ok ((body_dite_neg isEmpty).symm.trans run)).1))

private theorem base_append_level_src {base : storage.Base level_ast.Univ}
    {tail : alloc.vec.Vec level_ast.Univ} {q rest : Cursor pureSignature}
    {out : storage.Base level_ast.Univ × alloc.vec.Vec level_ast.Univ}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i2962644282.LeapRefinement.Host.Twin.Bodies.L000_11 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append_packed .level using Twin.Body.Kernel.storage.Base.append.i2962644282.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body

private theorem arena_freeze_level_src {o : Option InputId} {a : verified_arena.Arena level_ast.Univ}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena level_ast.Univ}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Twin.Bodies.L000_11 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze_packed .levelBase with base_append_level_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body

private theorem universes_freeze_packed_src {o : Option InputId} {q rest : Cursor pureSignature}
    {u out : term.Universes}
    (mapFlatOK : ∀ fm, u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.term.Universes.freeze u
      b.eval b.entry q = .ok (out, rest)) :
    term.Universes.freeze u = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Universes.freeze.eq_body] at run
  unfold term.Universes.freeze
  obtain ⟨frozen, _, arena, run⟩ := body_bind_ok run
  rw [arena_freeze_level_src legal arena, bind_ok]
  have legal := cursor_after legal arena
  rcases frozen with ⟨ready, levelsOut⟩
  obtain ⟨_, readyRun, run⟩ := body_bind_lift_ok run
  change (massert (ready = true) >>= _) = .ok out
  rw [readyRun, bind_tc_ok]
  obtain ⟨mapOut, _, interner, run⟩ := body_bind_ok run
  rw [Leap.Host.Transfer.verified_interner.Interner.freeze.i1455831908_src mapFlatOK legal interner, bind_ok]
  exact (body_lift_ok run).1

private theorem base_append_name_src {base : storage.Base (alloc.sync.Arc Str)}
    {tail : alloc.vec.Vec (alloc.sync.Arc Str)} {q rest : Cursor pureSignature}
    {out : storage.Base (alloc.sync.Arc Str) × alloc.vec.Vec (alloc.sync.Arc Str)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_0 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append_packed .name using Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem arena_freeze_name_src {o : Option InputId} {a : verified_arena.Arena (alloc.sync.Arc Str)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (alloc.sync.Arc Str)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_0 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze_packed .nameBase with base_append_name_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem base_append_name_key_src {base : storage.Base env.NameKey}
    {tail : alloc.vec.Vec env.NameKey} {q rest : Cursor pureSignature}
    {out : storage.Base env.NameKey × alloc.vec.Vec env.NameKey}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_0 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append_packed .nameKey using Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem arena_freeze_name_key_src {o : Option InputId} {a : verified_arena.Arena env.NameKey}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena env.NameKey}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_0 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze_packed .nameKeyBase with base_append_name_key_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem truncate_rollback_names_src {s : verified_arena.Arena (alloc.sync.Arc Str)}
    {out : Bool × verified_arena.Arena (alloc.sync.Arc Str)} {n : Usize} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.truncate.i3862369679.LeapRefinement.Host.Twin.Bodies.L000_1 s n
      b.eval b.entry q = .ok (out, rest)) :
    s.truncate n = .ok out := by
  replay_arena_truncate_packed .nameBase using Twin.Body.Kernel.verified_arena.Arena.truncate.i3862369679.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem truncate_rollback_keys_src {s : verified_arena.Arena env.NameKey}
    {out : Bool × verified_arena.Arena env.NameKey} {n : Usize} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.truncate.i433173454.LeapRefinement.Host.Twin.Bodies.L000_1 s n
      b.eval b.entry q = .ok (out, rest)) :
    s.truncate n = .ok out := by
  replay_arena_truncate_packed .nameKeyBase using Twin.Body.Kernel.verified_arena.Arena.truncate.i433173454.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem terms_freeze_packed_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {rows : U32 → Option env.Decl} {out : term.Terms}
    (hp : RepPacked s rows)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.term.Terms.freeze s.t
      b.eval b.entry q = .ok (out, rest)) :
    term.Terms.freeze s.t = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Terms.freeze.eq_body] at run
  unfold term.Terms.freeze
  obtain ⟨frozen, _, froz, run⟩ := body_bind_ok run
  rw [scope_freeze_src hp.packedNodesBase legal froz, bind_ok]
  have legal := cursor_after legal froz
  rcases frozen with ⟨ready, scope⟩
  obtain ⟨_, readyRun, run⟩ := body_bind_lift_ok run
  change (massert (ready = true) >>= _) = .ok out
  rw [readyRun, bind_tc_ok]
  obtain ⟨universes, _, h, run⟩ := body_bind_ok run
  have hlm : ∀ fm, s.t.u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hfm => (hp.levelMapFlat.flatOK fm hfm).1
  rw [universes_freeze_packed_src hlm legal h, bind_ok]
  exact (body_lift_ok run).1

private theorem environment_rollback_packed_src {o : Option InputId} {ev out : env.Environment}
    {q rest : Cursor pureSignature} {n : Usize}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.env.Environment.rollback_transaction ev n
      b.eval b.entry q = .ok (out, rest)) :
    env.Environment.rollback_transaction ev n = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.env.Environment.rollback_transaction.eq_body] at run
  obtain ⟨_, held, run⟩ := body_bind_lift_ok run
  obtain ⟨_, exclusiveDecls, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨label, seed⟩, newDeclLabel, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨declTable, putDecls⟩, _, declBorrow, run⟩ := body_bind_ok run
  have declsBorrowed := Leap.Host.Accessors.arc_exclusive_mut_transfer .declMap legal declBorrow
  have legal := cursor_after legal declBorrow
  obtain ⟨_, declsRolled, run⟩ := body_bind_lift_ok run
  obtain ⟨_, namesHeld, run⟩ := body_bind_lift_ok run
  obtain ⟨_, exclusiveNames, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨nameLabel, nextSeed⟩, newNameLabel, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨nameTable, putNames⟩, _, namesBorrow, run⟩ := body_bind_ok run
  have namesBorrowed := Leap.Host.Accessors.arc_exclusive_mut_transfer .nameMap legal namesBorrow
  have legal := cursor_after legal namesBorrow
  obtain ⟨_, namesRolled, run⟩ := body_bind_lift_ok run
  obtain ⟨_, internRolled, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨namesReady, namesFrozen⟩, _, freezeNames, run⟩ := body_bind_ok run
  have namesFroze := arena_freeze_name_src legal freezeNames
  have legal := cursor_after legal freezeNames
  obtain ⟨_, namesFrozenOK, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨keysReady, keysFrozen⟩, _, freezeKeys, run⟩ := body_bind_ok run
  have keysFroze := arena_freeze_name_key_src legal freezeKeys
  have legal := cursor_after legal freezeKeys
  obtain ⟨_, keysFrozenOK, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨canCut, cutNames⟩, _, namesCut, run⟩ := body_bind_ok run
  have namesCutSource := truncate_rollback_names_src legal namesCut
  have legal := cursor_after legal namesCut
  obtain ⟨_, namesCutOK, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨keysCut, cutKeys⟩, _, keysCutRun, run⟩ := body_bind_ok run
  have keysCutSource := truncate_rollback_keys_src legal keysCutRun
  unfold env.Environment.rollback_transaction
  simp only [Aeneas.Std.uncurry_apply_pair, held, exclusiveDecls, newDeclLabel, declsBorrowed,
    declsRolled, namesHeld, exclusiveNames, newNameLabel, namesBorrowed, namesRolled, internRolled,
    namesFroze, namesFrozenOK, keysFroze, keysFrozenOK, namesCutSource, namesCutOK, keysCutSource, bind_ok]
  exact (body_lift_ok run).1

private theorem rollback_idle_views_src {q rest : Cursor pureSignature}
    {views out : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} (idle : mark.current = none)
    (run : let b := Twin.Body.Kernel.parse.views.ModuleViews.rollback views t ev mark
      b.eval b.entry q = .ok (out, rest)) :
    parse.views.ModuleViews.rollback views t ev mark = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.views.ModuleViews.rollback.eq_body] at run
  unfold parse.views.ModuleViews.rollback
  iterate 12
    obtain ⟨_, ran, run⟩ := body_bind_lift_ok run
    rw [ran, bind_ok]
  obtain ⟨⟨owners, natives, undo⟩, journal, run⟩ := body_bind_lift_ok run
  simp only [journal, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨⟨imports, partials, visibility⟩, lists, run⟩ := body_bind_lift_ok run
  simp only [lists, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨cleared, clear, run⟩ := body_bind_lift_ok run
  have current : cleared.current = none := by
    unfold parse.views.ModuleViews.clear_view at clear
    unwind clear
    all_goals cases Result.ok_injective clear; exact idle
  rw [clear, bind_ok]
  have noView : ¬ core.option.Option.is_some cleared.current = true := by
    simp [current, core.option.Option.is_some]
  rw [ite_eq_right noView]
  exact (body_lift_ok ((body_dite_neg noView).symm.trans run)).1

/-- Helper: `storage.Map.Insts.CoreDefaultDefault.default` has `flat = none`. -/
private theorem map_default_flat_none {K V : Type} {m : storage.Map K V}
    (hm : storage.Map.Insts.CoreDefaultDefault.default K V = .ok m) : m.flat = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at hm
  obtain ⟨_, _, hm⟩ := bind_eq_ok hm
  obtain ⟨_, _, hm⟩ := bind_eq_ok hm
  cases Result.ok_injective hm; rfl

private theorem clear_view_closures_local {mv cl : parse.views.ModuleViews}
    (hcl : parse.views.ModuleViews.clear_view mv = .ok cl) :
    cl.current = mv.current ∧ cl.closures = mv.closures ∧ cl.names = mv.names ∧
      cl.repeated = mv.repeated ∧ cl.«local».flat = none := by
  unfold parse.views.ModuleViews.clear_view at hcl
  obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
  split at hcl
  · obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
    obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
    obtain ⟨mLoc, hmLoc, hcl⟩ := bind_eq_ok hcl
    obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
    cases Result.ok_injective hcl; exact ⟨rfl, rfl, rfl, rfl, map_default_flat_none hmLoc⟩
  · obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
    split at hcl
    · obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
      obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
      obtain ⟨mLoc, hmLoc, hcl⟩ := bind_eq_ok hcl
      obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
      cases Result.ok_injective hcl; exact ⟨rfl, rfl, rfl, rfl, map_default_flat_none hmLoc⟩
    · obtain ⟨mLoc, hmLoc, hcl⟩ := bind_eq_ok hcl
      obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
      cases Result.ok_injective hcl; exact ⟨rfl, rfl, rfl, rfl, map_default_flat_none hmLoc⟩

private theorem views_rollback_idle_closures_local
    {views out : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {saved : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (idle : mark.current = none)
    (hext : BaseExtends saved.closures views.closures)
    (hlen : mark.closures = saved.closures.len)
    (hcall : parse.views.ModuleViews.rollback views t ev mark = .ok out) :
    out.closures = saved.closures ∧ out.«local».flat = none := by
  unfold parse.views.ModuleViews.rollback at hcall
  iterate 6 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨c', hc', hcall⟩ := bind_eq_ok hcall
  have hcEq : c' = saved.closures := base_truncate_restore hext (hlen ▸ hc')
  subst hcEq
  iterate 5 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  iterate 2 obtain ⟨⟨_, _, _⟩, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨cl, hcl, hcall⟩ := bind_eq_ok hcall
  have hclInfo := clear_view_closures_local hcl
  have hno : ¬ core.option.Option.is_some cl.current = true := by
    simp [hclInfo.1, idle, core.option.Option.is_some]
  rw [ite_eq_right hno] at hcall
  cases Result.ok_injective hcall
  exact ⟨hclInfo.2.1, hclInfo.2.2.2.2⟩

private theorem terms_freeze_packed_src_raw {o : Option InputId} {q rest : Cursor pureSignature}
    {t out : term.Terms}
    (hPacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord t.scope.packed.base)
    (hLevelMap : ∀ fm, t.u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.term.Terms.freeze t
      b.eval b.entry q = .ok (out, rest)) :
    term.Terms.freeze t = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Terms.freeze.eq_body] at run
  unfold term.Terms.freeze
  obtain ⟨frozen, _, froz, run⟩ := body_bind_ok run
  rw [scope_freeze_src hPacked legal froz, bind_ok]
  have legal := cursor_after legal froz
  rcases frozen with ⟨ready, scope⟩
  obtain ⟨_, readyRun, run⟩ := body_bind_lift_ok run
  change (massert (ready = true) >>= _) = .ok out
  rw [readyRun, bind_tc_ok]
  obtain ⟨universes, _, h, run⟩ := body_bind_ok run
  rw [universes_freeze_packed_src hLevelMap legal h, bind_ok]
  exact (body_lift_ok run).1

private theorem rollback_body_packed_src_raw {o : Option InputId} {used rest : Cursor pureSignature}
    {s s' : parse.Input} {m : SavedMark} {srest : List SavedMark}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hPacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base)
    (hTerms : TermsPhysOK s.t) (hTermNames : TermNamesIn s.t s.env.names)
    (hLevelMap : ∀ fm, s.t.u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hNamesWF : ArenaWF s.env.names) (hKeysWF : ArenaWF s.env.name_keys)
    (hDeclsFlat : ∀ fm, s.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hNameMapFlat : ∀ fm, s.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hJournal : EnvJournaled s.env (srest.reverse.map (·.e0) ++ [m.e0]))
    (hmk0 : MarkOKM srest.length m)
    (hCloExt : BaseExtends m.inpC.views.closures s.views.closures)
    (hCloOK : FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record m.inpC.views.closures)
    (hidle : m.cp.views.current = none)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) (used ++ rest))
    (hrun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp) used rest (r, s')) :
    parse.transaction.Input.rollback s m.cp = .ok (r, s') := by
  change (Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp).eval
    (Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.rollback.eq_body] at hrun
  unfold parse.transaction.Input.rollback
  obtain ⟨ro, howns, hrun⟩ := body_bind_lift_ok hrun
  rw [howns, bind_ok]
  cases ro with
  | Err e => exact (body_lift_ok hrun).1
  | Ok u =>
    cases u
    obtain ⟨jobs, jobsClear, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨cleared, cachesClear, hrun⟩ := body_bind_lift_ok hrun
    have clearedShape : cleared = { s with
        jobs := jobs, stores := cleared.stores, package_verdicts := cleared.package_verdicts } := by
      unfold parse.transaction.Input.clear_checking_stores at cachesClear
      obtain ⟨_, _, out⟩ := bind_eq_ok cachesClear
      obtain ⟨_, _, out⟩ := bind_eq_ok out
      cases Result.ok_injective out; rfl
    have termsEq : cleared.t = s.t := by rw [clearedShape]
    obtain ⟨frozen, _, freeze, hrun⟩ := body_bind_ok hrun
    have frozenRun := freeze
    rw [termsEq] at frozenRun
    have frozenSource : term.Terms.freeze s.t = .ok frozen :=
      terms_freeze_packed_src_raw hPacked hLevelMap hq frozenRun
    have frozenPhysical := (terms_freeze_phys_frame hTerms hTermNames frozenSource).1
    have frozenMapFlat : frozen.u.map.base.flat = s.t.u.map.base.flat :=
      Layered.Session.terms_freeze_map_flat frozenSource
    have frozenLevelsOK : ∀ fm, frozen.u.map.base.flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      fun fm hfm => hLevelMap fm (frozenMapFlat ▸ hfm)
    have legal := cursor_after hq freeze
    obtain ⟨rewound, _, rewind, hrun⟩ := body_bind_ok hrun
    have rewindSource := Leap.Host.Transfer.term.Terms.rewind_src
      frozenPhysical.store.terms.store
      frozenLevelsOK legal rewind
    have legal := cursor_after legal rewind
    obtain ⟨scratch, forgotten, hrun⟩ := body_bind_lift_ok hrun
    have scratchShape :
        scratch = { cleared with t := rewound, fingerprints := scratch.fingerprints } := by
      unfold declaration.identical.Input.forget_fingerprints at forgotten
      obtain ⟨_, _, out⟩ := bind_eq_ok forgotten
      cases Result.ok_injective out; rfl
    have scratchEnv : scratch.env = s.env := by rw [scratchShape, clearedShape]
    obtain ⟨ev, _, rollEnv, hrun⟩ := body_bind_ok hrun
    have rollEnvSource : env.Environment.rollback_transaction { scratch.env with checking_cache := none } m.cp.names = .ok ev :=
      environment_rollback_packed_src legal rollEnv
    have legal := cursor_after legal rollEnv
    obtain ⟨names, nameIndex, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨levels, levelIndex, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨exprs, nodeIndex, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨⟨undo, undoTail⟩, undoRun, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨depStack, rollDeps, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨deps, trimDeps, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨paramsOk, exprParams, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨streamParamsOk, streamParams, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨streamDepsOk, streamDeps, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨masks, levelMasks, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨views, _, rollViews, hrun⟩ := body_bind_ok hrun
    have viewsSource := rollback_idle_views_src hidle rollViews
    have legal := cursor_after legal rollViews
    have hscratchViews : scratch.views = s.views := by rw [scratchShape, clearedShape]
    have hcloLen : m.cp.views.closures = m.inpC.views.closures.len := hmk0.viewsMark.1
    obtain ⟨hcloEq, hlocFlat⟩ :=
      views_rollback_idle_closures_local hidle (hscratchViews.symm ▸ hCloExt) hcloLen viewsSource
    have hcloOK' : FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record views.closures := by
      rw [hcloEq]; exact hCloOK
    have hjEnv0 : EnvJournaled { scratch.env with checking_cache := none }
        (srest.reverse.map (·.e0) ++ [m.e0]) := by
      rw [scratchEnv]
      exact ⟨hJournal.1, hJournal.2.1, hJournal.2.2.1, hJournal.2.2.2.1, hJournal.2.2.2.2.1,
        hJournal.2.2.2.2.2.1, by
          have hpw := hJournal.2.2.2.2.2.2
          rw [List.pairwise_append] at hpw ⊢
          exact ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb
            exact hpw.2.2 a ha s.env (by simp)⟩⟩
    have hst0 := hmk0.packed.keys.keys.tables
    have hnmLen0 : m.cp.names.val = (arenaVals m.e0.names).length := by
      rw [hmk0.names, ← hmk0.agrees.2.2.2.2.2.2.1, arenaVals_length hst0.1]
    have hnkLen0 : m.cp.names.val = (arenaVals m.e0.name_keys).length := by
      rw [hmk0.names, hst0.2.2.1, ← hmk0.agrees.2.2.2.2.2.2.2, arenaVals_length hst0.2.1]
    obtain ⟨_, hag0, _, _, _⟩ := env_rollback_journaled hjEnv0
      (by rw [scratchEnv]; exact hNamesWF) (by rw [scratchEnv]; exact hKeysWF)
      hnmLen0 hnkLen0 rollEnvSource
    have hdeclsFlat : ev.decls.flat = s.env.decls.flat :=
      hag0.2.1.trans (hJournal.2.1 m.e0 (by simp))
    have hnmFlat : ev.name_map.flat = s.env.name_map.flat :=
      hag0.2.2.2.1.trans (hJournal.2.2.2.1 m.e0 (by simp))
    have hfmN : ∀ mp, env.Environment.impl.name_map ev = .ok mp → ∀ fm, mp.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro mp hmp fm hfm
      unfold env.Environment.impl.name_map at hmp
      cases Result.ok_injective hmp
      exact hNameMapFlat fm (hnmFlat.symm.trans hfm)
    have hfmD : ∀ mp, env.Environment.impl.decls ev = .ok mp → ∀ fm, mp.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro mp hmp fm hfm
      unfold env.Environment.impl.decls at hmp
      cases Result.ok_injective hmp
      exact hDeclsFlat fm (hdeclsFlat.symm.trans hfm)
    obtain ⟨refreshed, _, refresh, hrun⟩ := body_bind_ok hrun
    have refreshedSource := Leap.Host.Transfer.parse.views.Input.refresh_context_src hfmN hfmD (fun _ _ => hcloOK') legal refresh
    have rollEnvSourcePlain : env.Environment.rollback_transaction scratch.env m.cp.names = .ok ev := by
      have hcc : env.Environment.rollback_transaction scratch.env m.cp.names =
          env.Environment.rollback_transaction { scratch.env with checking_cache := none } m.cp.names := by
        unfold env.Environment.rollback_transaction; rfl
      rw [hcc]; exact rollEnvSource
    have freezeCleared : term.Terms.freeze cleared.t = .ok frozen := by rw [termsEq]; exact frozenSource
    simp only [Aeneas.Std.uncurry_apply_pair, jobsClear, cachesClear, freezeCleared, rewindSource,
      forgotten, rollEnvSourcePlain, nameIndex, levelIndex, nodeIndex, undoRun, rollDeps, trimDeps,
      exprParams, streamParams, streamDeps, levelMasks, viewsSource, refreshedSource, bind_ok]
    exact (body_lift_ok hrun).1

theorem rollback_body_packed_src_after_one {o : Option InputId} {used rest : Cursor pureSignature}
    {s s1 s2 : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl} {ctr : Nat}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {r2 : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hm : RepMarksM s k ⟨rows, smIn :: smOut :: srest⟩ ctr)
    (hkm : k.marks = mIn :: mOut :: ms)
    (hIdleIn : smIn.cp.views.current = none)
    (hIdleOut : smOut.cp.views.current = none)
    (hrb1 : parse.transaction.Input.rollback s smIn.cp = .ok (.Ok (), s1))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) (used ++ rest))
    (hrun2 : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s1 smOut.cp) used rest (r2, s2)) :
    parse.transaction.Input.rollback s1 smOut.cp = .ok (r2, s2) := by
  obtain ⟨⟨tf, hfz, hrw⟩, henv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmv, _, _, _⟩ := rollback_fields hrb1
  have hmkIn := hm.mark 0 smIn rfl
  have hmkOut : MarkOKM srest.length smOut := by
    have := hm.mark 1 smOut rfl
    simpa [Nat.add_sub_cancel] using this
  have hpreIn : TermsPrefix smIn.inpC.t s.t := by
    have hch := hm.chain
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hch
    rw [List.pairwise_append] at hch
    exact hch.2.2 smIn.inpC.t (by simp) s.t (by simp)
  have old := hmkIn.packed.terms.phys
  obtain ⟨frozenTerms, _, frozenValues, frozenLevels, _⟩ :=
    terms_freeze_phys_frame hp.terms.phys hp.termNames hfz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, frozenBase, _, _, _, _, _⟩ :=
    terms_freeze_backing hfz
  have hbound : tf.scope.base_len.val ≤ termLen smIn.inpC.t.scope := by
    rw [frozenBase, hm.savedBaseLen smIn List.mem_cons_self]
    exact old.store.terms.freeBounds.baseLen
  obtain ⟨terms1, names1, _, _⟩ :=
    terms_rewind_phys_frame old hmkIn.packed.termNames frozenTerms
      (TermsPrefix.of_arenasEq hpreIn frozenValues frozenLevels) hbound hmkIn.terms hrw
  have hLevelMap1 : s1.t.u.map.base.flat = s.t.u.map.base.flat :=
    (Layered.Session.terms_rewind_map_flat hrw).trans
      (Layered.Session.terms_freeze_map_flat hfz)
  have hjIn : EnvJournaled s.env ((smOut :: srest).reverse.map (·.e0) ++ [smIn.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm.journaled
  have hstIn := hmkIn.packed.keys.keys.tables
  have hnmLenIn : smIn.cp.names.val = (arenaVals smIn.e0.names).length := by
    rw [hmkIn.names, ← hmkIn.agrees.2.2.2.2.2.2.1, arenaVals_length hstIn.1]
  have hnkLenIn : smIn.cp.names.val = (arenaVals smIn.e0.name_keys).length := by
    rw [hmkIn.names, hstIn.2.2.1, ← hmkIn.agrees.2.2.2.2.2.2.2, arenaVals_length hstIn.2.1]
  obtain ⟨hj1, hsnap1, hNamesWF1, hKeysWF1, _⟩ :=
    env_rollback_journaled hjIn hp.keys.keys.tables.1 hp.keys.keys.tables.2.1 hnmLenIn hnkLenIn henv
  have hjOut : EnvJournaled s1.env (srest.reverse.map (·.e0) ++ [smOut.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hj1
  have hEnvAgree1 := hsnap1.trans hmkIn.agrees.symm
  have hNameLen1 : arenaLen s1.env.names = arenaLen smIn.inpC.env.names :=
    arenaLen_agree hstIn.1 hNamesWF1 hEnvAgree1.2.2.2.2.2.2.1
  have hTermNames1 : TermNamesIn s1.t s1.env.names :=
    ⟨fun i u read => hNameLen1.symm ▸ names1.levels i u read,
     fun i node read => hNameLen1.symm ▸ names1.nodes i node read⟩
  have hDeclsFlat1 : s1.env.decls.flat = s.env.decls.flat :=
    hsnap1.2.1.trans (hjIn.2.1 smIn.e0 (by simp))
  have hNameMapFlat1 : s1.env.name_map.flat = s.env.name_map.flat :=
    hsnap1.2.2.2.1.trans (hjIn.2.2.2.1 smIn.e0 (by simp))
  have hCloExtIn : BaseExtends smIn.inpC.views.closures s.views.closures := by
    have hpw := hm.viewChain
    rw [List.pairwise_append] at hpw
    exact (hpw.2.2 smIn.inpC.views (List.mem_map.mpr ⟨smIn, List.mem_reverse.mpr List.mem_cons_self, rfl⟩)
      s.views (by simp)).closures
  obtain ⟨hCloEq1, hlocFlat1⟩ :=
    views_rollback_idle_closures_local hIdleIn hCloExtIn hmkIn.viewsMark.1 hmv
  have hCloExtOut : BaseExtends smOut.inpC.views.closures s1.views.closures := by
    rw [hCloEq1]
    have hpw := hm.viewChain
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw
    rw [List.pairwise_append] at hpw
    have hpw1 := hpw.1
    rw [List.pairwise_append] at hpw1
    exact (hpw1.2.2 smOut.inpC.views (by simp) smIn.inpC.views (by simp)).closures
  have hCloOKOut : FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record smOut.inpC.views.closures :=
    (hm.markViews 1 smOut mOut rfl (by rw [hkm]; rfl)).2.viewsBases.2
  exact rollback_body_packed_src_raw terms1.store.terms.store.packed.base
    terms1 hTermNames1 (fun fm hfm => (hp.levelMapFlat.flatOK fm (hLevelMap1 ▸ hfm)).1)
    hNamesWF1 hKeysWF1 (fun fm hfm => (hp.declsFlat.flatOK fm (hDeclsFlat1 ▸ hfm)).1)
    (fun fm hfm => (hp.nameMapFlat.flatOK fm (hNameMapFlat1 ▸ hfm)).1)
    hjOut hmkOut hCloExtOut hCloOKOut hIdleOut hq hrun2


theorem rollback_arenas_extend {s out : parse.Input} {k : Model.KM} {ctr : Nat}
    {sm : SavedMark} {srest : List SavedMark} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) (hm : RepMarksM s k ⟨rows, sm :: srest⟩ ctr)
    (hcall : parse.transaction.Input.rollback s sm.cp = .ok (.Ok (), out)) :
    ArenasExtend sm.inpC out ∧ ArenasExtend out sm.inpC ∧ out.root_view = s.root_view := by
  obtain ⟨⟨tf, hfz, hrw⟩, henv, _⟩ := rollback_fields hcall
  have hmk := hm.mark 0 sm rfl
  obtain ⟨hfzPhys, _, hfzArenas, hfzLvls, _⟩ := terms_freeze_phys_frame hp.terms.phys hp.termNames hfz
  have hpreT : TermsPrefix sm.inpC.t tf := by
    have hpw := hm.chain
    rw [List.pairwise_append] at hpw
    have hmem : sm.inpC.t ∈ (sm :: srest).reverse.map (·.inpC.t) :=
      List.mem_map.mpr ⟨sm, List.mem_reverse.mpr List.mem_cons_self, rfl⟩
    exact TermsPrefix.of_arenasEq (hpw.2.2 _ hmem s.t (by simp)) hfzArenas hfzLvls
  have hbl : tf.scope.base_len.val ≤ termLen sm.inpC.t.scope := by
    have h1 := hm.savedBaseLen sm List.mem_cons_self
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblEq, _⟩ := terms_freeze_backing hfz
    rw [hblEq, h1]; exact hmk.packed.terms.phys.store.terms.freeBounds.baseLen
  obtain ⟨hrwPhys, _, hrwArenas, hrwLvls⟩ :=
    terms_rewind_phys_frame hmk.packed.terms.phys hmk.packed.termNames hfzPhys hpreT hbl hmk.terms hrw
  have hjEnv : EnvJournaled s.env ((srest.reverse.map (·.e0)) ++ [sm.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm.journaled
  have hst := hmk.packed.keys.keys.tables
  have hnmLen : sm.cp.names.val = (arenaVals sm.e0.names).length := by
    rw [hmk.names, ← hmk.agrees.2.2.2.2.2.2.1, arenaVals_length hst.1]
  have hnkLen : sm.cp.names.val = (arenaVals sm.e0.name_keys).length := by
    rw [hmk.names, hst.2.2.1, ← hmk.agrees.2.2.2.2.2.2.2, arenaVals_length hst.2.1]
  obtain ⟨_, hagOut, hOutNWF, hOutKWF, _⟩ := env_rollback_journaled hjEnv
    hp.keys.keys.tables.1 hp.keys.keys.tables.2.1 hnmLen hnkLen henv
  have hnmEq : arenaVals out.env.names = arenaVals sm.inpC.env.names :=
    hagOut.2.2.2.2.2.2.1.trans hmk.agrees.2.2.2.2.2.2.1.symm
  have hnkEq : arenaVals out.env.name_keys = arenaVals sm.inpC.env.name_keys :=
    hagOut.2.2.2.2.2.2.2.trans hmk.agrees.2.2.2.2.2.2.2.symm
  have hmkSt := hmk.packed.terms.phys.store.terms.store
  have houtSt := hrwPhys.store.terms.store
  have hExtF : ArenasExtend sm.inpC out :=
    ⟨TermsPrefix.of_arenasEq (Layered.Session.TermsPrefix.refl _) hrwArenas hrwLvls,
     ⟨by rw [hnmEq], by rw [hnkEq]⟩,
     ⟨fun i _ h => by rw [arenaCell_eq_vals hmkSt.packed] at h; rw [arenaCell_eq_vals houtSt.packed, hrwArenas.packed]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals hmkSt.extra] at h; rw [arenaCell_eq_vals houtSt.extra, hrwArenas.extra]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals hmkSt.level_args] at h; rw [arenaCell_eq_vals houtSt.level_args, hrwArenas.level_args]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals hmkSt.wide_masks] at h; rw [arenaCell_eq_vals houtSt.wide_masks, hrwArenas.wide_masks]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals hmkSt.nats] at h; rw [arenaCell_eq_vals houtSt.nats, hrwArenas.nats]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals hmkSt.strs] at h; rw [arenaCell_eq_vals houtSt.strs, hrwArenas.strs]; exact h⟩,
     fun i _ h => by rw [arenaCell_eq_vals hmk.packed.terms.phys.levels.mem] at h; rw [arenaCell_eq_vals hrwPhys.levels.mem, hrwLvls]; exact h,
     fun i _ h => by rw [arenaCell_eq_vals hst.1] at h; rw [arenaCell_eq_vals hOutNWF, hnmEq]; exact h,
     fun i _ h => by rw [arenaCell_eq_vals hst.2.1] at h; rw [arenaCell_eq_vals hOutKWF, hnkEq]; exact h⟩
  have hExtB : ArenasExtend out sm.inpC :=
    ⟨TermsPrefix.of_arenasEq (Layered.Session.TermsPrefix.refl _) hrwArenas.symm hrwLvls.symm,
     ⟨by rw [hnmEq], by rw [hnkEq]⟩,
     ⟨fun i _ h => by rw [arenaCell_eq_vals houtSt.packed, hrwArenas.packed] at h; rw [arenaCell_eq_vals hmkSt.packed]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals houtSt.extra, hrwArenas.extra] at h; rw [arenaCell_eq_vals hmkSt.extra]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals houtSt.level_args, hrwArenas.level_args] at h; rw [arenaCell_eq_vals hmkSt.level_args]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals houtSt.wide_masks, hrwArenas.wide_masks] at h; rw [arenaCell_eq_vals hmkSt.wide_masks]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals houtSt.nats, hrwArenas.nats] at h; rw [arenaCell_eq_vals hmkSt.nats]; exact h,
      fun i _ h => by rw [arenaCell_eq_vals houtSt.strs, hrwArenas.strs] at h; rw [arenaCell_eq_vals hmkSt.strs]; exact h⟩,
     fun i _ h => by rw [arenaCell_eq_vals hrwPhys.levels.mem, hrwLvls] at h; rw [arenaCell_eq_vals hmk.packed.terms.phys.levels.mem]; exact h,
     fun i _ h => by rw [arenaCell_eq_vals hOutNWF, hnmEq] at h; rw [arenaCell_eq_vals hst.1]; exact h,
     fun i _ h => by rw [arenaCell_eq_vals hOutKWF, hnkEq] at h; rw [arenaCell_eq_vals hst.2.1]; exact h⟩
  exact ⟨hExtF, hExtB, ModuleRollbackProof.rollback_root_view hcall⟩

theorem rollback_views_maps_journaled {views out : parse.views.ModuleViews}
    {t : term.Terms} {ev : env.Environment} {mark : parse.views.ViewsMark}
    {sm : SavedMark} {srest : List SavedMark} {k : Model.KM} {rows : U32 → Option env.Decl} {ctr : Nat}
    {s : parse.Input}
    (hm : RepMarksM s k ⟨rows, sm :: srest⟩ ctr)
    (hvEq : views = s.views) (hmEq : mark = sm.cp.views)
    (hcall : parse.views.ModuleViews.rollback views t ev mark = .ok out) :
    ViewMapJournaled (·.modules) out srest ∧
    ViewMapJournaled (·.ordinals_by_name) out srest ∧
    ViewMapJournaled (·.artifacts) out srest ∧
    ViewMapJournaled (·.copies) out srest ∧
    ViewMapJournaled (·.copy_of) out srest ∧
    (ModuleCodec.OwnerJournaled out.owners (srest.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners)) ∧
      (∀ m ∈ srest, out.owners.base = m.inpC.views.owners.base)) ∧
    out.closures = sm.inpC.views.closures ∧
    out.identities = sm.inpC.views.identities ∧
    out.names = sm.inpC.views.names ∧
    out.parents = sm.inpC.views.parents ∧
    out.repeated = sm.inpC.views.repeated ∧
    out.installed_blocks = sm.inpC.views.installed_blocks ∧
    out.native_modules = s.views.native_modules ∧
    out.native_indices = s.views.native_indices ∧
    (sm.inpC.views.current.isSome →
      out.direct_imports = sm.inpC.views.direct_imports ∧
      out.partial_definitions = sm.inpC.views.partial_definitions) := by
  subst hvEq hmEq
  unfold parse.views.ModuleViews.rollback at hcall
  obtain ⟨mMod, hmMod, hcall⟩ := bind_eq_ok hcall
  obtain ⟨mOrd, hmOrd, hcall⟩ := bind_eq_ok hcall
  obtain ⟨mArt, hmArt, hcall⟩ := bind_eq_ok hcall
  obtain ⟨mOwn, hmOwn, hcall⟩ := bind_eq_ok hcall
  obtain ⟨mCop, hmCop, hcall⟩ := bind_eq_ok hcall
  obtain ⟨mCof, hmCof, hcall⟩ := bind_eq_ok hcall
  obtain ⟨bClo, hbClo, hcall⟩ := bind_eq_ok hcall
  obtain ⟨bId, hbId, hcall⟩ := bind_eq_ok hcall
  obtain ⟨bNm, hbNm, hcall⟩ := bind_eq_ok hcall
  obtain ⟨bPar, hbPar, hcall⟩ := bind_eq_ok hcall
  obtain ⟨bRep, hbRep, hcall⟩ := bind_eq_ok hcall
  obtain ⟨vBlk, hvBlk, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨_, _, _⟩, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨vDir, vPart, _⟩, hlists, hcall⟩ := bind_eq_ok hcall
  obtain ⟨cl, hcl, hcall⟩ := bind_eq_ok hcall
  have hclFields0 : cl.modules = mMod ∧ cl.ordinals_by_name = mOrd ∧ cl.artifacts = mArt ∧
      cl.owners = mOwn ∧ cl.copies = mCop ∧ cl.copy_of = mCof ∧
      cl.closures = bClo ∧ cl.identities = bId ∧ cl.names = bNm ∧ cl.parents = bPar ∧
      cl.repeated = bRep ∧ cl.installed_blocks = vBlk ∧
      cl.native_modules = s.views.native_modules ∧ cl.native_indices = s.views.native_indices ∧
      cl.direct_imports = vDir ∧ cl.partial_definitions = vPart := by
    unfold parse.views.ModuleViews.clear_view at hcl
    unwind hcl
    all_goals cases Result.ok_injective hcl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hclFields : out.modules = mMod ∧ out.ordinals_by_name = mOrd ∧ out.artifacts = mArt ∧
      out.owners = mOwn ∧ out.copies = mCop ∧ out.copy_of = mCof ∧
      out.closures = bClo ∧ out.identities = bId ∧ out.names = bNm ∧ out.parents = bPar ∧
      out.repeated = bRep ∧ out.installed_blocks = vBlk ∧
      (out.direct_imports = vDir ∧ out.partial_definitions = vPart) ∧
      out.native_modules = s.views.native_modules ∧ out.native_indices = s.views.native_indices := by
    by_cases hcur : core.option.Option.is_some cl.current = true
    · rw [ite_eq_left hcur] at hcall
      obtain ⟨⟨rSel, outSel⟩, hsel, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, hexp, hout⟩ := bind_eq_ok hcall
      have houtEq : outSel = out := Result.ok_injective hout
      subst houtEq
      have hrOk : rSel = .Ok () := by
        cases rSel with
        | Ok u => cases u; rfl
        | Err e => simp [core.result.Result.expect] at hexp
      have hshape := (EnterViewProof.select_all_full hsel).2 hrOk |>.1
      rw [hshape]
      exact ⟨hclFields0.1, hclFields0.2.1, hclFields0.2.2.1, hclFields0.2.2.2.1, hclFields0.2.2.2.2.1,
        hclFields0.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.1,
        hclFields0.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.2.1,
        ⟨hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
        hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · rw [ite_eq_right hcur] at hcall
      cases Result.ok_injective hcall
      exact ⟨hclFields0.1, hclFields0.2.1, hclFields0.2.2.1, hclFields0.2.2.2.1, hclFields0.2.2.2.2.1,
        hclFields0.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.1,
        hclFields0.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.2.1,
        ⟨hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
        hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.1, hclFields0.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hlawU32 : LawfulKey core.cmp.EqU32 core.clone.CloneU32 := lawfulKey_u32
  have hlawStr : LawfulKey (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      (core.clone.CloneArc Str) := lawfulKey_arcStr
  have hvp : ViewPrefixes sm.inpC.views s.views := by
    have hpw := hm.viewChain
    rw [List.pairwise_append] at hpw
    exact hpw.2.2 _ (List.mem_map.mpr ⟨sm, List.mem_reverse.mpr List.mem_cons_self, rfl⟩) s.views (by simp)
  have hvm := (hm.mark 0 sm rfl).viewsMark
  have hcloEq : bClo = sm.inpC.views.closures := base_truncate_restore hvp.closures (hvm.1 ▸ hbClo)
  have hidEq : bId = sm.inpC.views.identities := by
    have hlen : sm.inpC.views.identities.len = sm.inpC.views.closures.len := hvp.lengths.2.2
    exact base_truncate_restore hvp.identities (by rw [hlen, ← hvm.1]; exact hbId)
  have hnmEq : bNm = sm.inpC.views.names := by
    have hlen : sm.inpC.views.names.len = sm.inpC.views.closures.len := hvp.lengths.1
    exact base_truncate_restore hvp.names (by rw [hlen, ← hvm.1]; exact hbNm)
  have hparEq : bPar = sm.inpC.views.parents := by
    have hlen : sm.inpC.views.parents.len = sm.inpC.views.closures.len := hvp.lengths.2.1
    exact base_truncate_restore hvp.parents (by rw [hlen, ← hvm.1]; exact hbPar)
  have hrepEq : bRep = sm.inpC.views.repeated := base_truncate_restore hvp.repeated (hvm.2.2.1 ▸ hbRep)
  have hblkEq : vBlk = sm.inpC.views.installed_blocks := by
    unfold alloc.vec.Vec.truncate at hvBlk
    cases Result.ok_injective hvBlk
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.from_val, hvm.2.2.2.2.2]
    exact hvp.blocks
  have hmod1 := hm.modules.1
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hmod1
  have hmodJ := journaled_rollback U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 hlawU32 hmod1 hmMod
  have hord1 := hm.ordinals.1
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hord1
  have hordJ := journaled_rollback (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str) hlawStr hord1 hmOrd
  have hart1 := hm.artifacts.1
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hart1
  have hartJ := journaled_rollback U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 hlawU32 hart1 hmArt
  have hcop1 := hm.copies.1
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hcop1
  have hcopJ := journaled_rollback U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 hlawU32 hcop1 hmCop
  have hcof1 := hm.copyOf.1
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hcof1
  have hcofJ := journaled_rollback U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 hlawU32 hcof1 hmCof
  have hown1 := hm.ownerUndo.1
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hown1
  have hownJ := ModuleCodec.owner_journal_rollback hown1 hmOwn
  refine ⟨⟨by dsimp only; rw [hclFields.1]; exact hmodJ.1,
      fun m hmem => by dsimp only; rw [hclFields.1]; exact hmodJ.2.2.trans (hm.modules.2 m (List.mem_cons_of_mem _ hmem))⟩,
    ⟨by dsimp only; rw [hclFields.2.1]; exact hordJ.1,
      fun m hmem => by dsimp only; rw [hclFields.2.1]; exact hordJ.2.2.trans (hm.ordinals.2 m (List.mem_cons_of_mem _ hmem))⟩,
    ⟨by dsimp only; rw [hclFields.2.2.1]; exact hartJ.1,
      fun m hmem => by dsimp only; rw [hclFields.2.2.1]; exact hartJ.2.2.trans (hm.artifacts.2 m (List.mem_cons_of_mem _ hmem))⟩,
    ⟨by dsimp only; rw [hclFields.2.2.2.2.1]; exact hcopJ.1,
      fun m hmem => by dsimp only; rw [hclFields.2.2.2.2.1]; exact hcopJ.2.2.trans (hm.copies.2 m (List.mem_cons_of_mem _ hmem))⟩,
    ⟨by dsimp only; rw [hclFields.2.2.2.2.2.1]; exact hcofJ.1,
      fun m hmem => by dsimp only; rw [hclFields.2.2.2.2.2.1]; exact hcofJ.2.2.trans (hm.copyOf.2 m (List.mem_cons_of_mem _ hmem))⟩,
    ⟨by rw [hclFields.2.2.2.1]; exact hownJ.1,
     fun m hmem => by rw [hclFields.2.2.2.1]; exact hownJ.2.2.trans (hm.ownerUndo.2.1 m (List.mem_cons_of_mem _ hmem))⟩,
    hclFields.2.2.2.2.2.2.1.trans hcloEq,
    hclFields.2.2.2.2.2.2.2.1.trans hidEq,
    hclFields.2.2.2.2.2.2.2.2.1.trans hnmEq,
    hclFields.2.2.2.2.2.2.2.2.2.1.trans hparEq,
    hclFields.2.2.2.2.2.2.2.2.2.2.1.trans hrepEq,
    hclFields.2.2.2.2.2.2.2.2.2.2.2.1.trans hblkEq,
    hclFields.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hclFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun hact => by
      have hnotNone : ¬ core.option.Option.is_none sm.cp.views.current = true := by
        rw [hvm.2.2.2.1]
        cases hc : sm.inpC.views.current <;> simp [hc, core.option.Option.is_none] at hact ⊢
      rw [ite_eq_right hnotNone] at hlists
      obtain ⟨hdirEq, hp⟩ := Prod.mk.inj (Result.ok_injective hlists)
      have hpartEq := (Prod.mk.inj hp).1
      rw [hclFields.2.2.2.2.2.2.2.2.2.2.2.2.1.1, hclFields.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
        ← hdirEq, ← hpartEq]
      exact hvp.active hact⟩

/-- Exact rollback simulation for a `.session` mark on packed `RepM`/`RepMFailed`, restoring
exact `srest` at any `ctrNew` bounding `srest`'s owners, plus `ArenasExtend sm.inpC out`,
`ArenasExtend out sm.inpC`, and `out.root_view = s.root_view`. -/
theorem rollback_session_exact {blake3 : List UInt8 → Model.Digest}
    {s out : parse.Input} {k : Model.KM} {ctr ctrNew : Nat}
    {sm : SavedMark} {srest : List SavedMark} {rows : U32 → Option env.Decl}
    {mk : Model.Mark} {ms : List Model.Mark}
    (hrep : if k.failed then RepMFailed s k ⟨rows, sm :: srest⟩ ctr else RepM s k ⟨rows, sm :: srest⟩ ctr)
    (hinv : Model.KM.Inv k) (hkm : k.marks = mk :: ms) (hkind : mk.kind = .session)
    (hctrNew : ∀ m ∈ srest, m.cp.owner.val ≤ ctrNew)
    (hcall : parse.transaction.Input.rollback s sm.cp = .ok (.Ok (), out)) :
    ∃ rows',
      RepM out (rollbackModel k mk ms) ⟨rows', srest⟩ ctrNew ∧
      ArenasExtend sm.inpC out ∧ ArenasExtend out sm.inpC ∧
      out.root_view = s.root_view := by
  have hpm : RepPacked s rows ∧ RepMarksM s k ⟨rows, sm :: srest⟩ ctr := by
    cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep
    · exact ⟨hrep.packed, hrep.marks⟩
    · exact ⟨hrep.packed, hrep.marks⟩
  obtain ⟨hp, hm⟩ := hpm
  obtain ⟨hExtF, hExtB, hrv⟩ := rollback_arenas_extend hp hm hcall
  obtain ⟨k', g', hok, _⟩ := rollback_repM_sim (blake3 := blake3) hrep hinv
    (fun _ => ⟨mk, ms, sm, srest, hkm, rfl, hkind, rfl⟩) hcall
  obtain ⟨hstep, hrepOut⟩ := hok rfl
  have hkEq : k' = rollbackModel k mk ms := by
    cases hstep with
    | rollback hm' _ =>
      rw [hkm] at hm'; cases hm'; rfl
  subst hkEq
  obtain ⟨⟨tf, hfz, hrw⟩, henv, ⟨iter, nm, hdrain, hloop, htrunc⟩,
    hjobs, _, htx, _, _, _, _, _, hbase, hroot, hthreads, _, _, _, hviewsRb, _, _, _⟩ := rollback_fields hcall
  have hmk := hm.mark 0 sm rfl
  have hjEnv : EnvJournaled s.env ((srest.reverse.map (·.e0)) ++ [sm.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm.journaled
  have hst := hmk.packed.keys.keys.tables
  have hnmLen : sm.cp.names.val = (arenaVals sm.e0.names).length := by
    rw [hmk.names, ← hmk.agrees.2.2.2.2.2.2.1, arenaVals_length hst.1]
  have hnkLen : sm.cp.names.val = (arenaVals sm.e0.name_keys).length := by
    rw [hmk.names, hst.2.2.1, ← hmk.agrees.2.2.2.2.2.2.2, arenaVals_length hst.2.1]
  obtain ⟨hEnvJ, _, _, _, _⟩ := env_rollback_journaled hjEnv
    hp.keys.keys.tables.1 hp.keys.keys.tables.2.1 hnmLen hnkLen henv
  obtain ⟨hModJ, hOrdJ, hArtJ, hCopJ, hCofJ, hOwnJ, hCloEq, hIdEq, hNmEq, hParEq, hRepEq, hBlkEq,
    hNatMod, hNatIdx, hDirPart⟩ := rollback_views_maps_journaled hm rfl rfl hviewsRb
  have hlenMs : srest.length = ms.length := by
    have hlen := hm.model.lenEq
    simp only [hkm, List.length_cons] at hlen; omega
  have horder : ∀ n ∈ ms, n.len ≤ mk.len := fun n hn => by
    have hdesc := hm.model.markDesc
    simp only [hkm, List.map_cons] at hdesc
    exact (List.pairwise_cons.mp hdesc).1 _ (List.mem_map_of_mem hn)
  have horderArt : ∀ n ∈ ms, n.artLen ≤ mk.artLen := fun n hn => by
    have hdesc := hm.model.markArtDesc
    simp only [hkm, List.map_cons] at hdesc
    exact (List.pairwise_cons.mp hdesc).1 _ (List.mem_map_of_mem hn)
  have hmkArtLe : mk.artLen ≤ k.artifacts.length :=
    hm.model.markArtBounds mk (by rw [hkm]; exact List.mem_cons_self)
  have hmarksModel : RepMarksModelM (rollbackModel k mk ms) ⟨g'.rows, srest⟩ :=
    { lenEq := hlenMs
      markBounds := fun n hn => by
        have hle := horder n hn
        have hmkle := hm.model.markBounds mk (by rw [hkm]; exact List.mem_cons_self)
        simp only [rollbackModel, List.length_take]; omega
      markDesc := by
        have hd := hm.model.markDesc
        simp only [hkm, List.map_cons] at hd
        exact (List.pairwise_cons.mp hd).2
      markArtBounds := fun n hn => by
        have hle := horderArt n hn
        simp only [rollbackModel, Model.KM.artifactsAt_length hmkArtLe]
        exact hle
      markArtDesc := by
        have hd := hm.model.markArtDesc
        simp only [hkm, List.map_cons] at hd
        exact (List.pairwise_cons.mp hd).2
      markIdentity := fun i hi => by
        have hi' : i + 1 < (sm :: srest).length := Nat.succ_lt_succ hi
        have h0 := hm.model.markIdentity (i + 1) hi'
        have hmsI : i < ms.length := hlenMs ▸ hi
        have hle0 := horder (ms[i]'hmsI) (List.getElem_mem hmsI)
        simpa [rollbackModel, Model.KM.toK, hkm, List.map_take, List.take_take, Nat.min_eq_left hle0] using h0
      markChecked := fun i hi => by
        have hi' : i + 1 < (sm :: srest).length := Nat.succ_lt_succ hi
        have h0 := hm.model.markChecked (i + 1) hi'
        have hmsI : i < ms.length := hlenMs ▸ hi
        have hle0 := horder (ms[i]'hmsI) (List.getElem_mem hmsI)
        simpa [rollbackModel, hkm, List.take_take, Nat.min_eq_left hle0] using h0 }
  have htermBase : out.t.scope.base_len = s.t.scope.base_len :=
    (terms_rewind_backing hrw).1.trans (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, len, _⟩ := terms_freeze_backing hfz; exact len)
  have htermHints : out.t.scope.hints.packed = s.t.scope.hints.packed :=
    (terms_rewind_backing hrw).2.1.trans (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hints, _⟩ := terms_freeze_backing hfz; exact hints)
  have hmarksNew : RepMarksM out (rollbackModel k mk ms) ⟨g'.rows, srest⟩ ctrNew :=
    { mark := fun i m hget => by
        have h0 := hm.mark (i + 1) m hget
        have hidx : (sm :: srest).length - 1 - (i + 1) = srest.length - 1 - i := by simp; omega
        exact hidx ▸ h0
      readers := by
        have hgLen : g'.marks.length = srest.length := hrepOut.marks.model.lenEq.trans hlenMs.symm
        simpa only [hgLen] using hrepOut.marks.readers
      transaction := by
        rw [htx]
        have hp0 := hm.parents 0 sm rfl
        rw [hp0]; cases srest <;> rfl
      parents := fun i m hget => hm.parents (i + 1) m hget
      owners := ⟨(List.nodup_cons.mp hm.owners.1).2, hctrNew⟩
      journaled := hEnvJ
      modules := hModJ
      ordinals := hOrdJ
      artifacts := hArtJ
      copies := hCopJ
      copyOf := hCofJ
      ownerUndo := ⟨hOwnJ.1, hOwnJ.2, fun hnil => by
        change srest = [] at hnil
        have hgNil : g'.marks = [] := by
          have hlenG : g'.marks.length = srest.length :=
            hrepOut.marks.model.lenEq.trans hlenMs.symm
          exact List.eq_nil_of_length_eq_zero (by rw [hlenG, hnil]; rfl)
        exact hrepOut.marks.ownerUndo.2.2 hgNil⟩
      repeatedWF := hrepOut.marks.repeatedWF
      parentsIdentitiesWF := hrepOut.marks.parentsIdentitiesWF
      viewChain := by
        have hpw := hm.viewChain
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] at hpw
        rw [List.pairwise_append] at hpw ⊢
        refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        have h0 := hpw.2.2 a ha sm.inpC.views (by simp)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hact => ?_⟩
        · exact h0.lengths
        · rw [hCloEq]; exact h0.closures
        · rw [hNmEq]; exact h0.names
        · rw [hParEq]; exact h0.parents
        · rw [hIdEq]; exact h0.identities
        · rw [hRepEq]; exact h0.repeated
        · rw [hBlkEq]; exact h0.blocks
        · obtain ⟨m0, hm0Rev, rfl⟩ := List.mem_map.mp ha
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp hm0Rev)
          have hjK : j + 1 < k.marks.length := by rw [hkm]; simp [← hlenMs]; exact (List.getElem?_eq_some_iff.mp hj).1
          let mk0 := k.marks[j + 1]'hjK
          have hmk0At : k.marks[j + 1]? = some mk0 := List.getElem?_eq_getElem hjK
          have hmv0 := (hm.markViews (j + 1) m0 mk0 hj hmk0At).1
          have hcur0 := (hm.mark (j + 1) m0 hj).viewsMark.2.2.2.1
          have hmk0Act : mk0.view.isSome = true := by rw [← hmv0, hcur0]; exact hact
          have htopAct := (hinv.marksView (j + 1) mk0 hmk0At hmk0Act).2 mk (by rw [hkm]; simp)
          have hmvTop := (hm.markViews 0 sm mk rfl (by rw [hkm]; rfl)).1
          have hcurTop := (hm.mark 0 sm rfl).viewsMark.2.2.2.1
          have hmkTopAct : mk.view.isSome = true := by
            cases hv0 : mk0.view with
            | none => rw [hv0] at hmk0Act; cases hmk0Act
            | some v0 =>
              rw [hv0] at htopAct
              cases hv1 : mk.view with
              | none => rw [hv1] at htopAct; cases htopAct.2
              | some v1 => rfl
          have hsmAct : sm.inpC.views.current.isSome = true := by
            rw [← hcurTop, hmvTop]; exact hmkTopAct
          have hdp := hDirPart hsmAct
          exact ⟨hdp.1.trans (h0.active hact).1, hdp.2.trans (h0.active hact).2⟩
      chain := by
        have hpw := hm.chain
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] at hpw
        rw [List.pairwise_append] at hpw ⊢
        refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        exact TermsPrefix.trans (hpw.2.2 a ha sm.inpC.t (by simp)) hExtF.1
      nameChain := by
        have hpw := hm.nameChain
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] at hpw
        rw [List.pairwise_append] at hpw ⊢
        refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        exact NamesPrefix.trans (hpw.2.2 a ha sm.inpC.env (by simp)) hExtF.2.1
      depUndo := fun m hmem => by
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
        have hdesc : m.cp.dependency_undo.val ≤ sm.cp.dependency_undo.val :=
          (List.pairwise_cons.mp hm.depUndoDesc).1 _ (List.mem_map_of_mem hmem)
        exact depUndoAt_rollback_outer (hm.depUndo m (List.mem_cons_of_mem _ hmem))
          (hm.depUndo sm List.mem_cons_self) hdesc hmk.memoLen hmk.packed.depsTail
          hp.depsTail hdrain hloop htrunc
      outermost := fun hnil => by
        change srest = [] at hnil
        subst hnil
        have h0 := hm.outermostUndo sm (by rfl)
        rw [(vec_drain_from_spec hdrain).2, h0]; simp
      depUndoDesc := (List.pairwise_cons.mp hm.depUndoDesc).2
      outermostUndo := fun m hmLast => hm.outermostUndo m (by
        cases hsr : srest with
        | nil => rw [hsr] at hmLast; cases hmLast
        | cons _ _ => simpa [hsr] using hmLast)
      constant := fun m hmem => by
        obtain ⟨b, r, t⟩ := hm.constant m (List.mem_cons_of_mem _ hmem)
        exact ⟨b.trans hbase.symm, r.trans hroot.symm, t.trans hthreads.symm⟩
      natives := fun m hmem =>
        ⟨hNatMod.trans (hm.natives m (List.mem_cons_of_mem _ hmem)).1,
         hNatIdx.trans (hm.natives m (List.mem_cons_of_mem _ hmem)).2⟩
      savedBaseLen := fun m hmem => htermBase.trans (hm.savedBaseLen m (List.mem_cons_of_mem _ hmem))
      savedPackedHints := fun m hmem => htermHints.trans (hm.savedPackedHints m (List.mem_cons_of_mem _ hmem))
      savedBaseImage := fun m hmem img hc =>
        (ModuleRollbackProof.rollbackPackedImage hp hm hcall).1 img (hm.savedBaseImage m (List.mem_cons_of_mem _ hmem) img hc)
      model := hmarksModel
      markViews := fun i m mk0 hm0 hmk0 => by
        have h0 := hm.markViews (i + 1) m mk0 hm0 (by rw [hkm]; exact hmk0)
        have hle0 := horder mk0 (List.mem_of_getElem? hmk0)
        have hleArt0 := horderArt mk0 (List.mem_of_getElem? hmk0)
        refine ⟨h0.1, ?_⟩
        have hartDrop : ({ k with artifacts := k.artifactsAt mk.artLen } : Model.KM).artifactsAt mk0.artLen =
            k.artifactsAt mk0.artLen := Model.KM.artifactsAt_drop_of_le hmkArtLe hleArt0
        have htake : (k.entries.take mk.len).take mk0.len = k.entries.take mk0.len := by
          rw [List.take_take, Nat.min_eq_left hle0]
        have hrv0 := h0.2
        have hArtEq : (rollbackModel k mk ms).artifactsAt mk0.artLen = k.artifactsAt mk0.artLen := by
          simpa only [rollbackModel, Model.KM.artifactsAt] using hartDrop
        simp only [rollbackModel, htake]
        change RepViews m.inpC { k with
            entries := k.entries.take mk0.len
            artifacts := (rollbackModel k mk ms).artifactsAt mk0.artLen
            marks := ms
            failed := false
            view := mk0.view
            masked := mk0.masked } m.rowsC
        rw [hArtEq]
        exact { hrv0 with rootEq := hrv0.rootEq }
      rootView := fun i m mk0 hm0 hmk0 hsome =>
        hrv.trans (hm.rootView (i + 1) m mk0 hm0 (by rw [hkm]; exact hmk0) hsome) }
  have hrepFinal : RepM out (rollbackModel k mk ms) ⟨g'.rows, srest⟩ ctrNew :=
    ⟨hrepOut.notFailed, hrepOut.packed, hrepOut.partialShape, hrepOut.live, hrepOut.views,
     hmarksNew,
     ⟨hrepOut.caches.cached, hrepOut.caches.packageHolder, hrepOut.caches.baseHolder,
      hrepOut.caches.pool, hrepOut.caches.poolPhys, hrepOut.caches.entry, hrepOut.caches.literals,
      hrepOut.caches.stringPackageSafe, hrepOut.caches.natLitVisible, hrepOut.caches.declsClosed, hrepOut.caches.fingerprints,
      hrepOut.caches.constant⟩,
     ⟨fun job hj => by simp [hjobs] at hj, hrepOut.jobs.gens, hrepOut.jobs.gensCached,
      ⟨by simpa [hjobs] using hrepOut.jobs.model.lenEq, fun j hj => by simp [hjobs] at hj⟩⟩,
     hrepOut.identityOK, hrepOut.prefixSafeRowRefs⟩
  exact ⟨g'.rows, hrepFinal, hExtF, hExtB, hrv⟩

/-!
### Section 6: `enter_module_view` Twin-to-source transfers & Theorem 1 (`begin_module_artifact_sim`, verbatim)
-/

section

open Leap.Host.Accessors

private theorem mapRemove_panic_PairU32U32 {own : Option InputId}
    {m m' : storage.Map U32 U32} {key : U32} {b : Bool} {q rest : Cursor pureSignature}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.storage.Map.remove.U32_EqU32_CloneU32_PairU32U32 m key).eval
      (Twin.Body.Kernel.storage.Map.remove.U32_EqU32_CloneU32_PairU32U32 m key).entry q = .ok ((b, m'), rest)) :
    storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok (b, m') := by
  rw [Twin.Body.Kernel.storage.Map.remove.U32_EqU32_CloneU32_PairU32U32.eq_body] at h
  unfold storage.Map.remove
  obtain ⟨su, hsu, h⟩ := body_bind_lift_ok h
  dsimp only
  rw [hsu, bind_ok]
  cases su with
  | inr p => exact (body_lift_ok h).1
  | inl _ =>
    obtain ⟨b1, mid1, hck, h⟩ := body_bind_ok h
    have hck' := Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq hck
    have hq1 := cursor_after hq hck
    rw [hck', bind_ok]
    by_cases hb1 : b1 = true
    · replace h := (body_dite_pos hb1).symm.trans h
      rw [ite_eq_left hb1]
      obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
      obtain ⟨o, _, hgb, h⟩ := body_bind_ok h
      have hgb' := Leap.Host.Accessors.mapGetBase_U32_EqU32_Blanket_PairU32U32 hq1 hgb
      rw [hrem, bind_ok, hgb', bind_ok]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb1).symm.trans h
      rw [ite_eq_right hb1]
      exact (body_lift_ok h).1

private theorem mapIndex_panic_PairU32VecU32 {own : Option InputId}
    {m : storage.Map U32 (alloc.vec.Vec U32)} {key : U32} {v : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).eval
      (Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Vec_EqU32_Blanket_PairU32VecU32 m key).entry q = .ok (v, rest)) :
    storage.Map.Insts.CoreOpsIndexIndexShared0QV.index U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key = .ok v := by
  rw [Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.U32_Vec_EqU32_Blanket_PairU32VecU32.eq_body] at h
  unfold storage.Map.Insts.CoreOpsIndexIndexShared0QV.index
  obtain ⟨o, _, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h).1

private theorem prop_cheap_loop0_packed_src {t : term.Terms} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.prop_cheap_loop0 t e).eval
      (Twin.Body.Kernel.parse.views.prop_cheap_loop0 t e).entry q = .ok (r, rest)) :
    parse.views.prop_cheap_loop0 t e = .ok r := by
  rw [Twin.Body.Kernel.parse.views.prop_cheap_loop0.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : term.Terms × U32) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
        AllReplies (LegalReply pureClosures own) q → parse.views.prop_cheap_loop0 p.1 p.2 = .ok w))
    _ ?_ () (t, e) q r rest h).2 hw hwe hq
  intro _ ⟨src, hd⟩ cc hcall q' w' mid' hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  intro hw' hwe' hq'
  rw [Kernel.parse.views.prop_cheap_loop0.eq_def]
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  simp only [bind_ok]
  dsimp only at hrun
  obtain ⟨a1, ha1, hrun⟩ := bind_lift_ok hrun
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at ha1
  cases Result.ok_injective ha1
  obtain ⟨nv, mid1, hvn, hrun⟩ := bind_body_ok hrun
  have hvn' := Leap.Host.Transfer.scope_backend.Storage.view_node_src hw' hwe' hq' hvn
  have hq1 := cursor_after hq' hvn
  rw [hvn', bind_ok]
  cases nv with
  | Pi _ body => exact (hcall () (src, body) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
  | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
  | Free _ => exact (MBody.evalWith_lift_ok hrun).1
  | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
  | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | App _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Nat => exact (MBody.evalWith_lift_ok hrun).1
  | Str => exact (MBody.evalWith_lift_ok hrun).1

private theorem prop_cheap_loop1_packed_src {t : term.Terms} {e : U32} {args : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × Usize}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.prop_cheap_loop1 t e args).eval
      (Twin.Body.Kernel.parse.views.prop_cheap_loop1 t e args).entry q = .ok (r, rest)) :
    parse.views.prop_cheap_loop1 t e args = .ok r := by
  rw [Twin.Body.Kernel.parse.views.prop_cheap_loop1.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : term.Terms × U32 × Usize) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
        AllReplies (LegalReply pureClosures own) q → parse.views.prop_cheap_loop1 p.1 p.2.1 p.2.2 = .ok w))
    _ ?_ () (t, e, args) q r rest h).2 hw hwe hq
  intro _ ⟨src, hd, ag⟩ cc hcall q' w' mid' hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  intro hw' hwe' hq'
  rw [Kernel.parse.views.prop_cheap_loop1.eq_def]
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  simp only [bind_ok]
  dsimp only at hrun
  obtain ⟨a1, ha1, hrun⟩ := bind_lift_ok hrun
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at ha1
  cases Result.ok_injective ha1
  obtain ⟨nv, mid1, hvn, hrun⟩ := bind_body_ok hrun
  have hvn' := Leap.Host.Transfer.scope_backend.Storage.view_node_src hw' hwe' hq' hvn
  have hq1 := cursor_after hq' hvn
  rw [hvn', bind_ok]
  cases nv with
  | App f _ =>
    dsimp only at hrun ⊢
    obtain ⟨a2, ha2, hrun⟩ := bind_lift_ok hrun
    rw [ha2, bind_ok]
    exact (hcall () (src, f, a2) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
  | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
  | Free _ => exact (MBody.evalWith_lift_ok hrun).1
  | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
  | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Pi _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
  | Nat => exact (MBody.evalWith_lift_ok hrun).1
  | Str => exact (MBody.evalWith_lift_ok hrun).1

private theorem prop_cheap_loop2_packed_src {t : term.Terms} {args : Usize} {p : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Unit ⊕ U32}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.prop_cheap_loop2 t args p).eval
      (Twin.Body.Kernel.parse.views.prop_cheap_loop2 t args p).entry q = .ok (r, rest)) :
    parse.views.prop_cheap_loop2 t args p = .ok r := by
  rw [Twin.Body.Kernel.parse.views.prop_cheap_loop2.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : term.Terms × Usize × U32) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
        AllReplies (LegalReply pureClosures own) q → parse.views.prop_cheap_loop2 p.1 p.2.1 p.2.2 = .ok w))
    _ ?_ () (t, args, p) q r rest h).2 hw hwe hq
  intro _ ⟨src, ag, hd⟩ cc hcall q' w' mid' hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  intro hw' hwe' hq'
  rw [Kernel.parse.views.prop_cheap_loop2.eq_def]
  by_cases hgt : ag > 0#usize
  · rw [dite_eq_left hgt] at hrun; rw [ite_eq_left hgt]
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
    simp only [bind_ok]
    dsimp only at hrun
    obtain ⟨a1, ha1, hrun⟩ := bind_lift_ok hrun
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at ha1
    cases Result.ok_injective ha1
    obtain ⟨nv, mid1, hvn, hrun⟩ := bind_body_ok hrun
    have hvn' := Leap.Host.Transfer.scope_backend.Storage.view_node_src hw' hwe' hq' hvn
    have hq1 := cursor_after hq' hvn
    rw [hvn', bind_ok]
    cases nv with
    | Pi _ body =>
      dsimp only at hrun ⊢
      obtain ⟨a2, ha2, hrun⟩ := bind_lift_ok hrun
      rw [ha2, bind_ok]
      exact (hcall () (src, a2, body) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
    | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
    | Free _ => exact (MBody.evalWith_lift_ok hrun).1
    | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
    | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | App _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Nat => exact (MBody.evalWith_lift_ok hrun).1
    | Str => exact (MBody.evalWith_lift_ok hrun).1
  · rw [dite_eq_right hgt] at hrun; rw [ite_eq_right hgt]
    exact (MBody.evalWith_lift_ok hrun).1

private theorem prop_cheap_packed_src {t : term.Terms} {ev : env.Environment} {ty : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.prop_cheap t ev ty).eval
      (Twin.Body.Kernel.parse.views.prop_cheap t ev ty).entry q = .ok (b, rest)) :
    parse.views.prop_cheap t ev ty = .ok b := by
  rw [Twin.Body.Kernel.parse.views.prop_cheap.eq_body] at h
  unfold parse.views.prop_cheap
  obtain ⟨e, mid1, h0, h⟩ := body_bind_ok h
  have h0' := prop_cheap_loop0_packed_src hw hwe hq h0
  have hq1 := cursor_after hq h0
  obtain ⟨⟨e1, args⟩, mid2, h1, h⟩ := body_bind_ok h
  have h1' := prop_cheap_loop1_packed_src hw hwe hq1 h1
  have hq2 := cursor_after hq1 h1
  obtain ⟨s0, hs0, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs0
  cases Result.ok_injective hs0
  obtain ⟨nv, mid3, hvn, h⟩ := body_bind_ok h
  have hvn' := Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq2 hvn
  have hq3 := cursor_after hq2 hvn
  simp only [Aeneas.Std.uncurry_apply_pair, h0', h1', term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hvn', bind_ok]
  cases nv with
  | Const p _ =>
    dsimp only at h ⊢
    obtain ⟨r, mid4, hg, h⟩ := body_bind_ok h
    have hg' := Leap.Host.Transfer.env.Environment.get_src hfmD hnames hq3 hg
    have hq4 := cursor_after hq3 hg
    rw [hg', bind_ok]
    cases r with
    | Err _ => exact (body_lift_ok h).1
    | Ok p1 =>
      dsimp only at h ⊢
      obtain ⟨s1, mid5, h2, h⟩ := body_bind_ok h
      have h2' := prop_cheap_loop2_packed_src hw hwe hq4 h2
      have hq5 := cursor_after hq4 h2
      rw [h2', bind_ok]
      cases s1 with
      | inl _ => exact (body_lift_ok h).1
      | inr p2 =>
        dsimp only at h ⊢
        obtain ⟨s2, hs2, h⟩ := body_bind_lift_ok h
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
        cases Result.ok_injective hs2
        obtain ⟨nv1, _, hvn1, h⟩ := body_bind_ok h
        have hvn1' := Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq5 hvn1
        rw [hvn1', bind_ok]
        exact (body_lift_ok h).1
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1

private theorem subsumes_packed_src {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} {t : term.Terms} {ev : env.Environment} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {res : Bool}
    (hwP : ArenaWF t.scope.packed) (hwE : ArenaWF t.scope.extra)
    (hwLA : ArenaWF t.scope.level_args) (hwN : ArenaWF t.scope.nats) (hwS : ArenaWF t.scope.strs)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.subsumes t ev mask a b).eval
      (Twin.Body.Kernel.parse.views.subsumes t ev mask a b).entry q = .ok (res, rest)) :
    parse.views.subsumes t ev mask a b = .ok res := by
  rw [Twin.Body.Kernel.parse.views.subsumes.eq_body] at h
  unfold parse.views.subsumes
  obtain ⟨r, mid1, hg1, h⟩ := body_bind_ok h
  have hg1' := Leap.Host.Transfer.env.Environment.get_src hfmD hnames hq hg1
  have hq1 := cursor_after hq hg1
  obtain ⟨r1, mid2, hg2, h⟩ := body_bind_ok h
  have hg2' := Leap.Host.Transfer.env.Environment.get_src hfmD hnames hq1 hg2
  have hq2 := cursor_after hq1 hg2
  rw [hg1', bind_ok, hg2', bind_ok]
  cases r with
  | Err _ => exact (body_lift_ok h).1
  | Ok a1 =>
    cases r1 with
    | Err _ => exact (body_lift_ok h).1
    | Ok b1 =>
      dsimp only at h ⊢
      obtain ⟨b2, hb2, h⟩ := body_bind_lift_ok h
      rw [hb2, bind_ok]
      by_cases h2 : b2 = true
      · replace h := (body_dite_pos h2).symm.trans h
        rw [ite_eq_left h2]; exact (body_lift_ok h).1
      · replace h := (body_dite_neg h2).symm.trans h
        rw [ite_eq_right h2]
        obtain ⟨b3, mid3, hss, h⟩ := body_bind_ok h
        have hss' := Leap.Host.Transfer.term.Terms.same_structure_src hwP hwE hwLA hwN hwS hq2 hss
        have hq3 := cursor_after hq2 hss
        rw [hss', bind_ok]
        by_cases h3 : b3 = true
        · replace h := (body_dite_pos h3).symm.trans h
          rw [ite_eq_left h3]
          obtain ⟨b4, hb4, h⟩ := body_bind_lift_ok h
          rw [hb4, bind_ok]
          by_cases h4 : b4 = true
          · replace h := (body_dite_pos h4).symm.trans h
            rw [ite_eq_left h4]; exact (body_lift_ok h).1
          · replace h := (body_dite_neg h4).symm.trans h
            rw [ite_eq_right h4]
            obtain ⟨b5, hb5, h⟩ := body_bind_lift_ok h
            rw [hb5, bind_ok]
            by_cases h5 : b5 = true
            · replace h := (body_dite_pos h5).symm.trans h
              rw [ite_eq_left h5]
              obtain ⟨b6, hb6, h⟩ := body_bind_lift_ok h
              rw [hb6, bind_ok]
              by_cases h6 : b6 = true
              · replace h := (body_dite_pos h6).symm.trans h
                rw [ite_eq_left h6]
                by_cases hu : a1.unsafe_ = b1.unsafe_
                · replace h := (body_dite_pos hu).symm.trans h
                  rw [ite_eq_left hu]
                  exact prop_cheap_packed_src hwP hwE hfmD hnames hq3 h
                · replace h := (body_dite_neg hu).symm.trans h
                  rw [ite_eq_right hu]; exact (body_lift_ok h).1
              · replace h := (body_dite_neg h6).symm.trans h
                rw [ite_eq_right h6]; exact (body_lift_ok h).1
            · replace h := (body_dite_neg h5).symm.trans h
              rw [ite_eq_right h5]; exact (body_lift_ok h).1
        · replace h := (body_dite_neg h3).symm.trans h
          rw [ite_eq_right h3]; exact (body_lift_ok h).1

private theorem name_precedes_congr_names {mv mv' : parse.views.ModuleViews} {a b : Usize}
    (hnm : mv'.names = mv.names) :
    parse.views.ModuleViews.name_precedes mv' a b = parse.views.ModuleViews.name_precedes mv a b := by
  unfold parse.views.ModuleViews.name_precedes; rw [hnm]

private theorem visible_congr_fields {mv mv' : parse.views.ModuleViews} {c : U32}
    (hcur : mv'.current = mv.current) (hown : mv'.owners = mv.owners) (hclo : mv'.closures = mv.closures) :
    parse.views.ModuleViews.visible mv' c = parse.views.ModuleViews.visible mv c := by
  unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes; rw [hcur, hown, hclo]

private theorem push_ready_loop_packed_src
    {self self' : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {module i : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hnm : self'.names = self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize × Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop self ready module i).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop self ready module i).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.push_ready_loop self' ready module i = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : parse.views.ModuleViews × alloc.vec.Vec Usize × Usize × Usize) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (p.1 = self → AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.push_ready_loop self' p.2.1 p.2.2.1 p.2.2.2 = .ok w))
    _ ?_ () (self, ready, module, i) q r rest h).2 rfl hq
  intro _ ⟨mv, rd, md, iv⟩ callCore hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  rintro rfl hq'
  dsimp only at hrun ⊢
  rw [parse.views.ModuleViews.push_ready_loop]
  obtain ⟨sv0, mid1, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
  by_cases hc : (iv != 0#usize) = true
  · rw [dite_eq_left hc] at hbr
    obtain ⟨t1, ht1, hbr⟩ := bind_lift_ok hbr
    obtain ⟨par, hpar, hbr⟩ := bind_lift_ok hbr
    obtain ⟨pr, hpr, hbr⟩ := bind_lift_ok hbr
    obtain ⟨b1, midB, hnb, hbr⟩ := bind_body_ok hbr
    have hnb' : parse.views.ModuleViews.name_precedes self' md pr = .ok b1 := by
      rw [name_precedes_congr_names hnm]
      exact Leap.Host.Transfer.parse.views.ModuleViews.name_precedes_src hb hq' hnb
    have hqB := cursor_after hq' hnb
    obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok hbr
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid ▸ hqB
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1] at hv
      obtain ⟨⟨_, bk⟩, hi6, hv⟩ := bind_eq_ok hv
      have hsv : sv0 = Sum.inr (mv, bk pr, md, par) := (Result.ok_injective hv).symm
      subst sv0; dsimp only at hrun ⊢
      simp only [bind_ok, ite_eq_left hc, ht1, hpar, hpr, hnb', ite_eq_left hb1, hi6]
      change Std.bind (Result.ok (Sum.inr (self', bk pr, md, par))) _ = Result.ok w0
      rw [bind_ok]
      exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
    · rw [ite_eq_right hb1] at hv
      have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
      subst sv0; dsimp only at hrun ⊢
      simp only [bind_ok, ite_eq_left hc, ht1, hpar, hpr, hnb', ite_eq_right hb1]
      exact (MBody.evalWith_lift_ok hrun).1
  · rw [dite_eq_right hc] at hbr
    obtain ⟨hv, _⟩ := MBody.evalWith_lift_ok hbr
    have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
    subst sv0; dsimp only at hrun ⊢
    simp only [bind_ok, ite_eq_right hc]
    exact (MBody.evalWith_lift_ok hrun).1

private theorem push_ready_packed_src
    {self self' : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {module : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hnm : self'.names = self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.push_ready self ready module).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.push_ready self ready module).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.push_ready self' ready module = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.push_ready.eq_body] at h
  unfold parse.views.ModuleViews.push_ready
  obtain ⟨rd1, hrd1, h⟩ := body_bind_lift_ok h
  rw [hrd1, bind_ok]
  obtain ⟨lp, _, hloop, h⟩ := body_bind_ok h
  rw [push_ready_loop_packed_src hb hnm hq hloop, bind_ok]
  exact (body_lift_ok h).1

private theorem release_dependents_loop_packed_src
    {dependents : Slice Usize} {self self' : parse.views.ModuleViews} {indegree : Slice Usize}
    {ready : alloc.vec.Vec Usize} {i : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hnm : self'.names = self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Slice Usize × alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.release_dependents_loop dependents self indegree ready i).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.release_dependents_loop dependents self indegree ready i).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.release_dependents_loop dependents self' indegree ready i = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.release_dependents_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice Usize × parse.views.ModuleViews × Slice Usize × alloc.vec.Vec Usize × Usize) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (p.2.1 = self → AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.release_dependents_loop p.1 self' p.2.2.1 p.2.2.2.1 p.2.2.2.2 = .ok w))
    _ ?_ () (dependents, self, indegree, ready, i) q r rest h).2 rfl hq
  intro _ ⟨dp, mv, ig, rd, iv⟩ callCore hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  rintro rfl hq'
  dsimp only at hrun ⊢
  rw [parse.views.ModuleViews.release_dependents_loop]
  by_cases hc : iv < dp.len
  · rw [dite_eq_left hc] at hrun
    obtain ⟨a1, h1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a2, h2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a3, h3, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a4, h4, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a5, h5, hrun⟩ := bind_lift_ok hrun
    obtain ⟨bp, midB, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
    by_cases hz : a5 = 0#usize
    · rw [dite_eq_left hz] at hbr
      have hpush := MBody.evalWith_ofBody_ok hbr
      have hpush' := push_ready_packed_src hb hnm hq' hpush
      have hqP := cursor_after hq' hpush
      obtain ⟨a6, h6, hrun⟩ := bind_lift_ok hrun
      simp only [bind_ok, ite_eq_left hc, h1, h2, h3, h4, h5, ite_eq_left hz, hpush', h6]
      exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hqP
    · rw [dite_eq_right hz] at hbr
      obtain ⟨hbrv, hmidb⟩ := MBody.evalWith_lift_ok hbr
      have hbd : bp = rd := (Result.ok_injective hbrv).symm
      obtain ⟨a6, h6, hrun⟩ := bind_lift_ok hrun
      rw [hbd] at hrun
      simp only [bind_ok, ite_eq_left hc, h1, h2, h3, h4, h5, ite_eq_right hz, h6]
      exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl (hmidb ▸ hq')
  · rw [dite_eq_right hc] at hrun
    simp only [ite_eq_right hc]
    exact (MBody.evalWith_lift_ok hrun).1

private theorem release_dependents_packed_src
    {self self' : parse.views.ModuleViews} {dependents indegree : Slice Usize} {ready : alloc.vec.Vec Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hnm : self'.names = self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Slice Usize × alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.release_dependents self dependents indegree ready).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.release_dependents self dependents indegree ready).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.release_dependents self' dependents indegree ready = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.release_dependents.eq_body] at h
  exact release_dependents_loop_packed_src hb hnm hq h

private theorem pop_ready_loop_packed_src
    {self self' : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {first last i : Usize} {s : Str}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hnm : self'.names = self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize × Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop self ready first last i s).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop self ready first last i s).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.pop_ready_loop self' ready first last i s = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : parse.views.ModuleViews × alloc.vec.Vec Usize × Usize × Usize × Usize × Str) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (p.1 = self → AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.pop_ready_loop self' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = .ok w))
    _ ?_ () (self, ready, first, last, i, s) q r rest h).2 rfl hq
  intro _ ⟨mv, rd, f0, ls, iv, sv⟩ callCore hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  rintro rfl hq'
  dsimp only at hrun ⊢
  rw [parse.views.ModuleViews.pop_ready_loop]
  obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
  rw [hi2, bind_ok]; dsimp only at hrun ⊢
  obtain ⟨sv0, mid1, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
  by_cases hc : iv < i2
  · rw [dite_eq_left hc] at hbr
    obtain ⟨t1, ht1, hbr⟩ := bind_lift_ok hbr
    obtain ⟨ch1, hch1, hbr⟩ := bind_lift_ok hbr
    obtain ⟨ri1, hri1, hbr⟩ := bind_lift_ok hbr
    obtain ⟨c1, midA, hbrA, hbr⟩ := MBody.evalWith_bind_ok hbr
    by_cases hc2 : ri1 < rd.len
    · rw [dite_eq_left hc2] at hbrA
      obtain ⟨vr, hvr, hbrA⟩ := bind_lift_ok hbrA
      obtain ⟨vc, hvc, hbrA⟩ := bind_lift_ok hbrA
      obtain ⟨b1, midB, hnb1, hbrA⟩ := bind_body_ok hbrA
      have hnb1' : parse.views.ModuleViews.name_precedes self' vr vc = .ok b1 := by
        rw [name_precedes_congr_names hnm]
        exact Leap.Host.Transfer.parse.views.ModuleViews.name_precedes_src hb hq' hnb1
      have hqB := cursor_after hq' hnb1
      obtain ⟨hv1c, hmid1c⟩ := MBody.evalWith_lift_ok hbrA
      have hqA : AllReplies (LegalReply pureClosures own) midA := hmid1c ▸ hqB
      by_cases hb1 : b1 = true
      · rw [ite_eq_left hb1] at hv1c
        have hc1 : c1 = ri1 := (Result.ok_injective hv1c).symm; subst c1
        obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
        obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
        have hnb2' : parse.views.ModuleViews.name_precedes self' v1 ls = .ok b2 := by
          rw [name_precedes_congr_names hnm]
          exact Leap.Host.Transfer.parse.views.ModuleViews.name_precedes_src hb hqA hnb2
        have hqC := cursor_after hqA hnb2
        have hvv : v1 = vr := by rw [hvr] at hv1; exact (Result.ok_injective hv1).symm
        rw [hvv] at hnb2'
        obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
        by_cases hb2 : b2 = true
        · rw [ite_eq_left hb2] at hv2
          obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
          obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
          have hi6v : i6 = vr := by rw [hvr] at hi6; exact (Result.ok_injective hi6).symm
          have hsv : sv0 = Sum.inr (mv, bk i6, f0, ls, ri1, sv) := (Result.ok_injective hv2).symm
          subst sv0; dsimp only at hrun ⊢
          simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2,
            hvr, hvc, hnb1', ite_eq_left hb1, hnb2', ite_eq_left hb2, hbk]
          rw [← hi6v]
          change Std.bind (Result.ok (Sum.inr (self', bk i6, f0, ls, ri1, sv))) _ = Result.ok w0
          rw [bind_ok]
          exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
        · rw [ite_eq_right hb2] at hv2
          have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
          subst sv0; dsimp only at hrun ⊢
          simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2,
            hvr, hvc, hnb1', ite_eq_left hb1, hnb2', ite_eq_right hb2]
          exact (MBody.evalWith_lift_ok hrun).1
      · rw [ite_eq_right hb1] at hv1c
        have hc1 : c1 = ch1 := (Result.ok_injective hv1c).symm; subst c1
        obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
        obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
        have hnb2' : parse.views.ModuleViews.name_precedes self' v1 ls = .ok b2 := by
          rw [name_precedes_congr_names hnm]
          exact Leap.Host.Transfer.parse.views.ModuleViews.name_precedes_src hb hqA hnb2
        have hvv : v1 = vc := by rw [hvc] at hv1; exact (Result.ok_injective hv1).symm
        rw [hvv] at hnb2'
        have hqC := cursor_after hqA hnb2
        obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
        by_cases hb2 : b2 = true
        · rw [ite_eq_left hb2] at hv2
          obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
          obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
          have hiv : i6 = vc := by rw [hi6] at hvc; exact Result.ok_injective hvc
          rw [hiv] at hv2
          have hsv : sv0 = Sum.inr (mv, bk vc, f0, ls, ch1, sv) := (Result.ok_injective hv2).symm
          subst sv0; dsimp only at hrun ⊢
          simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2,
            hvr, hvc, hnb1', ite_eq_right hb1, hnb2', ite_eq_left hb2, hbk]
          change Std.bind (Result.ok (Sum.inr (self', bk vc, f0, ls, ch1, sv))) _ = Result.ok w0
          rw [bind_ok]
          exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
        · rw [ite_eq_right hb2] at hv2
          have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
          subst sv0; dsimp only at hrun ⊢
          simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2,
            hvr, hvc, hnb1', ite_eq_right hb1, hnb2', ite_eq_right hb2]
          exact (MBody.evalWith_lift_ok hrun).1
    · rw [dite_eq_right hc2] at hbrA
      obtain ⟨hv1c, hmid1c⟩ := MBody.evalWith_lift_ok hbrA
      have hqA : AllReplies (LegalReply pureClosures own) midA := hmid1c ▸ hq'
      have hc1 : c1 = ch1 := (Result.ok_injective hv1c).symm; subst c1
      obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
      have hnb2' : parse.views.ModuleViews.name_precedes self' v1 ls = .ok b2 := by
        rw [name_precedes_congr_names hnm]
        exact Leap.Host.Transfer.parse.views.ModuleViews.name_precedes_src hb hqA hnb2
      have hqC := cursor_after hqA hnb2
      obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
      by_cases hb2 : b2 = true
      · rw [ite_eq_left hb2] at hv2
        obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
        obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
        have hiv : i6 = v1 := by rw [hi6] at hv1; exact Result.ok_injective hv1
        rw [hiv] at hv2
        have hsv : sv0 = Sum.inr (mv, bk v1, f0, ls, ch1, sv) := (Result.ok_injective hv2).symm
        subst sv0; dsimp only at hrun ⊢
        simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_right hc2,
          hv1, hnb2', ite_eq_left hb2, hbk]
        change Std.bind (Result.ok (Sum.inr (self', bk v1, f0, ls, ch1, sv))) _ = Result.ok w0
        rw [bind_ok]
        exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
      · rw [ite_eq_right hb2] at hv2
        have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
        subst sv0; dsimp only at hrun ⊢
        simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_right hc2,
          hv1, hnb2', ite_eq_right hb2]
        exact (MBody.evalWith_lift_ok hrun).1
  · rw [dite_eq_right hc] at hbr
    obtain ⟨hv, _⟩ := MBody.evalWith_lift_ok hbr
    have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
    subst sv0; dsimp only at hrun ⊢
    simp only [bind_ok, ite_eq_right hc]
    exact (MBody.evalWith_lift_ok hrun).1

private theorem pop_ready_packed_src
    {self self' : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hnm : self'.names = self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option Usize × alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.pop_ready self ready).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.pop_ready self ready).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.pop_ready self' ready = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.pop_ready.eq_body] at h
  unfold parse.views.ModuleViews.pop_ready
  obtain ⟨e1, he1, h⟩ := body_bind_lift_ok h
  rw [he1, bind_ok]
  by_cases hc : e1 = true
  · replace h := (body_dite_pos hc).symm.trans h
    rw [ite_eq_left hc]; exact (body_lift_ok h).1
  · replace h := (body_dite_neg hc).symm.trans h
    rw [ite_eq_right hc]
    obtain ⟨f1, hf1, h⟩ := body_bind_lift_ok h
    obtain ⟨pp, hpp, h⟩ := body_bind_lift_ok h
    obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
    rw [hf1, bind_ok, hpp, bind_ok]
    change Std.bind (core.option.Option.expect pp.1 (toStr "the ready heap is nonempty")) _ = Result.ok r
    rw [hm1, bind_ok]
    obtain ⟨e2, he2, h⟩ := body_bind_lift_ok h
    rw [he2, bind_ok]
    by_cases hc2 : e2 = true
    · replace h := (body_dite_pos hc2).symm.trans h
      rw [ite_eq_left hc2]; exact (body_lift_ok h).1
    · replace h := (body_dite_neg hc2).symm.trans h
      rw [ite_eq_right hc2]
      obtain ⟨lp, _, hloop, h⟩ := body_bind_ok h
      rw [pop_ready_loop_packed_src hb hnm hq hloop, bind_ok]
      exact (body_lift_ok h).1

private theorem canonical_ranks_loop0_packed_src
    {mv mv' : parse.views.ModuleViews} {current : Usize} {closure : alloc.vec.Vec U64}
    {indegree : alloc.vec.Vec Usize} {dependents : alloc.vec.Vec (alloc.vec.Vec Usize)}
    {ready : alloc.vec.Vec Usize} {idx : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize}
    (hn : FlatBaseOK GetKind.ArcStr.kind.record mv.names)
    (hnm : mv'.names = mv.names) (hpar : mv'.parents = mv.parents)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop0
        mv current closure indegree dependents ready idx).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop0
        mv current closure indegree dependents ready idx).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.canonical_ranks_loop0 mv' current closure indegree dependents ready idx = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop0.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : parse.views.ModuleViews × Usize × alloc.vec.Vec U64 × alloc.vec.Vec Usize ×
        alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize × Usize)
      start out finish =>
      (∃ used, start = used ++ finish) ∧
      (p.1 = mv → AllReplies (LegalReply pureClosures own) start →
        parse.views.ModuleViews.canonical_ranks_loop0 mv' p.2.1 p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = .ok out))
    _ ?_ () (mv, current, closure, indegree, dependents, ready, idx) q r rest h).2 rfl hq
  intro _ ⟨views, cur, bits, degrees, deps, heap, index⟩ callCore ih start out finish run
  have callPrefix := fun j args before value after hc => (ih j args before value after hc).1
  refine ⟨member_prefix callPrefix _ _ run, ?_⟩
  rintro rfl legal
  rw [Kernel.parse.views.ModuleViews.canonical_ranks_loop0.eq_def]
  dsimp only at run ⊢
  by_cases inRange : index ≤ cur
  · rw [dite_eq_left inRange] at run; rw [ite_eq_left inRange]
    obtain ⟨wIdx, hwIdx, run⟩ := bind_lift_ok run
    obtain ⟨word, hword, run⟩ := bind_lift_ok run
    obtain ⟨sh, hsh, run⟩ := bind_lift_ok run
    obtain ⟨bit, hbit, run⟩ := bind_lift_ok run
    obtain ⟨masked, hmasked, run⟩ := bind_lift_ok run
    rw [hwIdx, bind_ok, hword, bind_ok, hsh, bind_ok, hbit, bind_ok, hmasked, bind_ok]
    obtain ⟨updated, nextCursor, updateRun, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, consumed⟩ := member_prefix callPrefix _ _ updateRun
    have legalNext := allReplies_suffix (consumed ▸ legal)
    let advance (state : alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize) :=
      do
        let (degrees', deps', heap') := state
        let next ← lift (index.wrapping_add 1#usize)
        Kernel.parse.views.ModuleViews.canonical_ranks_loop0 mv' cur bits degrees' deps' heap' next
    change Std.bind _ advance = Result.ok out
    refine Eq.trans (congrArg (fun value => Std.bind value advance) (show _ = Result.ok updated from ?_)) ?_
    · by_cases present : (masked != 0#u64) = true
      · rw [dite_eq_left present] at updateRun; rw [ite_eq_left present]
        obtain ⟨parents, _, readRun, updateRun⟩ := bind_body_ok updateRun
        have parentsEq : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.vec.VecU32.Insts.Leap_kernelStoragePageRecord mv'.parents index = .ok parents := by
          rw [hpar]
          have h0 := Leap.Host.Accessors.baseIndex_of_panic .VecU32 decode_panic_VecU32 legal readRun
          dsimp only [GetKind.kind] at h0; exact h0
        have legalRead := cursor_after legal readRun
        obtain ⟨deref, derefEq, updateRun⟩ := bind_lift_ok updateRun
        obtain ⟨added, addedEq, updateRun⟩ := bind_lift_ok updateRun
        obtain ⟨degMut, degMutEq, updateRun⟩ := bind_lift_ok updateRun
        obtain ⟨degree, degreeEq, updateRun⟩ := bind_lift_ok updateRun
        rw [parentsEq, bind_ok, derefEq, bind_ok]
        change Std.bind (Kernel.parse.views.add_dependents deref.1 parents.deref index) _ = Result.ok updated
        rw [addedEq, bind_ok, degMutEq, bind_ok]
        change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize)
          (degMut.2 parents.len) index) _ = Result.ok updated
        rw [degreeEq, bind_ok]
        obtain ⟨heapUpdate, _, heapRun, updateRun⟩ := MBody.evalWith_bind_ok updateRun
        let pack (state : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize) :=
          let (deps', heap') := state
          Result.ok (degMut.2 parents.len, deps', heap')
        change Std.bind _ pack = Result.ok updated
        refine Eq.trans (congrArg (fun value => Std.bind value pack) (show _ = Result.ok heapUpdate from ?_)) ?_
        · by_cases zero : degree = 0#usize
          · rw [dite_eq_left zero] at heapRun; rw [ite_eq_left zero]
            obtain ⟨heap', _, pushRun, heapRun⟩ := bind_body_ok heapRun
            rw [push_ready_packed_src hn hnm legalRead pushRun, bind_ok]
            exact (MBody.evalWith_lift_ok heapRun).1
          · rw [dite_eq_right zero] at heapRun; rw [ite_eq_right zero]
            exact (MBody.evalWith_lift_ok heapRun).1
        · rw [bind_ok]; exact (MBody.evalWith_lift_ok updateRun).1
      · rw [dite_eq_right present] at updateRun; rw [ite_eq_right present]
        exact (MBody.evalWith_lift_ok updateRun).1
    · rw [bind_ok]
      obtain ⟨degrees', deps', heap'⟩ := updated
      obtain ⟨nextIndex, nextIndexEq, run⟩ := bind_lift_ok run
      change Std.bind (lift (index.wrapping_add 1#usize)) _ = Result.ok out
      rw [nextIndexEq, bind_ok]
      exact (ih () (views, cur, bits, degrees', deps', heap', nextIndex) nextCursor out finish
        (MBody.evalWith_call_ok run)).2 rfl legalNext
  · rw [dite_eq_right inRange] at run; rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok run).1

private theorem canonical_ranks_loop1_packed_src
    {ready : alloc.vec.Vec Usize} {mv mv' : parse.views.ModuleViews} {indegree : alloc.vec.Vec Usize}
    {dependents : alloc.vec.Vec (alloc.vec.Vec Usize)} {ranks : alloc.vec.Vec Usize} {rank : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record mv.names)
    (hnm : mv'.names = mv.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop1
        ready mv indegree dependents ranks rank).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop1
        ready mv indegree dependents ranks rank).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.canonical_ranks_loop1 ready mv' indegree dependents ranks rank = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop1.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : alloc.vec.Vec Usize × parse.views.ModuleViews × alloc.vec.Vec Usize ×
        alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize × Usize) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (p.2.1 = mv → AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.canonical_ranks_loop1 p.1 mv' p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = .ok w))
    _ ?_ () (ready, mv, indegree, dependents, ranks, rank) q r rest h).2 rfl hq
  intro _ ⟨rd, mvv, ig, dp, rk, rn⟩ callCore hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  rintro rfl hq'
  dsimp only at hrun ⊢
  rw [parse.views.ModuleViews.canonical_ranks_loop1]
  obtain ⟨pr, midP, hpop, hrun⟩ := bind_body_ok hrun
  have hpop' := pop_ready_packed_src hb hnm hq' hpop
  have hqP := cursor_after hq' hpop
  obtain ⟨ao, ar⟩ := pr
  change Std.bind (parse.views.ModuleViews.pop_ready mv' rd) _ = Result.ok w0
  rw [hpop', bind_ok]
  cases ao with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some val =>
    obtain ⟨⟨v1, bk1⟩, hm1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a2, h2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a3, h3, hrun⟩ := bind_lift_ok hrun
    obtain ⟨⟨s1, bk4⟩, h4, hrun⟩ := bind_lift_ok hrun
    obtain ⟨⟨bd1, bd2⟩, midB, hrel, hrun⟩ := bind_body_ok hrun
    have hrel' := release_dependents_packed_src hb hnm hqP hrel
    have hqB := cursor_after hqP hrel
    simp only [Aeneas.Std.uncurry_apply_pair, hm1, h2, h3, h4, hrel', bind_ok]
    exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hqB

private theorem canonical_ranks_packed_src {self self' : parse.views.ModuleViews}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize}
    (hn : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hc : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hcur : self'.current = self.current) (hclo : self'.closures = self.closures)
    (hnm : self'.names = self.names) (hpar : self'.parents = self.parents)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks self).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks self).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.canonical_ranks self' = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks.eq_body] at h
  unfold parse.views.ModuleViews.canonical_ranks
  rw [hcur, hclo]
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨cur, hcur0, h⟩ := body_bind_lift_ok h
  obtain ⟨clo, mid1, hclo0, h⟩ := body_bind_ok h
  have hclo' := Leap.Host.Transfer.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src .VecU64 hc hq hclo0
  change storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
    alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord _ _ = .ok clo at hclo'
  have hq1 := cursor_after hq hclo0
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨ind, hind, h⟩ := body_bind_lift_ok h
  obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
  obtain ⟨dep, hdep, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨ind1, dep1, ready⟩, mid2, h0, h⟩ := body_bind_ok h
  have h0' := canonical_ranks_loop0_packed_src hn hnm hpar hq1 h0
  have hq2 := cursor_after hq1 h0
  obtain ⟨i3, hi3, h⟩ := body_bind_lift_ok h
  obtain ⟨rks, hrks, h⟩ := body_bind_lift_ok h
  have h1' := canonical_ranks_loop1_packed_src hn hnm hq2 h
  have hi2Eq : i2 = i1 := Result.ok_injective (hi2.symm.trans hi1)
  have hi3Eq : i3 = i1 := Result.ok_injective (hi3.symm.trans hi1)
  subst hi2Eq; subst hi3Eq
  rw [hi, bind_ok, hcur0, bind_ok, hclo', bind_ok, hi1, bind_ok, hind, bind_ok,
    bind_ok, hdep, bind_ok, h0', bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, hrks]
  exact h1'

private theorem select_loop_packed_src
    {mv mv' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {display : U32} {ranks : Option (alloc.vec.Vec Usize)}
    {copies : alloc.vec.Vec U32} {chosen : Option U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × Option (alloc.vec.Vec Usize)}
    (hwP : ArenaWF t.scope.packed) (hwE : ArenaWF t.scope.extra)
    (hwLA : ArenaWF t.scope.level_args) (hwN : ArenaWF t.scope.nats) (hwS : ArenaWF t.scope.strs)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hn : FlatBaseOK GetKind.ArcStr.kind.record mv.names)
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hcur : mv'.current = mv.current) (hown : mv'.owners = mv.owners)
    (hclo : mv'.closures = mv.closures) (hnm : mv'.names = mv.names) (hpar : mv'.parents = mv.parents)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.select_loop mv t ev display ranks copies chosen i).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.select_loop mv t ev display ranks copies chosen i).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.select_loop mv' t ev display ranks copies chosen i = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.select_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : parse.views.ModuleViews × term.Terms × env.Environment × U32 ×
        Option (alloc.vec.Vec Usize) × alloc.vec.Vec U32 × Option U32 × Usize) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (p.1 = mv → p.2.1 = t → p.2.2.1 = ev →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.select_loop mv' p.2.1 p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 = .ok w))
    _ ?_ () (mv, t, ev, display, ranks, copies, chosen, i) q r rest h).2 rfl rfl rfl hq
  intro _ ⟨mv0, t0, ev0, disp0, rks0, cps0, ch0, i0⟩ cc hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  rintro rfl rfl rfl hq0
  rw [parse.views.ModuleViews.select_loop]
  dsimp only at hrun ⊢
  by_cases hlt : i0 < cps0.len
  · rw [dite_eq_left hlt] at hrun; rw [ite_eq_left hlt]
    obtain ⟨c, hc0, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨b, mid1, hvis, hrun⟩ := bind_body_ok hrun
    have hvis' : parse.views.ModuleViews.visible mv' c = .ok b := by
      rw [visible_congr_fields hcur hown hclo]
      exact Leap.Host.Transfer.parse.views.ModuleViews.visible_src (fun _ _ => hc) hq0 hvis
    have hq1 := cursor_after hq0 hvis
    rw [hc0, bind_ok, hi2, bind_ok, hvis', bind_ok]
    by_cases hb : b = true
    · rw [dite_eq_left hb] at hrun; rw [ite_eq_left hb]
      cases ch0 with
      | none =>
        exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl rfl rfl hq1
      | some prev =>
        dsimp only at hrun ⊢
        obtain ⟨b1, mid2, hs1, hrun⟩ := bind_body_ok hrun
        have hs1' := subsumes_packed_src hwP hwE hwLA hwN hwS hfmD hnames hq1 hs1
        have hq2 := cursor_after hq1 hs1
        rw [hs1', bind_ok]
        by_cases hb1 : b1 = true
        · rw [dite_eq_left hb1] at hrun; rw [ite_eq_left hb1]
          obtain ⟨b2, mid3, hs2, hrun⟩ := bind_body_ok hrun
          have hs2' := subsumes_packed_src hwP hwE hwLA hwN hwS hfmD hnames hq2 hs2
          have hq3 := cursor_after hq2 hs2
          rw [hs2', bind_ok]
          by_cases hb2 : b2 = true
          · rw [dite_eq_left hb2] at hrun; rw [ite_eq_left hb2]
            obtain ⟨rks1, mid4, hrk, hrun⟩ := MBody.evalWith_bind_ok hrun
            obtain ⟨_, hused4⟩ := member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrk
            have hq4 := allReplies_suffix (hused4 ▸ hq3)
            have hrkEq : (if core.option.Option.is_none rks0 = true then do
                let v ← parse.views.ModuleViews.canonical_ranks mv'
                Result.ok (some v)
              else Result.ok rks0) = Result.ok rks1 := by
              by_cases hnone : core.option.Option.is_none rks0 = true
              · rw [dite_eq_left hnone] at hrk; rw [ite_eq_left hnone]
                obtain ⟨v, _, hcr, hrk⟩ := bind_body_ok hrk
                rw [canonical_ranks_packed_src hn hc hcur hclo hnm hpar hq3 hcr, bind_ok]
                exact (MBody.evalWith_lift_ok hrk).1
              · rw [dite_eq_right hnone] at hrk; rw [ite_eq_right hnone]
                exact (MBody.evalWith_lift_ok hrk).1
            rw [hrkEq, bind_ok]
            obtain ⟨o, ho, hrun⟩ := bind_lift_ok hrun
            obtain ⟨rks2, hrks2, hrun⟩ := bind_lift_ok hrun
            obtain ⟨i3, hi3, hrun⟩ := bind_lift_ok hrun
            obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
            have hi3' : parse.views.ModuleViews.select.closure.Insts.CoreOpsFunctionFnTupleU32Usize.call
                (mv', rks2) c = .ok i3 := by
              unfold parse.views.ModuleViews.select.closure.Insts.CoreOpsFunctionFnTupleU32Usize.call at hi3 ⊢
              simpa [hown] using hi3
            have hi4' : parse.views.ModuleViews.select.closure.Insts.CoreOpsFunctionFnTupleU32Usize.call
                (mv', rks2) prev = .ok i4 := by
              unfold parse.views.ModuleViews.select.closure.Insts.CoreOpsFunctionFnTupleU32Usize.call at hi4 ⊢
              simpa [hown] using hi4
            rw [ho, bind_ok, hrks2, bind_ok, hi3', bind_ok, hi4', bind_ok]
            by_cases hgt : i3 > i4
            · rw [dite_eq_left hgt] at hrun; rw [ite_eq_left hgt]
              exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl rfl rfl hq4
            · rw [dite_eq_right hgt] at hrun; rw [ite_eq_right hgt]
              exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl rfl rfl hq4
          · rw [dite_eq_right hb2] at hrun; rw [ite_eq_right hb2]
            exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl rfl rfl hq3
        · rw [dite_eq_right hb1] at hrun; rw [ite_eq_right hb1]
          obtain ⟨b2, mid3, hs2, hrun⟩ := bind_body_ok hrun
          have hs2' := subsumes_packed_src hwP hwE hwLA hwN hwS hfmD hnames hq2 hs2
          have hq3 := cursor_after hq2 hs2
          rw [hs2', bind_ok]
          by_cases hb2 : b2 = true
          · rw [dite_eq_left hb2] at hrun; rw [ite_eq_left hb2]
            exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl rfl rfl hq3
          · rw [dite_eq_right hb2] at hrun; rw [ite_eq_right hb2]
            obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
            unfold env.Environment.impl.names at ha
            cases Result.ok_injective ha
            obtain ⟨i3, hi3, hrun⟩ := bind_lift_ok hrun
            obtain ⟨args, _, hidx, hrun⟩ := bind_body_ok hrun
            have hidx' := Leap.Host.Accessors.arena_index_transfer .ArcStr hnames.base hq3 hidx
            change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord _ _ = .ok args at hidx'
            unfold env.Environment.impl.names
            rw [bind_ok, hi3, bind_ok, hidx', bind_ok]
            exact (MBody.evalWith_lift_ok hrun).1
    · rw [dite_eq_right hb] at hrun; rw [ite_eq_right hb]
      exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl rfl rfl hq1
  · rw [dite_eq_right hlt] at hrun; rw [ite_eq_right hlt]
    exact (MBody.evalWith_lift_ok hrun).1

private theorem select_packed_src
    {self self' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {display : U32} {ranks : Option (alloc.vec.Vec Usize)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × Option (alloc.vec.Vec Usize)}
    (hwP : ArenaWF t.scope.packed) (hwE : ArenaWF t.scope.extra)
    (hwLA : ArenaWF t.scope.level_args) (hwN : ArenaWF t.scope.nats) (hwS : ArenaWF t.scope.strs)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hn : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hc : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hcur : self'.current = self.current) (hown : self'.owners = self.owners)
    (hclo : self'.closures = self.closures) (hnm : self'.names = self.names)
    (hpar : self'.parents = self.parents) (hcop : self'.copies = self.copies)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.select self t ev display ranks).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.select self t ev display ranks).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.select self' t ev display ranks = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.select.eq_body] at h
  unfold parse.views.ModuleViews.select
  rw [hcop]
  obtain ⟨cps, mid1, hcp, h⟩ := body_bind_ok h
  have hcp' := mapIndex_panic_PairU32VecU32 hq hcp
  have hq1 := cursor_after hq hcp
  rw [hcp', bind_ok]
  exact select_loop_packed_src hwP hwE hwLA hwN hwS hfmD hnames hn hc hcur hown hclo hnm hpar hq1 h

private def ghostSelectAllRes (ordG : storage.Map (alloc.sync.Arc Str) U32)
    (w : (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.views.ModuleViews) ⊕
         (parse.views.ModuleViews × storage.Map U32 U32)) :
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.views.ModuleViews) ⊕
      (parse.views.ModuleViews × storage.Map U32 U32) :=
  match w with
  | Sum.inl (res, mv) => Sum.inl (res, { mv with ordinals_by_name := ordG })
  | Sum.inr (mv, loc') => Sum.inr ({ mv with ordinals_by_name := ordG }, loc')

private def selectAllResMv
    (w : (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.views.ModuleViews) ⊕
         (parse.views.ModuleViews × storage.Map U32 U32)) : parse.views.ModuleViews :=
  match w with
  | Sum.inl (_, mv) => mv
  | Sum.inr (mv, _) => mv

private theorem select_all_loop_ghost_src
    {self : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {loc : storage.Map U32 U32} {i : Usize} {ranks : Option (alloc.vec.Vec Usize)}
    {ordG : storage.Map (alloc.sync.Arc Str) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.views.ModuleViews) ⊕
         (parse.views.ModuleViews × storage.Map U32 U32)}
    (hwP : ArenaWF t.scope.packed) (hwE : ArenaWF t.scope.extra)
    (hwLA : ArenaWF t.scope.level_args) (hwN : ArenaWF t.scope.nats) (hwS : ArenaWF t.scope.strs)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hn : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hc : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hrepFlat : FlatBaseOK GetKind.U32.kind.record self.repeated)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.select_all_loop self t ev loc i ranks).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.select_all_loop self t ev loc i ranks).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.select_all_loop { self with ordinals_by_name := ordG } t ev loc i ranks =
      .ok (ghostSelectAllRes ordG r) ∧
    selectAllResMv r = self := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.select_all_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : parse.views.ModuleViews × term.Terms × env.Environment ×
        storage.Map U32 U32 × Usize × Option (alloc.vec.Vec Usize)) q
      (w : (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.views.ModuleViews) ⊕
           (parse.views.ModuleViews × storage.Map U32 U32)) mid =>
      (∃ used, q = used ++ mid) ∧
      (p.1 = self → p.2.1 = t → p.2.2.1 = ev →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.select_all_loop { self with ordinals_by_name := ordG } t ev
          p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
          .ok (ghostSelectAllRes ordG w) ∧
        selectAllResMv w = self))
    _ ?_ () (self, t, ev, loc, i, ranks) q r rest h).2 rfl rfl rfl hq
  intro _ ⟨mv0, t0, ev0, loc0, i0, rks0⟩ cc hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  intro hmv0 ht0 hev0 hq0
  dsimp only at hmv0 ht0 hev0
  subst mv0; subst t0; subst ev0
  dsimp only at hrun ⊢
  obtain ⟨lenR, hlenR, hrun⟩ := bind_lift_ok hrun
  have hlenEq : lenR = self.repeated.len := by
    unfold storage.Base.impl.len at hlenR; exact (Result.ok_injective hlenR).symm
  rw [hlenEq] at hrun
  by_cases hlt : i0 < self.repeated.len
  · rw [dite_eq_left hlt] at hrun
    obtain ⟨disp, mid1, hdisp, hrun⟩ := bind_body_ok hrun
    have hdispSrc : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
        U32.Insts.Leap_kernelStoragePageRecord self.repeated i0 = .ok disp :=
      Leap.Host.Transfer.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src .U32 hrepFlat hq0 hdisp
    have hq1 := cursor_after hq0 hdisp
    obtain ⟨⟨rSel, rks1⟩, mid2, hsel, hrun⟩ := bind_body_ok hrun
    have hselGhost : parse.views.ModuleViews.select { self with ordinals_by_name := ordG } t ev disp rks0 =
        .ok (rSel, rks1) :=
      select_packed_src hwP hwE hwLA hwN hwS hfmD hnames hn hc rfl rfl rfl rfl rfl rfl hq1 hsel
    have hq2 := cursor_after hq1 hsel
    cases rSel with
    | Err e =>
      have hwEq : w0 = Sum.inl (.Err e, self) := (Result.ok_injective (MBody.evalWith_lift_ok hrun).1).symm
      subst hwEq
      refine ⟨?_, rfl⟩
      rw [parse.views.ModuleViews.select_all_loop]
      have hlenCall : storage.Base.impl.len self.repeated = .ok self.repeated.len := rfl
      rw [hlenCall, bind_ok, ite_eq_left hlt, hdispSrc, bind_ok, hselGhost, bind_ok]
      rfl
    | Ok val =>
      obtain ⟨loc1, mid3, hloc, hrun⟩ := MBody.evalWith_bind_ok hrun
      obtain ⟨_, hused3⟩ := member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hloc
      have hq3 := allReplies_suffix (hused3 ▸ hq2)
      have hlocEq : (match val with
          | none => Result.ok loc0
          | some chosen =>
            if (chosen != disp) = true then
              storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                PairU32U32.Insts.Leap_kernelStoragePageRecord loc0 disp chosen
            else Result.ok loc0) = Result.ok loc1 := by
        cases val with
        | none => exact (MBody.evalWith_lift_ok hloc).1
        | some chosen =>
          dsimp only at hloc ⊢
          by_cases hne : (chosen != disp) = true
          · rw [dite_eq_left hne] at hloc; rw [ite_eq_left hne]
            exact Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32 hq2 (MBody.evalWith_ofBody_ok hloc)
          · rw [dite_eq_right hne] at hloc; rw [ite_eq_right hne]
            exact (MBody.evalWith_lift_ok hloc).1
      obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
      have hrec := (hcall () (self, t, ev, loc1, i2, rks1) mid3 w0 mid0
        (MBody.evalWith_call_ok hrun)).2 rfl rfl rfl hq3
      refine ⟨?_, hrec.2⟩
      rw [parse.views.ModuleViews.select_all_loop]
      have hlenCall : storage.Base.impl.len self.repeated = .ok self.repeated.len := rfl
      rw [hlenCall, bind_ok, ite_eq_left hlt]
      simp only [hdispSrc, hselGhost, bind_ok, Std.uncurry_apply_pair]
      cases val <;> (dsimp only at hlocEq ⊢; rw [hlocEq, bind_ok, hi2, bind_ok]; exact hrec.1)
  · rw [dite_eq_right hlt] at hrun
    have hwEq : w0 = Sum.inr (self, loc0) := (Result.ok_injective (MBody.evalWith_lift_ok hrun).1).symm
    subst hwEq
    refine ⟨?_, rfl⟩
    rw [parse.views.ModuleViews.select_all_loop]
    have hlenCall : storage.Base.impl.len self.repeated = .ok self.repeated.len := rfl
    rw [hlenCall, bind_ok, ite_eq_right hlt]
    rfl

private theorem select_all_ghost_src
    {self out : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {ordG : storage.Map (alloc.sync.Arc Str) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwP : ArenaWF t.scope.packed) (hwE : ArenaWF t.scope.extra)
    (hwLA : ArenaWF t.scope.level_args) (hwN : ArenaWF t.scope.nats) (hwS : ArenaWF t.scope.strs)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hn : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hc : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hrepFlat : FlatBaseOK GetKind.U32.kind.record self.repeated)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.select_all self t ev).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.select_all self t ev).entry q = .ok ((r, out), rest)) :
    out.ordinals_by_name = self.ordinals_by_name ∧
    out.repeated = self.repeated ∧
    parse.views.ModuleViews.select_all { self with ordinals_by_name := ordG } t ev =
      .ok (r, { out with ordinals_by_name := ordG }) := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.select_all.eq_body] at h
  obtain ⟨loc0, hloc0, h⟩ := body_bind_lift_ok h
  obtain ⟨sRes, _, hloop, h⟩ := body_bind_ok h
  have hspec0 := select_all_loop_ghost_src (ordG := ordG) hwP hwE hwLA hwN hwS hfmD hnames hn hc hrepFlat hq hloop
  have htail := (body_lift_ok h).1
  refine ⟨?_, ?_, ?_⟩
  · cases sRes with
    | inl p =>
      obtain ⟨r0, out0⟩ := p
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
      exact congrArg (·.ordinals_by_name) hspec0.2
    | inr p =>
      obtain ⟨mv, loc1⟩ := p
      have hmvEq : mv = self := hspec0.2; subst hmvEq
      dsimp only at htail
      obtain ⟨lenL, _, htail⟩ := bind_eq_ok htail
      split at htail
      · obtain ⟨_, _, htail⟩ := bind_eq_ok htail
        obtain ⟨_, _, htail⟩ := bind_eq_ok htail
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective htail)
        rw [← hout]
      · obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective htail)
        rw [← hout]
  · cases sRes with
    | inl p =>
      obtain ⟨r0, out0⟩ := p
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
      exact congrArg (·.repeated) hspec0.2
    | inr p =>
      obtain ⟨mv, loc1⟩ := p
      have hmvEq : mv = self := hspec0.2; subst hmvEq
      dsimp only at htail
      obtain ⟨lenL, _, htail⟩ := bind_eq_ok htail
      split at htail
      · obtain ⟨_, _, htail⟩ := bind_eq_ok htail
        obtain ⟨_, _, htail⟩ := bind_eq_ok htail
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective htail)
        rw [← hout]
      · obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective htail)
        rw [← hout]
  · unfold parse.views.ModuleViews.select_all
    rw [hloc0, bind_ok, hspec0.1, bind_ok]
    cases sRes with
    | inl p =>
      obtain ⟨r0, out0⟩ := p
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
      rfl
    | inr p =>
      obtain ⟨mv, loc1⟩ := p
      have hmvEq : mv = self := hspec0.2; subst hmvEq
      dsimp only [ghostSelectAllRes]
      simp only [Aeneas.Std.uncurry_apply_pair] at htail ⊢
      obtain ⟨lenL, hlenL, htail⟩ := bind_eq_ok htail
      rw [hlenL, bind_ok]
      by_cases hne : (lenL != 0#usize) = true
      · rw [ite_eq_left hne] at htail ⊢
        obtain ⟨o, ho, htail⟩ := bind_eq_ok htail
        obtain ⟨i1, hi1, htail⟩ := bind_eq_ok htail
        rw [ho, bind_ok, hi1, bind_ok]
        obtain ⟨hr, hout⟩ := Prod.mk.inj (Result.ok_injective htail)
        rw [← hr, ← hout]
      · rw [ite_eq_right hne] at htail ⊢
        obtain ⟨hr, hout⟩ := Prod.mk.inj (Result.ok_injective htail)
        rw [← hr, ← hout]

private theorem rollback_views_packed_src {own : Option InputId} {q rest : Cursor pureSignature}
    {views out saved : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark}
    (hp : ViewPrefixes saved views)
    (hmClo : mark.closures = saved.closures.len)
    (hmRep : mark.repeated = saved.repeated.len)
    (hwP : ArenaWF t.scope.packed) (hwE : ArenaWF t.scope.extra)
    (hwLA : ArenaWF t.scope.level_args) (hwN : ArenaWF t.scope.nats) (hwS : ArenaWF t.scope.strs)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hn : FlatBaseOK GetKind.ArcStr.kind.record saved.names)
    (hc : FlatBaseOK GetKind.VecU64.kind.record saved.closures)
    (hrepFlat : FlatBaseOK GetKind.U32.kind.record saved.repeated)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (run : let b := Twin.Body.Kernel.parse.views.ModuleViews.rollback views t ev mark
      b.eval b.entry q = .ok (out, rest)) :
    parse.views.ModuleViews.rollback views t ev mark = .ok out ∧
    out.closures = saved.closures ∧ out.«local».flat = none := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.views.ModuleViews.rollback.eq_body] at run
  unfold parse.views.ModuleViews.rollback
  obtain ⟨m, hm, run⟩ := body_bind_lift_ok run; rw [hm, bind_ok]
  obtain ⟨m1, hm1, run⟩ := body_bind_lift_ok run; rw [hm1, bind_ok]
  obtain ⟨m2, hm2, run⟩ := body_bind_lift_ok run; rw [hm2, bind_ok]
  obtain ⟨om, hom, run⟩ := body_bind_lift_ok run; rw [hom, bind_ok]
  obtain ⟨m3, hm3, run⟩ := body_bind_lift_ok run; rw [hm3, bind_ok]
  obtain ⟨m4, hm4, run⟩ := body_bind_lift_ok run; rw [hm4, bind_ok]
  obtain ⟨b, hb, run⟩ := body_bind_lift_ok run; rw [hb, bind_ok]
  obtain ⟨b1, hb1, run⟩ := body_bind_lift_ok run; rw [hb1, bind_ok]
  obtain ⟨b2, hb2, run⟩ := body_bind_lift_ok run; rw [hb2, bind_ok]
  obtain ⟨b3, hb3, run⟩ := body_bind_lift_ok run; rw [hb3, bind_ok]
  obtain ⟨b4, hb4, run⟩ := body_bind_lift_ok run; rw [hb4, bind_ok]
  obtain ⟨v, hv, run⟩ := body_bind_lift_ok run; rw [hv, bind_ok]
  obtain ⟨⟨owners, natives, undo⟩, journal, run⟩ := body_bind_lift_ok run
  simp only [journal, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨⟨imports, partials, visibility⟩, lists, run⟩ := body_bind_lift_ok run
  simp only [lists, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨cleared, clear, run⟩ := body_bind_lift_ok run
  rw [clear, bind_ok]
  have hbEq : b = saved.closures := base_truncate_restore hp.closures (hmClo ▸ hb)
  have hb2Eq : b2 = saved.names := base_truncate_restore hp.names ((hmClo.trans hp.lengths.1.symm) ▸ hb2)
  have hb4Eq : b4 = saved.repeated := base_truncate_restore hp.repeated (hmRep ▸ hb4)
  have hclInfo := clear_view_closures_local clear
  have hclClo : cleared.closures = saved.closures := hclInfo.2.1.trans hbEq
  have hclNam : cleared.names = saved.names := hclInfo.2.2.1.trans hb2Eq
  have hclRep : cleared.repeated = saved.repeated := hclInfo.2.2.2.1.trans hb4Eq
  have hclLoc : cleared.«local».flat = none := hclInfo.2.2.2.2
  by_cases hcur : core.option.Option.is_some cleared.current = true
  · rw [ite_eq_left hcur]
    have run' := (body_dite_pos hcur).symm.trans run
    obtain ⟨⟨rSel, outSel⟩, _, hselRun, run'⟩ := body_bind_ok run'
    have hselSpec := select_all_ghost_src (ordG := cleared.ordinals_by_name)
      hwP hwE hwLA hwN hwS hfmD hnames (hclNam ▸ hn) (hclClo ▸ hc) (hclRep ▸ hrepFlat) hq hselRun
    have hselSrc : parse.views.ModuleViews.select_all cleared t ev = .ok (rSel, outSel) := by
      have hclEq : { cleared with ordinals_by_name := cleared.ordinals_by_name } = cleared := by
        cases cleared; rfl
      have houtEq1 : { outSel with ordinals_by_name := cleared.ordinals_by_name } = outSel := by
        cases outSel; dsimp only at hselSpec ⊢; rw [hselSpec.1]
      have h := hselSpec.2.2
      rw [hclEq, houtEq1] at h
      exact h
    obtain ⟨_, hexp, hout⟩ := bind_eq_ok (body_lift_ok run').1
    have houtEq : outSel = out := Result.ok_injective hout
    subst houtEq
    have hrOk : rSel = .Ok () := by
      cases rSel with
      | Ok u => cases u; rfl
      | Err e => simp [core.result.Result.expect] at hexp
    obtain ⟨houtShape, houtLoc⟩ := (EnterViewProof.select_all_full hselSrc).2 hrOk
    refine ⟨?_, by rw [houtShape]; exact hclClo, houtLoc.1⟩
    simp only [hselSrc, bind_ok, Aeneas.Std.uncurry_apply_pair, hexp]
  · rw [ite_eq_right hcur]
    have hout : cleared = out := Result.ok_injective (body_lift_ok ((body_dite_neg hcur).symm.trans run)).1
    subst hout
    exact ⟨rfl, hclClo, hclLoc⟩

/-- Packed Twin-to-source transfer for `parse.transaction.Input.rollback` on any saved mark
(both idle and active views). -/
theorem rollback_body_packed_src {o : Option InputId} {used rest : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl} {ctr : Nat}
    {m : SavedMark} {srest : List SavedMark} {mk : Model.Mark} {ms : List Model.Mark}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hm : RepMarksM s k ⟨rows, m :: srest⟩ ctr)
    (hkm : k.marks = mk :: ms)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) (used ++ rest))
    (hrun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp) used rest (r, s')) :
    parse.transaction.Input.rollback s m.cp = .ok (r, s') := by
  change (Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp).eval
    (Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.rollback.eq_body] at hrun
  unfold parse.transaction.Input.rollback
  obtain ⟨ro, howns, hrun⟩ := body_bind_lift_ok hrun
  rw [howns, bind_ok]
  cases ro with
  | Err e => exact (body_lift_ok hrun).1
  | Ok u =>
    cases u
    obtain ⟨jobs, jobsClear, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨cleared, cachesClear, hrun⟩ := body_bind_lift_ok hrun
    have clearedShape : cleared = { s with
        jobs := jobs, stores := cleared.stores, package_verdicts := cleared.package_verdicts } := by
      unfold parse.transaction.Input.clear_checking_stores at cachesClear
      obtain ⟨_, _, out⟩ := bind_eq_ok cachesClear
      obtain ⟨_, _, out⟩ := bind_eq_ok out
      cases Result.ok_injective out; rfl
    have termsEq : cleared.t = s.t := by rw [clearedShape]
    obtain ⟨frozen, _, freeze, hrun⟩ := body_bind_ok hrun
    have frozenRun := freeze
    rw [termsEq] at frozenRun
    have frozenSource : term.Terms.freeze s.t = .ok frozen := terms_freeze_packed_src hp hq frozenRun
    obtain ⟨frozenPhysical, _, hfrozenPre⟩ := terms_freeze_phys_frame hp.terms.phys hp.termNames frozenSource
    have frozenMapFlat : frozen.u.map.base.flat = s.t.u.map.base.flat :=
      Layered.Session.terms_freeze_map_flat frozenSource
    have frozenLevelsOK : ∀ fm, frozen.u.map.base.flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      fun fm hfm => (hp.levelMapFlat.flatOK fm (frozenMapFlat ▸ hfm)).1
    have legal := cursor_after hq freeze
    obtain ⟨rewound, _, rewind, hrun⟩ := body_bind_ok hrun
    have rewindSource := Leap.Host.Transfer.term.Terms.rewind_src
      frozenPhysical.store.terms.store
      frozenLevelsOK legal rewind
    have legal := cursor_after legal rewind
    have hmk0 := hm.mark 0 m rfl
    have hpreMF : TermsPrefix m.inpC.t frozen := by
      have hpw := hm.chain
      rw [List.pairwise_append] at hpw
      have hmem : m.inpC.t ∈ (m :: srest).reverse.map (·.inpC.t) :=
        List.mem_map.mpr ⟨m, List.mem_reverse.mpr List.mem_cons_self, rfl⟩
      exact (hpw.2.2 _ hmem s.t (by simp)).trans
        (TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl s.t) hfrozenPre.1 hfrozenPre.2.1)
    have hbaseFrozen : frozen.scope.base_len = s.t.scope.base_len := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, len, _⟩ := terms_freeze_backing frozenSource
      exact len
    have hbl : frozen.scope.base_len.val ≤ termLen m.inpC.t.scope := by
      rw [hbaseFrozen]
      exact (hm.savedBaseLen m List.mem_cons_self).symm ▸ hmk0.packed.terms.phys.store.terms.freeBounds.baseLen
    have hrewoundPhys : TermsPhysOK rewound :=
      (terms_rewind_store_frame hmk0.packed.terms.phys frozenPhysical hpreMF hbl hmk0.terms rewindSource).1
    obtain ⟨scratch, forgotten, hrun⟩ := body_bind_lift_ok hrun
    have scratchShape :
        scratch = { cleared with t := rewound, fingerprints := scratch.fingerprints } := by
      unfold declaration.identical.Input.forget_fingerprints at forgotten
      obtain ⟨_, _, out⟩ := bind_eq_ok forgotten
      cases Result.ok_injective out; rfl
    have scratchEnv : scratch.env = s.env := by rw [scratchShape, clearedShape]
    obtain ⟨ev, _, rollEnv, hrun⟩ := body_bind_ok hrun
    have rollEnvSource : env.Environment.rollback_transaction { scratch.env with checking_cache := none } m.cp.names = .ok ev :=
      environment_rollback_packed_src legal rollEnv
    have legal := cursor_after legal rollEnv
    have hjEnv0 : EnvJournaled { scratch.env with checking_cache := none }
        ((srest.reverse.map (·.e0)) ++ [m.e0]) := by
      have hj1 : EnvJournaled s.env ((srest.reverse.map (·.e0)) ++ [m.e0]) := by
        simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm.journaled
      rw [scratchEnv]
      exact ⟨hj1.1, hj1.2.1, hj1.2.2.1, hj1.2.2.2.1, hj1.2.2.2.2.1, hj1.2.2.2.2.2.1,
        by
          have hpw := hj1.2.2.2.2.2.2
          rw [List.pairwise_append] at hpw ⊢
          exact ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb
            exact hpw.2.2 a ha s.env (by simp)⟩⟩
    have hst0 := hmk0.packed.keys.keys.tables
    have hnmLen0 : m.cp.names.val = (arenaVals m.e0.names).length := by
      rw [hmk0.names, ← hmk0.agrees.2.2.2.2.2.2.1, arenaVals_length hst0.1]
    have hnkLen0 : m.cp.names.val = (arenaVals m.e0.name_keys).length := by
      rw [hmk0.names, hst0.2.2.1, ← hmk0.agrees.2.2.2.2.2.2.2, arenaVals_length hst0.2.1]
    obtain ⟨_, hag0, hwfNamesEv, _, _⟩ := env_rollback_journaled hjEnv0
      (by rw [scratchEnv]; exact hp.keys.keys.tables.1)
      (by rw [scratchEnv]; exact hp.keys.keys.tables.2.1)
      hnmLen0 hnkLen0 rollEnvSource
    have hdeclsFlat : ev.decls.flat = s.env.decls.flat :=
      hag0.2.1.trans (hm.journaled.2.1 m.e0 (by simp [List.reverse_cons]))
    have hnmFlat : ev.name_map.flat = s.env.name_map.flat :=
      hag0.2.2.2.1.trans (hm.journaled.2.2.2.1 m.e0 (by simp [List.reverse_cons]))
    have hfmN : ∀ mp, env.Environment.impl.name_map ev = .ok mp → ∀ fm, mp.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro mp hmp fm hfm
      unfold env.Environment.impl.name_map at hmp
      cases Result.ok_injective hmp
      exact (hp.nameMapFlat.flatOK fm (hnmFlat.symm.trans hfm)).1
    have hfmD : ∀ mp, env.Environment.impl.decls ev = .ok mp → ∀ fm, mp.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro mp hmp fm hfm
      unfold env.Environment.impl.decls at hmp
      cases Result.ok_injective hmp
      exact (hp.declsFlat.flatOK fm (hdeclsFlat.symm.trans hfm)).1
    obtain ⟨names, nameIndex, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨levels, levelIndex, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨exprs, nodeIndex, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨⟨undo, undoTail⟩, undoRun, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨depStack, rollDeps, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨deps, trimDeps, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨paramsOk, exprParams, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨streamParamsOk, streamParams, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨streamDepsOk, streamDeps, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨masks, levelMasks, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨views, _, rollViews, hrun⟩ := body_bind_ok hrun
    have hscratchViews : scratch.views = s.views := by rw [scratchShape, clearedShape]
    have hscratchT : scratch.t = rewound := by rw [scratchShape]
    have hvp : ViewPrefixes m.inpC.views scratch.views := by
      rw [hscratchViews]
      have hpw := hm.viewChain
      rw [List.pairwise_append] at hpw
      have hmem : m.inpC.views ∈ (m :: srest).reverse.map (·.inpC.views) :=
        List.mem_map.mpr ⟨m, List.mem_reverse.mpr List.mem_cons_self, rfl⟩
      exact hpw.2.2 _ hmem s.views (by simp)
    have hmv0 := (hm.markViews 0 m mk rfl (by rw [hkm]; rfl)).2
    have hts := hrewoundPhys.store.terms.store
    obtain ⟨viewsSource, hcloEq, hlocFlat⟩ :=
      rollback_views_packed_src hvp hmk0.viewsMark.1 hmk0.viewsMark.2.2.1
        (hscratchT ▸ hts.packed) (hscratchT ▸ hts.extra) (hscratchT ▸ hts.level_args)
        (hscratchT ▸ hts.nats) (hscratchT ▸ hts.strs)
        (fun fm hfm => hfmD _ rfl fm hfm) hwfNamesEv
        hmv0.viewsBases.1 hmv0.viewsBases.2 hmv0.repeatedFlatOK legal rollViews
    have legal := cursor_after legal rollViews
    have hcloOK : FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record views.closures := by
      rw [hcloEq]; exact hmv0.viewsBases.2
    obtain ⟨refreshed, _, refresh, hrun⟩ := body_bind_ok hrun
    have refreshedSource := Leap.Host.Transfer.parse.views.Input.refresh_context_src hfmN hfmD (fun _ _ => hcloOK) legal refresh
    have rollEnvSourcePlain : env.Environment.rollback_transaction scratch.env m.cp.names = .ok ev := by
      have hcc : env.Environment.rollback_transaction scratch.env m.cp.names =
          env.Environment.rollback_transaction { scratch.env with checking_cache := none } m.cp.names := by
        unfold env.Environment.rollback_transaction; rfl
      rw [hcc]; exact rollEnvSource
    have freezeCleared : term.Terms.freeze cleared.t = .ok frozen := by rw [termsEq]; exact frozenSource
    simp only [Aeneas.Std.uncurry_apply_pair, jobsClear, cachesClear, freezeCleared, rewindSource,
      forgotten, rollEnvSourcePlain, nameIndex, levelIndex, nodeIndex, undoRun, rollDeps, trimDeps,
      exprParams, streamParams, streamDeps, levelMasks, viewsSource, refreshedSource, bind_ok]
    exact (body_lift_ok hrun).1

/-- Packed Twin-to-source transfer for `parse.transaction.Input.rollback` on an arbitrary checkpoint
token `cp`: on `Err` from `owns_transaction` it returns directly; on `Ok` it discharges the top
saved mark via `hkind` and `rollback_body_packed_src`. -/
theorem rollback_session_twin_src {o : Option InputId} {used rest : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hkind : s.transaction = some cp.owner →
      ∃ m ms sm srest, k.marks = m :: ms ∧ g.marks = sm :: srest ∧
        m.kind = .session ∧ sm.cp = cp)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) (used ++ rest))
    (hrun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s cp) used rest (r, s')) :
    parse.transaction.Input.rollback s cp = .ok (r, s') := by
  have hrun0 := hrun
  change (Twin.Body.Kernel.parse.transaction.Input.rollback s cp).eval
    (Twin.Body.Kernel.parse.transaction.Input.rollback s cp).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.rollback.eq_body] at hrun
  obtain ⟨ro, howns, hrun⟩ := body_bind_lift_ok hrun
  cases ro with
  | Err e =>
    unfold parse.transaction.Input.rollback
    rw [howns, bind_ok]
    exact (body_lift_ok hrun).1
  | Ok u =>
    cases u
    have htx : s.transaction = some cp.owner := by
      unfold parse.transaction.Input.owns_checkpoint at howns
      obtain ⟨b, hb, howns⟩ := bind_eq_ok howns
      have hbt : b = true := by
        split at howns
        · assumption
        · obtain ⟨_, _, howns⟩ := bind_eq_ok howns
          cases Result.ok_injective howns
      subst hbt
      cases ht : s.transaction with
      | none =>
        rw [ht] at hb
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
        cases Result.ok_injective hb
      | some own =>
        rw [ht] at hb
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
          core.cmp.impls.PartialEqU64.eq] at hb
        have heq : own = cp.owner := by
          have := Result.ok_injective hb
          simpa using this
        rw [heq]
    obtain ⟨m, ms, sm, srest, hkm, hgm, _, hsmCp⟩ := hkind htx
    have hp : RepPacked s g.rows := by
      cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep
      · exact hrep.packed
      · exact hrep.packed
    have hm : RepMarksM s k ⟨g.rows, sm :: srest⟩ ctr := by
      have hm0 : RepMarksM s k g ctr := by
        cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep
        · exact hrep.marks
        · exact hrep.marks
      cases g; dsimp only at hgm; subst hgm; exact hm0
    rw [← hsmCp] at hrun0 ⊢
    exact rollback_body_packed_src hp hm hkm hq hrun0
private theorem replace_view_declaration_packed_src {ev ev' : env.Environment}
    {d : alloc.sync.Arc env.Decl} {own : Option InputId} {q rest : Cursor pureSignature}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.env.Environment.replace_view_declaration ev d).eval
      (Twin.Body.Kernel.env.Environment.replace_view_declaration ev d).entry q = .ok (ev', rest)) :
    env.Environment.replace_view_declaration ev d = .ok ev' := by
  rw [Twin.Body.Kernel.env.Environment.replace_view_declaration.eq_body] at h
  unfold env.Environment.replace_view_declaration
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
  obtain ⟨_, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨i, i1⟩, hfl, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨m, back⟩, mid1, hex, h⟩ := body_bind_ok h
  have hex' := Leap.Host.Accessors.arc_exclusive_mut_transfer .declMap hq hex
  have hq1 := cursor_after hq hex
  obtain ⟨d1, hd1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, _, hins, h⟩ := body_bind_ok h
  have hmEq : m = alloc.sync.Arc.deref ev.decls :=
    (arc_exclusive_mut_ok arcGetMutLaw hex').1
  have hins' := Leap.Host.Accessors.mapInsert_U32_Arc_Decl_EqU32_CloneU32_PairU32ArcDecl
    (fun fm hfm => hfmD fm (hmEq ▸ hfm)) hq1 hins
  simp only [Aeneas.Std.uncurry_apply_pair, hb, hm, hfl, hex', hd1, hins', bind_ok]
  exact (body_lift_ok h).1

private theorem select_partial_axioms_loop_packed_src
    {iter : core.slice.iter.Iter (U32 × U32)} {mv mv' : parse.views.ModuleViews}
    {ev ev' : env.Environment} {cur : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.select_partial_axioms_loop iter mv ev cur).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.select_partial_axioms_loop iter mv ev cur).entry q =
        .ok ((r, mv', ev'), rest)) :
    parse.views.ModuleViews.select_partial_axioms_loop iter mv ev cur = .ok (r, mv', ev') := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.select_partial_axioms_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.slice.iter.Iter (U32 × U32) × parse.views.ModuleViews × env.Environment × U32)
      q w mid =>
      (∃ used, q = used ++ mid) ∧
      (FlatBaseOK GetKind.VecU64.kind.record p.2.1.closures →
        (∀ fm, (alloc.sync.Arc.deref p.2.2.1.decls).flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.select_partial_axioms_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = .ok w))
    _ ?_ () (iter, mv, ev, cur) q (r, mv', ev') rest h).2 hc hfmD hq
  intro _ ⟨it0, mv0, ev0, cur0⟩ cc hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  intro hc0 hfmD0 hq0
  rw [parse.views.ModuleViews.select_partial_axioms_loop]
  dsimp only at hrun ⊢
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  simp only [Aeneas.Std.uncurry_apply_pair, hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some p =>
    obtain ⟨mod0, disp0⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun ⊢
    obtain ⟨o1, mid1, hmod, hrun⟩ := bind_body_ok hrun
    have hmod' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq0 hmod
    have hq1 := cursor_after hq0 hmod
    obtain ⟨r0, hr0, hrun⟩ := bind_lift_ok hrun
    rw [hmod', bind_ok, hr0, bind_ok]
    cases r0 with
    | Err _ => exact (MBody.evalWith_lift_ok hrun).1
    | Ok val =>
      dsimp only at hrun ⊢
      by_cases heq : val = cur0
      · rw [dite_eq_left heq] at hrun; rw [ite_eq_left heq]
        exact (MBody.evalWith_lift_ok hrun).1
      · rw [dite_eq_right heq] at hrun; rw [ite_eq_right heq]
        obtain ⟨b, mid2, hinc, hrun⟩ := bind_body_ok hrun
        have hinc' := Leap.Host.Transfer.parse.views.ModuleViews.includes_src hc0 hq1 hinc
        have hq2 := cursor_after hq1 hinc
        rw [hinc', bind_ok]
        by_cases hb : b = true
        · rw [dite_eq_left hb] at hrun; rw [ite_eq_left hb]
          obtain ⟨n, mid3, hresolve, hrun⟩ := bind_body_ok hrun
          have hq3 := cursor_after hq2 hresolve
          rw [Twin.Body.Kernel.parse.views.ModuleViews.resolve_owner_decl.eq_body] at hresolve
          obtain ⟨bucket, _, hcop, hresolve⟩ := body_bind_ok hresolve
          have hcop' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq2 hcop
          have hn0 : parse.views.ModuleViews.resolve_owner_decl mv0 val disp0 = .ok n := by
            unfold parse.views.ModuleViews.resolve_owner_decl
            rw [hcop', bind_ok]
            exact (body_lift_ok hresolve).1
          obtain ⟨r1, hr1, hrun⟩ := bind_lift_ok hrun
          rw [hn0, bind_ok, hr1, bind_ok]
          cases r1 with
          | Err _ => exact (MBody.evalWith_lift_ok hrun).1
          | Ok val1 =>
            dsimp only at hrun ⊢
            obtain ⟨m, hm0, hrun⟩ := bind_lift_ok hrun
            obtain ⟨o3, mid4, hgd, hrun⟩ := bind_body_ok hrun
            have hmEq : m = alloc.sync.Arc.deref ev0.decls := by
              unfold env.Environment.impl.decls at hm0; exact (Result.ok_injective hm0).symm
            have hgd' := Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
              (fun fm hfm => hfmD0 fm (hmEq ▸ hfm)) hq3 hgd
            have hq4 := cursor_after hq3 hgd
            obtain ⟨r2, hr2, hrun⟩ := bind_lift_ok hrun
            rw [hm0, bind_ok, hgd', bind_ok, hr2, bind_ok]
            cases r2 with
            | Err _ => exact (MBody.evalWith_lift_ok hrun).1
            | Ok val2 =>
              dsimp only at hrun ⊢
              obtain ⟨d, hd, hrun⟩ := bind_lift_ok hrun
              rw [hd, bind_ok]
              by_cases hp : d.partial = true
              · rw [dite_eq_left hp] at hrun; rw [ite_eq_left hp]
                obtain ⟨d1, hd1, hrun⟩ := bind_lift_ok hrun
                obtain ⟨v, hv, hrun⟩ := bind_lift_ok hrun
                obtain ⟨d2, hd2, hrun⟩ := bind_lift_ok hrun
                obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
                obtain ⟨v1, hv1, hrun⟩ := bind_lift_ok hrun
                obtain ⟨a1, ha1, hrun⟩ := bind_lift_ok hrun
                obtain ⟨ev2, mid5, hrepD, hrun⟩ := bind_body_ok hrun
                have hrepD' := replace_view_declaration_packed_src hfmD0 hq4 hrepD
                have hq5 := cursor_after hq4 hrepD
                have hfmD2 : ∀ fm, (alloc.sync.Arc.deref ev2.decls).flat = some fm →
                    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
                  intro fm hfm
                  have hflEq : (alloc.sync.Arc.deref ev2.decls).flat = (alloc.sync.Arc.deref ev0.decls).flat := by
                    unfold env.Environment.replace_view_declaration at hrepD'
                    obtain ⟨_, _, hrepD'⟩ := bind_eq_ok hrepD'
                    obtain ⟨_, _, hrepD'⟩ := bind_eq_ok hrepD'
                    obtain ⟨⟨_, _⟩, _, hrepD'⟩ := bind_eq_ok hrepD'
                    obtain ⟨⟨m0, back0⟩, hex0, hrepD'⟩ := bind_eq_ok hrepD'
                    obtain ⟨_, _, hrepD'⟩ := bind_eq_ok hrepD'
                    obtain ⟨m1, hins0, hrepD'⟩ := bind_eq_ok hrepD'
                    cases Result.ok_injective hrepD'
                    obtain ⟨rfl, hbk⟩ := arc_exclusive_mut_ok arcGetMutLaw hex0
                    change (alloc.sync.Arc.deref (back0 m1)).flat = (alloc.sync.Arc.deref ev0.decls).flat
                    rw [hbk]; exact map_insert_flat hins0
                  exact hfmD0 fm (hflEq ▸ hfm)
                have hd1Eq : d1 = d := Result.ok_injective (hd1.symm.trans hd)
                have hd2Eq : d2 = d := Result.ok_injective (hd2.symm.trans hd)
                rw [hd1Eq] at hv; rw [hd2Eq] at ha1
                rw [bind_ok, hv, bind_ok, bind_ok, ha, bind_ok, hv1, bind_ok, ha1, bind_ok, hrepD', bind_ok]
                have hstep := MBody.evalWith_call_ok hrun
                exact (hcall () _ _ _ _ hstep).2 hc0 hfmD2 hq5
              · rw [dite_eq_right hp] at hrun; rw [ite_eq_right hp]
                exact (MBody.evalWith_lift_ok hrun).1
        · rw [dite_eq_right hb] at hrun; rw [ite_eq_right hb]
          exact (MBody.evalWith_lift_ok hrun).1

private theorem select_partial_axioms_packed_src
    {mv mv' : parse.views.ModuleViews} {ev ev' : env.Environment}
    {axioms : Slice (U32 × U32)} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.select_partial_axioms mv ev axioms).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.select_partial_axioms mv ev axioms).entry q =
        .ok ((r, mv', ev'), rest)) :
    parse.views.ModuleViews.select_partial_axioms mv ev axioms = .ok (r, mv', ev') := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.select_partial_axioms.eq_body] at h
  unfold parse.views.ModuleViews.select_partial_axioms
  obtain ⟨cur, hcur, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  rw [hcur, bind_ok, hit, bind_ok]
  exact select_partial_axioms_loop_packed_src hc hfmD hq h

private theorem restore_partial_definitions_loop_packed_src
    {iter : alloc.vec.drain.Drain (alloc.sync.Arc env.Decl) alloc.alloc.Global}
    {ev ev' : env.Environment} {own : Option InputId} {q rest : Cursor pureSignature}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions_loop iter ev).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions_loop iter ev).entry q = .ok (ev', rest)) :
    parse.views.ModuleViews.restore_partial_definitions_loop iter ev = .ok ev' := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : alloc.vec.drain.Drain (alloc.sync.Arc env.Decl) alloc.alloc.Global × env.Environment) q w mid =>
      (∃ used, q = used ++ mid) ∧
      ((∀ fm, (alloc.sync.Arc.deref p.2.decls).flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.restore_partial_definitions_loop p.1 p.2 = .ok w))
    _ ?_ () (iter, ev) q ev' rest h).2 hfmD hq
  intro _ ⟨it0, ev0⟩ cc hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  intro hfmD0 hq0
  rw [parse.views.ModuleViews.restore_partial_definitions_loop]
  dsimp only at hrun ⊢
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  simp only [Aeneas.Std.uncurry_apply_pair, hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some d =>
    dsimp only at hrun ⊢
    obtain ⟨ev2, mid1, hrepD, hrun⟩ := bind_body_ok hrun
    have hrepD' := replace_view_declaration_packed_src hfmD0 hq0 hrepD
    have hq1 := cursor_after hq0 hrepD
    have hfmD2 : ∀ fm, (alloc.sync.Arc.deref ev2.decls).flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro fm hfm
      have hflEq : (alloc.sync.Arc.deref ev2.decls).flat = (alloc.sync.Arc.deref ev0.decls).flat := by
        unfold env.Environment.replace_view_declaration at hrepD'
        obtain ⟨_, _, hrepD'⟩ := bind_eq_ok hrepD'
        obtain ⟨_, _, hrepD'⟩ := bind_eq_ok hrepD'
        obtain ⟨⟨_, _⟩, _, hrepD'⟩ := bind_eq_ok hrepD'
        obtain ⟨⟨m0, back0⟩, hex0, hrepD'⟩ := bind_eq_ok hrepD'
        obtain ⟨_, _, hrepD'⟩ := bind_eq_ok hrepD'
        obtain ⟨m1, hins0, hrepD'⟩ := bind_eq_ok hrepD'
        cases Result.ok_injective hrepD'
        obtain ⟨rfl, hbk⟩ := arc_exclusive_mut_ok arcGetMutLaw hex0
        change (alloc.sync.Arc.deref (back0 m1)).flat = (alloc.sync.Arc.deref ev0.decls).flat
        rw [hbk]; exact map_insert_flat hins0
      exact hfmD0 fm (hflEq ▸ hfm)
    rw [hrepD', bind_ok]
    exact (hcall () (it1, ev2) mid1 w0 mid0 (MBody.evalWith_call_ok hrun)).2 hfmD2 hq1

theorem restore_partial_definitions_packed_src
    {mv mv' : parse.views.ModuleViews} {ev ev' : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions mv ev).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions mv ev).entry q = .ok ((mv', ev'), rest)) :
    parse.views.ModuleViews.restore_partial_definitions mv ev = .ok (mv', ev') := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions.eq_body] at h
  unfold parse.views.ModuleViews.restore_partial_definitions
  obtain ⟨⟨it, v⟩, hdr, h⟩ := body_bind_lift_ok h
  obtain ⟨e2, _, hloop, h⟩ := body_bind_ok h
  have hloop' := restore_partial_definitions_loop_packed_src hfmD hq hloop
  simp only [Aeneas.Std.uncurry_apply_pair, hdr, hloop', bind_ok]
  exact (body_lift_ok h).1

private theorem add_module_loop_packed_src
    {imports : Slice U32} {mv : parse.views.ModuleViews} {modIdx : U32}
    {closure : alloc.vec.Vec U64} {parents : alloc.vec.Vec U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (error_ast.Error error.Diagnostic × parse.views.ModuleViews) ⊕
         (parse.views.ModuleViews × alloc.vec.Vec U64 × alloc.vec.Vec U32)}
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop imports mv modIdx closure parents i).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop imports mv modIdx closure parents i).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.add_module_loop imports mv modIdx closure parents i = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice U32 × parse.views.ModuleViews × U32 × alloc.vec.Vec U64 × alloc.vec.Vec U32 × Usize) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (FlatBaseOK GetKind.VecU64.kind.record p.2.1.closures →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.add_module_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = .ok w))
    _ ?_ () (imports, mv, modIdx, closure, parents, i) q r rest h).2 hc hq
  intro _ ⟨imps, mv0, m0, clo0, par0, i0⟩ cc hcall q0 w0 mid0 hrun
  refine ⟨member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun, ?_⟩
  intro hc0 hq0
  rw [parse.views.ModuleViews.add_module_loop]
  dsimp only at hrun ⊢
  by_cases hlt : i0 < imps.len
  · rw [dite_eq_left hlt] at hrun; rw [ite_eq_left hlt]
    obtain ⟨imp, himp, hrun⟩ := bind_lift_ok hrun
    obtain ⟨o, mid1, hmod, hrun⟩ := bind_body_ok hrun
    have hmod' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq0 hmod
    have hq1 := cursor_after hq0 hmod
    rw [himp, bind_ok, hmod', bind_ok]
    cases o with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some o1 =>
      dsimp only at hrun ⊢
      obtain ⟨par1, hpar1, hrun⟩ := bind_lift_ok hrun
      obtain ⟨⟨s, back⟩, hs, hrun⟩ := bind_lift_ok hrun
      obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
      obtain ⟨v, mid2, hclo, hrun⟩ := bind_body_ok hrun
      have hclo' := Leap.Host.Transfer.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src .VecU64 hc0 hq1 hclo
      change storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord _ _ = .ok v at hclo'
      have hq2 := cursor_after hq1 hclo
      obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
      obtain ⟨i3, hi3, hrun⟩ := bind_lift_ok hrun
      simp only [Aeneas.Std.uncurry_apply_pair, hpar1, hs, hi2, hclo', hs2, hi3, bind_ok]
      exact (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 hc0 hq2
  · rw [dite_eq_right hlt] at hrun; rw [ite_eq_right hlt]
    exact (MBody.evalWith_lift_ok hrun).1

/-! ### Section 6B: `hideKey` ghost ordinals, `enter_module_view_twin_sim`, and Theorem 1 (`begin_module_artifact_sim`) -/

open Layered.Stateful.EnterViewProof

theorem baseIndex_panic_OptionArcStr {own : Option InputId}
    {b : storage.Base (Option (alloc.sync.Arc Str))} {i : Usize}
    {q rest : Cursor pureSignature} {v : Option (alloc.sync.Arc Str)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i2730804279.LeapRefinement.Host.Twin.Bodies.L000_7 b i).eval
      (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i2730804279.LeapRefinement.Host.Twin.Bodies.L000_7 b i).entry q = .ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord b i = .ok v :=
  Leap.Host.Accessors.baseIndex_of_panic .OptionArcStr (fun _ _ => rfl) hq h

private theorem usize_max_ge_u32 : U32.max ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Usize.max, U32.max, Usize.numBits, U32.numBits, UScalarTy.numBits, h]

private theorem one_le_usize_max : 1 ≤ Usize.max := by
  have := usize_max_ge_u32
  have h32 : 1 ≤ U32.max := by simp [U32.max, U32.numBits]
  omega

private def onlyRemoved (k0 : alloc.sync.Arc Str) :
    std.collections.hash.set.HashSet (alloc.sync.Arc Str) rustc_hash.FxBuildHasher alloc.alloc.Global :=
  ⟨⟨⟨[(k0, ())], by simp⟩, one_le_usize_max⟩⟩

private def hideKey (m : storage.Map (alloc.sync.Arc Str) U32) (k0 : alloc.sync.Arc Str) :
    storage.Map (alloc.sync.Arc Str) U32 :=
  { m with
    removed := onlyRemoved k0
    undo := m.undo.map fun u =>
      { u with
        entries := alloc.vec.Vec.from
          (u.entries.val.map fun e => (e.1, e.2.1, decide (e.1 = k0)))
          (by rw [List.length_map]; exact u.entries.property) } }

private def hideSnap (k0 : alloc.sync.Arc Str) (sn : MapSnap (alloc.sync.Arc Str) U32) :
    MapSnap (alloc.sync.Arc Str) U32 :=
  ((sn.1.1, fun x => decide (x = k0)), sn.2)

private theorem fmLook_onlyRemoved (k0 x : alloc.sync.Arc Str) :
    (fmLook (onlyRemoved k0).map.contents x).isSome = decide (x = k0) := by
  unfold onlyRemoved fmLook
  by_cases hx : x = k0
  · subst hx; simp
  · simp [hx, Ne.symm hx]

private theorem overlay_hideKey (m : storage.Map (alloc.sync.Arc Str) U32) (k0 : alloc.sync.Arc Str) :
    overlay (hideKey m k0) = ((overlay m).1, fun x => decide (x = k0)) := by
  refine Prod.ext rfl (funext fun x => ?_)
  exact fmLook_onlyRemoved k0 x

private theorem mapSnap_hideKey (m : storage.Map (alloc.sync.Arc Str) U32) (k0 : alloc.sync.Arc Str) :
    mapSnap (hideKey m k0) = hideSnap k0 (mapSnap m) := by
  unfold mapSnap hideSnap
  rw [overlay_hideKey]; rfl

private theorem replay_hideKey (k0 : alloc.sync.Arc Str)
    (es : List (alloc.sync.Arc Str × Option U32 × Bool))
    (σ : OverlayState (alloc.sync.Arc Str) U32) :
    replay (es.map fun e => (e.1, e.2.1, decide (e.1 = k0)))
      (σ.1, fun x => decide (x = k0)) =
    ((replay es σ).1, fun x => decide (x = k0)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [replay, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    refine Prod.ext rfl (funext fun x => ?_)
    simp only [undoOne, Function.update]
    split <;> simp_all

private theorem journaled_hideKey {m : storage.Map (alloc.sync.Arc Str) U32}
    {snaps : List (MapSnap (alloc.sync.Arc Str) U32)} (k0 : alloc.sync.Arc Str)
    (hj : Journaled m snaps) :
    Journaled (hideKey m k0) (snaps.map (hideSnap k0)) := by
  cases hu : m.undo with
  | none =>
    rw [journaled_none hu] at hj
    subst hj
    rw [journaled_none (by simp [hideKey, hu])]
    rfl
  | some u =>
    rw [journaled_some hu] at hj
    let uG : storage.MapUndo (alloc.sync.Arc Str) U32 :=
      { u with
        entries := alloc.vec.Vec.from
          (u.entries.val.map fun e => (e.1, e.2.1, decide (e.1 = k0)))
          (by rw [List.length_map]; exact u.entries.property) }
    rw [journaled_some (u := uG) (by simp [hideKey, hu, uG])]
    refine ⟨hj.1, ?_⟩
    rw [List.forall₂_map_right_iff]
    refine hj.2.imp fun lv sn ⟨hle, hrep⟩ => ?_
    refine ⟨by simp [uG, alloc.vec.Vec.from_val, hle], ?_⟩
    have hdrop : uG.entries.val.drop lv.2.val =
        (u.entries.val.drop lv.2.val).map (fun e => (e.1, e.2.1, decide (e.1 = k0))) := by
      simp [uG, alloc.vec.Vec.from_val, List.map_drop]
    rw [hdrop, overlay_hideKey, replay_hideKey]
    cases hrep; rfl

private theorem lawfulEq_str_local : LawfulEq Str.Insts.CoreCmpEq := by
  intro a b; rfl

private theorem borrowArc_str_ok (x : alloc.sync.Arc Str) :
    (core.borrow.BorrowArc Str).borrow x = .ok x := rfl

private theorem lookupStrU32_hideKey_self {m : storage.Map (alloc.sync.Arc Str) U32}
    {k0 : Str} (hloc : fmLook m.local.contents k0 = none) :
    lookupStrU32 (hideKey m k0) k0 = .ok none := by
  unfold lookupStrU32 storage.Map.get
  have hget : std.collections.hash.map.HashMap.get
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      (hideKey m k0).local k0 = .ok none := by
    unfold std.collections.hash.map.HashMap.get
    rw [search_find (f := id) borrowArc_str_ok lawfulEq_str_local k0, bind_ok]
    change Result.ok ((m.local.contents.entries.find? (fun p => decide (p.1 = k0))).map Prod.snd) = Result.ok none
    rw [find_eq_fmLook, hloc]; rfl
  rw [hget, bind_ok]
  cases hf : m.flat with
  | none => simp [hideKey, hf, core.option.Option.is_none]
  | some f =>
    simp only [hideKey, hf, core.option.Option.is_none]
    have hrem : std.collections.hash.set.HashSet.contains
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
        (onlyRemoved k0) k0 = .ok true := by
      unfold std.collections.hash.set.HashSet.contains
      rw [search_find (f := id) borrowArc_str_ok lawfulEq_str_local k0, bind_ok]
      change Result.ok (((onlyRemoved k0).map.contents.entries.find? (fun p => decide (p.1 = k0))).isSome) = Result.ok true
      rw [find_eq_fmLook]; simpa using fmLook_onlyRemoved k0 k0
    change (if false = true then _ else _) = _
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (std.collections.hash.set.HashSet.contains _ _ _ _ _ _ (onlyRemoved k0) k0 >>= _) = _
    simp [hrem]

private theorem map_get_base_congr_flat {m1 m2 : storage.Map (alloc.sync.Arc Str) U32} {q : Str}
    (hfl : m1.flat = m2.flat) :
    storage.Map.get_base
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
      (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
      m1 q =
    storage.Map.get_base
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
      (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
      m2 q :=
  (Layered.Check.get_base_flat
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
    (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord hfl.symm q).symm

private theorem lookupStrU32_of_eq_fields {m1 m2 : storage.Map (alloc.sync.Arc Str) U32}
    {q : Str}
    (hfl : m1.flat = m2.flat)
    (hloc : fmLook m1.local.contents q = fmLook m2.local.contents q)
    (hrem : (fmLook m1.removed.map.contents q).isSome = (fmLook m2.removed.map.contents q).isSome) :
    lookupStrU32 m1 q = lookupStrU32 m2 q := by
  unfold lookupStrU32 storage.Map.get
  have hgetEq : std.collections.hash.map.HashMap.get
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      m1.local q =
      std.collections.hash.map.HashMap.get
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
        m2.local q := by
    unfold std.collections.hash.map.HashMap.get
    rw [search_find (f := id) borrowArc_str_ok lawfulEq_str_local q,
        search_find (f := id) borrowArc_str_ok lawfulEq_str_local q, bind_ok, bind_ok]
    change Result.ok ((m1.local.contents.entries.find? (fun p => decide (p.1 = q))).map Prod.snd) =
      Result.ok ((m2.local.contents.entries.find? (fun p => decide (p.1 = q))).map Prod.snd)
    rw [find_eq_fmLook, find_eq_fmLook, hloc]
  have hremEq : std.collections.hash.set.HashSet.contains
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      m1.removed q =
      std.collections.hash.set.HashSet.contains
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
        m2.removed q := by
    unfold std.collections.hash.set.HashSet.contains
    rw [search_find (f := id) borrowArc_str_ok lawfulEq_str_local q,
        search_find (f := id) borrowArc_str_ok lawfulEq_str_local q, bind_ok, bind_ok]
    change Result.ok ((m1.removed.map.contents.entries.find? (fun p => decide (p.1 = q))).isSome) =
      Result.ok ((m2.removed.map.contents.entries.find? (fun p => decide (p.1 = q))).isSome)
    rw [find_eq_fmLook, find_eq_fmLook]
    simp [Option.isSome_map, hrem]
  rw [hgetEq]
  congr 1; funext o
  cases o with
  | some v => rfl
  | none =>
    cases hfl1 : m1.flat with
    | none =>
      have hfl2 : m2.flat = none := hfl.symm.trans hfl1
      simp [hfl2, core.option.Option.is_none]
    | some f1 =>
      have hfl2 : m2.flat = some f1 := hfl.symm.trans hfl1
      simp only [hfl2, core.option.Option.is_none]
      change (std.collections.hash.set.HashSet.contains _ _ _ _ _ _ m1.removed q >>= _) =
             (std.collections.hash.set.HashSet.contains _ _ _ _ _ _ m2.removed q >>= _)
      rw [hremEq]
      congr 1; funext b
      split
      · rfl
      · exact map_get_base_congr_flat hfl

private theorem lookupStrU32_hideKey_some {m : storage.Map (alloc.sync.Arc Str) U32}
    {k0 q : Str} {v : U32} (hne : q ≠ k0) (h : lookupStrU32 m q = .ok (some v)) :
    lookupStrU32 (hideKey m k0) q = .ok (some v) := by
  unfold lookupStrU32 storage.Map.get at h ⊢
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  change (std.collections.hash.map.HashMap.get _ _ _ _ _ _ m.local q >>= _) = _
  rw [ho]
  simp only
  cases o with
  | some v' => simpa using h
  | none =>
    cases hf : m.flat with
    | none => simp [hf, core.option.Option.is_none] at h
    | some fl =>
      simp only [hideKey, hf, core.option.Option.is_none] at h ⊢
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hremG : std.collections.hash.set.HashSet.contains
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
          (onlyRemoved k0) q = .ok false := by
        unfold std.collections.hash.set.HashSet.contains
        rw [search_find (f := id) borrowArc_str_ok lawfulEq_str_local q, bind_ok]
        change Result.ok (((onlyRemoved k0).map.contents.entries.find? (fun p => decide (p.1 = q))).isSome) = Result.ok false
        rw [find_eq_fmLook]; simpa [hne] using fmLook_onlyRemoved k0 q
      rw [show std.collections.hash.set.HashSet.contains
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
          (onlyRemoved k0) q = .ok false from hremG]
      simp only [bind_ok]
      cases b with
      | true => simp at h
      | false =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [map_get_base_congr_flat (m2 := m) (by simp [hf])]
        rw [Std.bind_tc_ok]
        exact h

private theorem ordinals_contains_key_false_local
    {m : storage.Map (alloc.sync.Arc Str) U32} {key : Str}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m key).eval
      (Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m key).entry q =
        .ok (false, rest)) :
    fmLook m.local.contents key = none := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at h
  obtain ⟨o, _, hget, hret⟩ := body_bind_ok h
  have hret' := Result.ok_injective (body_lift_ok hret).1
  have hoNone : o = none := by cases o with | none => rfl | some _ => cases hret'
  subst hoNone
  rw [Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at hget
  obtain ⟨o0, ho0, hget⟩ := body_bind_lift_ok hget
  cases o0 with
  | none =>
    unfold std.collections.hash.map.HashMap.get at ho0
    rw [search_find (f := id) borrowArc_str_ok lawfulEq_str_local key, bind_ok] at ho0
    change Result.ok ((m.local.contents.entries.find? (fun p => decide (p.1 = key))).map Prod.snd) = Result.ok none at ho0
    rw [find_eq_fmLook] at ho0
    simp only [Option.map_map, Function.comp_def, Option.map_id'] at ho0
    exact Result.ok_injective ho0
  | some v =>
    have hnone := Result.ok_injective (body_lift_ok hget).1
    cases hnone

private theorem ordinals_insert_twin_spec
    {m m1 : storage.Map (alloc.sync.Arc Str) U32} {u : storage.MapUndo (alloc.sync.Arc Str) U32}
    {k : alloc.sync.Arc Str} {v : U32} {q rest : Cursor pureSignature}
    (hu : m.undo = some u)
    (h : (Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).eval
      (Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).entry q =
        .ok (m1, rest)) :
    m1.flat = m.flat ∧
    fmLook m1.local.contents = Function.update (fmLook m.local.contents) k (some v) ∧
    (fun x => (fmLook m1.removed.map.contents x).isSome) =
      Function.update (fun x => (fmLook m.removed.map.contents x).isSome) k false ∧
    (∃ u1, m1.undo = some u1) ∧
    (∀ x, x ≠ k → lookupStrU32 m1 x = lookupStrU32 m x) ∧
    (∀ snaps, Journaled m snaps → Journaled m1 snaps) := by
  rw [Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at h
  obtain ⟨s0, hs0, h⟩ := body_bind_lift_ok h
  have hs0Eq : s0 = Sum.inl () := by
    cases hf : m.flat with
    | none => simp [hf, hu, core.option.Option.is_none] at hs0; exact hs0.symm
    | some _ => simp [hf, core.option.Option.is_none] at hs0; exact hs0.symm
  subst hs0Eq; dsimp only at h
  obtain ⟨len1, _, _, h⟩ := body_bind_ok h
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  obtain ⟨uk, huk, h⟩ := body_bind_lift_ok h
  have htail := (body_lift_ok h).1
  obtain ⟨⟨rem, hs⟩, hrem, htail⟩ := bind_eq_ok htail
  obtain ⟨⟨old, hm⟩, hhm, htail⟩ := bind_eq_ok htail
  have hukEq : uk = some k := by
    rw [hu] at ho
    simp only [core.option.Option.as_ref] at ho
    have ho' : o = some u := (Result.ok_injective ho).symm
    subst ho'
    simp only [core.option.Option.map, alloc.sync.Arc.clone, Std.bind_tc_ok] at huk
    exact (Result.ok_injective huk).symm
  subst hukEq
  rw [hu] at htail
  simp only [core.option.Option.as_mut, core.option.Option.unwrapMut0T0, bind_ok] at htail
  obtain ⟨⟨mu, unwrap_back⟩, hmu, htail⟩ := bind_eq_ok htail
  cases Result.ok_injective hmu
  dsimp only at htail
  obtain ⟨ent1, hent1, htail⟩ := bind_eq_ok htail
  have hm1Eq : m1 = { m with «local» := hm, removed := hs, len := len1, undo := some { u with entries := ent1 } } :=
    (Result.ok_injective htail).symm
  subst hm1Eq
  have hhmSpec := hm_insert _ _ _ lawfulEq_arcStr hhm
  have hhsSpec := hs_remove _ _ _ lawfulEq_arcStr hrem
  have hentVal : ent1.val = u.entries.val ++ [(k, old, rem)] := by
    unfold alloc.vec.Vec.push at hent1
    dsimp only at hent1
    split at hent1
    · cases Result.ok_injective hent1; simp [alloc.vec.Vec.from_val, List.concat_eq_append]
    · exact absurd hent1 (by simp)
  refine ⟨rfl, hhmSpec.1, funext fun x => ?_, ⟨{ u with entries := ent1 }, rfl⟩, fun x hx => ?_, fun snaps hj => ?_⟩
  · have h1 := congrFun hhsSpec.1 x
    simp only [setMem] at h1
    exact h1
  · refine lookupStrU32_of_eq_fields rfl ?_ ?_
    · rw [hhmSpec.1, Function.update_of_ne hx]
    · have h1 := congrFun hhsSpec.1 x
      simp only [setMem, Function.update_of_ne hx] at h1
      exact h1
  · rw [journaled_some hu] at hj
    rw [journaled_some rfl]
    refine ⟨hj.1, hj.2.imp fun lv sn ⟨hle, hrep⟩ => ?_⟩
    refine ⟨by rw [hentVal, List.length_append]; omega, ?_⟩
    have hdrop : ent1.val.drop lv.2.val = u.entries.val.drop lv.2.val ++ [(k, old, rem)] := by
      rw [hentVal, List.drop_append_of_le_length hle]
    rw [hdrop, replay_append]
    let mNew : storage.Map (alloc.sync.Arc Str) U32 :=
      { m with «local» := hm, removed := hs, len := len1, undo := some { u with entries := ent1 } }
    have hundo : replay [(k, old, rem)] (overlay mNew) = overlay m := by
      simp only [replay, List.foldr_cons, List.foldr_nil, undoOne]
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
      · by_cases hx : x = k
        · subst hx; simp [overlay, mNew, hhmSpec.2]
        · simp [overlay, mNew, hhmSpec.1, Function.update_of_ne hx]
      · by_cases hx : x = k
        · subst hx; simpa [overlay, mNew, setMem] using hhsSpec.2
        · have h1 := congrFun hhsSpec.1 x
          simpa [overlay, mNew, setMem, Function.update_of_ne hx] using h1
    rw [hundo]; exact hrep

private theorem ordinals_remove_twin_spec
    {m1 m2 : storage.Map (alloc.sync.Arc Str) U32} {u1 : storage.MapUndo (alloc.sync.Arc Str) U32}
    {k : alloc.sync.Arc Str} {v : U32} {b : Bool} {q rest : Cursor pureSignature}
    (hu1 : m1.undo = some u1)
    (hloc1 : fmLook m1.local.contents k = some v)
    (hrem1 : (fmLook m1.removed.map.contents k).isSome = false)
    (h : (Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_7 m1 k).eval
      (Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_7 m1 k).entry q =
        .ok ((b, m2), rest)) :
    m2.flat = m1.flat ∧
    (∀ x, x ≠ k → lookupStrU32 m2 x = lookupStrU32 m1 x) ∧
    (∀ snaps, Journaled m1 snaps → Journaled m2 snaps) := by
  rw [Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body] at h
  obtain ⟨s0, hs0, h⟩ := body_bind_lift_ok h
  have hs0Eq : s0 = Sum.inl () := by
    cases hf : m1.flat with
    | none => simp [hf, hu1, core.option.Option.is_none] at hs0; exact hs0.symm
    | some _ => simp [hf, core.option.Option.is_none] at hs0; exact hs0.symm
  subst hs0Eq; dsimp only at h
  obtain ⟨b1, mid1, hck, h⟩ := body_bind_ok h
  have hb1True : b1 = true := by
    rw [Twin.Body.Kernel.storage.Map.contains_key.i3539161803.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body] at hck
    obtain ⟨o, _, hget, hret⟩ := body_bind_ok hck
    have hret' := Result.ok_injective (body_lift_ok hret).1
    rw [Twin.Body.Kernel.storage.Map.get.i1158712760.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body] at hget
    obtain ⟨o0, ho0, hget⟩ := body_bind_lift_ok hget
    have ho0Some : o0 = some v := by
      unfold std.collections.hash.map.HashMap.get at ho0
      rw [search_find (f := id) (fun _ => rfl) lawfulEq_arcStr k, bind_ok] at ho0
      change Result.ok ((m1.local.contents.entries.find? (fun p => decide (p.1 = k))).map Prod.snd) = Result.ok o0 at ho0
      rw [find_eq_fmLook, hloc1] at ho0
      exact (Result.ok_injective ho0).symm
    subst ho0Some
    have hoSome : o = some v := (Result.ok_injective (body_lift_ok hget).1).symm
    subst hoSome
    exact hret'.symm
  subst hb1True
  rw [body_dite_pos rfl] at h
  obtain ⟨wasRem, hwasRem, h⟩ := body_bind_lift_ok h
  have hwasRemF : wasRem = false := by
    unfold std.collections.hash.set.HashSet.contains at hwasRem
    rw [search_find (f := id) (fun _ => rfl) lawfulEq_arcStr k, bind_ok] at hwasRem
    change Result.ok ((m1.removed.map.contents.entries.find? (fun p => decide (p.1 = k))).isSome) = Result.ok wasRem at hwasRem
    rw [find_eq_fmLook] at hwasRem
    simp only [Option.isSome_map, hrem1] at hwasRem
    exact (Result.ok_injective hwasRem).symm
  subst hwasRemF
  obtain ⟨ob, _, _, h⟩ := body_bind_ok h
  have htail := (body_lift_ok h).1
  obtain ⟨hs, hhs, htail⟩ := bind_eq_ok htail
  obtain ⟨⟨old, hm⟩, hhm, htail⟩ := bind_eq_ok htail
  obtain ⟨len2, _, htail⟩ := bind_eq_ok htail
  rw [hu1] at htail
  obtain ⟨t, ht, htail⟩ := bind_eq_ok htail
  have htEq : t = k := (Result.ok_injective ht).symm
  subst t
  obtain ⟨ent2, hent2, htail⟩ := bind_eq_ok htail
  obtain ⟨_, hm2Eq⟩ := Prod.mk.inj (Result.ok_injective htail)
  subst m2
  have hhmSpec := hm_remove _ _ _ lawfulEq_arcStr hhm
  have hhsNe : ∀ x, x ≠ k → (fmLook hs.map.contents x).isSome = (fmLook m1.removed.map.contents x).isSome := by
    intro x hx
    cases hob : core.option.Option.is_some ob with
    | false =>
      simp only [hob, Bool.false_eq_true, ↓reduceIte] at hhs
      cases Result.ok_injective hhs; rfl
    | true =>
      simp only [hob, ↓reduceIte] at hhs
      obtain ⟨t1, ht1, hhs⟩ := bind_eq_ok hhs
      have ht1Eq : t1 = k := (Result.ok_injective ht1).symm
      subst t1
      obtain ⟨⟨_, hs1⟩, hins, hhs⟩ := bind_eq_ok hhs
      have hhsEq : hs1 = hs := Result.ok_injective hhs
      subst hhsEq
      have hsp := hs_insert _ _ _ lawfulEq_arcStr hins
      have h1 := congrFun hsp x
      simp only [setMem, Function.update_of_ne hx] at h1
      exact h1
  have hentVal : ent2.val = u1.entries.val ++ [(k, old, false)] := by
    unfold alloc.vec.Vec.push at hent2
    dsimp only at hent2
    split at hent2
    · cases Result.ok_injective hent2; simp [alloc.vec.Vec.from_val, List.concat_eq_append]
    · exact absurd hent2 (by simp)
  refine ⟨rfl, fun x hx => ?_, fun snaps hj => ?_⟩
  · refine lookupStrU32_of_eq_fields rfl ?_ (hhsNe x hx)
    rw [hhmSpec.1, Function.update_of_ne hx]
  · rw [journaled_some hu1] at hj
    rw [journaled_some rfl]
    refine ⟨hj.1, hj.2.imp fun lv sn ⟨hle, hrep⟩ => ?_⟩
    refine ⟨by rw [hentVal, List.length_append]; omega, ?_⟩
    have hdrop : ent2.val.drop lv.2.val = u1.entries.val.drop lv.2.val ++ [(k, old, false)] := by
      rw [hentVal, List.drop_append_of_le_length hle]
    rw [hdrop, replay_append]
    let mNew : storage.Map (alloc.sync.Arc Str) U32 :=
      { m1 with «local» := hm, removed := hs, len := len2, undo := some { u1 with entries := ent2 } }
    have hundo : replay [(k, old, false)] (overlay mNew) = overlay m1 := by
      simp only [replay, List.foldr_cons, List.foldr_nil, undoOne]
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
      · by_cases hx : x = k
        · subst hx; simp [overlay, mNew, hhmSpec.2]
        · simp [overlay, mNew, hhmSpec.1, Function.update_of_ne hx]
      · by_cases hx : x = k
        · subst hx; simp [overlay, mNew, setMem, hrem1]
        · simp [overlay, mNew, setMem, hhsNe x hx, Function.update_of_ne hx]
    rw [hundo]; exact hrep

private noncomputable def spaLoopAlias := @parse.views.ModuleViews.select_partial_axioms_loop
private noncomputable def refreshCtxLoopAlias := @parse.views.Input.refresh_context_loop

private theorem select_partial_axioms_loop_congr
    (ordG : storage.Map (alloc.sync.Arc Str) U32) (repG : storage.Base U32)
    (cur : U32) :
    ∀ (iter : core.slice.iter.Iter (U32 × U32)) (mv mv' : parse.views.ModuleViews)
      (ev ev' : env.Environment)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      parse.views.ModuleViews.select_partial_axioms_loop iter mv ev cur = .ok (r, mv', ev') →
      spaLoopAlias iter
        { mv with ordinals_by_name := ordG, repeated := repG } ev cur =
        .ok (r, { mv' with ordinals_by_name := ordG, repeated := repG }, ev') := by
  partial_induct parse.views.ModuleViews.select_partial_axioms_loop
  intro loop ih iter mv mv' ev ev' r hcall
  unfold spaLoopAlias
  rw [parse.views.ModuleViews.select_partial_axioms_loop]
  obtain ⟨⟨o, it1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  simp only [hnext, bind_ok]
  cases o with
  | none =>
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rfl
  | some p =>
    obtain ⟨mod0, disp0⟩ := p
    obtain ⟨o1, hmod, hcall⟩ := bind_eq_ok hcall
    obtain ⟨r0, hr0, hcall⟩ := bind_eq_ok hcall
    simp only [Std.uncurry_apply_pair]
    rw [hmod, bind_ok, hr0, bind_ok]
    cases r0 with
    | Err _ =>
      dsimp only at hcall ⊢
      obtain ⟨e0, he0, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [he0, bind_ok]
    | Ok val =>
      dsimp only at hcall ⊢
      by_cases heq : val = cur
      · rw [ite_eq_left heq] at hcall ⊢
        obtain ⟨e0, he0, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        rw [he0, bind_ok]
      · rw [ite_eq_right heq] at hcall ⊢
        obtain ⟨b, hinc, hcall⟩ := bind_eq_ok hcall
        have hinc' : parse.views.ModuleViews.includes { mv with ordinals_by_name := ordG, repeated := repG } cur val = .ok b := by
          unfold parse.views.ModuleViews.includes at hinc ⊢; exact hinc
        rw [hinc', bind_ok]
        by_cases hb : b = true
        · rw [ite_eq_left hb] at hcall ⊢
          obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
          obtain ⟨r1, hr1, hcall⟩ := bind_eq_ok hcall
          have hnStep : parse.views.ModuleViews.resolve_owner_decl
              { mv with ordinals_by_name := ordG, repeated := repG } val disp0 = .ok n := by
            unfold parse.views.ModuleViews.resolve_owner_decl at hn ⊢
            obtain ⟨bucket, hcop, hn⟩ := bind_eq_ok hn
            rw [hcop, bind_ok]
            cases bucket with
            | none => exact hn
            | some copies =>
              have hinner : ∀ (j : Usize) (n0 : U32 ⊕ Unit),
                  parse.views.ModuleViews.resolve_owner_decl_loop mv val copies j = .ok n0 →
                  parse.views.ModuleViews.resolve_owner_decl_loop
                    { mv with ordinals_by_name := ordG, repeated := repG } val copies j = .ok n0 := by
                intro j
                induction hrem : copies.val.length - j.val using Nat.strongRecOn generalizing j with
                | ind k ih2 =>
                  intro n0 h2
                  rw [parse.views.ModuleViews.resolve_owner_decl_loop] at h2 ⊢
                  split at h2
                  · rename_i hlt; rw [ite_eq_left hlt]
                    obtain ⟨c, hc, h2⟩ := bind_eq_ok h2
                    obtain ⟨o3, ho3, h2⟩ := bind_eq_ok h2
                    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h2
                    rw [hc, bind_ok, ho3, bind_ok, hb1, bind_ok]
                    split at h2
                    · rename_i hbt; rw [ite_eq_left hbt]; exact h2
                    · rename_i hbt; rw [ite_eq_right hbt]
                      obtain ⟨j1, hj1, h2⟩ := bind_eq_ok h2
                      have hj1Val : j1.val = j.val + 1 := by
                        have hEq := (Result.ok_injective hj1).symm
                        rw [hEq]
                        exact Leap.Refinement.Models.usize_wrapping_add_val j 1#usize
                          (by have := copies.property; have h1 : (1#usize).val = 1 := rfl; have hltNat : j.val < copies.val.length := hlt; omega)
                      rw [hj1, bind_ok]
                      exact ih2 (copies.val.length - j1.val) (by have hltNat : j.val < copies.val.length := hlt; omega) j1 rfl n0 h2
                  · rename_i hlt; rw [ite_eq_right hlt]; exact h2
              obtain ⟨answer, scan, hn⟩ := bind_eq_ok hn
              rw [hinner 0#usize answer scan, bind_ok]
              exact hn
          rw [hnStep, bind_ok, hr1, bind_ok]
          cases r1 with
          | Err _ =>
            dsimp only at hcall ⊢
            obtain ⟨e0, he0, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            rw [he0, bind_ok]
          | Ok val1 =>
            dsimp only at hcall ⊢
            obtain ⟨m, hm, hcall⟩ := bind_eq_ok hcall
            obtain ⟨o3, hgd, hcall⟩ := bind_eq_ok hcall
            obtain ⟨r2, hr2, hcall⟩ := bind_eq_ok hcall
            rw [hm, bind_ok, hgd, bind_ok, hr2, bind_ok]
            cases r2 with
            | Err _ =>
              dsimp only at hcall ⊢
              obtain ⟨e0, he0, hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
              rw [he0, bind_ok]
            | Ok val2 =>
              dsimp only at hcall ⊢
              obtain ⟨d, hd, hcall⟩ := bind_eq_ok hcall
              rw [hd, bind_ok]
              by_cases hp : d.partial = true
              · rw [ite_eq_left hp] at hcall ⊢
                obtain ⟨d1, hd1, hcall⟩ := bind_eq_ok hcall
                obtain ⟨v, hv, hcall⟩ := bind_eq_ok hcall
                obtain ⟨d2, hd2, hcall⟩ := bind_eq_ok hcall
                obtain ⟨a, ha, hcall⟩ := bind_eq_ok hcall
                obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
                obtain ⟨a1, ha1, hcall⟩ := bind_eq_ok hcall
                obtain ⟨ev2, hrepD, hcall⟩ := bind_eq_ok hcall
                have hd1Eq : d1 = d := Result.ok_injective (hd1.symm.trans hd)
                have hd2Eq : d2 = d := Result.ok_injective (hd2.symm.trans hd)
                rw [hd1Eq] at hv; rw [hd2Eq] at ha1
                rw [bind_ok, hv, bind_ok, bind_ok, ha, bind_ok, hv1, bind_ok, ha1, bind_ok, hrepD, bind_ok]
                exact ih it1 { mv with partial_definitions := v1 } mv' ev2 ev' r hcall
              · rw [ite_eq_right hp] at hcall ⊢
                obtain ⟨e0, he0, hcall⟩ := bind_eq_ok hcall
                obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
                rw [he0, bind_ok]
        · rw [ite_eq_right hb] at hcall ⊢
          obtain ⟨e0, he0, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          rw [he0, bind_ok]

private theorem select_partial_axioms_congr
    (ordG : storage.Map (alloc.sync.Arc Str) U32) (repG : storage.Base U32)
    {mv mv' : parse.views.ModuleViews} {ev ev' : env.Environment}
    {axioms : Slice (U32 × U32)} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.views.ModuleViews.select_partial_axioms mv ev axioms = .ok (r, mv', ev')) :
    parse.views.ModuleViews.select_partial_axioms { mv with ordinals_by_name := ordG, repeated := repG } ev axioms =
      .ok (r, { mv' with ordinals_by_name := ordG, repeated := repG }, ev') := by
  unfold parse.views.ModuleViews.select_partial_axioms at hcall ⊢
  obtain ⟨cur, hcur, hcall⟩ := bind_eq_ok hcall
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  rw [hcur, bind_ok, hit, bind_ok]
  exact select_partial_axioms_loop_congr ordG repG cur it mv mv' ev ev' r hcall

private theorem add_module_loop_congr_ord_rep
    (ordG : storage.Map (alloc.sync.Arc Str) U32) (repG : storage.Base U32)
    (imports : Slice U32) (mv : parse.views.ModuleViews) (modIdx : U32) :
    ∀ (clo : alloc.vec.Vec U64) (par : alloc.vec.Vec U32) (i : Usize)
      (r : (error_ast.Error error.Diagnostic × parse.views.ModuleViews) ⊕
           (parse.views.ModuleViews × alloc.vec.Vec U64 × alloc.vec.Vec U32)),
      parse.views.ModuleViews.add_module_loop imports mv modIdx clo par i = .ok r →
      (match r with | Sum.inl (_, mv') => mv' = mv | Sum.inr (mv', _, _) => mv' = mv) ∧
      parse.views.ModuleViews.add_module_loop imports { mv with ordinals_by_name := ordG, repeated := repG } modIdx clo par i =
        .ok (match r with
          | Sum.inl (e, mv') => Sum.inl (e, { mv' with ordinals_by_name := ordG, repeated := repG })
          | Sum.inr (mv', c, p) => Sum.inr ({ mv' with ordinals_by_name := ordG, repeated := repG }, c, p)) := by
  intro clo par i
  induction hn : imports.val.length - i.val using Nat.strongRecOn generalizing clo par i with
  | ind n ih =>
    intro r hcall
    rw [parse.views.ModuleViews.add_module_loop] at hcall ⊢
    split at hcall
    · rename_i hlt
      obtain ⟨imp, himp, hcall⟩ := bind_eq_ok hcall
      obtain ⟨o, hmod, hcall⟩ := bind_eq_ok hcall
      rw [ite_eq_left hlt, himp, bind_ok, hmod, bind_ok]
      cases o with
      | none =>
        obtain ⟨a0, ha0, hcall⟩ := bind_eq_ok hcall
        obtain ⟨a1, ha1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨a2, ha2, hcall⟩ := bind_eq_ok hcall
        obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
        obtain ⟨e, he, hcall⟩ := bind_eq_ok hcall
        obtain ⟨e1, he1, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall
        refine ⟨rfl, ?_⟩
        rw [ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, hs0, bind_ok, he, bind_ok, he1, bind_ok]
      | some o1 =>
        dsimp only at hcall ⊢
        obtain ⟨par1, hpar1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨s, back⟩, hs, hcall⟩ := bind_eq_ok hcall
        obtain ⟨i2, hi2, hcall⟩ := bind_eq_ok hcall
        obtain ⟨v, hclo, hcall⟩ := bind_eq_ok hcall
        obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
        obtain ⟨i3, hi3, hcall⟩ := bind_eq_ok hcall
        have hltNat : i.val < imports.val.length := hlt
        have hi3Val : i3.val = i.val + 1 := by
          have hEq := (Result.ok_injective hi3).symm
          rw [hEq]
          exact Leap.Refinement.Models.usize_wrapping_add_val i 1#usize
            (by have := imports.property; have h1 : (1#usize).val = 1 := rfl; omega)
        obtain ⟨hmvEq, hih⟩ := ih (imports.val.length - i3.val) (by omega) (back s2) par1 i3 rfl r hcall
        refine ⟨hmvEq, ?_⟩
        simp only [hpar1, hs, bind_ok, Std.uncurry_apply_pair, hi2, hclo, hs2, hi3]
        exact hih
    · rename_i hlt
      cases Result.ok_injective hcall
      refine ⟨rfl, ?_⟩
      rw [ite_eq_right hlt]

private theorem refresh_context_loop_congr_ord_rep
    (ordG : storage.Map (alloc.sync.Arc Str) U32) (repG : storage.Base U32)
    (s : parse.Input) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names out : Array (Option U32) 25#usize),
      parse.views.Input.refresh_context_loop iter s names = .ok out →
      refreshCtxLoopAlias iter
        { s with views := { s.views with ordinals_by_name := ordG, repeated := repG } } names = .ok out := by
  partial_induct parse.views.Input.refresh_context_loop
  intro loop ih iter names out hcall
  unfold refreshCtxLoopAlias
  rw [parse.views.Input.refresh_context_loop]
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  simp only [hnext, bind_ok]
  cases o with
  | none => exact hcall
  | some p =>
    obtain ⟨i, text⟩ := p
    obtain ⟨o1, ho1, hcall⟩ := bind_eq_ok hcall
    have ho1' : parse.views.Input.spelling
        { s with views := { s.views with ordinals_by_name := ordG, repeated := repG } } text = .ok o1 := by
      unfold parse.views.Input.spelling parse.views.ModuleViews.visible parse.views.ModuleViews.includes at ho1 ⊢
      exact ho1
    obtain ⟨a, ha, hcall⟩ := bind_eq_ok hcall
    simp only [Std.uncurry_apply_pair, ho1', bind_ok, ha]
    exact ih iter1 a out hcall

private theorem refresh_context_congr_ord_rep
    (ordG : storage.Map (alloc.sync.Arc Str) U32) (repG : storage.Base U32)
    {s s' : parse.Input} {force : Bool}
    (hcall : parse.views.Input.refresh_context s force = .ok s') :
    s'.views.ordinals_by_name = s.views.ordinals_by_name ∧
    s'.views.repeated = s.views.repeated ∧
    parse.views.Input.refresh_context
      { s with views := { s.views with ordinals_by_name := ordG, repeated := repG } } force =
      .ok { s' with views := { s'.views with ordinals_by_name := ordG, repeated := repG } } := by
  unfold parse.views.Input.refresh_context at hcall ⊢
  obtain ⟨sl, hsl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨it0, hit0, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  obtain ⟨names1, hloop, hcall⟩ := bind_eq_ok hcall
  have hloop' : parse.views.Input.refresh_context_loop iter
      { s with views := { s.views with ordinals_by_name := ordG, repeated := repG } }
      (Array.repeat 25#usize none) = .ok names1 :=
    refresh_context_loop_congr_ord_rep ordG repG s iter _ names1 hloop
  rw [hsl, bind_ok, hit0, bind_ok, hiter, bind_ok, hloop', bind_ok]
  simp only [lift, bind_ok, Layered.Check.refreshed_mask_eq] at hcall ⊢
  cases force <;> simp only [↓reduceIte, Bool.false_eq_true] at hcall ⊢
  case false =>
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    rw [hb, bind_ok]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hcall ⊢
    case true =>
      cases Result.ok_injective hcall
      exact ⟨rfl, rfl, rfl⟩
  all_goals
    obtain ⟨gen, hgen, hcall⟩ := bind_eq_ok hcall
    obtain ⟨ctx, hctx, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact ⟨rfl, rfl, by rw [hgen, bind_ok, hctx, bind_ok]⟩

private theorem clear_dependencies_congr_ord_rep
    (ordG : storage.Map (alloc.sync.Arc Str) U32) (repG : storage.Base U32)
    {s s' : parse.Input} (hcall : parse.Input.clear_dependencies s = .ok s') :
    s'.views = s.views ∧
    parse.Input.clear_dependencies
      { s with views := { s.views with ordinals_by_name := ordG, repeated := repG } } =
      .ok { s' with views := { s'.views with ordinals_by_name := ordG, repeated := repG } } := by
  unfold parse.Input.clear_dependencies at hcall ⊢
  obtain ⟨nm, hnm, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v, hv, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  exact ⟨rfl, by rw [hnm, bind_ok, hv, bind_ok]⟩

private theorem repM_of_views_change {s : parse.Input} {mv' : parse.views.ModuleViews}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr)
    (hown : mv'.owners = s.views.owners)
    (hcur : mv'.current = s.views.current)
    (hloc : mv'.«local» = s.views.«local»)
    (hclo : mv'.closures = s.views.closures)
    (hviews : RepViews { s with views := mv' } k g.rows)
    (hmarks : RepMarksM { s with views := mv' } k g ctr)
    (hfp : FingerprintsValidFor { s with views := mv' } s.fingerprints) :
    RepM { s with views := mv' } k g ctr :=
  repM_of_views_change_marks hrep rfl hown hcur hloc hclo hviews hmarks hfp

private theorem repViews_replace_ord {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl}
    {ord' : storage.Map (alloc.sync.Arc Str) U32}
    (hv : RepViews s k rows)
    (hord : ∀ (idx ord : U32) (art : Model.Installed),
      lookupModU32 s.views.modules idx = .ok (some ord) →
      k.artifactOf (UInt32.ofNat idx.val) = some art →
      ∃ rawNm,
        storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s.views.names ⟨BitVec.ofNat System.Platform.numBits ord.val⟩ = .ok (some rawNm) ∧
        strToUTF8? rawNm = some art.name ∧
        lookupStrU32 ord' rawNm = .ok (some ord))
    (hact : ∀ (v : Model.View) (nm : String) (idx curOrd : U32),
      k.view = some v →
      k.nativeNameOf v.module = some nm →
      UInt32.ofNat idx.val = v.module →
      lookupModU32 s.views.modules idx = .ok (some curOrd) →
      ∃ rawNm,
        storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s.views.names ⟨BitVec.ofNat System.Platform.numBits curOrd.val⟩ = .ok (some rawNm) ∧
        strToUTF8? rawNm = some nm ∧
        lookupStrU32 ord' rawNm = .ok (some curOrd))
    (hordFlat : ord'.flat = none) :
    RepViews { s with views := { s.views with ordinals_by_name := ord' } } k rows := by
  let s' : parse.Input := { s with views := { s.views with ordinals_by_name := ord' } }
  have hExtF : ArenasExtend s s' := (arenasExtend_of_eq (s := s) (s' := s') rfl rfl rfl).1
  have hExtB : ArenasExtend s' s := (arenasExtend_of_eq (s := s) (s' := s') rfl rfl rfl).2
  have hdr : ∀ raw r, DenotesRow s' raw r ↔ DenotesRow s raw r := fun raw r =>
    ⟨fun h => h.mono hExtB, fun h => h.mono hExtF⟩
  have hrel : ∀ h nm, RelocatedFrom s' h nm ↔ RelocatedFrom s h nm := fun h nm =>
    ⟨fun hr => hr.mono hExtB (fun _ _ h => h) (fun _ _ h => h),
     fun hr => hr.mono hExtF (fun _ _ h => h) (fun _ _ h => h)⟩
  exact { hv with
    ordinalsByNameFlatNone := hordFlat
    registryMatch :=
      ⟨hv.registryMatch.1, hv.registryMatch.2.1, hv.registryMatch.2.2.1,
       hv.registryMatch.2.2.2.1, hv.registryMatch.2.2.2.2.1,
       hv.registryMatch.2.2.2.2.2.1,
       fun idx₁ idx₂ ord₁ ord₂ h1 h2 => by
         have h0 := hv.registryMatch.2.2.2.2.2.2.1 idx₁ idx₂ ord₁ ord₂ h1 h2
         exact ⟨h0.1, by simpa only [parse.views.ModuleViews.includes] using h0.2⟩,
       hord, hact⟩
    ownersMatch :=
      ⟨by simpa only [parse.views.Input.has_unowned_declarations] using hv.ownersMatch.1,
       fun h raw r hrow hden => hv.ownersMatch.2 h raw r hrow ((hdr raw r).mp hden)⟩
    viewMatch :=
      ⟨hv.viewMatch.1, hv.viewMatch.2.1,
       fun v hkv => by
         obtain ⟨curOrd, idx, h1, h2, h3, h4, h5, h6, h7⟩ := hv.viewMatch.2.2.1 v hkv
         exact ⟨curOrd, idx, h1, h2, h3,
           fun ord => by simpa only [parse.views.ModuleViews.includes] using h4 ord,
           h5, h6, h7⟩,
       fun h nm hsome hdn0 => by
         simpa only [parse.views.ModuleViews.visible, parse.views.ModuleViews.includes] using
           hv.viewMatch.2.2.2 h nm hsome hdn0⟩
    displayRouting :=
      ⟨hv.displayRouting.1,
       fun disp actual hloc => by
         have h0 := hv.displayRouting.2.1 disp actual hloc
         exact ⟨h0.1, h0.2.1, fun hsome => by
           simpa only [parse.views.ModuleViews.visible, parse.views.ModuleViews.includes] using h0.2.2 hsome⟩,
       hv.displayRouting.2.2.1, hv.displayRouting.2.2.2⟩
    quotientDisplay := fun h raw r qk fam eqName hrow hden =>
      hv.quotientDisplay h raw r qk fam eqName hrow ((hdr raw r).mp hden)
    rootQuotEqTether := fun hrt fam eqName hex hown => by
      obtain ⟨disp, key, dEq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv.rootQuotEqTether hrt fam eqName hex hown
      exact ⟨disp, key, dEq, h1, h2,
        by simpa only [parse.views.Input.visible_constant, parse.views.ModuleViews.visible,
          parse.views.ModuleViews.includes] using h3,
        h4, h5, h6,
        by simpa only [parse.views.ModuleViews.visible, parse.views.ModuleViews.includes] using h7, h8⟩
    effectiveForward := fun r hr => by
      obtain ⟨h, raw, h1, h2⟩ := hv.effectiveForward r hr
      exact ⟨h, raw, h1, (hdr raw r).mpr h2⟩
    effectiveBackward := fun h raw hrow => by
      obtain ⟨r, h1, h2⟩ := hv.effectiveBackward h raw hrow
      exact ⟨r, h1, (hdr raw r).mpr h2⟩
    maskedExact := hv.maskedExact.imp fun {raw m} hm => ⟨(hdr raw m.original).mpr hm.1, hm.2⟩
    closureSupport := fun idx₁ ord₁ ord₂ h1 h2 =>
      hv.closureSupport idx₁ ord₁ ord₂ h1 (by simpa only [parse.views.ModuleViews.includes] using h2)
    mintedStrRelocated := fun h par suf sufStr dH dnH h1 h2 h3 h4 => by
      obtain ⟨hnc, dnPar, hrf, heq⟩ := hv.mintedStrRelocated h par suf sufStr dH dnH h1 h2 h3 h4
      exact ⟨hnc, dnPar, (hrel par dnPar).mpr hrf, heq⟩
    nativesValid := fun idx raw hnat =>
      hv.nativesValid idx raw (by simpa only [parse.views.Input.native_module_name] using hnat)
    fixedSupportLocal := hv.fixedSupportLocal
    fixedSupportCopyOwner := hv.fixedSupportCopyOwner }

private theorem fingerprintsAgree_replace_ord (s : parse.Input)
    (ord' : storage.Map (alloc.sync.Arc Str) U32) :
    FingerprintsAgree s { s with views := { s.views with ordinals_by_name := ord' } } :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem repM_build_ghost {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modName : Str} {modStr : String}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hkViewNone : k.view = none)
    (hstr : strToUTF8? modName = some modStr)
    (hnoArt : ∀ a ∈ k.artifacts, a.2.2.name ≠ modStr) :
    let mkGhostMark (m : SavedMark) : SavedMark :=
      { m with inpC := { m.inpC with views :=
          { m.inpC.views with
            ordinals_by_name := hideKey m.inpC.views.ordinals_by_name modName } } }
    let sG : parse.Input :=
      { s with views := { s.views with
          ordinals_by_name := hideKey s.views.ordinals_by_name modName } }
    let gG : RepGhost := { rows := g.rows, marks := g.marks.map mkGhostMark }
    RepM sG k gG ctr := by
  intro mkGhostMark sG gG
  have hrawNe : ∀ (idx : U32) (art : Model.Installed) (rawNm : alloc.sync.Arc Str),
      k.artifactOf (UInt32.ofNat idx.val) = some art →
      strToUTF8? rawNm = some art.name → rawNm ≠ modName := by
    intro idx art rawNm hart hraw heq
    subst heq; rw [hstr] at hraw
    have hmem : ∃ p ∈ k.artifacts, p.2.2 = art := by
      unfold Model.KM.artifactOf at hart
      cases hfind : k.artifacts.find? (fun p => p.1 == UInt32.ofNat idx.val) with
      | none => rw [hfind] at hart; cases hart
      | some p =>
        rw [hfind] at hart
        exact ⟨p, List.mem_of_find?_eq_some hfind, Option.some.inj hart⟩
    obtain ⟨p, hp, rfl⟩ := hmem
    exact hnoArt p hp (Option.some.inj hraw).symm
  have hviewsG : RepViews sG k gG.rows :=
    repViews_replace_ord hrep.views
      (fun idx ord art hmod hart => by
        obtain ⟨rawNm, hget, hraw, hlook⟩ := hrep.views.registryMatch.2.2.2.2.2.2.2.1 idx ord art hmod hart
        exact ⟨rawNm, hget, hraw, lookupStrU32_hideKey_some (hrawNe idx art rawNm hart hraw) hlook⟩)
      (fun v _ _ _ hkv => by rw [hkViewNone] at hkv; cases hkv)
      hrep.views.ordinalsByNameFlatNone
  have hmarksG : RepMarksM sG k gG ctr := {
    mark := fun i m hm => by
      simp only [gG, List.getElem?_map] at hm
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        have hok0 := hrep.marks.mark i m0 h0
        have hlenG : gG.marks.length = g.marks.length := List.length_map _
        rw [hlenG]
        exact {
          packed :=
            { hok0.packed with
              bounded := ⟨hok0.packed.bounded.packed, hok0.packed.bounded.extra,
                hok0.packed.bounded.levelArgs, hok0.packed.bounded.wideMasks,
                hok0.packed.bounded.nats, hok0.packed.bounded.strs,
                hok0.packed.bounded.freeBounds, hok0.packed.bounded.levels,
                hok0.packed.bounded.names, hok0.packed.bounded.nameKeys⟩
              unleased := hok0.packed.unleased
              baseCoherence := by
                obtain ⟨img, hsb, hext⟩ := hok0.packed.baseCoherence
                exact ⟨img, hsb, fun img1 himg => by obtain ⟨w⟩ := hext img1 himg; exact ⟨{ w with packedLe := w.packedLe }⟩⟩
              ownerMapOK := hok0.packed.ownerMapOK }
          live := hok0.live
          entry := hok0.entry
          literals := ⟨hok0.literals.cached, hok0.literals.memo⟩
          stringPackageSafe :=
            ⟨fun hsp0 nm hnm => by
              obtain ⟨text, h, d, hst, hcell, hsp1, hdecl, huns, hpart0, hdn⟩ := hok0.stringPackageSafe.1 hsp0 nm hnm
              exact ⟨text, h, d, hst, hcell,
                by simpa only [mkGhostMark, parse.views.Input.spelling, parse.views.Input.visible_constant,
                  parse.views.ModuleViews.visible, parse.views.ModuleViews.includes] using hsp1,
                hdecl, huns, hpart0, hdn⟩,
             hok0.stringPackageSafe.2⟩
          natLitVisible := hok0.natLitVisible
          idle := hok0.idle
          declsClosed := hok0.declsClosed
          baseHolder := hok0.baseHolder
          owner := hok0.owner
          terms := hok0.terms
          names := hok0.names
          memoLen := hok0.memoLen
          count := hok0.count
          stringFlag := hok0.stringFlag
          agrees := hok0.agrees
          viewsMark := hok0.viewsMark }
    readers := by
      have hlenG : gG.marks.length = g.marks.length := List.length_map _
      rw [hlenG]; exact hrep.marks.readers
    transaction := by
      simp only [gG, List.head?_map, Option.map_map, Function.comp_def, mkGhostMark]
      exact hrep.marks.transaction
    parents := fun i m hm => by
      simp only [gG, List.getElem?_map] at hm ⊢
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        simp only [Option.map_map, Function.comp_def, mkGhostMark]
        exact hrep.marks.parents i m0 h0
    owners := by
      have hmap : gG.marks.map (·.cp.owner) = g.marks.map (·.cp.owner) := by
        simp [gG, List.map_map, Function.comp_def, mkGhostMark]
      refine ⟨hmap ▸ hrep.marks.owners.1, fun m hm => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.owners.2 m0 hm0
    journaled := by
      have hrev : gG.marks.reverse.map (·.e0) = g.marks.reverse.map (·.e0) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      rw [hrev]; exact hrep.marks.journaled
    modules := by
      have hrev : gG.marks.reverse.map (fun m => mapSnap m.inpC.views.modules) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.modules) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      refine ⟨by dsimp only [sG]; rw [hrev]; exact hrep.marks.modules.1, fun m hm => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.modules.2 m0 hm0
    ordinals := by
      have hrev : gG.marks.reverse.map (fun m => mapSnap m.inpC.views.ordinals_by_name) =
          (g.marks.reverse.map (fun m => mapSnap m.inpC.views.ordinals_by_name)).map (hideSnap modName) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark, mapSnap_hideKey]
      refine ⟨by dsimp only [sG]; rw [hrev]; exact journaled_hideKey modName hrep.marks.ordinals.1, fun m hm => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.ordinals.2 m0 hm0
    artifacts := by
      have hrev : gG.marks.reverse.map (fun m => mapSnap m.inpC.views.artifacts) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.artifacts) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      refine ⟨by dsimp only [sG]; rw [hrev]; exact hrep.marks.artifacts.1, fun m hm => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.artifacts.2 m0 hm0
    copies := by
      have hrev : gG.marks.reverse.map (fun m => mapSnap m.inpC.views.copies) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.copies) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      refine ⟨by dsimp only [sG]; rw [hrev]; exact hrep.marks.copies.1, fun m hm => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.copies.2 m0 hm0
    copyOf := by
      have hrev : gG.marks.reverse.map (fun m => mapSnap m.inpC.views.copy_of) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.copy_of) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      refine ⟨by dsimp only [sG]; rw [hrev]; exact hrep.marks.copyOf.1, fun m hm => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.copyOf.2 m0 hm0
    ownerUndo := by
      have hrev : gG.marks.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) =
          g.marks.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      refine ⟨by dsimp only [sG]; rw [hrev]; exact hrep.marks.ownerUndo.1, fun m hm => ?_, fun hemp => ?_⟩
      · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
        exact hrep.marks.ownerUndo.2.1 m0 hm0
      · exact hrep.marks.ownerUndo.2.2 (List.map_eq_nil_iff.mp hemp)
    repeatedWF := hrep.marks.repeatedWF
    parentsIdentitiesWF := hrep.marks.parentsIdentitiesWF
    viewChain := by
      have hpw := hrep.marks.viewChain
      rw [List.pairwise_append] at hpw ⊢
      refine ⟨?_, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      · have hrev : gG.marks.reverse.map (·.inpC.views) =
            (g.marks.reverse).map (fun m => (mkGhostMark m).inpC.views) := by
          simp [gG, List.map_reverse, List.map_map, Function.comp_def]
        rw [hrev, List.pairwise_map]
        have hpw1 := List.pairwise_map.mp hpw.1
        refine List.Pairwise.imp_of_mem (fun {m1 m2} _ _ hvp => ?_) hpw1
        exact ⟨hvp.lengths, hvp.closures, hvp.names, hvp.parents, hvp.identities, hvp.repeated, hvp.blocks, hvp.active⟩
      · simp only [List.mem_singleton] at hb; subst hb
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
        have hvp := hpw.2.2 m0.inpC.views (List.mem_map.mpr ⟨m0, List.mem_reverse.mpr hm0, rfl⟩) s.views (by simp)
        exact ⟨hvp.lengths, hvp.closures, hvp.names, hvp.parents, hvp.identities, hvp.repeated, hvp.blocks, hvp.active⟩
    chain := by
      have hrev : gG.marks.reverse.map (·.inpC.t) = g.marks.reverse.map (·.inpC.t) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      rw [hrev]; exact hrep.marks.chain
    nameChain := by
      have hrev : gG.marks.reverse.map (·.inpC.env) = g.marks.reverse.map (·.inpC.env) := by
        simp [gG, List.map_reverse, List.map_map, Function.comp_def, mkGhostMark]
      rw [hrev]; exact hrep.marks.nameChain
    depUndo := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.depUndo m0 hm0
    outermost := fun hemp => hrep.marks.outermost (List.map_eq_nil_iff.mp hemp)
    depUndoDesc := by
      have hmap : gG.marks.map (·.cp.dependency_undo.val) = g.marks.map (·.cp.dependency_undo.val) := by
        simp [gG, List.map_map, Function.comp_def, mkGhostMark]
      rw [hmap]; exact hrep.marks.depUndoDesc
    outermostUndo := fun m hm => by
      simp only [gG, List.getLast?_map] at hm
      cases h0 : g.marks.getLast? with
      | none => rw [h0] at hm; cases hm
      | some m0 => rw [h0] at hm; cases Option.some.inj hm; exact hrep.marks.outermostUndo m0 h0
    constant := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.constant m0 hm0
    natives := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.natives m0 hm0
    savedBaseLen := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.savedBaseLen m0 hm0
    savedPackedHints := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.savedPackedHints m0 hm0
    savedBaseImage := fun m hm img himg => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.savedBaseImage m0 hm0 img himg
    model := {
      lenEq := by simp [gG, hrep.marks.model.lenEq]
      markBounds := hrep.marks.model.markBounds
      markDesc := hrep.marks.model.markDesc
      markArtBounds := hrep.marks.model.markArtBounds
      markArtDesc := hrep.marks.model.markArtDesc
      markIdentity := fun i hi => by
        have hi0 : i < g.marks.length := by simpa [gG] using hi
        have h0 := hrep.marks.model.markIdentity i hi0
        have hextC : ArenasExtend (g.marks[i]'hi0).inpC (mkGhostMark (g.marks[i]'hi0)).inpC :=
          ArenasExtend.refl _
        simpa only [gG, List.getElem_map, mkGhostMark] using DeclIdentityOK.of_arenasExtend hextC h0
      markChecked := fun i hi => hrep.marks.model.markChecked i (by simpa [gG] using hi) }
    markViews := fun i m mk hm hmk => by
      simp only [gG, List.getElem?_map] at hm
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        have hmv := hrep.marks.markViews i m0 mk h0 hmk
        have hmkViewNone : mk.view = none := by
          cases hv : mk.view with
          | none => rfl
          | some v =>
            have hact := (hinv.marksView i mk hmk (by simp [hv])).1
            rw [hv, hkViewNone] at hact; cases hact
        refine ⟨hmv.1, repViews_replace_ord hmv.2 (fun idx ord art hmod hart => ?_)
          (fun v _ _ _ hkv => by simp only [hmkViewNone] at hkv; cases hkv)
          hmv.2.ordinalsByNameFlatNone⟩
        obtain ⟨rawNm, hget, hraw, hlook⟩ := hmv.2.registryMatch.2.2.2.2.2.2.2.1 idx ord art hmod hart
        have hartK : k.artifactOf (UInt32.ofNat idx.val) = some art := by
          unfold Model.KM.artifactOf at hart ⊢
          cases hfind : (k.artifactsAt mk.artLen).find? (fun p => p.1 == UInt32.ofNat idx.val) with
          | none => rw [hfind] at hart; cases hart
          | some p =>
            rw [hfind] at hart
            have hpMem : p ∈ k.artifacts :=
              (Model.KM.artifactsAt_sublist k mk.artLen).subset (List.mem_of_find?_eq_some hfind)
            have hp1 : p.1 = UInt32.ofNat idx.val := by simpa using List.find?_some hfind
            cases hfindK : k.artifacts.find? (fun q => q.1 == UInt32.ofNat idx.val) with
            | none =>
              have := List.find?_eq_none.mp hfindK p hpMem
              simp [hp1] at this
            | some q =>
              have hqMem := List.mem_of_find?_eq_some hfindK
              have hq1 : q.1 = UInt32.ofNat idx.val := by simpa using List.find?_some hfindK
              have hpq : p = q := by
                have hnd := hinv.artifactsNodup.1
                obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hpMem
                obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem hqMem
                have h1 : (k.artifacts.map Prod.fst)[i1]'(by simpa using hi1) = UInt32.ofNat idx.val := by
                  rw [List.getElem_map, hg1, hp1]
                have h2 : (k.artifacts.map Prod.fst)[i2]'(by simpa using hi2) = UInt32.ofNat idx.val := by
                  rw [List.getElem_map, hg2, hq1]
                have hiEq : i1 = i2 := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
                subst hiEq; exact hg1.symm.trans hg2
              subst hpq; exact hart
        exact ⟨rawNm, hget, hraw, lookupStrU32_hideKey_some (hrawNe idx art rawNm hartK hraw) hlook⟩
    rootView := fun i m mk hm hmk hv => by
      simp only [gG, List.getElem?_map] at hm
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        exact hrep.marks.rootView i m0 mk h0 hmk hv }
  exact repM_of_views_change_marks (mv' := sG.views) (g' := gG) hrep rfl rfl rfl rfl rfl hviewsG hmarksG
    (hrep.caches.fingerprints.mono (fingerprintsAgree_replace_ord s _))

private theorem flatBaseOK_push {T : Type} {inst : storage.PageRecord T}
    {b b' : storage.Base T} {x : T}
    (hfb : FlatBaseOK inst b) (hpush : storage.Base.push b x = .ok b') :
    FlatBaseOK inst b' := by
  have hlenVal : b'.len.val = b.len.val + 1 := Layered.Check.base_push_len_succ hpush
  unfold storage.Base.push at hpush
  obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨len, _, hpush⟩ := bind_eq_ok hpush
  cases hf : b.flat with
  | none =>
    rw [hf] at hpush
    obtain ⟨v, hv, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hvLen : v.val.length = b.values.val.length + 1 := by
      unfold alloc.vec.Vec.push at hv
      dsimp only at hv
      split at hv
      · cases Result.ok_injective hv; simp
      · exact absurd hv (by simp)
    exact FlatBaseOK.mk (by simp only [hvLen, hlenVal]; have := hfb.valuesLe; omega)
      (fun _ => by simp only [hvLen, hlenVal, hfb.memLen hf]) (fun fl hfl => by cases hfl)
  | some fl =>
    rw [hf] at hpush
    obtain ⟨v, hv, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hvLen : v.val.length = fl.tail.val.length + 1 := by
      unfold alloc.vec.Vec.push at hv
      dsimp only at hv
      split at hv
      · cases Result.ok_injective hv; simp
      · exact absurd hv (by simp)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfb.flatOK fl hf
    dsimp only at hlenVal
    refine FlatBaseOK.mk (by simp only [h4, List.length_nil]; exact Nat.zero_le _)
      (fun h => by cases h) (fun fl' hfl' => ?_)
    cases Option.some.inj hfl'
    exact ⟨h1, by dsimp only; omega, by dsimp only; omega, h4, h5, h6, h7⟩

private theorem ordinals_hideKey_insert
    {m : storage.Map (alloc.sync.Arc Str) U32} {u : storage.MapUndo (alloc.sync.Arc Str) U32}
    {k : Str} {v : U32}
    (hu : m.undo = some u)
    (hloc : fmLook m.local.contents k = none)
    (hroom : u.entries.val.length < Usize.max)
    (hinsLoc : ∃ p, std.collections.hash.map.HashMap.insert
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.local k v = .ok p) :
    ∃ mG,
      storage.Map.insert
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (core.clone.CloneArc Str)
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (hideKey m k) k v = .ok mG := by
  unfold storage.Map.insert
  have hundoG : (hideKey m k).undo = some { u with
      entries := alloc.vec.Vec.from
        (u.entries.val.map fun e => (e.1, e.2.1, decide (e.1 = k)))
        (by rw [List.length_map]; exact u.entries.property) } := by
    simp [hideKey, hu]
  have hckG : storage.Map.contains_key
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord
      (hideKey m k) k = .ok false := by
    unfold storage.Map.contains_key
    have hgetG : storage.Map.get
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (hideKey m k) k = .ok none := by
      unfold storage.Map.get
      have hget : std.collections.hash.map.HashMap.get
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          (hideKey m k).local k = .ok none := by
        unfold std.collections.hash.map.HashMap.get
        rw [search_find (f := id) (fun _ => rfl) lawfulEq_arcStr k, bind_ok]
        change Result.ok ((m.local.contents.entries.find? (fun p => decide (p.1 = k))).map Prod.snd) = Result.ok none
        rw [find_eq_fmLook, hloc]; rfl
      rw [hget, bind_ok]
      cases hf : m.flat with
      | none => simp [hideKey, hf, core.option.Option.is_none]
      | some f =>
        simp only [hideKey, hf, core.option.Option.is_none]
        have hrem : std.collections.hash.set.HashSet.contains
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
            (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            (onlyRemoved k) k = .ok true := by
          unfold std.collections.hash.set.HashSet.contains
          rw [search_find (f := id) (fun _ => rfl) lawfulEq_arcStr k, bind_ok]
          change Result.ok (((onlyRemoved k).map.contents.entries.find? (fun p => decide (p.1 = k))).isSome) = Result.ok true
          rw [find_eq_fmLook]; simpa using fmLook_onlyRemoved k k
        rw [hrem]; simp
    rw [hgetG, bind_ok]; rfl
  have hremEx : ∃ p, std.collections.hash.set.HashSet.remove
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      (onlyRemoved k) k = .ok p := by
    unfold std.collections.hash.set.HashSet.remove std.collections.hash.map.HashMap.remove
    rw [search_find (f := id) (fun _ => rfl) lawfulEq_arcStr k, bind_ok]
    cases List.find? _ _ <;> simp [bind_ok]
  obtain ⟨⟨remV, hsV⟩, hremV⟩ := hremEx
  obtain ⟨⟨oldV, hmV⟩, hhmV⟩ := hinsLoc
  have hcond : (decide ((alloc.vec.Vec.from (u.entries.val.map fun e => (e.1, e.2.1, decide (e.1 = k)))
      (by rw [List.length_map]; exact u.entries.property)).val.length + 1 ≤ U32.max) ||
      decide ((alloc.vec.Vec.from (u.entries.val.map fun e => (e.1, e.2.1, decide (e.1 = k)))
      (by rw [List.length_map]; exact u.entries.property)).val.length + 1 ≤ Usize.max)) = true := by
    simp [hroom]
  cases hf : m.flat with
  | none =>
    simp only [hideKey, hf, hu, Option.map_some, core.option.Option.is_none, core.option.Option.is_some,
      Option.isNone_none, Option.isNone_some, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, bind_ok, Std.bind_tc_ok,
      Std.uncurry_apply_pair, core.option.Option.as_ref, core.option.Option.map,
      storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once,
      alloc.sync.Arc.clone, hremV, hhmV, core.option.Option.as_mut,
      core.option.Option.unwrapMut0T0]
    unfold alloc.vec.Vec.push; dsimp only; rw [dite_eq_left hcond]; simp only [bind_ok]
    exact ⟨_, rfl⟩
  | some fl =>
    simp only [hideKey, hf, hu, Option.map_some, core.option.Option.is_none, core.option.Option.is_some,
      Option.isNone_some, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hckG' : storage.Map.contains_key
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        { m with
          flat := some fl
          removed := onlyRemoved k
          undo := some { u with
            entries := alloc.vec.Vec.from
              (u.entries.val.map fun e => (e.1, e.2.1, decide (e.1 = k)))
              (by rw [List.length_map]; exact u.entries.property) } } k = .ok false := by
      simpa only [hideKey, hf, hu, Option.map_some] using hckG
    simp only [hckG', bind_ok, Std.bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, core.option.Option.as_ref, core.option.Option.map,
      storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once,
      alloc.sync.Arc.clone, hremV, hhmV, core.option.Option.as_mut,
      core.option.Option.unwrapMut0T0]
    unfold alloc.vec.Vec.push; dsimp only; rw [dite_eq_left hcond]; simp only [bind_ok]
    exact ⟨_, rfl⟩

private theorem opaque_mask_loop_ghost
    {mv : parse.views.ModuleViews} {all : Bool} {exposed : Slice U32}
    {current : U32} {bits : alloc.vec.Vec U64} {i : Usize} {msg : Str}
    {ordG : storage.Map (alloc.sync.Arc Str) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result (Option (alloc.sync.Arc synthetic.OpaqueMask)) (error_ast.Error error.Diagnostic) ⊕
      alloc.sync.Arc synthetic.OpaqueMask}
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (run : let b := Twin.Body.Kernel.parse.views.ModuleViews.opaque_mask_loop exposed mv all current bits i msg
      b.eval b.entry q = .ok (r, rest)) :
    parse.views.ModuleViews.opaque_mask_loop exposed { mv with ordinals_by_name := ordG }
      all current bits i msg = .ok r := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.views.ModuleViews.opaque_mask_loop.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice U32 × parse.views.ModuleViews × Bool × U32 × alloc.vec.Vec U64 × Usize × Str) q w mid =>
      (∃ used, q = used ++ mid) ∧
      (FlatBaseOK GetKind.VecU64.kind.record p.2.1.closures →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.opaque_mask_loop p.1 { p.2.1 with ordinals_by_name := ordG }
          p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = .ok w))
    _ ?_ () (exposed, mv, all, current, bits, i, msg) q r rest run).2 hc hq
  intro _ ⟨xs, v, expose, cur, words, idx, text⟩ cc ih start out stop h
  refine ⟨member_prefix (fun j x a b c hs => (ih j x a b c hs).1) _ _ h, ?_⟩
  intro closures legal
  rw [parse.views.ModuleViews.opaque_mask_loop]
  dsimp only at h ⊢
  by_cases more : idx < xs.len
  · rw [dite_eq_left more] at h
    rw [ite_eq_left more]
    obtain ⟨key, index, h⟩ := bind_lift_ok h
    obtain ⟨entry, _, lookup, h⟩ := bind_body_ok h
    have lookup' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 legal lookup
    have after := cursor_after legal lookup
    obtain ⟨owner, resolve, h⟩ := bind_lift_ok h
    rw [index, bind_ok, lookup', bind_ok, resolve, bind_ok]
    cases owner with
    | Err _ => exact (MBody.evalWith_lift_ok h).1
    | Ok val =>
      dsimp only at h ⊢
      obtain ⟨step, mid, stepRun, h⟩ := MBody.evalWith_bind_ok h
      by_cases self : val = cur
      · rw [dite_eq_left self] at stepRun
        rw [ite_eq_left self, bind_ok]
        cases Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
        obtain ⟨next, nextRun, h⟩ := bind_lift_ok h
        obtain ⟨err, errRun, nextRun⟩ := bind_eq_ok nextRun
        cases Result.ok_injective nextRun
        simp only [errRun, bind_ok]
        exact (MBody.evalWith_lift_ok h).1
      · rw [dite_eq_right self] at stepRun
        rw [ite_eq_right self]
        obtain ⟨included, _, inc, stepRun⟩ := bind_body_ok stepRun
        have inc' := Leap.Host.Transfer.parse.views.ModuleViews.includes_src closures after inc
        have read : parse.views.ModuleViews.includes { v with ordinals_by_name := ordG } cur val =
            .ok included := by
          unfold parse.views.ModuleViews.includes at inc' ⊢
          exact inc'
        rw [read, bind_ok]
        obtain ⟨checked, unchanged⟩ := MBody.evalWith_lift_ok stepRun
        have legalMid : AllReplies (LegalReply pureClosures own) mid := unchanged ▸ cursor_after after inc
        by_cases imported : included = true
        · rw [ite_eq_left imported] at checked ⊢
          obtain ⟨offset, cast, checked⟩ := bind_eq_ok checked
          obtain ⟨word, div, checked⟩ := bind_eq_ok checked
          obtain ⟨shift, rem, checked⟩ := bind_eq_ok checked
          obtain ⟨bit, shl, checked⟩ := bind_eq_ok checked
          obtain ⟨prior, fetch, checked⟩ := bind_eq_ok checked
          obtain ⟨seen, test, checked⟩ := bind_eq_ok checked
          rw [cast, bind_ok, div, bind_ok, rem, bind_ok, shl, bind_ok, fetch, bind_ok, test, bind_ok]
          by_cases duplicate : (seen != 0#u64) = true
          · rw [ite_eq_left duplicate] at checked ⊢
            obtain ⟨err, errRun, checked⟩ := bind_eq_ok checked
            cases Result.ok_injective checked
            obtain ⟨next, nextRun, h⟩ := bind_lift_ok h
            cases Result.ok_injective nextRun
            simp only [errRun, bind_ok]
            exact (MBody.evalWith_lift_ok h).1
          · rw [ite_eq_right duplicate] at checked ⊢
            obtain ⟨⟨old, put⟩, update, checked⟩ := bind_eq_ok checked
            obtain ⟨new, set, checked⟩ := bind_eq_ok checked
            obtain ⟨j, advance, checked⟩ := bind_eq_ok checked
            cases Result.ok_injective checked
            obtain ⟨next, nextRun, h⟩ := bind_lift_ok h
            cases Result.ok_injective nextRun
            simp only [Std.uncurry_apply_pair, update, set, advance, bind_ok]
            exact (ih () _ _ _ _ (MBody.evalWith_call_ok h)).2 closures legalMid
        · rw [ite_eq_right imported] at checked ⊢
          cases Result.ok_injective checked
          obtain ⟨next, nextRun, h⟩ := bind_lift_ok h
          obtain ⟨err, errRun, nextRun⟩ := bind_eq_ok nextRun
          cases Result.ok_injective nextRun
          simp only [errRun, bind_ok]
          exact (MBody.evalWith_lift_ok h).1
  · rw [dite_eq_right more] at h
    rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok h).1

/-- The mask reads module indices and import closures. The name-to-ordinal map is irrelevant. -/
private theorem opaque_mask_ghost
    {mv : parse.views.ModuleViews} {all : Bool} {exposed : Slice U32}
    {ordG : storage.Map (alloc.sync.Arc Str) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {result : core.result.Result (Option (alloc.sync.Arc synthetic.OpaqueMask)) (error_ast.Error error.Diagnostic)}
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (run : let b := Twin.Body.Kernel.parse.views.ModuleViews.opaque_mask mv all exposed
      b.eval b.entry q = .ok (result, rest)) :
    parse.views.ModuleViews.opaque_mask { mv with ordinals_by_name := ordG } all exposed =
      .ok result := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.views.ModuleViews.opaque_mask.eq_body] at run
  unfold parse.views.ModuleViews.opaque_mask
  obtain ⟨current, entered, run⟩ := body_bind_lift_ok run
  rw [entered, bind_ok]
  by_cases expose : all = true
  · rw [body_dite_pos expose] at run
    rw [ite_eq_left expose]
    exact (body_lift_ok run).1
  · rw [body_dite_neg expose] at run
    rw [ite_eq_right expose]
    obtain ⟨empty, test, run⟩ := body_bind_lift_ok run
    obtain ⟨bits, init, run⟩ := body_bind_lift_ok run
    rw [test, bind_ok, init, bind_ok]
    obtain ⟨choice, _, loop, run⟩ := body_bind_ok run
    have loop' := opaque_mask_loop_ghost (ordG := ordG) hc hq loop
    rw [loop', bind_ok]
    exact (body_lift_ok run).1

/-- Updating the ghost name table preserves the result of visibility selection. On an error
the view retains its previous mask, and on success it installs exactly the validated mask. -/
private theorem select_opaque_mask_ghost
    {mv out : parse.views.ModuleViews} {all : Bool} {exposed : Slice U32}
    {ordG : storage.Map (alloc.sync.Arc Str) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (run : let b := Twin.Body.Kernel.parse.views.ModuleViews.select_opaque_mask mv all exposed
      b.eval b.entry q = .ok ((result, out), rest)) :
    ∃ mask, out = { mv with current_opaque := mask } ∧
      parse.views.ModuleViews.select_opaque_mask { mv with ordinals_by_name := ordG } all exposed =
        .ok (result, { mv with ordinals_by_name := ordG, current_opaque := mask }) := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.views.ModuleViews.select_opaque_mask.eq_body] at run
  obtain ⟨choice, _, validate, run⟩ := body_bind_ok run
  have replay := opaque_mask_ghost (ordG := ordG) hc hq validate
  unfold parse.views.ModuleViews.select_opaque_mask
  rw [replay, bind_ok]
  cases choice with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨mv.current_opaque, rfl, rfl⟩
  | Ok mask =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨mask, rfl, rfl⟩

/-- Running the mask callback is insensitive to the ghost name table. The closure
returns its original exposure arguments in both branches of `and_then`. -/
private theorem mask_dispatch_ghost
    {mv : parse.views.ModuleViews} {all : Bool} {exposed : Slice U32}
    {prior next : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {c : parse.views.Input.enter_module_view.closure_1}
    {ordG : storage.Map (alloc.sync.Arc Str) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hc : FlatBaseOK GetKind.VecU64.kind.record mv.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (run : let b := Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1
        prior (mv, all, exposed)
      b.eval b.entry q = .ok ((next, c), rest)) :
    ∃ mask, c = ({ mv with current_opaque := mask }, all, exposed) ∧
      core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1
        prior ({ mv with ordinals_by_name := ordG }, all, exposed) =
        .ok (next, ({ mv with ordinals_by_name := ordG, current_opaque := mask }, all, exposed)) := by
  dsimp only at run
  erw [Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1.eq_body] at run
  cases prior with
  | Err err =>
    dsimp only at run
    obtain ⟨⟨r, b, v⟩, step, run⟩ := body_bind_lift_ok run
    obtain ⟨rfl, h⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have ret := (body_lift_ok run).1
    simp only [Std.uncurry_apply_pair, ↓reduceIte] at ret
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ret)
    refine ⟨mv.current_opaque, rfl, ?_⟩
    erw [core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1.eq_def]
    simp only [Std.uncurry_apply_pair, bind_ok, ↓reduceIte]
  | Ok _ =>
    dsimp only at run
    obtain ⟨⟨r, b, v⟩, _, dispatch, run⟩ := body_bind_ok run
    obtain ⟨⟨status, closure⟩, _, once, dispatch⟩ := body_bind_ok dispatch
    erw [Twin.Body.Kernel.parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_body] at once
    obtain ⟨⟨result, out⟩, _, maskRun, once⟩ := body_bind_ok once
    obtain ⟨mask, rfl, maskGhost⟩ := select_opaque_mask_ghost (ordG := ordG) hc hq maskRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok once).1)
    obtain ⟨rfl, h⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok dispatch).1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    refine ⟨mask, rfl, ?_⟩
    erw [core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1.eq_def]
    erw [parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_def]
    dsimp only [parse.views.Input.enter_module_view.closure_1]
    simp only [Std.uncurry_apply_pair, maskGhost, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem visibilityMaskBody {α : Type} (a : Bool)
    (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) (clear keep : α) :
    (if _ : a = true then clear else if _ : core.option.Option.is_some mask = true then clear else keep) =
    (if _ : (a || mask.isSome) = true then clear else keep) := by
  cases a <;> cases mask <;> rfl

private theorem select_after_mask_ghost
    {self : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {ordG : storage.Map (alloc.sync.Arc Str) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {rSpa rSel : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {cSel : parse.views.Input.enter_module_view.closure_2}
    (hwP : ArenaWF t.scope.packed) (hwE : ArenaWF t.scope.extra)
    (hwLA : ArenaWF t.scope.level_args) (hwN : ArenaWF t.scope.nats) (hwS : ArenaWF t.scope.strs)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF ev.names)
    (hn : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hc : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hrepFlat : FlatBaseOK GetKind.U32.kind.record self.repeated)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (handCall : (Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2 rSpa (t, ev, self)).eval
      (Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2 rSpa (t, ev, self)).entry q =
        .ok ((rSel, cSel), rest)) :
    ∃ (mv2 : parse.views.ModuleViews),
    cSel = ((t, ev, mv2) : parse.views.Input.enter_module_view.closure_2) ∧
    mv2.ordinals_by_name = self.ordinals_by_name ∧
    mv2.repeated = self.repeated ∧
    ((∀ e, rSel = .Err e → mv2 = self) ∧
     (rSel = .Ok () → mv2 = { self with «local» := mv2.«local», generation := mv2.generation } ∧
       mv2.«local».flat = none)) ∧
    core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2 rSpa
      ((t, ev, { self with ordinals_by_name := ordG }) :
        parse.views.Input.enter_module_view.closure_2) =
      .ok (rSel, ((t, ev, { mv2 with ordinals_by_name := ordG }) :
        parse.views.Input.enter_module_view.closure_2)) := by
  erw [Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2.eq_body] at handCall
  cases rSpa with
  | Err errSpa =>
    dsimp only at handCall
    obtain ⟨⟨r0, b0, bk0⟩, h1, handCall⟩ := body_bind_lift_ok handCall
    obtain ⟨rfl, h12⟩ := Prod.mk.inj (Result.ok_injective h1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    have h2 := (body_lift_ok handCall).1
    simp only [Std.uncurry_apply_pair, ↓reduceIte] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    refine ⟨self, rfl, rfl, rfl,
      ⟨fun _ _ => rfl, fun h => by cases h⟩, ?_⟩
    erw [core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2.eq_def]
    simp only [Std.uncurry_apply_pair, bind_ok, ↓reduceIte]
  | Ok _ =>
    dsimp only at handCall
    obtain ⟨⟨r0, b0, bk0⟩, midC, hclosCall, handCall⟩ := body_bind_ok handCall
    have hretAnd := (body_lift_ok handCall).1
    obtain ⟨⟨rSa, cSa⟩, midC1, hcallOnce, hclosCall⟩ := body_bind_ok hclosCall
    have hclosLift := (body_lift_ok hclosCall).1
    obtain ⟨rfl, h12⟩ := Prod.mk.inj (Result.ok_injective hclosLift)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    erw [Twin.Body.Kernel.parse.views.Input.enter_module_view.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_body] at hcallOnce
    obtain ⟨⟨rSa', mv2⟩, _, hsaCall, hcallOnce⟩ := body_bind_ok hcallOnce
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hcallOnce).1)
    simp only at hretAnd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hretAnd)
    obtain ⟨hmv2Ord, hmv2Rep, hsaGhost⟩ :=
      select_all_ghost_src (ordG := ordG) hwP hwE hwLA hwN hwS hfmD hnames hn hc hrepFlat hq hsaCall
    obtain ⟨hErrSa, hOkSa⟩ := select_all_full hsaGhost
    have hmv2RelHere : (∀ e, rSa' = .Err e → mv2 = self) ∧
        (rSa' = .Ok () → mv2 = { self with «local» := mv2.«local», generation := mv2.generation } ∧
          mv2.«local».flat = none) := by
      refine ⟨fun e hr => ?_, fun hr => ?_⟩
      · have hG := congrArg (fun v : parse.views.ModuleViews =>
          { v with ordinals_by_name := mv2.ordinals_by_name }) (hErrSa e hr)
        exact hG.trans (by rw [hmv2Ord])
      · obtain ⟨hG, hlocFlat, _⟩ := hOkSa hr
        have restored := congrArg (fun v : parse.views.ModuleViews =>
          { v with ordinals_by_name := mv2.ordinals_by_name }) hG
        exact ⟨restored.trans (by rw [hmv2Ord]), hlocFlat⟩
    refine ⟨mv2, rfl, hmv2Ord, hmv2Rep, hmv2RelHere, ?_⟩
    erw [core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2.eq_def]
    erw [parse.views.Input.enter_module_view.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_def]
    dsimp only [parse.views.Input.enter_module_view.closure_2]
    simp only [Std.uncurry_apply_pair, hsaGhost, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem rollback_failed_selection
    {s : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {modIdx : U32}
    {modName : Str}
    {curOrd : U32}
    {mMod : storage.Map U32 U32}
    {mOrd1 : storage.Map (alloc.sync.Arc Str) U32}
    {uOrd1 : storage.MapUndo (alloc.sync.Arc Str) U32}
    {b2 : storage.Base (alloc.vec.Vec U64)}
    {b3 : storage.Base (Option (alloc.sync.Arc Str))}
    {b4 : storage.Base (alloc.sync.Arc Str)}
    {b5 : storage.Base (alloc.vec.Vec U32)}
    {clo2 : alloc.vec.Vec U64}
    {oNmC : Option (alloc.sync.Arc Str)}
    {par1 : alloc.vec.Vec U32}
    {e1 : env.Environment}
    {rowsSpa : U32 → Option env.Decl}
    {mv2 : parse.views.ModuleViews}
    {own : Option InputId}
    {mv3 mv4 : parse.views.ModuleViews} {e2 : env.Environment}
    {mid5 mid6 : Cursor pureSignature}
    (hrep : RepM s k g ctr)
    (hcurNone : s.views.current = none)
    (hkViewNone : k.view = none)
    (hrawNe : ∀ (idx : U32) (art : Model.Installed) (rawNm : alloc.sync.Arc Str),
        k.artifactOf (UInt32.ofNat idx.val) = some art → strToUTF8? rawNm = some art.name → rawNm ≠ modName)
    (hmodNone : lookupModU32 s.views.modules modIdx = .ok none)
    (hb2Push : s.views.closures.push clo2 = .ok b2)
    (hb3Push : s.views.identities.push oNmC = .ok b3)
    (hmModSrc : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          PairU32U32.Insts.Leap_kernelStoragePageRecord s.views.modules modIdx curOrd =
        .ok mMod)
    (hmOrd1Flat : mOrd1.flat = s.views.ordinals_by_name.flat)
    (hmOrd1Loc : fmLook mOrd1.«local».contents = Function.update (fmLook s.views.ordinals_by_name.«local».contents) modName (some curOrd))
    (hmOrd1Rem : (fun x => (fmLook mOrd1.removed.map.contents x).isSome) =
        Function.update (fun x => (fmLook s.views.ordinals_by_name.removed.map.contents x).isSome) modName false)
    (huOrd1 : mOrd1.undo = some uOrd1)
    (hmOrd1Ne : ∀ (x : alloc.sync.Arc Str), x ≠ modName → lookupStrU32 mOrd1 x = lookupStrU32 s.views.ordinals_by_name x)
    (hmOrd1J : ∀ (snaps : List (MapSnap (alloc.sync.Arc Str) U32)), Journaled s.views.ordinals_by_name snaps → Journaled mOrd1 snaps)
    (hb4Push : s.views.names.push modName = .ok b4)
    (hb5Push : s.views.parents.push par1 = .ok b5)
    (hpdOrigNil : s.views.partial_definitions.val = [])
    (hrowsSpa : EnvRows e1 rowsSpa)
    (hframeSpa : FullAxiomMaskFrame g.rows rowsSpa mv2.partial_definitions.val)
    (hndSpa : EnvNonDeclEq e1 s.env)
    (hjSpa : ∀ (snaps : List env.Environment), EnvJournaled s.env snaps → EnvJournaled e1 snaps)
    (hlenSpa : mapLen e1.decls = mapLen s.env.decls)
    (hmv2Eq : mv2 = { s.views with
      modules := mMod, ordinals_by_name := mOrd1, names := b4, parents := b5,
      closures := b2, identities := b3, current := some curOrd,
      current_opaque := mv2.current_opaque, partial_definitions := mv2.partial_definitions })
    (hrestSrc : parse.views.ModuleViews.restore_partial_definitions mv2 e1 = .ok (mv3, e2))
    (hq5 : AllReplies (LegalReply pureClosures own) mid5)
    (hremCall : (Twin.Body.Kernel.parse.views.ModuleViews.remove_last_module { mv3 with current := none, current_opaque := none } modIdx).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.remove_last_module { mv3 with current := none, current_opaque := none } modIdx).entry mid5 = .ok (mv4, mid6)) :
    ArenasExtend s { s with env := e2, views := mv4 } ∧
    ArenasExtend { s with env := e2, views := mv4 } s ∧ RepM { s with env := e2, views := mv4 } k g ctr := by
  have hmv2Ord : mv2.ordinals_by_name = mOrd1 := by rw [hmv2Eq]
  have hmv2Rep : mv2.repeated = s.views.repeated := by rw [hmv2Eq]
  -- Unpack Twin `remove_last_module`
  rw [Twin.Body.Kernel.parse.views.ModuleViews.remove_last_module.eq_body] at hremCall
  obtain ⟨⟨oPop, bNames⟩, hpopNm, hremCall⟩ := body_bind_lift_ok hremCall
  obtain ⟨popNm, hpopExp, hremCall⟩ := body_bind_lift_ok hremCall
  obtain ⟨⟨bRemM, mMod4⟩, midR1, hremMCall, hremCall⟩ := body_bind_ok hremCall
  have hremMSrc := mapRemove_panic_PairU32U32 hq5 hremMCall
  obtain ⟨⟨bRemO, mOrd4⟩, midR2, hremOCall, hremCall⟩ := body_bind_ok hremCall
  have hremTail := (body_lift_ok hremCall).1
  obtain ⟨⟨_, bId4⟩, hpopId, hremTail⟩ := bind_eq_ok hremTail
  obtain ⟨⟨_, bPar4⟩, hpopPar, hremTail⟩ := bind_eq_ok hremTail
  obtain ⟨⟨_, bClo4⟩, hpopClo, hremTail⟩ := bind_eq_ok hremTail
  have hmv4Eq : mv4 =
      { mv3 with
        current := none
        current_opaque := none
        modules := mMod4
        ordinals_by_name := mOrd4
        names := bNames
        parents := bPar4
        closures := bClo4
        identities := bId4 } :=
    (Result.ok_injective hremTail).symm
  have hmv2Fields : mv2.names = b4 ∧ mv2.modules = mMod ∧ mv2.identities = b3 ∧
      mv2.parents = b5 ∧ mv2.closures = b2 ∧ mv2.artifacts = s.views.artifacts ∧
      mv2.owners = s.views.owners ∧ mv2.copies = s.views.copies ∧
      mv2.copy_of = s.views.copy_of ∧ mv2.installed_blocks = s.views.installed_blocks ∧
      mv2.native_modules = s.views.native_modules ∧ mv2.native_indices = s.views.native_indices ∧
      mv2.base = s.views.base ∧ mv2.next_row = s.views.next_row ∧
      mv2.direct_imports = s.views.direct_imports := by
    rw [hmv2Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmv3Fields : mv3 = { mv2 with partial_definitions := mv3.partial_definitions } := by
    unfold parse.views.ModuleViews.restore_partial_definitions at hrestSrc
    obtain ⟨⟨_, v⟩, _, hrestSrc⟩ := bind_eq_ok hrestSrc
    obtain ⟨_, _, hrestSrc⟩ := bind_eq_ok hrestSrc
    have := (Prod.mk.inj (Result.ok_injective hrestSrc)).1
    rw [← this]
  have hpopNmEq : oPop = some modName ∧ bNames = s.views.names := by
    have hnamesEq : mv3.names = b4 := by rw [hmv3Fields]; exact hmv2Fields.1
    rw [hnamesEq] at hpopNm
    exact base_pop_push hb4Push hpopNm
  have hpopVal : popNm = modName := by
    rw [hpopNmEq.1] at hpopExp
    exact (Result.ok_injective hpopExp).symm
  subst popNm
  have hmv3Ord : mv3.ordinals_by_name = mOrd1 := by rw [hmv3Fields]; exact hmv2Ord
  rw [hmv3Ord] at hremOCall
  obtain ⟨hmOrd4Flat, hmOrd4Ne, hmOrd4J⟩ := ordinals_remove_twin_spec huOrd1
    (by rw [hmOrd1Loc, Function.update_self])
    (by have := congrFun hmOrd1Rem modName; simpa using this) hremOCall
  have hpopIdEq : bId4 = s.views.identities := by
    have : mv3.identities = b3 := by rw [hmv3Fields]; exact hmv2Fields.2.2.1
    rw [this] at hpopId; exact (base_pop_push hb3Push hpopId).2
  have hpopParEq : bPar4 = s.views.parents := by
    have : mv3.parents = b5 := by rw [hmv3Fields]; exact hmv2Fields.2.2.2.1
    rw [this] at hpopPar; exact (base_pop_push hb5Push hpopPar).2
  have hpopCloEq : bClo4 = s.views.closures := by
    have : mv3.closures = b2 := by rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.1
    rw [this] at hpopClo; exact (base_pop_push hb2Push hpopClo).2
  have hmv2Extra :
      mv2.«local» = s.views.«local» ∧ mv2.minted = s.views.minted := by
    rw [hmv2Eq]; exact ⟨rfl, rfl⟩
  -- Reconstruct `EnvRows`, `EnvNonDeclEq`, `NameKeysOK`, `EnvJournaled`, `mapLen` from `restore_partial_definitions_full`
  have hkeys1 : NameKeysOK e1 := nameKeysOK_of_nonDeclEq hrep.packed.keys.keys hndSpa
  have hframe2 : FullAxiomMaskFrame g.rows rowsSpa mv2.partial_definitions.val := by
    exact hframeSpa
  obtain ⟨hrows2, hnd2, hkeys2, hj2, hlenE2, hpd3Nil, _⟩ :=
    restore_partial_definitions_full hrowsSpa hkeys1 hframe2 hrestSrc
  have hnd20 : EnvNonDeclEq e2 s.env := EnvNonDeclEq.trans hnd2 hndSpa
  have hpd3Eq : mv3.partial_definitions = s.views.partial_definitions :=
    alloc.vec.Vec.ext _ _ (by rw [hpd3Nil, hpdOrigNil])
  -- Apply `repM_error_rollback` on `{ mv4 with ordinals_by_name := s.views.ordinals_by_name }`
  -- and then swap `ordinals_by_name` to `mOrd4` via `repM_of_views_change`!
  have hmv3Mod : mv3.modules = mMod := by rw [hmv3Fields]; exact hmv2Fields.2.1
  rw [hmv3Mod] at hremMSrc
  have hmod4Get : ∀ q, lookupModU32 mMod4 q = lookupModU32 s.views.modules q := by
    intro q; unfold lookupModU32
    rw [map_get_remove U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 (P := PairU32U32.Insts.Leap_kernelStoragePageRecord) lawfulKey_u32 hremMSrc q]
    by_cases hq : q = modIdx
    · subst hq; simp only [↓reduceIte]; exact hmodNone.symm
    · simp only [hq, ↓reduceIte]
      rw [map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        PairU32U32.Insts.Leap_kernelStoragePageRecord core.clone.CloneU32 lawfulEq_u32
        (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 hmModSrc q]
      simp [hq]
  have hmod4Len := mapLen_remove_after_insert_u32_fresh PairU32U32.Insts.Leap_kernelStoragePageRecord
    hmodNone hmModSrc hremMSrc
  have hmod4Flat := (map_remove_flat hremMSrc).trans (map_insert_flat hmModSrc)
  have hmod4J := (journaled_remove U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
    (P := PairU32U32.Insts.Leap_kernelStoragePageRecord) lawfulKey_u32
    (journaled_insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      (P := PairU32U32.Insts.Leap_kernelStoragePageRecord) lawfulKey_u32
      hrep.marks.modules.1 hmModSrc).1 hremMSrc).1
  let mv4Mid : parse.views.ModuleViews := { mv4 with ordinals_by_name := s.views.ordinals_by_name }
  have hrepMid : RepM { s with env := e2, views := mv4Mid } k g ctr :=
    repM_error_rollback hrep hrows2 hnd20 hkeys2 (hj2 _ (hjSpa _ hrep.marks.journaled))
      (hlenE2.trans hlenSpa)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hpopNmEq.2)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hpopIdEq)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hpopParEq)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hpopCloEq)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hcurNone.symm)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hpd3Eq)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Rep)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Extra.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Extra.2)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; dsimp only; rw [hmv3Fields]; exact hmv2Fields.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hmod4Get)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hmod4Len)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hmod4Flat)
      (by dsimp only [mv4Mid]; rw [hmv4Eq]; exact hmod4J)
      (fun _ _ => Iff.rfl) rfl hrep.marks.ordinals.1 hcurNone
  have hviews4 : RepViews { s with env := e2, views := mv4 } k g.rows :=
    repViews_replace_ord hrepMid.views
      (fun idx ord art hmod hart => by
        obtain ⟨rawNm, hget, hraw, hlook⟩ := hrepMid.views.registryMatch.2.2.2.2.2.2.2.1 idx ord art hmod hart
        have hne := hrawNe idx art rawNm hart hraw
        refine ⟨rawNm, hget, hraw, ?_⟩
        simp only [hmv4Eq]
        rw [hmOrd4Ne rawNm hne, hmOrd1Ne rawNm hne]
        exact hlook)
      (fun v _ _ _ hkv => by rw [hkViewNone] at hkv; cases hkv)
      (by simp only [hmv4Eq]; exact hmOrd4Flat.trans (hmOrd1Flat.trans hrep.views.ordinalsByNameFlatNone))
  have hmarks4 : RepMarksM { s with env := e2, views := mv4 } k g ctr := {
    hrepMid.marks with
    ordinals := ⟨by simp only [hmv4Eq]; exact hmOrd4J _ (hmOrd1J _ hrep.marks.ordinals.1),
      fun m hm => by simp only [hmv4Eq]; rw [hmOrd4Flat, hmOrd1Flat]; exact hrep.marks.ordinals.2 m hm⟩
    viewChain := by
      have hpw := hrepMid.marks.viewChain
      rw [List.pairwise_append] at hpw ⊢
      refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have h0 := hpw.2.2 a ha mv4Mid (by simp)
      exact ⟨h0.lengths, h0.closures, h0.names, h0.parents, h0.identities, h0.repeated, h0.blocks, h0.active⟩ }
  have hrep4 : RepM { s with env := e2, views := mv4 } k g ctr :=
    repM_of_views_change hrepMid rfl rfl rfl rfl hviews4 hmarks4
      (hrepMid.caches.fingerprints.mono (fingerprintsAgree_replace_ord _ _))
  obtain ⟨hf, hb⟩ := arenasExtend_of_eq (s := s) (s' := { s with env := e2, views := mv4 }) rfl hnd20.1 hnd20.2.2.1
  exact ⟨hf, hb, hrep4⟩

private theorem entered_view_fields
    {s s' : parse.Input} {e1 : env.Environment}
    {curOrd : U32} {mMod : storage.Map U32 U32} {mOrd1 : storage.Map (alloc.sync.Arc Str) U32}
    {b2 : storage.Base (alloc.vec.Vec U64)} {b3 : storage.Base (Option (alloc.sync.Arc Str))}
    {b4 : storage.Base (alloc.sync.Arc Str)} {b5 : storage.Base (alloc.vec.Vec U32)}
    {mv2 : parse.views.ModuleViews}
    (hmv2Eq : mv2 = { s.views with
        modules := mMod, ordinals_by_name := mOrd1, names := b4, parents := b5,
        closures := b2, identities := b3, current := some curOrd,
        current_opaque := mv2.current_opaque, partial_definitions := mv2.partial_definitions, «local» := mv2.«local», generation := mv2.generation })
    {vDir : alloc.vec.Vec U32}
    {bHasPart : Bool}
    {s1 : parse.Input}
    (hs1Eq : (if bHasPart = true then
        parse.transaction.Input.clear_checking_stores_for_mask
          { s with env := e1, views := { mv2 with direct_imports := vDir } }
      else
        parse.views.Input.refresh_context
          { s with env := e1, views := { mv2 with direct_imports := vDir } } false) = .ok s1)
    (hs'Cl : parse.Input.clear_dependencies s1 = .ok s') :
    s'.t = s.t ∧ s'.env.names = e1.names ∧ s'.env.name_keys = e1.name_keys ∧
      s'.env.decls = e1.decls ∧ s'.env.name_intern = e1.name_intern ∧
      s'.env = e1 ∧
      s'.transaction = s.transaction ∧ s'.dependency_undo = s.dependency_undo ∧
      s'.base_verdicts = s.base_verdicts ∧ s'.root = s.root ∧ s'.threads = s.threads ∧
      s'.root_view = s.root_view ∧ (∀ j, memoFlag s'.dependencies j = false) ∧
      s'.views.modules = mMod ∧ s'.views.names = b4 ∧ s'.views.parents = b5 ∧
      s'.views.closures = b2 ∧ s'.views.identities = b3 ∧
      s'.views.artifacts = s.views.artifacts ∧ s'.views.copies = s.views.copies ∧
      s'.views.copy_of = s.views.copy_of ∧ s'.views.owners = s.views.owners ∧
      s'.views.installed_blocks = s.views.installed_blocks ∧
      s'.views.native_modules = s.views.native_modules ∧
      s'.views.native_indices = s.views.native_indices := by
    have hclFields : s'.t = s1.t ∧ s'.env = s1.env ∧ s'.views = s1.views ∧
        s'.transaction = s1.transaction ∧ s'.dependency_undo = s1.dependency_undo ∧
        s'.base_verdicts = s1.base_verdicts ∧ s'.root = s1.root ∧ s'.threads = s1.threads ∧
        s'.root_view = s1.root_view ∧ (∀ j, memoFlag s'.dependencies j = false) := by
      obtain ⟨_, rfl, hmemF⟩ := EnterViewProof.clear_dependencies_fields hs'Cl
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmemF⟩
    have hrcFields : s1.t = s.t ∧ s1.env = e1 ∧
        s1.views = { mv2 with direct_imports := vDir } ∧
        s1.transaction = s.transaction ∧ s1.dependency_undo = s.dependency_undo ∧
        s1.base_verdicts = s.base_verdicts ∧ s1.root = s.root ∧ s1.threads = s.threads ∧
        s1.root_view = s.root_view := by
      have hrcCore : ∀ (clearB : Bool),
          parse.views.Input.refresh_context
            { s with env := e1, views := { mv2 with direct_imports := vDir } } clearB = .ok s1 →
          s1.t = s.t ∧ s1.env = e1 ∧
            s1.views = { mv2 with direct_imports := vDir } ∧
            s1.transaction = s.transaction ∧ s1.dependency_undo = s.dependency_undo ∧
            s1.base_verdicts = s.base_verdicts ∧ s1.root = s.root ∧ s1.threads = s.threads ∧
            s1.root_view = s.root_view := by
        intro clearB hrc
        have shape := (refresh_context_progress hrc).1
        rw [shape]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      by_cases hb5t : bHasPart = true
      · rw [ite_eq_left hb5t] at hs1Eq
        unfold parse.transaction.Input.clear_checking_stores_for_mask at hs1Eq
        exact hrcCore true hs1Eq
      · rw [ite_eq_right hb5t] at hs1Eq
        exact hrcCore false hs1Eq
    have hmv2Pres : mv2.modules = mMod ∧ mv2.names = b4 ∧ mv2.parents = b5 ∧
        mv2.closures = b2 ∧ mv2.identities = b3 ∧ mv2.artifacts = s.views.artifacts ∧
        mv2.copies = s.views.copies ∧ mv2.copy_of = s.views.copy_of ∧
        mv2.owners = s.views.owners ∧ mv2.installed_blocks = s.views.installed_blocks ∧
        mv2.native_modules = s.views.native_modules ∧ mv2.native_indices = s.views.native_indices := by
      rw [hmv2Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hclFields.1.trans hrcFields.1,
      by rw [hclFields.2.1, hrcFields.2.1], by rw [hclFields.2.1, hrcFields.2.1],
      by rw [hclFields.2.1, hrcFields.2.1], by rw [hclFields.2.1, hrcFields.2.1],
      hclFields.2.1.trans hrcFields.2.1,
      hclFields.2.2.2.1.trans hrcFields.2.2.2.1,
      hclFields.2.2.2.2.1.trans hrcFields.2.2.2.2.1,
      hclFields.2.2.2.2.2.1.trans hrcFields.2.2.2.2.2.1,
      hclFields.2.2.2.2.2.2.1.trans hrcFields.2.2.2.2.2.2.1,
      hclFields.2.2.2.2.2.2.2.1.trans hrcFields.2.2.2.2.2.2.2.1,
      hclFields.2.2.2.2.2.2.2.2.1.trans hrcFields.2.2.2.2.2.2.2.2,
      hclFields.2.2.2.2.2.2.2.2.2,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.2.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.2.2.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hclFields.2.2.1, hrcFields.2.2.1]; exact hmv2Pres.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem transport_entered_view
    {s : parse.Input}
    {s' : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {modIdx : U32}
    {modName : Str}
    {modStr : String}
    {imports : Slice U32}
    {partialAxioms : Slice (U32 × U32)}
    {exposeAll : Bool} {exposed : Slice U32}
    (hrep : RepM s k g ctr)
    (hinv : k.Inv)
    (hstr : strToUTF8? modName = some modStr)
    (htxSome : s.transaction.isSome = true)
    (hmarksNe : g.marks ≠ [])
    (hcurNone : s.views.current = none)
    (hkViewNone : k.view = none)
    (hnatAgree : ∀ (nm' : String), k.nativeNameOf (UInt32.ofNat modIdx.val) = some nm' → nm' = modStr)
    (hartNone : k.artifactOf (UInt32.ofNat modIdx.val) = none)
    (hnoArtName : ∀ a ∈ k.artifacts, a.2.2.name ≠ modStr)
    (hrawNe : ∀ (idx : U32) (art : Model.Installed) (rawNm : alloc.sync.Arc Str),
        k.artifactOf (UInt32.ofNat idx.val) = some art → strToUTF8? rawNm = some art.name → rawNm ≠ modName)
    {curOrd : U32}
    {clo2 : alloc.vec.Vec U64}
    {par1 : alloc.vec.Vec U32}
    {b2 : storage.Base (alloc.vec.Vec U64)}
    (hb2Push : s.views.closures.push clo2 = .ok b2)
    {oNmC : Option (alloc.sync.Arc Str)}
    {b3 : storage.Base (Option (alloc.sync.Arc Str))}
    (hb3Push : s.views.identities.push oNmC = .ok b3)
    {mMod : storage.Map U32 U32}
    (hmModSrc : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          PairU32U32.Insts.Leap_kernelStoragePageRecord s.views.modules modIdx curOrd =
        .ok mMod)
    {mOrd1 : storage.Map (alloc.sync.Arc Str) U32}
    (hmOrd1Flat : mOrd1.flat = s.views.ordinals_by_name.flat)
    (hmOrd1Loc : fmLook mOrd1.«local».contents = Function.update (fmLook s.views.ordinals_by_name.«local».contents) modName (some curOrd))
    (hmOrd1Ne : ∀ (x : alloc.sync.Arc Str), x ≠ modName → lookupStrU32 mOrd1 x = lookupStrU32 s.views.ordinals_by_name x)
    (hmOrd1J : ∀ (snaps : List (MapSnap (alloc.sync.Arc Str) U32)), Journaled s.views.ordinals_by_name snaps → Journaled mOrd1 snaps)
    {b4 : storage.Base (alloc.sync.Arc Str)}
    (hb4Push : s.views.names.push modName = .ok b4)
    {b5 : storage.Base (alloc.vec.Vec U32)}
    (hb5Push : s.views.parents.push par1 = .ok b5)
    {mOrdG : storage.Map (alloc.sync.Arc Str) U32}
    (hmOrdG : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
          PairArcStrU32.Insts.Leap_kernelStoragePageRecord (hideKey s.views.ordinals_by_name modName) modName curOrd =
        .ok mOrdG)
    {e1 : env.Environment}
    (hndSpa : EnvNonDeclEq e1 s.env)
    (hjSpa : ∀ (snaps : List env.Environment), EnvJournaled s.env snaps → EnvJournaled e1 snaps)
    {mv2 : parse.views.ModuleViews}
    (hmv2Eq : mv2 = { s.views with
        modules := mMod, ordinals_by_name := mOrd1, names := b4, parents := b5,
        closures := b2, identities := b3, current := some curOrd,
        current_opaque := mv2.current_opaque, partial_definitions := mv2.partial_definitions, «local» := mv2.«local», generation := mv2.generation })
    {vDir : alloc.vec.Vec U32}
    {bHasPart : Bool}
    {s1 : parse.Input}
    (hs1Eq : (if bHasPart = true then
        parse.transaction.Input.clear_checking_stores_for_mask
          { s with env := e1, views := { mv2 with direct_imports := vDir } }
      else
        parse.views.Input.refresh_context
          { s with env := e1, views := { mv2 with direct_imports := vDir } } false) = .ok s1)
    (hs'Cl : parse.Input.clear_dependencies s1 = .ok s')
    (hsGCall : parse.views.Input.enter_module_view
      { s with views := { s.views with ordinals_by_name := hideKey s.views.ordinals_by_name modName } }
      modIdx modName imports partialAxioms exposeAll exposed =
        .ok (.Ok (), { s' with views := { s'.views with ordinals_by_name := mOrdG } })) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧
      s.transaction.isSome = true ∧
      s.views.current = none ∧
      k.artifactOf (UInt32.ofNat modIdx.val) = none ∧
      (∀ a ∈ k.artifacts, a.2.2.name ≠ modStr) ∧
      (∀ imp ∈ imports.val, (k.artifactOf (UInt32.ofNat imp.val)).isSome) ∧
      (∀ maskPairs : List (Model.ModIdx × Model.Name),
        List.Forall₂ (DenotesPartialAxiom s) partialAxioms.val maskPairs →
        Model.ValidMask k (Model.closureOf' k (imports.val.map fun x => UInt32.ofNat x.val)) maskPairs) ∧
      ∃ k' g',
        g'.marks = g.marks.map EnterViewProof.clearMarkDeps ∧
        s'.views.current.isSome = true ∧
        (∃ curOrd : U32, s'.views.current = some curOrd ∧
          std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
            s'.views.modules.local modIdx = .ok (some curOrd)) ∧
        k'.entries = k.entries ∧ k'.artifacts = k.artifacts ∧
        k'.natives = k.natives ∧ k'.isRoot = k.isRoot ∧
        k'.marks = k.marks ∧ k'.failed = false ∧
        (∃ v, k'.view = some v ∧ v.module = UInt32.ofNat modIdx.val ∧
          (∀ o, o ∈ v.closure ↔ o = UInt32.ofNat modIdx.val ∨
            o ∈ Model.closureOf' k (imports.val.map fun x => UInt32.ofNat x.val)) ∧
          v.root = false) ∧
        (∀ maskPairs : List (Model.ModIdx × Model.Name),
          List.Forall₂ (DenotesPartialAxiom s) partialAxioms.val maskPairs →
          k'.masked = Model.maskOf k maskPairs) ∧
        RepM s' k' g' ctr := by
  let mkGhostMark (m : SavedMark) : SavedMark :=
    { m with inpC := { m.inpC with views :=
        { m.inpC.views with
          ordinals_by_name := hideKey m.inpC.views.ordinals_by_name modName } } }
  let sG : parse.Input :=
    { s with views := { s.views with
        ordinals_by_name := hideKey s.views.ordinals_by_name modName } }
  let gG : RepGhost := { rows := g.rows, marks := g.marks.map mkGhostMark }
  have hrepG : RepM sG k gG ctr := repM_build_ghost hrep hinv hkViewNone hstr hnoArtName
  have hmv2Ord : mv2.ordinals_by_name = mOrd1 := by rw [hmv2Eq]
  have hmv2Rep : mv2.repeated = s.views.repeated := by rw [hmv2Eq]
  -- Apply public `enter_module_view_sim_strong` on `sG`!
  obtain ⟨hextFG, hextBG, hokG, _⟩ := enter_module_view_sim_strong hrepG hinv hstr hsGCall
  obtain ⟨_, _, _, _, himpInst, hmaskVal, k', gG', hcurSomeG, hlocalModG,
    hkEnt, hkArt, hkNat, hkRoot, hkMarks, hkFail, hviewG, hmaskEq, hrepG'⟩ := hokG rfl
  -- Transport `RepM` back from `sG'` to `s'`!
  let sG' : parse.Input := { s' with views := { s'.views with ordinals_by_name := mOrdG } }
  have hs'Back : s' = { sG' with views := s'.views } := rfl
  have hs'OrdRep : s'.views.ordinals_by_name = mOrd1 ∧ s'.views.repeated = s.views.repeated := by
    have hclV := (clear_dependencies_congr_ord_rep mOrdG s.views.repeated hs'Cl).1
    by_cases hb5t : bHasPart = true
    · rw [ite_eq_left hb5t] at hs1Eq
      unfold parse.transaction.Input.clear_checking_stores_for_mask at hs1Eq
      have hrcOR := refresh_context_congr_ord_rep mOrdG s.views.repeated hs1Eq
      exact ⟨by rw [hclV, hrcOR.1]; exact hmv2Ord, by rw [hclV, hrcOR.2.1]; exact hmv2Rep⟩
    · rw [ite_eq_right hb5t] at hs1Eq
      have hrcOR := refresh_context_congr_ord_rep mOrdG s.views.repeated hs1Eq
      exact ⟨by rw [hclV, hrcOR.1]; exact hmv2Ord, by rw [hclV, hrcOR.2.1]; exact hmv2Rep⟩
  -- Build `RepMarksM s' k' ⟨gG'.rows, g.marks.map EnterViewProof.clearMarkDeps⟩ ctr`
  let g' : RepGhost := ⟨gG'.rows, g.marks.map EnterViewProof.clearMarkDeps⟩
  -- Capture exact field preservation of `s'` vs `s` (from `refresh_context` + `clear_dependencies`)
  have hs'Core := entered_view_fields hmv2Eq hs1Eq hs'Cl
  have hnd' : EnvNonDeclEq s'.env s.env := by rw [hs'Core.2.2.2.2.2.1]; exact hndSpa
  have hmarkCurNone : ∀ m0 ∈ g.marks, m0.inpC.views.current = none := by
    intro m0 hm0
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm0
    have hgetOpt : g.marks[i]? = some m0 := by simp [hi, hget]
    have hiK : i < k.marks.length := hrep.marks.model.lenEq ▸ hi
    have hmkOpt : k.marks[i]? = some (k.marks[i]'hiK) := by simp [hiK]
    have hmv := (hrep.marks.markViews i m0 (k.marks[i]'hiK) hgetOpt hmkOpt).1
    have hmkCur := (hrep.marks.mark i m0 hgetOpt).viewsMark.2.2.2.1
    have hmkViewNone : (k.marks[i]'hiK).view = none := by
      cases hv : (k.marks[i]'hiK).view with
      | none => rfl
      | some v =>
        have := (hinv.marksView i (k.marks[i]'hiK) hmkOpt (by simp [hv])).1
        rw [hv, hkViewNone] at this; cases this
    rw [hmkViewNone] at hmv
    cases hc : m0.inpC.views.current with
    | none => rfl
    | some _ => rw [hmkCur, hc] at hmv; cases hmv
  have hCloExt := Layered.Check.base_push_extends_and_index (r := alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord)
    (by have := hrep.marks.viewChain; rw [List.pairwise_append] at this
        cases hgm : g.marks with
        | nil => exact absurd hgm hmarksNe
        | cons m0 _ => exact (this.2.2 m0.inpC.views (by simp [hgm]) s.views (by simp)).closures.2.1) hb2Push
  have hNameExt := Layered.Check.base_push_extends_and_index (r := alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord)
    (by have := hrep.marks.viewChain; rw [List.pairwise_append] at this
        cases hgm : g.marks with
        | nil => exact absurd hgm hmarksNe
        | cons m0 _ => exact (this.2.2 m0.inpC.views (by simp [hgm]) s.views (by simp)).names.2.1) hb4Push
  have hParExt := Layered.Check.base_push_extends_and_index (r := alloc.vec.VecU32.Insts.Leap_kernelStoragePageRecord)
    hrep.marks.parentsIdentitiesWF.1 hb5Push
  have hIdExt := Layered.Check.base_push_extends_and_index (r := core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord)
    hrep.marks.parentsIdentitiesWF.2 hb3Push
  have hviewsReal : RepViews { sG' with views := s'.views } k' gG'.rows := by
    have hsG'Ord : { sG' with views := s'.views } =
        { sG' with views := { sG'.views with ordinals_by_name := s'.views.ordinals_by_name } } := by
      cases s' with | mk a b c d e f g h i j k l m n o p q r t u v w =>
      cases c; rfl
    rw [hsG'Ord]
    refine repViews_replace_ord hrepG'.views
      (fun idx ord art hmod hart => ?_)
      (fun v' nm' idx' curOrd' hv' hnat' hidx' hmod' => ?_)
      (by rw [hs'OrdRep.1]; exact hmOrd1Flat.trans hrep.views.ordinalsByNameFlatNone)
    · have hartK : k.artifactOf (UInt32.ofNat idx.val) = some art := by
        unfold Model.KM.artifactOf at hart ⊢; rwa [hkArt] at hart
      have hidxNe : idx ≠ modIdx := by
        intro heq; subst heq; rw [hartNone] at hartK; cases hartK
      have hmod0 : lookupModU32 s.views.modules idx = .ok (some ord) := by
        have hmod1 : lookupModU32 mMod idx = .ok (some ord) := by
          simpa [sG', hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hmod
        unfold lookupModU32 at hmod1 ⊢
        rw [map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          PairU32U32.Insts.Leap_kernelStoragePageRecord core.clone.CloneU32 lawfulEq_u32
          (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 hmModSrc idx] at hmod1
        simpa [hidxNe] using hmod1
      obtain ⟨rawNm, hget0, hraw, hlook0⟩ := hrep.views.registryMatch.2.2.2.2.2.2.2.1 idx ord art hmod0 hartK
      have hget1 : storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s'.views.names ⟨BitVec.ofNat System.Platform.numBits ord.val⟩ = .ok (some rawNm) := by
        rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hNameExt.1.get_some hget0
      have hne := hrawNe idx art rawNm hartK hraw
      refine ⟨rawNm, hget1, hraw, ?_⟩
      rw [hs'OrdRep.1, hmOrd1Ne rawNm hne]
      exact hlook0
    · obtain ⟨rawNm, hget, hraw, hlookG⟩ :=
        hrepG'.views.registryMatch.2.2.2.2.2.2.2.2 v' nm' idx' curOrd' hv' hnat' hidx' hmod'
      refine ⟨rawNm, hget, hraw, ?_⟩
      have hlookG' : lookupStrU32 mOrdG rawNm = .ok (some curOrd') := hlookG
      have hgetG := map_get_insert
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord (core.clone.CloneArc Str)
        lawfulEq_str (B := core.borrow.BorrowArc Str) (f := id) (fun _ => rfl) lawfulEq_str
        hmOrdG rawNm
      obtain ⟨v0, hv0, hmod0, _, _⟩ := hviewG
      have hvEq : v' = v0 := Option.some.inj (hv'.symm.trans hv0)
      have hnmEq : nm' = modStr := by
        have h1 : k.nativeNameOf (UInt32.ofNat modIdx.val) = some nm' := by
          unfold Model.KM.nativeNameOf at hnat' ⊢
          rwa [hvEq, hmod0, hkNat] at hnat'
        exact hnatAgree nm' h1
      have hrawEq : rawNm = modName := Layered.Sim.strToUTF8?_inj hraw (hnmEq ▸ hstr)
      subst hrawEq
      change lookupStrU32 mOrdG rawNm = _ at hgetG
      simp only [id_eq, ↓reduceIte] at hgetG
      rw [hgetG] at hlookG'
      cases Option.some.inj (Result.ok_injective hlookG')
      rw [hs'OrdRep.1]
      unfold lookupStrU32 storage.Map.get
      have hget1 : std.collections.hash.map.HashMap.get
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
          mOrd1.local rawNm = .ok (some curOrd) := by
        unfold std.collections.hash.map.HashMap.get
        rw [search_find (f := id) borrowArc_str_ok lawfulEq_str_local rawNm, bind_ok]
        change Result.ok ((mOrd1.local.contents.entries.find? (fun p => decide (p.1 = rawNm))).map Prod.snd) =
          Result.ok (some curOrd)
        rw [find_eq_fmLook, hmOrd1Loc]; simp
      rw [hget1, bind_ok]
  have hmarksReal : RepMarksM { sG' with views := s'.views } k' g' ctr := {
    mark := fun i m hm => by
      simp only [g', List.getElem?_map] at hm
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        rw [show g'.marks.length = g.marks.length from List.length_map _]
        exact EnterViewProof.markOKM_clearMarkDeps (hrep.marks.mark i m0 h0)
    readers := by
      have hlenEq : g'.marks.length = gG'.marks.length := by
        dsimp only [g']; rw [List.length_map, hrep.marks.model.lenEq, ← hkMarks, ← hrepG'.marks.model.lenEq]
      rw [hlenEq]; exact hrepG'.marks.readers
    transaction := by
      simp only [g', List.head?_map, Option.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      exact hs'Core.2.2.2.2.2.2.1.trans hrep.marks.transaction
    parents := fun i m hm => by
      simp only [g', List.getElem?_map] at hm ⊢
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        simp only [Option.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
        exact hrep.marks.parents i m0 h0
    owners := by
      have hmap : g'.marks.map (·.cp.owner) = g.marks.map (·.cp.owner) := by
        simp [g', List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      refine ⟨hmap ▸ hrep.marks.owners.1, fun m hm => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact hrep.marks.owners.2 m0 hm0
    journaled := by
      have hrev : g'.marks.reverse.map (·.e0) = g.marks.reverse.map (·.e0) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev]
      dsimp only [sG']
      rw [hs'Core.2.2.2.2.2.1]
      exact hjSpa _ hrep.marks.journaled
    modules := by
      have hrev : g'.marks.reverse.map (fun m => mapSnap m.inpC.views.modules) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.modules) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      refine ⟨?_, fun m hm => ?_⟩
      · dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrev]
        exact (journaled_insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          (P := PairU32U32.Insts.Leap_kernelStoragePageRecord) lawfulKey_u32
          hrep.marks.modules.1 hmModSrc).1
      · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
        dsimp only [EnterViewProof.clearMarkDeps]
        rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.1, map_insert_flat hmModSrc]
        exact hrep.marks.modules.2 m0 hm0
    ordinals := by
      have hrev : g'.marks.reverse.map (fun m => mapSnap m.inpC.views.ordinals_by_name) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.ordinals_by_name) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      refine ⟨?_, fun m hm => ?_⟩
      · dsimp only; rw [hs'OrdRep.1, hrev]
        exact hmOrd1J _ hrep.marks.ordinals.1
      · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
        dsimp only [EnterViewProof.clearMarkDeps]
        rw [hs'OrdRep.1, hmOrd1Flat]; exact hrep.marks.ordinals.2 m0 hm0
    artifacts := by
      have hrev : g'.marks.reverse.map (fun m => mapSnap m.inpC.views.artifacts) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.artifacts) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      refine ⟨by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrev]; exact hrep.marks.artifacts.1,
        fun m hm => by
          obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
          dsimp only [EnterViewProof.clearMarkDeps]
          rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrep.marks.artifacts.2 m0 hm0⟩
    copies := by
      have hrev : g'.marks.reverse.map (fun m => mapSnap m.inpC.views.copies) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.copies) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      refine ⟨by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrev]; exact hrep.marks.copies.1,
        fun m hm => by
          obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
          dsimp only [EnterViewProof.clearMarkDeps]
          rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrep.marks.copies.2 m0 hm0⟩
    copyOf := by
      have hrev : g'.marks.reverse.map (fun m => mapSnap m.inpC.views.copy_of) =
          g.marks.reverse.map (fun m => mapSnap m.inpC.views.copy_of) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      refine ⟨by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrev]; exact hrep.marks.copyOf.1,
        fun m hm => by
          obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
          dsimp only [EnterViewProof.clearMarkDeps]
          rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrep.marks.copyOf.2 m0 hm0⟩
    ownerUndo := by
      have hrev : g'.marks.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) =
          g.marks.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrev]
      refine ⟨hrep.marks.ownerUndo.1, fun m hm => ?_, fun hemp => ?_⟩
      · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm; exact hrep.marks.ownerUndo.2.1 m0 hm0
      · exact hrep.marks.ownerUndo.2.2 (List.map_eq_nil_iff.mp hemp)
    repeatedWF := by dsimp only; rw [hs'OrdRep.2]; exact hrep.marks.repeatedWF
    parentsIdentitiesWF := by
      dsimp only
      rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨hParExt.1.2.1, hIdExt.1.2.1⟩
    viewChain := by
      have hrev : g'.marks.reverse.map (·.inpC.views) = g.marks.reverse.map (·.inpC.views) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev]
      have hpw := hrep.marks.viewChain
      rw [List.pairwise_append] at hpw ⊢
      refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have h0 := hpw.2.2 a ha s.views (by simp)
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp ha
      have hm0Mem : m0 ∈ g.marks := List.mem_reverse.mp hm0
      have hcur0 : m0.inpC.views.current = none := hmarkCurNone m0 hm0Mem
      refine ⟨h0.lengths,
        by rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.closures.trans hCloExt.1,
        by rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.names.trans hNameExt.1,
        by rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.parents.trans hParExt.1,
        by rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.identities.trans hIdExt.1,
        by rw [hs'OrdRep.2]; exact h0.repeated,
        by rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.blocks,
        fun hact => by rw [hcur0] at hact; cases hact⟩
    chain := by
      have hrev : g'.marks.reverse.map (·.inpC.t) = g.marks.reverse.map (·.inpC.t) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev]; dsimp only; rw [hs'Core.1]; exact hrep.marks.chain
    nameChain := by
      have hrev : g'.marks.reverse.map (·.inpC.env) = g.marks.reverse.map (·.inpC.env) := by
        simp [g', List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev]
      have hpw := hrep.marks.nameChain
      rw [List.pairwise_append] at hpw ⊢
      refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      exact NamesPrefix.trans (hpw.2.2 a ha s.env (by simp))
        ⟨by rw [hnd'.1], by rw [hnd'.2.2.1]⟩
    depUndo := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      refine ⟨by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.1]; exact (hrep.marks.depUndo m0 hm0).1, fun j => ?_⟩
      dsimp only [EnterViewProof.clearMarkDeps]
      rw [EnterViewProof.memoFlag_clear_pages, hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.1 j]; rfl
    outermost := fun hemp => by
      dsimp only; rw [hs'Core.2.2.2.2.2.2.2.1]
      exact hrep.marks.outermost (List.map_eq_nil_iff.mp hemp)
    depUndoDesc := by
      have hmap : g'.marks.map (·.cp.dependency_undo.val) = g.marks.map (·.cp.dependency_undo.val) := by
        simp [g', List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hmap]; exact hrep.marks.depUndoDesc
    outermostUndo := fun m hm => by
      simp only [g', List.getLast?_map] at hm
      cases h0 : g.marks.getLast? with
      | none => rw [h0] at hm; cases hm
      | some m0 => rw [h0] at hm; cases Option.some.inj hm; exact hrep.marks.outermostUndo m0 h0
    constant := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      refine ⟨by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.1]; exact (hrep.marks.constant m0 hm0).1,
        by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.1]; exact (hrep.marks.constant m0 hm0).2.1,
        by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.1]; exact (hrep.marks.constant m0 hm0).2.2⟩
    natives := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact ⟨by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hrep.marks.natives m0 hm0).1,
        by dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact (hrep.marks.natives m0 hm0).2⟩
    savedBaseLen := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      dsimp only; rw [hs'Core.1]; exact hrep.marks.savedBaseLen m0 hm0
    savedPackedHints := fun m hm => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      dsimp only; rw [hs'Core.1]; exact hrep.marks.savedPackedHints m0 hm0
    savedBaseImage := fun m hm img himg => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact EnterViewProof.singleBaseImage_transport (hrep.marks.savedBaseImage m0 hm0 img himg) hs'Core.1 hnd'
    model := {
      lenEq := by dsimp only [g']; rw [List.length_map, hkMarks]; exact hrep.marks.model.lenEq
      markBounds := fun mk mem => by rw [hkEnt]; exact hrep.marks.model.markBounds mk (hkMarks ▸ mem)
      markDesc := hkMarks ▸ hrep.marks.model.markDesc
      markArtBounds := fun mk mem => by rw [hkArt]; exact hrep.marks.model.markArtBounds mk (hkMarks ▸ mem)
      markArtDesc := hkMarks ▸ hrep.marks.model.markArtDesc
      markIdentity := fun i hi => by
        have hi0 : i < g.marks.length := by simpa [g'] using hi
        have h0 := hrep.marks.model.markIdentity i hi0
        have hextC : ArenasExtend (g.marks[i]'hi0).inpC (EnterViewProof.clearMarkDeps (g.marks[i]'hi0)).inpC :=
          (arenasExtend_of_eq rfl rfl rfl).1
        have hres := DeclIdentityOK.of_arenasExtend hextC h0
        have hmkEq : (k'.marks[i]'(by simpa [g', hkMarks, hrep.marks.model.lenEq] using hi)) =
            (k.marks[i]'(hrep.marks.model.lenEq ▸ hi0)) := by
          cases k'; cases k; dsimp only at hkMarks; subst hkMarks; rfl
        have htoK : k'.toK.entries = k.toK.entries := by simp [Model.KM.toK, hkEnt]
        simpa only [g', List.getElem_map, htoK, hmkEq, EnterViewProof.clearMarkDeps] using hres
      markChecked := fun i hi => by
        have hi0 : i < g.marks.length := by simpa [g'] using hi
        have hmkEq : (k'.marks[i]'(by simpa [g', hkMarks, hrep.marks.model.lenEq] using hi)) =
            (k.marks[i]'(hrep.marks.model.lenEq ▸ hi0)) := by
          cases k'; cases k; dsimp only at hkMarks; subst hkMarks; rfl
        simpa only [hkEnt, hmkEq] using hrep.marks.model.markChecked i hi0 }
    markViews := fun i m mk hm hmk => by
      simp only [g', List.getElem?_map] at hm
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        have hmv := hrep.marks.markViews i m0 mk h0 (hkMarks ▸ hmk)
        have hkEq :
            { k' with
              entries := k'.entries.take mk.len
              artifacts := k'.artifactsAt mk.artLen
              view := mk.view
              masked := mk.masked } =
            { k with
              entries := k.entries.take mk.len
              artifacts := k.artifactsAt mk.artLen
              view := mk.view
              masked := mk.masked } := by
          have hkf0 := hrep.notFailed.2
          cases k'; cases k; dsimp only at hkEnt hkArt hkNat hkRoot hkMarks hkFail hkf0
          simp [Model.KM.artifactsAt, hkEnt, hkArt, hkNat, hkRoot, hkMarks, hkFail, hkf0]
        rw [hkEq]
        exact ⟨hmv.1, EnterViewProof.repViews_clearMarkDeps hmv.2⟩
    rootView := fun i m mk hm hmk hv => by
      simp only [g', List.getElem?_map] at hm
      cases h0 : g.marks[i]? with
      | none => rw [h0] at hm; cases hm
      | some m0 =>
        rw [h0] at hm; cases Option.some.inj hm
        dsimp only; rw [hs'Core.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hrep.marks.rootView i m0 mk h0 (hkMarks ▸ hmk) hv }
  have hrepReal : RepM s' k' g' ctr :=
    repM_of_views_change_marks (s := sG') (mv' := s'.views) hrepG'
      rfl rfl rfl rfl rfl hviewsReal hmarksReal
      (hrepG'.caches.fingerprints.mono (by
        have hEq : { sG' with views := s'.views } =
            { sG' with views := { sG'.views with ordinals_by_name := s'.views.ordinals_by_name } } := by
          cases s' with | mk a b c d e f g h i j k l m n o p q r t u v w => cases c; rfl
        rw [hEq]; exact fingerprintsAgree_replace_ord sG' _))
  refine ⟨hextFG, hextBG, htxSome, hcurNone, hartNone, hnoArtName, himpInst,
    fun maskPairs hfp => hmaskVal maskPairs hfp,
    k', g', rfl, hcurSomeG, hlocalModG, hkEnt, hkArt, hkNat, hkRoot, hkMarks, hkFail, hviewG,
    fun maskPairs hfp => hmaskEq maskPairs hfp, hrepReal⟩

private theorem refresh_and_clear_selected
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {e1 : env.Environment} {mv2 : parse.views.ModuleViews} {vDir : alloc.vec.Vec U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {mid5 rest : Cursor pureSignature}
    (bHasPart : Bool)
    (hrep : RepM s k g ctr) (hndSpa : EnvNonDeclEq e1 s.env)
    (hclo2 : FlatBaseOK GetKind.VecU64.kind.record mv2.closures)
    (hq5 : AllReplies (LegalReply pureClosures own) mid5)
    (hrun :
      let input := { s with env := e1, views := { mv2 with direct_imports := vDir } }
      let finish := fun a : parse.Input => Body.lift (σ := pureSignature) (do
        let cleared ← parse.Input.clear_dependencies a
        .ok (core.result.Result.Ok (), cleared))
      let action := if _ : bHasPart = true then
          (Twin.Body.Kernel.parse.transaction.Input.clear_checking_stores_for_mask input).bind finish
        else (Twin.Body.Kernel.parse.views.Input.refresh_context input false).bind finish
      action.eval action.entry mid5 = .ok ((r, s'), rest)) :
    r = .Ok () ∧ ∃ s1,
      (if bHasPart = true then
        parse.transaction.Input.clear_checking_stores_for_mask
          { s with env := e1, views := { mv2 with direct_imports := vDir } }
      else parse.views.Input.refresh_context
          { s with env := e1, views := { mv2 with direct_imports := vDir } } false) = .ok s1 ∧
      parse.Input.clear_dependencies s1 = .ok s' := by
  dsimp only at hrun
  have hfmN1 : ∀ m, env.Environment.impl.name_map e1 = .ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro m hm fm hfm
    unfold env.Environment.impl.name_map at hm
    cases Result.ok_injective hm
    exact (hrep.packed.nameMapFlat.flatOK fm (hndSpa.2.1 ▸ hfm)).1
  have hfmD1 : ∀ m, env.Environment.impl.decls e1 = .ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro m hm fm hfm
    unfold env.Environment.impl.decls at hm
    cases Result.ok_injective hm
    exact (hrep.packed.declsFlat.flatOK fm (hndSpa.2.2.2.2.2.2.1 ▸ hfm)).1
  by_cases hb5t : bHasPart = true
  · rw [body_dite_pos hb5t] at hrun
    obtain ⟨s1, _, hcc, hrun⟩ := body_bind_ok hrun
    rw [Twin.Body.Kernel.parse.transaction.Input.clear_checking_stores_for_mask.eq_body] at hcc
    have hccSrc := Leap.Host.Transfer.parse.views.Input.refresh_context_src hfmN1 hfmD1 (fun _ _ => hclo2) hq5 hcc
    have htail := (body_lift_ok hrun).1
    obtain ⟨s2, hs2, htail⟩ := bind_eq_ok htail
    obtain ⟨hrEq, hs'Eq⟩ := Prod.mk.inj (Result.ok_injective htail)
    subst hs'Eq
    exact ⟨hrEq.symm, s1, by rw [ite_eq_left hb5t]; exact hccSrc, hs2⟩
  · rw [body_dite_neg hb5t] at hrun
    obtain ⟨s1, _, hrc, hrun⟩ := body_bind_ok hrun
    have hrcSrc := Leap.Host.Transfer.parse.views.Input.refresh_context_src hfmN1 hfmD1 (fun _ _ => hclo2) hq5 hrc
    have htail := (body_lift_ok hrun).1
    obtain ⟨s2, hs2, htail⟩ := bind_eq_ok htail
    obtain ⟨hrEq, hs'Eq⟩ := Prod.mk.inj (Result.ok_injective htail)
    subst hs'Eq
    exact ⟨hrEq.symm, s1, by rw [ite_eq_right hb5t]; exact hrcSrc, hs2⟩

private theorem replay_entered_view
    {s s' : parse.Input} {modIdx curOrd : U32} {modName : Str}
    {imports : Slice U32} {partialAxioms : Slice (U32 × U32)}
    {exposeAll : Bool} {exposed : Slice U32}
    {bPartEmpty mismatch bHasPart : Bool} {oNat : Option Str}
    {mMod : storage.Map U32 U32} {mOrd1 mOrdG : storage.Map (alloc.sync.Arc Str) U32}
    {b2 : storage.Base (alloc.vec.Vec U64)} {b3 : storage.Base (Option (alloc.sync.Arc Str))}
    {b4 : storage.Base (alloc.sync.Arc Str)} {b5 : storage.Base (alloc.vec.Vec U32)}
    {rSpa : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {mv1 mv2 : parse.views.ModuleViews} {e1 : env.Environment}
    {iCur : Usize} {oId : Option (alloc.sync.Arc Str)}
    (htx : ¬ core.option.Option.is_none s.transaction = true)
    (hcurNone : s.views.current = none)
    (hb2 : core.slice.Slice.is_empty partialAxioms = .ok bPartEmpty)
    (hsSum : ((if bPartEmpty = true then Result.ok (Sum.inl ())
    else do
      let b3 ← alloc.vec.Vec.is_empty alloc.alloc.Global s.jobs
      if b3 = true then Result.ok (Sum.inl ())
      else do
        let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr "masking partial axioms requires the earlier checks to be finished")
        Result.ok (Sum.inr (core.result.Result.Err e, s))) :
      Result (Unit ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input))) =
    .ok (Sum.inl ()))
    (guarded : visibilityGuard s exposeAll = .ok (.inl ()))
    (hnatSrc : parse.views.Input.native_module_name s modIdx = .ok oNat)
    (hb3 : core.option.Option.is_some_and
      parse.views.Input.enter_module_view.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrBool oNat modName =
    .ok mismatch)
    (hb3t : ¬ mismatch = true)
    (haddGhost : ∀ (repG : storage.Base U32),
    parse.views.ModuleViews.add_module
      { s.views with ordinals_by_name := hideKey s.views.ordinals_by_name modName, repeated := repG }
      modIdx modName imports =
      .ok (.Ok curOrd,
        { s.views with
          modules := mMod, ordinals_by_name := mOrdG, names := b4, parents := b5,
          closures := b2, identities := b3, repeated := repG }))
    (hspaSrc : parse.views.ModuleViews.select_partial_axioms
      { s.views with
        modules := mMod, ordinals_by_name := mOrd1, names := b4, parents := b5,
        closures := b2, identities := b3, current := some curOrd } s.env partialAxioms = .ok (rSpa, mv1, e1))
    (hmv1Rep : mv1.repeated = s.views.repeated)
    (hmv2Rep : mv2.repeated = s.views.repeated)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    {rMask : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (maskGhost : core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1
      rSpa ({ mv1 with ordinals_by_name := mOrdG }, exposeAll, exposed) =
      .ok (rMask, ({ mv1 with ordinals_by_name := mOrdG, current_opaque := mask }, exposeAll, exposed)))
    (handG' : core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2
    rMask ((s.t, e1, { mv1 with ordinals_by_name := mOrdG, current_opaque := mask }) :
      parse.views.Input.enter_module_view.closure_2) =
    .ok (.Ok (), ((s.t, e1, { mv2 with ordinals_by_name := mOrdG }) :
      parse.views.Input.enter_module_view.closure_2)))
    (hiCur : lift (UScalar.cast .Usize curOrd) = .ok iCur)
    (hoIdSrc : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord
      mv2.identities iCur =
    .ok oId)
    {vDir : alloc.vec.Vec U32}
    (hvDir : (if core.option.Option.is_some oId = true then
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 mv2.direct_imports imports
    else .ok mv2.direct_imports) =
    .ok vDir)
    (hb5 : parse.views.Input.has_partial_axioms
      { s with env := e1, views := { mv2 with direct_imports := vDir } } = .ok bHasPart)
    {s1 : parse.Input}
    (hs1Eq : (if bHasPart || mv2.current_opaque.isSome then
        parse.transaction.Input.clear_checking_stores_for_mask
          { s with env := e1, views := { mv2 with direct_imports := vDir } }
      else
        parse.views.Input.refresh_context
          { s with env := e1, views := { mv2 with direct_imports := vDir } } false) = .ok s1)
    (hs'Cl : parse.Input.clear_dependencies s1 = .ok s') :
    parse.views.Input.enter_module_view
      { s with views := { s.views with ordinals_by_name := hideKey s.views.ordinals_by_name modName } }
      modIdx modName imports partialAxioms exposeAll exposed =
        .ok (.Ok (), { s' with views := { s'.views with ordinals_by_name := mOrdG } }) := by
  let sG : parse.Input := { s with views := { s.views with
    ordinals_by_name := hideKey s.views.ordinals_by_name modName } }
  change parse.views.Input.enter_module_view sG _ _ _ _ _ _ = _
  unfold parse.views.Input.enter_module_view
  rw [show core.option.Option.is_none sG.transaction = false by cases h : s.transaction <;> simp [core.option.Option.is_none, h] at htx ⊢]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show core.option.Option.is_some sG.views.current = false by simp [sG, hcurNone, core.option.Option.is_some]]
  have hsSumG : ((if bPartEmpty = true then Result.ok (Sum.inl ())
      else do
        let b3 ← alloc.vec.Vec.is_empty alloc.alloc.Global sG.jobs
        if b3 = true then Result.ok (Sum.inl ())
        else do
          let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
            (toStr "masking partial axioms requires the earlier checks to be finished")
          Result.ok (Sum.inr (core.result.Result.Err e, sG))) :
        Result (Unit ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input))) =
      .ok (Sum.inl ()) := by
    cases bPartEmpty with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsSum ⊢
      obtain ⟨b3, hb3e, hsSum⟩ := bind_eq_ok hsSum
      have hb3eG : alloc.vec.Vec.is_empty alloc.alloc.Global sG.jobs = .ok b3 := hb3e
      rw [hb3eG, bind_ok]
      cases b3 with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hsSum
        obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
        cases Result.ok_injective hsSum
  simp only [Bool.false_eq_true, ↓reduceIte, hb2, bind_ok, hsSumG]
  have guardG : visibilityGuard sG exposeAll = .ok (.inl ()) :=
    visibilityGuard_views guarded sG.views rfl
  unfold visibilityGuard at guardG
  rw [guardG, bind_ok]
  dsimp only
  have hnatG : parse.views.Input.native_module_name sG modIdx = .ok oNat := hnatSrc
  rw [hnatG, bind_ok, hb3, bind_ok, ite_eq_right hb3t]
  simp only [sG, haddGhost s.views.repeated, bind_ok,
    Std.uncurry_apply_pair]
  have hspaG := select_partial_axioms_congr mOrdG s.views.repeated hspaSrc
  simp only [hspaG, bind_ok, Std.uncurry_apply_pair]
  have hmv1RepEq : { mv1 with ordinals_by_name := mOrdG, repeated := s.views.repeated } =
      { mv1 with ordinals_by_name := mOrdG } := by
    cases mv1; dsimp only at hmv1Rep; simp [hmv1Rep]
  rw [hmv1RepEq]
  simp only [maskGhost, parse.views.Input.enter_module_view.closure_1, handG', bind_ok, Std.uncurry_apply_pair,
    parse.views.Input.enter_module_view.closure_2]
  rw [hiCur, bind_ok, hoIdSrc, bind_ok, hvDir, bind_ok]
  have hb5G : parse.views.Input.has_partial_axioms
      { s with env := e1, views := { mv2 with ordinals_by_name := mOrdG, direct_imports := vDir } } = .ok bHasPart := hb5
  rw [hb5G, bind_ok, visibilityMaskBranch]
  have hmv2RepEq : { mv2 with ordinals_by_name := mOrdG, repeated := s.views.repeated, direct_imports := vDir } =
      { mv2 with ordinals_by_name := mOrdG, direct_imports := vDir } := by
    cases mv2; simp only [parse.views.ModuleViews.mk.injEq] at hmv2Rep ⊢; simp [hmv2Rep]
  have hs'RepEq : { s' with views := { s'.views with ordinals_by_name := mOrdG, repeated := s.views.repeated } } =
      { s' with views := { s'.views with ordinals_by_name := mOrdG } } := by
    have hclV := (clear_dependencies_congr_ord_rep mOrdG s.views.repeated hs'Cl).1
    have hrepS' : s'.views.repeated = s.views.repeated := by
      by_cases hb5t' : (bHasPart || mv2.current_opaque.isSome) = true
      · rw [ite_eq_left hb5t'] at hs1Eq
        unfold parse.transaction.Input.clear_checking_stores_for_mask at hs1Eq
        rw [hclV, (refresh_context_congr_ord_rep mOrdG s.views.repeated hs1Eq).2.1]; exact hmv2Rep
      · rw [ite_eq_right hb5t'] at hs1Eq
        rw [hclV, (refresh_context_congr_ord_rep mOrdG s.views.repeated hs1Eq).2.1]; exact hmv2Rep
    cases s' with | mk a b c d e f g h i j k l m n o p q r t u v w =>
    cases c; simp only at hrepS' ⊢; simp [hrepS']
  by_cases hb5t : (bHasPart || mv2.current_opaque.isSome) = true
  · rw [ite_eq_left hb5t] at hs1Eq ⊢
    unfold parse.transaction.Input.clear_checking_stores_for_mask at hs1Eq ⊢
    have hrcG := (refresh_context_congr_ord_rep mOrdG s.views.repeated hs1Eq).2.2
    have hclG := (clear_dependencies_congr_ord_rep mOrdG s.views.repeated hs'Cl).2
    rw [hmv2RepEq] at hrcG; rw [hs'RepEq] at hclG
    rw [hrcG, bind_ok, hclG, bind_ok]
  · rw [ite_eq_right hb5t] at hs1Eq ⊢
    have hrcG := (refresh_context_congr_ord_rep mOrdG s.views.repeated hs1Eq).2.2
    have hclG := (clear_dependencies_congr_ord_rep mOrdG s.views.repeated hs'Cl).2
    rw [hmv2RepEq] at hrcG; rw [hs'RepEq] at hclG
    rw [hrcG, bind_ok, hclG, bind_ok]

private theorem enter_module_view_twin_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {imports : Slice U32} {partialAxioms : Slice (U32 × U32)}
    {exposeAll : Bool} {exposed : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.enter_module_view s modIdx modName imports partialAxioms exposeAll exposed).eval
      (Twin.Body.Kernel.parse.views.Input.enter_module_view s modIdx modName imports partialAxioms exposeAll exposed).entry q =
        .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧
    (r = .Ok () →
      s.transaction.isSome = true ∧
      s.views.current = none ∧
      k.artifactOf (UInt32.ofNat modIdx.val) = none ∧
      (∀ a ∈ k.artifacts, a.2.2.name ≠ modStr) ∧
      (∀ imp ∈ imports.val, (k.artifactOf (UInt32.ofNat imp.val)).isSome) ∧
      (∀ maskPairs : List (Model.ModIdx × Model.Name),
        List.Forall₂ (DenotesPartialAxiom s) partialAxioms.val maskPairs →
        Model.ValidMask k (Model.closureOf' k (imports.val.map fun x => UInt32.ofNat x.val)) maskPairs) ∧
      ∃ k' g',
        g'.marks = g.marks.map EnterViewProof.clearMarkDeps ∧
        s'.views.current.isSome = true ∧
        (∃ curOrd : U32, s'.views.current = some curOrd ∧
          std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
            s'.views.modules.local modIdx = .ok (some curOrd)) ∧
        k'.entries = k.entries ∧ k'.artifacts = k.artifacts ∧
        k'.natives = k.natives ∧ k'.isRoot = k.isRoot ∧
        k'.marks = k.marks ∧ k'.failed = false ∧
        (∃ v, k'.view = some v ∧ v.module = UInt32.ofNat modIdx.val ∧
          (∀ o, o ∈ v.closure ↔ o = UInt32.ofNat modIdx.val ∨
            o ∈ Model.closureOf' k (imports.val.map fun x => UInt32.ofNat x.val)) ∧
          v.root = false) ∧
        (∀ maskPairs : List (Model.ModIdx × Model.Name),
          List.Forall₂ (DenotesPartialAxiom s) partialAxioms.val maskPairs →
          k'.masked = Model.maskOf k maskPairs) ∧
        RepM s' k' g' ctr) ∧
    (∀ err, r = .Err err → RepM s' k g ctr) := by
  have hRefuse : ∀ {P : Prop} (e : error_ast.Error error.Diagnostic), r = .Err e → s' = s →
      ArenasExtend s s' ∧ ArenasExtend s' s ∧
      (r = .Ok () → P) ∧ (∀ err, r = .Err err → RepM s' k g ctr) := by
    intro _ e hr hs'; subst hr; subst s'
    exact ⟨ArenasExtend.refl s, ArenasExtend.refl s, (fun h => by cases h), fun _ _ => hrep⟩
  rw [Twin.Body.Kernel.parse.views.Input.enter_module_view.eq_body] at hrun
  by_cases htx : core.option.Option.is_none s.transaction = true
  · rw [body_dite_pos htx] at hrun
    have ht := (body_lift_ok hrun).1
    obtain ⟨e, _, ht⟩ := bind_eq_ok ht
    obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective ht)
    exact hRefuse e hr.symm hs'.symm
  · rw [body_dite_neg htx] at hrun
    have htxSome : s.transaction.isSome = true := by
      cases h : s.transaction <;> simp [core.option.Option.is_none, h] at htx ⊢
    have hmarksNe : g.marks ≠ [] := by
      intro hemp
      have := hrep.marks.transaction
      rw [hemp] at this; rw [this] at htxSome; cases htxSome
    have hordUndo : ∃ uOrd, s.views.ordinals_by_name.undo = some uOrd := by
      cases hu : s.views.ordinals_by_name.undo with
      | some u => exact ⟨u, rfl⟩
      | none =>
        have hnil := (journaled_none hu).mp hrep.marks.ordinals.1
        have : g.marks.reverse = [] := List.map_eq_nil_iff.mp hnil
        exact absurd (List.reverse_eq_nil_iff.mp this) hmarksNe
    obtain ⟨uOrd, huOrd⟩ := hordUndo
    by_cases hcur : core.option.Option.is_some s.views.current = true
    · rw [body_dite_pos hcur] at hrun
      have ht := (body_lift_ok hrun).1
      obtain ⟨e, _, ht⟩ := bind_eq_ok ht
      obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective ht)
      exact hRefuse e hr.symm hs'.symm
    · rw [body_dite_neg hcur] at hrun
      have hcurNone : s.views.current = none := by
        cases h : s.views.current <;> simp [core.option.Option.is_some, h] at hcur ⊢
      have hkViewNone : k.view = none := by
        cases hv : k.view with
        | none => rfl
        | some v =>
          obtain ⟨curOrd, _, hcurSome, _⟩ := hrep.views.viewMatch.2.2.1 v hv
          rw [hcurNone] at hcurSome; cases hcurSome
      obtain ⟨bPartEmpty, hb2, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨sSum, hsSum, hrun⟩ := body_bind_lift_ok hrun
      cases sSum with
      | inr p =>
        have hpEq : p = (r, s') := Result.ok_injective (body_lift_ok hrun).1
        have hpErr : ∃ e, p = (.Err e, s) := by
          cases bPartEmpty with
          | true => simp only [↓reduceIte] at hsSum; cases Result.ok_injective hsSum
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hsSum
            obtain ⟨b3, _, hsSum⟩ := bind_eq_ok hsSum
            cases b3 with
            | true => simp only [↓reduceIte] at hsSum; cases Result.ok_injective hsSum
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hsSum
              obtain ⟨e, _, hsSum⟩ := bind_eq_ok hsSum
              cases Result.ok_injective hsSum; exact ⟨e, rfl⟩
        obtain ⟨e, rfl⟩ := hpErr
        obtain ⟨hr, hs'⟩ := Prod.mk.inj hpEq
        exact hRefuse e hr.symm hs'.symm
      | inl _ =>
        dsimp only at hrun
        obtain ⟨maskGuard, guarded, hrun⟩ := body_bind_lift_ok hrun
        change visibilityGuard s exposeAll = .ok maskGuard at guarded
        cases maskGuard
        case inr p =>
          obtain ⟨err, rfl⟩ := visibilityGuard_refused guarded
          obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
          exact hRefuse err hr.symm hs'.symm
        rename_i unit
        cases unit
        obtain ⟨oNat, mid1, hnatCall, hrun⟩ := body_bind_ok hrun
        have hnatSrc := native_module_name_twin_src hq hnatCall
        have hq1 := cursor_after hq hnatCall
        obtain ⟨b3, hb3, hrun⟩ := body_bind_lift_ok hrun
        by_cases hb3t : b3 = true
        · rw [body_dite_pos hb3t] at hrun
          have ht := (body_lift_ok hrun).1
          obtain ⟨e, _, ht⟩ := bind_eq_ok ht
          obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective ht)
          exact hRefuse e hr.symm hs'.symm
        · rw [body_dite_neg hb3t] at hrun
          have hb3f : b3 = false := by cases b : b3 with | false => rfl | true => exact absurd b hb3t
          have hnatAgree : ∀ nm', k.nativeNameOf (UInt32.ofNat modIdx.val) = some nm' → nm' = modStr := by
            intro nm' hnm'
            obtain ⟨o0, ho0, hbind⟩ := hrep.views.nativesByIdx modIdx
            have hoEq : o0 = oNat := Result.ok_injective (ho0.symm.trans hnatSrc)
            subst hoEq
            cases o0 with
            | none => rw [hnm'] at hbind; cases hbind
            | some rawNat =>
              simp only [Option.bind_some] at hbind
              rw [hb3f] at hb3
              simp only [core.option.Option.is_some_and,
                parse.views.Input.enter_module_view.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrBool.call_once,
                core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
                Str.Insts.CoreCmpPartialEqStr.eq] at hb3
              have hrawEq : rawNat = modName := by
                obtain ⟨b, hb1, hb2⟩ := bind_eq_ok hb3
                have hb1' := Result.ok_injective hb1
                have hb2' := Result.ok_injective hb2
                rw [← hb1'] at hb2'
                simpa using hb2'
              rw [hrawEq, hstr, hnm'] at hbind
              exact Option.some.inj hbind.symm
          obtain ⟨⟨rAdd, mvAdd⟩, mid2, haddCall, hrun⟩ := body_bind_ok hrun
          have hq2 := cursor_after hq1 haddCall
          rw [Twin.Body.Kernel.parse.views.ModuleViews.add_module.eq_body] at haddCall
          obtain ⟨bMod, midA1, hbModCall, haddCall⟩ := body_bind_ok haddCall
          have hbModSrc := Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq1 hbModCall
          have hqA1 := cursor_after hq1 hbModCall
          by_cases hbModT : bMod = true
          · rw [body_dite_pos hbModT] at haddCall
            have ht := (body_lift_ok haddCall).1
            obtain ⟨_, _, ht⟩ := bind_eq_ok ht
            obtain ⟨_, _, ht⟩ := bind_eq_ok ht
            obtain ⟨_, _, ht⟩ := bind_eq_ok ht
            obtain ⟨_, _, ht⟩ := bind_eq_ok ht
            obtain ⟨e, _, ht⟩ := bind_eq_ok ht
            obtain ⟨hrAdd, hmvAdd⟩ := Prod.mk.inj (Result.ok_injective ht)
            subst hrAdd; subst hmvAdd; dsimp only at hrun
            obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
            exact hRefuse e hr.symm (by rw [← hs'])
          · rw [body_dite_neg hbModT] at haddCall
            have hbModF : bMod = false := by
              cases hb : bMod with
              | false => rfl
              | true => exact absurd hb hbModT
            subst hbModF
            have hmodNone : lookupModU32 s.views.modules modIdx = .ok none := by
              unfold storage.Map.contains_key at hbModSrc
              obtain ⟨o, ho, hb⟩ := bind_eq_ok hbModSrc
              have hbf := Result.ok_injective hb
              cases o with
              | none => exact ho
              | some _ => cases hbf
            have hartNone : k.artifactOf (UInt32.ofNat modIdx.val) = none := by
              cases ha : k.artifactOf (UInt32.ofNat modIdx.val) with
              | none => rfl
              | some art =>
                have hreg := (hrep.views.registryMatch.2.2.2.2.2.1 modIdx).mpr (Or.inl (by simp [ha]))
                obtain ⟨ord, hlook, _⟩ := hreg
                rw [hmodNone] at hlook; cases Result.ok_injective hlook
            obtain ⟨bOrd, midA2, hbOrdCall, haddCall⟩ := body_bind_ok haddCall
            have hqA2 := cursor_after hqA1 hbOrdCall
            by_cases hbOrdT : bOrd = true
            · rw [body_dite_pos hbOrdT] at haddCall
              have ht := (body_lift_ok haddCall).1
              obtain ⟨_, _, ht⟩ := bind_eq_ok ht
              obtain ⟨_, _, ht⟩ := bind_eq_ok ht
              obtain ⟨_, _, ht⟩ := bind_eq_ok ht
              obtain ⟨_, _, ht⟩ := bind_eq_ok ht
              obtain ⟨e, _, ht⟩ := bind_eq_ok ht
              obtain ⟨hrAdd, hmvAdd⟩ := Prod.mk.inj (Result.ok_injective ht)
              subst hrAdd; subst hmvAdd; dsimp only at hrun
              obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
              exact hRefuse e hr.symm (by rw [← hs'])
            · rw [body_dite_neg hbOrdT] at haddCall
              have hbOrdF : bOrd = false := by
                cases hb : bOrd with
                | false => rfl
                | true => exact absurd hb hbOrdT
              subst hbOrdF
              have hordLocNone : fmLook s.views.ordinals_by_name.local.contents modName = none :=
                ordinals_contains_key_false_local hbOrdCall
              have hordSrcNone : lookupStrU32 s.views.ordinals_by_name modName = .ok none := by
                have hck := mapContainsKey_unpacked_PairArcStrU32_L000_6 hrep.views.ordinalsByNameFlatNone hbOrdCall
                unfold storage.Map.contains_key at hck
                obtain ⟨o, ho, hb⟩ := bind_eq_ok hck
                have hbf := Result.ok_injective hb
                cases o with
                | none => exact ho
                | some _ => cases hbf
              have hnoArtName : ∀ a ∈ k.artifacts, a.2.2.name ≠ modStr := by
                intro a ha hnm
                have hartA : k.artifactOf a.1 = some a.2.2 :=
                  Model.KM.artifactOf_of_mem hinv.artifactsNodup.1 ha
                let aIdx : U32 := ⟨BitVec.ofNat 32 a.1.toNat⟩
                have haIdx : UInt32.ofNat aIdx.val = a.1 := by
                  apply UInt32.eq_of_toBitVec_eq
                  change BitVec.ofNat 32 (BitVec.ofNat 32 a.1.toNat).toNat = a.1.toBitVec
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt32.toNat_lt a.1)]
                  exact BitVec.ofNat_toNat (m := 32) a.1.toBitVec |>.trans (BitVec.setWidth_eq _)
                obtain ⟨ordA, hmodA, _⟩ := (hrep.views.registryMatch.2.2.2.2.2.1 aIdx).mpr
                  (Or.inl (by rw [haIdx, hartA]; rfl))
                obtain ⟨rawNm, _, hraw, hlook⟩ :=
                  hrep.views.registryMatch.2.2.2.2.2.2.2.1 aIdx ordA a.2.2 hmodA (haIdx ▸ hartA)
                have hrawEq : rawNm = modName := Layered.Sim.strToUTF8?_inj hraw (hnm ▸ hstr)
                rw [hrawEq, hordSrcNone] at hlook
                cases Result.ok_injective hlook
              have hrawNe : ∀ (idx : U32) (art : Model.Installed) (rawNm : alloc.sync.Arc Str),
                  k.artifactOf (UInt32.ofNat idx.val) = some art →
                  strToUTF8? rawNm = some art.name → rawNm ≠ modName := by
                intro idx art rawNm hart hraw heq; subst heq; rw [hstr] at hraw
                obtain ⟨_, mem⟩ := Model.KM.artifactOf_some hart
                exact hnoArtName _ mem (Option.some.inj hraw).symm
              obtain ⟨lenClo, hlenClo, haddCall⟩ := body_bind_lift_ok haddCall
              obtain ⟨rTry, hrTry, haddCall⟩ := body_bind_lift_ok haddCall
              obtain ⟨rMap, hrMap, haddCall⟩ := body_bind_lift_ok haddCall
              cases rMap with
              | Err eTry =>
                have ht := (body_lift_ok haddCall).1
                obtain ⟨e1, _, ht⟩ := bind_eq_ok ht
                obtain ⟨hrAdd, hmvAdd⟩ := Prod.mk.inj (Result.ok_injective ht)
                subst hrAdd; subst hmvAdd; dsimp only at hrun
                obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                exact hRefuse e1 hr.symm (by rw [← hs'])
              | Ok curOrd =>
                dsimp only at haddCall
                obtain ⟨i1, hi1, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨i2, hi2, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨i3, hi3, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨clo0, hclo0, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨i4, hi4, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨i5, hi5, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨i6, hi6, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨i7, hi7, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨⟨i8, imBack⟩, him, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨i9, hi9, haddCall⟩ := body_bind_lift_ok haddCall
                obtain ⟨sLoop, midA3, hloopCall, haddCall⟩ := body_bind_ok haddCall
                have hloopSrc := add_module_loop_packed_src hrep.views.viewsBases.2 hqA2 hloopCall
                have hqA3 := cursor_after hqA2 hloopCall
                cases sLoop with
                | inl pLoop =>
                  obtain ⟨eLoop, mvLoop⟩ := pLoop
                  have hmvLoopEq : mvLoop = s.views :=
                    (add_module_loop_congr_ord_rep s.views.ordinals_by_name s.views.repeated _ _ _ _ _ _ _ hloopSrc).1
                  subst hmvLoopEq
                  have ht := (body_lift_ok haddCall).1
                  obtain ⟨hrAdd, hmvAdd⟩ := Prod.mk.inj (Result.ok_injective ht)
                  subst hrAdd; subst hmvAdd; dsimp only at hrun
                  obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                  exact hRefuse eLoop hr.symm (by rw [← hs'])
                | inr tLoop =>
                  obtain ⟨mvLoop, clo2, par1⟩ := tLoop
                  have hmvLoopEq : mvLoop = s.views :=
                    (add_module_loop_congr_ord_rep s.views.ordinals_by_name s.views.repeated _ _ _ _ _ _ _ hloopSrc).1
                  subst hmvLoopEq; dsimp only at haddCall
                  obtain ⟨b2, hb2Push, haddCall⟩ := body_bind_lift_ok haddCall
                  obtain ⟨oNm, midA4, hoNmCall, haddCall⟩ := body_bind_ok haddCall
                  have hoNmSrc := Leap.Host.Accessors.mapGet_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr hqA3 hoNmCall
                  have hqA4 := cursor_after hqA3 hoNmCall
                  obtain ⟨oNmC, hoNmC, haddCall⟩ := body_bind_lift_ok haddCall
                  obtain ⟨b3, hb3Push, haddCall⟩ := body_bind_lift_ok haddCall
                  obtain ⟨mMod, midA5, hmModCall, haddCall⟩ := body_bind_ok haddCall
                  have hmModSrc := Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32 hqA4 hmModCall
                  have hqA5 := cursor_after hqA4 hmModCall
                  obtain ⟨name1, hname1, haddCall⟩ := body_bind_lift_ok haddCall
                  have hname1Eq : name1 = modName := by
                    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at hname1
                    exact (Result.ok_injective hname1).symm
                  subst name1
                  obtain ⟨aNm, haNm, haddCall⟩ := body_bind_lift_ok haddCall
                  have haNmEq : aNm = modName := (Result.ok_injective haNm).symm
                  subst aNm
                  obtain ⟨mOrd1, midA6, hmOrdCall, haddCall⟩ := body_bind_ok haddCall
                  have huOrdRoomAndIns : uOrd.entries.val.length < Usize.max ∧
                      ∃ p, std.collections.hash.map.HashMap.insert
                        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
                        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
                        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                        s.views.ordinals_by_name.local modName curOrd = .ok p := by
                    have hmOrdCall' := hmOrdCall
                    rw [Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at hmOrdCall'
                    obtain ⟨s0, hs0, hmOrdCall'⟩ := body_bind_lift_ok hmOrdCall'
                    have hs0Eq : s0 = Sum.inl () := by
                      cases hf : s.views.ordinals_by_name.flat with
                      | none => simp [hf, huOrd, core.option.Option.is_none] at hs0; exact hs0.symm
                      | some _ => simp [hf, core.option.Option.is_none] at hs0; exact hs0.symm
                    subst hs0Eq; dsimp only at hmOrdCall'
                    obtain ⟨_, _, _, hmOrdCall'⟩ := body_bind_ok hmOrdCall'
                    obtain ⟨o, ho, hmOrdCall'⟩ := body_bind_lift_ok hmOrdCall'
                    obtain ⟨uk, huk, hmOrdCall'⟩ := body_bind_lift_ok hmOrdCall'
                    have htail := (body_lift_ok hmOrdCall').1
                    obtain ⟨⟨_, _⟩, _, htail⟩ := bind_eq_ok htail
                    obtain ⟨pIns, hpIns, htail⟩ := bind_eq_ok htail
                    have hukEq : uk = some modName := by
                      rw [huOrd] at ho; simp only [core.option.Option.as_ref] at ho
                      cases Result.ok_injective ho
                      simp only [core.option.Option.map, alloc.sync.Arc.clone, Std.bind_tc_ok] at huk
                      exact (Result.ok_injective huk).symm
                    subst hukEq
                    rw [huOrd] at htail
                    simp only [core.option.Option.as_mut, core.option.Option.unwrapMut0T0, bind_ok] at htail
                    obtain ⟨⟨mu, ub⟩, hmu, htail⟩ := bind_eq_ok htail
                    cases Result.ok_injective hmu
                    dsimp only at htail
                    obtain ⟨_, hent1, _⟩ := bind_eq_ok htail
                    unfold alloc.vec.Vec.push at hent1
                    dsimp only at hent1
                    split at hent1
                    · rename_i hle
                      have hUm : U32.max ≤ Usize.max := usize_max_ge_u32
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hle
                      exact ⟨by omega, ⟨pIns, hpIns⟩⟩
                    · exact absurd hent1 (by simp)
                  obtain ⟨huOrdRoom, hordInsLoc⟩ := huOrdRoomAndIns
                  obtain ⟨hmOrd1Flat, hmOrd1Loc, hmOrd1Rem, ⟨uOrd1, huOrd1⟩, hmOrd1Ne, hmOrd1J⟩ :=
                    ordinals_insert_twin_spec huOrd hmOrdCall
                  have haddTail := (body_lift_ok haddCall).1
                  obtain ⟨b4, hb4Push, haddTail⟩ := bind_eq_ok haddTail
                  obtain ⟨b5, hb5Push, haddTail⟩ := bind_eq_ok haddTail
                  obtain ⟨hrAdd, hmvAdd⟩ := Prod.mk.inj (Result.ok_injective haddTail)
                  subst hrAdd; subst hmvAdd; dsimp only at hrun
                  -- `add_module` succeeds identically on any ghost `(hideKey ord, repG)`
                  obtain ⟨mOrdG, hmOrdG⟩ := ordinals_hideKey_insert (v := curOrd) huOrd hordLocNone huOrdRoom hordInsLoc
                  have haddGhost : ∀ (repG : storage.Base U32),
                      parse.views.ModuleViews.add_module
                        { s.views with ordinals_by_name := hideKey s.views.ordinals_by_name modName, repeated := repG }
                        modIdx modName imports =
                        .ok (.Ok curOrd,
                          { s.views with
                            modules := mMod, ordinals_by_name := mOrdG, names := b4, parents := b5,
                            closures := b2, identities := b3, repeated := repG }) := by
                    intro repG
                    unfold parse.views.ModuleViews.add_module
                    rw [hbModSrc, bind_ok, ite_eq_right (by simp)]
                    have hckG : storage.Map.contains_key
                        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
                        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
                        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
                        Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
                        (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
                        (hideKey s.views.ordinals_by_name modName) modName = .ok false := by
                      unfold storage.Map.contains_key
                      change (lookupStrU32 (hideKey s.views.ordinals_by_name modName) modName >>= _) = .ok false
                      simp [lookupStrU32_hideKey_self hordLocNone]
                    have hi6Eq : i6 = i1 := Result.ok_injective (hi6.symm.trans hi1)
                    subst i6
                    rw [hckG, bind_ok, ite_eq_right (by simp), hlenClo, bind_ok, hrTry, bind_ok, hrMap, bind_ok]
                    simp only
                    rw [hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hclo0, bind_ok, hi4, bind_ok, hi5, bind_ok,
                      bind_ok, hi7, bind_ok, him, bind_ok]
                    simp only [Std.uncurry_apply_pair, hi9, bind_ok]
                    have hloopG := (add_module_loop_congr_ord_rep (hideKey s.views.ordinals_by_name modName) repG
                      imports s.views modIdx _ _ _ _ hloopSrc).2
                    rw [hloopG, bind_ok]
                    simp only [Std.uncurry_apply_pair]
                    rw [hb2Push, bind_ok, hoNmSrc, bind_ok, hoNmC, bind_ok, hb3Push, bind_ok,
                      hmModSrc, bind_ok, hname1, bind_ok, haNm, bind_ok, hmOrdG, bind_ok, hb4Push, bind_ok, hb5Push, bind_ok]
                  -- Peel `select_partial_axioms`
                  have hb2Flat : FlatBaseOK GetKind.VecU64.kind.record b2 :=
                    flatBaseOK_push hrep.views.viewsBases.2 hb2Push
                  have hb4Flat : FlatBaseOK GetKind.ArcStr.kind.record b4 :=
                    flatBaseOK_push hrep.views.viewsBases.1 hb4Push
                  obtain ⟨⟨rSpa, mv1, e1⟩, mid3, hspaCall, hrun⟩ := body_bind_ok hrun
                  have hspaSrc := select_partial_axioms_packed_src hb2Flat
                    (fun fm hfm => (hrep.packed.declsFlat.flatOK fm hfm).1) hq2 hspaCall
                  have hq3 := cursor_after hq2 hspaCall
                  have hpdOrigNil : s.views.partial_definitions.val = [] := by
                    have hkmNil : k.masked = [] := by
                      have hvo := hinv.viewOK; unfold Model.ViewOK at hvo; rw [hkViewNone] at hvo; exact hvo
                    have hm := hrep.views.maskedExact
                    rw [hkmNil] at hm
                    exact List.forall₂_nil_right_iff.mp hm
                  let mv0 : parse.views.ModuleViews :=
                    { s.views with
                      modules := mMod
                      ordinals_by_name := mOrd1
                      names := b4
                      parents := b5
                      closures := b2
                      identities := b3
                      current := some curOrd }
                  obtain ⟨rowsSpa, hrowsSpa, hframeSpa, _, hndSpa, hmv1Eq, hjSpa, hlenSpa, _, _⟩ :=
                    select_partial_axioms_full (mv := mv0) (curOrd := curOrd) rfl hrep.packed.envRows hpdOrigNil hspaSrc
                  have hmv1Clos : FlatBaseOK GetKind.VecU64.kind.record mv1.closures := by
                    rw [hmv1Eq]; exact hb2Flat
                  obtain ⟨⟨rMask, cMask⟩, _, maskCall, hrun⟩ := body_bind_ok hrun
                  have hqMask := cursor_after hq3 maskCall
                  obtain ⟨mask, rfl, maskGhost⟩ := mask_dispatch_ghost (ordG := mOrdG) hmv1Clos hq3 maskCall
                  obtain ⟨⟨rSel, cSel⟩, mid4, handCall, hrun⟩ := body_bind_ok hrun
                  have hq4 := cursor_after hqMask handCall
                  have hfmD1 : ∀ fm, (alloc.sync.Arc.deref e1.decls).flat = some fm →
                      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
                    fun fm hfm => (hrep.packed.declsFlat.flatOK fm (hndSpa.2.2.2.2.2.2.1 ▸ hfm)).1
                  have hnames1 : ArenaWF e1.names := by
                    rw [hndSpa.1]; exact hrep.packed.keys.keys.tables.1
                  have hmv1Names : FlatBaseOK GetKind.ArcStr.kind.record mv1.names := by
                    rw [hmv1Eq]; exact hb4Flat
                  have hmv1RepFlat : FlatBaseOK GetKind.U32.kind.record mv1.repeated := by
                    rw [hmv1Eq]; exact hrep.views.repeatedFlatOK
                  have hstW := hrep.packed.terms.phys.store.terms.store
                  obtain ⟨mv2, hcSelEq, hmv2Ord, hmv2Rep, hmv2Rel, handG⟩ :=
                    select_after_mask_ghost (ordG := mOrdG) (self := { mv1 with current_opaque := mask })
                      hstW.packed hstW.extra hstW.level_args hstW.nats hstW.strs
                      hfmD1 hnames1 hmv1Names hmv1Clos hmv1RepFlat hqMask handCall
                  replace hmv2Ord : mv2.ordinals_by_name = mOrd1 := hmv2Ord.trans (by rw [hmv1Eq])
                  replace hmv2Rep : mv2.repeated = s.views.repeated := hmv2Rep.trans (by rw [hmv1Eq])
                  subst hcSelEq
                  -- Now split on `rSel`!
                  cases rSel with
                  | Err errSel =>
                    have hmv2Eq : mv2 = { mv1 with current_opaque := mask } := hmv2Rel.1 errSel rfl
                    dsimp only at hrun
                    have hfmD1 : ∀ fm, (alloc.sync.Arc.deref e1.decls).flat = some fm →
                        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
                      fun fm hfm => (hrep.packed.declsFlat.flatOK fm (hndSpa.2.2.2.2.2.2.1 ▸ hfm)).1
                    obtain ⟨⟨mv3, e2⟩, mid5, hrestCall, hrun⟩ := body_bind_ok hrun
                    have hrestSrc := restore_partial_definitions_packed_src hfmD1 hq4 hrestCall
                    have hq5 := cursor_after hq4 hrestCall
                    obtain ⟨mv4, mid6, hremCall, hrun⟩ := body_bind_ok hrun
                    obtain ⟨hrEq, hs'Eq⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                    subst hrEq
                    have shape : mv2 = { s.views with
                        modules := mMod, ordinals_by_name := mOrd1, names := b4, parents := b5,
                        closures := b2, identities := b3, current := some curOrd,
                        current_opaque := mv2.current_opaque, partial_definitions := mv2.partial_definitions } := by rw [hmv2Eq, hmv1Eq]
                    obtain ⟨hf, hb, hrep4⟩ := rollback_failed_selection (mv2 := mv2)
                      hrep hcurNone hkViewNone hrawNe hmodNone hb2Push hb3Push hmModSrc hmOrd1Flat hmOrd1Loc
                      hmOrd1Rem huOrd1 hmOrd1Ne hmOrd1J hb4Push hb5Push hpdOrigNil hrowsSpa
                      (by rw [hmv2Eq]; exact hframeSpa) hndSpa hjSpa hlenSpa shape hrestSrc hq5 hremCall
                    rw [← hs'Eq]
                    exact ⟨hf, hb, (fun h => by cases h), fun _ _ => hrep4⟩
                  | Ok _ =>
                    obtain ⟨hmv2Eq, _⟩ := hmv2Rel.2 rfl
                    dsimp only at hrun
                    obtain ⟨iCur, hiCur, hrun⟩ := body_bind_lift_ok hrun
                    obtain ⟨oId, mid5, hoIdCall, hrun⟩ := body_bind_ok hrun
                    have hoIdSrc := baseIndex_panic_OptionArcStr hq4 hoIdCall
                    have hq5 := cursor_after hq4 hoIdCall
                    obtain ⟨vDir, hvDir, hrun⟩ := body_bind_lift_ok hrun
                    obtain ⟨bHasPart, hb5, hrun⟩ := body_bind_lift_ok hrun
                    simp only [visibilityMaskBody] at hrun
                    have hclo2 : FlatBaseOK GetKind.VecU64.kind.record mv2.closures := by
                      rw [hmv2Eq, hmv1Eq]; exact hb2Flat
                    obtain ⟨hrOk, s1, hs1Eq, hs'Cl⟩ :=
                      refresh_and_clear_selected (vDir := vDir) (bHasPart || mv2.current_opaque.isSome)
                        hrep hndSpa hclo2 hq5 hrun
                    subst hrOk
                    have hmv1Rep : mv1.repeated = s.views.repeated := by rw [hmv1Eq]
                    have hsGCall := replay_entered_view (mOrd1 := mOrd1)
                      htx hcurNone hb2 hsSum guarded hnatSrc hb3 hb3t haddGhost hspaSrc hmv1Rep hmv2Rep maskGhost handG
                      hiCur hoIdSrc hvDir hb5 hs1Eq hs'Cl
                    have shape : mv2 = { s.views with
                        modules := mMod, ordinals_by_name := mOrd1, names := b4, parents := b5,
                        closures := b2, identities := b3, current := some curOrd,
                        current_opaque := mv2.current_opaque, partial_definitions := mv2.partial_definitions, «local» := mv2.«local», generation := mv2.generation } := by
                      rw [hmv2Eq, hmv1Eq]
                    obtain ⟨forward, backward, entered⟩ := transport_entered_view hrep hinv hstr htxSome hmarksNe hcurNone hkViewNone hnatAgree
                      hartNone hnoArtName hrawNe hb2Push hb3Push hmModSrc hmOrd1Flat hmOrd1Loc hmOrd1Ne hmOrd1J
                      hb4Push hb5Push hmOrdG hndSpa hjSpa shape hs1Eq hs'Cl hsGCall
                    exact ⟨forward, backward, fun _ => entered, fun _ h => by cases h⟩

/-- Packed Twin simulation for `parse.views.Input.enter_root_view` on both healthy (`RepM`) and
poisoned (`RepMFailed`) inputs. -/
theorem enter_root_view_twin_sim {blake3 : List UInt8 → Model.Digest}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {imports : Slice U32} {partialAxioms : Slice (U32 × U32)}
    {exposeAll : Bool} {exposed : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.enter_root_view s modIdx modName imports partialAxioms exposeAll exposed).eval
      (Twin.Body.Kernel.parse.views.Input.enter_root_view s modIdx modName imports partialAxioms exposeAll exposed).entry q =
        .ok ((r, s'), rest)) :
    ∃ k' g' axioms,
      ArenasExtend s s' ∧ ArenasExtend s' s ∧
      (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
      Model.KM.Step blake3 k
        (.enterRootView (UInt32.ofNat modIdx.val) modStr
          (imports.val.map fun x => UInt32.ofNat x.val) axioms)
        (match r with | .Ok () => .ok | .Err _ => .err) k' ∧
      (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) := by
  classical
  rw [Twin.Body.Kernel.parse.views.Input.enter_root_view.eq_body] at hrun
  obtain ⟨rReady, hready, hrun⟩ := body_bind_lift_ok hrun
  cases rReady with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
    exact ⟨k, g, [], ArenasExtend.refl s, ArenasExtend.refl s, Or.inl rfl,
      Model.KM.Step.enterRootViewRefused, hrep⟩
  | Ok u =>
    cases u
    have hnotFailS : s.transaction_failed = false := by
      unfold parse.transaction.Input.transaction_ready at hready
      cases hf : s.transaction_failed with
      | false => rfl
      | true =>
        simp only [hf, ↓reduceIte] at hready
        obtain ⟨_, _, hready⟩ := bind_eq_ok hready
        cases Result.ok_injective hready
    have hkHealthy : k.failed = false := by
      cases hf : k.failed with
      | false => rfl
      | true =>
        simp only [hf, ↓reduceIte] at hrep
        rw [hrep.failed.1] at hnotFailS; cases hnotFailS
    have hrepH : RepM s k g ctr := by simpa only [hkHealthy, Bool.false_eq_true, ↓reduceIte] using hrep
    by_cases hroot : s.root = true
    · rw [body_dite_pos hroot] at hrun
      obtain ⟨oNat, mid1, hnatCall, hrun⟩ := body_bind_ok hrun
      have hnatSrc := native_module_name_twin_src hq hnatCall
      have hq1 := cursor_after hq hnatCall
      by_cases hoIs : core.option.Option.is_some oNat = true
      · rw [body_dite_pos hoIs] at hrun
        have ht := (body_lift_ok hrun).1
        obtain ⟨_, _, ht⟩ := bind_eq_ok ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
        exact ⟨k, g, [], ArenasExtend.refl s, ArenasExtend.refl s, Or.inl rfl,
          Model.KM.Step.enterRootViewRefused, hrep⟩
      · rw [body_dite_neg hoIs] at hrun
        have hoNatNone : oNat = none := by
          cases oNat <;> simp [core.option.Option.is_some] at hoIs ⊢
        obtain ⟨⟨r1, s1⟩, _, hemvRun, hrun⟩ := body_bind_ok hrun
        obtain ⟨hf1, hb1, hok1, herr1⟩ := enter_module_view_twin_sim hrepH hinv hstr hq1 hemvRun
        cases r1 with
        | Err err =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
          exact ⟨k, g, [], hf1, hb1, Or.inl rfl, Model.KM.Step.enterRootViewRefused,
            by simpa only [hkHealthy, Bool.false_eq_true, ↓reduceIte] using herr1 err rfl⟩
        | Ok u1 =>
          cases u1
          obtain ⟨rfl, hs'Eq⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
          obtain ⟨htxSome, hcurNone, hmodArtNone, hnameFreshModel, himpInstalled, hvalidMaskFn,
            k1, g', hg'Marks, _, hlocalMod1, hk1E, hk1A, hk1N, hk1R, hk1M, hk1F,
            ⟨v1, hk1V, hv1M, hv1C, _⟩, hk1MaskFn, hrep1⟩ := hok1 rfl
          -- Every raw partial axiom pair denotes some `(ModIdx, Name)` under `RepM` (`ownerSupport`).
          have hpairDen : ∀ p : U32 × U32, ∃ q : Model.ModIdx × Model.Name, DenotesPartialAxiom s p q := by
            intro p
            by_cases hs : ∃ h, SelectedPartialHandle s.views p h
            · obtain ⟨h, hsel⟩ := hs
              have ⟨ord, _, hown, _⟩ := hsel
              have hrowSome : (g.rows h).isSome := by
                cases hrow : g.rows h with
                | some _ => rfl
                | none =>
                  have hlu := hrepH.views.ownerSupport h hrow
                  unfold storage.packed.OwnerMap.owner at hown
                  rw [hlu, bind_ok] at hown
                  simp [core.option.Option.map] at hown
              obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hrowSome
              obtain ⟨row, _, hdenR⟩ := hrepH.views.effectiveBackward h raw hraw
              have hdenH : DenotesName s h row.name := hrepH.packed.envRows.names h raw hraw ▸ hdenR.name
              exact ⟨(UInt32.ofNat p.1.val, row.name), rfl, Or.inl ⟨h, hsel, hdenH⟩⟩
            · by_cases hnm : ∃ nm, DenotesName s p.2 nm
              · obtain ⟨nm, hden⟩ := hnm
                exact ⟨(UInt32.ofNat p.1.val, nm), rfl, Or.inr ⟨hs, Or.inl hden⟩⟩
              · exact ⟨(UInt32.ofNat p.1.val, .anonymous), rfl, Or.inr ⟨hs, Or.inr ⟨hnm, rfl⟩⟩⟩
          let axioms : List (Model.ModIdx × Model.Name) :=
            partialAxioms.val.map fun p => Classical.choose (hpairDen p)
          have hforAx : List.Forall₂ (DenotesPartialAxiom s) partialAxioms.val axioms := by
            rw [List.forall₂_iff_get]
            exact ⟨by simp [axioms], fun i h1 h2 => by
              simpa only [axioms, List.get_eq_getElem, List.getElem_map] using
                Classical.choose_spec (hpairDen (partialAxioms.val[i]'h1))⟩
          have hvalidMask := hvalidMaskFn axioms hforAx
          have hk1Mask : k1.masked = Model.maskOf k axioms := hk1MaskFn axioms hforAx
          have hkRoot : k.isRoot = true := hrepH.views.rootEq.symm.trans hroot
          have hkMarksNe : k.marks ≠ [] := by
            intro hemp
            have hgNil : g.marks = [] := by
              have := hrepH.marks.model.lenEq; simp [hemp] at this; exact this
            have htx := hrepH.marks.transaction; rw [hgNil] at htx
            rw [htx] at htxSome; cases htxSome
          have hkViewNone : k.view = none := hrepH.views.viewMatch.1.mp hcurNone
          have hkNatNone : k.nativeNameOf (UInt32.ofNat modIdx.val) = none := by
            obtain ⟨o, ho, hbind⟩ := hrepH.views.nativesByIdx modIdx
            have hoEq : o = none := (Result.ok_injective (ho.symm.trans hnatSrc)).trans hoNatNone
            rw [hoEq] at hbind; exact hbind.symm
          have himpEnt : Model.ImportsEntered k (UInt32.ofNat modIdx.val) modStr
              (imports.val.map fun x => UInt32.ofNat x.val) :=
            ⟨hkNatNone, hmodArtNone, hnameFreshModel, fun imp himp => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp himp
              exact himpInstalled x hx⟩
          let vRoot : Model.View :=
            ⟨UInt32.ofNat modIdx.val,
             UInt32.ofNat modIdx.val :: Model.closureOf' k (imports.val.map fun x => UInt32.ofNat x.val),
             true⟩
          let k' : Model.KM := { k with view := some vRoot, masked := Model.maskOf k axioms }
          have hstep : Model.KM.Step blake3 k
              (.enterRootView (UInt32.ofNat modIdx.val) modStr
                (imports.val.map fun x => UInt32.ofNat x.val) axioms)
              .ok k' :=
            Model.KM.Step.enterRootView hrepH.notFailed.2 hkRoot hkMarksNe hkViewNone himpEnt hvalidMask
          have hrep' : RepM { s1 with root_view := some modIdx } k' g' ctr :=
            EnterViewProof.repM_root_view_transport hrep1 hk1E.symm hk1A.symm hk1N.symm hk1R.symm hk1M.symm
              (hrepH.notFailed.2.trans hk1F.symm) hk1Mask.symm hk1V rfl hv1M.symm
              (fun o => (by simp [vRoot] : o ∈ vRoot.closure ↔ _).trans (hv1C o).symm)
              rfl hlocalMod1
              (fun i mk hmk => by
                cases hmv : mk.view with
                | none => rfl
                | some w =>
                  have hsame := (hinv.marksView i mk hmk (by simp [hmv])).1
                  rw [hkViewNone, hmv] at hsame; cases hsame)
          rw [← hs'Eq]
          exact ⟨k', g', axioms, hf1, hb1, Or.inr hg'Marks, hstep,
            by simpa only [k', hkHealthy, Bool.false_eq_true, ↓reduceIte] using hrep'⟩
    · rw [body_dite_neg hroot] at hrun
      have ht := (body_lift_ok hrun).1
      obtain ⟨_, _, ht⟩ := bind_eq_ok ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
      exact ⟨k, g, [], ArenasExtend.refl s, ArenasExtend.refl s, Or.inl rfl,
        Model.KM.Step.enterRootViewRefused, hrep⟩

theorem rollback_returns_ok_of_tx {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (htx : s.transaction = some cp.owner)
    (h : parse.transaction.Input.rollback s cp = .ok (r, s')) :
    r = .Ok () := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨rOwn, hrOwn, h⟩ := bind_eq_ok h
  have hrOwnOk : rOwn = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at hrOwn
    rw [htx] at hrOwn
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, bind_ok] at hrOwn
    exact (Result.ok_injective hrOwn).symm
  subst hrOwnOk
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

private theorem rollback_module_artifact_body_packed_src
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmarks : k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
      mIn.kind = .session ∧ mOut.kind = .session ∧
      smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
      smIn.cp.views.current = none ∧ smOut.cp.views.current = none)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).eval
      (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).entry q = .ok ((r, s'), rest)) :
    r = .Ok () ∧
    ArenasExtend smOut.inpC s' ∧
    ∃ rows', RepM s'
      { k with
        entries := k.entries.take mOut.len
        marks := ms
        artifacts := k.artifactsAt mOut.artLen
        failed := false
        view := mOut.view
        masked := mOut.masked }
      ⟨rows', srest⟩ ctr := by
  obtain ⟨hkm, hgm, hmInK, hmOutK, hsmInCp, hsmOutCp, hIdleIn, hIdleOut⟩ := hmarks
  rw [Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact.eq_body] at hrun
  obtain ⟨⟨r1, s1⟩, mid1, hrb1, hrun⟩ := body_bind_ok hrun
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hrb1
  have hrb1Src : parse.transaction.Input.rollback s mcp.module = .ok (r1, s1) := by
    rw [← hsmInCp] at hrb1 ⊢
    have hmarks1 : RepMarksM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; dsimp only at hgm; subst hgm; exact hrep.marks
    have hrb1' : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s smIn.cp) u1 mid1 (r1, s1) := by
      unfold BodyRun; rw [← hu1]; exact hrb1
    exact rollback_body_packed_src hrep.packed hmarks1 hkm (hu1 ▸ hq) hrb1'
  have hq1 := cursor_after hq hrb1
  have htx1 : s.transaction = some mcp.module.owner := by
    simp [hrep.marks.transaction, hgm, hsmInCp]
  have hr1Ok : r1 = .Ok () := rollback_returns_ok_of_tx htx1 hrb1Src
  subst hr1Ok; dsimp only at hrun
  have hrep_g : if k.failed then RepMFailed s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr
      else RepM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by
    simp only [hrep.notFailed.2, Bool.false_eq_true, ↓reduceIte]
    cases g; dsimp only at hgm; subst hgm; exact hrep
  obtain ⟨rows1, hrep1, _, _, _⟩ := rollback_session_exact (blake3 := fun _ => default)
    hrep_g hinv hkm hmInK
    (fun m hm => hrep.marks.owners.2 m (by rw [hgm]; exact List.mem_cons_of_mem _ hm))
    (hsmInCp ▸ hrb1Src)
  obtain ⟨u2, hu2⟩ := body_prefix _ _ hrun
  have hrb2Src : parse.transaction.Input.rollback s1 mcp.publication = .ok (r, s') := by
    rw [← hsmOutCp] at hrun ⊢
    have hrb2' : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s1 smOut.cp) u2 rest (r, s') := by
      unfold BodyRun; rw [← hu2]; exact hrun
    exact rollback_body_packed_src hrep1.packed hrep1.marks rfl (hu2 ▸ hq1) hrb2'
  have htx2 : s1.transaction = some mcp.publication.owner := by
    simp [hrep1.marks.transaction, hsmOutCp]
  have hrOk : r = .Ok () := rollback_returns_ok_of_tx htx2 hrb2Src
  subst hrOk
  have hinv1 : Model.KM.Inv
      { k with
        entries := k.entries.take mIn.len
        marks := mOut :: ms
        artifacts := k.artifactsAt mIn.artLen
        failed := false
        view := mIn.view
        masked := mIn.masked } := by
    have hstep : Model.KM.Step (fun _ => default) k (.session .rollback) .ok
        { k with
          entries := k.entries.take mIn.len
          marks := mOut :: ms
          artifacts := k.artifactsAt mIn.artLen
          failed := false
          view := mIn.view
          masked := mIn.masked } :=
      .rollback hkm hmInK
    exact Model.KM.inv_step hinv hstep
  obtain ⟨rows2, hrep2, hExt2, _, _⟩ := rollback_session_exact (blake3 := fun _ => default)
    (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hrep1)
    hinv1 rfl hmOutK
    (fun m hm => hrep.marks.owners.2 m (by rw [hgm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    (hsmOutCp ▸ hrb2Src)
  have hmLe : mOut.len ≤ mIn.len := by
    have hd := hrep.marks.model.markDesc
    rw [hkm] at hd
    exact (List.pairwise_cons.mp hd).1 mOut.len (by simp)
  have hmArtLe : mOut.artLen ≤ mIn.artLen := by
    have hd := hrep.marks.model.markArtDesc
    rw [hkm] at hd
    exact (List.pairwise_cons.mp hd).1 mOut.artLen (by simp)
  have hmInArtLe : mIn.artLen ≤ k.artifacts.length :=
    hrep.marks.model.markArtBounds mIn (by rw [hkm]; exact List.mem_cons_self)
  have hkEq :
      rollbackModel (rollbackModel k mIn (mOut :: ms)) mOut ms =
      { k with
        entries := k.entries.take mOut.len
        marks := ms
        artifacts := k.artifactsAt mOut.artLen
        failed := false
        view := mOut.view
        masked := mOut.masked } := by
    have hdrop := Model.KM.artifactsAt_drop_of_le hmInArtLe hmArtLe
    simp only [rollbackModel, List.take_take, Nat.min_eq_left hmLe, Model.KM.mk.injEq, true_and, and_true]
    simpa only [Model.KM.artifactsAt] using hdrop
  change RepM s' (rollbackModel (rollbackModel k mIn (mOut :: ms)) mOut ms) { rows := rows2, marks := srest } ctr at hrep2
  rw [hkEq] at hrep2
  exact ⟨rfl, hExt2, rows2, hrep2⟩

private theorem directImportAt_to_importsInstalled {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    (hv : RepViews s k rows) (hmod : DenotesModuleArg s rawMod M)
    (hres : parse.artifact.Module.resolve_imports rawMod s = .ok (.Ok imports)) :
    imports.direct.val = rawMod.imports.val.map (·.module) ∧
    imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
    ∀ p ∈ M.imports, ∃ art, k.artifactOf p.1 = some art ∧ art.hash = p.2 ∧ art.toolchain = M.toolchain := by
  obtain ⟨hdir, hfa⟩ := Layered.Check.ModuleCodec.resolve_imports_at hres
  have hmapFst : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst := by
    rw [hdir, ← hmod.importsEq, List.map_map, List.map_map]; rfl
  refine ⟨hdir, hmapFst, fun p hp => ?_⟩
  rw [← hmod.importsEq, List.mem_map] at hp
  obtain ⟨req, hreqMem, rfl⟩ := hp
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hreqMem
  have hlenEq := hfa.length_eq
  have hdi : Layered.Check.ModuleCodec.DirectImportAt s rawMod.toolchain req (imports.modules.val[i]'(hlenEq ▸ hi)) := by
    have := List.forall₂_iff_get.mp hfa
    simpa [hget] using this.2 i hi (hlenEq ▸ hi)
  obtain ⟨hgetA, hhashA, htcA⟩ := hdi
  obtain ⟨o, ho, hsome, hmatch⟩ := hv.artifactsMatch req.module
  change lookupArtifactMap s.views.artifacts req.module = .ok (some _) at hgetA
  rw [hgetA] at ho
  have hoEq : o = some (imports.modules.val[i]'(hlenEq ▸ hi)) := (Result.ok_injective ho).symm
  subst hoEq
  cases hk : k.artifactOf (UInt32.ofNat req.module.val) with
  | none =>
    have := hsome.mp rfl
    rw [hk] at this; simp at this
  | some mArt =>
    obtain ⟨_, hhashEq, htcEq, -, -, -, -⟩ := hmatch _ mArt rfl hk
    refine ⟨mArt, rfl, ?_, ?_⟩
    · rw [← hhashEq]; simpa only [alloc.sync.Arc.deref] using congrArg MultiProcess.digestOfArray hhashA
    · rw [← htcEq, ← hmod.toolchainEq]; simpa only [alloc.sync.Arc.deref] using congrArg MultiProcess.digestOfArray htcA

private theorem repM_lower_ctr_id {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr ctr' : Nat}
    (hrep : RepM s k g ctr') (hle : ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr) :
    RepM s k g ctr :=
  ⟨hrep.notFailed, hrep.packed, hrep.partialShape, hrep.live, hrep.views,
    { hrep.marks with owners := ⟨hrep.marks.owners.1, hle⟩ },
    hrep.caches, hrep.jobs, hrep.identityOK, hrep.prefixSafeRowRefs⟩

private theorem bodyRun_dite_pos {α : Type} {P : Prop} [Decidable P] (h : P)
    {t : P → Body pureSignature α} {e : ¬ P → Body pureSignature α}
    {used rest : Cursor pureSignature} {v : α} :
    BodyRun (if hp : P then t hp else e hp) used rest v ↔ BodyRun (t h) used rest v := by
  simp [h]

private theorem bodyRun_dite_neg {α : Type} {P : Prop} [Decidable P] (h : ¬ P)
    {t : P → Body pureSignature α} {e : ¬ P → Body pureSignature α}
    {used rest : Cursor pureSignature} {v : α} :
    BodyRun (if hp : P then t hp else e hp) used rest v ↔ BodyRun (e h) used rest v := by
  simp [h]

/-- Enter a native module view after opening the paired checkpoints, exposing exact `g'.marks`
and bidirectional arena preservation for the two newly pushed `(modInner, modOuter)` saved marks.
The open invariant also applies to an incoming artifact on an import root. -/
theorem open_module_artifact_checked
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (direct : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s rawMod imports)
      used rest (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        FreshDraw rs.draws iid mcp.publication.owner ∧
        FreshDraw rs.draws iid mcp.module.owner ∧
        mcp.publication.owner.val < mcp.module.owner.val ∧
        (iid, mcp.publication.owner) ∈ rs'.draws ∧
        (iid, mcp.module.owner) ∈ rs'.draws ∧
        ctr' = mcp.module.owner.val ∧
        OpenImportInv k k' M ∧
        (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks.map EnterViewProof.clearMarkDeps ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
          ArenasExtend s smOut.inpC ∧ ArenasExtend smOut.inpC s ∧
          ArenasExtend s smIn.inpC ∧ ArenasExtend smIn.inpC s ∧ smOut.rowsC = g.rows) ∧
        Model.ValidMask k.flushed (Model.closureOf' k (M.imports.map Prod.fst)) M.partialAxioms ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
        (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
  have hRefuseBefore : ∀ (e : error_ast.Error error.Diagnostic), r = .Err e → s' = s →
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        FreshDraw rs.draws iid mcp.publication.owner ∧
        FreshDraw rs.draws iid mcp.module.owner ∧
        mcp.publication.owner.val < mcp.module.owner.val ∧
        (iid, mcp.publication.owner) ∈ rs'.draws ∧
        (iid, mcp.module.owner) ∈ rs'.draws ∧
        ctr' = mcp.module.owner.val ∧
        OpenImportInv k k' M ∧
        (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks.map EnterViewProof.clearMarkDeps ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
          ArenasExtend s smOut.inpC ∧ ArenasExtend smOut.inpC s ∧
          ArenasExtend s smIn.inpC ∧ ArenasExtend smIn.inpC s ∧ smOut.rowsC = g.rows) ∧
        Model.ValidMask k.flushed (Model.closureOf' k (M.imports.map Prod.fst)) M.partialAxioms ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
        (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
    intro e hr same
    subst r
    subst s'
    exact ⟨k, g, ctr, Nat.le_refl _, ArenasExtend.refl _, (fun _ h => by cases h),
      fun _ _ => ⟨rfl, .inl rfl, .inl rfl, by rw [hrep.notFailed.2]; exact hrep⟩⟩
  have hopenRun := hrun
  rw [Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body] at hopenRun
  obtain ⟨rReady, hrReady, hopenRun⟩ := BodyRun.lift_bind hopenRun
  cases rReady with
  | Err eReady =>
    obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
    obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
    exact hRefuseBefore eReady hr.symm hs'.symm
  | Ok _ =>
    obtain ⟨bInMod, hbInMod, hopenRun⟩ := BodyRun.lift_bind hopenRun
    by_cases hbInModT : bInMod = true
    · rw [bodyRun_dite_pos hbInModT] at hopenRun
      obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
      obtain ⟨e, _, hfin⟩ := bind_eq_ok hfin
      obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact hRefuseBefore e hr.symm hs'.symm
    · rw [bodyRun_dite_neg hbInModT] at hopenRun
      have hcurNone : s.views.current = none := by
        unfold parse.views.Input.in_module at hbInMod
        have hbf : core.option.Option.is_some s.views.current = false := by
          exact (Result.ok_injective hbInMod).trans (Bool.eq_false_iff.mpr hbInModT)
        cases hc : s.views.current <;> simp [core.option.Option.is_some, hc] at hbf ⊢
      have hkViewNone : k.view = none := by
        cases hv : k.view with
        | none => rfl
        | some v =>
          obtain ⟨_, _, hcs, _⟩ := hrep.views.viewMatch.2.2.1 v hv
          rw [hcurNone] at hcs; cases hcs
      obtain ⟨oNat, uNat, uRest1, rfl, hnatRun, hopenRun⟩ := BodyRun.bind hopenRun
      obtain ⟨rs2, hqNat, hqRest1⟩ := SimpleReplies.split hq
      have hnatSrc := native_module_name_twin_src (SimpleReplies.allLegal hqNat) (BodyRun.truncate hnatRun)
      obtain ⟨bNe, hbNe, hopenRun⟩ := BodyRun.lift_bind hopenRun
      by_cases hbNeT : bNe = true
      · rw [bodyRun_dite_pos hbNeT] at hopenRun
        obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
        obtain ⟨e, _, hfin⟩ := bind_eq_ok hfin
        obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
        exact hRefuseBefore e hr.symm hs'.symm
      · rw [bodyRun_dite_neg hbNeT] at hopenRun
        have hoNatEq : oNat = some rawMod.«name» := by
          have hbNeF : bNe = false := Bool.eq_false_iff.mpr hbNeT
          subst hbNeF
          exact option_arcstr_ne_false_local hbNe
        have hkNatEq : k.nativeNameOf M.index = some M.name := by
          obtain ⟨o0, ho0, heq0⟩ := hrep.views.nativesByIdx rawMod.index
          rw [hnatSrc, hoNatEq] at ho0
          have ho0Eq : o0 = some rawMod.«name» := (Result.ok_injective ho0).symm
          rw [← hmod.indexEq, ← heq0, ho0Eq, Option.bind_some, hmod.nameEq]
        obtain ⟨bUnowned, hbUnowned, hopenRun⟩ := BodyRun.lift_bind hopenRun
        by_cases hbUnT : bUnowned = true
        · rw [bodyRun_dite_pos hbUnT] at hopenRun
          obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
          obtain ⟨e, _, hfin⟩ := bind_eq_ok hfin
          obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
          exact hRefuseBefore e hr.symm hs'.symm
        · rw [bodyRun_dite_neg hbUnT] at hopenRun
          have hbUnF : bUnowned = false := Bool.eq_false_iff.mpr hbUnT
          subst hbUnF
          have hNoUnowned : Model.NoUnowned k := hrep.views.ownersMatch.1.mp hbUnowned
          -- First checkpoint (`publication`, outer)!
          obtain ⟨⟨rCp1, s1⟩, uCp1, uRest2, rfl, hcp1Run, hopenRun⟩ := BodyRun.bind hopenRun
          obtain ⟨rs3, hqCp1, hqRest2⟩ := SimpleReplies.split hqRest1
          have hdraws12 : ∀ p, p ∈ rs.draws → p ∈ rs2.draws := simpleReplies_draws_sub hqNat
          have hctr2 : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs2.draws ∧ ctr ≤ v.val :=
            hctr.imp id fun ⟨v, hv, hle⟩ => ⟨v, hdraws12 _ hv, hle⟩
          obtain ⟨k1, g1, ctr1, hctrLe1, hExt1, _, hg1Rows, hcp1Ok, hcp1Err⟩ :=
            checkpoint_repM_sim_strong (blake3 := MultiProcess.blake3) hrep hinv hctr2 hqCp1 hcp1Run
          cases rCp1 with
          | Err eCp1 =>
            obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
            obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
            subst hr; subst hs'
            obtain ⟨hctr1Eq, hmarks1, hstep1, hok1, hfail1⟩ := hcp1Err eCp1 rfl
            have hshape : k1 = k ∨ k1 = { k with failed := true } ∨
                (k.toK.FlushOK ∧ k1 = k.flushed) := by
              cases hstep1 with
              | sessionRefusedBefore _ => exact .inl rfl
              | sessionRefusedInFlush _ => exact .inr (.inl rfl)
              | sessionRefusedAfter _ _ flushed => exact .inr (.inr ⟨flushed, rfl⟩)
            have representation : if k1.failed then RepMFailed s1 k1 g1 ctr1 else RepM s1 k1 g1 ctr1 := by
              cases failed : k1.failed
              · exact hok1 failed
              · exact hfail1 failed
            exact ⟨k1, g1, ctr1, hctrLe1, hExt1, (fun _ h => by cases h),
              (fun _ _ => ⟨hctr1Eq, .inl hmarks1, hshape, representation⟩)⟩
          | Ok cpOut =>
            obtain ⟨hfreshOut2, hinOut3, hctr1Eq, hExt1B, hsel1, ⟨smOut, hg1Marks, hsmOutCp, hExtSmOut, hsmOutRows, hs1EqSmOut⟩,
              hk1Eq, hs1Jobs, hstep1, hrep1⟩ := hcp1Ok cpOut rfl
            have hFlushOK : k.toK.FlushOK := by
              cases hstep1 with | checkpoint _ hfl => exact hfl
            have hfreshOut : FreshDraw rs.draws iid cpOut.owner :=
              ⟨hfreshOut2.1, fun p hp => hfreshOut2.2.1 p (hdraws12 p hp),
                fun p hp => hfreshOut2.2.2 p (hdraws12 p hp)⟩
            have hinv1 : Model.KM.Inv k1 := Model.KM.inv_step hinv hstep1
            -- Second checkpoint (`module`, inner)!
            obtain ⟨⟨rCp2, s2⟩, uCp2, uRest3, rfl, hcp2Run, hopenRun⟩ := BodyRun.bind hopenRun
            obtain ⟨rs4, hqCp2, hqRest3⟩ := SimpleReplies.split hqRest2
            have hctr3 : ctr1 = 0 ∨ ∃ v, (iid, v) ∈ rs3.draws ∧ ctr1 ≤ v.val :=
              Or.inr ⟨cpOut.owner, hinOut3, by rw [hctr1Eq]⟩
            obtain ⟨k2, g2, ctr2, hctrLe2, hExt2, _, hg2Rows, hcp2Ok, hcp2Err⟩ :=
              checkpoint_repM_sim_strong (blake3 := MultiProcess.blake3) hrep1 hinv1 hctr3 hqCp2 hcp2Run
            cases rCp2 with
            | Err eCp2 =>
              obtain ⟨hctr2Eq, hg2Marks, hstep2, hok2, hfail2⟩ := hcp2Err eCp2 rfl
              -- Rollback `cpOut` (`s2` → `s3`)!
              obtain ⟨⟨rRb, s3⟩, uRb, uEnd, rfl, hrbRun, hopenRun⟩ := BodyRun.bind hopenRun
              obtain ⟨rs5, hqRb, hqEnd⟩ := SimpleReplies.split hqRest3
              have hk2Marks : k2.marks = ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ :: k.marks ∧
                  k2.entries = k.flushed.entries ∧ k2.artifacts = k.artifacts ∧
                  k2.natives = k.natives ∧ k2.isRoot = k.isRoot ∧ k2.view = k.view ∧ k2.masked = k.masked := by
                cases hstep2 with
                | sessionRefusedBefore _ => simp [hk1Eq, Model.KM.flushed]
                | sessionRefusedInFlush _ => simp [hk1Eq, Model.KM.flushed]
                | sessionRefusedAfter _ _ _ => simp [hk1Eq, Model.KM.flushed]
              have hIdleOut : smOut.cp.views.current = none := by
                have h0 := (hrep1.marks.markViews 0 smOut ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩
                  (by simp [hg1Marks]) (by simp [hk1Eq])).1
                rw [hkViewNone] at h0
                cases hc : smOut.cp.views.current with
                | none => rfl
                | some _ => rw [hc] at h0; cases h0
              have hrbSrc : parse.transaction.Input.rollback s2 cpOut = .ok (rRb, s3) := by
                dsimp only at hrbRun
                have hrbTrunc : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s2 smOut.cp) uRb ([] : Cursor pureSignature) (rRb, s3) := by
                  rw [hsmOutCp]; unfold BodyRun; rw [List.append_nil]; exact BodyRun.truncate hrbRun
                rw [← hsmOutCp]
                cases hkf2 : k2.failed with
                | true =>
                  have hf2 := hfail2 hkf2
                  have hm2 : RepMarksM s2 k2 ⟨g2.rows, smOut :: g.marks⟩ ctr2 := by
                    have hgm2 : g2.marks = smOut :: g.marks := hg2Marks.trans hg1Marks
                    cases g2; dsimp only at hgm2; subst hgm2; exact hf2.marks
                  exact rollback_body_packed_src hf2.packed hm2 hk2Marks.1
                    (by simpa using SimpleReplies.allLegal hqRb) hrbTrunc
                | false =>
                  have ho2 := hok2 hkf2
                  have hm2 : RepMarksM s2 k2 ⟨g2.rows, smOut :: g.marks⟩ ctr2 := by
                    have hgm2 : g2.marks = smOut :: g.marks := hg2Marks.trans hg1Marks
                    cases g2; dsimp only at hgm2; subst hgm2; exact ho2.marks
                  exact rollback_body_packed_src ho2.packed hm2 hk2Marks.1
                    (by simpa using SimpleReplies.allLegal hqRb) hrbTrunc
              have htx2 : s2.transaction = some cpOut.owner := by
                cases hkf2 : k2.failed with
                | true => simp [(hfail2 hkf2).marks.transaction, hg2Marks, hg1Marks, hsmOutCp]
                | false => simp [(hok2 hkf2).marks.transaction, hg2Marks, hg1Marks, hsmOutCp]
              have hrRbOk : rRb = .Ok () := rollback_returns_ok_of_tx htx2 hrbSrc
              subst hrRbOk
              obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
              obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
              subst hr; subst hs'
              have hinv2 : Model.KM.Inv k2 := Model.KM.inv_step hinv1 hstep2
              have hrep2_g : if k2.failed then RepMFailed s2 k2 ⟨g2.rows, smOut :: g.marks⟩ ctr2
                  else RepM s2 k2 ⟨g2.rows, smOut :: g.marks⟩ ctr2 := by
                have hgm2 : g2.marks = smOut :: g.marks := hg2Marks.trans hg1Marks
                cases hkf2 : k2.failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · have ho2 := hok2 hkf2; cases g2; dsimp only at hgm2; subst hgm2; exact ho2
                · have hf2 := hfail2 hkf2; cases g2; dsimp only at hgm2; subst hgm2; exact hf2
              obtain ⟨rows3, hrep3, hExt3, _, _⟩ := rollback_session_exact (blake3 := MultiProcess.blake3)
                hrep2_g hinv2 hk2Marks.1 rfl hrep.marks.owners.2 (hsmOutCp ▸ hrbSrc)
              have hk3Eq :
                  { k2 with
                    entries := k2.entries.take k.entries.length
                    marks := k.marks
                    artifacts := k2.artifactsAt k.artifacts.length
                    failed := false
                    view := k.view
                    masked := k.masked } = k.flushed := by
                have hkf0 := hrep.notFailed.2
                cases k; cases k2
                dsimp only at hkf0 hk2Marks
                simp only [Model.KM.flushed, Model.KM.artifactsAt] at hk2Marks hkf0 ⊢
                obtain ⟨_, he, ha, hn, hr0, hv, hm⟩ := hk2Marks
                simp only [Model.KM.mk.injEq, he, ha, hn, hr0, hkf0, true_and, and_true]
                exact ⟨List.take_of_length_le (by simp), by simp⟩
              unfold rollbackModel at hrep3
              rw [hk3Eq] at hrep3
              exact ⟨k.flushed, ⟨rows3, g.marks⟩, ctr, Nat.le_refl _, Layered.Sim.ArenasExtend.trans hExtSmOut hExt3,
                (fun _ h => by cases h),
                (fun _ _ => ⟨rfl, .inl rfl, .inr (.inr ⟨hFlushOK, rfl⟩),
                  by rw [show k.flushed.failed = false from hrep.notFailed.2]; exact hrep3⟩)⟩
            | Ok cpIn =>
              obtain ⟨hfreshIn3, hinIn4, hctr2Eq, hExt2B, hsel2, ⟨smIn, hg2Marks, hsmInCp, _, _, hs2EqSmIn⟩,
                hk2Eq, hs2Jobs, hstep2, hrep2⟩ := hcp2Ok cpIn rfl
              have hinv2 : Model.KM.Inv k2 := Model.KM.inv_step hinv1 hstep2
              have hfreshIn : FreshDraw rs.draws iid cpIn.owner :=
                ⟨hfreshIn3.1,
                  fun p hp => hfreshIn3.2.1 p (simpleReplies_draws_sub hqCp1 p (hdraws12 p hp)),
                  fun p hp => hfreshIn3.2.2 p (simpleReplies_draws_sub hqCp1 p (hdraws12 p hp))⟩
              have hltOwners : cpOut.owner.val < cpIn.owner.val :=
                hfreshIn3.2.2 (iid, cpOut.owner) hinOut3 rfl
              have hk2Simple : k2 = { k.flushed with
                  marks := ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ ::
                           ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ :: k.marks } := by
                rw [hk2Eq, hk1Eq]
                simp only [Model.KM.flushed, List.length_map, List.map_map, Function.comp_def]
              -- Enter module view (`s2` → `s3`)!
              obtain ⟨⟨rEnt, s3⟩, uEnt, uAfterEnt, rfl, hentRun, hopenRun⟩ := BodyRun.bind hopenRun
              obtain ⟨rs5, hqEnt, hqAfterEnt⟩ := SimpleReplies.split hqRest3
              obtain ⟨hExtEntF, hExtEntB, hentOk, hentErr⟩ :=
                enter_module_view_twin_sim hrep2 hinv2 hmod.nameEq
                  (SimpleReplies.allLegal hqEnt) (BodyRun.truncate hentRun)
              cases rEnt with
              | Ok _ =>
                obtain ⟨hfin, huEmpty⟩ := BodyRun.lift hopenRun
                obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
                subst hr; subst hs'
                obtain ⟨_, _, hartNone2, _, _, hvalidMask2, k3, g3, hg3Marks, _, _,
                  hk3Ent, hk3Art, hk3Nat, hk3Root, hk3Marks, hk3Fail, ⟨v3, hk3View, hv3Mod, hv3Clo, hv3Root⟩,
                  hmask3Eq, hrep3⟩ := hentOk rfl
                -- Transport `DenotesPartialAxiom` from `s` to `s2` along `hExt1` + `hExt2`!
                have hExt02 : ArenasExtend s s2 := Layered.Sim.ArenasExtend.trans hExt1 hExt2
                have hExt20 : ArenasExtend s2 s := Layered.Sim.ArenasExtend.trans hExt2B hExt1B
                have hsel02 : ∀ p h, SelectedPartialHandle s2.views p h ↔ SelectedPartialHandle s.views p h :=
                  fun p h => (hsel2 p h).trans (hsel1 p h)
                have hfp2 : List.Forall₂ (DenotesPartialAxiom s2) rawMod.partial_axioms.val M.partialAxioms := by
                  rw [List.forall₂_iff_get]
                  refine ⟨hmod.axiomsLen, fun i hi1 hi2 => ?_⟩
                  have hd0 := hmod.axiomsDen i (rawMod.partial_axioms.val[i]'hi1) (M.partialAxioms[i]'hi2)
                    (by simp) (by simp)
                  exact denotesPartialAxiom_transport hExt02 hExt20 hsel02 hd0
                have hValidMask : Model.ValidMask k.flushed (Model.closureOf' k (M.imports.map Prod.fst)) M.partialAxioms := by
                  have hvm := hvalidMask2 M.partialAxioms hfp2
                  simp only [alloc.vec.Vec.deref, Slice.from_val] at hvm
                  rw [direct, hk2Simple] at hvm
                  exact hvm
                have hartNone0 : k.artifactOf M.index = none := by
                  rw [← hmod.indexEq]; simpa [hk2Simple, Model.KM.flushed, Model.KM.artifactOf] using hartNone2
                              -- Rekind marks in `k3` (`.session, .session` → `.modInner, .modOuter`) and replace `v3.closure` with `Model.closureOf k M`!
                let kFinal : Model.KM :=
                  { k.flushed with
                    marks := ⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩ ::
                             ⟨k.entries.length, k.artifacts.length, .modOuter, k.view, k.masked⟩ :: k.marks
                    view := some ⟨M.index, Model.closureOf k M, false⟩
                    masked := Model.maskOf k.flushed M.partialAxioms }
                have hk3Mask : k3.masked = Model.maskOf k.flushed M.partialAxioms := by
                  have := hmask3Eq M.partialAxioms hfp2
                  rw [hk2Simple] at this; exact this
                have hk3Shape : k3 = { kFinal with
                    marks := ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ ::
                             ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ :: k.marks
                    view := some v3 } := by
                  have hkf0 := hrep.notFailed.2
                  cases k3
                  simp only [kFinal, hk2Simple, Model.KM.flushed, hkf0] at hk3Ent hk3Art hk3Nat hk3Root hk3Marks hk3Fail hk3View hk3Mask ⊢
                  subst hk3Ent hk3Art hk3Nat hk3Root hk3Marks hk3Fail hk3View hk3Mask; rfl
                have hrep3Rekind : RepM s3 { kFinal with view := some v3 } g3 ctr2 := by
                  rw [hk3Shape] at hrep3
                  exact repM_rekind_marks hrep3
                    (by simp [kFinal]) (by
                    intro i hi; match i with
                    | 0 => exact ⟨rfl, rfl, rfl, rfl⟩
                    | 1 => exact ⟨rfl, rfl, rfl, rfl⟩
                    | i + 2 => exact ⟨rfl, rfl, rfl, rfl⟩)
                have hrepFinal : RepM s3 kFinal g3 ctr2 := by
                  have hvCloIff : ∀ o, o ∈ Model.closureOf k M ↔ o ∈ v3.closure := fun o => by
                    rw [hv3Clo]
                    simp only [alloc.vec.Vec.deref, Slice.from_val]
                    rw [direct, hmod.indexEq, hk2Simple]
                    simp [Model.closureOf, Model.KM.flushed, Model.closureOf']
                  have hrepV := repM_replace_view_closure hrep3Rekind rfl hvCloIff
                  have hvEq : ({ v3 with closure := Model.closureOf k M } : Model.View) =
                      ⟨M.index, Model.closureOf k M, false⟩ := by
                    cases v3; simp only [Model.View.mk.injEq] at hv3Mod hv3Root ⊢
                    exact ⟨hv3Mod.trans hmod.indexEq, trivial, hv3Root⟩
                  have hkFinalEq : ({ { kFinal with view := some v3 } with view := some { v3 with closure := Model.closureOf k M } } : Model.KM) = kFinal := by
                    rw [hvEq]
                  rwa [hkFinalEq] at hrepV
                have hinOutFinal : (iid, cpOut.owner) ∈ rs'.draws := by
                  have h5 : (iid, cpOut.owner) ∈ rs5.draws :=
                    simpleReplies_draws_sub hqEnt _ (simpleReplies_draws_sub hqCp2 _ hinOut3)
                  exact simpleReplies_draws_sub hqAfterEnt _ h5
                have hinInFinal : (iid, cpIn.owner) ∈ rs'.draws :=
                  simpleReplies_draws_sub hqAfterEnt _ (simpleReplies_draws_sub hqEnt _ hinIn4)
                refine ⟨kFinal, g3, ctr2, Nat.le_trans hctrLe1 hctrLe2,
                  Layered.Sim.ArenasExtend.trans hExt02 hExtEntF,
                  fun mcp hmcp => ?_, fun _ h => by cases h⟩
                cases hmcp
                exact ⟨hfreshOut, hfreshIn, hltOwners, hinOutFinal, hinInFinal, hctr2Eq,
                  ⟨hinv, hrep.notFailed.2, hkViewNone, hNoUnowned, hkNatEq, hartNone0, hFlushOK, rfl⟩,
                  ⟨EnterViewProof.clearMarkDeps smIn, EnterViewProof.clearMarkDeps smOut,
                    by rw [hg3Marks, hg2Marks, hg1Marks]; rfl, hsmInCp, hsmOutCp,
                    by simpa only [ArenasExtend, EnterViewProof.clearMarkDeps] using hExtSmOut,
                    by simpa only [ArenasExtend, EnterViewProof.clearMarkDeps, hs1EqSmOut] using hExt1B,
                    by simpa only [ArenasExtend, EnterViewProof.clearMarkDeps, hs2EqSmIn] using hExt02,
                    by simpa only [ArenasExtend, EnterViewProof.clearMarkDeps, hs2EqSmIn] using hExt20,
                    hsmOutRows⟩, hValidMask, hrepFinal⟩
              | Err errEnt =>
                have hrep3 := hentErr errEnt rfl
                -- Rollback both checkpoints via `rollback_module_artifact` (`s3` → `s4`)!
                obtain ⟨⟨rRb, s4⟩, uRb, uEnd, rfl, hrbRun, hopenRun⟩ := BodyRun.bind hopenRun
                obtain ⟨rs6, hqRb, _⟩ := SimpleReplies.split hqAfterEnt
                have hIdleIn : smIn.cp.views.current = none := by
                  have h0 := (hrep2.marks.markViews 0 smIn ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩
                    (by simp [hg2Marks]) (by simp [hk2Simple])).1
                  rw [hkViewNone] at h0
                  cases hc : smIn.cp.views.current with
                  | none => rfl
                  | some _ => rw [hc] at h0; cases h0
                have hIdleOut : smOut.cp.views.current = none := by
                  have h0 := (hrep2.marks.markViews 1 smOut ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩
                    (by simp [hg2Marks, hg1Marks]) (by simp [hk2Simple])).1
                  rw [hkViewNone] at h0
                  cases hc : smOut.cp.views.current with
                  | none => rfl
                  | some _ => rw [hc] at h0; cases h0
                obtain ⟨hrRbOk, hExt4, rows4, hrep4⟩ :=
                  rollback_module_artifact_body_packed_src hrep3 hinv2
                    ⟨by rw [hk2Simple], by rw [hg2Marks, hg1Marks], rfl, rfl, hsmInCp, hsmOutCp, hIdleIn, hIdleOut⟩
                    (SimpleReplies.allLegal hqRb) (BodyRun.truncate hrbRun)
                subst hrRbOk
                obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
                obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
                subst hr; subst hs'
                have hk4Eq :
                    { k2 with
                      entries := k2.entries.take k.entries.length
                      marks := k.marks
                      artifacts := k2.artifactsAt k.artifacts.length
                      failed := false
                      view := k.view
                      masked := k.masked } = k.flushed := by
                  have hkf0 := hrep.notFailed.2
                  rw [hk2Simple]; cases k; dsimp only at hkf0
                  simp only [Model.KM.flushed, Model.KM.artifactsAt, Model.KM.mk.injEq, hkf0, true_and, and_true]
                  exact ⟨List.take_of_length_le (by simp), by simp⟩
                rw [hk4Eq] at hrep4
                have hrep4Low : RepM s4 k.flushed ⟨rows4, g.marks⟩ ctr :=
                  repM_lower_ctr_id hrep4 hrep.marks.owners.2
                exact ⟨k.flushed, ⟨rows4, g.marks⟩, ctr, Nat.le_refl _, Layered.Sim.ArenasExtend.trans hExtSmOut hExt4,
                  (fun _ h => by cases h),
                  (fun _ _ => ⟨rfl, .inl rfl, .inr (.inr ⟨hFlushOK, rfl⟩),
                    by rw [show k.flushed.failed = false from hrep.notFailed.2]; exact hrep4Low⟩)⟩

/-- Simulation of `begin_module_artifact` over `BodyRun` and `SimpleReplies`: flushes pending
jobs, opens the paired `(modOuter, modInner)` checkpoints with fresh drawn
owners (`publication` then `module`), enters `M`'s view, exposes exact `g'.marks` and bidirectional
arena preservation for the two newly opened marks, and simulates `KM.Step.beginModule` /
`beginModuleRefused*`. -/
theorem begin_module_artifact_sim
    {blake3 : List UInt8 → Model.Digest}
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact s rawMod)
      used rest (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        FreshDraw rs.draws iid mcp.publication.owner ∧
        FreshDraw rs.draws iid mcp.module.owner ∧
        mcp.publication.owner.val < mcp.module.owner.val ∧
        (iid, mcp.publication.owner) ∈ rs'.draws ∧
        (iid, mcp.module.owner) ∈ rs'.draws ∧
        ctr' = mcp.module.owner.val ∧
        (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks.map EnterViewProof.clearMarkDeps ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
          ArenasExtend s smOut.inpC ∧ ArenasExtend smOut.inpC s ∧
          ArenasExtend s smIn.inpC ∧ ArenasExtend smIn.inpC s) ∧
        Model.KM.Step blake3 k (.beginModule M) .ok k' ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
        Model.KM.Step blake3 k (.beginModule M) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  have hRefuseBefore : ∀ (e : error_ast.Error error.Diagnostic),
      r = .Err e → s' = s →
      ∃ k' g' ctr', ctr ≤ ctr' ∧ ArenasExtend s s' ∧
        (∀ mcp, r = .Ok mcp →
          FreshDraw rs.draws iid mcp.publication.owner ∧
          FreshDraw rs.draws iid mcp.module.owner ∧
          mcp.publication.owner.val < mcp.module.owner.val ∧
          (iid, mcp.publication.owner) ∈ rs'.draws ∧
          (iid, mcp.module.owner) ∈ rs'.draws ∧
          ctr' = mcp.module.owner.val ∧
          (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks.map EnterViewProof.clearMarkDeps ∧
            smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
            ArenasExtend s smOut.inpC ∧ ArenasExtend smOut.inpC s ∧
            ArenasExtend s smIn.inpC ∧ ArenasExtend smIn.inpC s) ∧
          Model.KM.Step blake3 k (.beginModule M) .ok k' ∧
          RepM s' k' g' ctr') ∧
        (∀ err, r = .Err err → ctr' = ctr ∧
          (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
          Model.KM.Step blake3 k (.beginModule M) .err k' ∧
          (k'.failed = false → RepM s' k' g' ctr') ∧ (k'.failed = true → RepMFailed s' k' g' ctr')) := by
    intro e hr hs'; subst hr; subst s'
    exact ⟨k, g, ctr, Nat.le_refl _, ArenasExtend.refl s,
      (fun _ h => by cases h),
      (fun _ _ => ⟨rfl, .inl rfl, .beginModuleRefusedBefore, fun _ => hrep, fun hf => by
        rw [hrep.notFailed.2] at hf; cases hf⟩)⟩
  rw [Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact.eq_body] at hrun
  obtain ⟨rPub, hrPub, hrun⟩ := BodyRun.lift_bind hrun
  cases rPub with
  | Err ePub =>
    obtain ⟨hfin, _⟩ := BodyRun.lift hrun
    obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
    exact hRefuseBefore ePub hr.symm hs'.symm
  | Ok _ =>
    have hkRootF : k.isRoot = false := hrep.views.rootEq.symm.trans (ensure_publishes_root hrPub)
    obtain ⟨rRes, uRes, uOpen, rfl, hresRun, hopenRun⟩ := BodyRun.bind hrun
    obtain ⟨rs1, hqRes, hqOpen⟩ := SimpleReplies.split hq
    have hresSrc := resolve_imports_twin_src (SimpleReplies.allLegal hqRes) (BodyRun.truncate hresRun)
    cases rRes with
    | Err eRes =>
      obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
      obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact hRefuseBefore eRes hr.symm hs'.symm
    | Ok imports =>
      obtain ⟨_, direct, installed⟩ := directImportAt_to_importsInstalled hrep.views hmod hresSrc
      have priorDraws := simpleReplies_draws_sub hqRes
      have counter : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs1.draws ∧ ctr ≤ v.val :=
        hctr.imp id fun ⟨v, mem, bound⟩ => ⟨v, priorDraws _ mem, bound⟩
      obtain ⟨k', g', ctr', bound, growth, opened, refused⟩ :=
        open_module_artifact_checked hrep hinv hmod direct counter hqOpen hopenRun
      refine ⟨k', g', ctr', bound, growth, ?_, ?_⟩
      · intro mcp returned
        obtain ⟨freshOut, freshIn, order, outDrawn, inDrawn, counterEq, openInv,
          ⟨smIn, smOut, hgm, hcpIn, hcpOut, he1, he2, he3, he4, _⟩, mask, rep⟩ :=
          opened mcp returned
        obtain ⟨_, healthy, inactive, owned, native, missing, flushed, rfl⟩ := openInv
        have fresh (x : U64) (hx : FreshDraw rs1.draws iid x) : FreshDraw rs.draws iid x :=
          ⟨hx.1, fun p h => hx.2.1 p (priorDraws p h), fun p h => hx.2.2 p (priorDraws p h)⟩
        exact ⟨fresh _ freshOut, fresh _ freshIn, order, outDrawn, inDrawn, counterEq,
          ⟨smIn, smOut, hgm, hcpIn, hcpOut, he1, he2, he3, he4⟩,
          .beginModule healthy hkRootF inactive owned ⟨native, missing, installed⟩ mask flushed, rep⟩
      · intro err returned
        obtain ⟨counterEq, hgm, shape, rep⟩ := refused err returned
        refine ⟨counterEq, hgm, ?_, ?_, ?_⟩
        · rcases shape with rfl | rfl | ⟨flushed, rfl⟩
          · exact .beginModuleRefusedBefore
          · exact .beginModuleRefusedInFlush
          · exact .beginModuleRefusedAfter hrep.notFailed.2 flushed
        · intro healthy
          simpa only [healthy, Bool.false_eq_true, ↓reduceIte] using rep
        · intro poisoned
          simpa only [poisoned, ↓reduceIte] using rep

/-- On a poisoned input (`transaction_failed = true`), `begin_module_artifact` refuses before
mutating the input (`ensure_publishes`, `resolve_imports`, or `open_module_artifact`'s
`transaction_ready` check). -/
theorem begin_module_artifact_failed_twin
    {used rest : Cursor pureSignature} {s s' : parse.Input} {rawMod : parse.artifact.Module}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hfail : s.transaction_failed = true)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact s rawMod)
      used rest (r, s')) :
    (∃ e, r = .Err e) ∧ s' = s := by
  rw [Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact.eq_body] at hrun
  obtain ⟨rPub, _, hrun⟩ := BodyRun.lift_bind hrun
  cases rPub with
  | Err ePub =>
    obtain ⟨hfin, _⟩ := BodyRun.lift hrun
    obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
    exact ⟨⟨ePub, hr.symm⟩, hs'.symm⟩
  | Ok _ =>
    obtain ⟨rRes, _, _, rfl, _, hopenRun⟩ := BodyRun.bind hrun
    cases rRes with
    | Err eRes =>
      obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
      obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact ⟨⟨eRes, hr.symm⟩, hs'.symm⟩
    | Ok imports =>
      dsimp only at hopenRun
      rw [Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body] at hopenRun
      obtain ⟨rReady, hrReady, hopenRun⟩ := BodyRun.lift_bind hopenRun
      unfold parse.transaction.Input.transaction_ready at hrReady
      simp only [hfail, ↓reduceIte] at hrReady
      obtain ⟨e, _, hrReady⟩ := bind_eq_ok hrReady
      have hrEq : rReady = .Err e := (Result.ok_injective hrReady).symm
      subst hrEq
      obtain ⟨hfin, _⟩ := BodyRun.lift hopenRun
      obtain ⟨hr, hs'⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact ⟨⟨e, hr.symm⟩, hs'.symm⟩

/-- Composes `thaw_body_before_refresh` with `parse.views.Input.refresh_context_src` so a generated
`snapshot.thaw.thaw'` run yields a page-equivalent `frOut` satisfying `RepFrozen frOut k s₀`
and `snapshot.thaw.thaw' frOut threads = .ok s'`. -/
theorem thaw_body_to_src {fr : alloc.sync.Arc snapshot.thaw.Frozen} {k : Model.FrozenK}
    {s₀ s' : parse.Input} {threads : NonZeroUsize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hfr : RepFrozen fr k s₀)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw' fr threads).eval
      (Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw' fr threads).entry q = .ok (s', rest)) :
    ∃ frOut : alloc.sync.Arc snapshot.thaw.Frozen,
      RepFrozen frOut k s₀ ∧ snapshot.thaw.thaw' frOut threads = .ok s' := by
  obtain ⟨frOut, mid, qTail, hfrOut, hlegalTail, hrefRun, hthawOfRef, hfmN, hfmD, hfmC⟩ :=
    thaw_body_before_refresh hfr legal run
  have hrefSrc : parse.views.Input.refresh_context mid false = .ok s' :=
    Leap.Host.Transfer.parse.views.Input.refresh_context_src hfmN hfmD (fun _ _ => hfmC) hlegalTail hrefRun
  exact ⟨frOut, hfrOut, hthawOfRef hrefSrc⟩

end

end

end Layered.Stateful
