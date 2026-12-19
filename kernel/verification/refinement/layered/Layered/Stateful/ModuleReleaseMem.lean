import Layered.Stateful.ModuleImport

/-!
# Releasing checking memory in a module input

The pooled stores keep their declaration receipts. Page trimming keeps the backing image and
decoded reads. The saved environments' flat maps are updated to the same cache as the live maps,
leaving the journal overlays and checkpoint identities intact.
-/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.PureRun
open Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Host.Occurrence (Body)

private noncomputable abbrev evalRelease {α : Type} (b : Body pureSignature α) := b.eval b.entry

private theorem releaseSuffix {o : Option InputId} {α : Type} {q rest : Cursor pureSignature}
    {b : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease b q = .ok (out, rest)) :
    AllReplies (LegalReply pureSessionProgram.closures o) rest := by
  obtain ⟨front, rfl⟩ := body_prefix _ _ run
  exact allReplies_suffix legal

private theorem releaseLegalRead {o : Option InputId} {k : PureSite} {arg : k.Arg} {v : k.Reply}
    {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease (Body.read (σ := pureSignature) k arg) q = .ok (v, rest)) :
    ∃ t, LegalReply pureSessionProgram.closures o ⟨k, arg, v, t⟩ := by
  obtain ⟨t, rfl⟩ := body_read_ok run
  exact ⟨t, legal _ (List.mem_cons_self ..)⟩

private abbrev PagesMut (E C : Type) :=
  Option (storage.page_cache.Pages E) × (Option (storage.page_cache.Pages E) → C)

private def LoanFrame {E C : Type} (rel : C → C → Prop) (src : C) (loan : PagesMut E C) : Prop :=
  loan.2 loan.1 = src ∧
  ∀ p p', loan.1 = some p → SamePages p p' → rel src (loan.2 (some p'))

private theorem loanFrameWrap {E C D : Type} {rel : C → C → Prop} {rel' : D → D → Prop}
    {src : C} {wrap : C → D} {loan : PagesMut E C}
    (frame : LoanFrame rel src loan)
    (map : ∀ {out}, rel src out → rel' (wrap src) (wrap out)) :
    LoanFrame rel' (wrap src) (loan.1, fun p => wrap (loan.2 p)) :=
  ⟨congrArg wrap frame.1, fun p p' hp same => map (frame.2 p p' hp same)⟩

private theorem loanFrameBase {E : Type} {b : storage.Base E} {loan : PagesMut E (storage.Base E)}
    (run : storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut b = .ok loan) :
    LoanFrame BaseSamePages b loan := by
  unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut at run
  cases hflat : b.flat with
  | none =>
    simp only [hflat] at run
    cases Result.ok_injective run
    exact ⟨rfl, fun _ _ h _ => by cases h⟩
  | some flat =>
    cases hpages : flat.pages with
    | none =>
      simp only [hflat, hpages, core.option.Option.as_mut, bind_ok] at run
      cases Result.ok_injective run
      have unchanged : { b with flat := some { flat with pages := none } } = b := by
        cases b; cases flat; simp_all
      exact ⟨unchanged, fun _ _ h _ => by cases h⟩
    | some p =>
      simp only [hflat, hpages, core.option.Option.as_mut, bind_ok] at run
      cases Result.ok_injective run
      have unchanged : { b with flat := some { flat with pages := some p } } = b := by
        cases b; cases flat; simp_all
      refine ⟨unchanged, fun old new eq same => ?_⟩
      cases Option.some.inj eq
      exact ⟨rfl, rfl, by simp only [hflat]; exact ⟨rfl, rfl, rfl, rfl, by simpa only [hpages, Option.getD_some] using same⟩⟩

private theorem loanFrameArc {o : Option InputId} {k : PureArcKind} {E C : Type}
    {src : k.Val} {wrap : k.Val → C} {rel : C → C → Prop}
    {q rest : Cursor pureSignature} {loan : PagesMut E C}
    {f : (Option k.Val × (Option k.Val → k.Val)) → Body pureSignature (PagesMut E C)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (noneRun : ∀ back, f (none, back) = Body.lift (.ok (none, fun _ => wrap (back none))))
    (someRun : ∀ {back q rest answer}, (∀ x, back (some x) = x) →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      evalRelease (f (some src, back)) q = .ok (answer, rest) → LoanFrame rel (wrap src) answer)
    (run : evalRelease ((Body.read (σ := pureSignature) (PureSite.arcGetMut k) src).bind f) q =
      .ok (loan, rest)) :
    LoanFrame rel (wrap src) loan := by
  obtain ⟨⟨value, back⟩, mid, read, tail⟩ := body_bind_ok run
  obtain ⟨_, allowed⟩ := releaseLegalRead legal read
  obtain ⟨_, _, allowed⟩ := allowed
  cases allowed with
  | arcGetMut hSome hNone =>
    cases value with
    | none =>
      rw [noneRun] at tail
      cases Result.ok_injective (body_lift_ok tail).1
      exact ⟨congrArg wrap (hNone rfl), fun _ _ h _ => by cases h⟩
    | some cur =>
      obtain ⟨rfl, hback⟩ := hSome cur rfl
      exact someRun hback (releaseSuffix legal read) tail

private theorem loanFrameBind {E C D : Type} {src : C} {wrap : C → D}
    {rel : C → C → Prop} {rel' : D → D → Prop} {loan : PagesMut E D}
    {b : Body pureSignature (PagesMut E C)} {q rest : Cursor pureSignature}
    (frame : ∀ {answer tail}, evalRelease b q = .ok (answer, tail) → LoanFrame rel src answer)
    (map : ∀ {out}, rel src out → rel' (wrap src) (wrap out))
    (run : evalRelease (b.bind fun p => Body.lift
      (let (pages, put) := p
       Result.ok (pages, fun next => wrap (put next)))) q = .ok (loan, rest)) :
    LoanFrame rel' (wrap src) loan := by
  obtain ⟨⟨pages, put⟩, _, first, after⟩ := body_bind_ok run
  cases Result.ok_injective (body_lift_ok after).1
  exact loanFrameWrap (frame first) map

private theorem mapSamePages_replace {K V : Type} {src : storage.Map K V}
    {flat : storage.FlatMap K V} (hflat : src.flat = some flat) {entries : storage.Base (K × V)}
    (same : BaseSamePages flat.entries entries) :
    MapSamePages src {src with flat := some {flat with entries := entries}} :=
  by
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    change (match src.flat, (some {flat with entries := entries} : Option (storage.FlatMap K V)) with
      | none, none => True
      | some a, some b => b.lookup = a.lookup ∧ BaseSamePages a.entries b.entries
      | _, _ => False)
    rw [hflat]
    exact ⟨rfl, same⟩

private theorem pagesTrimRule {o : Option InputId} {k : Leap.Host.Generated.PageRecordKind}
    {src out : storage.page_cache.Pages k.Elem} {limit : Usize} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease (Body.read (σ := pureSignature) (PureSite.pagesTrim k) (src, limit)) q =
      .ok (out, rest)) :
    SamePages src out := by
  obtain ⟨_, _, _, allowed⟩ := releaseLegalRead legal run
  cases allowed with
  | pagesTrim same => exact same

private theorem visitFinish {C E : Type} {R : C → C → Prop}
    {src : C} {budget : parse.pages.Budget} {start : Sum C (parse.pages.Budget × C)}
    {pagesOf : C → Body pureSignature (Option (storage.page_cache.Pages E))}
    {withBytes : C → storage.page_cache.Pages E → Body pureSignature (parse.pages.Budget × C)}
    {q rest : Cursor pureSignature} {out : parse.pages.Budget × C}
    (selected : R src (start.elim id Prod.snd))
    (bytes : ∀ {cache pages q rest out},
      evalRelease (withBytes cache pages) q = .ok (out, rest) → out.2 = cache)
    (run : evalRelease (Sum.casesOn start (fun c =>
      if _ : core.option.Option.is_none budget.keep = true then
        (pagesOf c).bind fun options =>
          Option.casesOn options (Body.lift (.ok (budget, c))) (withBytes c)
      else Body.lift (.ok (budget, c))) (fun result => Body.lift (.ok result))) q =
      .ok (out, rest)) :
    R src out.2 := by
  cases start with
  | inr res =>
    cases Result.ok_injective (body_lift_ok run).1
    exact selected
  | inl c =>
    dsimp only at selected run
    by_cases keep : core.option.Option.is_none budget.keep = true
    · replace run := (body_dite_pos keep).symm.trans run
      obtain ⟨maybe, _, _, run⟩ := body_bind_ok run
      cases maybe with
      | none =>
        cases Result.ok_injective (body_lift_ok run).1
        exact selected
      | some p =>
        rwa [bytes run]
    · replace run := (body_dite_neg keep).symm.trans run
      cases Result.ok_injective (body_lift_ok run).1
      exact selected

private theorem visitFrame {o : Option InputId} {C E : Type} {R : C → C → Prop}
    {src : C} {budget : parse.pages.Budget} {out : parse.pages.Budget × C}
    {borrow : Body pureSignature (PagesMut E C)}
    {pagesOf : C → Body pureSignature (Option (storage.page_cache.Pages E))}
    {withPage : PagesMut E C → storage.page_cache.Pages E → Body pureSignature
      (Sum C (parse.pages.Budget × C))}
    {withBytes : C → storage.page_cache.Pages E → Body pureSignature (parse.pages.Budget × C)}
    {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (refl : R src src)
    (frame : ∀ {loan tail}, evalRelease borrow q = .ok (loan, tail) → LoanFrame R src loan)
    (visit : ∀ {loan p q rest r}, (legal : AllReplies (LegalReply pureSessionProgram.closures o) q) →
      loan.1 = some p → LoanFrame R src loan →
      evalRelease (withPage loan p) q = .ok (r, rest) → R src (r.elim id Prod.snd))
    (bytes : ∀ {cache p q rest out}, evalRelease (withBytes cache p) q = .ok (out, rest) → out.2 = cache)
    (run : evalRelease (borrow.bind fun loan =>
      (Option.casesOn (motive := fun _ => Body pureSignature (Sum C (parse.pages.Budget × C)))
        loan.1 (Body.lift (.ok (.inl (loan.2 none)))) (withPage loan)).bind fun r =>
      Sum.casesOn r (fun c =>
        if _ : core.option.Option.is_none budget.keep = true then
          (pagesOf c).bind fun options =>
            Option.casesOn options (Body.lift (.ok (budget, c))) (withBytes c)
        else Body.lift (.ok (budget, c))) (fun res => Body.lift (.ok res))) q = .ok (out, rest)) :
    R src out.2 := by
  obtain ⟨loan, _, borrowed, run⟩ := body_bind_ok run
  have legal' := releaseSuffix legal borrowed
  have frame := frame borrowed
  obtain ⟨choice, _, chose, run⟩ := body_bind_ok run
  refine visitFinish ?_ bytes run
  cases hp : loan.1 with
  | none =>
    rw [hp] at chose
    cases Result.ok_injective (body_lift_ok chose).1
    simpa only [Sum.elim, id, ← hp, frame.1] using refl
  | some p =>
    rw [hp] at chose
    exact visit legal' hp frame chose

private def ArenaSamePages {E : Type} (src out : verified_arena.Arena E) : Prop :=
  BaseSamePages src.base out.base ∧ out = {src with base := out.base}

private theorem ArenaSamePages.refl {E : Type} (src : verified_arena.Arena E) : ArenaSamePages src src :=
  ⟨BaseSamePages.refl _, rfl⟩

private theorem ArenaSamePages.trans {E : Type} {x y z : verified_arena.Arena E}
    (xy : ArenaSamePages x y) (yz : ArenaSamePages y z) : ArenaSamePages x z :=
  ⟨xy.1.trans yz.1, by rw [yz.2, xy.2]⟩

private theorem visitLoanResult {E C : Type} {R : C → C → Prop} {src : C} {p : storage.page_cache.Pages E}
    {loan : PagesMut E C} (hp : loan.1 = some p) (frame : LoanFrame R src loan)
    (refl : R src src) :
    R src (loan.2 (some p)) :=
  (hp ▸ frame.1) ▸ refl

private theorem visitPageFrame {o : Option InputId} {C : Type} {R : C → C → Prop}
    {k : Leap.Host.Generated.PageRecordKind} {src : C} {budget : parse.pages.Budget}
    {loan : PagesMut k.Elem C} {page : storage.page_cache.Pages k.Elem}
    {q rest : Cursor pureSignature} {out : Sum C (parse.pages.Budget × C)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (refl : R src src) (hp : loan.1 = some page) (frame : LoanFrame R src loan)
    (run : evalRelease ((Body.read (σ := pureSignature) (PureSite.pagesIsShared k) page).bind fun (shared : Bool) =>
      if _ : shared = true then
        Body.lift (.ok (.inl (loan.2 (some page))))
      else (Body.read (σ := pureSignature) (PureSite.pagesBytes k) page).bind fun (bytes : Usize) =>
        Option.casesOn budget.keep
          (Body.lift (do
            let count ← lift (budget.reclaimable.wrapping_add bytes)
            Result.ok (Sum.inr ({ budget with reclaimable := count, keep := none }, loan.2 (some page)))))
          (fun keep =>
            (Body.lift (lift (UScalar.cast .U128 bytes))).bind fun i =>
            (Body.lift (lift (UScalar.cast .U128 keep))).bind fun i1 =>
            (Body.lift (lift (U128.wrapping_mul i i1))).bind fun i2 =>
            (Body.lift (lift (UScalar.cast .U128 budget.reclaimable))).bind fun i3 =>
            (Body.lift (i2 / i3)).bind fun i4 =>
            (Body.lift (lift (UScalar.cast .Usize i4))).bind fun i5 =>
            (Body.read (σ := pureSignature) (PureSite.pagesTrim k) (page, i5)).bind fun (trimmed : storage.page_cache.Pages k.Elem) =>
              Body.lift (.ok (.inr (budget, loan.2 (some trimmed)))))) q = .ok (out, rest)) :
    R src (out.elim id Prod.snd) := by
  obtain ⟨shared, _, readShared, run⟩ := body_bind_ok run
  change Bool at shared
  have legal := releaseSuffix legal readShared
  by_cases hShared : shared = true
  · replace run := (body_dite_pos hShared).symm.trans run
    cases Result.ok_injective (body_lift_ok run).1
    exact visitLoanResult hp frame refl
  · replace run := (body_dite_neg hShared).symm.trans run
    obtain ⟨_, _, readBytes, run⟩ := body_bind_ok run
    have legal := releaseSuffix legal readBytes
    cases keep : budget.keep with
    | none =>
      rw [keep] at run
      obtain ⟨_, _, returned⟩ := bind_eq_ok (body_lift_ok run).1
      cases Result.ok_injective returned
      exact visitLoanResult hp frame refl
    | some retain =>
      rw [keep] at run
      iterate 6 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨trimmed, _, trim, run⟩ := body_bind_ok run
      cases Result.ok_injective (body_lift_ok run).1
      exact frame.2 page trimmed hp (pagesTrimRule legal trim)

local macro "release_visit_bytes " h:ident : tactic =>
  `(tactic|
    (obtain ⟨_, _, _, $h:ident⟩ := body_bind_ok $h
     obtain ⟨_, _, returned⟩ := bind_eq_ok (body_lift_ok $h).1
     exact (congrArg Prod.snd (Result.ok_injective returned)).symm))

local macro "decompose_loan_arena " arc:ident " at " h:ident " with " legal:term : tactic =>
  `(tactic|
    (unfold $arc at $h:ident
     refine loanFrameArc (wrap := id) $legal (fun _ => rfl) ?_ $h
     intro back q rest answer hback legalTail tail
     have first := (body_lift_ok tail).1
     obtain ⟨⟨pg, put⟩, got, finish⟩ := bind_eq_ok first
     cases Result.ok_injective finish
     simp only [hback]
     exact loanFrameBase got))

local macro "release_arena_visit " visit:ident wrapper:ident arc:ident
    " at " run:ident " with " cache:term "," legal:term : tactic =>
  `(tactic|
    (unfold $visit at $run:ident
     refine visitFrame $legal (ArenaSamePages.refl $cache) ?_ ?_ ?_ $run
     · intro loan tail borrowed
       unfold $wrapper at borrowed
       refine loanFrameBind (rel := BaseSamePages) (rel' := ArenaSamePages)
         (wrap := fun base => { $cache with base := base }) ?_ (fun h => ⟨h, rfl⟩) borrowed
       intro result remain harc
       decompose_loan_arena $arc at harc with $legal
     · intro loan p q rest r hlegal hp frame h
       exact visitPageFrame hlegal (ArenaSamePages.refl $cache) hp frame h
     · intro cache p q rest out h
       release_visit_bytes h))

local macro "release_map_loan " mapBody:ident " at " run:ident
    " with " cache:term "," legal:term : tactic =>
  `(tactic|
    (unfold $mapBody at $run:ident
     cases hflat : ($cache).flat with
     | none =>
       rw [hflat] at $run:ident
       cases Result.ok_injective (body_lift_ok $run).1
       exact ⟨rfl, fun _ _ h _ => by cases h⟩
     | some flat =>
       rw [hflat] at $run:ident
       have hshape : { $cache with flat := some flat } = $cache := by rw [← hflat]
       rw [← hshape]
       refine loanFrameArc (wrap := fun f => { $cache with flat := some f })
         $legal (fun _ => rfl) ?_ $run
       intro back q rest answer hback legalTail tail
       obtain ⟨⟨pg, put⟩, got, finish⟩ := bind_eq_ok (body_lift_ok tail).1
       cases Result.ok_injective finish
       simp only [hback]
       rw [hshape]
       have unchanged : { $cache with flat := some {flat with entries := flat.entries} } = $cache := by
         cases flat
         exact hshape
       have mapFrame := loanFrameWrap (rel' := MapSamePages)
         (wrap := fun f => { $cache with flat := some {flat with entries := f} })
         (loanFrameBase got) (fun h => by rw [unchanged]; exact mapSamePages_replace hflat h)
       simpa only [unchanged] using mapFrame))

local macro "release_map_visit " visit:ident " at " run:ident
    " with " cache:term "," legal:term " via " proofSteps:tacticSeq : tactic =>
  `(tactic|
    (unfold $visit at $run:ident
     refine visitFrame $legal (MapSamePages.refl $cache) ?_ ?_ ?_ $run
     · $proofSteps
     · intro loan p q rest r hlegal hp frame h
       exact visitPageFrame hlegal (MapSamePages.refl $cache) hp frame h
     · intro cache p q rest out h
       release_visit_bytes h))

open Twin.Body.Kernel.parse.pages.Budget.visit
open Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut
open Twin.Body.Kernel.verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut
open Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut
open Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut

local macro "release_arena_lemma " declName:ident " for " elem:term
    " by " visit:ident wrapper:ident arc:ident : command =>
  `(private theorem $declName {o : Option InputId} {q rest : Cursor pureSignature}
      {cache out : verified_arena.Arena $elem} {budget after : parse.pages.Budget}
      (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
      (run : evalRelease ($visit budget cache) q = .ok ((after, out), rest)) :
      ArenaSamePages cache out := by
    release_arena_visit $visit $wrapper $arc at run with cache, legal)

release_arena_lemma trimPackedNodes for scope_backend.PackedNode by
  i4227463359.LeapRefinement.Host.Twin.Bodies.L000_8 i3134639538.LeapRefinement.Host.Twin.Bodies.L000_8 i4120713175.LeapRefinement.Host.Twin.Bodies.L000_8
release_arena_lemma trimPairs for (Array U32 2#usize) by
  i2163598328.LeapRefinement.Host.Twin.Bodies.L000_8 i734584529.LeapRefinement.Host.Twin.Bodies.L000_8 i1458559391.LeapRefinement.Host.Twin.Bodies.L000_8
release_arena_lemma trimLevelArgs for U32 by
  i1273455923.LeapRefinement.Host.Twin.Bodies.L000_8 i1585774436.LeapRefinement.Host.Twin.Bodies.L000_8 i1685856456.LeapRefinement.Host.Twin.Bodies.L000_8
release_arena_lemma trimWideMasks for U64 by
  i3390629112.LeapRefinement.Host.Twin.Bodies.L000_8 i4002152244.LeapRefinement.Host.Twin.Bodies.L000_8 i1788638063.LeapRefinement.Host.Twin.Bodies.L000_8
release_arena_lemma trimNats for (alloc.sync.Arc num_bigint.biguint.BigUint) by
  i2867786309.LeapRefinement.Host.Twin.Bodies.L000_8 i3656721854.LeapRefinement.Host.Twin.Bodies.L000_8 i1688405007.LeapRefinement.Host.Twin.Bodies.L000_8
release_arena_lemma trimStrs for (alloc.sync.Arc String) by
  i4170767556.LeapRefinement.Host.Twin.Bodies.L000_8 i3759648656.LeapRefinement.Host.Twin.Bodies.L000_8 i2189042690.LeapRefinement.Host.Twin.Bodies.L000_8
release_arena_lemma trimNames for (alloc.sync.Arc Str) by
  i2295365121.LeapRefinement.Host.Twin.Bodies.L000_1 i2066494994.LeapRefinement.Host.Twin.Bodies.L000_1 i1762170487.LeapRefinement.Host.Twin.Bodies.L000_1
release_arena_lemma trimNameKeys for env.NameKey by
  i2545694986.LeapRefinement.Host.Twin.Bodies.L000_1 i242107515.LeapRefinement.Host.Twin.Bodies.L000_1 i2267234824.LeapRefinement.Host.Twin.Bodies.L000_1
release_arena_lemma trimLevels for level_ast.Univ by
  i1226498283.LeapRefinement.Host.Twin.Bodies.L001_4 i3409193514.LeapRefinement.Host.Twin.Bodies.L001_4 i3310733411.LeapRefinement.Host.Twin.Bodies.L001_4

private structure ScopeSamePages (src out : scope_backend.Storage) : Prop where
  shape : out = { src with
    packed := out.packed
    extra := out.extra
    level_args := out.level_args
    wide_masks := out.wide_masks
    nats := out.nats
    strs := out.strs
    free_bounds := out.free_bounds }
  packed : ArenaSamePages src.packed out.packed
  extra : ArenaSamePages src.extra out.extra
  args : ArenaSamePages src.level_args out.level_args
  masks : ArenaSamePages src.wide_masks out.wide_masks
  nats : ArenaSamePages src.nats out.nats
  strs : ArenaSamePages src.strs out.strs
  bounds : ArenaSamePages src.free_bounds out.free_bounds

private theorem ScopeSamePages.trans {a b c : scope_backend.Storage} (ab : ScopeSamePages a b)
    (bc : ScopeSamePages b c) : ScopeSamePages a c :=
  ⟨by rw [bc.shape, ab.shape], ab.packed.trans bc.packed, ab.extra.trans bc.extra,
    ab.args.trans bc.args, ab.masks.trans bc.masks, ab.nats.trans bc.nats, ab.strs.trans bc.strs,
    ab.bounds.trans bc.bounds⟩

private theorem trimScope {o : Option InputId} {q rest : Cursor pureSignature}
    {s : scope_backend.Storage} {budget : parse.pages.Budget} {out} {after : parse.pages.Budget}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease (Twin.Body.Kernel.scope_backend.Storage.trim_pass s budget) q =
      .ok ((out, after), rest)) :
    ScopeSamePages s out := by
  unfold Twin.Body.Kernel.scope_backend.Storage.trim_pass at run
  obtain ⟨⟨_, packed⟩, _, step, run⟩ := body_bind_ok run
  have packedFrame : ArenaSamePages s.packed packed := trimPackedNodes legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, extra⟩, _, step, run⟩ := body_bind_ok run
  have extraFrame : ArenaSamePages s.extra extra := trimPairs legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, level_args⟩, _, step, run⟩ := body_bind_ok run
  have level_argsFrame : ArenaSamePages s.level_args level_args := trimLevelArgs legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, wide_masks⟩, _, step, run⟩ := body_bind_ok run
  have wide_masksFrame : ArenaSamePages s.wide_masks wide_masks := trimWideMasks legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, nats⟩, _, step, run⟩ := body_bind_ok run
  have natsFrame : ArenaSamePages s.nats nats := trimNats legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, strs⟩, _, step, run⟩ := body_bind_ok run
  have strsFrame : ArenaSamePages s.strs strs := trimStrs legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, free_bounds⟩, _, step, run⟩ := body_bind_ok run
  have free_boundsFrame : ArenaSamePages s.free_bounds free_bounds := trimPairs legal step
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, packedFrame, extraFrame, level_argsFrame, wide_masksFrame, natsFrame, strsFrame, free_boundsFrame⟩

private structure EnvSamePages (src out : env.Environment) : Prop where
  shape : out = { src with
    names := out.names
    name_keys := out.name_keys
    name_map := out.name_map
    name_intern := out.name_intern
    decls := out.decls }
  names : ArenaSamePages src.names out.names
  keys : ArenaSamePages src.name_keys out.name_keys
  display : MapSamePages src.name_map out.name_map
  intern : MapSamePages src.name_intern out.name_intern
  decls : MapSamePages src.decls out.decls

private theorem EnvSamePages.trans {a b c : env.Environment} (ab : EnvSamePages a b)
    (bc : EnvSamePages b c) : EnvSamePages a c :=
  ⟨by rw [bc.shape, ab.shape], ab.names.trans bc.names, ab.keys.trans bc.keys,
    ab.display.trans bc.display, ab.intern.trans bc.intern, ab.decls.trans bc.decls⟩

local macro "release_arc_map " arc:ident mapBody:ident " at " run:ident
    " with " cache:term "," legal:term : tactic =>
  `(tactic|
    (unfold $arc at $run:ident
     refine loanFrameArc (wrap := id) $legal (fun _ => rfl) ?_ $run
     intro back q rest answer hback legalTail tail
     change LoanFrame MapSamePages $cache answer
     rw [← hback $cache]
     refine loanFrameBind (rel := MapSamePages) (rel' := MapSamePages)
       (wrap := fun x => back (some x)) ?_ ?_ tail
     · intro result remain hmap
       release_map_loan $mapBody at hmap with $cache, legalTail
     · intro r hr
       simpa only [hback] using hr))

private theorem trimEnv {o : Option InputId} {q rest : Cursor pureSignature}
    {s : env.Environment} {budget : parse.pages.Budget} {out} {after : parse.pages.Budget}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease (Twin.Body.Kernel.env.Environment.trim_pass s budget) q =
      .ok ((out, after), rest)) :
    EnvSamePages s out := by
  unfold Twin.Body.Kernel.env.Environment.trim_pass at run
  obtain ⟨⟨_, names⟩, _, step, run⟩ := body_bind_ok run
  have namesFrame : ArenaSamePages s.names names := trimNames legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, keys⟩, _, step, run⟩ := body_bind_ok run
  have keysFrame : ArenaSamePages s.name_keys keys := trimNameKeys legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, display⟩, _, step, run⟩ := body_bind_ok run
  have displayFrame : MapSamePages s.name_map display := by
    release_map_visit i3755350970.LeapRefinement.Host.Twin.Bodies.L000_1 at step with s.name_map, legal via
      intro p tail hmut
      release_arc_map i603743869.LeapRefinement.Host.Twin.Bodies.L000_1
        i2354800799.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut with s.name_map, legal
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, intern⟩, _, step, run⟩ := body_bind_ok run
  have internFrame : MapSamePages s.name_intern intern := by
    release_map_visit i3393209163.LeapRefinement.Host.Twin.Bodies.L000_1 at step with s.name_intern, legal via
      intro p tail hmut
      release_map_loan i3559808082.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut with s.name_intern, legal
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, decls⟩, _, step, run⟩ := body_bind_ok run
  have declsFrame : MapSamePages s.decls decls := by
    release_map_visit i2972715038.LeapRefinement.Host.Twin.Bodies.L000_1 at step with s.decls, legal via
      intro p tail hmut
      release_arc_map i238749431.LeapRefinement.Host.Twin.Bodies.L000_1
        i3055102063.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut with s.decls, legal
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, namesFrame, keysFrame, displayFrame, internFrame, declsFrame⟩

private structure InputSamePages (src out : parse.Input) : Prop where
  shape : out = {src with t := out.t, env := out.env}
  terms : out.t = {src.t with scope := out.t.scope, u := out.t.u}
  levelsShape : out.t.u.map = {src.t.u.map with base := out.t.u.map.base}
  scope : ScopeSamePages src.t.scope out.t.scope
  levels : ArenaSamePages src.t.u.levels out.t.u.levels
  levelMap : MapSamePages src.t.u.map.base out.t.u.map.base
  env : EnvSamePages src.env out.env

private theorem InputSamePages.trans {a b c : parse.Input} (ab : InputSamePages a b)
    (bc : InputSamePages b c) : InputSamePages a c :=
  ⟨by rw [bc.shape, ab.shape], by rw [bc.terms, ab.terms],
    by rw [bc.levelsShape, ab.levelsShape], ab.scope.trans bc.scope, ab.levels.trans bc.levels,
    ab.levelMap.trans bc.levelMap, ab.env.trans bc.env⟩

private theorem trimInterner {o : Option InputId} {q rest : Cursor pureSignature}
    {cache : verified_interner.Interner level_ast.Univ U32}
    {budget : parse.pages.Budget} {out : parse.pages.Budget × verified_interner.Interner level_ast.Univ U32}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease (i2808477289.LeapRefinement.Host.Twin.Bodies.L001_4 budget cache) q =
      .ok (out, rest)) :
    MapSamePages cache.base out.2.base ∧ out.2 = {cache with base := out.2.base} := by
  unfold i2808477289.LeapRefinement.Host.Twin.Bodies.L001_4 at run
  let rel (a b : verified_interner.Interner level_ast.Univ U32) :=
    MapSamePages a.base b.base ∧ b = {a with base := b.base}
  have refl : rel cache cache := ⟨MapSamePages.refl _, rfl⟩
  refine visitFrame (R := rel) legal refl ?_ ?_ ?_ run
  · intro p tail hmut
    unfold i3170974163.LeapRefinement.Host.Twin.Bodies.L001_4 at hmut
    refine loanFrameBind (rel := MapSamePages) (rel' := rel)
      (wrap := fun x => {cache with base := x}) ?_ (fun h => ⟨h, rfl⟩) hmut
    intro result remain harc
    release_arc_map i1516972294.LeapRefinement.Host.Twin.Bodies.L001_4
      i3513541095.LeapRefinement.Host.Twin.Bodies.L001_4 at harc with cache.base, legal
  · intro loan p q rest r hlegal hp frame h
    exact visitPageFrame hlegal refl hp frame h
  · intro cache p q rest out h
    release_visit_bytes h

private theorem trimVisitInput {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {budget after : parse.pages.Budget} {out : parse.Input}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease (Twin.Body.Kernel.parse.pages.Budget.visit_input budget s) q =
      .ok ((after, out), rest)) :
    InputSamePages s out := by
  unfold Twin.Body.Kernel.parse.pages.Budget.visit_input at run
  obtain ⟨⟨scope, _⟩, _, step, run⟩ := body_bind_ok run
  have scopeFrame := trimScope legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, levels⟩, _, step, run⟩ := body_bind_ok run
  have levelsFrame : ArenaSamePages s.t.u.levels levels := trimLevels legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨_, _⟩, _, step, run⟩ := body_bind_ok run
  have ⟨mapFrame, mapShape⟩ := trimInterner legal step
  have legal := releaseSuffix legal step
  obtain ⟨⟨env, _⟩, _, step, run⟩ := body_bind_ok run
  have envFrame := trimEnv legal step
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, rfl, mapShape, scopeFrame, levelsFrame, mapFrame, envFrame⟩

private theorem trimInput {o : Option InputId} {q rest : Cursor pureSignature}
    {s out : parse.Input} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalRelease (Twin.Body.Kernel.parse.pages.trim_decoded_pages s) q = .ok (out, rest)) :
    InputSamePages s out := by
  unfold Twin.Body.Kernel.parse.pages.trim_decoded_pages at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  unfold Twin.Body.Kernel.parse.pages.trim at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨budget, first⟩, _, count, run⟩ := body_bind_ok run
  have firstFrame := trimVisitInput legal count
  have legal := releaseSuffix legal count
  obtain ⟨available, _, run⟩ := body_bind_lift_ok run
  by_cases trim : budget.reclaimable > available
  · replace run := (body_dite_pos trim).symm.trans run
    obtain ⟨⟨_, trimmed⟩, _, visit, run⟩ := body_bind_ok run
    have secondFrame := trimVisitInput legal visit
    cases Result.ok_injective (body_lift_ok run).1
    exact firstFrame.trans secondFrame
  · replace run := (body_dite_neg trim).symm.trans run
    cases Result.ok_injective (body_lift_ok run).1
    exact firstFrame

private theorem BaseSamePages.getWithTail {T : Type} {a b : storage.Base T}
    {R : storage.PageRecord T} {tail : Slice T} (same : BaseSamePages a b)
    (wf : FlatBaseOK R a) (i : Usize) :
    storage.Base.get_with_tail R b i tail = storage.Base.get_with_tail R a i tail := by
  obtain ⟨_, _, get⟩ := same.flatBaseOK wf
  have values := same.1
  have len := same.2.1
  have read := get i
  unfold storage.Base.get_with_tail
  simp only [Layered.Check.vec_slice_get, values, len, bind_ok]
  cases hvec : a.values.val[i.val]? with
  | none =>
    have flat := same.2.2
    cases ha : a.flat with
    | none =>
      cases hb : b.flat with
      | some _ => simp [ha, hb] at flat
      | none =>
        have sameBase : b = a := by cases a; cases b; simp_all
        subst b
        rfl
    | some x =>
      cases hb : b.flat with
      | none => simp [ha, hb] at flat
      | some y =>
        simp only [storage.Base.get, Layered.Check.vec_slice_get, values, hvec, bind_ok, ha, hb,
          core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at read
        rw [read]
  | some _ => rfl

private theorem ArenaSamePages.reads {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
    (same : ArenaSamePages a b) (wf : ArenaWF a) : ArenaReads a b := by
  have len : arenaLen b = arenaLen a := by
    unfold arenaLen
    rw [same.2]
    exact congrArg (·.val + a.tail.val.length) same.1.2.1
  have cell : arenaCell b = arenaCell a := by
    funext j
    apply arenaCell_congr
    intro i _
    unfold verified_arena.Arena.try_get
    have tail : b.tail = a.tail := by rw [same.2]
    simp only [lift, bind_ok, alloc.sync.Arc.deref, tail]
    exact same.1.getWithTail wf.base i
  refine ⟨fun _ => ⟨?_, ?_, (same.1.flatBaseOK wf.base).1, len.symm ▸ wf.bounded⟩, cell, len⟩
  · intro j hj
    rw [cell]
    exact wf.cells j (len ▸ hj)
  · intro j hj
    rw [cell]
    exact wf.past j (len ▸ hj)

private theorem ScopeSamePages.storeSame {src out : scope_backend.Storage}
    {levels : verified_arena.Arena level_ast.Univ}
    (pages : ScopeSamePages src out) (store : Layered.Terms.StoreOK levels src) :
    StoreSame src out := by
  let wf := store.terms.store
  let hp := pages.packed.reads wf.packed
  have same : TermStoreSame src out := {
    packed := hp
    extra := pages.extra.reads wf.extra
    level_args := pages.args.reads wf.level_args
    wide_masks := pages.masks.reads wf.wide_masks
    nats := pages.nats.reads wf.nats
    strs := pages.strs.reads wf.strs
    free_bounds := pages.bounds.reads wf.free_bounds
    freeTail := by rw [pages.shape]
    freeTailBase := fun _ => by rw [pages.shape]
    baseLen := by
      change out.base_len.val ≤ arenaLen out.packed
      have base : out.base_len = src.base_len := by rw [pages.shape]
      rw [base, hp.len]
      exact store.terms.freeBounds.baseLen
    baseBelowTail := fun h => by
      have tail : out.free_tail = src.free_tail := by rw [pages.shape]
      rw [tail] at h
      rw [pages.shape]
      exact store.terms.freeBounds.baseBelowTail h
  }
  have grow : TermArenasExtend src out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i x read
    · rwa [same.packed.cell]
    · rwa [same.extra.cell]
    · rwa [same.level_args.cell]
    · rwa [same.wide_masks.cell]
    · rwa [same.nats.cell]
    · rwa [same.strs.cell]
  exact ⟨same, by rw [pages.shape], by rw [pages.shape], by rw [pages.shape], by rw [pages.shape],
    by rw [pages.shape], store.hints.of_arenas_extend wf (same.wf wf) grow same.termLen.ge (by rw [pages.shape]) (by rw [pages.shape])⟩

private theorem envRows_trim {src out : env.Environment} {rows : U32 → Option env.Decl}
    (h : EnvRows src rows) (same : EnvSamePages src out)
    (decls : ∀ n, lookupDeclInMap out.decls n = lookupDeclInMap src.decls n) :
    EnvRows out rows := by
  have cache : out.checking_cache = src.checking_cache := by rw [same.shape]
  exact {
    map := fun n => (decls n).trans (h.map n)
    names := h.names
    dense := fun c d e => h.dense c d (cache ▸ e)
    metaAbsent := fun c m e => h.metaAbsent c m (cache ▸ e)
    metaClass := fun c m e => h.metaClass c m (cache ▸ e)
    metaNonrec := fun c m e => h.metaNonrec c m (cache ▸ e)
    metaPresent := fun c m e => h.metaPresent c m (cache ▸ e) }

private theorem resolve_trim {src out : env.Environment}
    (display : ∀ text, lookupStrU32 out.name_map text = lookupStrU32 src.name_map text)
    (ctx : synthetic.Context) (text : Str) :
    synthetic.resolve out ctx text = synthetic.resolve src ctx text := by
  unfold synthetic.resolve
  simp only [env.Environment.impl.name_map, alloc.sync.Arc.deref, bind_ok]
  have lookup := display text
  unfold lookupStrU32 at lookup
  rw [lookup]

private theorem envOK_trim {src out : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (h : EnvOK src.t src.env ctx rows)
    (rowsOut : EnvRows out.env rows) (names : ArenaReads src.env.names out.env.names)
    (nodes : termCell out.t.scope = termCell src.t.scope)
    (levels : arenaLen out.t.u.levels = arenaLen src.t.u.levels)
    (resolve : ∀ text, synthetic.resolve out.env ctx text = synthetic.resolve src.env ctx text)
    (declFlat : ∀ fm, out.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.entries)
    (nameFlat : ∀ fm, out.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.entries) :
    EnvOK out.t out.env ctx rows := by
  exact {
    table := rowsOut
    tyClosed := fun n d hrow => by unfold TermClosed; rw [nodes]; exact h.tyClosed n d hrow
    valueClosed := fun n d v hs hd hk => by
      unfold ValueClosed; rw [nodes]; exact h.valueClosed n d v hs hd hk
    rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr => by
      unfold TermClosed; rw [nodes]; exact h.rhsClosed n d np ni nm nmin rules k ind r hd hk hr
    resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
      rw [levels]; exact h.resLevel n d np ni ctors rec refl nst all res idx hd hk
    ctorFields := h.ctorFields
    reservedSafe := fun n d text hd hn ht => h.reservedSafe n d text hd (by rwa [names.cell] at hn) ht
    reservedNamed := fun text n ht hr => by rw [names.cell]; exact h.reservedNamed text n ht (by rwa [resolve] at hr)
    rowsNamed := fun n d hd => by rw [names.len]; exact h.rowsNamed n d hd
    namesWF := names.wf h.namesWF
    declsFlat := declFlat
    nameMapFlat := nameFlat
    quotKind := h.quotKind }

private theorem MapSamePages.flatDecls {s out : parse.Input} {img : flat.Image}
    (same : MapSamePages s.env.decls out.env.decls) (w : ExtendingBaseWitness s img) :
    ∃ fa, out.env.decls.flat = some fa ∧
      fa.entries.len.val = w.baseDir.countOf Leap.Image.DECLS ∧
      ∀ (bi : Usize) (hbi : bi.val < w.baseV.decls.size),
        ∃ k d, k.val = (w.baseV.decls[bi.val]'hbi).name ∧
          Leap.Image.declK (w.baseV.decls[bi.val]'hbi) = some d ∧
          Leap.Image.BaseUncached Leap.Image.DeclInst fa.entries bi (k, d) := by
  obtain ⟨fa, old, size, read⟩ := w.declsFlat
  have maps := same.2.2.2.2
  rw [old] at maps
  cases hnew : out.env.decls.flat with
  | none => simp [hnew] at maps
  | some fa' =>
    rw [hnew] at maps
    obtain ⟨_, entries⟩ := maps
    exact ⟨fa', rfl, by rw [entries.2.1]; exact size, fun i hi => by
      obtain ⟨key, decl, hk, hd, cell⟩ := read i hi
      exact ⟨key, decl, hk, hd, entries.baseUncached _ cell⟩⟩

private theorem InputSamePages.baseImage {s out : parse.Input} {img : Option (alloc.sync.Arc flat.Image)}
    (same : InputSamePages s out) (src : SingleBaseImage s img) :
    SingleBaseImage out img := by
  obtain ⟨p, e, a, w, nat, str, bound, l, nm, nk, lm, nd, ni, d, hi⟩ := src
  have hints : out.t.scope.hints = s.t.scope.hints := by rw [same.scope.shape]
  exact ⟨same.scope.packed.1.baseImage p, same.scope.extra.1.baseImage e,
    same.scope.args.1.baseImage a, same.scope.masks.1.baseImage w, same.scope.nats.1.baseImage nat,
    same.scope.strs.1.baseImage str, same.scope.bounds.1.baseImage bound, same.levels.1.baseImage l,
    same.env.names.1.baseImage nm, same.env.keys.1.baseImage nk, same.levelMap.mapImage lm,
    same.env.display.mapImage nd, same.env.intern.mapImage ni, same.env.decls.mapImage d,
    fun h hp => hi h (by rwa [hints] at hp)⟩

private theorem InputSamePages.termsPhys {s out : parse.Input}
    (frame : InputSamePages s out) (old : TermsPhysOK s.t) :
    TermsPhysOK out.t := by
  have same := frame.scope.storeSame old.store
  exact old.of_same same (frame.levels.reads old.levels.mem)
    (by rw [frame.terms]) (by rw [frame.terms]) (by rw [frame.terms])

private theorem InputSamePages.grow {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (packed : RepPacked s rows) :
    ArenasExtend s out ∧ ArenasExtend out s := by
  have old := packed.terms.phys
  have terms := (frame.scope.storeSame old.store).terms
  have names := packed.keys.keys.tables
  exact arenasExtendFromReads terms.packed terms.extra terms.level_args terms.wide_masks terms.nats terms.strs
    (frame.levels.reads old.levels.mem) (frame.env.names.reads names.1) (frame.env.keys.reads names.2.1)
    old.store.terms.store old.levels.mem names.1 names.2.1

private theorem InputSamePages.unleased {s out : parse.Input}
    (frame : InputSamePages s out) (src : Unleased s) : Unleased out := by
  obtain ⟨de, nm, an, ak, ap, ae, aa, aw, anats, astrs, ab, head, prev, lv, mp, undo⟩ := src
  exact ⟨by rw [frame.env.shape]; exact de, by rw [frame.env.shape]; exact nm,
    by rw [frame.env.names.2]; exact an, by rw [frame.env.keys.2]; exact ak,
    by rw [frame.scope.packed.2]; exact ap, by rw [frame.scope.extra.2]; exact ae,
    by rw [frame.scope.args.2]; exact aa, by rw [frame.scope.masks.2]; exact aw,
    by rw [frame.scope.nats.2]; exact anats, by rw [frame.scope.strs.2]; exact astrs,
    by rw [frame.scope.bounds.2]; exact ab, by rw [frame.scope.shape]; exact head,
    by rw [frame.scope.shape]; exact prev, by rw [frame.levels.2]; exact lv,
    by rw [frame.levelsShape]; exact mp, by rw [frame.env.shape]; exact undo⟩

private theorem InputSamePages.repPacked {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) : RepPacked out rows := by
  have old := p.terms.phys
  have terms := (frame.scope.storeSame old.store).terms
  have hs := frame.termsPhys old
  have hsStore := hs.store.terms.store
  have names := frame.env.names.reads p.keys.keys.tables.1
  have keys := frame.env.keys.reads p.keys.keys.tables.2.1
  have levels := frame.levels.reads old.levels.mem
  obtain ⟨levelMap, _, _, _⟩ := frame.levelMap.flatMapOK _ _ _ _ _ _ _ _ p.levelMapFlat
  obtain ⟨display, displayRead, _, _⟩ := frame.env.display.flatMapOK _ _ _ _ _ _ _ _ p.nameMapFlat
  obtain ⟨intern, internRead, _, _⟩ := frame.env.intern.flatMapOK _ _ _ _ _ _ _ _ p.nameInternFlat
  obtain ⟨decls, declRead, _, _⟩ := frame.env.decls.flatMapOK _ _ _ _ _ _ _ _ p.declsFlat
  have newNames := names.wf p.keys.keys.tables.1
  have newKeys := keys.wf p.keys.keys.tables.2.1
  have newKeysOK := thawedNameKeys p.keys names keys displayRead internRead
  refine {
    envRows := envRows_trim p.envRows frame.env declRead
    keys := newKeysOK
    terms := ⟨hs, fun i str h => p.terms.strsUtf8 i str (by rwa [terms.strs.cell] at h)⟩
    bounded := ⟨hsStore.packed.bounded, hsStore.extra.bounded, hsStore.level_args.bounded,
      hsStore.wide_masks.bounded, hsStore.nats.bounded, hsStore.strs.bounded, hsStore.free_bounds.bounded,
      hs.levels.mem.bounded, newNames.bounded, newKeys.bounded⟩
    termNames := ⟨fun i u read => by rw [names.len]; exact p.termNames.levels i u (by rwa [levels.cell] at read),
      fun i node read => by rw [names.len]; exact p.termNames.nodes i node (by rwa [terms.termCell] at read)⟩
    envNames := by rw [names.len]; exact p.envNames
    envHandles := by simpa only [EnvHandlesIn, DeclHandlesIn, terms.termLen, levels.len] using p.envHandles
    quotValid := p.quotValid
    unleased := frame.unleased p.unleased
    compactNone := by rw [frame.env.shape]; exact p.compactNone
    packedNodesBase := hsStore.packed.base
    extraBase := hsStore.extra.base
    levelArgsBase := hsStore.level_args.base
    wideMasksBase := hsStore.wide_masks.base
    natsBase := hsStore.nats.base
    strsBase := hsStore.strs.base
    freeBoundsBase := hsStore.free_bounds.base
    levelsBase := hs.levels.mem.base
    namesBase := newNames.base
    nameKeysBase := newKeys.base
    levelMapFlat := levelMap
    nameMapFlat := display
    nameInternFlat := intern
    declsFlat := decls
    baseCoherence := ?_
    ownerMapOK := by rw [frame.shape]; exact p.ownerMapOK
    hintsOK := ?_
    hintChains := ?_
    hintBasesUnpacked := by rw [frame.scope.shape]; exact p.hintBasesUnpacked
    depsTail := by rw [frame.shape]; exact p.depsTail
  }
  · obtain ⟨image, coherence, extending⟩ := p.baseCoherence
    refine ⟨image, frame.baseImage coherence, fun img eq => ?_⟩
    obtain ⟨witness⟩ := extending img eq
    exact extendingBaseOfThaw witness terms.packed terms.extra terms.level_args terms.wide_masks
      terms.nats terms.strs levels names keys terms.termCell (frame.env.decls.flatDecls witness)
  · have hints : out.t.scope.hints = s.t.scope.hints := by rw [frame.scope.shape]
    simpa only [HintIndexOK, hints, terms.termLen, names.len] using p.hintsOK
  · have h := hs.store.hints
    exact ⟨h.headsIn, h.prevDown, h.prevKeysIn, h.prevInj, h.headNotPrev, h.headsInj, h.headsListed⟩

private theorem trimDisplayRead {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) :
    ∀ text, lookupStrU32 out.env.name_map text = lookupStrU32 s.env.name_map text :=
  (frame.env.display.flatMapOK _ _ _ _ _ _ _ _ p.nameMapFlat).2.1

private theorem trimDeclRead {s out : parse.Input} {rows : U32 → Option env.Decl}
    (a : EnvRows s.env rows) (b : EnvRows out.env rows) (n : U32) :
    lookupDeclInMap out.env.decls n = lookupDeclInMap s.env.decls n :=
  (b.map n).trans (a.map n).symm

private theorem trimSpells {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (nm : Lean.Name) : Spelled s.env nm → Spelled out.env nm := by
  rintro ⟨i, d, visible, key, declared⟩
  have names := frame.env.keys.reads p.keys.keys.tables.2.1
  exact ⟨i, d, (trimDisplayRead frame p _).trans visible, names.cell.symm ▸ key,
    (trimDeclRead p.envRows p'.envRows _).trans declared⟩

private theorem trimDeclared {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : EnvRows s.env rows) (p' : EnvRows out.env rows)
    (n : U32) : Declared s n → Declared out n := by
  rintro ⟨d, read⟩
  obtain ⟨visible, get⟩ := get_dependency_fields read
  have visible' : out.views.visible n = .ok true := by rw [frame.shape]; exact visible
  have get' := (env_get_rows p' n d).2 ((env_get_rows p n d).1 get)
  refine ⟨d, ?_⟩
  unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
  rw [visible', bind_ok, ite_eq_left rfl, bind_ok]
  exact get'

private theorem trimEnvOK {s out : parse.Input} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (h : EnvOK s.t s.env ctx rows) : EnvOK out.t out.env ctx rows :=
  envOK_trim h p'.envRows (frame.env.names.reads p.keys.keys.tables.1)
    (frame.scope.storeSame p.terms.phys.store).terms.termCell
    (frame.levels.reads p.terms.phys.levels.mem).len
    (resolve_trim (trimDisplayRead frame p) ctx)
    (fun fm hf => (p'.declsFlat.flatOK fm hf).1)
    (fun fm hf => (p'.nameMapFlat.flatOK fm hf).1)

private theorem trimRepViews {s out : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (grow : ArenasExtend s out) (h : RepViews s k rows) : RepViews out k rows := by
  have declsLen := (frame.env.decls.flatMapOK _ _ _ _ _ _ _ _ p.declsFlat).2.2.2
  exact h.tables_grow_of_reads grow (by rw [frame.shape]) (by rw [frame.shape]) (by rw [frame.shape])
    (trimDeclRead p.envRows p'.envRows) declsLen (fun q n h => (trimDisplayRead frame p q).trans h)
    p.envRows.names (frame.env.names.reads p.keys.keys.tables.1).len.ge
    (frame.levels.reads p.terms.phys.levels.mem).len.ge

private theorem trimHolder {s out : parse.Input} {rows : U32 → Option env.Decl} {key : nbe.Known}
    {vs : NativeVerdicts} (p : RepPacked s rows) (p' : RepPacked out rows)
    (grow : ArenasExtend s out) (h : HolderOK s.t s.env key vs) : HolderOK out.t out.env key vs :=
  h.grow grow.2.2.1 grow.2.2.2.1 (IndexExtends.of_extends grow.2.2.2.2.2)
    (IndexExtends.of_extends grow.2.2.2.2.1)
    (fun n d hd => ⟨d, (trimDeclRead p.envRows p'.envRows n).trans hd, RowKept.refl d⟩)

private theorem trimEntry {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (grow : ArenasExtend s out) (h : EntryPhys s) : EntryPhys out := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, by rw [frame.shape]; exact h.1.2.1, ?_⟩, by rw [frame.shape]; exact h.2⟩
  · rw [show out.names = s.names from by rw [frame.shape]]
    exact h.1.1.1.mono fun _ h => NameOK.mono grow.2.2.2.2.2 h
  · rw [show out.levels = s.levels from by rw [frame.shape]]
    exact h.1.1.2.1.mono fun _ ⟨u, h⟩ => ⟨u, grow.2.2.2.1 _ _ h⟩
  · rw [show out.exprs = s.exprs from by rw [frame.shape]]
    exact h.1.1.2.2.mono fun _ ⟨x, h, bound⟩ => ⟨x, h.mono grow.2.2.1.cells, bound⟩
  · exact DepClosed.grow h.1.2.2 grow.2.2.1 (trimDeclared frame p.envRows p'.envRows)
      (by rw [frame.shape]) (by rw [frame.shape]) (by rw [frame.shape])

private theorem trimLiterals {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (h : LiteralAdmission s) : LiteralAdmission out := by
  have cells := (frame.scope.storeSame p.terms.phys.store).terms.termCell
  refine ⟨fun flag nm hnm => trimSpells frame p p' nm (h.cached (by rwa [frame.shape] at flag) nm hnm), ?_⟩
  intro rootNode nm marked literalRead
  have same : DepMarked out rootNode ↔ DepMarked s rootNode := by unfold DepMarked; rw [frame.shape]
  exact trimSpells frame p p' nm (h.memo rootNode nm (same.mp marked) (cells ▸ literalRead))

private theorem trimSpelling {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows) (text : Str) :
    parse.views.Input.spelling out text = parse.views.Input.spelling s text := by
  have views : out.views = s.views := by rw [frame.shape]
  have read := trimDisplayRead frame p text
  have decls := trimDeclRead p.envRows p'.envRows
  unfold lookupStrU32 at read
  unfold lookupDeclInMap at decls
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
    env.Environment.impl.name_map env.Environment.impl.decls storage.Map.contains_key
  simp only [views, alloc.sync.Arc.deref, bind_ok, read, decls]

private theorem trimStringPackage {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (grow : ArenasExtend s out) (h : StringPackageOK s) : StringPackageOK out := by
  have flag : out.string_package = s.string_package := by rw [frame.shape]
  refine ⟨fun on nm hnm => ?_, fun e x hdep hcell => ?_⟩
  · obtain ⟨text, n, d, hst, hcell, hspell, hdecl, hu, hp, hden⟩ :=
      h.1 (flag ▸ on) nm hnm
    exact ⟨text, n, d, hst, (frame.env.names.reads p.keys.keys.tables.1).cell.symm ▸ hcell,
      (trimSpelling frame p p' text).trans hspell,
      (trimDeclRead p.envRows p'.envRows n).trans hdecl, hu, hp, hden.mono grow⟩
  · have old : DepMarked s e := by unfold DepMarked at hdep ⊢; rwa [frame.shape] at hdep
    exact flag.trans (h.2 e x old ((frame.scope.storeSame p.terms.phys.store).terms.termCell ▸ hcell))

private theorem trimNatVisible {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (grow : ArenasExtend s out) (h : NatLiteralVisibleOK s) : NatLiteralVisibleOK out :=
  h.of_transport grow.2.2.2.2.2
    (fun e hde => by unfold DepMarked at hde ⊢; rwa [frame.shape] at hde)
    (fun _ _ _ hcell => (frame.scope.storeSame p.terms.phys.store).terms.termCell ▸ hcell)
    (fun n d hd => ⟨d, (trimDeclRead p.envRows p'.envRows n).trans hd⟩)
    (fun _ _ _ hv => by rw [frame.shape]; exact hv)

private theorem trimClosed {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (h : DeclsClosed s.t s.env) : DeclsClosed out.t out.env :=
  declsClosed_of_agree h (frame.scope.storeSame p.terms.phys.store).terms.termCell
    (trimDeclRead p.envRows p'.envRows) (trimSpells frame p p')
    (fun n d hd hpartial => h.partialShape n d ((trimDeclRead p.envRows p'.envRows n).symm.trans hd) hpartial)

private def rebaseSavedEnv (live saved : env.Environment) : env.Environment :=
  { saved with
    decls := {saved.decls with flat := live.decls.flat}
    name_map := {saved.name_map with flat := live.name_map.flat}
    name_intern := {saved.name_intern with flat := live.name_intern.flat} }

private def rebaseSavedMark (live : env.Environment) (mark : SavedMark) : SavedMark :=
  { mark with
    inpC := {mark.inpC with env := rebaseSavedEnv live mark.inpC.env}
    e0 := rebaseSavedEnv live mark.e0 }

private theorem MapSamePages.rebaseFlat {K V : Type} {a b saved : storage.Map K V}
    (same : MapSamePages a b) (flat : saved.flat = a.flat) :
    MapSamePages saved {saved with flat := b.flat} :=
  ⟨rfl, rfl, rfl, rfl, by simpa only [flat] using same.2.2.2.2⟩

private theorem MapSamePages.snap {K V : Type} [DecidableEq K] {a b : storage.Map K V}
    (same : MapSamePages a b) : mapSnap b = mapSnap a := by
  unfold mapSnap overlay
  rw [same.1, same.2.1, same.2.2.1]

private theorem MapSamePages.journal {K V : Type} [DecidableEq K] {a b : storage.Map K V}
    {snaps : List (MapSnap K V)} (same : MapSamePages a b) (h : Journaled a snaps) : Journaled b snaps := by
  have overlays : overlay b = overlay a := congrArg Prod.fst same.snap
  unfold Journaled
  rw [same.2.2.2.1, overlays]
  exact h

private theorem rebaseSavedEnv_agrees {live a b : env.Environment}
    (ha : EnvAgrees a b) : EnvAgrees (rebaseSavedEnv live a) (rebaseSavedEnv live b) :=
  ⟨ha.1, rfl, ha.2.2.1, rfl, ha.2.2.2.2.1, rfl, ha.2.2.2.2.2.2⟩

private theorem rebaseSavedMark_at {live : env.Environment} {marks : List SavedMark}
    {i : Nat} {m : SavedMark} (hm : (marks.map (rebaseSavedMark live))[i]? = some m) :
    ∃ old, marks[i]? = some old ∧ m = rebaseSavedMark live old := by
  rw [List.getElem?_map] at hm
  cases h : marks[i]? with
  | none => simp [h] at hm
  | some old =>
    rw [h, Option.map_some] at hm
    exact ⟨old, rfl, (Option.some.inj hm).symm⟩

private theorem rebaseSavedMark_frame {s : parse.Input} {live : env.Environment} {g : RepGhost} {k : Model.KM} {ctr : Nat}
    (frame : EnvSamePages s.env live) (before : RepMarksM s k g ctr)
    {i : Nat} {m : SavedMark} (atMark : g.marks[i]? = some m) :
    InputSamePages m.inpC (rebaseSavedMark live m).inpC := by
  have h := before.mark i m atMark
  have atEnv : m.e0 ∈ g.marks.reverse.map (·.e0) :=
    List.mem_map.mpr ⟨m, List.mem_reverse.mpr (List.mem_of_getElem? atMark), rfl⟩
  have journal := before.journaled
  refine ⟨rfl, rfl, rfl, ?_, ArenaSamePages.refl _, MapSamePages.refl _, ?_⟩
  · exact ⟨rfl, ArenaSamePages.refl _, ArenaSamePages.refl _, ArenaSamePages.refl _,
      ArenaSamePages.refl _, ArenaSamePages.refl _, ArenaSamePages.refl _, ArenaSamePages.refl _⟩
  · exact ⟨rfl, ArenaSamePages.refl _, ArenaSamePages.refl _,
      frame.display.rebaseFlat (h.agrees.2.2.2.1.trans (journal.2.2.2.1 _ atEnv)),
      frame.intern.rebaseFlat (h.agrees.2.2.2.2.2.1.trans (journal.2.2.2.2.2.1 _ atEnv)),
      frame.decls.rebaseFlat (h.agrees.2.1.trans (journal.2.1 _ atEnv))⟩

private theorem trimSavedMark {live : env.Environment} {m : SavedMark} {depth : Nat}
    (frame : InputSamePages m.inpC (rebaseSavedMark live m).inpC)
    (h : MarkOKM depth m) : MarkOKM depth (rebaseSavedMark live m) := by
  let new := frame.repPacked h.packed
  have grow := (frame.grow h.packed).1
  exact {
    packed := new
    live := trimEnvOK frame h.packed new h.live
    entry := trimEntry frame h.packed new grow h.entry
    literals := trimLiterals frame h.packed new h.literals
    stringPackageSafe := trimStringPackage frame h.packed new grow h.stringPackageSafe
    natLitVisible := trimNatVisible frame h.packed new grow h.natLitVisible
    idle := h.idle
    declsClosed := trimClosed frame h.packed new h.declsClosed
    baseHolder := trimHolder h.packed new grow h.baseHolder
    owner := h.owner
    terms := h.terms
    names := h.names
    memoLen := h.memoLen
    count := h.count
    stringFlag := h.stringFlag
    agrees := rebaseSavedEnv_agrees h.agrees
    viewsMark := h.viewsMark }

private theorem rebaseSavedMarksModel {live : env.Environment} {g : RepGhost} {k : Model.KM}
    (h : RepMarksModelM k g) :
    RepMarksModelM k {g with marks := g.marks.map (rebaseSavedMark live)} := by
  have len : (g.marks.map (rebaseSavedMark live)).length = k.marks.length :=
    (List.length_map _).trans h.lenEq
  refine ⟨len, h.markBounds, h.markDesc, h.markArtBounds, h.markArtDesc, ?_, ?_⟩
  · intro i hi
    have oldLt : i < g.marks.length := by simpa only [List.length_map] using hi
    simpa only [List.getElem_map, rebaseSavedMark] using
      (h.markIdentity i oldLt).of_arenasExtend
        (s := (rebaseSavedMark live (g.marks[i]'oldLt)).inpC) (ArenasExtend.refl (g.marks[i]'oldLt).inpC)
  · intro i hi
    have oldLt : i < g.marks.length := by simpa only [List.length_map] using hi
    exact h.markChecked i oldLt

private theorem rebaseEnvJournaled {s out : env.Environment} {marks : List SavedMark}
    (same : EnvSamePages s out) (src : EnvJournaled s (marks.reverse.map (·.e0)))
    (nameValues : arenaVals out.names = arenaVals s.names)
    (keyValues : arenaVals out.name_keys = arenaVals s.name_keys) :
    EnvJournaled out ((marks.map (rebaseSavedMark out)).reverse.map (·.e0)) := by
  rw [← List.map_reverse, List.map_map]
  set es := marks.reverse.map (·.e0)
  have mapped : (marks.reverse.map ((·.e0) ∘ rebaseSavedMark out)) = es.map (rebaseSavedEnv out) := by
    rw [List.map_map]; rfl
  rw [mapped]
  obtain ⟨d, _, n, _, i, _, names⟩ := src
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.map_map, Function.comp_def, rebaseSavedEnv, mapSnap, overlay] using same.decls.journal d
  · intro e he
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp he
    rfl
  · simpa only [List.map_map, Function.comp_def, rebaseSavedEnv, mapSnap, overlay] using same.display.journal n
  · intro e he
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp he
    rfl
  · simpa only [List.map_map, Function.comp_def, rebaseSavedEnv, mapSnap, overlay] using same.intern.journal i
  · intro e he
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp he
    rfl
  · have replaced := pairwise_snoc_replace names nameValues keyValues
    have self : rebaseSavedEnv out out = out := rfl
    have mappedPair : ((es ++ [out]).map (rebaseSavedEnv out)).Pairwise NamesPrefix :=
      List.pairwise_map.2 replaced
    simpa only [List.map_append, List.map_singleton, self] using mappedPair

private theorem BaseSamePages.imageBack {T : Type} {a b : storage.Base T}
    {image : Option (alloc.sync.Arc flat.Image)} (same : BaseSamePages a b)
    (h : ∀ f, b.flat = some f → ∀ p, f.pages = some p → image = some p.cache.image) :
    ∀ f, a.flat = some f → ∀ p, f.pages = some p → image = some p.cache.image := by
  intro f hf p hp
  have flat := same.2.2
  rw [hf] at flat
  cases hb : b.flat with
  | none => simp [hb] at flat
  | some g =>
    rw [hb] at flat
    have pages := flat.2.2.2.2
    rw [hp] at pages
    cases hg : g.pages with
    | none => simp [hg] at pages
    | some q =>
      rw [hg] at pages
      exact (h g hb q hg).trans (congrArg some pages.1)

private theorem MapSamePages.imageBack {K V : Type} {a b : storage.Map K V}
    {image : Option (alloc.sync.Arc flat.Image)} (same : MapSamePages a b)
    (h : ∀ f, b.flat = some f → ∀ fl, f.entries.flat = some fl →
      ∀ p, fl.pages = some p → image = some p.cache.image) :
    ∀ f, a.flat = some f → ∀ fl, f.entries.flat = some fl →
      ∀ p, fl.pages = some p → image = some p.cache.image := by
  intro f hf
  have base := same.2.2.2.2
  rw [hf] at base
  cases hb : b.flat with
  | none => simp [hb] at base
  | some g =>
    rw [hb] at base
    exact base.2.imageBack (h g hb)

private theorem rebaseMarkImageBack {live : env.Environment} {m : SavedMark}
    {img : Option (alloc.sync.Arc flat.Image)}
    (frame : InputSamePages m.inpC (rebaseSavedMark live m).inpC)
    (new : SingleBaseImage (rebaseSavedMark live m).inpC img) : SingleBaseImage m.inpC img := by
  obtain ⟨p, e, a, w, nat, str, bound, l, nm, nk, lm, nd, ni, d, hi⟩ := new
  exact ⟨p, e, a, w, nat, str, bound, l, nm, nk, lm, frame.env.display.imageBack nd,
    frame.env.intern.imageBack ni, frame.env.decls.imageBack d, hi⟩

private theorem trimRepMarks {s out : parse.Input} {g : RepGhost} {k : Model.KM} {ctr : Nat}
    (frame : InputSamePages s out) (packed : RepPacked s g.rows)
    (marks : RepMarksM s k g ctr) :
    RepMarksM out k {g with marks := g.marks.map (rebaseSavedMark out.env)} ctr := by
  let adapt := rebaseSavedMark out.env
  have views : out.views = s.views := by rw [frame.shape]
  have scopeBase : out.t.scope.base_len = s.t.scope.base_len := by rw [frame.scope.shape]
  have scopeHints : out.t.scope.hints.packed = s.t.scope.hints.packed := by rw [frame.scope.shape]
  have nameVals := (frame.env.names.reads packed.keys.keys.tables.1).vals packed.keys.keys.tables.1
  have keyVals := (frame.env.keys.reads packed.keys.keys.tables.2.1).vals packed.keys.keys.tables.2.1
  have viewJournal {K V : Type} [DecidableEq K] (f : parse.views.ModuleViews → storage.Map K V)
      (h : ViewMapJournaled f s.views g.marks) : ViewMapJournaled f out.views (g.marks.map adapt) := by
    refine ⟨?_, ?_⟩
    · simpa only [views, ← List.map_reverse, List.map_map, Function.comp_def, adapt, rebaseSavedMark] using h.1
    · intro m hm
      obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
      simpa only [views, adapt, rebaseSavedMark] using h.2 old hOld
  refine {
    mark := ?_
    readers := by rw [frame.shape, List.length_map]; exact marks.readers
    transaction := by
      rw [frame.shape, List.head?_map, Option.map_map]
      exact marks.transaction
    parents := ?_
    owners := ?_
    journaled := rebaseEnvJournaled frame.env marks.journaled nameVals keyVals
    modules := viewJournal _ marks.modules
    ordinals := viewJournal _ marks.ordinals
    artifacts := viewJournal _ marks.artifacts
    copies := viewJournal _ marks.copies
    copyOf := viewJournal _ marks.copyOf
    ownerUndo := ?_
    repeatedWF := by rw [views]; exact marks.repeatedWF
    parentsIdentitiesWF := by rw [views]; exact marks.parentsIdentitiesWF
    viewChain := by simpa only [views, ← List.map_reverse, List.map_map, Function.comp_def, rebaseSavedMark] using marks.viewChain
    chain := ?_
    nameChain := ?_
    depUndo := ?_
    outermost := ?_
    depUndoDesc := by simpa only [List.map_map, Function.comp_def, rebaseSavedMark] using marks.depUndoDesc
    outermostUndo := ?_
    constant := ?_
    natives := ?_
    savedBaseLen := ?_
    savedPackedHints := ?_
    savedBaseImage := ?_
    model := rebaseSavedMarksModel marks.model
    markViews := ?_
    rootView := ?_
  }
  · intro i m hm
    obtain ⟨old, hOld, rfl⟩ := rebaseSavedMark_at hm
    rw [List.length_map]
    exact trimSavedMark (rebaseSavedMark_frame frame.env marks hOld) (marks.mark i old hOld)
  · intro i m hm
    obtain ⟨old, hOld, rfl⟩ := rebaseSavedMark_at hm
    rw [List.getElem?_map, Option.map_map]
    exact marks.parents i old hOld
  · refine ⟨by simpa only [List.map_map, Function.comp_def, rebaseSavedMark] using marks.owners.1, ?_⟩
    intro m hm
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
    exact marks.owners.2 old hOld
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [views, ← List.map_reverse, List.map_map, Function.comp_def, rebaseSavedMark] using marks.ownerUndo.1
    · intro m hm
      obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
      rw [views]
      exact marks.ownerUndo.2.1 old hOld
    · intro h
      rw [views]
      exact marks.ownerUndo.2.2 (List.map_eq_nil_iff.mp h)
  · have old := marks.chain
    rw [← List.map_reverse, List.map_map]
    obtain ⟨prior, _, connect⟩ := List.pairwise_append.mp old
    refine List.pairwise_append.mpr ⟨prior, List.pairwise_singleton .., fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    have link := connect a ha s.t (List.mem_singleton_self _)
    exact link.trans (frame.grow packed).1.1
  · let es := g.marks.reverse.map (·.inpC.env)
    rw [← List.map_reverse, List.map_map]
    have mapped : g.marks.reverse.map ((·.inpC.env) ∘ adapt) = es.map (rebaseSavedEnv out.env) := by
      simp only [es, List.map_map, Function.comp_def, adapt, rebaseSavedMark]
    rw [mapped]
    have preserved : (es ++ [out.env]).Pairwise NamesPrefix :=
      pairwise_snoc_replace marks.nameChain nameVals keyVals
    have mappedPair : ((es ++ [out.env]).map (rebaseSavedEnv out.env)).Pairwise NamesPrefix :=
      List.pairwise_map.2 preserved
    have self : rebaseSavedEnv out.env out.env = out.env := rfl
    simpa only [List.map_append, List.map_singleton, self] using mappedPair
  · intro m hm
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
    unfold DepUndoAt
    rw [frame.shape]
    exact marks.depUndo old hOld
  · intro h
    rw [frame.shape]
    exact marks.outermost (List.map_eq_nil_iff.mp h)
  · intro m hm
    rw [List.getLast?_map] at hm
    cases h : g.marks.getLast? with
    | none => simp [h] at hm
    | some old =>
      rw [h, Option.map_some] at hm
      cases Option.some.inj hm
      exact marks.outermostUndo old h
  · intro m hm
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
    have verdicts : out.base_verdicts = s.base_verdicts := by rw [frame.shape]
    have root : out.root = s.root := by rw [frame.shape]
    have threads : out.threads = s.threads := by rw [frame.shape]
    rw [verdicts, root, threads]
    exact marks.constant old hOld
  · intro m hm
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
    rw [views]
    exact marks.natives old hOld
  · intro m hm
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
    rw [scopeBase]
    exact marks.savedBaseLen old hOld
  · intro m hm
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
    rw [scopeHints]
    exact marks.savedPackedHints old hOld
  · intro m hm img himg
    obtain ⟨i, atPos⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨old, hOld, rfl⟩ := rebaseSavedMark_at atPos
    exact frame.baseImage (marks.savedBaseImage old (List.mem_of_getElem? hOld) img
      (rebaseMarkImageBack (rebaseSavedMark_frame frame.env marks hOld) himg))
  · intro i m mk hm hmk
    obtain ⟨old, hOld, rfl⟩ := rebaseSavedMark_at hm
    obtain ⟨current, hv⟩ := marks.markViews i old mk hOld hmk
    have markFrame := rebaseSavedMark_frame frame.env marks hOld
    have packed := (marks.mark i old hOld).packed
    exact ⟨current, trimRepViews markFrame packed (markFrame.repPacked packed) (markFrame.grow packed).1 hv⟩
  · intro i m mk hm hmk hsome
    obtain ⟨old, hOld, rfl⟩ := rebaseSavedMark_at hm
    rw [frame.shape]
    exact marks.rootView i old mk hOld hmk hsome

private theorem trimNatOp {s out : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows) :
    (staticWorld out.t out.env ctx ctx.known).natOp =
      (staticWorld s.t s.env ctx ctx.known).natOp := by
  funext n
  let i := UScalar.cast .Usize n
  have names := p.keys.keys.tables.1
  have names' := p'.keys.keys.tables.1
  have read := arena_index_agree names names' ((frame.env.names.reads names).vals names) i
  let nameAt (ev : env.Environment) : Result Str := do
    let a ← env.Environment.impl.names ev
    let i ← lift (UScalar.cast .Usize n)
    let value ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
    .ok (alloc.sync.Arc.deref value)
  have same : nameAt out.env = nameAt s.env := by
    change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord out.env.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names i at read
    unfold nameAt env.Environment.impl.names
    simp only [lift, alloc.sync.Arc.deref, bind_ok]
    dsimp only [i] at read
    rw [read]
  classical
  exact congrArg (fun raw : Result Str =>
    if h : ∃ op text, raw = .ok text ∧ native.Op.of text = .ok (some op)
    then some h.choose else none) same

private theorem trimPoolEntry {s out : parse.Input} {rows : U32 → Option env.Decl} {st : nbe.Store}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (grow : ArenasExtend s out) (jobs : out.jobs.val = [])
    (h : StorePoolEntryOK s rows st) : StorePoolEntryOK out rows st := by
  have names := frame.env.names.reads p.keys.keys.tables.1
  have context : out.context = s.context := by rw [frame.shape]
  rcases h with ⟨gen, receipt, values⟩ | ⟨tag, gen, dead, stamp, receipt, handles, readers⟩
  · exact .inl ⟨gen, trimHolder p p' grow receipt, values⟩
  · refine .inr ⟨tag, gen, dead, by rw [frame.shape]; exact stamp, trimHolder p p' grow receipt,
      fun n hn => by rw [names.len]; exact handles n hn, ?_⟩
    intro reader ctx eligible generation
    cases eligible with
    | queued member => simp [jobs] at member
    | captured =>
      obtain ⟨tagCtx, r, ghost, rowsEq, known, env, inv, locals⟩ :=
        readers s.env s.context .captured (context ▸ generation)
      have rowsSame : r = rows := rowsEq rfl
      subst r
      have newEnv := trimEnvOK frame p p' env
      have world := staticWorld_extends_grow (kn := s.context.known) (tagCtx ▸ dead) env newEnv
        grow.2.2.1 grow.2.2.2.1 grow.2.2.2.2.1 grow.2.2.2.2.2 (fun _ _ h => h)
      have moved := inv.mono_world world (fun _ _ _ hop => by rwa [trimNatOp frame p p'] at hop)
      have newInv := StoreInv.env_congr_rows moved env newEnv
      refine ⟨tagCtx.trans context.symm, rows, ghost, fun _ => rfl, ?_, context.symm ▸ newEnv,
        context.symm ▸ newInv, locals⟩
      rw [context]
      intro i text member
      rw [resolve_trim (trimDisplayRead frame p) s.context]
      exact known i text member

private theorem trimFingerprint {s out : parse.Input} {rows : U32 → Option env.Decl}
    (frame : InputSamePages s out) (p : RepPacked s rows) (p' : RepPacked out rows)
    (grow : ArenasExtend s out) (h : FingerprintsValidFor s s.fingerprints) :
    FingerprintsValidFor out out.fingerprints := by
  have views : out.views = s.views := by rw [frame.shape]
  have fps : out.fingerprints = s.fingerprints := by rw [frame.shape]
  rw [fps]
  apply h.mono
  apply FingerprintsAgree.of_arenaExtends grow.2.2.1 grow.2.2.2.1 grow.2.2.2.2.2
  intro n id read
  have same := trimDeclRead p.envRows p'.envRows n
  unfold lookupDeclInMap at same
  have eq : parse.views.Input.declaration_identity out n = parse.views.Input.declaration_identity s n := by
    unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key
    simp only [views, alloc.sync.Arc.deref, bind_ok, same]
  exact eq.trans read

private theorem trimCaches {s out : parse.Input} {g g' : RepGhost}
    (frame : InputSamePages s out) (p : RepPacked s g.rows) (p' : RepPacked out g.rows)
    (grow : ArenasExtend s out) (jobs : out.jobs.val = [])
    (rows : g'.rows = g.rows) (h : RepCaches s g) : RepCaches out g' := by
  have stores : out.stores = s.stores := by rw [frame.shape]
  have ctx : out.context = s.context := by rw [frame.shape]
  have gens : out.generations = s.generations := by rw [frame.shape]
  obtain ⟨known, dead, gen, sp⟩ := h.cached
  refine {
    cached := ⟨?_, by rw [ctx]; exact dead, by rw [ctx, gens]; exact gen, ?_⟩
    packageHolder := by
      rw [show out.package_verdicts = s.package_verdicts from by rw [frame.shape]]
      exact trimHolder p p' grow h.packageHolder
    baseHolder := by
      rw [show out.base_verdicts = s.base_verdicts from by rw [frame.shape]]
      exact trimHolder p p' grow h.baseHolder
    pool := fun st mem => rows.symm ▸ trimPoolEntry frame p p' grow jobs (h.pool st (stores ▸ mem))
    poolPhys := ?_
    entry := trimEntry frame p p' grow h.entry
    literals := trimLiterals frame p p' h.literals
    stringPackageSafe := trimStringPackage frame p p' grow h.stringPackageSafe
    natLitVisible := trimNatVisible frame p p' grow h.natLitVisible
    declsClosed := trimClosed frame p p' h.declsClosed
    fingerprints := trimFingerprint frame p p' grow h.fingerprints
    constant := ⟨by rw [frame.shape]; exact h.constant.1, by rw [frame.env.shape]; exact h.constant.2⟩
  }
  · rw [ctx]
    intro i text o slot val
    rw [resolve_trim (trimDisplayRead frame p) s.context]
    exact known i text o slot val
  · rw [ctx]
    intro text fixed o read
    rw [trimSpelling frame p p' text] at read
    rw [resolve_trim (trimDisplayRead frame p) s.context]
    exact sp text fixed o read
  · intro st mem
    exact storePhysOK_mono p.terms.phys.store.terms.store p'.terms.phys.store.terms.store
      p.keys.keys.tables.1 p'.keys.keys.tables.1 (h.poolPhys st (stores ▸ mem)) grow.1 grow.2.1

private theorem pool_release_phys {s released : parse.Input}
    (loop : parse.Input.release_checking_memory_loop s 0#usize = .ok released)
    (st : nbe.Store) (member : st ∈ released.stores.val) :
    StorePhysOK st released.t.scope released.env.names := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
  obtain ⟨old, _, run⟩ := (release_loop_pool loop).2 i _ (List.getElem?_eq_getElem hi)
  have frame := release_loop_frame s 0#usize released loop
  have shape : released = {s with stores := released.stores} := by rw [← frame]
  have ht := congrArg parse.Input.t shape
  have he := congrArg parse.Input.env shape
  change released.t = s.t at ht
  change released.env = s.env at he
  rw [ht, he]
  exact storePhysOK_release_values run

private theorem trimJobs {s out : parse.Input} {k : Model.K} {g g' : RepGhost}
    (h : RepJobs s k g) (jobs : out.jobs.val = []) (same : out.jobs = s.jobs) :
    RepJobs out k g' := by
  refine RepJobs.of_empty jobs ⟨?_, ?_⟩
  · rw [same]
    exact h.model.lenEq
  · intro j hj
    rw [jobs] at hj
    exact (Nat.not_lt_zero _ hj).elim

private theorem repM_release_loop {s released : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (rep : RepM s k g ctr) (jobs : s.jobs.val = [])
    (loop : parse.Input.release_checking_memory_loop s 0#usize = .ok released) :
    RepM released k g ctr ∧
      ArenasExtend s released ∧ ArenasExtend released s ∧ released.jobs.val = [] := by
  have pf := release_loop_frame s 0#usize released loop
  have shape : released = {s with stores := released.stores} := by rw [← pf]
  let out : parse.Input := {s with stores := released.stores}
  have arenas : ArenasExtend s out := ArenasExtend.refl s
  have caches : RepCaches out g := by
    refine { rep.caches with
      pool := ?_
      poolPhys := ?_
      literals := ⟨rep.caches.literals.cached, rep.caches.literals.memo⟩
      fingerprints := ?_ }
    · intro st mem
      have valid := (release_loop_pool loop).entries rep.caches.pool st mem
      rcases valid with ⟨gen, receipt, values⟩ | ⟨tag, gen, dead, stamp, receipt, handles, readers⟩
      · exact .inl ⟨gen, receipt, values⟩
      · refine .inr ⟨tag, gen, dead, stamp, receipt, handles, ?_⟩
        intro reader ctx eligible generation
        have before : PoolEligible s reader ctx := by
          cases eligible with
          | captured => exact .captured
          | queued hj => exact .queued hj
        exact readers reader ctx before generation
    · intro st mem
      have h := pool_release_phys loop st mem
      have ht := congrArg parse.Input.t shape
      have he := congrArg parse.Input.env shape
      exact ht ▸ he ▸ h
    · apply rep.caches.fingerprints.mono
      exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
        fun n d h => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact h⟩
  have packed : RepPacked out g.rows := by
    refine { rep.packed with bounded := {rep.packed.bounded with}, baseCoherence := ?_ }
    obtain ⟨image, coherence, extending⟩ := rep.packed.baseCoherence
    refine ⟨image, coherence, fun img eq => ?_⟩
    obtain ⟨witness⟩ := extending img eq
    exact ⟨{witness with}⟩
  have views : RepViews out k g.rows :=
    rep.views.tables_grow arenas rfl rfl rfl rfl (fun _ _ h => h) rep.packed.envRows.names le_rfl le_rfl
  have new : RepM out k g ctr :=
    ⟨rep.notFailed, packed, rep.partialShape, rep.live, views, {rep.marks with}, caches,
      trimJobs rep.jobs jobs rfl, rep.identityOK.of_arenasExtend arenas, rep.prefixSafeRowRefs⟩
  exact shape.symm ▸ ⟨new, arenas, ArenasExtend.refl s, jobs⟩

private theorem trimRepM {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (frame : InputSamePages s out) (rep : RepM s k g ctr) (jobs : s.jobs.val = []) :
    RepM out k {g with marks := g.marks.map (rebaseSavedMark out.env)} ctr ∧
      ArenasExtend s out ∧ ArenasExtend out s := by
  have p := rep.packed
  have p' := frame.repPacked p
  obtain ⟨grow, back⟩ := frame.grow p
  have jobs' : out.jobs.val = [] := by rw [frame.shape]; exact jobs
  refine ⟨?_, grow, back⟩
  exact {
    notFailed := ⟨by rw [frame.shape]; exact rep.notFailed.1, rep.notFailed.2⟩
    packed := p'
    partialShape := fun n d h part => rep.partialShape n d ((trimDeclRead p.envRows p'.envRows n).symm.trans h) part
    live := trimEnvOK frame p p' rep.live
    views := trimRepViews frame p p' grow rep.views
    marks := trimRepMarks frame p rep.marks
    caches := trimCaches frame p p' grow jobs' rfl rep.caches
    jobs := trimJobs rep.jobs jobs' (by rw [frame.shape])
    identityOK := rep.identityOK.of_arenasExtend grow
    prefixSafeRowRefs := rep.prefixSafeRowRefs }

/-- A release preserves the module model, physical handle meaning, and the token and meaning of
each saved mark. The saved marks follow any cache replacement at the live input's flat maps. -/
theorem repM_release_checking_memoryP {o : Option InputId} {q : Cursor pureSignature}
    {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (rep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : bodyAt (Twin.Body.Kernel.parse.Input.release_checking_memory s) q = .ok (r, out)) :
    ∃ g' : RepGhost, (if k.failed then RepMFailed out k g' ctr else RepM out k g' ctr) ∧
      ArenasExtend s out ∧ ArenasExtend out s ∧ g'.marks.length = g.marks.length ∧
      ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
        ∃ old : SavedMark, g.marks[pos]? = some old ∧ m.cp = old.cp ∧ m.tokenId = old.tokenId ∧
          ArenasExtend m.inpC old.inpC ∧ ArenasExtend old.inpC m.inpC := by
  rcases release_checking_memory_runP legal run with rfl | ⟨released, _, _, healthy, jobs, loop, legal, trim⟩
  · exact ⟨g, rep, ArenasExtend.refl _, ArenasExtend.refl _, rfl,
      fun i m hm => ⟨m, hm, rfl, rfl, ArenasExtend.refl m.inpC, ArenasExtend.refl m.inpC⟩⟩
  cases failed : k.failed with
  | true =>
    simp only [failed, ↓reduceIte] at rep
    rw [rep.failed.1] at healthy
    cases healthy
  | false =>
    simp only [failed, Bool.false_eq_true, ↓reduceIte] at rep ⊢
    obtain ⟨releasedRep, grows, readsBack, jobs'⟩ := repM_release_loop rep jobs loop
    obtain ⟨outRep, grows', readsBack'⟩ := trimRepM (trimInput legal trim) releasedRep jobs'
    refine ⟨_, outRep, grows.trans grows', readsBack'.trans readsBack, List.length_map _, ?_⟩
    intro pos m hm
    obtain ⟨old, hOld, rfl⟩ := rebaseSavedMark_at hm
    exact ⟨old, hOld, rfl, rfl, ArenasExtend.refl old.inpC, ArenasExtend.refl old.inpC⟩

end Layered.Stateful
