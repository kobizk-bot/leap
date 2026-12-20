module

public import LeapRefinement.Host.Accessors

/-! Returning Twin runs for the page and declaration borrows whose arms have
different results or write-backs. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Host.Accessors Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

/-- A returning save opens an undo journal on an exclusive map, or holds the
current ledger label and saves the shared map for restoration. -/
theorem env.Environment.save_decls_branches {ev ev' : env.Environment} {saved : env.SavedDecls}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt (Twin.Body.Kernel.env.Environment.save_decls ev) q = ok (saved, ev')) :
    (∃ updated, storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash ev.decls = ok updated ∧
      saved = { map := none, label := ev.decls_ledger.label } ∧
      ev' = { ev with decls := updated, saved_decls_undo := ev.saved_decls_undo.wrapping_add 1#usize }) ∨
    (∃ label ledger, ev.decls_ledger.hold = ok (label, ledger) ∧
      saved = { map := some ev.decls, label } ∧ ev' = { ev with decls_ledger := ledger }) := by
  obtain ⟨rest, run⟩ := of_bodyAt run
  rw [Twin.Body.Kernel.env.Environment.save_decls.eq_body] at run
  obtain ⟨⟨borrowed, writeBack⟩, middle, read, tail⟩ := body_bind_ok run
  rcases arc_get_mut_reply .declMap legal read with ⟨borrow, write, _⟩ | ⟨borrow, write⟩
  · simp only at borrow write
    subst borrowed
    have result := (body_lift_ok tail).1
    obtain ⟨updated, journal, result⟩ := bind_eq_ok result
    simp only [lift, bind_ok, write] at result
    obtain ⟨savedEq, envEq⟩ := Prod.mk.inj (Result.ok_injective result)
    exact .inl ⟨updated, journal, savedEq.symm, envEq.symm⟩
  · simp only at borrow write
    subst borrowed
    have result := (body_lift_ok tail).1
    obtain ⟨⟨label, ledger⟩, held, result⟩ := bind_eq_ok result
    simp only [Aeneas.Std.uncurry_apply_pair, write, alloc.sync.Arc.clone, lift, bind_ok] at result
    obtain ⟨savedEq, envEq⟩ := Prod.mk.inj (Result.ok_injective result)
    exact .inr ⟨label, ledger, held, savedEq.symm, envEq.symm⟩

abbrev PageOption (Record : Type) := Option (storage.page_cache.Pages Record)

private def borrowPagesStep {C Owner Record : Type}
    (select : C → storage.Base Record) (replace : C → storage.Base Record → C)
    (rebuild : C → Owner) (reply : Option C × (Option C → C)) :
    Result (PageOption Record × (PageOption Record → Owner)) :=
  let (borrowed, writeBack) := reply
  match borrowed with
  | none => ok (none, fun _ => rebuild (writeBack none))
  | some value => do
    let (page, back) ← storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut (select value)
    ok (page, fun replacement => rebuild (writeBack (some (replace value (back replacement)))))

/-- A shared borrow returns no page and preserves the owner. An exclusive
borrow exposes the base page and writes back its replacement through the
owner. -/
def BasePagesBorrow {C Owner Record : Type} (value : C)
    (select : C → storage.Base Record) (replace : C → storage.Base Record → C)
    (rebuild : C → Owner) (page : PageOption Record) (back : PageOption Record → Owner) : Prop :=
  (page = none ∧ ∀ replacement, back replacement = rebuild value) ∨
  ∃ baseBack, storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut (select value) = ok (page, baseBack) ∧
    ∀ replacement, back replacement = rebuild (replace value (baseBack replacement))

private theorem basePagesBorrow_of_run {Record Owner : Type} (kind : PureArcKind) {value : kind.Val}
    (select : kind.Val → storage.Base Record) (replace : kind.Val → storage.Base Record → kind.Val)
    (rebuild : kind.Val → Owner) {page : PageOption Record} {back : PageOption Record → Owner}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt ((Body.read (σ := pureSignature) (PureSite.arcGetMut kind) value).bind
      fun reply => Body.lift (borrowPagesStep select replace rebuild reply)) q = ok (page, back)) :
    BasePagesBorrow value select replace rebuild page back := by
  obtain ⟨rest, run⟩ := of_bodyAt run
  obtain ⟨⟨borrowed, writeBack⟩, middle, read, tail⟩ := body_bind_ok run
  rcases arc_get_mut_reply kind legal read with ⟨borrow, write, _⟩ | ⟨borrow, write⟩
  · simp only at borrow write
    subst borrowed
    have result := (body_lift_ok tail).1
    simp only [borrowPagesStep, write] at result
    obtain ⟨⟨page', baseBack⟩, pages, result⟩ := bind_eq_ok result
    simp only [Aeneas.Std.uncurry_apply_pair] at result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact .inr ⟨baseBack, pages, fun _ => rfl⟩
  · simp only at borrow write
    subst borrowed
    have result := (body_lift_ok tail).1
    simp only [borrowPagesStep, write] at result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact .inl ⟨rfl, fun _ => rfl⟩

/-- A map with no flat backing has no pages. With a flat backing, the result
and write-back follow the borrow of its entries. -/
def MapPagesBorrow {K V : Type} (self : storage.Map K V) (page : PageOption (K × V))
    (back : PageOption (K × V) → storage.Map K V) : Prop :=
  (self.flat = none ∧ page = none ∧ ∀ replacement, back replacement = self) ∨
  ∃ flat, self.flat = some flat ∧
    BasePagesBorrow flat (·.entries) (fun flat entries => { flat with entries })
      (fun updated => { self with flat := some updated }) page back

local macro "finish_map_page_borrow " kind:term:max self:ident legal:ident run:ident : tactic => `(tactic|
  cases shape : ($self).flat with
  | none =>
    have branchRun := $run
    rw [shape] at branchRun
    obtain ⟨_, liftRun⟩ := of_bodyAt branchRun
    obtain ⟨pageEq, backEq⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok liftRun).1)
    exact .inl ⟨shape, pageEq.symm, congrFun backEq.symm⟩
  | some flat =>
    have branchRun := $run
    rw [shape] at branchRun
    obtain ⟨_, boundRun⟩ := of_bodyAt branchRun
    obtain ⟨⟨borrowed, writeBack⟩, middle, read, tail⟩ := body_bind_ok boundRun
    refine .inr ⟨flat, shape, ?_⟩
    rcases arc_get_mut_reply $kind $legal read with ⟨borrow, write, _⟩ | ⟨borrow, write⟩
    · simp only at borrow write
      subst borrowed
      have result := (body_lift_ok tail).1
      obtain ⟨⟨page', baseBack⟩, pages, result⟩ := bind_eq_ok result
      simp only [Aeneas.Std.uncurry_apply_pair, write] at result
      obtain ⟨pageEq, backEq⟩ := Prod.mk.inj (Result.ok_injective result)
      rw [← pageEq, ← backEq]
      exact .inr ⟨baseBack, pages, fun _ => rfl⟩
    · simp only at borrow write
      subst borrowed
      have result := (body_lift_ok tail).1
      obtain ⟨pageEq, backEq⟩ := Prod.mk.inj (Result.ok_injective result)
      have preserved : writeBack none = flat := write
      rw [preserved] at backEq
      exact .inl ⟨pageEq.symm, congrFun backEq.symm⟩)

private def arcPagesBody {Record : Type} (kind : PureArcKind) (value : kind.Val)
    (inner : kind.Val → Body pureSignature (PageOption Record × (PageOption Record → kind.Val))) :
    Body pureSignature (PageOption Record × (PageOption Record → kind.Val)) :=
  (Body.read (σ := pureSignature) (PureSite.arcGetMut kind) value).bind fun reply =>
    reply.1.casesOn (Body.lift (ok (none, fun _ => reply.2 none))) fun c =>
      (inner c).bind fun (page, back) =>
        Body.lift (ok (page, fun replacement => reply.2 (some (back replacement))))

/-- An exclusive outer borrow runs the inner page operation on the borrowed
value and uses its write-back. A shared outer borrow preserves the value. -/
def ArcPagesBorrow {C Record : Type}
    (inner : Body pureSignature (PageOption Record × (PageOption Record → C))) (value : C)
    (own : Option InputId) (page : PageOption Record) (back : PageOption Record → C) : Prop :=
  (page = none ∧ ∀ replacement, back replacement = value) ∨
  ∃ mid innerBack, AllReplies (LegalReply pureClosures own) mid ∧
    bodyAt inner mid = ok (page, innerBack) ∧ ∀ replacement, back replacement = innerBack replacement

private theorem arcPagesBorrow_of_run {Record : Type} (kind : PureArcKind) {value : kind.Val}
    (inner : kind.Val → Body pureSignature (PageOption Record × (PageOption Record → kind.Val)))
    {page : PageOption Record} {back : PageOption Record → kind.Val}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt (arcPagesBody kind value inner) q = ok (page, back)) :
    ArcPagesBorrow (inner value) value own page back := by
  unfold arcPagesBody at run
  obtain ⟨rest, run⟩ := of_bodyAt run
  obtain ⟨⟨borrowed, writeBack⟩, middle, read, tail⟩ := body_bind_ok run
  rcases arc_get_mut_reply kind legal read with ⟨borrow, write, _⟩ | ⟨borrow, write⟩
  · simp only at borrow write
    subst borrowed
    obtain ⟨⟨page', innerBack⟩, _, innerRun, tail⟩ := body_bind_ok tail
    have result := (body_lift_ok tail).1
    simp only [write] at result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    obtain ⟨_, cursor⟩ := body_prefix _ _ read
    exact .inr ⟨middle, innerBack, allReplies_suffix (cursor ▸ legal), bodyAt_of innerRun, fun _ => rfl⟩
  · simp only at borrow write
    subst borrowed
    have result := (body_lift_ok tail).1
    simp only [write] at result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact .inl ⟨rfl, fun _ => rfl⟩


theorem storage.arc_pair_pages_mut_branches {value : alloc.sync.Arc (storage.Base (Array U32 2#usize))}
    {page : PageOption (Array U32 2#usize)}
    {back : PageOption (Array U32 2#usize) → alloc.sync.Arc (storage.Base (Array U32 2#usize))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1458559391.LeapRefinement.Host.Twin.Bodies.L000_8 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1458559391.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact basePagesBorrow_of_run .pairBase id (fun _ updated => updated) id legal run

theorem storage.arc_nats_pages_mut_branches {value : alloc.sync.Arc (storage.Base (alloc.sync.Arc num_bigint.biguint.BigUint))}
    {page : PageOption (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {back : PageOption (alloc.sync.Arc num_bigint.biguint.BigUint) → alloc.sync.Arc (storage.Base (alloc.sync.Arc num_bigint.biguint.BigUint))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1688405007.LeapRefinement.Host.Twin.Bodies.L000_8 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1688405007.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact basePagesBorrow_of_run .natsBase id (fun _ updated => updated) id legal run

theorem storage.arc_levelArgs_pages_mut_branches {value : alloc.sync.Arc (storage.Base (U32))}
    {page : PageOption (U32)}
    {back : PageOption (U32) → alloc.sync.Arc (storage.Base (U32))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1685856456.LeapRefinement.Host.Twin.Bodies.L000_8 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1685856456.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact basePagesBorrow_of_run .levelArgsBase id (fun _ updated => updated) id legal run

theorem storage.arc_wideMasks_pages_mut_branches {value : alloc.sync.Arc (storage.Base (U64))}
    {page : PageOption (U64)}
    {back : PageOption (U64) → alloc.sync.Arc (storage.Base (U64))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1788638063.LeapRefinement.Host.Twin.Bodies.L000_8 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1788638063.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact basePagesBorrow_of_run .wideMasksBase id (fun _ updated => updated) id legal run

theorem storage.arc_strings_pages_mut_branches {value : alloc.sync.Arc (storage.Base (alloc.sync.Arc String))}
    {page : PageOption (alloc.sync.Arc String)}
    {back : PageOption (alloc.sync.Arc String) → alloc.sync.Arc (storage.Base (alloc.sync.Arc String))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i2189042690.LeapRefinement.Host.Twin.Bodies.L000_8 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i2189042690.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact basePagesBorrow_of_run .strsBase id (fun _ updated => updated) id legal run

theorem storage.arc_nameKeys_pages_mut_branches {value : alloc.sync.Arc (storage.Base (env.NameKey))}
    {page : PageOption (env.NameKey)}
    {back : PageOption (env.NameKey) → alloc.sync.Arc (storage.Base (env.NameKey))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i2267234824.LeapRefinement.Host.Twin.Bodies.L000_1 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i2267234824.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  exact basePagesBorrow_of_run .nameKeyBase id (fun _ updated => updated) id legal run

theorem storage.arc_packedNodes_pages_mut_branches {value : alloc.sync.Arc (storage.Base (scope_backend.PackedNode))}
    {page : PageOption (scope_backend.PackedNode)}
    {back : PageOption (scope_backend.PackedNode) → alloc.sync.Arc (storage.Base (scope_backend.PackedNode))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i4120713175.LeapRefinement.Host.Twin.Bodies.L000_8 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i4120713175.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact basePagesBorrow_of_run .packedBase id (fun _ updated => updated) id legal run

theorem storage.arc_levels_pages_mut_branches {value : alloc.sync.Arc (storage.Base (level_ast.Univ))}
    {page : PageOption (level_ast.Univ)}
    {back : PageOption (level_ast.Univ) → alloc.sync.Arc (storage.Base (level_ast.Univ))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i3310733411.LeapRefinement.Host.Twin.Bodies.L001_4 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i3310733411.LeapRefinement.Host.Twin.Bodies.L001_4.eq_body] at run
  exact basePagesBorrow_of_run .levelBase id (fun _ updated => updated) id legal run

theorem storage.arc_names_pages_mut_branches {value : alloc.sync.Arc (storage.Base (alloc.sync.Arc Str))}
    {page : PageOption (alloc.sync.Arc Str)}
    {back : PageOption (alloc.sync.Arc Str) → alloc.sync.Arc (storage.Base (alloc.sync.Arc Str))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1762170487.LeapRefinement.Host.Twin.Bodies.L000_1 value)
      q = ok (page, back)) :
    BasePagesBorrow value id (fun _ updated => updated) id page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1762170487.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  exact basePagesBorrow_of_run .nameBase id (fun _ updated => updated) id legal run

theorem storage.decl_map_pages_mut_branches {self : storage.Map (U32) (alloc.sync.Arc env.Decl)}
    {page : PageOption ((U32) × (alloc.sync.Arc env.Decl))} {back : PageOption ((U32) × (alloc.sync.Arc env.Decl)) → storage.Map (U32) (alloc.sync.Arc env.Decl)}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3055102063.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      q = ok (page, back)) :
    MapPagesBorrow self page back := by
  rw [Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3055102063.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  finish_map_page_borrow (.flatDecl) self legal run

theorem storage.arc_decl_map_pages_mut_branches {self : alloc.sync.Arc (storage.Map (U32) (alloc.sync.Arc env.Decl))}
    {page : PageOption ((U32) × (alloc.sync.Arc env.Decl))} {back : PageOption ((U32) × (alloc.sync.Arc env.Decl)) → alloc.sync.Arc (storage.Map (U32) (alloc.sync.Arc env.Decl))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i238749431.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      q = ok (page, back)) :
    ArcPagesBorrow
      (Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3055102063.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      self own page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i238749431.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  exact arcPagesBorrow_of_run .declMap Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3055102063.LeapRefinement.Host.Twin.Bodies.L000_1 legal run

theorem storage.name_map_pages_mut_branches {self : storage.Map (alloc.sync.Arc Str) (U32)}
    {page : PageOption ((alloc.sync.Arc Str) × (U32))} {back : PageOption ((alloc.sync.Arc Str) × (U32)) → storage.Map (alloc.sync.Arc Str) (U32)}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i2354800799.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      q = ok (page, back)) :
    MapPagesBorrow self page back := by
  rw [Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i2354800799.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  finish_map_page_borrow (.flatName) self legal run

theorem storage.arc_name_map_pages_mut_branches {self : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) (U32))}
    {page : PageOption ((alloc.sync.Arc Str) × (U32))} {back : PageOption ((alloc.sync.Arc Str) × (U32)) → alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) (U32))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i603743869.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      q = ok (page, back)) :
    ArcPagesBorrow
      (Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i2354800799.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      self own page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i603743869.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  exact arcPagesBorrow_of_run .nameMap Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i2354800799.LeapRefinement.Host.Twin.Bodies.L000_1 legal run

theorem storage.nameKey_map_pages_mut_branches {self : storage.Map (env.NameKey) (U32)}
    {page : PageOption ((env.NameKey) × (U32))} {back : PageOption ((env.NameKey) × (U32)) → storage.Map (env.NameKey) (U32)}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3559808082.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      q = ok (page, back)) :
    MapPagesBorrow self page back := by
  rw [Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3559808082.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  finish_map_page_borrow (.flatNameKey) self legal run

theorem storage.level_map_pages_mut_branches {self : storage.Map (level_ast.Univ) (U32)}
    {page : PageOption ((level_ast.Univ) × (U32))} {back : PageOption ((level_ast.Univ) × (U32)) → storage.Map (level_ast.Univ) (U32)}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3513541095.LeapRefinement.Host.Twin.Bodies.L001_4 self)
      q = ok (page, back)) :
    MapPagesBorrow self page back := by
  rw [Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3513541095.LeapRefinement.Host.Twin.Bodies.L001_4.eq_body] at run
  finish_map_page_borrow (.flatLevel) self legal run

theorem storage.arc_level_map_pages_mut_branches {self : alloc.sync.Arc (storage.Map (level_ast.Univ) (U32))}
    {page : PageOption ((level_ast.Univ) × (U32))} {back : PageOption ((level_ast.Univ) × (U32)) → alloc.sync.Arc (storage.Map (level_ast.Univ) (U32))}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1516972294.LeapRefinement.Host.Twin.Bodies.L001_4 self)
      q = ok (page, back)) :
    ArcPagesBorrow
      (Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3513541095.LeapRefinement.Host.Twin.Bodies.L001_4 self)
      self own page back := by
  rw [Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1516972294.LeapRefinement.Host.Twin.Bodies.L001_4.eq_body] at run
  exact arcPagesBorrow_of_run .levelInterner Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3513541095.LeapRefinement.Host.Twin.Bodies.L001_4 legal run

/-- A page operation on an arena or interner preserves the child's page
option and rebuilds the owner with exactly the child's write-back. -/
def OwnerPagesBorrow {Owner Child Record : Type}
    (inner : Body pureSignature (PageOption Record × (PageOption Record → Child)))
    (replace : Child → Owner) (q : Cursor pureSignature)
    (page : PageOption Record) (back : PageOption Record → Owner) : Prop :=
  ∃ childBack, bodyAt inner q = ok (page, childBack) ∧
    ∀ replacement, back replacement = replace (childBack replacement)

private theorem ownerPagesBorrow_of_run {Owner Child Record : Type}
    (inner : Body pureSignature (PageOption Record × (PageOption Record → Child)))
    (replace : Child → Owner) {q : Cursor pureSignature}
    {page : PageOption Record} {back : PageOption Record → Owner}
    (run : bodyAt (inner.bind (fun (o, writeBack) =>
      Body.lift (ok (o, fun replacement => replace (writeBack replacement))))) q = ok (page, back)) :
    OwnerPagesBorrow inner replace q page back := by
  obtain ⟨_, run⟩ := of_bodyAt run
  obtain ⟨⟨returned, writeBack⟩, _, innerRun, tail⟩ := body_bind_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok tail).1)
  exact ⟨writeBack, bodyAt_of innerRun, fun _ => rfl⟩


theorem storage.arena_pair_pages_mut_run {self : verified_arena.Arena (Array U32 2#usize)}
    {page : PageOption (Array U32 2#usize)} {back : PageOption (Array U32 2#usize) → verified_arena.Arena (Array U32 2#usize)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i734584529.LeapRefinement.Host.Twin.Bodies.L000_8 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1458559391.LeapRefinement.Host.Twin.Bodies.L000_8 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i734584529.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_nats_pages_mut_run {self : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {page : PageOption (alloc.sync.Arc num_bigint.biguint.BigUint)} {back : PageOption (alloc.sync.Arc num_bigint.biguint.BigUint) → verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3656721854.LeapRefinement.Host.Twin.Bodies.L000_8 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1688405007.LeapRefinement.Host.Twin.Bodies.L000_8 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3656721854.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_levelArgs_pages_mut_run {self : verified_arena.Arena (U32)}
    {page : PageOption (U32)} {back : PageOption (U32) → verified_arena.Arena (U32)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i1585774436.LeapRefinement.Host.Twin.Bodies.L000_8 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1685856456.LeapRefinement.Host.Twin.Bodies.L000_8 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i1585774436.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_wideMasks_pages_mut_run {self : verified_arena.Arena (U64)}
    {page : PageOption (U64)} {back : PageOption (U64) → verified_arena.Arena (U64)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i4002152244.LeapRefinement.Host.Twin.Bodies.L000_8 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1788638063.LeapRefinement.Host.Twin.Bodies.L000_8 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i4002152244.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_strings_pages_mut_run {self : verified_arena.Arena (alloc.sync.Arc String)}
    {page : PageOption (alloc.sync.Arc String)} {back : PageOption (alloc.sync.Arc String) → verified_arena.Arena (alloc.sync.Arc String)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3759648656.LeapRefinement.Host.Twin.Bodies.L000_8 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i2189042690.LeapRefinement.Host.Twin.Bodies.L000_8 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3759648656.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_nameKeys_pages_mut_run {self : verified_arena.Arena (env.NameKey)}
    {page : PageOption (env.NameKey)} {back : PageOption (env.NameKey) → verified_arena.Arena (env.NameKey)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i242107515.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i2267234824.LeapRefinement.Host.Twin.Bodies.L000_1 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i242107515.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_packedNodes_pages_mut_run {self : verified_arena.Arena (scope_backend.PackedNode)}
    {page : PageOption (scope_backend.PackedNode)} {back : PageOption (scope_backend.PackedNode) → verified_arena.Arena (scope_backend.PackedNode)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3134639538.LeapRefinement.Host.Twin.Bodies.L000_8 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i4120713175.LeapRefinement.Host.Twin.Bodies.L000_8 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3134639538.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_levels_pages_mut_run {self : verified_arena.Arena (level_ast.Univ)}
    {page : PageOption (level_ast.Univ)} {back : PageOption (level_ast.Univ) → verified_arena.Arena (level_ast.Univ)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3409193514.LeapRefinement.Host.Twin.Bodies.L001_4 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i3310733411.LeapRefinement.Host.Twin.Bodies.L001_4 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i3409193514.LeapRefinement.Host.Twin.Bodies.L001_4.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.arena_names_pages_mut_run {self : verified_arena.Arena (alloc.sync.Arc Str)}
    {page : PageOption (alloc.sync.Arc Str)} {back : PageOption (alloc.sync.Arc Str) → verified_arena.Arena (alloc.sync.Arc Str)}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i2066494994.LeapRefinement.Host.Twin.Bodies.L000_1 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1762170487.LeapRefinement.Host.Twin.Bodies.L000_1 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut.i2066494994.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run


theorem storage.level_interner_pages_mut_run {self : verified_interner.Interner level_ast.Univ U32}
    {page : PageOption (level_ast.Univ × U32)} {back : PageOption (level_ast.Univ × U32) → verified_interner.Interner level_ast.Univ U32}
    {q : Cursor pureSignature}
    (run : bodyAt
      (Twin.Body.Kernel.verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3170974163.LeapRefinement.Host.Twin.Bodies.L001_4 self)
      q = ok (page, back)) :
    OwnerPagesBorrow
      (Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut.i1516972294.LeapRefinement.Host.Twin.Bodies.L001_4 self.base)
      (fun updated => { self with base := updated }) q page back := by
  rw [Twin.Body.Kernel.verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut.i3170974163.LeapRefinement.Host.Twin.Bodies.L001_4.eq_body] at run
  exact ownerPagesBorrow_of_run _ (fun updated => { self with base := updated }) run

end Leap.Host.Transfer
