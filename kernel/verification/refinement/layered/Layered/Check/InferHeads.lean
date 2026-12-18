import Layered.Check.Replays
import Layered.Check.EnvOK
import Layered.Nbe.CTermNames

/-! Full inference certifies the declarations at the heads of the inferred term.

A full-inference derivation reads, at each constant head and projection owner of the inferred term, a
declaration of the world that is safe whenever the frame is. `Checker::infer(e, true)` (`check.rs:386-390`)
yields such a derivation in the checker's frame. Names found in a term are found in every application
built on it, which covers a checked term applied to locals. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

private def nodeNames (node : U32 → Option expr_ast.Node) (n : U32) : expr_ast.Node → Prop
  | .Const c _ => c = n
  | .Proj c _ r => c = n ∨ CTermNames node r n
  | .App f a => CTermNames node f n ∨ CTermNames node a n
  | .Lam d b | .Pi d b => CTermNames node d n ∨ CTermNames node b n
  | .Let t v b => CTermNames node t n ∨ CTermNames node v n ∨ CTermNames node b n
  | _ => False

private theorem names_of_node {node : U32 → Option expr_ast.Node} {e n : U32} {nd : expr_ast.Node}
    (read : node e = some nd) (occ : CTermNames node e n) : nodeNames node n nd := by
  cases occ with
  | const h => cases Option.some.inj (read.symm.trans h); rfl
  | projOwner h => cases Option.some.inj (read.symm.trans h); exact .inl rfl
  | projRecv h sub => cases Option.some.inj (read.symm.trans h); exact .inr sub
  | appL h sub | lamDom h sub | piDom h sub | letTy h sub =>
    cases Option.some.inj (read.symm.trans h)
    exact .inl sub
  | appR h sub | lamBody h sub | piBody h sub =>
    cases Option.some.inj (read.symm.trans h)
    exact .inr sub
  | letVal h sub => cases Option.some.inj (read.symm.trans h); exact .inr (.inl sub)
  | letBody h sub => cases Option.some.inj (read.symm.trans h); exact .inr (.inr sub)

private def InferFullRows (W : Layered.Nbe.World) (Δ : Ctx) : Form → Prop
  | .infer .full _ e _ => ∀ n, CTermNames W.node e n →
      ∃ d, W.decl n = some d ∧ (Δ.unsafe_ = false → d.Safe)
  | _ => True

private theorem infer_full_rows {W : Layered.Nbe.World} {Δ : Ctx} {f : Form}
    (proof : Derives W Δ f) : InferFullRows W Δ f := by
  induction proof
  all_goals try exact True.intro
  case inferBound read _ _ _ | inferFree read _ _ | inferSort read _ _
     | inferNat read _ _ | inferStr read _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full => intro n occ; exact False.elim (names_of_node read occ)
  case inferConst read _ present _ safe _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full =>
      intro n occ
      have hn := names_of_node read occ
      change _ = n at hn
      exact ⟨_, hn ▸ present, (safe rfl).1⟩
  case appFullUses read _ _ _ _ _ _ _ _ _ ihFun _ _ ihArg _ _ _ _
     | appFullAvoids read _ _ _ _ _ _ _ _ _ ihFun _ _ ihArg _ _ _ =>
    intro n occ
    exact (names_of_node read occ).elim (ihFun n) (ihArg n)
  case appFullLamClosed readApp readLam _ _ _ _ _ _ _ _ _ _ ihDom _ _ ihBody ihArg _ _ =>
    intro n occ
    rcases names_of_node readApp occ with hf | ha
    · exact (names_of_node readLam hf).elim (ihDom n) (ihBody n)
    · exact ihArg n ha
  case inferAgree _ _ _ ih =>
    cases ‹Grade› with
    | io => trivial
    | full => exact ih
  case lamFull read _ _ _ _ _ _ _ _ ihDom _ _ ihBody =>
    intro n occ
    exact (names_of_node read occ).elim (ihDom n) (ihBody n)
  case inferPi read _ _ _ _ _ _ _ ihDom _ _ ihBody _ =>
    cases ‹Grade› with
    | io => trivial
    | full =>
      intro n occ
      exact (names_of_node read occ).elim (ihDom n) (ihBody n)
  case letFull read _ _ _ _ _ _ _ _ ihTy _ ihVal _ _ _ _ ihBody =>
    intro n occ
    rcases names_of_node read occ with ht | hv | hb
    · exact ihTy n ht
    · exact ihVal n hv
    · exact ihBody n hb
  case inferProj read _ _ project ihRecv _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full =>
      intro n occ
      rcases names_of_node read occ with hn | hr
      · change _ = n at hn
        subst n
        cases project with
        | projType _ present safe _ _ _ _ _ _ _ _ _ _ _ => exact ⟨_, present, safe rfl⟩
      · exact ihRecv n hr

theorem full_infer_head_rows {W : Layered.Nbe.World} {Δ : Ctx} {σ : CEnv} {e : U32} {τ : CVal}
    (proof : Derives W Δ (.infer .full σ e τ)) {n : U32} (occurrence : CTermNames W.node e n) :
    ∃ d, W.decl n = some d ∧ (Δ.unsafe_ = false → d.Safe) :=
  infer_full_rows proof n occurrence

/-- A full-inference replay in a safe frame of the engine's world: each constant head and projection
owner of the term is a row with both flags clear. -/
theorem replays_full_infer_safe_rows {en : nbe.Engine} {T : LocalTable} {Δ : Ctx}
    {σ : CEnv} {e : U32} {τ : CVal} {rows : U32 → Option env.Decl}
    (table : EnvRows en.env rows) (safe : Δ.unsafe_ = false)
    (replay : Replays (engineWorld en) T Δ (.infer .full σ e τ))
    {n : U32} (occurrence : CTermNames (engineWorld en).node e n) :
    ∃ d, rows n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false := by
  have frame : OFrame T Δ (.dependent Δ.context) { Δ with locals := T Δ.context } :=
    ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨entry, present, props⟩ := full_infer_head_rows (replay _ frame) occurrence
  obtain ⟨row, found, rfl⟩ := engineWorld_decl_some table present
  exact ⟨row, found, props safe⟩

/-- `Checker::infer` in check mode: on success `e` infers fully, to some `τ`, in every current frame of
the checker's context. -/
theorem checker_infer_check_replays (W : World) {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker}
    {e out : U32} (hinv : Inv W G Δ ck.en)
    (h : check.Checker.infer ck e true = Result.ok (.Ok out, ck')) :
    ∃ (G1 : Ghost) (τ : CVal), Replays W G1.locals Δ (.infer .full CEnv.empty e τ) := by
  have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by
    rw [hinv.cache.substRootsOrigin.1]; trivial
  unfold check.Checker.infer at h
  obtain ⟨⟨r, en⟩, hit, h⟩ := bind_eq_ok h
  unfold nbe.Engine.infer_term at hit
  obtain ⟨⟨ri, eni⟩, hinf, hit⟩ := bind_eq_ok hit
  obtain ⟨G1, hp1, hinfOut⟩ := engine_infer_sound W hinv hroot CEnv.Below.root hrootA hinf
  cases ri with
  | Err f =>
    obtain ⟨_, rfl⟩ := verdict_err (f := f) hit
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := verdict_ok hit
    obtain ⟨τ, -, -, -, hvEv⟩ := hinfOut
    have hvEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles nbe.ROOT e) Δ.scope
        (.infer .full CEnv.empty e τ) := hvEv
    refine ⟨G1, τ, fun Δ' hf => ?_⟩
    exact ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv' (.refl _) (fun _ _ _ h => h) Δ'
      (OFrame.weaken hf (LocalOrigin.refines_dep (evalOrigin_allows_of_env hrootA)))

/-- Names found below a handle are found below every handle that decodes to the same raw term. -/
theorem cTermNames_of_same_raw {nodes : Nat → Option expr_ast.Node} {e c : U32}
    (hc : CTermNames (fun x => nodes x.val) e c) :
    ∀ {raw : RawTerm} {e' : U32}, RawTermDenotes nodes e raw → RawTermDenotes nodes e' raw →
      CTermNames (fun x => nodes x.val) e' c := by
  induction hc with
  | const hcell =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    generalize hR : RawTerm.const _ _ = R at hd'
    cases hd' with
    | const h' =>
      injection hR with hn _
      subst hn
      exact .const h'
    | _ => cases hR
  | projOwner hcell =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd'
    exact .projOwner ‹_›
  | projRecv hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | proj h' sub' => exact .projRecv h' (ih ‹_› sub')
  | appL hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | app h' f' _ => exact .appL h' (ih ‹_› f')
  | appR hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | app h' _ a' => exact .appR h' (ih ‹_› a')
  | lamDom hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | lam h' t' _ => exact .lamDom h' (ih ‹_› t')
  | lamBody hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | lam h' _ b' => exact .lamBody h' (ih ‹_› b')
  | piDom hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | pi h' t' _ => exact .piDom h' (ih ‹_› t')
  | piBody hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | pi h' _ b' => exact .piBody h' (ih ‹_› b')
  | letTy hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | letE h' t' _ _ => exact .letTy h' (ih ‹_› t')
  | letVal hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | letE h' _ v' _ => exact .letVal h' (ih ‹_› v')
  | letBody hcell _ ih =>
    intro raw e' hd hd'
    cases hd <;> (have h2 := hcell.symm.trans ‹nodes _ = some _›; cases h2)
    cases hd' with
    | letE h' _ _ b' => exact .letBody h' (ih ‹_› b')

/-- Names found below a handle are found below every handle that decodes to an application spine with
that handle's raw term at its head. -/
theorem cTermNames_apps_head {nodes : Nat → Option expr_ast.Node} {f c : U32} {rf : RawTerm}
    (hf : RawTermDenotes nodes f rf) (hc : CTermNames (fun x => nodes x.val) f c) :
    ∀ (ras : List RawTerm) {i : U32}, RawTermDenotes nodes i (ras.foldl .app rf) →
      CTermNames (fun x => nodes x.val) i c := by
  suffices spine : ∀ (ras : List RawTerm) (r : RawTerm),
      (∀ {e : U32}, RawTermDenotes nodes e r → CTermNames (fun x => nodes x.val) e c) →
      ∀ {i : U32}, RawTermDenotes nodes i (ras.foldl .app r) → CTermNames (fun x => nodes x.val) i c from
    fun ras => spine ras rf (fun he => cTermNames_of_same_raw hc hf he)
  intro ras
  induction ras with
  | nil => intro r named i hi; exact named hi
  | cons a rest ih =>
    intro r named i hi
    refine ih (.app r a) (fun he => ?_) hi
    cases he with
    | app h' f' _ => exact .appL h' (named f')

/-- Names below a handle stay below it as the node arena grows. -/
theorem CTermNames.grow {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e c : U32}
    (hc : CTermNames (fun x => nodes x.val) e c) : CTermNames (fun x => nodes' x.val) e c := by
  induction hc with
  | const h => exact .const (hn _ _ h)
  | projOwner h => exact .projOwner (hn _ _ h)
  | projRecv h _ ih => exact .projRecv (hn _ _ h) ih
  | appL h _ ih => exact .appL (hn _ _ h) ih
  | appR h _ ih => exact .appR (hn _ _ h) ih
  | lamDom h _ ih => exact .lamDom (hn _ _ h) ih
  | lamBody h _ ih => exact .lamBody (hn _ _ h) ih
  | piDom h _ ih => exact .piDom (hn _ _ h) ih
  | piBody h _ ih => exact .piBody (hn _ _ h) ih
  | letTy h _ ih => exact .letTy (hn _ _ h) ih
  | letVal h _ ih => exact .letVal (hn _ _ h) ih
  | letBody h _ ih => exact .letBody (hn _ _ h) ih

/-- Every constant head and projection owner below `e` is a row with both flags clear. -/
def SafeHeads (nodes : Nat → Option expr_ast.Node) (rows : U32 → Option env.Decl) (e : U32) : Prop :=
  ∀ n, CTermNames (fun x => nodes x.val) e n → ∃ row, rows n = some row ∧ row.unsafe_ = false ∧ row.«partial» = false

/-- Safe heads in a grown node arena are safe heads in the original one. -/
theorem SafeHeads.shrink {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {rows : U32 → Option env.Decl} {e : U32}
    (h : SafeHeads nodes' rows e) : SafeHeads nodes rows e :=
  fun n occurrence => h n (CTermNames.grow hn occurrence)

/-- A head term has safe heads when an application spine on it does. -/
theorem SafeHeads.of_apps {nodes : Nat → Option expr_ast.Node} {rows : U32 → Option env.Decl}
    {f i : U32} {rf : RawTerm} {ras : List RawTerm} (hf : RawTermDenotes nodes f rf)
    (hi : RawTermDenotes nodes i (ras.foldl .app rf)) (h : SafeHeads nodes rows i) : SafeHeads nodes rows f :=
  fun n occurrence => h n (cTermNames_apps_head hf occurrence ras hi)

/-- Full inference replayed in a safe frame of the engine's world gives safe heads. -/
theorem Replays.safeHeads {en : nbe.Engine} {T : LocalTable} {Δ : Ctx} {σ : CEnv} {e : U32} {τ : CVal}
    {rows : U32 → Option env.Decl} (table : EnvRows en.env rows) (safe : Δ.unsafe_ = false)
    (replay : Replays (engineWorld en) T Δ (.infer .full σ e τ)) : SafeHeads (termCell en.t.scope) rows e :=
  fun _ occurrence => replays_full_infer_safe_rows table safe replay occurrence

end Layered.Check
