import Layered.Nbe.Sound.MetaleanHelpers

/-!
# Per-Rule Preservation Proofs: Builtins & Conversion Rules

Per-rule preservation proofs against the frozen `Judgments.lean` and `Motives.lean` at
`db1a7b6e21`:
1. `sound_inferNat` (`Derives.inferNat`, both `.io` and `.full` grades);
2. `sound_stringFullSchema` (`Derives.stringFullSchema`, exercising all 7 schema checks in
   `World.StringTypeSchema` + `WorldAgreesC.reservedBuiltins`);
3. `sound_convProof_twoSided_and_left` (`Derives.convProof`, two-sided `MotiveConv` and
   orientation-1 `HalfTypedConstConv`; orientation-2 `HalfTypedConstConv` is refuted against
   frozen `db1a7b6e21` by an unsafe K-recursor counterexample — see stop-rule report);
4. `sound_convStepL` and `sound_convStepR` (`Derives.convStepL` / `Derives.convStepR`, full
   `MotiveConv` including both orientations of `HalfTypedConstConv`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

/-! ### Small Helpers -/

theorem Defeq.app_typed {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {f a D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f : .forallE D B) (ha : E[Γ] ⊢ a : D) :
    E[Γ] ⊢ .app f a : B.inst a := by
  have ⟨_, hPi⟩ := hf.regular
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hPi
  exact Defeq.appDF hD hB hf ha (hB.inst_congr ha)

theorem Level.succ_ne_zero {ℓ : Nat} (u : Level ℓ) : u.succ ≠ Level.zero := by
  intro h
  have hv := congrArg (fun lv => lv.eval (fun _ => 0)) h
  simp at hv

theorem litC_instL {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ')
    {sp : Lean.Name} {us : List (Level ℓ)} {t : Expr ζ ℓ 0}
    (h : litC E B sp us = some t) :
    litC E B sp (us.map (fun lv => lv{ls})) = some (t{ls}) := by
  unfold litC at h ⊢
  cases hsup : B.support sp with
  | none => simp [hsup] at h
  | some occ =>
    simp only [hsup, Bind.bind, Option.bind] at h ⊢
    cases hco : B.coord occ with
    | none => simp [hco] at h
    | some rc =>
      simp only [hco] at h ⊢
      exact denoteCoord_instL ls h

theorem litN_instL {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    ∀ {k : Nat} {t : Expr ζ ℓ 0},
      litN E B k = some t → litN E B k = some (t{ls})
  | 0, t, h => by
    simpa [litN] using litC_instL ls h
  | k + 1, t, h => by
    unfold litN at h ⊢
    cases hs : litC E B (ℓ := ℓ) `Nat.succ List.nil with
    | none => simp [hs] at h
    | some s =>
      simp only [hs, Bind.bind, Option.bind] at h
      cases hn : litN E B (ℓ := ℓ) k with
      | none => simp [hn] at h
      | some n =>
        simp only [hn, Pure.pure, Option.some.injEq] at h
        subst h
        have hs' : litC E B (ℓ := ℓ') `Nat.succ List.nil = some (s{ls}) := by
          simpa using litC_instL ls hs
        have hn' : litN E B (ℓ := ℓ') k = some (n{ls}) := litN_instL ls hn
        simp [hs', hn', Expr.instL_app]

/-- Resolve a safe known constant via `GenKnownMatch` and `WorldAgreesC.spellingsAgree`. -/
theorem resolve_known_safe {W : World} {g : GenContextC} {K : Std.U32 → Prop} {L : LogicalWorld}
    (hL : WorldAgreesC W g K L) {sp : Lean.Name} (hsp : sp ∈ fixedSpellings)
    {slot : Option Std.U32} {n : Std.U32} {d : DeclInfo}
    (hkm : slot = g.resolve sp) (hslot : slot = some n)
    (hdecl : W.decl n = some d) (hsafe : d.Safe) :
    ∃ occ, L.B.resolve n = some occ ∧ L.B.support sp = some occ := by
  have hg : g.resolve sp = some n := hkm.symm.trans hslot
  have hagree := hL.spellingsAgree sp hsp
  rw [hg] at hagree
  dsimp only at hagree
  rw [hdecl] at hagree
  simpa [DeclInfo.Safe, hsafe.1, hsafe.2] using hagree

/-- Evaluate `W.args us = some []` + `Forall₂ UnivDenotes` to `ls = []`. -/
theorem args_nil_denotes {W : World} {L : LogicalWorld}
    {ps : List Std.U32} {hnd : ps.Nodup} {us : expr_ast.universe_args.UniverseArgs}
    {ls : List (Level ps.length)}
    (hargs : W.args us = some [])
    (huden : List.Forall₂ (UnivDenotes L.srcLevels ps hnd) (Leap.EndStatement.UniverseArgs.toList us) ls) :
    ls = [] := by
  unfold World.args at hargs
  cases hto : Leap.EndStatement.UniverseArgs.toList us with
  | nil =>
    rw [hto] at huden; cases huden; rfl
  | cons a rest =>
    rw [hto] at hargs
    simp only [List.mapM_cons] at hargs
    cases ha : W.level a with
    | none => simp [ha] at hargs
    | some ua =>
      simp only [ha, Bind.bind, Option.bind] at hargs
      cases hrest : rest.mapM W.level with
      | none => simp [hrest] at hargs
      | some urest => simp [hrest] at hargs

/-- Evaluate `W.args us = some [u]` + `Forall₂ UnivDenotes` to a single `lv` denoting `u`. -/
theorem args_singleton_denotes {W : World} {g : GenContextC} {K : Std.U32 → Prop} {L : LogicalWorld}
    (hL : WorldAgreesC W g K L) {ps : List Std.U32} {hnd : ps.Nodup}
    {us : expr_ast.universe_args.UniverseArgs} {u : Lvl} {ls : List (Level ps.length)}
    (hargs : W.args us = some [u])
    (huden : List.Forall₂ (UnivDenotes L.srcLevels ps hnd) (Leap.EndStatement.UniverseArgs.toList us) ls) :
    ∃ lv, ls = [lv] ∧ LvlDenotes ps u lv := by
  unfold World.args at hargs
  cases hto : Leap.EndStatement.UniverseArgs.toList us with
  | nil =>
    rw [hto] at hargs; simp at hargs
  | cons a rest =>
    rw [hto] at hargs huden
    simp only [List.mapM_cons] at hargs
    cases ha : W.level a with
    | none => simp [ha] at hargs
    | some ua =>
      simp only [ha, Bind.bind, Option.bind] at hargs
      cases hrest : rest.mapM W.level with
      | none => simp [hrest] at hargs
      | some urest =>
        simp only [hrest, Pure.pure, Option.some.injEq, List.cons.injEq] at hargs
        obtain ⟨rfl, rfl⟩ := hargs
        cases huden with
        | cons hb huden' =>
          cases rest with
          | nil =>
            cases huden'
            exact ⟨_, rfl, UnivDenotes_lvlDenotes hb (hL.levelsAgree a _ ha)⟩
          | cons b rest' =>
            simp only [List.mapM_cons] at hrest
            cases hlb : W.level b with
            | none => simp [hlb] at hrest
            | some ub =>
              simp only [hlb, Bind.bind, Option.bind] at hrest
              cases hr' : rest'.mapM W.level <;> simp [hr'] at hrest

/-! ### 1. `inferNat` (`Derives.inferNat` → `MotiveInferIO` & `MotiveInferFull`) -/

theorem sound_inferNat {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade} {σ : CEnv}
    {e : Std.U32} {k} {n : Std.U32} {τ : CVal}
    (hkm : GenKnownMatch W g)
    (hnd : W.node e = some (.Nat k))
    (hres : W.ReservedSafe W.known.nat n)
    (hnam : W.Named n List.nil τ) :
    SoundnessMotive W g Δ (.infer gr σ e τ) := by
  obtain ⟨hkn, d, hdecl, hsafe⟩ := hres
  obtain ⟨cls, _hfits, rfl⟩ := hnam
  have hgnat : g.resolve `Nat = some n := hkm.nat.symm.trans hkn
  have hnatMem : (`Nat : Lean.Name) ∈ fixedSpellings := by decide
  have hfoot : ∀ c, CValNames W.node (.neutral (.const n List.nil cls) List.nil) c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.neutral (.const n List.nil cls) List.nil))) c := by
    intro c hc
    cases hc with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`Nat, hnatMem, hgnat⟩
    | neuSpine hv _ => cases hv
  have hIO : MotiveInferIO W g Δ σ e (.neutral (.const n List.nil cls) List.nil) := by
    refine ⟨hfoot, fun L hL dep m Γ ρ ps₀ hnd₀ len m' Ξ φ lsFun sub e' hΓ _ _ _ _ _ hden _ _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @natLit _ _ _ _ _ _ t₀ hnd' hlit₀ =>
      rw [hLnd] at hnd'; cases hnd'
      obtain ⟨occ, hresOcc, hsupOcc⟩ :=
        resolve_known_safe hL hnatMem hkm.nat hkn hdecl hsafe
      obtain ⟨natT0, hlitC0, hnatAll⟩ := hL.reservedBuiltins.1 n d hgnat hdecl hsafe
      obtain ⟨t0, hlitN0, htTy0⟩ := hnatAll k.val
      let ls0 : Param 0 → Level L.ps.length := Fin.elim0
      let natT : Expr L.ζ L.ps.length 0 := natT0{ls0}
      let t : Expr L.ζ L.ps.length 0 := t0{ls0}
      have hlitC : litC L.E L.B `Nat List.nil = some natT := by
        simpa [natT] using litC_instL ls0 hlitC0
      have hlitN : litN L.E L.B k.val = some t := litN_instL ls0 hlitN0
      have htTy : L.E[.nil] ⊢ t : natT := htTy0.instLevel ls0
      have hlit₀' : litN L.E L.B k.val = some (t₀{lsFun}) := litN_instL lsFun hlit₀
      have hteq : t₀{lsFun} = t := Option.some.inj (hlit₀'.symm.trans hlitN)
      unfold litC at hlitC
      rw [hsupOcc] at hlitC
      simp only [Bind.bind, Option.bind] at hlitC
      cases hco : L.B.coord occ with
      | none => simp [hco] at hlitC
      | some rc =>
        simp only [hco] at hlitC
        have hRep : RepC W L Γ ρ (.neutral (.const n List.nil cls) List.nil) natT.wkClosed :=
          RepC.neutral (args' := List.nil) (.const hresOcc hco .nil hlitC) rfl (fun _ hi => by cases hi)
        refine ⟨.neutral .const (fun _ ha => by cases ha), natT.wkClosed, hRep, ?_⟩
        rw [Expr.wkClosed_instL_subst, hteq]
        exact Defeq.wkClosed_defeq hΓ htTy
    | _ => simp_all
  cases gr with
  | io => exact hIO
  | full =>
    refine ⟨hIO, fun _ L hL _ _ dep m len Γ ρ Ξ φ sub hΓ _ _ _ _ _ _ _ _ => ?_⟩
    obtain ⟨occ, hresOcc, hsupOcc⟩ :=
      resolve_known_safe hL hnatMem hkm.nat hkn hdecl hsafe
    obtain ⟨natT0, hlitC0, hnatAll⟩ := hL.reservedBuiltins.1 n d hgnat hdecl hsafe
    obtain ⟨t0, hlitN0, htTy0⟩ := hnatAll k.val
    let ls0 : Param 0 → Level L.ps.length := Fin.elim0
    let natT : Expr L.ζ L.ps.length 0 := natT0{ls0}
    let t : Expr L.ζ L.ps.length 0 := t0{ls0}
    have hlitC : litC L.E L.B `Nat List.nil = some natT := by
      simpa [natT] using litC_instL ls0 hlitC0
    have hlitN : litN L.E L.B k.val = some t := litN_instL ls0 hlitN0
    have htTy : L.E[.nil] ⊢ t : natT := htTy0.instLevel ls0
    unfold litC at hlitC
    rw [hsupOcc] at hlitC
    simp only [Bind.bind, Option.bind] at hlitC
    cases hco : L.B.coord occ with
    | none => simp [hco] at hlitC
    | some rc =>
      simp only [hco] at hlitC
      have hRep : RepC W L Γ ρ (.neutral (.const n List.nil cls) List.nil) natT.wkClosed :=
        RepC.neutral (args' := List.nil) (.const hresOcc hco .nil hlitC) rfl (fun _ hi => by cases hi)
      have htyΓ : L.E[Γ] ⊢ (t.wkClosed (n := len)).subst sub : natT.wkClosed := by
        rw [Expr.wkClosed_subst]
        exact Defeq.wkClosed_defeq hΓ htTy
      refine ⟨.neutral .const (fun _ ha => by cases ha), t.wkClosed, natT.wkClosed,
        .natLit (hL.nodesAgree e _ hnd) hlitN, .natLit (hL.nodesAgree e _ hnd), hRep, htyΓ, ?_⟩
      intro e₂ he₂
      have hLnd := hL.nodesAgree e _ hnd
      cases he₂ with
      | @natLit _ _ _ _ _ _ t₂ hnd' hlit₂ =>
        rw [hLnd] at hnd'; cases hnd'
        rw [hlitN] at hlit₂; cases hlit₂
        exact htyΓ
      | _ => simp_all

/-! ### 2. `stringFullSchema` (`Derives.stringFullSchema` → `MotiveStringType .full`) -/

/-- Helper: extract the `litC` constant and its `RowReadsAsC` type for a safe known constant. -/
private theorem known_row_litC {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {sp : Lean.Name} (hsp : sp ∈ fixedSpellings)
    {slot : Option Std.U32} {n : Std.U32} {d : DeclInfo}
    (hkm : slot = g.resolve sp) (hslot : slot = some n)
    (hdecl : W.decl n = some d) (hsafe : d.Safe) :
    ∃ (occ : Occurrence) (rc : RoleCoord (ζ := L.ζ)) (hnd : d.params.Nodup)
      (ty₀ : Expr L.ζ d.params.length 0) (u : Level d.params.length),
      L.B.resolve n = some occ ∧ L.B.support sp = some occ ∧ L.B.coord occ = some rc ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₀ ∧
      (L.E[.nil] ⊢ ty₀ : .sort u) ∧
      (∀ (ls : List (Level L.ps.length)) (hlen : ls.length = d.params.length),
        let lsFun : Param d.params.length → Level L.ps.length := fun i => ls[i.val]'(by omega)
        ∃ t : Expr L.ζ L.ps.length 0,
          litC L.E L.B sp ls = some t ∧ denoteCoord L.E L.B rc ls = some t ∧
          (L.E[.nil] ⊢ t : ty₀{lsFun})) := by
  obtain ⟨occ, hresOcc, hsupOcc⟩ := resolve_known_safe hL hsp hkm hslot hdecl hsafe
  obtain ⟨rc, hnd, ty₀, u, hco, htyDen, _, htySort, hinst, _, _, _, _, _⟩ :=
    hL.declSound n d occ hdecl hresOcc
  refine ⟨occ, rc, hnd, ty₀, u, hresOcc, hsupOcc, hco, htyDen, htySort, ?_⟩
  intro ls hlen
  obtain ⟨t, hden, htTy⟩ := hinst ls hlen
  refine ⟨t, ?_, hden, htTy⟩
  simp [litC, hsupOcc, hco, hden]

/-- Helper: decode a `SchemaTypeOne` declaration's `ty₀` to `.sort (.succ .zero)`. -/
private theorem decode_schemaTypeOne {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {d : DeclInfo}
    (hsch : W.SchemaTypeOne d) (hnd : d.params.Nodup)
    {ty₀ : Expr L.ζ d.params.length 0}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₀) :
    ty₀ = .sort Level.zero.succ := by
  obtain ⟨_, l, hndTy, hlv⟩ := hsch
  have hLnd := hL.nodesAgree d.ty _ hndTy
  cases hden with
  | sort hnd' huden =>
    rw [hLnd] at hnd'; cases hnd'
    have hld := UnivDenotes_lvlDenotes huden (hL.levelsAgree l _ hlv)
    have heq := LvlDenotes.unique hnd hld LvlDenotes.zero.succ
    rw [heq]
  | _ => simp_all

private theorem instL_sort_eq {ζ : Sigs} {ℓ₁ ℓ₂ n : Nat} (ls : Param ℓ₁ → Level ℓ₂) (u : Level ℓ₁) :
    ((Expr.sort u : Expr ζ ℓ₁ n){ls}) = .sort (u{ls}) := rfl

private theorem instL_forallE_eq {ζ : Sigs} {ℓ₁ ℓ₂ n : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    (a : Expr ζ ℓ₁ n) (b : Expr ζ ℓ₁ (n + 1)) :
    (Expr.forallE a b){ls} = .forallE (a{ls}) (b{ls}) := rfl

private theorem instL_var_eq {ζ : Sigs} {ℓ₁ ℓ₂ n : Nat} (ls : Param ℓ₁ → Level ℓ₂) (v : Var n) :
    ((Expr.var v : Expr ζ ℓ₁ n){ls}) = .var v := rfl

/-- Helper: decode a `SchemaDomain` node to `.sort (.succ (Level.param 0))` under `ps = [u]`. -/
private theorem decode_schemaDomain {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {e u : Std.U32}
    (hsch : W.SchemaDomain e u) (hnd : ([u] : List Std.U32).Nodup)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ ([u] : List Std.U32).length n m} {e' : Expr L.ζ ([u] : List Std.U32).length n}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([u]) hnd Ξ (fun _ => none) e e') :
    e' = .sort (Level.param ⟨0, by simp⟩).succ := by
  obtain ⟨l, hndE, hlv⟩ := hsch
  have hLnd := hL.nodesAgree e _ hndE
  cases hden with
  | sort hnd' huden =>
    rw [hLnd] at hnd'; cases hnd'
    have hld := UnivDenotes_lvlDenotes huden (hL.levelsAgree l _ hlv)
    have hparam : LvlDenotes ([u]) (Lvl.param u) (Level.param ⟨0, by simp⟩) := by
      intro ν φ hφ
      simpa [Lvl.param] using hφ ⟨0, by simp⟩
    have heq := LvlDenotes.unique hnd hld hparam.succ
    rw [heq]
  | _ => simp_all only [Option.some.injEq, reduceCtorEq]

/-- Helper: decode a `SchemaListType` node `List.{u} (Bound idx)` under `ps = [u]`. -/
private theorem decode_schemaListType {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {listName e u : Std.U32} {idx : Nat}
    {occList : Occurrence} {rcList : RoleCoord (ζ := L.ζ)}
    (hresList : L.B.resolve listName = some occList)
    (hcoList : L.B.coord occList = some rcList)
    (hsch : W.SchemaListType listName e u idx)
    (hnd : ([u] : List Std.U32).Nodup)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ ([u] : List Std.U32).length n m} {e' : Expr L.ζ ([u] : List Std.U32).length n}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([u]) hnd Ξ (fun _ => none) e e') :
    ∃ (tList : Expr L.ζ ([u] : List Std.U32).length 0) (hlt : idx < n),
      denoteCoord L.E L.B rcList ([Level.param ⟨0, by simp⟩]) = some tList ∧
      e' = .app tList.wkClosed (.var ⟨n - 1 - idx, by omega⟩) := by
  obtain ⟨f, a, us, l, bi, hndE, hndF, hargs, rfl, hndA, hbi⟩ := hsch
  have hLndE := hL.nodesAgree e _ hndE
  have hLndF := hL.nodesAgree f _ hndF
  have hLndA := hL.nodesAgree a _ hndA
  cases hden with
  | @app _ _ _ _ _ _ _ f' a' hndE' hfden haden =>
    rw [hLndE] at hndE'; cases hndE'
    cases hfden with
    | const hndF' hres' hco' huden hdenC =>
      rw [hLndF] at hndF'; cases hndF'
      rw [hresList] at hres'; cases hres'
      rw [hcoList] at hco'; cases hco'
      obtain ⟨lv, rfl, hld⟩ := args_singleton_denotes hL hargs huden
      have hparam : LvlDenotes ([u]) (Lvl.param u) (Level.param ⟨0, by simp⟩) := by
        intro ν φ hφ
        simpa [Lvl.param] using hφ ⟨0, by simp⟩
      have hlvEq := LvlDenotes.unique hnd hld hparam
      subst hlvEq
      cases haden with
      | bound hlt hndA' =>
        rw [hLndA] at hndA'; cases hndA'
        refine ⟨_, by omega, hdenC, ?_⟩
        congr 1; congr 1; ext; dsimp; omega
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | _ => simp_all only [Option.some.injEq, reduceCtorEq]

private theorem decode_ofNat {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {nNat nChar : Std.U32} {occNat occChar : Occurrence} {rcNat rcChar : RoleCoord (ζ := L.ζ)}
    {natT charT ofNatT : Expr L.ζ L.ps.length 0}
    (hresNat : L.B.resolve nNat = some occNat) (hcoNat : L.B.coord occNat = some rcNat)
    (hdenNat : denoteCoord L.E L.B rcNat List.nil = some natT)
    (hresChar : L.B.resolve nChar = some occChar) (hcoChar : L.B.coord occChar = some rcChar)
    (hdenChar : denoteCoord L.E L.B rcChar List.nil = some charT)
    {ps : List Std.U32} (hnd : ps.Nodup) (hps : ps = [])
    (lsFun : Param ps.length → Level L.ps.length)
    {tyE : Std.U32} {ty₀ : Expr L.ζ ps.length 0}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) tyE ty₀)
    (hty : L.E[.nil] ⊢ ofNatT : ty₀{lsFun})
    (hsch : ∃ a b usNat usCh, W.node tyE = some (.Pi a b) ∧
      W.node a = some (.Const nNat usNat) ∧ W.args usNat = some [] ∧
      W.node b = some (.Const nChar usCh) ∧ W.args usCh = some []) :
    L.E[.nil] ⊢ ofNatT : .forallE natT charT.wk := by
  subst hps
  obtain ⟨a, b, usNat, usCh, hndON, hndA, hargsA, hndB, hargsB⟩ := hsch
  have hLndON := hL.nodesAgree tyE _ hndON
  have hLndA := hL.nodesAgree a _ hndA
  have hLndB := hL.nodesAgree b _ hndB
  cases hden with
  | @pi _ _ _ _ _ _ _ ta tb hnd' hta htb =>
    rw [hLndON] at hnd'; cases hnd'
    cases hta with
    | const hnda' hresa hcoa hudena hdena =>
      rw [hLndA] at hnda'; cases hnda'
      rw [hresNat] at hresa; cases hresa
      rw [hcoNat] at hcoa; cases hcoa
      have hlsa := args_nil_denotes (W := W) (L := L) hargsA hudena
      subst hlsa
      cases htb with
      | const hndb' hresb hcob hudenb hdenb =>
        rw [hLndB] at hndb'; cases hndb'
        rw [hresChar] at hresb; cases hresb
        rw [hcoChar] at hcob; cases hcob
        have hlsb := args_nil_denotes (W := W) (L := L) hargsB hudenb
        subst hlsb
        have haInst := denoteCoord_instL lsFun hdena
        simp only [List.map_nil] at haInst
        rw [hdenNat] at haInst; cases haInst
        have hbInst := denoteCoord_instL lsFun hdenb
        simp only [List.map_nil] at hbInst
        rw [hdenChar] at hbInst; cases hbInst
        simpa [instL_forallE_eq, Expr.instL_wkClosed, Expr.wkClosed] using hty
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | _ => simp_all only [Option.some.injEq, reduceCtorEq]

private theorem decode_nil {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {nList uN : Std.U32} {occList : Occurrence} {rcList : RoleCoord (ζ := L.ζ)}
    {listT0 nilT0 : Expr L.ζ L.ps.length 0}
    (hresList : L.B.resolve nList = some occList) (hcoList : L.B.coord occList = some rcList)
    (hdenList0 : denoteCoord L.E L.B rcList ([Level.zero]) = some listT0)
    {ps : List Std.U32} (hnd : ps.Nodup) (hps : ps = [uN])
    (lsFun : Param ps.length → Level L.ps.length)
    (hls0 : lsFun ⟨0, by simp [hps]⟩ = Level.zero)
    {tyE : Std.U32} {ty₀ : Expr L.ζ ps.length 0}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) tyE ty₀)
    (hty : L.E[.nil] ⊢ nilT0 : ty₀{lsFun})
    (hsch : ∃ a b, W.node tyE = some (.Pi a b) ∧ W.SchemaDomain a uN ∧ W.SchemaListType nList b uN 0) :
    L.E[.nil] ⊢ nilT0 : .forallE (.sort Level.zero.succ) (.app listT0.wk (.var ⟨0, by omega⟩)) := by
  subst hps
  obtain ⟨a, b, hndNil, hdom, hlist⟩ := hsch
  have hLndNil := hL.nodesAgree tyE _ hndNil
  cases hden with
  | @pi _ _ _ _ _ _ _ ta tb hnd' hta htb =>
    rw [hLndNil] at hnd'; cases hnd'
    have htaEq := decode_schemaDomain hL hdom hnd hta
    obtain ⟨tList, _, hdenTL, htbEq⟩ := decode_schemaListType hL hresList hcoList hlist hnd htb
    subst htaEq; subst htbEq
    have htlInst := denoteCoord_instL lsFun hdenTL
    simp only [List.map_cons, List.map_nil, Level.inst_param, hls0] at htlInst
    rw [hdenList0] at htlInst; cases htlInst
    have hls0' : lsFun 0 = Level.zero := hls0
    simpa [instL_forallE_eq, instL_sort_eq, Expr.instL_app, Expr.instL_wkClosed, instL_var_eq,
           Expr.wkClosed, Level.inst_succ, Level.inst_param, hls0, hls0'] using hty
  | _ => simp_all only [Option.some.injEq, reduceCtorEq]

private theorem decode_cons {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {nList uC : Std.U32} {occList : Occurrence} {rcList : RoleCoord (ζ := L.ζ)}
    {listT0 consT0 : Expr L.ζ L.ps.length 0}
    (hresList : L.B.resolve nList = some occList) (hcoList : L.B.coord occList = some rcList)
    (hdenList0 : denoteCoord L.E L.B rcList ([Level.zero]) = some listT0)
    {ps : List Std.U32} (hnd : ps.Nodup) (hps : ps = [uC])
    (lsFun : Param ps.length → Level L.ps.length)
    (hls0 : lsFun ⟨0, by simp [hps]⟩ = Level.zero)
    {tyE : Std.U32} {ty₀ : Expr L.ζ ps.length 0}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) tyE ty₀)
    (hty : L.E[.nil] ⊢ consT0 : ty₀{lsFun})
    (hsch : ∃ a1 b1 a2 b2 a3 b3,
      W.node tyE = some (.Pi a1 b1) ∧ W.SchemaDomain a1 uC ∧
      W.node b1 = some (.Pi a2 b2) ∧ W.node a2 = some (.Bound 0#u32) ∧
      W.node b2 = some (.Pi a3 b3) ∧ W.SchemaListType nList a3 uC 1 ∧
      W.SchemaListType nList b3 uC 2) :
    L.E[.nil] ⊢ consT0 :
      .forallE (.sort Level.zero.succ)
        (.forallE (.var ⟨0, by omega⟩)
          (.forallE (.app listT0.wk.wk (.var ⟨0, by omega⟩))
            (.app listT0.wk.wk.wk (.var ⟨0, by omega⟩)))) := by
  subst hps
  obtain ⟨a1, b1, a2, b2, a3, b3, hndC1, hdomC1, hndC2, hndCa2, hndC3, hlistCa3, hlistCb3⟩ := hsch
  have hLndC1 := hL.nodesAgree tyE _ hndC1
  have hLndC2 := hL.nodesAgree b1 _ hndC2
  have hLndCa2 := hL.nodesAgree a2 _ hndCa2
  have hLndC3 := hL.nodesAgree b2 _ hndC3
  cases hden with
  | @pi _ _ _ _ _ _ _ ta1 tb1 hnd1' hta1 htb1 =>
    rw [hLndC1] at hnd1'; cases hnd1'
    cases htb1 with
    | @pi _ _ _ _ _ _ _ ta2 tb2 hnd2' hta2 htb2 =>
      rw [hLndC2] at hnd2'; cases hnd2'
      cases hta2 with
      | bound hlt2 hnda2' =>
        rw [hLndCa2] at hnda2'; cases hnda2'
        cases htb2 with
        | @pi _ _ _ _ _ _ _ ta3 tb3 hnd3' hta3 htb3 =>
          rw [hLndC3] at hnd3'; cases hnd3'
          have hta1Eq := decode_schemaDomain hL hdomC1 hnd hta1
          obtain ⟨tList1, _, hdenTL1, hta3Eq⟩ :=
            decode_schemaListType hL hresList hcoList hlistCa3 hnd hta3
          obtain ⟨tList2, _, hdenTL2, htb3Eq⟩ :=
            decode_schemaListType hL hresList hcoList hlistCb3 hnd htb3
          rw [hdenTL1] at hdenTL2; cases hdenTL2
          subst hta1Eq; subst hta3Eq; subst htb3Eq
          have htlInst := denoteCoord_instL lsFun hdenTL1
          simp only [List.map_cons, List.map_nil, Level.inst_param, hls0] at htlInst
          rw [hdenList0] at htlInst; cases htlInst
          have hls0' : lsFun 0 = Level.zero := hls0
          simpa [instL_forallE_eq, instL_sort_eq, Expr.instL_app, Expr.instL_wkClosed, instL_var_eq,
                 Expr.wkClosed, Level.inst_succ, Level.inst_param, hls0, hls0'] using hty
        | _ => simp_all only [Option.some.injEq, reduceCtorEq]
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | _ => simp_all only [Option.some.injEq, reduceCtorEq]

private theorem decode_ofList {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {nList nChar nStr : Std.U32} {occList occChar occStr : Occurrence}
    {rcList rcChar rcStr : RoleCoord (ζ := L.ζ)}
    {listT0 charT strT ofListT : Expr L.ζ L.ps.length 0}
    (hresList : L.B.resolve nList = some occList) (hcoList : L.B.coord occList = some rcList)
    (hdenList0 : denoteCoord L.E L.B rcList ([Level.zero]) = some listT0)
    (hresChar : L.B.resolve nChar = some occChar) (hcoChar : L.B.coord occChar = some rcChar)
    (hdenChar : denoteCoord L.E L.B rcChar List.nil = some charT)
    (hresStr : L.B.resolve nStr = some occStr) (hcoStr : L.B.coord occStr = some rcStr)
    (hdenStr : denoteCoord L.E L.B rcStr List.nil = some strT)
    {ps : List Std.U32} (hnd : ps.Nodup) (hps : ps = [])
    (lsFun : Param ps.length → Level L.ps.length)
    {tyE : Std.U32} {ty₀ : Expr L.ζ ps.length 0}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) tyE ty₀)
    (hty : L.E[.nil] ⊢ ofListT : ty₀{lsFun})
    (hsch : ∃ a b f ch usList usCh usStr,
      W.node tyE = some (.Pi a b) ∧ W.node a = some (.App f ch) ∧
      W.node f = some (.Const nList usList) ∧ W.args usList = some [Lvl.zero] ∧
      W.node ch = some (.Const nChar usCh) ∧ W.args usCh = some [] ∧
      W.node b = some (.Const nStr usStr) ∧ W.args usStr = some []) :
    L.E[.nil] ⊢ ofListT : .forallE (.app listT0 charT) strT.wk := by
  subst hps
  obtain ⟨aOL, bOL, fOL, chOL, usListOL, usChOL, usStrOL,
    hndOL, hndOLa, hndOLf, hargsListOL, hndOLch, hargsChOL, hndOLb, hargsStrOL⟩ := hsch
  have hLndOL := hL.nodesAgree tyE _ hndOL
  have hLndOLa := hL.nodesAgree aOL _ hndOLa
  have hLndOLf := hL.nodesAgree fOL _ hndOLf
  have hLndOLch := hL.nodesAgree chOL _ hndOLch
  have hLndOLb := hL.nodesAgree bOL _ hndOLb
  cases hden with
  | @pi _ _ _ _ _ _ _ ta tb hnd' hta htb =>
    rw [hLndOL] at hnd'; cases hnd'
    cases hta with
    | @app _ _ _ _ _ _ _ tf tch hnda' htf htch =>
      rw [hLndOLa] at hnda'; cases hnda'
      cases htf with
      | const hndf' hresf hcof hudenf hdenf =>
        rw [hLndOLf] at hndf'; cases hndf'
        rw [hresList] at hresf; cases hresf
        rw [hcoList] at hcof; cases hcof
        obtain ⟨lv, rfl, hld⟩ := args_singleton_denotes hL hargsListOL hudenf
        have hlv0 := LvlDenotes.unique hnd hld LvlDenotes.zero
        subst hlv0
        cases htch with
        | const hndch' hresch hcoch hudench hdench =>
          rw [hLndOLch] at hndch'; cases hndch'
          rw [hresChar] at hresch; cases hresch
          rw [hcoChar] at hcoch; cases hcoch
          have hlsch := args_nil_denotes (W := W) (L := L) hargsChOL hudench
          subst hlsch
          cases htb with
          | const hndb' hresb hcob hudenb hdenb =>
            rw [hLndOLb] at hndb'; cases hndb'
            rw [hresStr] at hresb; cases hresb
            rw [hcoStr] at hcob; cases hcob
            have hlsb := args_nil_denotes (W := W) (L := L) hargsStrOL hudenb
            subst hlsb
            have hfInst := denoteCoord_instL lsFun hdenf
            simp only [List.map_cons, List.map_nil, Level.inst_zero] at hfInst
            rw [hdenList0] at hfInst; cases hfInst
            have hchInst := denoteCoord_instL lsFun hdench
            simp only [List.map_nil] at hchInst
            rw [hdenChar] at hchInst; cases hchInst
            have hbInst := denoteCoord_instL lsFun hdenb
            simp only [List.map_nil] at hbInst
            rw [hdenStr] at hbInst; cases hbInst
            simpa [instL_forallE_eq, Expr.instL_app, Expr.instL_wkClosed, Expr.wkClosed] using hty
          | _ => simp_all only [Option.some.injEq, reduceCtorEq]
        | _ => simp_all only [Option.some.injEq, reduceCtorEq]
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | _ => simp_all only [Option.some.injEq, reduceCtorEq]

theorem sound_stringFullSchema {W : World} {g : GenContextC} {Δ : Ctx}
    {e n : Std.U32} {τ : CVal}
    (hkm : GenKnownMatch W g)
    (hknown : W.Known W.known.string n)
    (hnam : W.Named n List.nil τ)
    (hsch : W.StringTypeSchema e) :
    SoundnessMotive W g Δ (.stringType .full (.str e) τ) := by
  obtain ⟨hknStr, _⟩ := hknown
  obtain ⟨cls, _hfits, rfl⟩ := hnam
  have hstrMem : (`String : Lean.Name) ∈ fixedSpellings := by decide
  have hgstr : g.resolve `String = some n := hkm.string.symm.trans hknStr
  have hfoot : ∀ c, CValNames W.node (.neutral (.const n List.nil cls) List.nil) c →
      CFootprint W g (Form.inputNames W Δ (.stringType .full (.str e) (.neutral (.const n List.nil cls) List.nil))) c := by
    intro c hc
    cases hc with
    | neuHead hh => cases hh; exact .ofSpelling ⟨`String, hstrMem, hgstr⟩
    | neuSpine hv _ => cases hv
  -- Core schema lemma: in any agreeing `L`, `litS L.E L.B s = some sT`, `litC ... String [] = some strT`,
  -- and `L.E[.nil] ⊢ sT : strT`, with `RepC τ strT.wkClosed`.
  have hbuild : ∀ (L : LogicalWorld),
      WorldAgreesC W g (Form.inputNames W Δ (.stringType .full (.str e) (.neutral (.const n List.nil cls) List.nil))) L →
      ∃ (s : String) (sT strT : Expr L.ζ L.ps.length 0) (occStr : Occurrence) (rcStr : RoleCoord (ζ := L.ζ)),
        W.node e = some (.Str s) ∧
        L.B.resolve n = some occStr ∧ L.B.coord occStr = some rcStr ∧
        denoteCoord L.E L.B rcStr List.nil = some strT ∧
        litS L.E L.B s = some sT ∧
        (L.E[.nil] ⊢ sT : strT) := by
    intro L hL
    obtain ⟨⟨s, hndStr⟩,
      nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
      dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
      hkStr, hdStr, hsStr,
      hkOfList, hdOfList, hsOfList,
      hkChar, hdChar, hsChar,
      hkOfNat, hdOfNat, hsOfNat,
      hkList, hdList, hsList,
      hkNil, hdNil, hsNil,
      hkCons, hdCons, hsCons,
      hkNat, hdNat, hsNat,
      _hkZero, _hdZero, _hsZero,
      _hkSucc, _hdSucc, _hsSucc,
      hSchStr, hSchOfList, hSchChar, hSchOfNat, hSchList, hSchNil, hSchCons⟩ := hsch
    rw [hknStr] at hkStr; cases hkStr
    have hmStr : (`String : Lean.Name) ∈ fixedSpellings := by decide
    have hmOfList : (`String.ofList : Lean.Name) ∈ fixedSpellings := by decide
    have hmChar : (`Char : Lean.Name) ∈ fixedSpellings := by decide
    have hmOfNat : (`Char.ofNat : Lean.Name) ∈ fixedSpellings := by decide
    have hmList : (`List : Lean.Name) ∈ fixedSpellings := by decide
    have hmNil : (`List.nil : Lean.Name) ∈ fixedSpellings := by decide
    have hmCons : (`List.cons : Lean.Name) ∈ fixedSpellings := by decide
    have hmNat : (`Nat : Lean.Name) ∈ fixedSpellings := by decide
    obtain ⟨occStr, rcStr, hndStrP, tyStr, _, hresStr, hsupStr, hcoStr, hdenStrTy, _, hinstStr⟩ :=
      known_row_litC hL hmStr hkm.string hknStr hdStr hsStr
    obtain ⟨occOfList, rcOfList, hndOfListP, tyOfList, _, hresOfList, hsupOfList, hcoOfList, hdenOfListTy, _, hinstOfList⟩ :=
      known_row_litC hL hmOfList hkm.string_of_list hkOfList hdOfList hsOfList
    obtain ⟨occChar, rcChar, hndCharP, tyChar, _, hresChar, hsupChar, hcoChar, hdenCharTy, _, hinstChar⟩ :=
      known_row_litC hL hmChar hkm.char_ hkChar hdChar hsChar
    obtain ⟨occOfNat, rcOfNat, hndOfNatP, tyOfNat, _, hresOfNat, hsupOfNat, hcoOfNat, hdenOfNatTy, _, hinstOfNat⟩ :=
      known_row_litC hL hmOfNat hkm.char_of_nat hkOfNat hdOfNat hsOfNat
    obtain ⟨occList, rcList, hndListP, tyList, _, hresList, hsupList, hcoList, hdenListTy, _, hinstList⟩ :=
      known_row_litC hL hmList hkm.list hkList hdList hsList
    obtain ⟨occNil, rcNil, hndNilP, tyNil, _, hresNil, hsupNil, hcoNil, hdenNilTy, _, hinstNil⟩ :=
      known_row_litC hL hmNil hkm.list_nil hkNil hdNil hsNil
    obtain ⟨occCons, rcCons, hndConsP, tyCons, _, hresCons, hsupCons, hcoCons, hdenConsTy, _, hinstCons⟩ :=
      known_row_litC hL hmCons hkm.list_cons hkCons hdCons hsCons
    obtain ⟨occNat, hresNat, hsupNat⟩ :=
      resolve_known_safe hL hmNat hkm.nat hkNat hdNat hsNat
    obtain ⟨natT0, hlitNatC0, hnatAll0⟩ :=
      hL.reservedBuiltins.1 nNat dNat (hkm.nat.symm.trans hkNat) hdNat hsNat
    let ls0 : Param 0 → Level L.ps.length := Fin.elim0
    let natT : Expr L.ζ L.ps.length 0 := natT0{ls0}
    have hlitNatC : litC L.E L.B `Nat List.nil = some natT := by
      simpa [natT] using litC_instL ls0 hlitNatC0
    have hnatAll : ∀ k : Nat, ∃ t : Expr L.ζ L.ps.length 0, litN L.E L.B k = some t ∧ (L.E[.nil] ⊢ t : natT) :=
      fun k => let ⟨t0, ht0, hty0⟩ := hnatAll0 k; ⟨t0{ls0}, litN_instL ls0 ht0, hty0.instLevel ls0⟩
    have hcoNat_rc : ∃ rcNat, L.B.coord occNat = some rcNat ∧ denoteCoord L.E L.B rcNat List.nil = some natT := by
      unfold litC at hlitNatC
      rw [hsupNat] at hlitNatC
      simp only [Bind.bind, Option.bind] at hlitNatC
      cases hco : L.B.coord occNat with
      | none => simp [hco] at hlitNatC
      | some rcNat => simp only [hco] at hlitNatC; exact ⟨rcNat, rfl, hlitNatC⟩
    obtain ⟨rcNat, hcoNat, hdenNat⟩ := hcoNat_rc
    -- 1. `String : Type 0`
    have htyStrEq := decode_schemaTypeOne hL hSchStr hndStrP hdenStrTy
    have hStrLen : ([] : List (Level L.ps.length)).length = dStr.params.length := by simp [hSchStr.1]
    obtain ⟨strT, _hlitStr, hdenStr, _hstrTy⟩ := hinstStr [] hStrLen
    -- 3. `Char : Type 0`
    have htyCharEq := decode_schemaTypeOne hL hSchChar hndCharP hdenCharTy
    have hCharLen : ([] : List (Level L.ps.length)).length = dChar.params.length := by simp [hSchChar.1]
    obtain ⟨charT, hlitChar, hdenChar, hcharTy⟩ := hinstChar [] hCharLen
    rw [htyCharEq] at hcharTy
    simp only [instL_sort_eq, Level.inst_succ, Level.inst_zero] at hcharTy
    -- 5. `List.{0}`
    obtain ⟨_uL, hListParams, _, _, _, _, _⟩ := hSchList
    have hListLen : ([Level.zero] : List (Level L.ps.length)).length = dList.params.length := by
      simp [hListParams]
    obtain ⟨listT0, _hlitList0, hdenList0, _⟩ := hinstList [Level.zero] hListLen
    -- 4. `Char.ofNat : Nat → Char`
    obtain ⟨hOfNatParams, hOfNatBody⟩ := hSchOfNat
    have hOfNatLen : ([] : List (Level L.ps.length)).length = dOfNat.params.length := by
      simp [hOfNatParams]
    obtain ⟨ofNatT, hlitOfNat, _, hofNatTy⟩ := hinstOfNat [] hOfNatLen
    have hofNatTy' : L.E[.nil] ⊢ ofNatT : .forallE natT charT.wk :=
      decode_ofNat hL hresNat hcoNat hdenNat hresChar hcoChar hdenChar hndOfNatP hOfNatParams _ hdenOfNatTy hofNatTy hOfNatBody
    -- 6. `List.nil.{0} : (α : Type 0) → List.{0} α`
    obtain ⟨uN, hNilParams, hNilBody⟩ := hSchNil
    have hNilLen : ([Level.zero] : List (Level L.ps.length)).length = dNil.params.length := by
      simp [hNilParams]
    obtain ⟨nilT0, hlitNil0, _, hnilTy⟩ := hinstNil [Level.zero] hNilLen
    have hnilTy' : L.E[.nil] ⊢ nilT0 : .forallE (.sort Level.zero.succ) (.app listT0.wk (.var ⟨0, by omega⟩)) :=
      decode_nil hL hresList hcoList hdenList0 hndNilP hNilParams _ rfl hdenNilTy hnilTy hNilBody
    -- 7. `List.cons.{0} : (α : Type 0) → α → List.{0} α → List.{0} α`
    obtain ⟨uC, hConsParams, hConsBody⟩ := hSchCons
    have hConsLen : ([Level.zero] : List (Level L.ps.length)).length = dCons.params.length := by
      simp [hConsParams]
    obtain ⟨consT0, hlitCons0, _, hconsTy⟩ := hinstCons [Level.zero] hConsLen
    have hconsTy' : L.E[.nil] ⊢ consT0 :
        .forallE (.sort Level.zero.succ)
          (.forallE (.var ⟨0, by omega⟩)
            (.forallE (.app listT0.wk.wk (.var ⟨0, by omega⟩))
              (.app listT0.wk.wk.wk (.var ⟨0, by omega⟩)))) :=
      decode_cons hL hresList hcoList hdenList0 hndConsP hConsParams _ rfl hdenConsTy hconsTy hConsBody
    -- 2. `String.ofList : List.{0} Char → String`
    obtain ⟨hOfListParams, hOfListBody⟩ := hSchOfList
    have hOfListLen : ([] : List (Level L.ps.length)).length = dOfList.params.length := by
      simp [hOfListParams]
    obtain ⟨ofListT, hlitOfList, _, hofListTy⟩ := hinstOfList [] hOfListLen
    have hofListTy' : L.E[.nil] ⊢ ofListT : .forallE (.app listT0 charT) strT.wk :=
      decode_ofList hL hresList hcoList hdenList0 hresChar hcoChar hdenChar hresStr hcoStr hdenStr
        hndOfListP hOfListParams _ hdenOfListTy hofListTy hOfListBody
    -- Build `litL L.E L.B cs : List.{0} Char` by induction on `cs : List Char`
    have wk1_s : ∀ {m : Nat} (x : Expr L.ζ L.ps.length 0) (σ : Subst L.ζ L.ps.length 1 m),
        x.wk.subst σ = x.wkClosed := fun x σ => Expr.wkClosed_subst x σ
    have wk2_s : ∀ {m : Nat} (x : Expr L.ζ L.ps.length 0) (σ : Subst L.ζ L.ps.length 2 m),
        x.wk.wk.subst σ = x.wkClosed := fun x σ => Expr.wkClosed_subst x σ
    have wk3_s : ∀ {m : Nat} (x : Expr L.ζ L.ps.length 0) (σ : Subst L.ζ L.ps.length 3 m),
        x.wk.wk.wk.subst σ = x.wkClosed := fun x σ => Expr.wkClosed_subst x σ
    have hconsChar : L.E[.nil] ⊢ .app consT0 charT :
        .forallE charT (.forallE (.app listT0.wk charT.wk) (.app listT0.wk.wk charT.wk.wk)) := by
      have h1 := Defeq.app_typed hconsTy' hcharTy
      have hinst :
          (Expr.forallE (.var ⟨0, by omega⟩)
            (.forallE (.app listT0.wk.wk (.var ⟨0, by omega⟩))
              (.app listT0.wk.wk.wk (.var ⟨0, by omega⟩)))).inst charT =
          .forallE charT (.forallE (.app listT0.wk charT.wk) (.app listT0.wk.wk charT.wk.wk)) := by
        simp only [Expr.inst, Expr.subst_forallE, Expr.subst_app, Expr.subst_var, wk2_s, wk3_s, Expr.wkClosed, Subst.extend, Subst.lift]
        rfl
      rw [hinst] at h1
      exact h1
    have hlitL_typed : ∀ cs : List Char,
        ∃ lT : Expr L.ζ L.ps.length 0, litL L.E L.B cs = some lT ∧
          (L.E[.nil] ⊢ lT : .app listT0 charT) := by
      intro cs
      induction cs with
      | nil =>
        refine ⟨.app nilT0 charT, ?_, ?_⟩
        · simp [litL, hlitNil0, hlitChar]
        · have h1 := Defeq.app_typed hnilTy' hcharTy
          simp only [Expr.inst, Expr.subst_app, Expr.subst_var, wk1_s, Expr.wkClosed, Subst.extend] at h1
          have hsn : Fin.snoc (α := fun _ => Expr L.ζ L.ps.length 0)
              (Subst.id (ζ := L.ζ) (ℓ := L.ps.length) (n := 0)) charT ⟨0, by omega⟩ = charT := by
            simp [Fin.snoc]
          rwa [hsn] at h1
      | cons c rest ih =>
        obtain ⟨tl, hlitTl, htlTy⟩ := ih
        obtain ⟨nt, hlitNt, hntTy⟩ := hnatAll c.toNat
        have hchTy : L.E[.nil] ⊢ .app ofNatT nt : charT := by
          have h1 := Defeq.app_typed hofNatTy' hntTy
          simpa only [Expr.inst_wk] using h1
        have hstep1 : L.E[.nil] ⊢ .app (.app consT0 charT) (.app ofNatT nt) :
            .forallE (.app listT0 charT) (.app listT0.wk charT.wk) := by
          have h1 := Defeq.app_typed hconsChar hchTy
          simpa only [Expr.inst, Expr.subst_forallE, Expr.subst_app, wk1_s, wk2_s, Expr.wkClosed] using h1
        have hstep2 : L.E[.nil] ⊢ .app (.app (.app consT0 charT) (.app ofNatT nt)) tl :
            .app listT0 charT := by
          have h1 := Defeq.app_typed hstep1 htlTy
          simpa only [Expr.inst, Expr.subst_app, wk1_s, Expr.wkClosed] using h1
        refine ⟨.app (.app (.app consT0 charT) (.app ofNatT nt)) tl, ?_, hstep2⟩
        simp [litL, hlitCons0, hlitChar, hlitOfNat, hlitNt, hlitTl]
    obtain ⟨lT, hlitL, hlTTy⟩ := hlitL_typed s.toList
    have hsTy : L.E[.nil] ⊢ .app ofListT lT : strT := by
      have h1 := Defeq.app_typed hofListTy' hlTTy
      simpa [Expr.inst_wk] using h1
    refine ⟨s, .app ofListT lT, strT, occStr, rcStr, hndStr, hresStr, hcoStr, hdenStr, ?_, hsTy⟩
    simp [litS, hlitOfList, hlitL]
  refine ⟨hfoot, ?_, ?_⟩
  · -- Conditional `.io` clause
    intro L hL _ m Γ ρ s' hΓ _ _ hsRep _
    obtain ⟨s, sT, strT, occStr, rcStr, hndStr, hresStr, hcoStr, hdenStr, hlitS, hsTy⟩ := hbuild L hL
    cases hsRep with
    | str hnd' hlitS' =>
      rw [hndStr] at hnd'; cases hnd'
      rw [hlitS] at hlitS'; cases hlitS'
      refine ⟨.neutral .const (fun _ ha => by cases ha), strT.wkClosed,
        RepC.neutral (args' := List.nil) (.const hresStr hcoStr .nil hdenStr) rfl (fun _ hi => by cases hi),
        Defeq.wkClosed_defeq hΓ hsTy⟩
  · -- Unconditional `.full` clause
    intro _ _ L hL _ _ m Γ ρ hΓ _
    obtain ⟨s, sT, strT, occStr, rcStr, hndStr, hresStr, hcoStr, hdenStr, hlitS, hsTy⟩ := hbuild L hL
    refine ⟨.neutral .const (fun _ ha => by cases ha), sT.wkClosed, strT.wkClosed,
      .str hndStr hlitS,
      RepC.neutral (args' := List.nil) (.const hresStr hcoStr .nil hdenStr) rfl (fun _ hi => by cases hi),
      Defeq.wkClosed_defeq hΓ hsTy⟩

/-! ### 3. `convProof` (`Derives.convProof` → clean two-sided `MotiveConv`) -/

/-- Full two-sided conversion soundness for `Derives.convProof` (`SoundnessMotive`). -/
theorem sound_convProof {W : World} {g : GenContextC} {Δ : Ctx}
    {x y tx ty : CVal} {dir : Bool}
    (ihVx : SoundnessMotive W g Δ (.vtype .io x tx))
    (ihProp : SoundnessMotive W g Δ (.isProp tx true))
    (ihVy : SoundnessMotive W g Δ (.vtype .io y ty))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv tx ty))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ty tx)) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL d n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hxRep hyRep he₁ he₂
  have hLVx : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io x tx)) L :=
    hL.of_sub (fun c hc => by rcases hc with hc | hc; exact .inl hc; exact .inr (.inl hc))
  have hLVy : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io y ty)) L :=
    hL.of_sub (fun c hc => by rcases hc with hc | hc; exact .inl hc; exact .inr (.inr hc))
  have hfootTx : ∀ c, CValNames W.node tx c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c :=
    fun c hc => (ihVx.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hfootTy : ∀ c, CValNames W.node ty c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c :=
    fun c hc => (ihVy.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hLProp : WorldAgreesC W g (Form.inputNames W Δ (.isProp tx true)) L :=
    hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (.inl hc); exact hfootTx c hc)
  obtain ⟨htxB, tx', htxRep, he₁tx'⟩ := ihVx.2 L hLVx d Γ ρ e₁ hΓ hρ hloc hxB hxRep ⟨T₁, he₁⟩
  obtain ⟨htyB, ty', htyRep, he₂ty'⟩ := ihVy.2 L hLVy d Γ ρ e₂ hΓ hρ hloc hyB hyRep ⟨T₂, he₂⟩
  have ⟨u₁, htx'u₁⟩ := he₁tx'.regular
  have ⟨u₂, hty'u₂⟩ := he₂ty'.regular
  have htx'Prop : L.E[Γ] ⊢ tx' : .sort .zero :=
    ihProp L hLProp d Γ ρ tx' hΓ hρ hloc htxB htxRep ⟨u₁, htx'u₁⟩
  have htxtyEq : L.E[Γ] ⊢ tx' ≡ ty' : .sort .zero := by
    cases hdir : dir with
    | true =>
      have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv tx ty)) L :=
        hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (.inl hc); exact hfootTx c hc; exact hfootTy c hc)
      exact ihC1 hdir L hLC d Γ ρ tx' ty' (.sort .zero) (.sort u₂) hΓ hρ hloc htxB htyB htxRep htyRep htx'Prop hty'u₂
    | false =>
      have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv ty tx)) L :=
        hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (.inl hc); exact hfootTy c hc; exact hfootTx c hc)
      have hsym := ihC2 hdir L hLC d Γ ρ ty' tx' (.sort u₂) (.sort .zero) hΓ hρ hloc htyB htxB htyRep htxRep hty'u₂ htx'Prop
      exact Defeq.retype L.hE hΓ hsym.symm htx'Prop
  have he₂tx' : L.E[Γ] ⊢ e₂ : tx' := Defeq.defeqDF htxtyEq.symm he₂ty'
  have hpi : L.E[Γ] ⊢ e₁ ≡ e₂ : tx' := Defeq.proofIrrel htx'Prop he₁tx' he₂tx'
  exact Defeq.retype L.hE hΓ hpi he₁

/-! ### 4. `convStepL` & `convStepR` (`Derives.convStepL` / `Derives.convStepR` → `MotiveConv`) -/

theorem sound_convStepL {W : World} {g : GenContextC} {Δ : Ctx} {x x' y : CVal} {dir : Bool}
    (ihS : SoundnessMotive W g Δ (.step x x'))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv x' y))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv y x')) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL d n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hxRep hyRep he₁ he₂
  have hLS : WorldAgreesC W g (Form.inputNames W Δ (.step x x')) L :=
    hL.of_sub (fun c hc => by rcases hc with hc | hc; exact .inl hc; exact .inr (.inl hc))
  have hfootX' : ∀ c, CValNames W.node x' c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c :=
    fun c hc => (ihS.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  obtain ⟨hx'B, e₁', hx'Rep, hsteq⟩ := ihS.2 L hLS d Γ ρ e₁ hΓ hρ hloc hxB hxRep ⟨T₁, he₁⟩
  have hsteq' := hsteq T₁ he₁
  cases hdir : dir with
  | true =>
    have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv x' y)) L :=
      hL.mono (fun c hc => by
        rcases hc with hc | hc | hc
        · exact .ofKey (.inl hc)
        · exact hfootX' c hc
        · exact .ofKey (.inr (.inr hc)))
    have hc := ihC1 hdir L hLC d Γ ρ e₁' e₂ T₁ T₂ hΓ hρ hloc hx'B hyB hx'Rep hyRep hsteq'.right he₂
    exact hsteq'.trans hc
  | false =>
    have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv y x')) L :=
      hL.mono (fun c hc => by
        rcases hc with hc | hc | hc
        · exact .ofKey (.inl hc)
        · exact .ofKey (.inr (.inr hc))
        · exact hfootX' c hc)
    have hc := ihC2 hdir L hLC d Γ ρ e₂ e₁' T₂ T₁ hΓ hρ hloc hyB hx'B hyRep hx'Rep he₂ hsteq'.right
    exact hsteq'.trans (Defeq.retype L.hE hΓ hc.symm hsteq'.right)

theorem sound_convStepR {W : World} {g : GenContextC} {Δ : Ctx} {x y y' : CVal} {dir : Bool}
    (ihS : SoundnessMotive W g Δ (.step y y'))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv x y'))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv y' x)) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL d n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hxRep hyRep he₁ he₂
  have hLS : WorldAgreesC W g (Form.inputNames W Δ (.step y y')) L :=
    hL.of_sub (fun c hc => by rcases hc with hc | hc; exact .inl hc; exact .inr (.inr hc))
  have hfootY' : ∀ c, CValNames W.node y' c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c :=
    fun c hc => (ihS.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  obtain ⟨hy'B, e₂', hy'Rep, hsteq⟩ := ihS.2 L hLS d Γ ρ e₂ hΓ hρ hloc hyB hyRep ⟨T₂, he₂⟩
  have hsteq' := hsteq T₂ he₂
  cases hdir : dir with
  | true =>
    have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv x y')) L :=
      hL.mono (fun c hc => by
        rcases hc with hc | hc | hc
        · exact .ofKey (.inl hc)
        · exact .ofKey (.inr (.inl hc))
        · exact hfootY' c hc)
    have hc := ihC1 hdir L hLC d Γ ρ e₁ e₂' T₁ T₂ hΓ hρ hloc hxB hy'B hxRep hy'Rep he₁ hsteq'.right
    exact hc.trans (Defeq.retype L.hE hΓ hsteq'.symm hc.right)
  | false =>
    have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv y' x)) L :=
      hL.mono (fun c hc => by
        rcases hc with hc | hc | hc
        · exact .ofKey (.inl hc)
        · exact hfootY' c hc
        · exact .ofKey (.inr (.inl hc)))
    have hc := ihC2 hdir L hLC d Γ ρ e₂' e₁ T₂ T₁ hΓ hρ hloc hy'B hxB hy'Rep hxRep hsteq'.right he₁
    exact (Defeq.retype L.hE hΓ hc.symm he₁).trans (Defeq.retype L.hE hΓ hsteq'.symm (Defeq.retype L.hE hΓ hc.symm he₁).right)

end Layered.Nbe.Sound
