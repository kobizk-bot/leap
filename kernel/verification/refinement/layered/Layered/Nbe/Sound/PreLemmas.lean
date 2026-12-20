import Layered.Nbe.Rescope
import Layered.Nbe.Motives
import Metalean.Typing.Substitution
import Metalean.Typing.Map

/-!
# Pure Pre-Lemmas on `Derives` and `RepC`

Proves the pure pre-lemmas on `Layered.Nbe.Judgments` and `Layered.Nbe.Motives`:
1. `footprintClosed`: `GenKnownMatch W g → FootprintClosedProp W g` (pure induction on `Derives`).
2. `scopeIndependentInfer`: `ScopeIndependentInferProp W` (pure `ANY_SCOPE` induction on `Derives`).
3. `repC_frame`: `RepCFrameProp W` (frame invariance of `RepC` with respect to `ρ.rigid` below `d`).
4. `repC_wk`: `RepCWkProp W` (context weakening of `RepC` along `Γ ⟶ Γ.snoc D`).
5. `repC_mono_loc`: monotonicity of `RepC` under extending `ρ.loc`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)

namespace Layered.Nbe

/-! ### 1. Footprint Monotonicity and `FootprintClosedProp` -/

theorem CFootprint.mono {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop}
    (hsub : ∀ c, K₁ c → CFootprint W g K₂ c) {c : Std.U32}
    (h : CFootprint W g K₁ c) : CFootprint W g K₂ c := by
  induction h with
  | ofKey hk => exact hsub _ hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ hedge ih => exact .step ih hedge

theorem CFootprint.of_sub {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop}
    (hsub : ∀ c, K₁ c → K₂ c) {c : Std.U32}
    (h : CFootprint W g K₁ c) : CFootprint W g K₂ c :=
  h.mono (fun _ hk => .ofKey (hsub _ hk))

theorem CEnvNames.of_cell {node : Std.U32 → Option expr_ast.Node} {σ : CEnv} {i : Nat} {v c}
    (hcell : σ.cell i = some v) (hc : CValNames node v c) : CEnvNames node σ c := by
  cases σ with
  | mk s cs =>
    simp only [CEnv.cell, CEnv.cells] at hcell
    cases hget : cs[i]? with
    | none => simp [hget] at hcell
    | some opt =>
      simp [hget] at hcell
      subst hcell
      exact .cell (List.mem_of_getElem? hget) hc

theorem CEnvNames.of_restricts {node : Std.U32 → Option expr_ast.Node} {σ' σ : CEnv}
    (hres : σ'.Restricts σ) {c} (hc : CEnvNames node σ' c) : CEnvNames node σ c := by
  cases hc with
  | @cell s cs a _ hmem hva =>
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hcell' : (CEnv.mk s cs).cell i = some a := by
      simp [CEnv.cell, CEnv.cells, List.getElem?_eq_getElem hi, hget]
    exact CEnvNames.of_cell (hres.2 i a hcell') hva

theorem CEnvNames.of_push {node : Std.U32 → Option expr_ast.Node} {σ : CEnv} {a c}
    (hc : CEnvNames node (σ.push a) c) : CValNames node a c ∨ CEnvNames node σ c := by
  cases σ with
  | mk s cs =>
    cases hc with
    | cell hmem hv =>
      rcases List.mem_cons.mp hmem with h | h
      · cases h; exact Or.inl hv
      · exact Or.inr (.cell h hv)

theorem CEnvNames.empty_cells {node : Std.U32 → Option expr_ast.Node} {s c}
    (hc : CEnvNames node (CEnv.mk s List.nil) c) : False := by
  cases hc with
  | cell hmem _ => cases hmem

theorem CEnvNames.root_empty {node : Std.U32 → Option expr_ast.Node} {ps us c}
    (hc : CEnvNames node (CEnv.root ps us) c) : False :=
  CEnvNames.empty_cells hc

theorem CEnvNames.of_isRoot {node : Std.U32 → Option expr_ast.Node} {σ ps us c}
    (hr : σ.IsRoot ps us) (hc : CEnvNames node σ c) : False := by
  cases σ with | mk s cs =>
  have hnil : cs = [] := hr.1
  subst hnil
  exact CEnvNames.empty_cells hc

theorem CValNames.of_snocApp {node : Std.U32 → Option expr_ast.Node} {v a c}
    (hc : CValNames node (v.snocApp a) c) : CValNames node v c ∨ CValNames node a c := by
  cases v with
  | neutral h args =>
    cases hc with
    | neuHead hh => exact Or.inl (.neuHead hh)
    | neuSpine hmem hv =>
      rcases List.mem_append.mp hmem with h1 | h2
      · exact Or.inl (.neuSpine h1 hv)
      · cases List.mem_singleton.mp h2; exact Or.inr hv
  | _ => exact Or.inl hc

theorem CValNames.of_named {W : World} {n us v c}
    (h : W.Named n us v) (hc : CValNames W.node v c) : c = n := by
  rcases h with ⟨cls, _, rfl⟩
  cases hc with
  | neuHead hh => cases hh; rfl
  | neuSpine hmem _ => cases hmem

def TagRelNamesProp (node : Std.U32 → Option expr_ast.Node) : (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => ∀ c, CValNames node x c → CValNames node y c
  | .head => fun (x y : CHead) => ∀ c, CHeadNames node x c → CHeadNames node y c
  | .spine => fun (x y : List CVal) => ∀ c, CValListNames node x c → CValListNames node y c
  | .env => fun (x y : CEnv) => ∀ c, CEnvNames node x c → CEnvNames node y c
  | .cells => fun (x y : List (Option CVal)) =>
      ∀ c a, some a ∈ x → CValNames node a c → ∃ b, some b ∈ y ∧ CValNames node b c

theorem CValNames.of_tagRel {node : Std.U32 → Option expr_ast.Node} {fits}
    {k : TagKind} {a b : k.Code} (h : TagRel fits k a b) : TagRelNamesProp node k a b := by
  induction h with
  | neutral _ _ ihh ihs =>
    intro c hc
    cases hc with
    | neuHead h => exact .neuHead (ihh c h)
    | neuSpine hmem hv =>
      obtain ⟨b, hb, hvb⟩ := ihs c ⟨_, hmem, hv⟩
      exact .neuSpine hb hvb
  | lam _ ihe =>
    intro c hc
    cases hc with
    | lamDom h => exact .lamDom h
    | lamBody h => exact .lamBody h
    | lamEnv h => exact .lamEnv (ihe c h)
  | pi _ ihe =>
    intro c hc
    cases hc with
    | piDom h => exact .piDom h
    | piBody h => exact .piBody h
    | piEnv h => exact .piEnv (ihe c h)
  | lamType _ _ ihd ihe =>
    intro c hc
    cases hc with
    | lamTypeDom h => exact .lamTypeDom (ihd c h)
    | lamTypeBody h => exact .lamTypeBody h
    | lamTypeEnv h => exact .lamTypeEnv (ihe c h)
  | sort | nat | str | unused => intro _ hc; cases hc
  | rigid _ iht =>
    intro c hc
    cases hc with | rigid h => exact .rigid (iht c h)
  | loc _ iht =>
    intro c hc
    cases hc with
    | locTy h => exact .locTy (iht c h)
    | locVal h => exact .locVal h
  | const _ _ => intro c hc; cases hc; exact .const
  | proj _ ihr =>
    intro c hc
    cases hc with
    | projOwner => exact .projOwner
    | projRecv h => exact .projRecv (ihr c h)
  | stuck _ ihf =>
    intro c hc
    cases hc with
    | stuck h => exact .stuck (ihf c h)
  | letVal _ _ ihv iht =>
    intro c hc
    cases hc with
    | letVal h => exact .letVal (ihv c h)
    | letTy h => exact .letTy (iht c h)
  | nil => intro _ ⟨_, hm, _⟩; cases hm
  | cons _ _ iha ihr =>
    intro c ⟨v, hmem, hv⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨_, List.mem_cons_self, iha c hv⟩
    · obtain ⟨w, hw, hvw⟩ := ihr c ⟨v, hmem, hv⟩
      exact ⟨w, List.mem_cons_of_mem _ hw, hvw⟩
  | env _ ihcs =>
    intro c hc
    cases hc with
    | cell hmem hv =>
      obtain ⟨b, hb, hvb⟩ := ihcs c _ hmem hv
      exact .cell hb hvb
  | cellsNil => intro _ _ hm _; cases hm
  | none _ ihr =>
    intro c a hmem hv
    rcases List.mem_cons.mp hmem with h | h
    · cases h
    · obtain ⟨b, hb, hvb⟩ := ihr c a h hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hvb⟩
  | some _ _ iha ihr =>
    intro c a hmem hv
    rcases List.mem_cons.mp hmem with h | h
    · cases h
      exact ⟨_, List.mem_cons_self, iha c hv⟩
    · obtain ⟨b, hb, hvb⟩ := ihr c a h hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hvb⟩

theorem TagRel.symm {fits} :
    ∀ {k : TagKind} {a b : k.Code}, TagRel fits k a b → TagRel fits k b a
  | _, _, _, .neutral hh hs => .neutral (TagRel.symm hh) (TagRel.symm hs)
  | _, _, _, .lam he => .lam (TagRel.symm he)
  | _, _, _, .pi he => .pi (TagRel.symm he)
  | _, _, _, .lamType hd he => .lamType (TagRel.symm hd) (TagRel.symm he)
  | _, _, _, .sort => .sort
  | _, _, _, .nat => .nat
  | _, _, _, .str => .str
  | _, _, _, .unused => .unused
  | _, _, _, .rigid ht => .rigid (TagRel.symm ht)
  | _, _, _, .loc ht => .loc (TagRel.symm ht)
  | _, _, _, .const h₁ h₂ => .const h₂ h₁
  | _, _, _, .proj hr => .proj (TagRel.symm hr)
  | _, _, _, .stuck hf => .stuck (TagRel.symm hf)
  | _, _, _, .letVal hv ht => .letVal (TagRel.symm hv) (TagRel.symm ht)
  | _, _, _, .nil => .nil
  | _, _, _, .cons ha hr => .cons (TagRel.symm ha) (TagRel.symm hr)
  | _, _, _, .env hcs => .env (TagRel.symm hcs)
  | _, _, _, .cellsNil => .cellsNil
  | _, _, _, .none hr => .none (TagRel.symm hr)
  | _, _, _, .some ha hr => .some (TagRel.symm ha) (TagRel.symm hr)

end Layered.Nbe

namespace Layered.Nbe.Sound

private theorem fixed_mem_nat : `Nat ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_zero : `Nat.zero ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_succ : `Nat.succ ∈ fixedSpellings := by decide
private theorem fixed_mem_string : `String ∈ fixedSpellings := by decide
private theorem fixed_mem_string_of_list : `String.ofList ∈ fixedSpellings := by decide
private theorem fixed_mem_char : `Char ∈ fixedSpellings := by decide
private theorem fixed_mem_char_of_nat : `Char.ofNat ∈ fixedSpellings := by decide
private theorem fixed_mem_list_nil : `List.nil ∈ fixedSpellings := by decide
private theorem fixed_mem_list_cons : `List.cons ∈ fixedSpellings := by decide
private theorem fixed_mem_bool_true : `Bool.true ∈ fixedSpellings := by decide
private theorem fixed_mem_bool_false : `Bool.false ∈ fixedSpellings := by decide

private theorem CCtxNames_rescope {node Δ ps sc u pa c} :
    CCtxNames node (Δ.rescope ps sc u pa) c ↔ CCtxNames node Δ c := Iff.rfl

private theorem CValNames_of_natCtor {W : World} {g : GenContextC} (hkm : GenKnownMatch W g)
    {k : Nat} {v : CVal} (h : NatCtor W k v) {c} (hc : CValNames W.node v c) :
    g.Resolved c := by
  cases k with
  | zero =>
    rcases h with ⟨z, ⟨hz, _⟩, hnamed⟩
    cases CValNames.of_named hnamed hc
    exact ⟨`Nat.zero, fixed_mem_nat_zero, hkm.nat_zero ▸ hz⟩
  | succ k =>
    rcases h with ⟨s, ⟨hs, _⟩, cls, _, rfl⟩
    cases hc with
    | neuHead hh =>
      cases hh
      exact ⟨`Nat.succ, fixed_mem_nat_succ, hkm.nat_succ ▸ hs⟩
    | neuSpine hmem hv =>
      cases List.mem_singleton.mp hmem
      cases hv

private theorem CValNames_of_nativeResult {W : World} {g : GenContextC} (hkm : GenKnownMatch W g)
    {op x y r} (h : NativeResult W op x y r) {c} (hc : CValNames W.node r c) :
    g.Resolved c := by
  cases op <;> simp only [NativeResult] at h
  all_goals first
    | (subst h; cases hc)
    | (split at h
       · rcases h with ⟨b, ⟨hb, _⟩, hnamed⟩
         cases CValNames.of_named hnamed hc
         exact ⟨`Bool.true, fixed_mem_bool_true, hkm.bool_true ▸ hb⟩
       · rcases h with ⟨b, ⟨hb, _⟩, hnamed⟩
         cases CValNames.of_named hnamed hc
         exact ⟨`Bool.false, fixed_mem_bool_false, hkm.bool_false ▸ hb⟩)

/-- **Pre-Lemma 1 (`FootprintClosedProp`):** pure induction on `Derives`, requiring only
`GenKnownMatch W g` so the 14 `W.known` slots match `g`'s resolved fixed spellings. -/
theorem footprintClosed {W : World} {g : GenContextC} (hkm : GenKnownMatch W g) :
    FootprintClosedProp W g := by
  intro Δ f h
  induction h with
  | bound _ hcell =>
    intro c hc
    exact .ofKey (.inr (.inl (CEnvNames.of_cell hcell hc)))
  | @free Δ σ e i lid l h1 hloc _ =>
    intro c hc
    cases l with
    | mk idx lty lval =>
      cases hc with
      | neuHead hh =>
        cases hh with
        | locTy hty => exact .ofKey (.inl ⟨_, _, hloc, .inl hty⟩)
        | locVal hv => exact .ofKey (.inl ⟨_, _, hloc, .inr ⟨_, rfl, hv⟩⟩)
      | neuSpine hmem _ => cases hmem
  | sort _ _ hv =>
    intro c hc; subst hv; cases hc
  | const hnd _ _ hv =>
    intro c hc; subst hv
    cases hc with
    | neuHead hh => cases hh; exact .ofKey (.inr (.inr (.const hnd)))
    | neuSpine hmem _ => cases hmem
  | nat _ => intro c hc; cases hc
  | str _ => intro c hc; cases hc
  | lam hnd _ hres =>
    intro c hc
    cases hc with
    | lamDom h => exact .ofKey (.inr (.inr (.lamDom hnd h)))
    | lamBody h => exact .ofKey (.inr (.inr (.lamBody hnd h)))
    | lamEnv h => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres h)))
  | pi hnd _ hres =>
    intro c hc
    cases hc with
    | piDom h => exact .ofKey (.inr (.inr (.piDom hnd h)))
    | piBody h => exact .ofKey (.inr (.inr (.piBody hnd h)))
    | piEnv h => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres h)))
  | app hnd _ _ _ ihF ihA ihR =>
    intro c hc
    refine (ihR c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact (ihF x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appL hnd hy)))
    · exact (ihA x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appR hnd hy)))
  | letE hnd _ _ ihV ihB =>
    intro c hc
    refine (ihB c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact (ihV x hx).of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.letVal hnd hy)))
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.letBody hnd hx)))
  | proj hnd _ _ ihS ihR =>
    intro c hc
    refine (ihR c hc).mono ?_
    rintro x (hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact (ihS x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    · exact .ofKey (.inr (.inr (.projOwner hnd)))
  | beta _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .ofKey (.inr (.inr hx))
      · exact .ofKey (.inr (.inl (.lamEnv hx)))
    · exact .ofKey (.inr (.inl (.lamBody hx)))
  | stuckApp _ =>
    intro c hc
    cases hc with
    | neuHead hh => cases hh with | stuck hf => exact .ofKey (.inr (.inl hf))
    | neuSpine hmem hv => cases List.mem_singleton.mp hmem; exact .ofKey (.inr (.inr hv))
  | neutralApp _ =>
    intro c hc
    cases hc with
    | neuHead hh => exact .ofKey (.inr (.inl (.neuHead hh)))
    | neuSpine hmem hv =>
      rcases List.mem_append.mp hmem with h1 | h2
      · exact .ofKey (.inr (.inl (.neuSpine h1 hv)))
      · cases List.mem_singleton.mp h2; exact .ofKey (.inr (.inr hv))
  | applySpineNil =>
    intro c hc; exact .ofKey (.inr (.inl hc))
  | applySpineCons _ _ ih1 ih2 =>
    intro c hc
    refine (ih2 c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · exact (ih1 x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr ⟨_, List.mem_cons_self, hy⟩))
    · exact .ofKey (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩))
  | ctorProjNever _ _ _ hget _ =>
    intro c hc
    exact .ofKey (.inr (.inl (.neuSpine (List.mem_of_getElem? hget) hc)))
  | ctorProjChecked _ _ _ hget _ _ _ _ =>
    intro c hc
    exact .ofKey (.inr (.inl (.neuSpine (List.mem_of_getElem? hget) hc)))
  | neutralProj _ =>
    intro c hc
    cases hc with
    | neuHead hh =>
      cases hh with
      | projOwner => exact .ofKey (.inr (.inr rfl))
      | projRecv hr => exact .ofKey (.inr (.inl hr))
    | neuSpine hmem _ => cases hmem
  | strProj _ _ _ ih1 ih2 ih3 =>
    intro c hc
    refine (ih3 c hc).mono ?_
    rintro x (hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · refine (ih2 x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ih1 y hy).of_sub (fun z hz => by
          rcases hz with hz | hz
          · exact .inl hz
          · exact .inr (.inl hz))
    · exact .ofKey (.inr (.inr rfl))
  | strNil hch hni _ _ _ hchN hniN _ _ ihA _ =>
    intro c hc
    refine (ihA c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · cases CValNames.of_named hniN hx
      exact .ofSpelling ⟨`List.nil, fixed_mem_list_nil, hkm.list_nil ▸ hni.1⟩
    · cases CValNames.of_named hchN hx
      exact .ofSpelling ⟨`Char, fixed_mem_char, hkm.char_ ▸ hch.1⟩
  | strCons _ hch hco hcn hchN hcoN hcnN _ _ _ _ _ ihL ih1 ih2 ih3 ih4 _ =>
    intro c hc
    refine (ih4 c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ih3 x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · refine (ih1 y hy).mono ?_
        rintro z (hz | hz | hz)
        · exact .ofKey (.inl hz)
        · cases CValNames.of_named hcoN hz
          exact .ofSpelling ⟨`List.cons, fixed_mem_list_cons, hkm.list_cons ▸ hco.1⟩
        · cases CValNames.of_named hchN hz
          exact .ofSpelling ⟨`Char, fixed_mem_char, hkm.char_ ▸ hch.1⟩
      · refine (ih2 y hy).mono ?_
        rintro z (hz | hz | hz)
        · exact .ofKey (.inl hz)
        · cases CValNames.of_named hcnN hz
          exact .ofSpelling ⟨`Char.ofNat, fixed_mem_char_of_nat, hkm.char_of_nat ▸ hcn.1⟩
        · cases hz
    · exact ihL x hx
  | strCtor _ _ hwrap holN _ ihL ihA =>
    intro c hc
    refine (ihA c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · cases CValNames.of_named holN hx
      exact .ofSpelling ⟨`String.ofList, fixed_mem_string_of_list, hkm.string_of_list ▸ hwrap.1⟩
    · exact (ihL x hx).of_sub (fun y hy => by rcases hy with hy | hy; exact .inl hy; cases hy)
  | stringIO hst hstN _ =>
    intro c hc
    cases CValNames.of_named hstN hc
    exact .ofSpelling ⟨`String, fixed_mem_string, hkm.string ▸ hst.1⟩
  | stringFullSchema hst hstN _ =>
    intro c hc
    cases CValNames.of_named hstN hc
    exact .ofSpelling ⟨`String, fixed_mem_string, hkm.string ▸ hst.1⟩
  | whnfRefl => intro c hc; exact .ofKey (.inr hc)
  | whnfStep _ _ ih1 ih2 =>
    intro c hc
    refine (ih2 c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · exact ih1 x hx
  | stepLocal _ _ hloc ihE ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihE x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (CEnvNames.empty_cells hy).elim
      · exact .ofKey (.inl ⟨_, _, hloc, .inr ⟨_, rfl, hy⟩⟩)
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | stepLet _ ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.neuHead (.letVal hx)))
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | stepProj _ _ _ ihW ihP ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihP x hx).mono ?_
      rintro y (hy | hy | rfl)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.neuHead (.projRecv hz)))
      · exact .ofKey (.inr (.neuHead .projOwner))
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | stepNative _ _ _ _ _ hnat _ _ =>
    intro c hc
    exact .ofSpelling (CValNames_of_nativeResult hkm hnat hc)
  | stepSucc _ _ _ _ _ _ _ => intro c hc; cases hc
  | stepDelta hdecl hkind hsafe _ hroot _ _ ihE ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihE x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (CEnvNames.of_isRoot hroot hy).elim
      · exact .step (.ofKey (.inr (.neuHead .const))) (.defVal hdecl hsafe hkind hy)
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | @stepIota Δ n us args d np ni nm nmin rules k induct m0 m1 m2 m3 c0 cus cargs
      rule cd cparent cparams fields σ₀ rhs res hdecl hkind _ hm0 _ _ _ _ hrule _ _ _ _ _ hroot _ _
      ihK ihE ihW ihL _ ihRhs ihS =>
    intro c hc
    have hRec : CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) res)) n :=
      .ofKey (.inr (.neuHead .const))
    have hInd : CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) res)) induct :=
      .step hRec (.recInduct hdecl hkind)
    have hRuleMem : rule ∈ rules.val := List.mem_of_find?_eq_some hrule
    have hCargs : ∀ a ∈ cargs, ∀ y, CValNames W.node a y →
        CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) res)) y := by
      intro a ha y hy
      refine (ihL y (.neuSpine ha hy)).mono ?_
      rintro z (hz | hz)
      · exact .ofKey (.inl hz)
      · refine (ihW z hz).mono ?_
        rintro w (hw | hw)
        · exact .ofKey (.inl hw)
        · refine (ihE w hw).mono ?_
          rintro u (hu | rfl | hu)
          · exact .ofKey (.inl hu)
          · exact hInd
          · refine (ihK u hu).mono ?_
            rintro q (hq | rfl | hq)
            · exact .ofKey (.inl hq)
            · exact hInd
            · exact .ofKey (.inr (.neuSpine (List.mem_of_getElem? hm0) hq))
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihRhs x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (CEnvNames.of_isRoot hroot hy).elim
      · exact .step hRec (.recRuleRhs hdecl hkind hRuleMem hy)
    · rcases List.mem_append.mp hv with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_take hv1) hxv))
        · exact hCargs v (List.mem_of_mem_drop hv2) x hxv
      · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_drop hv3) hxv))
  | @stepQuot Δ n us cls args m0 mc mus x0 x1 rep f r1 r _ _ hm0 _ _ hf _ _ _ ihW _ ihA ihS =>
    intro c hc
    have hRep : ∀ y, CValNames W.node rep y →
        CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us cls) args) r)) y := by
      intro y hy
      refine (ihW y (.neuSpine (by simp) hy)).mono ?_
      rintro z (hz | hz)
      · exact .ofKey (.inl hz)
      · exact .ofKey (.inr (.neuSpine (List.mem_of_getElem? hm0) hz))
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihA x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact .ofKey (.inr (.neuSpine (List.mem_of_getElem? hf) hy))
      · exact hRep y hy
    · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_drop hv) hxv))
  | iotaPlain => intro c hc; exact .ofKey (.inr (.inr hc))
  | iotaKLike _ ih => exact ih
  | etaSame => intro c hc; exact .ofKey (.inr (.inr hc))
  | etaExpand _ _ ih => exact ih
  | litSame => intro c hc; exact .ofKey (.inr hc)
  | litNat hnc =>
    intro c hc; exact .ofSpelling (CValNames_of_natCtor hkm hnc hc)
  | litStr _ _ ih1 ih2 =>
    intro c hc
    refine (ih2 c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · exact ih1 x hx
  | kCtor _ _ hi _ hdecl hkind hhead hnamed _ _ _ _ ihV ihW ihS _ _ _ =>
    intro c hc
    subst hi
    have hCtorMem : _ ∈ _ := List.mem_of_head? hhead
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · cases CValNames.of_named hnamed hx
      exact .step (.ofKey (.inr (.inl rfl))) (.indCtor hdecl hkind hCtorMem)
    · refine (ihW x (.neuSpine (List.mem_of_mem_take hv) hxv)).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihV y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  | structEta _ _ _ _ _ hdecl hkind _ hctor _ _ _ hnamed _ _ ihV ihW _ ihS ihF =>
    intro c hc
    have hCtorMem : _ ∈ _ := List.mem_of_getElem? hctor
    refine (ihF c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inr hx))
    · exact .ofKey (.inr (.inl rfl))
    · refine (ihS x hx).mono ?_
      rintro y (hy | hy | ⟨v, hv, hyv⟩)
      · exact .ofKey (.inl hy)
      · cases CValNames.of_named hnamed hy
        exact .step (.ofKey (.inr (.inl rfl))) (.indCtor hdecl hkind hCtorMem)
      · refine (ihW y (.neuSpine (List.mem_of_mem_take hv) hyv)).mono ?_
        rintro z (hz | hz)
        · exact .ofKey (.inl hz)
        · exact (ihV z hz).of_sub (fun w hw => by
            rcases hw with hw | hw
            · exact .inl (CCtxNames_rescope.mp hw)
            · exact .inr (.inr hw))
  | etaFieldsDone => intro c hc; exact .ofKey (.inr (.inr (.inr hc)))
  | etaFieldsNext _ _ _ _ ihP ihA ihN =>
    intro c hc
    refine (ihN c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · refine (ihA x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact .ofKey (.inr (.inr (.inr hy)))
      · exact (ihP y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | rfl
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.inl rfl)))
  | instManyNil => intro c hc; exact .ofKey (.inr (.inl hc))
  | instManyCons _ _ _ _ ihW ihI ihM =>
    intro c hc
    refine (ihM c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
      · exact .ofKey (.inr (.inr ⟨_, List.mem_cons_self, hy⟩))
    · exact .ofKey (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩))
  | majorPremise _ _ _ _ _ ihC ihM ihW ihD =>
    intro c hc
    refine (ihD c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · refine (ihM y hy).mono ?_
        rintro z (hz | hz | hz)
        · exact .ofKey (.inl hz)
        · exact (ihC z hz).of_sub (fun w hw => by
            rcases hw with hw | rfl; exact .inl hw; exact .inr (.inl rfl))
        · exact .ofKey (.inr (.inr hz))
  | domLam _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.lamEnv hx)
      · exact .inr (.lamDom hx))
  | domPi _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.piEnv hx)
      · exact .inr (.piDom hx))
  | domLamType => intro c hc; exact .ofKey (.inr (.lamTypeDom hc))
  | constType hdecl _ hroot _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact (CEnvNames.of_isRoot hroot hx).elim
    · exact .step (.ofKey (.inr rfl)) (.ty hdecl hx)
  | headRigid => intro c hc; exact .ofKey (.inr (.rigid hc))
  | headLoc => intro c hc; exact .ofKey (.inr (.locTy hc))
  | headConst _ _ _ _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr .const)
  | headProj _ _ ihV ihP =>
    intro c hc
    refine (ihP c hc).mono ?_
    rintro x (hx | hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.projRecv hx))
    · exact (ihV x hx).of_sub (fun y hy => by
        rcases hy with hy | hy; exact .inl hy; exact .inr (.projRecv hy))
    · exact .ofKey (.inr .projOwner)
  | headStuck _ ihV =>
    intro c hc
    exact (ihV c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl hx; exact .inr (.stuck hx))
  | headLet => intro c hc; exact .ofKey (.inr (.letTy hc))
  | inferBound _ hcell _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl hx; exact .inr (.inl (CEnvNames.of_cell hcell hx)))
  | inferFree _ hloc _ =>
    intro c hc; exact .ofKey (.inl ⟨_, _, hloc, .inl hc⟩)
  | inferSort _ _ _ => intro c hc; cases hc
  | inferConst hnd _ _ _ _ _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
  | inferNat _ hres hnamed =>
    intro c hc
    cases CValNames.of_named hnamed hc
    exact .ofSpelling ⟨`Nat, fixed_mem_nat, hkm.nat ▸ hres.1⟩
  | inferStr _ _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; cases hx)
  | appIOUses hnd _ _ _ _ _ ihF ihW ihA ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · exact (ihA x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appR hnd hy)))
  | appIOAvoids hnd _ _ _ _ _ ihF ihW ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · cases hx
  | appFullUses hnd _ _ _ _ _ _ _ _ _ ihF ihW _ _ _ _ ihA ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · exact (ihA x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appR hnd hy)))
  | appFullAvoids hnd _ _ _ _ _ _ _ _ _ ihF ihW _ _ _ _ ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · cases hx
  | appFullLamClosed hnd hlam _ _ _ _ _ _ _ _ _ _ _ _ ihD ihB _ _ _ =>
    intro c hc
    refine (ihB c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · cases hx with
        | neuHead hh =>
          cases hh with
          | rigid hd =>
            exact (ihD x hd).of_sub (fun y hy => by
              rcases hy with hy | hy | hy
              · exact .inl hy
              · exact .inr (.inl hy)
              · exact .inr (.inr (.appL hnd (.lamDom hlam hy))))
        | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.appL hnd (.lamBody hlam hx))))
  | inferAgree _ hres _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl (CEnvNames.of_restricts hres hx))
      · exact .inr (.inr hx))
  | lamIO hnd _ _ hres ihD =>
    intro c hc
    cases hc with
    | lamTypeDom hd =>
      exact (ihD c hd).of_sub (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
        · exact .inr (.inr (.lamDom hnd hx)))
    | lamTypeBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
    | lamTypeEnv he => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres he)))
  | lamFull hnd _ _ _ _ _ _ _ hres _ _ ihD _ =>
    intro c hc
    cases hc with
    | lamTypeDom hd =>
      exact (ihD c hd).of_sub (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
        · exact .inr (.inr (.lamDom hnd hx)))
    | lamTypeBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
    | lamTypeEnv he => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres he)))
  | inferPi _ _ _ _ _ _ _ _ _ _ _ _ _ => intro c hc; cases hc
  | letIO hnd _ _ ihV ihB =>
    intro c hc
    refine (ihB c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact (ihV x hx).of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.letVal hnd hy)))
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.letBody hnd hx)))
  | letFull (wrapped := wrapped) hnd _ _ _ _ _ _ _ _ _ _ _ ihEvT _ _ ihV ihB =>
    intro c hc
    refine (ihB c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · cases wrapped with
        | false =>
          exact (ihV x hx).of_sub (fun y hy => by
            rcases hy with hy | hy | hy
            · exact .inl hy
            · exact .inr (.inl hy)
            · exact .inr (.inr (.letVal hnd hy)))
        | true =>
          cases hx with
          | neuHead hh =>
            cases hh with
            | letVal hv =>
              exact (ihV x hv).of_sub (fun y hy => by
                rcases hy with hy | hy | hy
                · exact .inl hy
                · exact .inr (.inl hy)
                · exact .inr (.inr (.letVal hnd hy)))
            | letTy ht =>
              exact (ihEvT x ht).of_sub (fun y hy => by
                rcases hy with hy | hy | hy
                · exact .inl hy
                · exact .inr (.inl hy)
                · exact .inr (.inr (.letTy hnd hy)))
          | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.letBody hnd hx)))
  | inferProj hnd _ _ _ ihS ihV ihP =>
    intro c hc
    refine (ihP c hc).mono ?_
    rintro x (hx | hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact (ihV x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    · exact (ihS x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    · exact .ofKey (.inr (.inr (.projOwner hnd)))
  | ioOfFull _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl (CCtxNames_rescope.mp hx); exact .inr hx)
  | vSortIO => intro c hc; cases hc
  | vSortFull _ => intro c hc; cases hc
  | vNat hres hnamed =>
    intro c hc
    cases CValNames.of_named hnamed hc
    exact .ofSpelling ⟨`Nat, fixed_mem_nat, hkm.nat ▸ hres.1⟩
  | vStr _ ih => exact ih
  | vLamIO _ ih =>
    intro c hc
    cases hc with
    | lamTypeDom hd => exact ih c hd
    | lamTypeBody hb => exact .ofKey (.inr (.lamBody hb))
    | lamTypeEnv he => exact .ofKey (.inr (.lamEnv he))
  | vLamFull _ _ _ _ _ _ _ _ ihD _ =>
    intro c hc
    cases hc with
    | lamTypeDom hd => exact ihD c hd
    | lamTypeBody hb => exact .ofKey (.inr (.lamBody hb))
    | lamTypeEnv he => exact .ofKey (.inr (.lamEnv he))
  | vPiIO _ _ _ => intro c hc; cases hc
  | vPiFull _ _ _ _ _ _ _ _ _ _ _ _ => intro c hc; cases hc
  | vLamTypeFull _ _ _ _ _ _ _ _ _ _ _ _ => intro c hc; cases hc
  | vNeutral _ _ ihH ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · cases hx with
      | neuHead hh => exact .ofKey (.inr (.neuHead hh))
      | neuSpine hm _ => cases hm
    · exact (ihH x hx).of_sub (fun y hy => by
        rcases hy with hy | hy; exact .inl hy; exact .inr (.neuHead hy))
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | vtypeVariant htv _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx
      · exact .inl hx
      · exact .inr (CValNames.of_tagRel (TagRel.symm htv) x hx))
  | vtypeIOOfFull _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl (CCtxNames_rescope.mp hx); exact .inr hx)
  | spineNil => intro c hc; exact .ofKey (.inr (.inr (.inl hc)))
  | spineAppIO _ _ _ _ ihW ihI ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · rcases CValNames.of_snocApp hx with hx | hx
      · exact .ofKey (.inr (.inl hx))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hx⟩)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inl hz)))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hy⟩)))
    · exact .ofKey (.inr (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩)))
  | spineAppFull _ _ _ _ _ _ _ _ ihW _ _ _ _ ihI ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · rcases CValNames.of_snocApp hx with hx | hx
      · exact .ofKey (.inr (.inl hx))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hx⟩)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inl hz)))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hy⟩)))
    · exact .ofKey (.inr (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩)))
  | instPi _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .ofKey (.inr (.inr hx))
      · exact .ofKey (.inr (.inl (.piEnv hx)))
    · exact .ofKey (.inr (.inl (.piBody hx)))
  | instLamType _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .ofKey (.inr (.inr hx))
      · exact .ofKey (.inr (.inl (.lamTypeEnv hx)))
    · exact .ofKey (.inr (.inl (.lamTypeBody hx)))
  | projType _ hdecl _ hkind hctors _ _ _ _ _ _ _ _ _ ihW _ ihC ihM ihF ihW2 ihD _ =>
    intro c hc
    refine (ihD c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW2 x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · refine (ihF y hy).mono ?_
        rintro z (hz | hz | rfl | hz)
        · exact .ofKey (.inl hz)
        · exact .ofKey (.inr (.inl hz))
        · exact .ofKey (.inr (.inr (.inr rfl)))
        · refine (ihM z hz).mono ?_
          rintro w (hw | hw | ⟨v, hv, hwv⟩)
          · exact .ofKey (.inl hw)
          · refine (ihC w hw).mono ?_
            rintro q (hq | rfl)
            · exact .ofKey (.inl hq)
            · exact .step (.ofKey (.inr (.inr (.inr rfl)))) (.indCtor hdecl hkind (by rw [hctors]; exact List.mem_cons_self))
          · refine (ihW w (.neuSpine (List.mem_of_mem_take hv) hwv)).mono ?_
            rintro q (hq | hq)
            · exact .ofKey (.inl hq)
            · exact .ofKey (.inr (.inr (.inl hq)))
  | projFieldsDone => intro c hc; exact .ofKey (.inr (.inr (.inr hc)))
  | projFieldsUses _ _ _ _ _ _ _ _ ihW _ _ ihP ihI ihN =>
    intro c hc
    refine (ihN c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inr hz)))
      · exact (ihP y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | rfl
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.inl rfl)))
  | projFieldsAvoids _ _ _ _ _ _ ihW ihI ihN =>
    intro c hc
    refine (ihN c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inr hz)))
      · cases hy
  | _ => intro _ hc; cases hc

/-! ### 2. Pure `ANY_SCOPE` Scope-Independence (`ScopeIndependentInferProp`) -/

/-- **Pre-Lemma 2 (`ScopeIndependentInferProp`):** pure `ANY_SCOPE` scope-independence
on `Derives` (follows immediately from `derives_rescope_aux` in `Layered.Nbe.Rescope`). -/
theorem scopeIndependentInfer {W : World} : ScopeIndependentInferProp W := by
  intro Δ σ e τ ps sc u p hu _ _ hmono hd
  exact derives_rescope_aux hd ps sc u p ⟨hu, hmono⟩

/-! ### 3. Frame Invariance (`RepCFrameProp`) and Context Weakening (`RepCWkProp`) of `RepC` -/

theorem CHeadRep_frame_and_RepC_frame {W : World} {L : LogicalWorld} {d : Nat} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ₁ ρ₂ : VarMap L.ζ L.ps.length n}
    (hloc : ρ₁.loc = ρ₂.loc)
    (hagree : ∀ lvl < d, ρ₁.rigid lvl = ρ₂.rigid lvl) :
    (∀ {h e}, CHeadRep W L Γ ρ₁ h e → h.Below d → CHeadRep W L Γ ρ₂ h e) ∧
    (∀ {v e}, RepC W L Γ ρ₁ v e → v.Below d → RepC W L Γ ρ₂ v e) := by
  have mutual_ind :
      ∀ {h e}, CHeadRep W L Γ ρ₁ h e → h.Below d → CHeadRep W L Γ ρ₂ h e := by
    intro h e hr hb
    -- Prove both mutually via `CHeadRep.rec` / `RepC.rec`
    exact (by
      refine @CHeadRep.rec W L n Γ ρ₁
        (fun h e _ => h.Below d → CHeadRep W L Γ ρ₂ h e)
        (fun v e _ => v.Below d → RepC W L Γ ρ₂ v e)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h e hr hb
      · intro lvl ty x hβ _ ih hb
        cases hb with
        | rigid hlt hty => exact .rigid (hagree lvl hlt ▸ hβ) (ih hty)
      · intro lid idx ty val e₀ T₀ hγ _ heT ih hb
        cases hb with
        | loc hty => exact .loc (hloc ▸ hγ) (ih hty) heT
      · intro cname us cls occ rc ls t h1 h2 h3 h4 _
        exact .const h1 h2 h3 h4
      · intro ι η owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec
          h1 h2 h3 h4 hlt h5 _ h6 h7 h8 h9 ih hb
        cases hb with | proj hrb => exact .proj h1 h2 h3 h4 hlt h5 (ih hrb) h6 h7 h8 h9
      · intro fn e _ ih hb
        cases hb with | stuck hfb => exact .stuck (ih hfb)
      · intro v ty e T _ _ heT ihv iht hb
        cases hb with | letVal hvb htb => exact .letVal (ihv hvb) (iht htb) heT
      · intro u lv h1 _; exact .sort h1
      · intro k t h1 _; exact .nat h1
      · intro e s t h1 h2 _; exact .str h1 h2
      · intro h args h' args' _ hlen _ ihh iha hb
        cases hb with
        | neutral hhb hab =>
          exact .neutral (ihh hhb) hlen (fun i hi => iha i hi (hab _ (List.getElem_mem hi)))
      · intro dom body σ ps₀ hnd₀ k m Ξ φ ls sub d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih hb
        cases hb with
        | lam hσ =>
          refine .lam vals h1 h2 (hloc ▸ hfm) hcb h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 hp5 h6 hp6
          cases hσ with
          | @mk s cs hcells =>
            have hc := h3 i hi hsupp
            simp only [CEnv.cell, CEnv.cells] at hc
            cases hget : cs[i]? with
            | none => simp [hget] at hc
            | some opt =>
              simp [hget] at hc; subst hc
              exact hcells _ (List.mem_of_getElem? hget)
      · intro dom body σ ps₀ hnd₀ k m Ξ φ ls sub d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih hb
        cases hb with
        | pi hσ =>
          refine .pi vals h1 h2 (hloc ▸ hfm) hcb h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 hp5 h6 hp6
          cases hσ with
          | @mk s cs hcells =>
            have hc := h3 i hi hsupp
            simp only [CEnv.cell, CEnv.cells] at hc
            cases hget : cs[i]? with
            | none => simp [hget] at hc
            | some opt =>
              simp [hget] at hc; subst hc
              exact hcells _ (List.mem_of_getElem? hget)
      · intro dom body σ ps₀ hnd₀ k m' Ξ' φ ls sub D b B vals _ h1 h2 hfm hcb h3 _ h5 hp5 h6 ihd ih hb
        cases hb with
        | lamType hdb hσ =>
          refine .lamType vals (ihd hdb) h1 h2 (hloc ▸ hfm) hcb h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 hp5 h6
          cases hσ with
          | @mk s cs hcells =>
            have hc := h3 i hi hsupp
            simp only [CEnv.cell, CEnv.cells] at hc
            cases hget : cs[i]? with
            | none => simp [hget] at hc
            | some opt =>
              simp [hget] at hc; subst hc
              exact hcells _ (List.mem_of_getElem? hget))
  refine ⟨mutual_ind, ?_⟩
  intro v e hr hb
  refine @RepC.rec W L n Γ ρ₁
    (fun h e _ => h.Below d → CHeadRep W L Γ ρ₂ h e)
    (fun v e _ => v.Below d → RepC W L Γ ρ₂ v e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v e hr hb
  · intro lvl ty x hβ _ ih hb
    cases hb with
    | rigid hlt hty => exact .rigid (hagree lvl hlt ▸ hβ) (ih hty)
  · intro lid idx ty val e₀ T₀ hγ _ heT ih hb
    cases hb with
    | loc hty => exact .loc (hloc ▸ hγ) (ih hty) heT
  · intro cname us cls occ rc ls t h1 h2 h3 h4 _
    exact .const h1 h2 h3 h4
  · intro ι η owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec
      h1 h2 h3 h4 hlt h5 _ h6 h7 h8 h9 ih hb
    cases hb with | proj hrb => exact .proj h1 h2 h3 h4 hlt h5 (ih hrb) h6 h7 h8 h9
  · intro fn e _ ih hb
    cases hb with | stuck hfb => exact .stuck (ih hfb)
  · intro v ty e T _ _ heT ihv iht hb
    cases hb with | letVal hvb htb => exact .letVal (ihv hvb) (iht htb) heT
  · intro u lv h1 _; exact .sort h1
  · intro k t h1 _; exact .nat h1
  · intro e s t h1 h2 _; exact .str h1 h2
  · intro h args h' args' _ hlen _ ihh iha hb
    cases hb with
    | neutral hhb hab =>
      exact .neutral (ihh hhb) hlen (fun i hi => iha i hi (hab _ (List.getElem_mem hi)))
  · intro dom body σ ps₀ hnd₀ k m Ξ φ ls sub d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih hb
    cases hb with
    | lam hσ =>
      refine .lam vals h1 h2 (hloc ▸ hfm) hcb h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 hp5 h6 hp6
      cases hσ with
      | @mk s cs hcells =>
        have hc := h3 i hi hsupp
        simp only [CEnv.cell, CEnv.cells] at hc
        cases hget : cs[i]? with
        | none => simp [hget] at hc
        | some opt =>
          simp [hget] at hc; subst hc
          exact hcells _ (List.mem_of_getElem? hget)
  · intro dom body σ ps₀ hnd₀ k m Ξ φ ls sub d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih hb
    cases hb with
    | pi hσ =>
      refine .pi vals h1 h2 (hloc ▸ hfm) hcb h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 hp5 h6 hp6
      cases hσ with
      | @mk s cs hcells =>
        have hc := h3 i hi hsupp
        simp only [CEnv.cell, CEnv.cells] at hc
        cases hget : cs[i]? with
        | none => simp [hget] at hc
        | some opt =>
          simp [hget] at hc; subst hc
          exact hcells _ (List.mem_of_getElem? hget)
  · intro dom body σ ps₀ hnd₀ k m' Ξ' φ ls sub D b B vals _ h1 h2 hfm hcb h3 _ h5 hp5 h6 ihd ih hb
    cases hb with
    | lamType hdb hσ =>
      refine .lamType vals (ihd hdb) h1 h2 (hloc ▸ hfm) hcb h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 hp5 h6
      cases hσ with
      | @mk s cs hcells =>
        have hc := h3 i hi hsupp
        simp only [CEnv.cell, CEnv.cells] at hc
        cases hget : cs[i]? with
        | none => simp [hget] at hc
        | some opt =>
          simp [hget] at hc; subst hc
          exact hcells _ (List.mem_of_getElem? hget)

/-- **Pre-Lemma 3 (`RepCFrameProp`):** reading a `CVal` with `v.Below d` depends on `ρ.rigid`
only at levels `< d` (with `ρ.loc` fixed). -/
theorem repC_frame {W : World} : RepCFrameProp W :=
  fun _ _ _ _ _ _ _ _ hb hloc hagree hr => (CHeadRep_frame_and_RepC_frame hloc hagree).2 hr hb

private theorem canonicalProjTerm_wk {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive Metalean.Checker.Value.PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) :
    (Metalean.Checker.Value.canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj).wk =
      Metalean.Checker.Value.canonicalProjTerm E η ηU s c hi ls v (fun p => (ps p).wk) fieldIdx maj.wk := by
  simpa [Expr.wk, Expr.wkFrom] using
    Metalean.Checker.Value.canonicalProjTerm_rename E η ηU s c hi (Ren.wkFrom n) ls v ps fieldIdx maj

private theorem subst_wk_eq {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ k) (sub : Subst ζ ℓ k n) :
    (e.subst sub).wk = e.subst (fun v => (sub v).wk) := by
  rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]
  rfl

private theorem subst_lift_wk_eq {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1)) (sub : Subst ζ ℓ k n) :
    (e.subst sub.lift).wkFrom n = e.subst (Subst.lift (fun v => (sub v).wk)) := by
  rw [Expr.wkFrom, Expr.subst_rename]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp [Subst.rename, Subst.lift, Ren.wkFrom]
  | cast w =>
    have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
    simp only [Subst.rename, Subst.lift, hw, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1
    funext x
    ext
    simp [Ren.comp, Ren.wkFrom, show x.val < n by omega]

private theorem defeq_wk_snoc {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {D₀ D : Expr ζ ℓ n} {e B : Expr ζ ℓ (n + 1)}
    (hty : E[Γ.snoc D₀] ⊢ e : B) :
    E[(Γ.snoc D).snoc D₀.wk] ⊢ e.wkFrom n : B.wkFrom n :=
  Defeq.wkFrom Γ (.snoc .nil D₀) D hty

private theorem applyArgs_wk {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) :
    (applyArgs h args).wk = applyArgs h.wk (args.map Expr.wk) := by
  induction args generalizing h with
  | nil => rfl
  | cons a args ih =>
    have h1 := ih (.app h a)
    change (applyArgs (.app h a) args).wk = applyArgs (Expr.app h a).wk (args.map Expr.wk)
    exact h1

/-- **Pre-Lemma 4 (`RepCWkProp`):** extending `Γ` to `Γ.snoc D` and lifting `ρ` preserves
`RepC`. -/
theorem repC_wk {W : World} : RepCWkProp W := by
  intro L n Γ D ρ v e hr
  have hfm_wk : ∀ {k} {φ : Std.U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n},
      FreeMapSound ρ.loc φ sub → FreeMapSound ρ.wk.loc φ (fun w => (sub w).wk) := by
    intro k φ sub hfm fv w hφ
    simp [VarMap.wk, hfm fv w hφ]
  refine @RepC.rec W L n Γ ρ
    (fun h e _ => CHeadRep W L (Γ.snoc D) ρ.wk h e.wk)
    (fun v e _ => RepC W L (Γ.snoc D) ρ.wk v e.wk)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v e hr
  · intro lvl ty x hβ _ ih
    have hren : Ren.wkFrom n x = x.castSucc := by
      ext; simp [Ren.wkFrom, show x.val < n by omega]
    have hget : (Γ.snoc D).get x.castSucc = (Γ.get x).wk := by
      simp [Ctx.get, show x.val ≠ n by omega]
    change CHeadRep W L (Γ.snoc D) ρ.wk (.rigid lvl ty) (.var (Ren.wkFrom n x))
    rw [hren]
    exact .rigid (by simp [VarMap.wk, hβ]) (hget ▸ ih)
  · intro lid idx ty val e₀ T₀ hγ _ heT ih
    exact .loc (by simp [VarMap.wk, hγ]) ih (heT.wk D)
  · intro cname us cls occ rc ls t h1 h2 h3 h4
    exact CHeadRep.const h1 h2 h3 h4
  · intro ι η owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec
      h1 h2 h3 h4 hlt h5 _ h6 h7 h8 h9 ih
    rw [canonicalProjTerm_wk]
    have h6' : L.E[Γ.snoc D] ⊢ recv'.wk : .ind η sSort ls (fun p => (ps_raw p).wk) hi.elim := by
      have hw := Defeq.wk D h6
      have hind : (fun i => Expr.wkFrom n (hi.elim i : Expr L.ζ L.ps.length n)) = hi.elim :=
        funext fun i => hi.elim i
      simpa [Expr.wk, Expr.wkFrom_ind, hind] using hw
    exact .proj h1 h2 h3 h4 hlt h5 ih h6' h7 h8 h9
  · intro _ _ _ ih; exact .stuck ih
  · intro _ _ _ _ _ _ heT ihv iht; exact .letVal ihv iht (heT.wk D)
  · intro u lv h1; exact .sort h1
  · intro k t h1; exact RepC.nat h1
  · intro e s t h1 h2; exact RepC.str h1 h2
  · intro h args h' args' _ hlen _ ihh iha
    rw [applyArgs_wk]
    exact .neutral ihh (by simpa using hlen) (fun i hi => by simpa using iha i hi)
  · intro dom body σ ps₀ hnd₀ k m Ξ φ ls sub d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih
    have het : Metalean.Checker.Value.EnvTyped L.E (Γ.snoc D) (fun v => (sub v).wk) := fun v =>
      let ⟨T, hT⟩ := h2 v; ⟨T.wk, Defeq.wk D hT⟩
    rw [Expr.wk, Expr.wkFrom_lam (Nat.le_refl n), ← Expr.wk, subst_wk_eq, subst_lift_wk_eq]
    exact RepC.lam vals h1 het (hfm_wk hfm) hcb h3 (fun i hi hs => ih i hi hs) h5 hp5 h6 hp6
  · intro dom body σ ps₀ hnd₀ k m Ξ φ ls sub d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih
    have het : Metalean.Checker.Value.EnvTyped L.E (Γ.snoc D) (fun v => (sub v).wk) := fun v =>
      let ⟨T, hT⟩ := h2 v; ⟨T.wk, Defeq.wk D hT⟩
    rw [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), ← Expr.wk, subst_wk_eq, subst_lift_wk_eq]
    exact RepC.pi vals h1 het (hfm_wk hfm) hcb h3 (fun i hi hs => ih i hi hs) h5 hp5 h6 hp6
  · intro dom body σ ps₀ hnd₀ k m' Ξ' φ ls sub D₀ b B vals _ h1 h2 hfm hcb h3 _ h5 hp5 h6 ihd ih
    have het : Metalean.Checker.Value.EnvTyped L.E (Γ.snoc D) (fun v => (sub v).wk) := fun v =>
      let ⟨T, hT⟩ := h2 v; ⟨T.wk, Defeq.wk D hT⟩
    have h6' := defeq_wk_snoc (D := D) h6
    rw [subst_lift_wk_eq] at h6'
    rw [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), ← Expr.wk]
    exact RepC.lamType vals ihd h1 het (hfm_wk hfm) hcb h3 (fun i hi hs => ih i hi hs) h5 hp5 h6'

/-- Monotonicity of `CHeadRep` and `RepC` under extending `ρ.loc` while keeping `ρ.rigid` fixed. -/
theorem CHeadRep_mono_loc_and_RepC_mono_loc {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ₁ ρ₂ : VarMap L.ζ L.ps.length n}
    (hrigid : ρ₁.rigid = ρ₂.rigid)
    (hloc : ∀ idx e, ρ₁.loc idx = some e → ρ₂.loc idx = some e) :
    (∀ {h e}, CHeadRep W L Γ ρ₁ h e → CHeadRep W L Γ ρ₂ h e) ∧
    (∀ {v e}, RepC W L Γ ρ₁ v e → RepC W L Γ ρ₂ v e) := by
  have hfm_mono : ∀ {k} {φ : Std.U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n},
      FreeMapSound ρ₁.loc φ sub → FreeMapSound ρ₂.loc φ sub := by
    intro _ _ sub hfm fv w hφ
    exact hloc fv.val (sub w) (hfm fv w hφ)
  constructor
  · intro h e hr
    refine @CHeadRep.rec W L n Γ ρ₁
      (fun h e _ => CHeadRep W L Γ ρ₂ h e)
      (fun v e _ => RepC W L Γ ρ₂ v e)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h e hr
    · intro lvl ty x hβ _ ih; exact .rigid (hrigid ▸ hβ) ih
    · intro lid idx ty val e₀ T₀ hγ _ heT ih; exact .loc (hloc idx e₀ hγ) ih heT
    · intro _ _ _ _ _ _ _ h1 h2 h3 h4; exact .const h1 h2 h3 h4
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 hlt h5 _ h6 h7 h8 h9 ih
      exact .proj h1 h2 h3 h4 hlt h5 ih h6 h7 h8 h9
    · intro _ _ _ ih; exact .stuck ih
    · intro _ _ _ _ _ _ heT ihv iht; exact .letVal ihv iht heT
    · intro _ _ h1; exact .sort h1
    · intro _ _ h1; exact .nat h1
    · intro _ _ _ h1 h2; exact .str h1 h2
    · intro _ _ _ _ _ hlen _ ihh iha; exact .neutral ihh hlen iha
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih
      exact .lam vals h1 h2 (hfm_mono hfm) hcb h3 ih h5 hp5 h6 hp6
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih
      exact .pi vals h1 h2 (hfm_mono hfm) hcb h3 ih h5 hp5 h6 hp6
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ vals _ h1 h2 hfm hcb h3 _ h5 hp5 h6 ihd ih
      exact .lamType vals ihd h1 h2 (hfm_mono hfm) hcb h3 ih h5 hp5 h6
  · intro v e hr
    refine @RepC.rec W L n Γ ρ₁
      (fun h e _ => CHeadRep W L Γ ρ₂ h e)
      (fun v e _ => RepC W L Γ ρ₂ v e)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v e hr
    · intro lvl ty x hβ _ ih; exact .rigid (hrigid ▸ hβ) ih
    · intro lid idx ty val e₀ T₀ hγ _ heT ih; exact .loc (hloc idx e₀ hγ) ih heT
    · intro _ _ _ _ _ _ _ h1 h2 h3 h4; exact .const h1 h2 h3 h4
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 hlt h5 _ h6 h7 h8 h9 ih
      exact .proj h1 h2 h3 h4 hlt h5 ih h6 h7 h8 h9
    · intro _ _ _ ih; exact .stuck ih
    · intro _ _ _ _ _ _ heT ihv iht; exact .letVal ihv iht heT
    · intro _ _ h1; exact .sort h1
    · intro _ _ h1; exact .nat h1
    · intro _ _ _ h1 h2; exact .str h1 h2
    · intro _ _ _ _ _ hlen _ ihh iha; exact .neutral ihh hlen iha
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih
      exact .lam vals h1 h2 (hfm_mono hfm) hcb h3 ih h5 hp5 h6 hp6
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih
      exact .pi vals h1 h2 (hfm_mono hfm) hcb h3 ih h5 hp5 h6 hp6
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ vals _ h1 h2 hfm hcb h3 _ h5 hp5 h6 ihd ih
      exact .lamType vals ihd h1 h2 (hfm_mono hfm) hcb h3 ih h5 hp5 h6

theorem repC_mono_loc {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ₁ ρ₂ : VarMap L.ζ L.ps.length n}
    (hrigid : ρ₁.rigid = ρ₂.rigid)
    (hloc : ∀ idx e, ρ₁.loc idx = some e → ρ₂.loc idx = some e)
    {v : CVal} {e : Expr L.ζ L.ps.length n}
    (hr : RepC W L Γ ρ₁ v e) : RepC W L Γ ρ₂ v e :=
  (CHeadRep_mono_loc_and_RepC_mono_loc hrigid hloc).2 hr

end Layered.Nbe.Sound
