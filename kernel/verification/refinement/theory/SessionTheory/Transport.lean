module

public import SessionTheory.Reading
public import SessionTheory.HeadsMap
public import SessionTheory.SigsEmb

/-!
# Table extensions and coordinate transport

`TableExt B₀ B₁ ext`: `B₁` extends `B₀` along an environment prefix, keeping every resolution,
coordinate, supported spelling and decoration (`TableExt`, `denoteCoord_map`).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-- `B₁` extends `B₀` along `ext`. -/
structure TableExt {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (B₀ : BindingTable H E₀ pre₀) (B₁ : BindingTable H E₁ pre₁)
    (ext : E₀.as ⟶ E₁.as) : Prop where
  pre_sigs : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs ext.sigs
  resolve_mono : ∀ n occ, B₀.resolve n = some occ → B₁.resolve n = some occ
  coord_mono : ∀ occ rc₀, B₀.coord occ = some rc₀ → B₁.coord occ = some (rc₀.map ext.sigs)
  support_mono : ∀ sp occ, B₀.support sp = some occ → B₁.support sp = some occ
  indDecor_mono : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (d : IndBlockDecor E₀ η),
    B₀.indDecor η = some d → B₁.indDecor (η.map ext.sigs) = some (d.map ext)

section Map

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
  {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
  {B₀ : BindingTable H E₀ pre₀} {B₁ : BindingTable H E₁ pre₁}
  {ext : E₀.as ⟶ E₁.as}

theorem denoteCoord_map (hext : TableExt B₀ B₁ ext)
    {ℓ : Nat} {rc : RoleCoord (ζ := ζ₀)} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (hden : denoteCoord E₀ B₀ rc us = some t) :
    denoteCoord E₁ B₁ (rc.map ext.sigs) us = some (t.map ext.sigs) := by
  cases rc with
  | const ck nl η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    exact ⟨ls, hls, rfl⟩
  | ind η s =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    refine ⟨ls, hls, ?_⟩
    rw [← HeadSpec.term_map, indHeadSpec_map ext]
  | ctor η s c =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hden ⊢
    obtain ⟨d, hd, ls, hls, rfl⟩ := hden
    refine ⟨d.map ext, hext.indDecor_mono η d hd, ls, hls, ?_⟩
    rw [← HeadSpec.term_map, ctorHeadSpec_map ext, Ctx.map_instL]
    rfl
  | @recr ι η s =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff] at hden ⊢
    obtain ⟨d, hd, hrest⟩ := hden
    refine ⟨d.map ext, hext.indDecor_mono η d hd, ?_⟩
    change (if d.onlyProp then _ else _) = _ at hrest ⊢
    split at hrest
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrest ⊢
      obtain ⟨ls, hls, rfl⟩ := hrest
      refine ⟨ls, hls, ?_⟩
      rw [← HeadSpec.term_map, recrHeadSpecWithPerm_map ext]
    · rename_i hop
      have hfalse : d.onlyProp = false := by cases h : d.onlyProp <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      cases us with
      | nil => cases hrest
      | cons l rest =>
        cases hls : listToFinFun rest ι.nlevels with
        | none => simp [hls] at hrest
        | some ls =>
          simp only [hls, Option.bind_some, pure, Option.some.injEq] at hrest ⊢
          rw [← hrest, ← HeadSpec.term_map, recrHeadSpecWithPerm_map ext]
  | quotTy η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .type us hH, HeadSpec.term_map _ _⟩
  | quotMk η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .mk us hH, HeadSpec.term_map _ _⟩
  | quotLift η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .lift us hH, HeadSpec.term_map _ _⟩
  | quotInd η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .ind us hH, HeadSpec.term_map _ _⟩

end Map

theorem srcFieldUsed_map_iff {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    (ext : E₀.as ⟶ E₁.as) {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    (dec : IndBlockDecor E₀ η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (j : Nat) :
    SrcFieldUsed (dec.map ext) sSort c j ↔ SrcFieldUsed dec sSort c j := by
  constructor <;> rintro ⟨k, hk, hjk, hm⟩
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map] at hm
    rwa [tele_entry_map, Expr.mentions_map] at hm
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map]
    rwa [tele_entry_map, Expr.mentions_map]

theorem propProjTelescopeOK_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (ext : E₀.as ⟶ E₁.as) (hpre : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs ext.sigs)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ℓ : Nat} {ls : Fin ι.nlevels → Level ℓ} {dec : IndBlockDecor E₀ η} {field : Nat}
    (hok : PropProjTelescopeOK E₀ (pre := pre₀) η sSort c hi ls dec field) :
    PropProjTelescopeOK E₁ (pre := pre₁) (η.map ext.sigs) sSort c hi ls (dec.map ext) field := by
  intro j hjf hjt hused
  obtain ⟨vj, hgp⟩ := hok j hjf hjt ((srcFieldUsed_map_iff ext dec sSort c j).mp hused)
  refine ⟨vj, ?_⟩
  have hgp' := hgp.map ext
  rw [head_map_trans, ← hpre] at hgp'
  exact hgp'

end Leap.SessionTheory
