module

public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Map

/-!
# General Environment Homomorphisms (`EnvMap`), Order-Preserving Embeddings (`SigsEmb` / `EnvSub`),
and `DefeqR.mapHead`

Provides the shared structural foundation for:
- **Part II (Footprint / Dependency-Closure Theorem):** order-preserving thinning `SigsEmb` /
  `EnvSub` (dropping unkept entries such as `sorryAx` from the middle of an environment while
  preserving declaration order), and
- **Part I (M4 Artifact Replay):** arbitrary signature-preserving environment homomorphisms
  `EnvMap E₁ E₂ ρ` along a general `ρ : HeadRen ζ₁ ζ₂` (handling reordered independent imports
  `A; B` vs `B; A` where no order-preserving `SigsEmb` exists).

Key results:
- `Field.mapHead`, `RecField.mapHead`, `AuxCtor.mapHead`, `AuxSort.mapHead`, `Ctor.mapHead`,
  `Inductive.mapHead`, `Entry.mapHead` with identity, composition, and `Prefix`-compatibility laws;
- `EnvMap E₁ E₂ r`, `HeadRuleSet.MapsToHeadRen K₁ r K₂`, `DefeqR.mapHead`, `Defeq.mapHead`,
  `DefeqNoRec.mapHead`, `TypeEqR.mapHead`, `TeleWFR.mapHead`, `InductiveBlockWF.mapHead`,
  `EntryWF.mapHead`;
- `SigsEmb ζ' ζ`, `SigsEmb.toHeadRen`, `EnvSub E' E ι`,
  `EnvSub.toEnvMap`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Metalean

namespace Layered.Check

/-! ### 1. `mapHead` on `Expr`, `Ctx`, `Inductive`, and `Entry` -/

section SyntaxMapHead

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {ℓ ℓ' n m a b nfields arity : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} {target : ι.SortIdx}
  {csig : CtorSig ι.nsorts ι.nnested} {sig : Sig}

@[simp] theorem expr_wkClosed_mapHead (r : HeadRen ζ₁ ζ₂) (e : Expr ζ₁ ℓ 0) :
    (e.wkClosed (n := n)).mapHead r = (e.mapHead r).wkClosed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Expr.wkClosed, Expr.mapHead_wk, ih, Expr.wkClosed]

@[simp] theorem expr_isVar_mapHead (r : HeadRen ζ₁ ζ₂) (e : Expr ζ₁ ℓ n) :
    (e.mapHead r).isVar = e.isVar := by
  cases e <;> rfl

theorem expr_mapHead_instSelf {sig₀ : Sig} (r : HeadRen ζ₁ ζ₂) (η₁ : Head ζ₁ sig₀)
    (e : Expr (ζ₁.snoc sig₀) ℓ n) :
    (e.instSelf η₁).mapHead r = (e.mapHead (r.liftSelf sig₀)).instSelf (r.apply η₁) := by
  rw [Expr.instSelf, Expr.instSelf, Expr.mapHead_comp, Expr.mapHead_comp,
    HeadRen.install_comp_liftSelf]

theorem ctx_mapHead_instSelf {sig₀ : Sig} (r : HeadRen ζ₁ ζ₂) (η₁ : Head ζ₁ sig₀)
    (Γ : Ctx (ζ₁.snoc sig₀) ℓ a b) :
    (Γ.instSelf η₁).mapHead r = (Γ.mapHead (r.liftSelf sig₀)).instSelf (r.apply η₁) := by
  rw [Ctx.instSelf, Ctx.instSelf, Ctx.mapHead_comp, Ctx.mapHead_comp,
    HeadRen.install_comp_liftSelf]

@[simp] theorem ctx_get_mapHead (r : HeadRen ζ₁ ζ₂) (Γ : Ctx ζ₁ ℓ 0 n) (v : Var n) :
    (Γ.mapHead r).get v = (Γ.get v).mapHead r := by
  induction Γ with
  | nil => exact Fin.elim0 v
  | snoc Γ t ih =>
    cases v using Fin.lastCases with
    | last => simp [Ctx.get]
    | cast v =>
      rw [Ctx.mapHead_snoc, Ctx.get_snoc _ _ _ (by simp [Nat.ne_of_lt v.isLt]),
        Ctx.get_snoc _ _ _ (by simp [Nat.ne_of_lt v.isLt]), Expr.mapHead_wk]
      exact congrArg Expr.wk (ih v)

@[simp] theorem ctx_entry_mapHead (r : HeadRen ζ₁ ζ₂) {p : Nat} (Γ : Ctx ζ₁ ℓ a b)
    (ha : a ≤ p) (hb : p < b) :
    (Γ.mapHead r).entry ha hb = (Γ.entry ha hb).mapHead r := by
  induction Γ with
  | nil => omega
  | snoc Γ t ih =>
    rename_i d
    by_cases hp : p = d
    · subst hp; simp [Ctx.entry]
    · simp only [Ctx.mapHead_snoc, Ctx.entry, hp, ↓reduceDIte]
      exact ih (by omega)

@[simp] theorem expr_apps_mapHead (r : HeadRen ζ₁ ζ₂) {k : Nat}
    (e : Expr ζ₁ ℓ n) (xs : Fin k → Expr ζ₁ ℓ n) :
    (e.apps xs).mapHead r = (e.mapHead r).apps (fun i => (xs i).mapHead r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Expr.apps, Fin.foldl_succ_last, Expr.mapHead]
    exact congrArg (Expr.app · _) (ih fun i => xs i.castSucc)

@[simp] theorem expr_boundVars_mapHead (r : HeadRen ζ₁ ζ₂) (base count shift : Nat) (i : Fin count) :
    (Expr.boundVars (ζ := ζ₁) (ℓ := ℓ) base count shift i).mapHead r =
      Expr.boundVars (ζ := ζ₂) (ℓ := ℓ) base count shift i := rfl

@[simp] theorem ctx_proj_mapHead (r : HeadRen ζ₁ ζ₂) {k : Nat} (Γ : Ctx ζ₁ ℓ a (a + k))
    (i : Fin k) :
    (Γ.mapHead r).proj i = (Γ.proj i).mapHead r := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases Γ with
    | snoc Γ t =>
      cases i using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [Ctx.mapHead_snoc, Ctx.proj, Fin.val_castSucc, Nat.ne_of_lt j.isLt, ↓reduceDIte]
        exact ih Γ j

@[simp] theorem ctx_castEnd_mapHead (r : HeadRen ζ₁ ζ₂) {b' : Nat} (h : b = b')
    (Γ : Ctx ζ₁ ℓ a b) :
    Ctx.mapHead r (Γ.castEnd h) = (Γ.mapHead r).castEnd h := by
  subst h; rfl

theorem fin_append_mapHead (r : HeadRen ζ₁ ζ₂) {p q : Nat}
    (f : Fin p → Expr ζ₁ ℓ n) (g : Fin q → Expr ζ₁ ℓ n) :
    (fun v : Fin (p + q) => (Fin.append f g v).mapHead r) =
      Fin.append (fun i => (f i).mapHead r) (fun j => (g j).mapHead r) := by
  funext v; cases v using Fin.addCases <;> simp [Fin.append]

@[simp] theorem expr_inst_mapHead (r : HeadRen ζ₁ ζ₂) (e : Expr ζ₁ ℓ (n + 1)) (v : Expr ζ₁ ℓ n) :
    (e.inst v).mapHead r = (e.mapHead r).inst (v.mapHead r) := by
  simp only [Expr.inst, Expr.mapHead_subst]
  congr 1; funext w; cases w using Fin.lastCases <;> simp [Subst.extend, Subst.id]

@[simp] theorem subst_liftN_mapHead (r : HeadRen ζ₁ ζ₂) (k : Nat) (σ : Subst ζ₁ ℓ m n)
    (v : Var (m + k)) :
    (σ.liftN k v).mapHead r = Subst.liftN (fun w => (σ w).mapHead r) k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases v using Fin.lastCases with
    | last => simp [Subst.liftN]
    | cast v =>
      rw [Subst.liftN, Subst.lift_castSucc, Expr.mapHead_wk, ih v, Subst.liftN, Subst.lift_castSucc]

@[simp] theorem ctx_pi_mapHead (r : HeadRen ζ₁ ζ₂) (e : Expr ζ₁ ℓ b) (Γ : Ctx ζ₁ ℓ a b) :
    (Γ.pi e).mapHead r = (Γ.mapHead r).pi (e.mapHead r) := by
  induction Γ with
  | nil => rfl
  | snoc Γ t ih => exact ih (.forallE t e)

@[simp] theorem ctx_lam_mapHead (r : HeadRen ζ₁ ζ₂) (e : Expr ζ₁ ℓ b) (Γ : Ctx ζ₁ ℓ a b) :
    (Γ.lam e).mapHead r = (Γ.mapHead r).lam (e.mapHead r) := by
  induction Γ with
  | nil => rfl
  | snoc Γ t ih => exact ih (.lam t e)

@[simp] theorem ctx_ofTypes_mapHead (r : HeadRen ζ₁ ζ₂) {k : Nat}
    (types : Fin k → Expr ζ₁ ℓ n) :
    (Ctx.ofTypes types).mapHead r = Ctx.ofTypes (fun i => (types i).mapHead r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Ctx.ofTypes, Ctx.mapHead_snoc, Expr.mapHead_wkN]
    exact congrArg (Tele.snoc · _) (ih fun i => types i.castSucc)

/-- Head-renaming action on `Field`. -/
def fieldMapHead (r : HeadRen ζ₁ ζ₂) (fd : Field ζ₁ ι nfields) : Field ζ₂ ι nfields where
  type := fd.type.mapHead r
  level := fd.level

@[simp] theorem fieldMapHead_id (fd : Field ζ ι nfields) :
    fieldMapHead HeadRen.id fd = fd := by
  cases fd; simp [fieldMapHead]

@[simp] theorem fieldMapHead_comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂)
    (fd : Field ζ₁ ι nfields) :
    fieldMapHead r₂ (fieldMapHead r₁ fd) = fieldMapHead (r₂.comp r₁) fd := by
  cases fd; simp [fieldMapHead]

theorem field_map_eq_mapHead (pre : ζ₁ ⟶ ζ₂) (fd : Field ζ₁ ι nfields) :
    fd.map pre = fieldMapHead pre.toHeadRen fd := by
  cases fd
  simp [Field.map, fieldMapHead, Expr.map_eq_mapHead]

/-- Head-renaming action on `RecField`. -/
def recFieldMapHead (r : HeadRen ζ₁ ζ₂) (fd : RecField ζ₁ ι nfields arity target) :
    RecField ζ₂ ι nfields arity target where
  tele := fd.tele.mapHead r
  indices i := (fd.indices i).mapHead (r.liftSelf (.inductive ι))
  indices_noSelf i := (fd.indices_noSelf i).mapHead_liftSelf r

@[simp] theorem recFieldMapHead_id (fd : RecField ζ ι nfields arity target) :
    recFieldMapHead HeadRen.id fd = fd := by
  cases fd; simp [recFieldMapHead]

@[simp] theorem recFieldMapHead_comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂)
    (fd : RecField ζ₁ ι nfields arity target) :
    recFieldMapHead r₂ (recFieldMapHead r₁ fd) = recFieldMapHead (r₂.comp r₁) fd := by
  cases fd; simp [recFieldMapHead, HeadRen.liftSelf_comp]

theorem recField_map_eq_mapHead (pre : ζ₁ ⟶ ζ₂) (fd : RecField ζ₁ ι nfields arity target) :
    fd.map pre = recFieldMapHead pre.toHeadRen fd := by
  cases fd; simp [RecField.map, recFieldMapHead, Ctx.map_eq_mapHead]

/-- Head-renaming action on `AuxCtor`. -/
def auxCtorMapHead {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    (r : HeadRen ζ₁ ζ₂) (ac : AuxCtor ζ₁ ι a asig) : AuxCtor ζ₂ ι a asig where
  ihTele f := (ac.ihTele f).mapHead (r.liftSelf (.inductive ι))
  ihIndices f i := (ac.ihIndices f i).mapHead (r.liftSelf (.inductive ι))
  ihTele_noSelf f := Ctx.noSelfCtorRecr_mapHead_liftSelf r (ac.ihTele_noSelf f)
  ihIndices_noSelf f i := (ac.ihIndices_noSelf f i).mapHead_liftSelf r

@[simp] theorem auxCtorMapHead_id {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    (ac : AuxCtor ζ ι a asig) :
    auxCtorMapHead HeadRen.id ac = ac := by
  cases ac; simp [auxCtorMapHead]

@[simp] theorem auxCtorMapHead_comp {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂) (ac : AuxCtor ζ₁ ι a asig) :
    auxCtorMapHead r₂ (auxCtorMapHead r₁ ac) = auxCtorMapHead (r₂.comp r₁) ac := by
  cases ac; simp [auxCtorMapHead, HeadRen.liftSelf_comp]

/-- Head-renaming action on `AuxSort`. -/
def auxSortMapHead {a : Fin ι.nnested} (r : HeadRen ζ₁ ζ₂) (aux : AuxSort ζ₁ ι a) :
    AuxSort ζ₂ ι a where
  containerSig := aux.containerSig
  head := r.apply aux.head
  sort := aux.sort
  nindices_eq := aux.nindices_eq
  nctors_eq := aux.nctors_eq
  ctorArity_eq := aux.ctorArity_eq
  levels := aux.levels
  params p := (aux.params p).mapHead (r.liftSelf (.inductive ι))
  params_noSelf p := (aux.params_noSelf p).mapHead_liftSelf r
  ctors c := auxCtorMapHead r (aux.ctors c)

@[simp] theorem auxSortMapHead_id {a : Fin ι.nnested} (aux : AuxSort ζ ι a) :
    auxSortMapHead HeadRen.id aux = aux := by
  cases aux; simp [auxSortMapHead]

@[simp] theorem auxSortMapHead_comp {a : Fin ι.nnested}
    (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂) (aux : AuxSort ζ₁ ι a) :
    auxSortMapHead r₂ (auxSortMapHead r₁ aux) = auxSortMapHead (r₂.comp r₁) aux := by
  cases aux; simp [auxSortMapHead, HeadRen.liftSelf_comp]

theorem auxSort_map_eq_mapHead {a : Fin ι.nnested} (pre : ζ₁ ⟶ ζ₂) (aux : AuxSort ζ₁ ι a) :
    aux.map pre = auxSortMapHead pre.toHeadRen aux := by
  cases aux; rfl

/-- Head-renaming action on `Ctor`. -/
def ctorMapHead (r : HeadRen ζ₁ ζ₂) (ctor : Ctor ζ₁ ι s csig) : Ctor ζ₂ ι s csig where
  ordinary f := fieldMapHead r (ctor.ordinary f)
  recursive f := recFieldMapHead r (ctor.recursive f)
  targetIndices i := (ctor.targetIndices i).mapHead r

@[simp] theorem ctorMapHead_id (ctor : Ctor ζ ι s csig) :
    ctorMapHead HeadRen.id ctor = ctor := by
  cases ctor; simp [ctorMapHead]

@[simp] theorem ctorMapHead_comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂)
    (ctor : Ctor ζ₁ ι s csig) :
    ctorMapHead r₂ (ctorMapHead r₁ ctor) = ctorMapHead (r₂.comp r₁) ctor := by
  cases ctor; simp [ctorMapHead]

theorem ctor_map_eq_mapHead (pre : ζ₁ ⟶ ζ₂) (ctor : Ctor ζ₁ ι s csig) :
    ctor.map pre = ctorMapHead pre.toHeadRen ctor := by
  cases ctor
  simp only [Ctor.map, ctorMapHead, Ctor.mk.injEq]
  exact ⟨funext fun f => field_map_eq_mapHead pre _,
    funext fun f => recField_map_eq_mapHead pre _,
    funext fun i => Expr.map_eq_mapHead pre _⟩

/-- Head-renaming action on `Inductive`. -/
def inductiveMapHead (r : HeadRen ζ₁ ζ₂) (I : Inductive ζ₁ ι) : Inductive ζ₂ ι where
  params := I.params.mapHead r
  indices s := (I.indices s).mapHead r
  level := I.level
  ctors s c := ctorMapHead r (I.ctors s c)
  auxSorts a := auxSortMapHead r (I.auxSorts a)

@[simp] theorem inductiveMapHead_id (I : Inductive ζ ι) :
    inductiveMapHead HeadRen.id I = I := by
  cases I; simp [inductiveMapHead]

@[simp] theorem inductiveMapHead_comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂)
    (I : Inductive ζ₁ ι) :
    inductiveMapHead r₂ (inductiveMapHead r₁ I) = inductiveMapHead (r₂.comp r₁) I := by
  cases I; simp [inductiveMapHead]

theorem inductive_map_eq_mapHead (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι) :
    I.map pre = inductiveMapHead pre.toHeadRen I := by
  cases I
  simp only [Inductive.map, inductiveMapHead, Inductive.mk.injEq]
  exact ⟨Ctx.map_eq_mapHead pre _, funext fun s => Ctx.map_eq_mapHead pre _, trivial,
    funext fun s => funext fun c => ctor_map_eq_mapHead pre _,
    funext fun a => auxSort_map_eq_mapHead pre _⟩

/-- Head-renaming action on `Entry`. -/
def entryMapHead (r : HeadRen ζ₁ ζ₂) : Entry ζ₁ sig → Entry ζ₂ sig
  | .axiom t => .axiom (t.mapHead r)
  | .opaque t => .opaque (t.mapHead r)
  | .def t e => .def (t.mapHead r) (e.mapHead r)
  | .inductive I => .inductive (inductiveMapHead r I)
  | .quot η => .quot (r.apply η)

@[simp] theorem entryMapHead_id (e : Entry ζ sig) : entryMapHead HeadRen.id e = e := by
  cases e <;> simp [entryMapHead]

@[simp] theorem entryMapHead_comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂) (e : Entry ζ₁ sig) :
    entryMapHead r₂ (entryMapHead r₁ e) = entryMapHead (r₂.comp r₁) e := by
  cases e <;> simp [entryMapHead]

theorem entry_map_eq_mapHead (pre : ζ₁ ⟶ ζ₂) (e : Entry ζ₁ sig) :
    e.map pre = entryMapHead pre.toHeadRen e := by
  cases e with
  | «axiom» t => simp [Entry.map, entryMapHead, Expr.map_eq_mapHead]
  | «opaque» t => simp [Entry.map, entryMapHead, Expr.map_eq_mapHead]
  | «def» t v => simp [Entry.map, entryMapHead, Expr.map_eq_mapHead]
  | «inductive» I => simp [Entry.map, entryMapHead, inductive_map_eq_mapHead]
  | quot η => rfl

@[simp] theorem entryMapHead_constType {kind : ConstKind} {nlevels : Nat}
    (r : HeadRen ζ₁ ζ₂) (e : Entry ζ₁ (.const kind nlevels)) :
    (entryMapHead r e).constType = e.constType.mapHead r := by
  cases e <;> rfl

@[simp] theorem entryMapHead_defValue {nlevels : Nat}
    (r : HeadRen ζ₁ ζ₂) (e : Entry ζ₁ (.const .def nlevels)) :
    (entryMapHead r e).defValue = e.defValue.mapHead r := by
  cases e; rfl

@[simp] theorem entryMapHead_block (r : HeadRen ζ₁ ζ₂) (e : Entry ζ₁ (.inductive ι)) :
    (entryMapHead r e).block = inductiveMapHead r e.block := by
  cases e; rfl

@[simp] theorem entryMapHead_eqHead (r : HeadRen ζ₁ ζ₂) (e : Entry ζ₁ .quot) :
    (entryMapHead r e).eqHead = r.apply e.eqHead := by
  cases e; rfl

end SyntaxMapHead

/-! ### 2. `EnvMap`, `HeadRuleSet.MapsToHeadRen`, `SigsEmb`, and `EnvSub` -/

/-- Arbitrary signature-preserving environment homomorphism along `r : HeadRen ζ₁ ζ₂`:
every head in `E₁` maps to a head in `E₂` with the exact head-renamed entry (not required to
preserve declaration order). -/
def EnvMap {ζ₁ ζ₂ : Sigs} (E₁ : Env ζ₁) (E₂ : Env ζ₂) (r : HeadRen ζ₁ ζ₂) : Prop :=
  ∀ {sig : Sig} (η : Head ζ₁ sig), E₂.get (r.apply η) = entryMapHead r (E₁.get η)

namespace EnvMap

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}

theorem id : EnvMap E E HeadRen.id := fun η => by simp

theorem comp {r₂ : HeadRen ζ₂ ζ₃} {r₁ : HeadRen ζ₁ ζ₂}
    (h₂ : EnvMap E₂ E₃ r₂) (h₁ : EnvMap E₁ E₂ r₁) : EnvMap E₁ E₃ (r₂.comp r₁) := by
  intro sig η
  simp only [HeadRen.comp_apply]
  rw [h₂, h₁, entryMapHead_comp]

theorem ofPrefix (pre : E₁.as ⟶ E₂.as) : EnvMap E₁ E₂ pre.sigs.toHeadRen := by
  intro sig η
  change E₂.get (η.map pre.sigs) = entryMapHead pre.sigs.toHeadRen (E₁.get η)
  rw [Env.get_map pre η, entry_map_eq_mapHead]

theorem step_right {sig : Sig} {e : Entry ζ₂ sig} {r : HeadRen ζ₁ ζ₂}
    (h : EnvMap E₁ E₂ r) :
    EnvMap E₁ (E₂.snoc e) ((Sigs.Prefix.step .refl).toHeadRen.comp r) :=
  EnvMap.comp (ofPrefix (.step .refl)) h

theorem snoc {sig : Sig} {e₁ : Entry ζ₁ sig} {e₂ : Entry ζ₂ sig} {r : HeadRen ζ₁ ζ₂}
    (h : EnvMap E₁ E₂ r) (he : e₂ = entryMapHead r e₁) :
    EnvMap (E₁.snoc e₁) (E₂.snoc e₂) (r.liftSelf sig) := by
  intro sig' η
  have hcomm : (Sigs.Prefix.step (sig := sig) .refl).toHeadRen.comp r =
      (r.liftSelf sig).comp (Sigs.Prefix.step (sig := sig) .refl).toHeadRen := by
    ext _ _; rfl
  cases η with
  | here =>
    simp only [HeadRen.liftSelf_here, Env.get, he, entry_map_eq_mapHead, entryMapHead_comp, hcomm]
  | there η₀ =>
    simp only [HeadRen.liftSelf_there, Env.get, entry_map_eq_mapHead, h η₀, entryMapHead_comp, hcomm]

theorem get_constType {kind : ConstKind} {nlevels : Nat} {r : HeadRen ζ₁ ζ₂}
    (h : EnvMap E₁ E₂ r) (η : Head ζ₁ (.const kind nlevels)) :
    (E₂.get (r.apply η)).constType = (E₁.get η).constType.mapHead r := by
  rw [h η, entryMapHead_constType]

theorem get_defValue {nlevels : Nat} {r : HeadRen ζ₁ ζ₂}
    (h : EnvMap E₁ E₂ r) (η : Head ζ₁ (.const .def nlevels)) :
    (E₂.get (r.apply η)).defValue = (E₁.get η).defValue.mapHead r := by
  rw [h η, entryMapHead_defValue]

theorem get_block {ι : IndSig} {r : HeadRen ζ₁ ζ₂}
    (h : EnvMap E₁ E₂ r) (η : Head ζ₁ (.inductive ι)) :
    (E₂.get (r.apply η)).block = inductiveMapHead r (E₁.get η).block := by
  rw [h η, entryMapHead_block]

theorem get_eqHead {r : HeadRen ζ₁ ζ₂}
    (h : EnvMap E₁ E₂ r) (η : Head ζ₁ .quot) :
    (E₂.get (r.apply η)).eqHead = r.apply (E₁.get η).eqHead := by
  rw [h η, entryMapHead_eqHead]

end EnvMap

/-- Compatibility of head-rule sets along an arbitrary `HeadRen`. -/
def MapsToHeadRen {ζ₁ ζ₂ : Sigs}
    (K₁ : HeadRuleSet ζ₁) (r : HeadRen ζ₁ ζ₂) (K₂ : HeadRuleSet ζ₂) : Prop :=
  ∀ {sig : Sig} (η : Head ζ₁ sig) (k : HeadRuleKind), K₁.allow η k → K₂.allow (r.apply η) k

theorem MapsToHeadRen.all_right {ζ₁ ζ₂ : Sigs}
    (K₁ : HeadRuleSet ζ₁) (r : HeadRen ζ₁ ζ₂) :
    MapsToHeadRen K₁ r .all := fun _ _ _ => trivial

theorem MapsToHeadRen.noRec_liftSelf {ζ₁ ζ₂ : Sigs} {ι : IndSig}
    (r : HeadRen ζ₁ ζ₂) :
    MapsToHeadRen (HeadRuleSet.noRec (ζ₀ := ζ₁) (ι := ι)) (r.liftSelf (.inductive ι))
      (HeadRuleSet.noRec (ζ₀ := ζ₂) (ι := ι)) := by
  intro sig η k hk
  cases η with
  | here => exact hk
  | there _ => trivial

/-- Order-preserving signature embedding `ζ' ↪ ζ` (subsequence preserving `Sig`). -/
inductive SigsEmb : Sigs → Sigs → Type where
  | nil : SigsEmb .nil .nil
  | skip {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb ζ' (ζ.snoc sig)
  | keep {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb (ζ'.snoc sig) (ζ.snoc sig)

namespace SigsEmb

def id : {ζ : Sigs} → SigsEmb ζ ζ
  | .nil => .nil
  | .snoc _ _ => .keep id

def ofPrefix {ζ₁ ζ₂ : Sigs} : (ζ₁ ⟶ ζ₂) → SigsEmb ζ₁ ζ₂
  | .refl => id
  | .step pre => .skip (ofPrefix pre)

def comp {ζ₁ ζ₂ ζ₃ : Sigs} : SigsEmb ζ₂ ζ₃ → SigsEmb ζ₁ ζ₂ → SigsEmb ζ₁ ζ₃
  | .nil, .nil => .nil
  | .skip ι₂, ι₁ => .skip (comp ι₂ ι₁)
  | .keep ι₂, .skip ι₁ => .skip (comp ι₂ ι₁)
  | .keep ι₂, .keep ι₁ => .keep (comp ι₂ ι₁)

def applyHead {ζ' ζ : Sigs} : SigsEmb ζ' ζ → ∀ {sig : Sig}, Head ζ' sig → Head ζ sig
  | .nil, _, η => nomatch η
  | .skip ι, _, η => .there (applyHead ι η)
  | .keep _, _, .here => .here
  | .keep ι, _, .there η => .there (applyHead ι η)

def toHeadRen {ζ' ζ : Sigs} (ι : SigsEmb ζ' ζ) : HeadRen ζ' ζ :=
  ⟨fun η => ι.applyHead η⟩

@[simp] theorem toHeadRen_nil : (SigsEmb.nil).toHeadRen = HeadRen.id := by
  ext sig η; exact nomatch η

@[simp] theorem toHeadRen_skip {ζ' ζ : Sigs} {sig : Sig} (ι : SigsEmb ζ' ζ) :
    (ι.skip (sig := sig)).toHeadRen = (Sigs.Prefix.step .refl).toHeadRen.comp ι.toHeadRen := by
  ext _ _; rfl

@[simp] theorem toHeadRen_keep {ζ' ζ : Sigs} {sig : Sig} (ι : SigsEmb ζ' ζ) :
    (ι.keep (sig := sig)).toHeadRen = ι.toHeadRen.liftSelf sig := by
  ext _ η; cases η <;> rfl

end SigsEmb

/-- `E'` is the order-preserving sub-environment of `E` selected by `ι : SigsEmb ζ' ζ`. -/
inductive EnvSub : {ζ' ζ : Sigs} → Env ζ' → Env ζ → SigsEmb ζ' ζ → Prop where
  | nil : EnvSub .nil .nil .nil
  | skip {ζ' ζ : Sigs} {sig : Sig} {E' : Env ζ'} {E : Env ζ} {e : Entry ζ sig} {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → EnvSub E' (E.snoc e) (.skip ι)
  | keep {ζ' ζ : Sigs} {sig : Sig} {E' : Env ζ'} {E : Env ζ} {e' : Entry ζ' sig} {e : Entry ζ sig}
      {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → e = entryMapHead ι.toHeadRen e' →
      EnvSub (E'.snoc e') (E.snoc e) (.keep ι)

theorem EnvSub.toEnvMap {ζ' ζ : Sigs} {E' : Env ζ'} {E : Env ζ} {ι : SigsEmb ζ' ζ}
    (h : EnvSub E' E ι) : EnvMap E' E ι.toHeadRen := by
  induction h with
  | nil => exact fun η => nomatch η
  | skip _ ih =>
    rw [SigsEmb.toHeadRen_skip]
    exact ih.step_right
  | keep _ he ih =>
    rw [SigsEmb.toHeadRen_keep]
    exact ih.snoc he

/-! ### 3. `mapHead` Commutativity for Inductive, Recursor, Iota, and Structure Syntax -/

section InductiveMapHead

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ n m : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {csig : CtorSig ι.nsorts ι.nnested}

@[simp] theorem ctor_eligible_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (l : Level ι.nlevels) :
    (ctorMapHead r ctor).Eligible l ↔ ctor.Eligible l := by
  constructor
  · intro h
    exact ⟨fun f => by simpa [ctorMapHead, fieldMapHead] using h.ordinary f, h.recursive⟩
  · intro h
    exact ⟨fun f => by simpa [ctorMapHead, fieldMapHead] using h.ordinary f, h.recursive⟩

@[simp] theorem inductive_subsingleton_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂) :
    (inductiveMapHead r I).Subsingleton ↔ I.Subsingleton := by
  constructor <;> intro ⟨hn, hu, he⟩
  · exact ⟨hn, hu, fun s c => (ctor_eligible_mapHead _ r _).mp (he s c)⟩
  · exact ⟨hn, hu, fun s c => (ctor_eligible_mapHead _ r _).mpr (he s c)⟩

@[simp] theorem inductive_recAllowed_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (inductiveMapHead r I).RecAllowed ls l ↔ I.RecAllowed ls l := by
  simp only [Inductive.RecAllowed, inductive_subsingleton_mapHead]
  rfl

@[simp] theorem inductive_paramType_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (p : Fin ι.nparams) :
    (I.paramType ls ps p).mapHead r =
      (inductiveMapHead r I).paramType ls (fun i => (ps i).mapHead r) p := by
  simp only [Inductive.paramType, inductiveMapHead, Expr.mapHead_subst, Expr.mapHead_instL,
    ctx_entry_mapHead]

@[simp] theorem inductive_indexType_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (i : Fin (ι.nindices s)) :
    (I.indexType ls s ps is i).mapHead r =
      (inductiveMapHead r I).indexType ls s (fun p => (ps p).mapHead r)
        (fun j => (is j).mapHead r) i := by
  simp only [Inductive.indexType, inductiveMapHead, Expr.mapHead_subst, Expr.mapHead_instL,
    ctx_proj_mapHead, fin_append_mapHead]

@[simp] theorem inductive_indexTele_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    (I.indexTele ls s ps).mapHead r =
      (inductiveMapHead r I).indexTele ls s (fun p => (ps p).mapHead r) := by
  simp only [Inductive.indexTele, inductiveMapHead]
  rw [Ctx.mapHead_substN, Ctx.mapHead_instL]

@[simp] theorem inductive_auxParams_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (a : Fin ι.nnested)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (q : Fin (I.auxSorts a).containerSig.nparams) :
    (I.auxParams η a ls ps q).mapHead r =
      (inductiveMapHead r I).auxParams (r.apply η) a ls (fun p => (ps p).mapHead r) q := by
  simp only [Inductive.auxParams, inductiveMapHead, auxSortMapHead,
    Expr.mapHead_subst, Expr.mapHead_instL, expr_mapHead_instSelf]

@[simp] theorem inductive_sortType_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ₁ ℓ n) :
    (I.sortType η s ls ps is).mapHead r =
      (inductiveMapHead r I).sortType (r.apply η) s ls
        (fun p => (ps p).mapHead r) (fun i => (is i).mapHead r) := by
  cases s with
  | inl s => rfl
  | inr a =>
    simp only [Inductive.sortType, inductiveMapHead, auxSortMapHead, Expr.mapHead]
    congr 1; funext q; exact inductive_auxParams_mapHead I r η a ls ps q

@[simp] theorem ctor_ordinaryTeleAux_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (count : Nat) (hcount : count ≤ csig.nfields) :
    (ctor.ordinaryTeleAux count hcount).mapHead r =
      (ctorMapHead r ctor).ordinaryTeleAux count hcount := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp [Ctor.ordinaryTeleAux, ctorMapHead, fieldMapHead, ih (by omega)]

@[simp] theorem ctor_ordinaryTele_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂) :
    ctor.ordinaryTele.mapHead r = (ctorMapHead r ctor).ordinaryTele :=
  ctor_ordinaryTeleAux_mapHead ctor r _ le_rfl

@[simp] theorem recField_instantiatedTelescope_mapHead {nfields arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ₁ ι nfields arity target) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n) :
    (fd.instantiatedTelescope ls σ).mapHead r =
      (recFieldMapHead r fd).instantiatedTelescope ls (fun v => (σ v).mapHead r) := by
  simp [RecField.instantiatedTelescope, recFieldMapHead]

@[simp] theorem recField_instantiatedIndices_mapHead {nfields arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ₁ ι nfields arity target) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n) (i : Fin (ι.allNindices target)) :
    (fd.instantiatedIndices η ls σ i).mapHead r =
      (recFieldMapHead r fd).instantiatedIndices (r.apply η) ls (fun v => (σ v).mapHead r) i := by
  simp only [RecField.instantiatedIndices, recFieldMapHead,
    Expr.mapHead_subst, Expr.mapHead_instL, expr_mapHead_instSelf]
  congr 1; funext v; exact subst_liftN_mapHead r arity σ v

@[simp] theorem recField_instantiatedType_mapHead {nfields arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ₁ ι nfields arity target) (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n) :
    (fd.instantiatedType I η ls ps σ).mapHead r =
      (recFieldMapHead r fd).instantiatedType (inductiveMapHead r I) (r.apply η) ls
        (fun p => (ps p).mapHead r) (fun v => (σ v).mapHead r) := by
  simp [RecField.instantiatedType, recField_instantiatedIndices_mapHead,
    recField_instantiatedTelescope_mapHead, inductive_sortType_mapHead]

@[simp] theorem ctor_ordinaryFieldExpr_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n) (f : Fin csig.nfields) :
    (ctor.ordinaryFieldExpr ls ps fds f).mapHead r =
      (ctorMapHead r ctor).ordinaryFieldExpr ls (fun p => (ps p).mapHead r)
        (fun g => (fds g).mapHead r) f := by
  simp [Ctor.ordinaryFieldExpr, ctorMapHead, fieldMapHead, fin_append_mapHead]

@[simp] theorem ctor_recursiveFieldExpr_mapHead (ctor : Ctor ζ₁ ι s csig) (I : Inductive ζ₁ ι)
    (r : HeadRen ζ₁ ζ₂) (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) :
    (ctor.recursiveFieldExpr I η ls ps fds f).mapHead r =
      (ctorMapHead r ctor).recursiveFieldExpr (inductiveMapHead r I) (r.apply η) ls
        (fun p => (ps p).mapHead r) (fun g => (fds g).mapHead r) f := by
  simp only [Ctor.recursiveFieldExpr, ctorMapHead, recField_instantiatedType_mapHead,
    fin_append_mapHead]

@[simp] theorem ctor_targetIndex_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n) (i : Fin (ι.nindices s)) :
    (ctor.targetIndex ls ps fds i).mapHead r =
      (ctorMapHead r ctor).targetIndex ls (fun p => (ps p).mapHead r)
        (fun g => (fds g).mapHead r) i := by
  simp [Ctor.targetIndex, ctorMapHead, fin_append_mapHead]

@[simp] theorem ctor_ordinaryFieldTeleAux_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (count : Nat) (hcount : count ≤ csig.nfields) :
    (ctor.ordinaryFieldTeleAux η ls ps count hcount).mapHead r =
      (ctorMapHead r ctor).ordinaryFieldTeleAux (r.apply η) ls (fun p => (ps p).mapHead r) count hcount := by
  simp only [Ctor.ordinaryFieldTeleAux]
  rw [Ctx.mapHead_substN, Ctx.mapHead_instL, ctor_ordinaryTeleAux_mapHead]

@[simp] theorem ctor_ordinaryFieldTele_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    (ctor.ordinaryFieldTele η ls ps).mapHead r =
      (ctorMapHead r ctor).ordinaryFieldTele (r.apply η) ls (fun p => (ps p).mapHead r) :=
  ctor_ordinaryFieldTeleAux_mapHead ctor r η ls ps _ le_rfl

@[simp] theorem ctor_recursiveFieldTeleAux_mapHead (ctor : Ctor ζ₁ ι s csig) (I : Inductive ζ₁ ι)
    (r : HeadRen ζ₁ ζ₂) (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (count : Nat) (hcount : count ≤ csig.nrecFields) :
    (ctor.recursiveFieldTeleAux I η ls ps fds count hcount).mapHead r =
      (ctorMapHead r ctor).recursiveFieldTeleAux (inductiveMapHead r I) (r.apply η) ls
        (fun p => (ps p).mapHead r) (fun g => (fds g).mapHead r) count hcount := by
  simp only [Ctor.recursiveFieldTeleAux, ctx_ofTypes_mapHead, ctorMapHead, recField_instantiatedType_mapHead]
  congr 1; funext f; congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append]

@[simp] theorem ctor_fieldTele_mapHead (ctor : Ctor ζ₁ ι s csig) (I : Inductive ζ₁ ι)
    (r : HeadRen ζ₁ ζ₂) (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (stop : Fin (csig.nrecFields + 1)) :
    (ctor.fieldTele I η ls ps stop).mapHead r =
      (ctorMapHead r ctor).fieldTele (inductiveMapHead r I) (r.apply η) ls
        (fun p => (ps p).mapHead r) stop := by
  simp [Ctor.fieldTele]

@[simp] theorem inductive_motiveResult_mapHead (r : HeadRen ζ₁ ζ₂) {k : Nat}
    (m : Expr ζ₁ ℓ n) (is : Fin k → Expr ζ₁ ℓ n) (maj : Expr ζ₁ ℓ n) :
    (Inductive.motiveResult m is maj).mapHead r =
      Inductive.motiveResult (m.mapHead r) (fun i => (is i).mapHead r) (maj.mapHead r) := by
  simp [Inductive.motiveResult]

@[simp] theorem recField_ihType_mapHead {nfields arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ₁ ι nfields arity target) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ms : ι.SortIdx → Expr ζ₁ ℓ n) (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n)
    (recExpr : Expr ζ₁ ℓ n) :
    (fd.ihType η ls ms σ recExpr).mapHead r =
      (recFieldMapHead r fd).ihType (r.apply η) ls (fun t => (ms t).mapHead r)
        (fun v => (σ v).mapHead r) (recExpr.mapHead r) := by
  simp [RecField.ihType, recField_instantiatedIndices_mapHead,
    recField_instantiatedTelescope_mapHead, Expr.mapHead_applyBound]

@[simp] theorem ctor_ihType_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) :
    (ctor.ihType η ls ps ms f).mapHead r =
      (ctorMapHead r ctor).ihType (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t => (ms t).mapHead r) f := by
  simp only [Ctor.ihType, Ctor.ihTypeWith, ctorMapHead, recField_ihType_mapHead]
  congr 1
  · funext t; simp
  · funext v; cases v using Fin.addCases <;> simp [Fin.append, CtorSig.fieldParams, CtorSig.fieldOrdinary]

@[simp] theorem ctor_ihTele_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n) :
    (ctor.ihTele η ls ps ms).mapHead r =
      (ctorMapHead r ctor).ihTele (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t => (ms t).mapHead r) := by
  simp [Ctor.ihTele]

@[simp] theorem auxCtor_instantiatedIhTele_mapHead {a : Fin ι.nnested}
    {asig : AuxCtorSig ι.nsorts ι.nnested} (ac : AuxCtor ζ₁ ι a asig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (σ : Subst ζ₁ ℓ (ι.nparams + asig.ctorNfields + asig.ctorNrecFields) n)
    (f : Fin asig.nIhs) :
    (ac.instantiatedIhTele η ls σ f).mapHead r =
      (auxCtorMapHead r ac).instantiatedIhTele (r.apply η) ls (fun v => (σ v).mapHead r) f := by
  simp only [AuxCtor.instantiatedIhTele, auxCtorMapHead, Ctx.mapHead_substN, Ctx.mapHead_instL,
    ctx_mapHead_instSelf]

@[simp] theorem auxCtor_instantiatedIhIndices_mapHead {a : Fin ι.nnested}
    {asig : AuxCtorSig ι.nsorts ι.nnested} (ac : AuxCtor ζ₁ ι a asig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (σ : Subst ζ₁ ℓ (ι.nparams + asig.ctorNfields + asig.ctorNrecFields) n)
    (f : Fin asig.nIhs) (i : Fin (ι.allNindices (asig.ihTarget f))) :
    (ac.instantiatedIhIndices η ls σ f i).mapHead r =
      (auxCtorMapHead r ac).instantiatedIhIndices (r.apply η) ls (fun v => (σ v).mapHead r) f i := by
  simp only [AuxCtor.instantiatedIhIndices, auxCtorMapHead,
    Expr.mapHead_subst, Expr.mapHead_instL, expr_mapHead_instSelf]
  congr 1; funext v; exact subst_liftN_mapHead r (asig.ihArity f) σ v

@[simp] theorem auxCtor_ihTypeWith_mapHead {a : Fin ι.nnested}
    {asig : AuxCtorSig ι.nsorts ι.nnested} (ac : AuxCtor ζ₁ ι a asig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n) (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) :
    (ac.ihTypeWith η ls ps ms fds recFds f).mapHead r =
      (auxCtorMapHead r ac).ihTypeWith (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t => (ms t).mapHead r) (fun g => (fds g).mapHead r) (fun g => (recFds g).mapHead r) f := by
  have hσ : (fun v => (Fin.append (Fin.append ps fds) recFds v).mapHead r) =
      Fin.append (Fin.append (fun p => (ps p).mapHead r) (fun g => (fds g).mapHead r))
        (fun g => (recFds g).mapHead r) := by
    funext v
    cases v using Fin.addCases with
    | left v => cases v using Fin.addCases <;> simp [Fin.append]
    | right v => simp [Fin.append]
  have hrec : (Fin.append fds recFds (asig.ihFieldPos f)).mapHead r =
      Fin.append (fun g => (fds g).mapHead r) (fun g => (recFds g).mapHead r) (asig.ihFieldPos f) := by
    cases hpos : asig.ihFieldPos f using Fin.addCases <;> simp [Fin.append]
  simp only [AuxCtor.ihTypeWith, ctx_pi_mapHead, auxCtor_instantiatedIhTele_mapHead,
    inductive_motiveResult_mapHead, Expr.mapHead_wkN, auxCtor_instantiatedIhIndices_mapHead,
    Expr.mapHead_applyBound, hσ, hrec]

@[simp] theorem auxCtor_ihType_mapHead {a : Fin ι.nnested}
    {asig : AuxCtorSig ι.nsorts ι.nnested} (ac : AuxCtor ζ₁ ι a asig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) :
    (ac.ihType η ls ps ms f).mapHead r =
      (auxCtorMapHead r ac).ihType (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t => (ms t).mapHead r) f := by
  simp only [AuxCtor.ihType, auxCtor_ihTypeWith_mapHead]
  congr 1
  · funext p; simp [AuxCtorSig.fieldParams]
  · funext t; simp
  · funext g; simp [AuxCtorSig.fieldOrdinary]

@[simp] theorem auxCtor_ihTypesTele_mapHead {a : Fin ι.nnested}
    {asig : AuxCtorSig ι.nsorts ι.nnested} (ac : AuxCtor ζ₁ ι a asig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n) :
    (ac.ihTypesTele η ls ps ms).mapHead r =
      (auxCtorMapHead r ac).ihTypesTele (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t => (ms t).mapHead r) := by
  simp [AuxCtor.ihTypesTele]

@[simp] theorem inductive_motiveTele_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : Fin ι.nsorts) :
    (I.motiveTele η ls ps s).mapHead r =
      (inductiveMapHead r I).motiveTele (r.apply η) ls (fun p => (ps p).mapHead r) s := by
  simp [Inductive.motiveTele]

@[simp] theorem inductive_caseTele_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseTele η ls ps ms s c).mapHead r =
      (inductiveMapHead r I).caseTele (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t => (ms t).mapHead r) s c := by
  simp [Inductive.caseTele, inductiveMapHead]

@[simp] theorem inductive_caseType_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseType η ls ps ms s c).mapHead r =
      (inductiveMapHead r I).caseType (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t => (ms t).mapHead r) s c := by
  simp only [Inductive.caseType, inductiveMapHead, inductive_motiveResult_mapHead, Expr.mapHead,
    ctor_targetIndex_mapHead]
  congr 1
  · simp
  · funext i
    congr 1
    · funext p; simp [CtorSig.caseParams, CtorSig.fieldParams]
    · funext f; simp [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
  · congr 1
    · funext p; simp [CtorSig.caseParams, CtorSig.fieldParams]
    · funext f; simp [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
    · funext f; simp [CtorSig.caseRecursive, CtorSig.fieldRecursive]

@[simp] theorem inductive_auxCtorTerm_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (I.auxCtorTerm η ls ps a c fds recFds).mapHead r =
      (inductiveMapHead r I).auxCtorTerm (r.apply η) ls (fun p => (ps p).mapHead r) a c
        (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) := by
  simp only [Inductive.auxCtorTerm, inductiveMapHead, auxSortMapHead, Expr.mapHead]
  congr 1; funext q; exact inductive_auxParams_mapHead I r η a ls ps q

theorem env_allIndexTele_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (t : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    (E₁.allIndexTele η ls t ps).mapHead r =
      E₂.allIndexTele (r.apply η) ls t (fun p => (ps p).mapHead r) := by
  cases t with
  | inl s =>
    simp [Env.allIndexTele, hE.get_block]
  | inr a =>
    simp only [Env.allIndexTele]
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = inductiveMapHead r (E₁.get η).block →
        Ctx.mapHead r (((E₁.get ((E₁.get η).block.auxSorts a).head).block.indexTele
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((E₁.get η).block.auxParams η a ls ps)).castEnd
          (by rw [((E₁.get η).block.auxSorts a).nindices_eq])) =
        ((E₂.get (I₂.auxSorts a).head).block.indexTele
          (I₂.auxLevels a ls) (I₂.auxSorts a).sort
          (I₂.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))).castEnd
          (by rw [(I₂.auxSorts a).nindices_eq]) from
      this _ (hE.get_block η)
    rintro _ rfl
    suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
        I_a₂ = inductiveMapHead r (E₁.get ((E₁.get η).block.auxSorts a).head).block →
        Ctx.mapHead r (((E₁.get ((E₁.get η).block.auxSorts a).head).block.indexTele
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((E₁.get η).block.auxParams η a ls ps)).castEnd
          (by rw [((E₁.get η).block.auxSorts a).nindices_eq])) =
        (I_a₂.indexTele ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((inductiveMapHead r (E₁.get η).block).auxParams (r.apply η) a ls
            (fun p => (ps p).mapHead r))).castEnd
          (by rw [((E₁.get η).block.auxSorts a).nindices_eq]) from
      this _ (hE.get_block _)
    rintro _ rfl
    rw [ctx_castEnd_mapHead, inductive_indexTele_mapHead]
    congr 2; funext q; exact inductive_auxParams_mapHead _ r η a ls ps q

theorem env_allIndexType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (t : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (is : Fin (ι.allNindices t) → Expr ζ₁ ℓ n) (i : Fin (ι.allNindices t)) :
    (E₁.allIndexType η ls t ps is i).mapHead r =
      E₂.allIndexType (r.apply η) ls t (fun p => (ps p).mapHead r)
        (fun j => (is j).mapHead r) i := by
  cases t with
  | inl s =>
    simp [Env.allIndexType, hE.get_block]
  | inr a =>
    simp only [Env.allIndexType]
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = inductiveMapHead r (E₁.get η).block →
        ((E₁.get ((E₁.get η).block.auxSorts a).head).block.indexType
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((E₁.get η).block.auxParams η a ls ps)
          (fun j => is (j.cast ((E₁.get η).block.auxSorts a).nindices_eq))
          (i.cast ((E₁.get η).block.auxSorts a).nindices_eq.symm)).mapHead r =
        (E₂.get (I₂.auxSorts a).head).block.indexType
          (I₂.auxLevels a ls) (I₂.auxSorts a).sort
          (I₂.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
          (fun j => (is (j.cast (I₂.auxSorts a).nindices_eq)).mapHead r)
          (i.cast (I₂.auxSorts a).nindices_eq.symm) from
      this _ (hE.get_block η)
    rintro _ rfl
    suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
        I_a₂ = inductiveMapHead r (E₁.get ((E₁.get η).block.auxSorts a).head).block →
        ((E₁.get ((E₁.get η).block.auxSorts a).head).block.indexType
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((E₁.get η).block.auxParams η a ls ps)
          (fun j => is (j.cast ((E₁.get η).block.auxSorts a).nindices_eq))
          (i.cast ((E₁.get η).block.auxSorts a).nindices_eq.symm)).mapHead r =
        I_a₂.indexType ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((inductiveMapHead r (E₁.get η).block).auxParams (r.apply η) a ls
            (fun p => (ps p).mapHead r))
          (fun j => (is (j.cast ((E₁.get η).block.auxSorts a).nindices_eq)).mapHead r)
          (i.cast ((E₁.get η).block.auxSorts a).nindices_eq.symm) from
      this _ (hE.get_block _)
    rintro _ rfl
    simp [inductive_indexType_mapHead]

theorem env_allMotiveTele_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (t : ι.SortIdx) :
    (E₁.allMotiveTele η ls ps t).mapHead r =
      E₂.allMotiveTele (r.apply η) ls (fun p => (ps p).mapHead r) t := by
  simp only [Env.allMotiveTele, Ctx.mapHead_snoc, env_allIndexTele_mapHead hE]
  congr 1
  rw [hE.get_block η, inductive_sortType_mapHead]
  congr 1; funext p; simp

theorem env_allMotiveType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (l : Level ℓ) (t : ι.SortIdx) :
    (E₁.allMotiveType η ls ps l t).mapHead r =
      E₂.allMotiveType (r.apply η) ls (fun p => (ps p).mapHead r) l t := by
  simp [Env.allMotiveType, env_allMotiveTele_mapHead hE]

theorem env_allFieldTele_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (E₁.allFieldTele η ls ps t c).mapHead r =
      E₂.allFieldTele (r.apply η) ls (fun p => (ps p).mapHead r) t c := by
  cases t with
  | inl s =>
    simp [Env.allFieldTele, hE.get_block, inductiveMapHead]
  | inr a =>
    simp only [Env.allFieldTele]
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = inductiveMapHead r (E₁.get η).block →
        let aux₁ := (E₁.get η).block.auxSorts a
        let I_a₁ := (E₁.get aux₁.head).block
        let c₁ := c.cast aux₁.nctors_eq.symm
        let aux₂ := I₂.auxSorts a
        let I_a₂ := (E₂.get aux₂.head).block
        let c₂ := c.cast aux₂.nctors_eq.symm
        Ctx.mapHead r (((I_a₁.ctors aux₁.sort c₁).fieldTele I_a₁ aux₁.head
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxParams η a ls ps)).castEnd
          (by have h := aux₁.ctorArity_eq c; dsimp only at h; rw [h.1, h.2])) =
        ((I_a₂.ctors aux₂.sort c₂).fieldTele I_a₂ aux₂.head
          (I₂.auxLevels a ls) (I₂.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))).castEnd
          (by have h := aux₂.ctorArity_eq c; dsimp only at h; rw [h.1, h.2]) from
      this _ (hE.get_block η)
    rintro _ rfl
    suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
        I_a₂ = inductiveMapHead r (E₁.get ((E₁.get η).block.auxSorts a).head).block →
        let aux₁ := (E₁.get η).block.auxSorts a
        let I_a₁ := (E₁.get aux₁.head).block
        let c₁ := c.cast aux₁.nctors_eq.symm
        Ctx.mapHead r (((I_a₁.ctors aux₁.sort c₁).fieldTele I_a₁ aux₁.head
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxParams η a ls ps)).castEnd
          (by have h := aux₁.ctorArity_eq c; dsimp only at h; rw [h.1, h.2])) =
        ((I_a₂.ctors aux₁.sort c₁).fieldTele I_a₂ (r.apply aux₁.head)
          ((E₁.get η).block.auxLevels a ls)
          ((inductiveMapHead r (E₁.get η).block).auxParams (r.apply η) a ls
            (fun p => (ps p).mapHead r))).castEnd
          (by have h := aux₁.ctorArity_eq c; dsimp only at h; rw [h.1, h.2]) from
      this _ (hE.get_block _)
    rintro _ rfl
    dsimp only
    rw [ctx_castEnd_mapHead, ctor_fieldTele_mapHead]
    congr 2; funext q; exact inductive_auxParams_mapHead _ r η a ls ps q

theorem env_allIhTele_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (E₁.allIhTele η ls ps ms t c).mapHead r =
      E₂.allIhTele (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t' => (ms t').mapHead r) t c := by
  cases t with
  | inl s => simp [Env.allIhTele, hE.get_block, inductiveMapHead]
  | inr a => simp [Env.allIhTele, hE.get_block, inductiveMapHead, auxSortMapHead]

theorem env_allTargetIndex_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (t : ι.SortIdx) (c : Fin (ι.allNctors t))
    (fds : Fin (ι.allCtorNfields t c) → Expr ζ₁ ℓ n) (i : Fin (ι.allNindices t)) :
    (E₁.allTargetIndex η ls ps t c fds i).mapHead r =
      E₂.allTargetIndex (r.apply η) ls (fun p => (ps p).mapHead r) t c
        (fun f => (fds f).mapHead r) i := by
  cases t with
  | inl s => simp [Env.allTargetIndex, hE.get_block, inductiveMapHead]
  | inr a =>
    simp only [Env.allTargetIndex]
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = inductiveMapHead r (E₁.get η).block →
        let aux₁ := (E₁.get η).block.auxSorts a
        let I_a₁ := (E₁.get aux₁.head).block
        let c₁ := c.cast aux₁.nctors_eq.symm
        let aux₂ := I₂.auxSorts a
        let I_a₂ := (E₂.get aux₂.head).block
        let c₂ := c.cast aux₂.nctors_eq.symm
        ((I_a₁.ctors aux₁.sort c₁).targetIndex ((E₁.get η).block.auxLevels a ls)
          ((E₁.get η).block.auxParams η a ls ps)
          (fun f => fds (f.cast (aux₁.ctorArity_eq c).1))
          (i.cast aux₁.nindices_eq.symm)).mapHead r =
        (I_a₂.ctors aux₂.sort c₂).targetIndex (I₂.auxLevels a ls)
          (I₂.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
          (fun f => (fds (f.cast (aux₂.ctorArity_eq c).1)).mapHead r)
          (i.cast aux₂.nindices_eq.symm) from
      this _ (hE.get_block η)
    rintro _ rfl
    suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
        I_a₂ = inductiveMapHead r (E₁.get ((E₁.get η).block.auxSorts a).head).block →
        let aux₁ := (E₁.get η).block.auxSorts a
        let I_a₁ := (E₁.get aux₁.head).block
        let c₁ := c.cast aux₁.nctors_eq.symm
        ((I_a₁.ctors aux₁.sort c₁).targetIndex ((E₁.get η).block.auxLevels a ls)
          ((E₁.get η).block.auxParams η a ls ps)
          (fun f => fds (f.cast (aux₁.ctorArity_eq c).1))
          (i.cast aux₁.nindices_eq.symm)).mapHead r =
        (I_a₂.ctors aux₁.sort c₁).targetIndex ((E₁.get η).block.auxLevels a ls)
          ((inductiveMapHead r (E₁.get η).block).auxParams (r.apply η) a ls
            (fun p => (ps p).mapHead r))
          (fun f => (fds (f.cast (aux₁.ctorArity_eq c).1)).mapHead r)
          (i.cast aux₁.nindices_eq.symm) from
      this _ (hE.get_block _)
    rintro _ rfl
    simp [ctor_targetIndex_mapHead, inductiveMapHead]

theorem env_allCaseTele_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (E₁.allCaseTele η ls ps ms t c).mapHead r =
      E₂.allCaseTele (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t' => (ms t').mapHead r) t c := by
  simp [Env.allCaseTele, env_allFieldTele_mapHead hE, env_allIhTele_mapHead hE]

theorem env_allCaseType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (E₁.allCaseType η ls ps ms t c).mapHead r =
      E₂.allCaseType (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t' => (ms t').mapHead r) t c := by
  cases t with
  | inl s =>
    simp [Env.allCaseType, hE.get_block]
  | inr a =>
    simp only [Env.allCaseType, inductive_motiveResult_mapHead, env_allTargetIndex_mapHead hE,
      hE.get_block η, inductive_auxCtorTerm_mapHead]
    congr 1
    · simp
    · funext i
      congr 1
      · funext p; simp [AuxCtorSig.caseParams, AuxCtorSig.fieldParams]
      · funext f; simp [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary]
    · congr 1
      · funext p; simp [AuxCtorSig.caseParams, AuxCtorSig.fieldParams]
      · funext f; simp [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary]
      · funext f; simp [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive]

theorem env_allCaseFnType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (E₁.allCaseFnType η ls ps ms t c).mapHead r =
      E₂.allCaseFnType (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t' => (ms t').mapHead r) t c := by
  simp [Env.allCaseFnType, env_allCaseTele_mapHead hE, env_allCaseType_mapHead hE]

@[simp] theorem recField_iotaIH_mapHead {nfields arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ₁ ι nfields arity target) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (mins : ∀ t, Fin (ι.allNctors t) → Expr ζ₁ ℓ n)
    (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n) (recExpr : Expr ζ₁ ℓ n) :
    (fd.iotaIH η ls l ps ms mins σ recExpr).mapHead r =
      (recFieldMapHead r fd).iotaIH (r.apply η) ls l
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
        (fun t c => (mins t c).mapHead r) (fun v => (σ v).mapHead r) (recExpr.mapHead r) := by
  simp [RecField.iotaIH, recField_instantiatedTelescope_mapHead,
    recField_instantiatedIndices_mapHead, Expr.mapHead_applyBound]

@[simp] theorem auxCtor_iotaIH_mapHead {a : Fin ι.nnested}
    {asig : AuxCtorSig ι.nsorts ι.nnested} (ac : AuxCtor ζ₁ ι a asig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (mins : ∀ t, Fin (ι.allNctors t) → Expr ζ₁ ℓ n)
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n) (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) :
    (ac.iotaIH η ls l ps ms mins fds recFds f).mapHead r =
      (auxCtorMapHead r ac).iotaIH (r.apply η) ls l
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
        (fun t c => (mins t c).mapHead r) (fun g => (fds g).mapHead r)
        (fun g => (recFds g).mapHead r) f := by
  have hσ : (fun v => (Fin.append (Fin.append ps fds) recFds v).mapHead r) =
      Fin.append (Fin.append (fun p => (ps p).mapHead r) (fun g => (fds g).mapHead r))
        (fun g => (recFds g).mapHead r) := by
    funext v
    cases v using Fin.addCases with
    | left v => cases v using Fin.addCases <;> simp [Fin.append]
    | right v => simp [Fin.append]
  have hrec : (Fin.append fds recFds (asig.ihFieldPos f)).mapHead r =
      Fin.append (fun g => (fds g).mapHead r) (fun g => (recFds g).mapHead r) (asig.ihFieldPos f) := by
    cases hpos : asig.ihFieldPos f using Fin.addCases <;> simp [Fin.append]
  simp only [AuxCtor.iotaIH, ctx_lam_mapHead, Expr.mapHead, Expr.mapHead_wkN,
    auxCtor_instantiatedIhTele_mapHead, auxCtor_instantiatedIhIndices_mapHead,
    Expr.mapHead_applyBound, hσ, hrec]

@[simp] theorem ctor_iotaIH_mapHead (ctor : Ctor ζ₁ ι s csig) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (mins : ∀ t, Fin (ι.allNctors t) → Expr ζ₁ ℓ n)
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n) (recFds : Fin csig.nrecFields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) :
    (ctor.iotaIH η ls l ps ms mins fds recFds f).mapHead r =
      (ctorMapHead r ctor).iotaIH (r.apply η) ls l
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
        (fun t c => (mins t c).mapHead r) (fun g => (fds g).mapHead r)
        (fun g => (recFds g).mapHead r) f := by
  simp only [Ctor.iotaIH, ctorMapHead, recField_iotaIH_mapHead]
  congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append]

@[simp] theorem inductive_iotaLhs_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (mins : ∀ t, Fin (ι.allNctors t) → Expr ζ₁ ℓ n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaLhs η ls l ps ms mins s c fds recFds).mapHead r =
      (inductiveMapHead r I).iotaLhs (r.apply η) ls l
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
        (fun t c₁ => (mins t c₁).mapHead r) s c
        (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) := by
  simp [Inductive.iotaLhs, inductiveMapHead]

@[simp] theorem inductive_iotaRhs_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (mins : ∀ t, Fin (ι.allNctors t) → Expr ζ₁ ℓ n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaRhs η ls l ps ms mins s c fds recFds).mapHead r =
      (inductiveMapHead r I).iotaRhs (r.apply η) ls l
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
        (fun t c₁ => (mins t c₁).mapHead r) s c
        (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) := by
  simp only [Inductive.iotaRhs, Inductive.iotaIHs, expr_apps_mapHead, inductiveMapHead,
    ctor_iotaIH_mapHead]

@[simp] theorem inductive_iotaType_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaType η ls ps ms s c fds recFds).mapHead r =
      (inductiveMapHead r I).iotaType (r.apply η) ls
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r) s c
        (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) := by
  simp [Inductive.iotaType, inductiveMapHead]

@[simp] theorem inductive_auxIotaRhs_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (mins : ∀ t, Fin (ι.allNctors t) → Expr ζ₁ ℓ n)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (I.auxIotaRhs η ls l ps ms mins a c fds recFds).mapHead r =
      (inductiveMapHead r I).auxIotaRhs (r.apply η) ls l
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
        (fun t c₁ => (mins t c₁).mapHead r) a c
        (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) := by
  simp only [Inductive.auxIotaRhs, Inductive.auxIotaIHs, inductiveMapHead, auxSortMapHead,
    expr_apps_mapHead, auxCtor_iotaIH_mapHead]

theorem env_auxIotaLhs_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (mins : ∀ t, Fin (ι.allNctors t) → Expr ζ₁ ℓ n)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (E₁.auxIotaLhs η ls l ps ms mins a c fds recFds).mapHead r =
      E₂.auxIotaLhs (r.apply η) ls l
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
        (fun t c₁ => (mins t c₁).mapHead r) a c
        (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) := by
  simp [Env.auxIotaLhs, env_allTargetIndex_mapHead hE, hE.get_block η]

theorem env_auxIotaType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (E₁.auxIotaType η ls ps ms a c fds recFds).mapHead r =
      E₂.auxIotaType (r.apply η) ls
        (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r) a c
        (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) := by
  simp [Env.auxIotaType, env_allTargetIndex_mapHead hE, hE.get_block η]

theorem isStructure_mapHead {I : Inductive ζ₁ ι} (h : I.IsStructure s c) (r : HeadRen ζ₁ ζ₂) :
    (inductiveMapHead r I).IsStructure s c where
  ctor_unique := h.ctor_unique
  no_nested := h.no_nested
  no_indices := h.no_indices
  no_recursive := h.no_recursive
  projectable := h.projectable

@[simp] theorem siblingMotiveBody_mapHead (r : HeadRen ζ₁ ζ₂) (type : Expr ζ₁ ℓ n) (k : Nat) :
    (Inductive.IsStructure.siblingMotiveBody type k).mapHead r =
      Inductive.IsStructure.siblingMotiveBody (type.mapHead r) k := by
  simp [Inductive.IsStructure.siblingMotiveBody]

@[simp] theorem siblingCaseBody_mapHead (r : HeadRen ζ₁ ζ₂) (type : Expr ζ₁ ℓ n) (nf nr : Nat) :
    (Inductive.IsStructure.siblingCaseBody type nf nr).mapHead r =
      Inductive.IsStructure.siblingCaseBody (type.mapHead r) nf nr := by
  simp [Inductive.IsStructure.siblingCaseBody]

@[simp] theorem projTypeWith_mapHead (I : Inductive ζ₁ ι) (r : HeadRen ζ₁ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields) (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (Inductive.IsStructure.projTypeWith I ls ps f previous).mapHead r =
      Inductive.IsStructure.projTypeWith (inductiveMapHead r I) ls
        (fun p => (ps p).mapHead r) f (fun g => (previous g).mapHead r) := by
  simp [Inductive.IsStructure.projTypeWith, inductiveMapHead, ctorMapHead, fieldMapHead,
    fin_append_mapHead]

theorem projection_mapHead {I : Inductive ζ₁ ι} (h : I.IsStructure s c) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ₁ ℓ n) :
    (h.projection η ls ps f maj).map (Expr.mapHead r) (Expr.mapHead r) =
      (isStructure_mapHead h r).projection (r.apply η) ls
        (fun p => (ps p).mapHead r) f (maj.mapHead r) := by
  induction f using Fin.strong_induction_on generalizing n with
  | h f ih =>
    have ihMajor : ∀ g : Fin f.val,
        ((h.projection η ls ps (g.castLT (g.isLt.trans f.isLt)) maj).2).mapHead r =
          ((isStructure_mapHead h r).projection (r.apply η) ls
            (fun p => (ps p).mapHead r) (g.castLT (g.isLt.trans f.isLt)) (maj.mapHead r)).2 :=
      fun g => congrArg Prod.snd (ih (g.castLT (g.isLt.trans f.isLt)) g.isLt ps maj)
    have ihMotive : ∀ g : Fin f.val,
        ((h.projection (n := n + ι.nindices s + 1) η ls
          (fun p => (ps p).wkN (ι.nindices s + 1))
          (g.castLT (g.isLt.trans f.isLt)) (.var (Fin.last (n + ι.nindices s)))).2).mapHead r =
          ((isStructure_mapHead h r).projection (n := n + ι.nindices s + 1) (r.apply η) ls
            (fun p => ((ps p).mapHead r).wkN (ι.nindices s + 1))
            (g.castLT (g.isLt.trans f.isLt)) (.var (Fin.last (n + ι.nindices s)))).2 := by
      intro g
      have h1 := congrArg Prod.snd (ih (g.castLT (g.isLt.trans f.isLt)) g.isLt
        (fun p => (ps p).wkN (ι.nindices s + 1)) (.var (Fin.last (n + ι.nindices s))))
      simpa using h1
    have hpt : (h.projType η ls ps f maj).mapHead r =
        (isStructure_mapHead h r).projType (r.apply η) ls
          (fun p => (ps p).mapHead r) f (maj.mapHead r) := by
      rw [Inductive.IsStructure.projType, Inductive.IsStructure.projection,
        Inductive.IsStructure.projType, Inductive.IsStructure.projection]
      dsimp only
      rw [projTypeWith_mapHead]
      congr 1; funext g; exact ihMajor g
    refine Prod.ext hpt ?_
    change (h.projTerm η ls ps f maj).mapHead r =
      (isStructure_mapHead h r).projTerm (r.apply η) ls
        (fun p => (ps p).mapHead r) f (maj.mapHead r)
    rw [Inductive.IsStructure.projTerm_eq_recr, Inductive.IsStructure.projTerm_eq_recr]
    simp only [Expr.mapHead]
    congr 1
    · funext other
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · simp only [Inductive.IsStructure.projectionMotives, hEq, ↓reduceIte,
            ctx_lam_mapHead, projTypeWith_mapHead, inductive_motiveTele_mapHead,
            Expr.mapHead_wkN]
          congr 2; funext g; exact ihMotive g
        · simp only [Inductive.IsStructure.projectionMotives, hEq, ↓reduceIte,
            ctx_lam_mapHead, siblingMotiveBody_mapHead, hpt, inductive_motiveTele_mapHead]
    · funext other otherCtor
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · subst hEq
          have hc : otherCtor = c := h.ctor_unique otherCtor
          subst hc
          simp only [Inductive.IsStructure.projectionCases, ↓reduceDIte,
            ctx_lam_mapHead, inductive_caseTele_mapHead]
          congr 1
          · simp [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
          · congr 1
            funext other'
            cases other' with
            | inr a => exact Fin.elim0 (a.cast h.no_nested)
            | inl other' =>
              by_cases hEq' : other' = other
              · simp only [Inductive.IsStructure.projectionMotives, hEq', ↓reduceIte,
                  ctx_lam_mapHead, projTypeWith_mapHead, inductive_motiveTele_mapHead,
                  Expr.mapHead_wkN]
                congr 2; funext g; exact ihMotive g
              · simp only [Inductive.IsStructure.projectionMotives, hEq', ↓reduceIte,
                  ctx_lam_mapHead, siblingMotiveBody_mapHead, hpt, inductive_motiveTele_mapHead]
        · simp only [Inductive.IsStructure.projectionCases, hEq, ↓reduceDIte,
            ctx_lam_mapHead, siblingCaseBody_mapHead, hpt, inductive_caseTele_mapHead]
          congr 2
          funext other'
          cases other' with
          | inr a => exact Fin.elim0 (a.cast h.no_nested)
          | inl other' =>
            by_cases hEq' : other' = s
            · simp only [Inductive.IsStructure.projectionMotives, hEq', ↓reduceIte,
                ctx_lam_mapHead, projTypeWith_mapHead, inductive_motiveTele_mapHead,
                Expr.mapHead_wkN]
              congr 2; funext g; exact ihMotive g
            · simp only [Inductive.IsStructure.projectionMotives, hEq', ↓reduceIte,
                ctx_lam_mapHead, siblingMotiveBody_mapHead, hpt, inductive_motiveTele_mapHead]
    · funext i; exact h.no_indices.elim i

@[simp] theorem projTerm_mapHead {I : Inductive ζ₁ ι} (h : I.IsStructure s c) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ₁ ℓ n) :
    (h.projTerm η ls ps f maj).mapHead r =
      (isStructure_mapHead h r).projTerm (r.apply η) ls
        (fun p => (ps p).mapHead r) f (maj.mapHead r) :=
  congrArg Prod.snd (projection_mapHead h r η ls ps f maj)

@[simp] theorem rebuildTerm_mapHead {I : Inductive ζ₁ ι} (h : I.IsStructure s c) (r : HeadRen ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (maj : Expr ζ₁ ℓ n) :
    (h.rebuildTerm η ls ps maj).mapHead r =
      (isStructure_mapHead h r).rebuildTerm (r.apply η) ls
        (fun p => (ps p).mapHead r) (maj.mapHead r) := by
  simp only [Inductive.IsStructure.rebuildTerm, Expr.mapHead]
  congr 1
  · funext f; exact projTerm_mapHead h r η ls ps f maj
  · funext f; exact (h.no_recursive s c).elim f

end InductiveMapHead

/-! ### 4. `DefeqR.mapHead` and Well-Formedness Transport along Arbitrary `EnvMap` -/

section TypingMapHead

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂}
  {ℓ n m : Nat} {Γ : Ctx ζ₁ ℓ 0 n} {e₁ e₂ t : Expr ζ₁ ℓ n}

/-- Forward transport of `DefeqR` along an **arbitrary** signature-preserving `EnvMap`
(not required to preserve declaration order). -/
theorem defeqR_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) (hK : MapsToHeadRen K₁ r K₂) :
    E₁[Γ] ⊢[K₁] e₁ ≡ e₂ : t →
    E₂[Γ.mapHead r] ⊢[K₂] e₁.mapHead r ≡ e₂.mapHead r : t.mapHead r := by
  intro h
  induction h with simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, -Sum.forall] at *
  | var _ ih =>
    rw [← ctx_get_mapHead] at ih ⊢
    exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ hr ihtype =>
    rw [← hE.get_constType] at ihtype ⊢
    exact .constDF ihtype (hK _ _ hr)
  | indDF _ _ hr ihps ihis =>
    rw [← hE.get_block] at ihps ihis
    have d := DefeqR.indDF ihps ihis (hK _ _ hr)
    simpa [hE.get_block, inductiveMapHead] using d
  | ctorDF _ _ _ _ _ _ hr ihps ihfields ihrecFields
      ihfieldTypes ihrecFieldTypes ihtype =>
    rw [← hE.get_block] at ihps
    have d := DefeqR.ctorDF ihps
      (by
        intro f
        simpa [hE.get_block, inductiveMapHead, ctorMapHead, fieldMapHead, fin_append_mapHead] using ihfields f)
      (by
        intro f
        simpa [hE.get_block, inductiveMapHead, ctorMapHead, fin_append_mapHead] using ihrecFields f)
      (by
        intro f
        simpa [hE.get_block, inductiveMapHead] using ihfieldTypes f)
      (by
        intro f
        simpa [hE.get_block, inductiveMapHead] using ihrecFieldTypes f)
      (by simpa [hE.get_block, inductiveMapHead] using ihtype)
      (hK _ _ hr)
    simpa [hE.get_block, inductiveMapHead] using d
  | recrDF hallowed _ _ _ _ _ _ hr ihps ihms ihmins
      ihis ihmaj ihresult =>
    have hallowed' := (inductive_recAllowed_mapHead _ r _ _).mpr hallowed
    rw [← hE.get_block] at hallowed'
    have hps := by simpa [← hE.get_block, -Sum.forall] using ihps
    have hms := by simpa [env_allMotiveType_mapHead hE, -Sum.forall] using ihms
    have hmins := by simpa [env_allCaseFnType_mapHead hE, -Sum.forall] using ihmins
    have his := by simpa [env_allIndexType_mapHead hE, -Sum.forall] using ihis
    have hmaj := by rw [← hE.get_block] at ihmaj; exact ihmaj
    simpa [-Sum.forall] using
      DefeqR.recrDF hallowed' hps hms hmins his hmaj ihresult (hK _ _ hr)
  | appDF _ _ _ _ _ iht iht' ihf ihe ihtype =>
    exact .appDF iht iht' ihf ihe ihtype
  | lamDF _ _ _ _ _ iht iht' iht₂' ihbody ihbody' =>
    exact .lamDF iht iht' iht₂' ihbody ihbody'
  | forallEDF _ _ _ iht ihbody ihbody' =>
    exact .forallEDF iht ihbody ihbody'
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihbody ihe ihtype ihresult =>
    exact .beta iht iht' ihbody ihe ihtype ihresult
  | zeta _ _ _ _ iht ihv ihr ihbody =>
    exact .zeta iht ihv ihr (by simpa using ihbody)
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe =>
    exact .eta iht iht' ihtwk ihewk ihe
  | @etaStruct _ _ _ η _ _ _ _ _ _ h _ _ _ hr ihps ihmaj ihrebuild =>
    have hblock : (E₂.get (r.apply η)).block = inductiveMapHead r (E₁.get η).block :=
      hE.get_block η
    generalize isStructure_mapHead h r = hs at ihrebuild ⊢
    generalize hB : inductiveMapHead r (E₁.get η).block = B at hs ihps ihrebuild ⊢
    obtain rfl := hblock.trans hB
    exact .etaStruct hs ihps ihmaj ihrebuild (hK _ _ hr)
  | proofIrrel _ _ _ ihp ihh ihh' => exact .proofIrrel ihp ihh ihh'
  | iota hallowed _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihfields ihrecFields
      ihtype ihlhs ihrhs =>
    have hallowed' := (inductive_recAllowed_mapHead _ r _ _).mpr hallowed
    rw [← hE.get_block] at hallowed'
    have hps := by simpa [← hE.get_block, -Sum.forall] using ihps
    have hms := by simpa [env_allMotiveType_mapHead hE, -Sum.forall] using ihms
    have hmins := by simpa [env_allCaseFnType_mapHead hE, -Sum.forall] using ihmins
    rw [← hE.get_block] at ihtype ihlhs ihrhs
    simpa [hE.get_block, -Sum.forall] using
      DefeqR.iota hallowed' hps hms hmins
        (by
          intro f
          simpa [hE.get_block, inductiveMapHead, ctorMapHead, fieldMapHead, fin_append_mapHead] using ihfields f)
        (by
          intro f
          simpa [hE.get_block, inductiveMapHead, ctorMapHead, fin_append_mapHead] using ihrecFields f)
        ihtype ihlhs ihrhs (hK _ _ hr)
  | @auxIota n Γ ι η a c ls u ps ms mins fds recFds hallowed _ _ _ _ _ _ _ _ hr
      ihps ihms ihmins ihfields ihrecFields ihtype ihlhs ihrhs =>
    have hallowed' := (inductive_recAllowed_mapHead _ r _ _).mpr hallowed
    rw [← hE.get_block] at hallowed'
    have hps : ∀ p, E₂[Γ.mapHead r] ⊢[K₂] (ps p).mapHead r :
        (E₂.get (r.apply η)).block.paramType ls (fun p => (ps p).mapHead r) p := by
      intro p
      simpa [hE.get_block] using ihps p
    have hms : ∀ t, E₂[Γ.mapHead r] ⊢[K₂] (ms t).mapHead r :
        E₂.allMotiveType (r.apply η) ls (fun p => (ps p).mapHead r) u t := by
      intro t
      simpa [env_allMotiveType_mapHead hE] using ihms t
    have hmins : ∀ t c₁, E₂[Γ.mapHead r] ⊢[K₂] (mins t c₁).mapHead r :
        E₂.allCaseFnType (r.apply η) ls (fun p => (ps p).mapHead r)
          (fun t => (ms t).mapHead r) t c₁ := by
      intro t c₁
      simpa [env_allCaseFnType_mapHead hE] using ihmins t c₁
    have hfields : ∀ f : Fin (ι.auxCtors a c).ctorNfields,
        E₂[Γ.mapHead r] ⊢[K₂] (fds f).mapHead r :
          let I := (E₂.get (r.apply η)).block
          let aux := I.auxSorts a
          let I_a := (E₂.get aux.head).block
          let c' := c.cast aux.nctors_eq.symm
          ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
            (Fin.append (I.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
              fun previous : Fin f.val => (fds (previous.castLE f.isLt.le)).mapHead r) := by
      intro f
      have hf := ihfields f
      dsimp only at hf ⊢
      suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = inductiveMapHead r (E₁.get η).block →
          E₂[Γ.mapHead r] ⊢[K₂] (fds f).mapHead r :
            let aux := I₂.auxSorts a
            let I_a := (E₂.get aux.head).block
            let c' := c.cast aux.nctors_eq.symm
            ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I₂.auxLevels a ls}.subst
              (Fin.append (I₂.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
                fun previous : Fin f.val => (fds (previous.castLE f.isLt.le)).mapHead r) from
        this _ (hE.get_block η)
      rintro _ rfl
      suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
          I_a₂ = inductiveMapHead r (E₁.get ((E₁.get η).block.auxSorts a).head).block →
          E₂[Γ.mapHead r] ⊢[K₂] (fds f).mapHead r :
            let aux := (E₁.get η).block.auxSorts a
            let c' := c.cast aux.nctors_eq.symm
            ((I_a₂.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{
                (E₁.get η).block.auxLevels a ls}.subst
              (Fin.append ((inductiveMapHead r (E₁.get η).block).auxParams (r.apply η) a ls
                  (fun p => (ps p).mapHead r))
                fun previous : Fin f.val => (fds (previous.castLE f.isLt.le)).mapHead r) from
        this _ (hE.get_block _)
      rintro _ rfl
      simp only [inductiveMapHead, ctorMapHead, fieldMapHead, fin_append_mapHead,
        inductive_auxParams_mapHead] at hf ⊢
      exact hf
    have hrecFields : ∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
        E₂[Γ.mapHead r] ⊢[K₂] (recFds f).mapHead r :
          let I := (E₂.get (r.apply η)).block
          let aux := I.auxSorts a
          let I_a := (E₂.get aux.head).block
          let c' := c.cast aux.nctors_eq.symm
          ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
            I_a aux.head (I.auxLevels a ls) (I.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
            (Fin.append (I.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
              fun g => (fds (g.cast (aux.ctorArity_eq c).1)).mapHead r) := by
      intro f
      have hf := ihrecFields f
      dsimp only at hf ⊢
      suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = inductiveMapHead r (E₁.get η).block →
          E₂[Γ.mapHead r] ⊢[K₂] (recFds f).mapHead r :
            let aux := I₂.auxSorts a
            let I_a := (E₂.get aux.head).block
            let c' := c.cast aux.nctors_eq.symm
            ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
              I_a aux.head (I₂.auxLevels a ls) (I₂.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
              (Fin.append (I₂.auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
                fun g => (fds (g.cast (aux.ctorArity_eq c).1)).mapHead r) from
        this _ (hE.get_block η)
      rintro _ rfl
      suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
          I_a₂ = inductiveMapHead r (E₁.get ((E₁.get η).block.auxSorts a).head).block →
          E₂[Γ.mapHead r] ⊢[K₂] (recFds f).mapHead r :
            let aux := (E₁.get η).block.auxSorts a
            let c' := c.cast aux.nctors_eq.symm
            ((I_a₂.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
              I_a₂ (r.apply aux.head) ((E₁.get η).block.auxLevels a ls)
              ((inductiveMapHead r (E₁.get η).block).auxParams (r.apply η) a ls (fun p => (ps p).mapHead r))
              (Fin.append ((inductiveMapHead r (E₁.get η).block).auxParams (r.apply η) a ls
                  (fun p => (ps p).mapHead r))
                fun g => (fds (g.cast (aux.ctorArity_eq c).1)).mapHead r) from
        this _ (hE.get_block _)
      rintro _ rfl
      simpa [inductiveMapHead, ctorMapHead, inductive_auxParams_mapHead,
        fin_append_mapHead] using hf
    have htype : E₂[Γ.mapHead r] ⊢[K₂]
        E₂.auxIotaType (r.apply η) ls (fun p => (ps p).mapHead r)
          (fun t => (ms t).mapHead r) a c (fun f => (fds f).mapHead r)
          (fun f => (recFds f).mapHead r) : .sort u := by
      simpa [env_auxIotaType_mapHead hE] using ihtype
    have hlhs : E₂[Γ.mapHead r] ⊢[K₂]
        E₂.auxIotaLhs (r.apply η) ls u (fun p => (ps p).mapHead r)
          (fun t => (ms t).mapHead r) (fun t c₁ => (mins t c₁).mapHead r) a c
          (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) :
        E₂.auxIotaType (r.apply η) ls (fun p => (ps p).mapHead r)
          (fun t => (ms t).mapHead r) a c (fun f => (fds f).mapHead r)
          (fun f => (recFds f).mapHead r) := by
      simpa [env_auxIotaLhs_mapHead hE, env_auxIotaType_mapHead hE] using ihlhs
    have hrhs : E₂[Γ.mapHead r] ⊢[K₂]
        (E₂.get (r.apply η)).block.auxIotaRhs (r.apply η) ls u
          (fun p => (ps p).mapHead r) (fun t => (ms t).mapHead r)
          (fun t c₁ => (mins t c₁).mapHead r) a c
          (fun f => (fds f).mapHead r) (fun f => (recFds f).mapHead r) :
        E₂.auxIotaType (r.apply η) ls (fun p => (ps p).mapHead r)
          (fun t => (ms t).mapHead r) a c (fun f => (fds f).mapHead r)
          (fun f => (recFds f).mapHead r) := by
      simpa [hE.get_block, env_auxIotaType_mapHead hE] using ihrhs
    simpa [hE.get_block, env_auxIotaLhs_mapHead hE, env_auxIotaType_mapHead hE] using
      DefeqR.auxIota hallowed' hps hms hmins hfields hrecFields htype hlhs hrhs (hK _ _ hr)
  | quotDF _ _ hr ihα ihr => exact .quotDF ihα ihr (hK _ _ hr)
  | quotMkDF _ _ _ hr ihα ihr iha => exact .quotMkDF ihα ihr iha (hK _ _ hr)
  | quotLiftDF _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha =>
    rw [← hE.get_eqHead] at ihh
    exact .quotLiftDF ihα ihr ihβ ihf ihh iha (hK _ _ hr)
  | quotIndDF _ _ _ _ _ _ hr ihα ihr ihβ ihf iha ihresult =>
    exact .quotIndDF ihα ihr ihβ ihf iha ihresult (hK _ _ hr)
  | quotIota _ _ _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha ihlhs ihrhs =>
    rw [← hE.get_eqHead] at ihh
    exact .quotIota ihα ihr ihβ ihf ihh iha ihlhs ihrhs (hK _ _ hr)
  | delta _ _ hr ihtype ihvalue =>
    rw [← hE.get_constType] at ihtype
    rw [← hE.get_constType, ← hE.get_defValue] at ihvalue ⊢
    exact .delta ihtype ihvalue (hK _ _ hr)

theorem defeq_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) :
    E₁[Γ] ⊢ e₁ ≡ e₂ : t →
    E₂[Γ.mapHead r] ⊢ e₁.mapHead r ≡ e₂.mapHead r : t.mapHead r :=
  defeqR_mapHead hE (MapsToHeadRen.all_right .all r)

theorem defeqNoRec_mapHead {ι : IndSig} {I : Inductive ζ₁ ι}
    {Γ : Ctx (ζ₁.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ t : Expr (ζ₁.snoc (.inductive ι)) ℓ n}
    {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) :
    DefeqNoRec E₁ I Γ e₁ e₂ t →
    DefeqNoRec E₂ (inductiveMapHead r I) (Γ.mapHead (r.liftSelf (.inductive ι)))
      (e₁.mapHead (r.liftSelf (.inductive ι)))
      (e₂.mapHead (r.liftSelf (.inductive ι)))
      (t.mapHead (r.liftSelf (.inductive ι))) :=
  defeqR_mapHead (EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) hE rfl)
    (MapsToHeadRen.noRec_liftSelf r)

theorem typeEqR_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) (hK : MapsToHeadRen K₁ r K₂)
    {t₁ t₂ : Expr ζ₁ ℓ n} :
    TypeEqR E₁ K₁ Γ t₁ t₂ →
    TypeEqR E₂ K₂ (Γ.mapHead r) (t₁.mapHead r) (t₂.mapHead r) := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨u, h⟩ := h
    exact .single ⟨u, by simpa using defeqR_mapHead hE hK h⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem typeEq_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) {t₁ t₂ : Expr ζ₁ ℓ n} :
    E₁[Γ] ⊢ t₁ ≡ t₂ typ →
    E₂[Γ.mapHead r] ⊢ t₁.mapHead r ≡ t₂.mapHead r typ :=
  typeEqR_mapHead hE (MapsToHeadRen.all_right .all r)

theorem typeEqNoRec_mapHead {ι : IndSig} {I : Inductive ζ₁ ι}
    {Γ : Ctx (ζ₁.snoc (.inductive ι)) ℓ 0 n}
    {t₁ t₂ : Expr (ζ₁.snoc (.inductive ι)) ℓ n}
    {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) :
    TypeEqNoRec E₁ I Γ t₁ t₂ →
    TypeEqNoRec E₂ (inductiveMapHead r I) (Γ.mapHead (r.liftSelf (.inductive ι)))
      (t₁.mapHead (r.liftSelf (.inductive ι))) (t₂.mapHead (r.liftSelf (.inductive ι))) :=
  typeEqR_mapHead (EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) hE rfl)
    (MapsToHeadRen.noRec_liftSelf r)

theorem teleWFR_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) (hK : MapsToHeadRen K₁ r K₂)
    {P : Level ℓ → Prop} {T : Ctx ζ₁ ℓ n m} (h : TeleWFR E₁ K₁ P Γ T) :
    TeleWFR E₂ K₂ P (Γ.mapHead r) (T.mapHead r) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hu, ht⟩ := ht
    have ht' := defeqR_mapHead hE hK ht
    rw [Ctx.mapHead_append] at ht'
    exact .snoc ih ⟨u, hu, ht'⟩

theorem teleWF_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {P : Level ℓ → Prop} {T : Ctx ζ₁ ℓ n m} (h : TeleWF E₁ P Γ T) :
    TeleWF E₂ P (Γ.mapHead r) (T.mapHead r) :=
  teleWFR_mapHead hE (MapsToHeadRen.all_right .all r) h

theorem teleWFNoRec_mapHead {ι : IndSig} {I : Inductive ζ₁ ι}
    {P : Level ℓ → Prop} {Γ : Ctx (ζ₁.snoc (.inductive ι)) ℓ 0 n}
    {T : Ctx (ζ₁.snoc (.inductive ι)) ℓ n m}
    {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) (h : TeleWFNoRec E₁ I P Γ T) :
    TeleWFNoRec E₂ (inductiveMapHead r I) P
      (Γ.mapHead (r.liftSelf (.inductive ι))) (T.mapHead (r.liftSelf (.inductive ι))) :=
  teleWFR_mapHead (EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) hE rfl)
    (MapsToHeadRen.noRec_liftSelf r) h

theorem ctxWFR_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) (hK : MapsToHeadRen K₁ r K₂) :
    CtxWFR E₁ K₁ Γ → CtxWFR E₂ K₂ (Γ.mapHead r) := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, defeqR_mapHead hE hK ht⟩

theorem ctxWF_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) :
    E₁[Γ] ⊢ ok → E₂[Γ.mapHead r] ⊢ ok :=
  ctxWFR_mapHead hE (MapsToHeadRen.all_right .all r)

theorem inductiveBlockWF_mapHead {ι : IndSig} {I : Inductive ζ₁ ι}
    {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) (hI : InductiveBlockWF E₁ I) :
    InductiveBlockWF E₂ (inductiveMapHead r I) := by
  have hSnoc : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive (inductiveMapHead r I)))
      (r.liftSelf (.inductive ι)) :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) hE rfl
  have hStepComm : (Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen.comp r =
      (r.liftSelf (.inductive ι)).comp (Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen := by
    ext _ _; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact teleWF_mapHead hE hI.params
  · intro s
    exact teleWF_mapHead hE (hI.indices s)
  · intro s c
    have hc := hI.ctors s c
    refine ⟨?_, ?_, ?_⟩
    · intro f
      have hf := hc.ordinary f
      have hty := defeq_mapHead hE hf.typeExact
      refine ⟨by simpa [inductiveMapHead, ctorMapHead, fieldMapHead] using hty⟩
    · intro f
      have hf := hc.recursive f
      refine ⟨?_, ?_⟩
      · have htele := teleWF_mapHead hE hf.tele
        simpa [inductiveMapHead, ctorMapHead, recFieldMapHead] using htele
      · intro i
        have hi := defeqNoRec_mapHead hE (hf.indices i)
        have hΓ : (((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
            (Sigs.Prefix.step (sig := .inductive ι) .refl)).mapHead (r.liftSelf (.inductive ι)) =
            (((inductiveMapHead r I).params ++ ((inductiveMapHead r I).ctors s c).ordinaryTele) ++
              (((inductiveMapHead r I).ctors s c).recursive f).tele).map
              (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
          rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, ← hStepComm,
            ← Ctx.mapHead_comp]
          congr 1
          simp only [Ctx.mapHead_append, inductiveMapHead, ctorMapHead, recFieldMapHead,
            ctor_ordinaryTele_mapHead]
        rw [hΓ] at hi
        simpa [env_allIndexType_mapHead hSnoc, inductiveMapHead, ctorMapHead, recFieldMapHead] using hi
    · intro i
      have hi := defeq_mapHead hE (hc.targetIndices i)
      simpa [inductiveMapHead, ctorMapHead] using hi
  · intro a
    have ha := hI.auxSorts a
    refine ⟨?_, ?_, ?_⟩
    · intro hpos
      have hr := ha.relevance hpos
      change I.level ≤ I.level.imax ((E₂.get (r.apply (I.auxSorts a).head)).block.level{(I.auxSorts a).levels})
      rw [hE.get_block]
      exact hr
    · intro q
      have hp := defeqNoRec_mapHead hE (ha.params q)
      have hΓ : (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).mapHead
            (r.liftSelf (.inductive ι)) =
          (inductiveMapHead r I).params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
        rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, ← hStepComm,
          ← Ctx.mapHead_comp]
        rfl
      rw [hΓ] at hp
      have hblk : ((E₂.snoc (.inductive (inductiveMapHead r I))).get (.there (r.apply (I.auxSorts a).head))).block =
          inductiveMapHead (r.liftSelf (.inductive ι)) ((E₁.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block :=
        hSnoc.get_block (.there (I.auxSorts a).head)
      change DefeqNoRec E₂ (inductiveMapHead r I)
        ((inductiveMapHead r I).params.map (Sigs.Prefix.step .refl))
        ((I.auxSorts a).params q |>.mapHead (r.liftSelf (.inductive ι)))
        ((I.auxSorts a).params q |>.mapHead (r.liftSelf (.inductive ι)))
        (((E₂.snoc (.inductive (inductiveMapHead r I))).get (.there (r.apply (I.auxSorts a).head))).block.paramType
          (I.auxSorts a).levels (fun p => ((I.auxSorts a).params p).mapHead (r.liftSelf (.inductive ι))) q)
      have hpt := inductive_paramType_mapHead
        ((E₁.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block
        (r.liftSelf (.inductive ι)) (I.auxSorts a).levels (I.auxSorts a).params q
      rw [hpt] at hp
      rw [hblk]
      exact hp
    · intro c
      have hac := ha.ctors c
      have hΓF :
          (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
            (E₁.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c).mapHead
            (r.liftSelf (.inductive ι)) =
          (inductiveMapHead r I).params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
            (E₂.snoc (.inductive (inductiveMapHead r I))).allFieldTele .here Level.param .var (.inr a) c := by
        rw [Ctx.mapHead_append, env_allFieldTele_mapHead hSnoc]
        congr 1
        rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, ← hStepComm,
          ← Ctx.mapHead_comp]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · intro f
        have ht := teleWFNoRec_mapHead hE (hac.ihTele f)
        rw [hΓF] at ht
        exact ht
      · intro f i
        have hi := defeqNoRec_mapHead hE (hac.ihIndices f i)
        rw [Ctx.mapHead_append, hΓF] at hi
        rw [env_allIndexType_mapHead hSnoc] at hi
        exact hi
      · intro f
        have hcv := typeEqNoRec_mapHead hE (hac.ihConv f)
        rw [← ctx_get_mapHead, hΓF, ctx_pi_mapHead, inductive_sortType_mapHead] at hcv
        rw [← hSnoc.get_block .here] at hcv
        exact hcv

theorem eq_block_mapHead (r : HeadRen ζ₁ ζ₂) :
    inductiveMapHead r (Eq.block (ζ := ζ₁)) = Eq.block (ζ := ζ₂) := by
  simp only [Eq.block, inductiveMapHead, Inductive.mk.injEq]
  refine ⟨rfl, funext fun s => rfl, trivial, funext fun s => funext fun c => ?_, funext fun a => Fin.elim0 a⟩
  rcases s with ⟨s, hs⟩
  rcases c with ⟨c, hc⟩
  have hs0 : s = 0 := by omega
  have hc0 : c = 0 := by
    subst hs0; simp at hc; omega
  subst hs0; subst hc0
  simp only [Eq.ctorDecl, ctorMapHead, Ctor.mk.injEq]
  exact ⟨funext fun f => Fin.elim0 f, funext fun f => Fin.elim0 f, funext fun i => rfl⟩

end TypingMapHead

end Layered.Check
