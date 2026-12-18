import Layered.Stateful.HostBridge
import Layered.Check.Stage1Bridge
import Layered.Check.NameScoping
import Model.Inductive.Collapse

/-!
# Stage worlds of a checked inductive block

A stage of the checked block runs in the physical world after the block's formers are declared.
Its engine results are read in a family-axiom world: the host's environment extended by one axiom
per former (`FormerEv.expEnv`, or `FormerEv.pubEnv` with the primary formers only). A former without
constructor or recursor rows is used by the engine only as a constant of its type, so the stage world
reads each former (a stage head) as an axiom (`Layered.Check.rekindWorld`).

* `keepOfStage`, `stageWorld`: the predecessor cone, the stage heads and the undeclared names of `W`,
  with the heads re-kinded to axioms.
* `keepClosed_stage`, `knownKept_stage`: the restriction is a closed subworld that keeps the
  resolved `Nat`/`Bool` builtins.
* `stage_world_agrees`: the stage world agrees with the family-axiom
  logical world at a host of the cone. The predecessor rows are coupled in `W` with the heads masked
  (`PhysWorldCoupled (maskWorld W (headSet heads))`), since a fresh head may be a fixed spelling.
  Resolved `Nat`/`Bool` heads are excluded: a successful self-declaration of `Nat` or `Bool` gets its
  block evidence from the reserved checks (`builtins.rs`) and not from these worlds.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement (Occurrence BindingTable fixedSpellings)
open Layered.Nbe
open Metalean.Checker.Value (punitEnv)

namespace Layered.Stateful.HostBridge

open Layered.Check (rekindWorld maskWorld Stage1World RekindMotive LocalsSubClosed CleanInputs
  maskForm derives_strengthen_stage1 derives_rekind_stage1)

/-- The stage heads as a predicate on handles. -/
def headSet (heads : List U32) (n : U32) : Bool := heads.contains n

/-- The stage mask: a row of the predecessor cone, a stage head, or a name `W` does not declare. -/
noncomputable def keepOfStage (W : World) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) (heads : List U32) (n : U32) : Bool :=
  keepOfCone C decodeName n || headSet heads n || (W.decl n).isNone

/-- The stage world: `W` restricted to `keepOfStage`, with each stage head read as an axiom. -/
noncomputable def stageWorld (W : World) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) (heads : List U32) : World :=
  rekindWorld (headSet heads) (restrictWorld W (keepOfStage W C decodeName heads))

/-- The stage heads' own rows: safe, closed terms whose names are kept, and whose `all` lists name
heads only. A head's listed constructor names are undeclared in `W` itself, hence kept. -/
structure StageHeadsClosed (W : World) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) (heads : List U32) : Prop where
  safe : ∀ h ∈ heads, ∀ d, W.decl h = some d → d.Safe
  noFree : ∀ h ∈ heads, ∀ d, W.decl h = some d → NoFree W.node d.ty
  typeNames : ∀ h ∈ heads, ∀ d, W.decl h = some d → ∀ c, CTermNames W.node d.ty c →
    keepOfStage W C decodeName heads c = true
  strClean : ∀ h ∈ heads, ∀ d, W.decl h = some d → Layered.Check.CTermHasStr W.node d.ty →
    StringKnownKept W (keepOfStage W C decodeName heads)
  allHeads : ∀ h ∈ heads, ∀ d np ni ctors rec refl nst all res idx, W.decl h = some d →
    d.kind = .Inductive np ni ctors rec refl nst all res idx → ∀ m ∈ all.val, m ∈ heads
  ctorsUndeclared : ∀ h ∈ heads, ∀ d np ni ctors rec refl nst all res idx, W.decl h = some d →
    d.kind = .Inductive np ni ctors rec refl nst all res idx → ∀ c ∈ ctors.val, W.decl c = none

/-- The stage restriction is a closed subworld: the cone by `ConeRefsClosed`, coupled in `W` with
the heads masked, and the heads by `StageHeadsClosed` and `Stage1World`. -/
theorem keepClosed_stage {W : World} {g : GenContextC} {decodeName : U32 → Option Model.Name}
    {C : List Model.Row} {heads : List U32}
    (hc : PhysWorldCoupled (maskWorld W (headSet heads)) g decodeName C)
    (hclosed : ConeRefsClosed C)
    (hstrC : ∀ h r d, r ∈ C → decodeName h = some r.name → W.decl h = some d →
      (Layered.Check.CTermHasStr W.node d.ty ∨
       (∃ val hints, d.kind = .Definition val hints ∧ Layered.Check.CTermHasStr W.node val) ∨
       (∃ np ni nm nmin rules k ind rl, d.kind = .Recursor np ni nm nmin rules k ind ∧
         rl ∈ rules.val ∧ Layered.Check.CTermHasStr W.node rl.rhs)) →
      StringKnownKept W (keepOfStage W C decodeName heads))
    (hheads : StageHeadsClosed W C decodeName heads)
    (hbare : Stage1World (restrictWorld W (keepOfStage W C decodeName heads)) (headSet heads)) :
    KeepClosed W (keepOfStage W C decodeName heads) := by
  let keep := keepOfStage W C decodeName heads
  let masked := maskWorld W (headSet heads)
  have keepCone : ∀ n, keepOfCone C decodeName n = true → keep n = true := by
    intro n h
    simp [keep, keepOfStage, h]
  have keepHead : ∀ n, headSet heads n = true → keep n = true := by
    intro n h
    simp [keep, keepOfStage, h]
  have unmasked : ∀ n d, masked.decl n = some d → headSet heads n = false ∧ W.decl n = some d :=
    fun _ _ hd => Layered.Check.maskWorld_decl_some hd
  have maskRead : ∀ n d, headSet heads n = false → W.decl n = some d → masked.decl n = some d := by
    intro n d h hd
    simpa [masked, maskWorld, h] using hd
  have coneClosed : KeepClosed masked keep := by
    refine keepClosed_of_coneRefsClosed_of_keep hc hclosed keepCone ?_ ?_
    · intro n d hk hd
      obtain ⟨off, read⟩ := unmasked n d hd
      simpa [keep, keepOfStage, off, read] using hk
    · intro n r d hr hname hd hstr
      exact hstrC n r d hr hname (unmasked n d hd).2 hstr
  have headKind : ∀ n d, headSet heads n = true → W.decl n = some d →
      ∃ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx := by
    intro n d on hd
    obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, hd', kind, _⟩ := hbare.isIndNoCtor n on
    have read : (restrictWorld W keep).decl n = some d := by
      simpa [restrictWorld, keepHead n on] using hd
    exact ⟨np, ni, ctors, rec, refl, nst, all, res, idx, Option.some.inj (read.symm.trans hd') ▸ kind⟩
  have headMem : ∀ n, headSet heads n = true → n ∈ heads := by
    intro n h
    simpa [headSet] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d m hk hd edge
    cases on : headSet heads n with
    | false =>
      apply coneClosed.rowClosed n d m hk (maskRead n d on hd)
      exact edge.transfer (fun _ read => maskRead n _ on read) (fun _ _ read => read)
    | true =>
      have mem := headMem n on
      obtain ⟨np, ni, ctors, rec, refl, nst, all, res, idx, kind⟩ := headKind n d on hd
      cases edge with
      | ty read names => exact hheads.typeNames n mem _ read m names
      | indCtor read ctorKind ctorMem =>
        have none := hheads.ctorsUndeclared n mem _ _ _ _ _ _ _ _ _ _ read ctorKind m ctorMem
        simp [keepOfStage, none]
      | indAll read allKind allMem =>
        have member := hheads.allHeads n mem _ _ _ _ _ _ _ _ _ _ read allKind m allMem
        exact keepHead m (by simpa [headSet] using member)
      | defVal read _ other _
      | recRuleCtor read other _
      | recRuleRhs read other _ _
      | ctorInduct read other
      | recInduct read other =>
        rw [Option.some.inj (read.symm.trans hd), kind] at other
        cases other
  · intro n d hk hd
    cases on : headSet heads n with
    | false => exact coneClosed.declSafe n d hk (maskRead n d on hd)
    | true => exact hheads.safe n (headMem n on) d hd
  · intro n d hk hd
    cases on : headSet heads n with
    | false => exact coneClosed.declNoFree n d hk (maskRead n d on hd)
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, kind⟩ := headKind n d on hd
      refine ⟨hheads.noFree n (headMem n on) d hd, ?_, ?_⟩
      · intro _ _ other
        rw [kind] at other
        cases other
      · intro _ _ _ _ _ _ _ _ other _
        rw [kind] at other
        cases other
  · intro n d hk hd
    cases on : headSet heads n with
    | false => exact coneClosed.declStrClean n d hk (maskRead n d on hd)
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, kind⟩ := headKind n d on hd
      refine ⟨hheads.strClean n (headMem n on) d hd, ?_, ?_⟩
      · intro _ _ other
        rw [kind] at other
        cases other
      · intro _ _ _ _ _ _ _ _ other
        rw [kind] at other
        cases other

/-- The resolved `Nat`/`Bool` builtins of `W` are kept: a declared one is safe, so it is a cone
row or a head. -/
theorem knownKept_stage {W : World} {g : GenContextC} {decodeName : U32 → Option Model.Name}
    {C : List Model.Row} {heads : List U32}
    (hc : PhysWorldCoupled (maskWorld W (headSet heads)) g decodeName C) :
    KnownKept W (keepOfStage W C decodeName heads) := by
  have promote : ∀ n, (keepOfCone C decodeName n ||
      ((maskWorld W (headSet heads)).decl n).isNone) = true →
      keepOfStage W C decodeName heads n = true := by
    intro n h
    cases on : headSet heads n with
    | false => simpa [maskWorld, keepOfStage, on] using h
    | true => simp [keepOfStage, on]
  obtain ⟨nat, zero, succ, yes, no⟩ := knownKept_of_coupled hc
  exact ⟨fun n h => promote n (nat n h), fun n h => promote n (zero n h),
    fun n h => promote n (succ n h), fun n h => promote n (yes n h), fun n h => promote n (no n h)⟩

/-- The reserved spellings `stage_world_agrees` excludes as head targets. A `Nat` or `Bool` former
needs constructor support for `reservedBuiltins` that a stage does not have yet; a head spelled as one
of the four reserved constructors would give a literal or native result support the predecessor world
lacks. Successful reserved validation rules out the latter. -/
def reservedSpellings : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false]

section
open Layered.Check
open Leap.EndStatement (ExprDenotes IndBlockDecor denoteCoord)
open Leap.SessionTheory (FormerEv axEnv axEnvPrefix axEnvPrefix_sigs famAxHeadOf axEnvAux_get_fam)

private theorem stage_occ_names {P : Model.Pred} {ν : Model.Renaming}
    {decode : U32 → Option Model.Name} {C : List Model.Row} {k : Nat}
    {family : Fin k → Model.Name} {headOf : Fin k → U32}
    (inj : ∀ a b n, decode a = some n → decode b = some n → a = b)
    (hosts : Model.Hosts P ν C)
    (hi : Function.Injective family) (hf : ∀ j, P.ρ.coord (family j) = none)
    (heads : Function.Injective headOf) (disjoint : ∀ j, keepOfCone C decode (headOf j) = false) :
    ∃ assign : Occurrence → Option Model.Name,
      (∀ a b n, assign a = some n → assign b = some n → a = b) ∧
      (∀ n r, r ∈ C → decode n = some r.name → assign (handleOcc n) = some (ν.f r.name)) ∧
      ∀ j, assign (handleOcc (headOf j)) = some (family j) := by
  classical
  let R (o : Occurrence) (a : Model.Name) :=
    (∃ h r, o = handleOcc h ∧ r ∈ C ∧ decode h = some r.name ∧ a = ν.f r.name) ∨
    (∃ j, o = handleOcc (headOf j) ∧ a = family j)
  have different (r : Model.Row) (mem : r ∈ C) (j) : ν.f r.name ≠ family j := by
    obtain ⟨rc, _, _, _, coord, -⟩ := P.denotes.reads _ (hosts r mem)
    change P.ρ.coord (ν.f r.name) = some rc at coord
    intro eq
    rw [eq, hf] at coord
    cases coord
  have unique : ∀ {a b o}, R o a → R o b → a = b := by
    have occ : Function.Injective handleOcc := fun _ _ h => UScalar.eq_of_val_eq (congrArg Occurrence.eventIdx h)
    have off (j r) (mem : r ∈ C) (dec : decode (headOf j) = some r.name) : False := by
      have on := keepOfCone_eq_true_iff.mpr ⟨r, mem, dec⟩
      rw [disjoint] at on
      cases on
    rintro a b o (⟨n, r, rfl, hr, dec, rfl⟩ | ⟨j, rfl, rfl⟩)
      (⟨m, t, same, ht, dec', rfl⟩ | ⟨i, same, rfl⟩)
    · cases occ same
      exact congrArg ν.f (Option.some.inj (dec.symm.trans dec'))
    · exact (off i r hr ((occ same) ▸ dec)).elim
    · exact (off j t ht ((occ same).symm ▸ dec')).elim
    · exact congrArg family (heads (occ same))
  let assign (o : Occurrence) := if h : ∃ a, R o a then some h.choose else none
  have hit {o a} (h : R o a) : assign o = some a := by
    have h' : ∃ b, R o b := ⟨_, h⟩
    exact (dite_eq_left h').trans (congrArg some (unique h'.choose_spec h))
  have inv {o a} (h : assign o = some a) : R o a := by
    unfold assign at h
    split at h
    · rename_i h'
      exact Option.some.inj h ▸ h'.choose_spec
    · cases h
  refine ⟨assign, ?_, fun n r hr dec => hit (.inl ⟨n, r, rfl, hr, dec, rfl⟩),
    fun j => hit (.inr ⟨j, rfl, rfl⟩)⟩
  intro o o' n h h'
  rcases inv h with ⟨x, r, rfl, hr, dx, rfl⟩ | ⟨j, rfl, rfl⟩ <;>
    rcases inv h' with ⟨y, t, rfl, ht, dy, eq⟩ | ⟨i, rfl, eq⟩
  · exact congrArg handleOcc (inj _ _ _ dx ((ν.inj eq).symm ▸ dy))
  · exact (different r hr i eq).elim
  · exact (different t ht j eq.symm).elim
  · exact congrArg (fun z => handleOcc (headOf z)) (hi eq)

private theorem stage_table {P : Model.Pred} {ν : Model.Renaming}
    {decode : U32 → Option Model.Name} {C : List Model.Row} {ℓ k : Nat}
    (fe : FormerEv P.E ℓ k) {family : Fin k → Model.Name} {headOf : Fin k → U32}
    (g : GenContextC) (inj : ∀ a b n, decode a = some n → decode b = some n → a = b)
    (hosts : Model.Hosts P ν C)
    (hi : Function.Injective family) (hf : ∀ j, P.ρ.coord (family j) = none)
    (heads : Function.Injective headOf) (disjoint : ∀ j, keepOfCone C decode (headOf j) = false) :
    let roles := Model.axRoles P.ρ fe.A family hi hf k (Nat.le_refl k)
    ∃ B : BindingTable (axEnv P.E fe.A) (Model.axPre P.pre fe.A k (Nat.le_refl k)),
      (∀ n, B.resolve n = if keepOfCone C decode n || headSet (List.ofFn headOf) n
        then some (handleOcc n) else none) ∧
      (∀ n r, r ∈ C → decode n = some r.name → B.coord (handleOcc n) = roles.coord (ν.f r.name)) ∧
      (∀ j, B.coord (handleOcc (headOf j)) = roles.coord (family j)) ∧
      (∀ sp, B.support sp = (g.resolve sp).bind fun h => B.resolve h) ∧
      (∀ {ι} (η : Head _ (.inductive ι)), B.indDecor η = roles.indDecor η) ∧
      BindingTableExtends (predBindingTable P ν g decode C inj) B (axEnvPrefix P.E fe.A k (Nat.le_refl k)) := by
  intro roles
  obtain ⟨assign, unique, old, new⟩ := stage_occ_names inj hosts hi hf heads disjoint
  let resolve (n : U32) := if keepOfCone C decode n || headSet (List.ofFn headOf) n
    then some (handleOcc n) else none
  let B : BindingTable (axEnv P.E fe.A) (Model.axPre P.pre fe.A k (Nat.le_refl k)) :=
    { resolve := resolve
      coord := fun o => (assign o).bind roles.coord
      indDecor := roles.indDecor
      support := fun sp => (g.resolve sp).bind resolve
      coordInj := by
        intro a b rc ha hb
        obtain ⟨x, hx, ax⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨y, hy, ay⟩ := Option.bind_eq_some_iff.mp hb
        exact unique a b x hx ((roles.coordInj _ _ _ ax ay).symm ▸ hy)
      seedPriv := by
        intro o rc h
        obtain ⟨x, -, ax⟩ := Option.bind_eq_some_iff.mp h
        exact roles.seedPriv x rc ax }
  have mono : ∀ n occ, (predBindingTable P ν g decode C inj).resolve n = some occ → B.resolve n = some occ := by
    intro n occ hit
    change (if keepOfCone C decode n then some (handleOcc n) else none) = some occ at hit
    split at hit
    · rename_i keep
      simpa only [B, resolve, keep, Bool.true_or, ↓reduceIte] using hit
    · cases hit
  have ext := Model.axRoles_extends P.ρ fe.A family hi hf k (Nat.le_refl k)
  refine ⟨B, fun _ => rfl, ?_, ?_, fun _ => rfl, fun _ => rfl,
    ext.pre_sigs, mono, ?_, ?_, ext.indDecor_mono⟩
  · intro n r mem dec
    simp only [B, old n r mem dec, Option.bind_some]
  · intro j
    simp only [B, new j, Option.bind_some]
  · intro o rc hit
    classical
    dsimp only [predBindingTable] at hit
    split at hit
    · rename_i h
      have spec := h.2.2.choose_spec.choose_spec
      have eq : o = handleOcc h.2.2.choose := by
        cases o
        exact Occurrence.mk.injEq .. |>.mpr ⟨h.1, spec.1.symm, h.2.1⟩
      rw [eq]
      change (assign _).bind roles.coord = _
      rw [old _ _ spec.2.1 spec.2.2]
      exact ext.coord_mono _ _ hit
    · cases hit
  · intro sp occ hit
    change (g.resolve sp).bind resolve = some occ
    dsimp only [predBindingTable] at hit
    cases h : g.resolve sp with
    | none => rw [h] at hit; cases hit
    | some n => rw [h] at hit; exact mono n occ hit

private theorem stage_decor {P : Model.Pred} {ℓ k : Nat} {fe : FormerEv P.E ℓ k}
    {family : Fin k → Model.Name} {hi : Function.Injective family}
    {hf : ∀ j, P.ρ.coord (family j) = none}
    {ι : IndSig} (η : Head P.ζ (.inductive ι))
    (d : IndBlockDecor (axEnv P.E fe.A) (η.map (axEnvPrefix P.E fe.A k (Nat.le_refl k)).sigs))
    (h : (Model.axRoles P.ρ fe.A family hi hf k (Nat.le_refl k)).indDecor
      (η.map (axEnvPrefix P.E fe.A k (Nat.le_refl k)).sigs) = some d) :
    ∃ d₀ : IndBlockDecor P.E η, P.ρ.indDecor η = some d₀ ∧
      d = d₀.map (axEnvPrefix P.E fe.A k (Nat.le_refl k)) := by
  obtain ⟨η₁, d₀, hη₁, hd₀, _⟩ :=
    Model.axRoles_indDecor_reflect k (Nat.le_refl k) h
  have hη : η = η₁ := by
    apply Model.head_map_famAxPrefix_inj k
    simpa only [axEnvPrefix_sigs] using hη₁
  subst η₁
  have hmono := (Model.axRoles_extends P.ρ fe.A family hi hf k (Nat.le_refl k)).indDecor_mono η d₀ hd₀
  rw [h] at hmono
  exact ⟨d₀, hd₀, Option.some.inj hmono⟩

private noncomputable abbrev stageBase (W : World) (C : List Model.Row) (decode : U32 → Option Model.Name)
    (heads : List U32) : World :=
  restrictWorld (maskWorld W (headSet heads)) (keepOfCone C decode)

private theorem stage_off {W : World} {C : List Model.Row} {decode : U32 → Option Model.Name}
    {heads : List U32} {n : U32} (off : headSet heads n = false) :
    (stageWorld W C decode heads).decl n = (stageBase W C decode heads).decl n := by
  cases h : W.decl n <;> cases hk : keepOfCone C decode n <;>
    simp [stageWorld, rekindWorld, restrictWorld, keepOfStage, stageBase, maskWorld, off, h, hk, rekindDecl]

private theorem stage_on {W : World} {C : List Model.Row} {decode : U32 → Option Model.Name}
    {heads : List U32} {n : U32} (on : headSet heads n = true) :
    (stageWorld W C decode heads).decl n = (W.decl n).map (fun d => { d with kind := .Axiom }) := by
  cases h : W.decl n <;> simp [stageWorld, rekindWorld, restrictWorld, keepOfStage, on, h, rekindDecl]

private theorem stage_reserved_off {g : GenContextC} {k : Nat} {headOf : Fin k → U32}
    (reserved : ∀ sp ∈ reservedSpellings, ∀ j, g.resolve sp ≠ some (headOf j))
    {sp : Lean.Name} (member : sp ∈ reservedSpellings) {n : U32} (hit : g.resolve sp = some n) :
    headSet (List.ofFn headOf) n = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  have inside : n ∈ List.ofFn headOf := by simpa [headSet] using on
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
  exact reserved _ member j hit

private theorem stage_native {W : World} {C : List Model.Row} {decode : U32 → Option Model.Name}
    {k : Nat} {headOf : Fin k → U32} {g : GenContextC}
    (known : GenKnownMatch (maskWorld W (headSet (List.ofFn headOf))) g)
    (reserved : ∀ sp ∈ reservedSpellings, ∀ j, g.resolve sp ≠ some (headOf j))
    {op : native.Op} {x y : Nat} {r : CVal}
    (h : NativeResult (stageWorld W C decode (List.ofFn headOf)) op x y r) :
    NativeResult (stageBase W C decode (List.ofFn headOf)) op x y r := by
  let V := stageWorld W C decode (List.ofFn headOf)
  let U := stageBase W C decode (List.ofFn headOf)
  have transfer {sp : Lean.Name} (mem : sp ∈ reservedSpellings) {slot : Option U32}
      (eq : slot = g.resolve sp) :
      (∃ b, V.ReservedSafe slot b ∧ V.Named b List.nil r) → ∃ b, U.ReservedSafe slot b ∧ U.Named b List.nil r := by
    rintro ⟨b, ⟨hit, d, row, safe⟩, c, fits, val⟩
    have same : V.decl b = U.decl b := stage_off (stage_reserved_off reserved mem (eq.symm.trans hit))
    rw [same] at row
    unfold World.ClassFits World.cls at fits
    rw [same] at fits
    exact ⟨b, ⟨hit, d, row, safe⟩, c, fits, val⟩
  cases op <;> try exact h
  all_goals
    simp only [NativeResult] at h ⊢
    split at h <;> rename_i cond <;> simp only [cond, ↓reduceIte]
    · exact transfer (sp := `Bool.true) (by decide) known.bool_true h
    · exact transfer (sp := `Bool.false) (by decide) known.bool_false h

private theorem stage_head_index {k : Nat} {headOf : Fin k → U32} {n : U32}
    (on : headSet (List.ofFn headOf) n = true) : ∃ j, headOf j = n :=
  List.mem_ofFn.mp (by simpa [headSet] using on)

private theorem stage_safe {W : World} {C : List Model.Row} {decode : U32 → Option Model.Name}
    {k : Nat} {headOf : Fin k → U32} {g : GenContextC}
    (hc : PhysWorldCoupled (maskWorld W (headSet (List.ofFn headOf))) g decode C)
    (safe : ∀ j d, W.decl (headOf j) = some d → d.Safe)
    (bare : Stage1World (restrictWorld W (keepOfStage W C decode (List.ofFn headOf)))
      (headSet (List.ofFn headOf))) (n : U32) :
    (keepOfCone C decode n || headSet (List.ofFn headOf) n) = true ↔
      ∃ d, (stageWorld W C decode (List.ofFn headOf)).decl n = some d ∧ d.Safe := by
  cases on : headSet (List.ofFn headOf) n with
  | false =>
    rw [stage_off on, Bool.or_false]
    constructor
    · intro keep
      obtain ⟨r, mem, dec⟩ := keepOfCone_eq_true_iff.mp keep
      obtain ⟨d, row, matchRow⟩ := hc.coneRow _ _ mem dec
      have good := hc.coneSafe r mem
      exact ⟨d, by simp only [stageBase, restrictWorld, keep, ↓reduceIte, row],
        matchRow.unsafeEq.trans good.1, matchRow.partialEq.trans good.2⟩
    · rintro ⟨d, row, -⟩
      simp only [stageBase, restrictWorld] at row
      split at row
      · assumption
      · cases row
  | true =>
    obtain ⟨j, rfl⟩ := stage_head_index on
    obtain ⟨d, _, _, _, _, _, _, _, _, _, row, -⟩ := bare.isIndNoCtor _ on
    simp only [restrictWorld, keepOfStage, on, Bool.or_true, Bool.true_or, ↓reduceIte] at row
    rw [stage_on on, row]
    exact iff_of_true (by simp) ⟨_, rfl, safe j d row⟩

private theorem stage_spells {W : World} {g : GenContextC} {resolve : U32 → Option Occurrence}
    {support : Lean.Name → Option Occurrence}
    (safe : ∀ n o, resolve n = some o → ∃ d, W.decl n = some d ∧ d.Safe)
    (res : ∀ n d, W.decl n = some d → d.Safe → ∃ o, resolve n = some o)
    (slot : ∀ sp, support sp = (g.resolve sp).bind resolve) (sp : Lean.Name) :
    match g.resolve sp with
    | none => support sp = none
    | some n =>
      match W.decl n with
      | some d =>
        if d.unsafe_ = false ∧ d.partial_ = false then
          ∃ occ, resolve n = some occ ∧ support sp = some occ
        else support sp = none
      | none => support sp = none := by
  rw [slot]
  cases g.resolve sp with
  | none => rfl
  | some n =>
    dsimp only [Option.bind_some]
    cases hit : resolve n with
    | none =>
      cases row : W.decl n with
      | none => rfl
      | some d =>
        simp only
        split
        · rename_i good
          obtain ⟨_, bad⟩ := res n d row good
          rw [hit] at bad
          cases bad
        · trivial
    | some o =>
      obtain ⟨d, row, good⟩ := safe n o hit
      simp only [row, good.1, good.2, and_self, ↓reduceIte]
      exact ⟨o, rfl⟩

private theorem stage_cast_map {ζ ζ' : Sigs} {m n : Nat} (e : m = n)
    (x : Expr ζ m 0) (f : Sigs.Prefix ζ ζ') :
    (e ▸ x.map f : Expr ζ' n 0) = (e ▸ x : Expr ζ n 0).map f := by
  subst n
  rfl

private theorem stage_read {P : Model.Pred} {ν : Model.Renaming} {W : World} {g : GenContextC}
    {decode : U32 → Option Model.Name} {C : List Model.Row} {psN : List Model.Name} {k : Nat}
    (fe : FormerEv P.E psN.length k) {hnd : psN.Nodup}
    {B : BindingTable (axEnv P.E fe.A) (Model.axPre P.pre fe.A k (Nat.le_refl k))}
    (hc : PhysWorldCoupled W g decode C)
    (ext : BindingTableExtends (predBindingTable P ν g decode C hc.decodeInj) B
      (axEnvPrefix P.E fe.A k (Nat.le_refl k)))
    {ps : List U32} {hpsnd : ps.Nodup} {u p : Bool}
    (j : Fin k) {d : DeclInfo} {occ : Occurrence}
    (kind : d.kind = .Axiom)
    (coord : B.coord occ = some (.const .axiom psN.length (famAxHeadOf P.ζ psN.length k j)))
    (params : d.params.map decode = psN.map some)
    {t : Model.Term}
    (tree : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decode d.ty t)
    (refs : ∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm) (levels : t.LevelsIn psN)
    (nat : TermHasNatTree t → NatLitInCone W g C decode)
    (str : ∀ text, TermHasString text t → StrLitHeadsInCone W g C decode text)
    (read : Model.CertReads P.E P.ρ psN hnd .nil (fun _ => none) (t.rename ν) (fe.A j)) :
    RowReadsAsC ⟨_, axEnv P.E fe.A, Leap.SessionTheory.axEnv_envWF P.wf
      (fun i => ⟨fe.uA i, fe.A_typed i⟩), Model.axPre P.pre fe.A k (Nat.le_refl k), B,
      nodesOfWorld W, srcLevelsOfWorld W, ps, hpsnd, u, p⟩ d occ := by
  have pair : List.Forall₂ (fun h nm => decode h = some nm) d.params psN := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at params
    exact params
  have nd := nodup_of_decode pair hnd
  let pre := axEnvPrefix P.E fe.A k (Nat.le_refl k)
  refine rowReadsAsC_axiom (hnd := nd) (A := (fe.A j).map pre.sigs) (u := fe.uA j)
    pair.length_eq.symm kind coord ?_ ?_ ?_ ?_
  · unfold pre
    rw [axEnvPrefix_sigs]
    exact axEnvAux_get_fam P.E fe.A k (Nat.le_refl k) j
  · rw [stage_cast_map]
    exact exprDenotes_map_env ext (fun _ _ h => h) (fun _ _ h => h)
      (reads_to_exprDenotes (hndH := nd) (hndN := hnd) hc pair .nil tree refs levels nat str
        (reads_cast_nil _ read.1))
  · rw [stage_cast_map]
    exact exprProjTeleOK_map_env ext (fun _ _ h => h)
      ((exprProjTeleOK_iff_projTeleOK hc tree refs).mpr (projTele_cast pair.length_eq.symm read.2))
  · exact Defeq.map pre (fe.A_typed j)

/-- **Stage world agreement for a family of checked formers.** Each cone handle keeps its
predecessor occurrence and receives the corresponding mapped role. Each fresh handle `headOf j`
receives the axiom role for `family j`. The two sets of occurrences are disjoint by physical
absence from the cone and their names are disjoint by freshness in the host.

The family may consist of all expanded heads or just the primary ones. Its types are read
over the predecessor, with their literal support in the cone. The telescope conversions in
`fe` allow projection judgments to descend from the family-axiom environment. -/
theorem stage_world_agrees {P : Model.Pred} {ν : Model.Renaming} {W : World} {g : GenContextC}
    {K : U32 → Prop} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {psN : List Model.Name} {k : Nat}
    {fe : Leap.SessionTheory.FormerEv P.E psN.length k}
    {family : Fin k → Model.Name} {hi : Function.Injective family}
    {hf : ∀ j, P.ρ.coord (family j) = none}
    {hnd : psN.Nodup} {headOf : Fin k → U32}
    {ps : List U32} {hpsnd : ps.Nodup} {u p : Bool}
    (hc : PhysWorldCoupled (maskWorld W (headSet (List.ofFn headOf))) g decodeName C)
    (hHosts : Model.Hosts P ν C) (hClosed : ConeRefsClosed C)
    (hNatVer : ConeNativeVerified P ν (maskWorld W (headSet (List.ofFn headOf))) g decodeName C hc)
    (hheadInj : Function.Injective headOf)
    (hheadSafe : ∀ j d, W.decl (headOf j) = some d → d.Safe)
    (hheadsOut : ∀ j, keepOfCone C decodeName (headOf j) = false)
    (hreserved : ∀ sp ∈ reservedSpellings, ∀ j, g.resolve sp ≠ some (headOf j))
    (hbare : Stage1World (restrictWorld W (keepOfStage W C decodeName (List.ofFn headOf)))
      (headSet (List.ofFn headOf)))
    (hheadTypes : ∀ j d, W.decl (headOf j) = some d →
      d.params.map decodeName = psN.map some ∧
      ∃ t : Model.Term,
        PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d.ty t ∧
        (∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm) ∧ t.LevelsIn psN ∧
        (TermHasNatTree t → NatLitInCone (maskWorld W (headSet (List.ofFn headOf))) g C decodeName) ∧
        (∀ text, TermHasString text t →
          StrLitHeadsInCone (maskWorld W (headSet (List.ofFn headOf))) g C decodeName text) ∧
        Model.CertReads P.E P.ρ psN hnd .nil (fun _ => none) (t.rename ν) (fe.A j)) :
    ∃ B : BindingTable (Leap.SessionTheory.axEnv P.E fe.A)
        (Model.axPre P.pre fe.A k (Nat.le_refl _)),
      (∀ n, B.resolve n =
        if keepOfCone C decodeName n || headSet (List.ofFn headOf) n then some (handleOcc n)
        else none) ∧
      (∀ n r, r ∈ C → decodeName n = some r.name →
        B.coord (handleOcc n) =
          (Model.axRoles P.ρ fe.A family hi hf k (Nat.le_refl _)).coord (ν.f r.name)) ∧
      (∀ j, B.coord (handleOcc (headOf j)) =
        (Model.axRoles P.ρ fe.A family hi hf k (Nat.le_refl _)).coord
          (family j)) ∧
      (∀ sp, B.support sp = (g.resolve sp).bind fun h => B.resolve h) ∧
      (∀ {ι} (η : Head _ (.inductive ι)), B.indDecor η =
        (Model.axRoles P.ρ fe.A family hi hf k (Nat.le_refl _)).indDecor η) ∧
      BindingTableExtends (predBindingTable P ν g decodeName C hc.decodeInj) B
        (axEnvPrefix P.E fe.A k (Nat.le_refl k)) ∧
      WorldAgreesC (stageWorld W C decodeName (List.ofFn headOf)) g K
        { ζ := _
          E := Leap.SessionTheory.axEnv P.E fe.A
          hE := Leap.SessionTheory.axEnv_envWF P.wf (fun j => ⟨fe.uA j, fe.A_typed j⟩)
          pre := Model.axPre P.pre fe.A k (Nat.le_refl _)
          B := B
          nodes := nodesOfWorld W
          srcLevels := srcLevelsOfWorld W
          ps := ps
          hnodup := hpsnd
          unsafe_ := u
          partial_ := p } := by
  let heads := List.ofFn headOf
  let masked := maskWorld W (headSet heads)
  let V := stageWorld W C decodeName heads
  let U := stageBase W C decodeName heads
  let pre := axEnvPrefix P.E fe.A k (Nat.le_refl k)
  obtain ⟨B, resolve, cone, head, slot, decor, ext⟩ :=
    stage_table fe g hc.decodeInj hHosts hi hf hheadInj hheadsOut
  refine ⟨B, resolve, cone, head, slot, decor, ext, ?_⟩
  let old := predBindingTable P ν g decodeName C hc.decodeInj
  have base := worldAgreesC_of_hosts (K := K) (ps := ps) (hnd := hpsnd) (u := u) (p := p)
    hc hHosts hClosed hNatVer
  have safe (n occ) (hit : B.resolve n = some occ) : ∃ d, V.decl n = some d ∧ d.Safe := by
    apply (stage_safe hc hheadSafe hbare n).mp
    rw [resolve] at hit
    split at hit
    · assumption
    · cases hit
  have resolves (n d) (row : V.decl n = some d) (good : d.Safe) : ∃ occ, B.resolve n = some occ :=
    ⟨_, (resolve n).trans (ite_eq_left ((stage_safe hc hheadSafe hbare n).mpr ⟨d, row, good⟩))⟩
  have back (n occ) (off : headSet heads n = false) (hit : B.resolve n = some occ) :
      old.resolve n = some occ := by
    rw [resolve, off, Bool.or_false] at hit
    exact hit
  have backCoord (n occ) (off : headSet heads n = false) (hit : B.resolve n = some occ) :
      ∃ rc, old.coord occ = some rc := by
    have oldHit := back n occ off hit
    change (if keepOfCone C decodeName n then some (handleOcc n) else none) = some occ at oldHit
    split at oldHit
    · rename_i keep
      cases oldHit
      obtain ⟨r, mem, dec⟩ := keepOfCone_eq_true_iff.mp keep
      obtain ⟨rc, _, _, _, coord, -⟩ := P.denotes.reads _ (hHosts r mem)
      exact ⟨rc, (predBindingTable_coord_eq mem dec).trans coord⟩
    · cases oldHit
  have reserved {sp : Lean.Name} (member : sp ∈ reservedSpellings) (n : U32) (d : DeclInfo)
      (hit : g.resolve sp = some n) (row : V.decl n = some d) (good : d.Safe) :
      g.resolve sp = some n ∧ ∃ d₀, U.decl n = some d₀ ∧ d₀.Safe :=
    ⟨hit, d, (stage_off (stage_reserved_off hreserved member hit)).symm.trans row, good⟩
  have known := hc.knownMatch
  refine worldAgrees_extend_step_lifted base pre ext (fun _ _ h => h) (fun _ _ h => h)
    ?_ ?_ safe (fun n d _ => resolves n d) (fun sp _ => stage_spells safe resolves slot sp)
    ⟨known.nat, known.nat_zero, known.nat_succ, known.string, known.string_of_list, known.char_,
      known.char_of_nat, known.list, known.list_nil, known.list_cons, known.bool_true, known.bool_false,
      known.eager_reduce, known.and_⟩ base.nodesAgree base.nodesAgreeInv base.srcLevelsAgree base.levelsAgree
    ?_ (fun n d hit row good => .inl (reserved (by decide) n d hit row good))
    (fun n d hit row good => .inl (reserved (by decide) n d hit row good))
    (fun n d hit row good => .inl (reserved (by decide) n d hit row good))
    (fun n d hit row good => .inl (reserved (by decide) n d hit row good)) ?_ ?_ ?_
  · intro ι η d h
    change B.indDecor _ = some d at h
    rw [decor] at h
    exact stage_decor η d h
  · intro n d occ row hit
    change V.decl n = some d at row
    change B.resolve n = some occ at hit
    cases on : headSet heads n with
    | false => exact .inl ⟨(stage_off on).symm.trans row, back n occ on hit⟩
    | true =>
      obtain ⟨j, rfl⟩ := stage_head_index on
      rw [resolve, on, Bool.or_true, ite_eq_left rfl] at hit
      cases hit
      rw [show V.decl _ = _ from stage_on on] at row
      obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp row
      obtain ⟨params, t, tree, refs, levels, nat, str, read⟩ := hheadTypes j d' hd
      exact .inr (stage_read (ν := ν) (ps := ps) (hpsnd := hpsnd) (u := u) (p := p)
        fe hc ext j (d := {d' with kind := .Axiom}) rfl
        ((head j).trans (Model.axRoles_coord_fam _ _ _ _ _ _ _ j j.isLt))
        params tree refs levels nat str read)
  · intro n d occ ι η s c row hit coord
    cases on : headSet heads n with
    | false => exact .inl ⟨(stage_off on).symm.trans row, back n occ on hit, backCoord n occ on hit⟩
    | true =>
      obtain ⟨j, rfl⟩ := stage_head_index on
      change B.resolve _ = some occ at hit
      rw [resolve, on, Bool.or_true, ite_eq_left rfl] at hit
      cases hit
      change B.coord _ = some (.ctor η s c) at coord
      rw [head, Model.axRoles_coord_fam _ _ _ _ _ _ _ j j.isLt] at coord
      cases coord
  · intro n op x y r occ rc cls nat auth result hit coord
    have eq : V.cls n = .Definition := cls.1
    have off : headSet heads n = false := by
      cases on : headSet heads n with
      | false => rfl
      | true =>
        unfold World.cls at eq
        rw [show V.decl _ = _ from stage_on on] at eq
        cases hd : W.decl n <;> rw [hd] at eq <;> cases eq
    obtain ⟨rc₀, oldHit⟩ := backCoord n occ off hit
    have hcls : U.cls n = .Definition := by
      unfold World.cls
      rw [← stage_off off]
      exact eq
    exact .inl ⟨rc₀, ⟨hcls, cls.2⟩, nat, auth, stage_native known hreserved result,
      back n occ off hit, oldHit, Option.some.inj (coord.symm.trans (ext.coord_mono _ _ oldHit))⟩
  · intro ι η s c empty ℓ ls j proj
    have sigs := (Model.axRoles_extends P.ρ fe.A family hi hf k (Nat.le_refl k)).pre_sigs
    have unit : Head.here.map (Model.axPre P.pre fe.A k (Nat.le_refl k)).sigs =
        (Model.punitHead P).map pre.sigs := by
      rw [sigs]
      exact (Head.functor _).map_comp_apply P.pre.sigs pre.sigs Head.here
    dsimp only [predLogicalWorld] at proj ⊢
    rw [unit, Env.get_map pre η, Entry.block_map] at proj
    unfold pre at proj
    rw [axEnvPrefix_sigs] at proj
    exact Model.genericProjOK_descend_axEnv fe (Model.punitHead_block P) proj
  · intro ι η d hd
    change B.indDecor η = some d at hd
    rw [decor] at hd
    obtain ⟨η₀, -, eq, -⟩ := Model.axRoles_indDecor_reflect k (Nat.le_refl k) hd
    exact .inl ⟨η₀, eq⟩

end

end Layered.Stateful.HostBridge
