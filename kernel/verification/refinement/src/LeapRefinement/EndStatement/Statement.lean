module

public import LeapRefinement.EndStatement.Realizes

/-!
# End Statement: `WorldFamily`, `Coherent`, `QueryPost`, `PhysicalAt`, `ExactAt`, `KernelSound`, Premises, and `KernelConsistentStmt`

World families, coherence, query postconditions, physical and semantic accounting, premises,
and consistency for the M1–M3 alphabets (`Allowed 1`, `Allowed 2`, `Allowed 3`). M4 constructs
are outside this M1–M3 statement.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### Support cuts, `CutPred`, `Selection`, `requiredCompletedCuts`, `WorldFamily`, `Coherent` -/

/-- Support history cuts required by an M1–M3 compulsory observation `o`. -/
def obsSupportCuts : Obs → List HistoryCut
  | .boundary _ _ => []
  | .currentState _ _ H _ _ _ _ => [H]
  | .savedFrame _ _ fr => [fr.cut]
  | .settledState _ _ H _ => [H]
  | .retainedPrefix _ _ H _ => [H]
  | .freshReceipt _ _ settledBase _ _ => [settledBase]
  | .duplicateReceipt _ _ H _ _ _ _ _ => [H]
  | .queryObs _ _ H _ _ _ _ _ _ _ _ => [H]
  | .discrepancy _ _ => []

/-- Predecessor relation on M1–M3 `HistoryCut` (`h₁` is a reflexive-transitive prefix of `h₂`). -/
inductive CutPred : HistoryCut → HistoryCut → Prop where
  | refl (h : HistoryCut) : CutPred h h
  | snoc {h₁ h₂ : HistoryCut} {ev : SubmittedRecord} :
      CutPred h₁ h₂ → CutPred h₁ (.snoc h₂ ev)

/-- Finite selection of compulsory observations from `observations p`. -/
abbrev Selection (p : RustPrefix) := List (Fin (observations p).length)

/-- `requiredCompletedCuts J` for M1–M3:
the predecessor closure of the selected observations' settled cuts. For a pending `freshReceipt`,
includes its settled base `H`, not its provisional predecessors. -/
def requiredCompletedCuts {p : RustPrefix} (J : Selection p) (h : HistoryCut) : Prop :=
  ∃ (j : Fin (observations p).length), j ∈ J ∧
    ∃ hRoot ∈ obsSupportCuts (observations p)[j], CutPred h hRoot

/-- Logical world family `WorldFamily p J` for M1–M3:
assigns a `World` to every required completed cut and its predecessors via a `Diagram`, with
no witness-chosen `baseWorld`/`replayRel` predicates. -/
structure WorldFamily (p : RustPrefix) (J : Selection p) where
  diagram : Diagram
  coversReq : ∀ h, requiredCompletedCuts J h → diagram.inDom h

/-- Coherent world family predicate `Coherent D` for M1–M3:
every cut in `D.diagram` has scope-invariant `coord` AND `indDecor` maps across all `ReadScope`s,
and agrees with `ScopeResolveEq` at every completed scope. -/
def Coherent {p : RustPrefix} {J : Selection p} (D : WorldFamily p J) : Prop :=
  ∀ h (hh : D.diagram.inDom h),
    let W := D.diagram.world h hh
    (∀ sc₁ sc₂ o, (W.atScope sc₁).coord o = (W.atScope sc₂).coord o) ∧
    (∀ sc₁ sc₂ {ι} (η : Head W.ζ (.«inductive» ι)),
      (W.atScope sc₁).indDecor η = (W.atScope sc₂).indDecor η) ∧
    ScopeResolveEq h W

/-! ### Query syntax peeling, safe scoping, and `QueryPost` (M3) -/

/-- Peel the first `n` written `Lam`/`Let` binders of expression handle `e` in `nodes`. -/
def peelWrittenBinders (nodes : Nat → Option Kernel.expr_ast.Node) :
    Nat → U32 → Option (List (U32 ⊕ (U32 × U32)) × U32)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes e.val with
    | some (.Lam t b) =>
      (peelWrittenBinders nodes n b).map fun (bs, body) => (.inl t :: bs, body)
    | some (.Let t v b) =>
      (peelWrittenBinders nodes n b).map fun (bs, body) => (.inr (t, v) :: bs, body)
    | _ => none

/-- Peel `n` written `Pi` binders of expression handle `e` in `nodes` (for `inferUnder` return). -/
def peelWrittenPis (nodes : Nat → Option Kernel.expr_ast.Node) :
    Nat → U32 → Option (List U32 × U32)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes e.val with
    | some (.Pi t b) =>
      (peelWrittenPis nodes n b).map fun (doms, body) => (t :: doms, body)
    | _ => none

/-- Peel `n` written `Lam` binders of expression handle `e` in `nodes` (for `whnfUnder` return). -/
def peelWrittenLams (nodes : Nat → Option Kernel.expr_ast.Node) :
    Nat → U32 → Option (List U32 × U32)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes e.val with
    | some (.Lam t b) =>
      (peelWrittenLams nodes n b).map fun (doms, body) => (t :: doms, body)
    | _ => none

/-- Safe scoped query universe test. -/
inductive SafeScopedUniv (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32) :
    U32 → Prop where
  | zero {l} : levels l.val = some .Zero → SafeScopedUniv levels ps l
  | param {l p} : levels l.val = some (.Param p) → p ∈ ps → SafeScopedUniv levels ps l
  | succ {l a} : levels l.val = some (.Succ a) → SafeScopedUniv levels ps a → SafeScopedUniv levels ps l
  | max {l a b} : levels l.val = some (.Max a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l
  | imax {l a b} : levels l.val = some (.IMax a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l

/-- Safe scoped query expression test: requires only actually-used implicit literal
support names (`N(0)` needs `Nat.zero` only, not `Nat.succ`; `L([])` needs `List.nil` and
`Char` only, not `List.cons`/`Char.ofNat`). -/
inductive SafeScopedExpr {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (arenas : CapturedArenas) (ps : List U32) :
    Nat → U32 → Prop where
  | bound {d e idx} : arenas.nodes e.val = some (.Bound idx) → idx.val < d →
      SafeScopedExpr B arenas ps d e
  | sort {d e l} : arenas.nodes e.val = some (.«Sort» l) →
      SafeScopedUniv arenas.levels ps l → SafeScopedExpr B arenas ps d e
  | const {d e c us} : arenas.nodes e.val = some (.Const c us) →
      (∃ occ rc, B.resolve c = some occ ∧ B.coord occ = some rc) →
      (∀ l ∈ UniverseArgs.toList us, SafeScopedUniv arenas.levels ps l) →
      SafeScopedExpr B arenas ps d e
  | app {d e f a} : arenas.nodes e.val = some (.App f a) →
      SafeScopedExpr B arenas ps d f → SafeScopedExpr B arenas ps d a →
      SafeScopedExpr B arenas ps d e
  | lam {d e t b} : arenas.nodes e.val = some (.Lam t b) →
      SafeScopedExpr B arenas ps d t → SafeScopedExpr B arenas ps (d + 1) b →
      SafeScopedExpr B arenas ps d e
  | pi {d e t b} : arenas.nodes e.val = some (.Pi t b) →
      SafeScopedExpr B arenas ps d t → SafeScopedExpr B arenas ps (d + 1) b →
      SafeScopedExpr B arenas ps d e
  | letE {d e t v b} : arenas.nodes e.val = some (.Let t v b) →
      SafeScopedExpr B arenas ps d t → SafeScopedExpr B arenas ps d v →
      SafeScopedExpr B arenas ps (d + 1) b → SafeScopedExpr B arenas ps d e
  | proj {d e o idx s} : arenas.nodes e.val = some (.Proj o idx s) →
      (∃ occ rc, B.resolve o = some occ ∧ B.coord occ = some rc) →
      SafeScopedExpr B arenas ps d s → SafeScopedExpr B arenas ps d e
  | natLit {d e k} : arenas.nodes e.val = some (.Nat k) →
      (∃ o₁ rc₁, B.support `Nat.zero = some o₁ ∧ B.coord o₁ = some rc₁) →
      (k.val > 0 → ∃ o₂ rc₂, B.support `Nat.succ = some o₂ ∧ B.coord o₂ = some rc₂) →
      SafeScopedExpr B arenas ps d e
  | strLit {d e s} : arenas.nodes e.val = some (.Str s) →
      (∀ nm ∈ [`String.ofList, `List.nil, `Char],
        ∃ o rc, B.support nm = some o ∧ B.coord o = some rc) →
      (s.toList ≠ [] →
        (∀ nm ∈ [`List.cons, `Char.ofNat, `Nat.zero],
          ∃ o rc, B.support nm = some o ∧ B.coord o = some rc) ∧
        ((∃ c ∈ s.toList, c.toNat > 0) →
          ∃ o rc, B.support `Nat.succ = some o ∧ B.coord o = some rc)) →
      SafeScopedExpr B arenas ps d e

/-- Reading of a list of peeled written λ/let binders into a `LocalTele`. -/
inductive PeelTeleDenotes {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (arenas : CapturedArenas) (ps : List U32) (hnodup : ps.Nodup) :
    List (U32 ⊕ (U32 × U32)) → {n m : Nat} → LocalTele ζ ps.length n m → Prop where
  | nil : PeelTeleDenotes E B arenas ps hnodup List.nil .nil
  | snocVar {bs n m} {Ξ : LocalTele ζ ps.length n m} {t A} :
      PeelTeleDenotes E B arenas ps hnodup bs Ξ →
      ExprDenotes E .all B arenas.nodes arenas.levels ps hnodup Ξ (fun _ => none) t A →
      PeelTeleDenotes E B arenas ps hnodup (bs ++ [.inl t]) (Ξ.snocVar A)
  | snocLet {bs n m} {Ξ : LocalTele ζ ps.length n m} {t v A V} :
      PeelTeleDenotes E B arenas ps hnodup bs Ξ →
      ExprDenotes E .all B arenas.nodes arenas.levels ps hnodup Ξ (fun _ => none) t A →
      ExprDenotes E .all B arenas.nodes arenas.levels ps hnodup Ξ (fun _ => none) v V →
      PeelTeleDenotes E B arenas ps hnodup (bs ++ [.inr (t, v)]) (Ξ.snocLet A V)

/-- Exact domain-by-domain comparison of the `n` returned Π/λ binder domains `doms` (in
`postArenas`) against the `n` peeled source binders of `Ξ`.
Each returned domain `d` is read in `postArenas`
under its preceding source prefix telescope `Ξ'` and required to be `TypedRead`-coherent and
definitionally equal (after prior let substitutions `Ξ'.letSubst`) to that binder's source domain
`A` — for BOTH `snocVar` AND `snocLet` binders. -/
inductive ReturnedDomainsMatch {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (BPost : BindingTable E pre) (postArenas : CapturedArenas)
    (ps : List U32) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → List U32 → Prop where
  | nil :
      ReturnedDomainsMatch E BPost postArenas ps hnodup .nil List.nil
  | snocVar {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {A : Expr ζ ps.length n}
      {doms : List U32} {d : U32} {D : Expr ζ ps.length n} {u : Level ps.length} :
      ReturnedDomainsMatch E BPost postArenas ps hnodup Ξ doms →
      TypedRead E .all BPost postArenas.nodes postArenas.levels ps hnodup Ξ (fun _ => none)
        d D (.sort u) →
      E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ A.subst Ξ.letSubst : .sort u →
      ReturnedDomainsMatch E BPost postArenas ps hnodup (Ξ.snocVar A) (doms ++ [d])
  | snocLet {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {A v : Expr ζ ps.length n}
      {doms : List U32} {d : U32} {D : Expr ζ ps.length n} {u : Level ps.length} :
      ReturnedDomainsMatch E BPost postArenas ps hnodup Ξ doms →
      TypedRead E .all BPost postArenas.nodes postArenas.levels ps hnodup Ξ (fun _ => none)
        d D (.sort u) →
      E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ A.subst Ξ.letSubst : .sort u →
      ReturnedDomainsMatch E BPost postArenas ps hnodup (Ξ.snocLet A v) (doms ++ [d])

/-- Query semantic postcondition `QueryPost`:
reads input handles in `preArenas` and returned result in `postArenas`, compares every
returned Π/λ domain (including let-introduced locals) in its preceding source prefix telescope
after `letSubst` via `ReturnedDomainsMatch`, and requires `TypedRead` on every returned body. -/
def QueryPost (W : World) (epoch eventIdx : Nat)
    (kind : QueryKind) (params : List U32) (arg1 : U32) (arg2 : Option U32) (n : Usize)
    (result : QueryResultVal) (preArenas postArenas : CapturedArenas) : Prop :=
  let scPre : ReadScope := { epoch, eventIdx, arenas := preArenas, stage := .completed }
  let scPost : ReadScope := { epoch, eventIdx, arenas := postArenas, stage := .completed }
  let BPre := W.atScope scPre
  let BPost := W.atScope scPost
  ∀ (hnodup : params.Nodup),
    SafeScopedExpr BPre preArenas params 0 arg1 →
    (∀ b, arg2 = some b → SafeScopedExpr BPre preArenas params 0 b) →
    ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
      peelWrittenBinders preArenas.nodes n.val arg1 = some (bs₁, body₁) →
      ∀ (m : Nat) (Ξ : LocalTele W.ζ params.length n.val m),
        PeelTeleDenotes W.E BPre preArenas params hnodup bs₁ Ξ →
        LocalTeleWF W.E Ξ →
        match kind, result with
        | .infer, .expr res =>
          ∃ (piDoms : List U32) (resBody : U32)
            (e T : Expr W.ζ params.length n.val) (uT : Level params.length),
            peelWrittenPis postArenas.nodes n.val res = some (piDoms, resBody) ∧
            ReturnedDomainsMatch W.E BPost postArenas params hnodup Ξ piDoms ∧
            TypedRead W.E .all BPost postArenas.nodes postArenas.levels params hnodup Ξ (fun _ => none)
              resBody T (.sort uT) ∧
            TypedRead W.E .all BPre preArenas.nodes preArenas.levels params hnodup Ξ (fun _ => none)
              body₁ e (T.subst Ξ.letSubst) ∧
            W.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT ∧
            W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T.subst Ξ.letSubst
        | .whnf, .expr res =>
          ∀ (e : Expr W.ζ params.length n.val) (T : Expr W.ζ params.length m),
            ExprDenotes W.E .all BPre preArenas.nodes preArenas.levels params hnodup Ξ (fun _ => none) body₁ e →
            W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T →
            ∃ (lamDoms : List U32) (resBody : U32) (w : Expr W.ζ params.length n.val),
              peelWrittenLams postArenas.nodes n.val res = some (lamDoms, resBody) ∧
              ReturnedDomainsMatch W.E BPost postArenas params hnodup Ξ lamDoms ∧
              TypedRead W.E .all BPost postArenas.nodes postArenas.levels params hnodup Ξ (fun _ => none)
                resBody w T ∧
              W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ w.subst Ξ.letSubst : T
        | .defEq, .flag true =>
          ∀ (b : U32), arg2 = some b →
            ∀ (bs₂ : List (U32 ⊕ (U32 × U32))) (body₂ : U32),
              peelWrittenBinders preArenas.nodes n.val b = some (bs₂, body₂) →
              ∀ (e₁ e₂ : Expr W.ζ params.length n.val) (T : Expr W.ζ params.length m),
                ExprDenotes W.E .all BPre preArenas.nodes preArenas.levels params hnodup Ξ (fun _ => none) body₁ e₁ →
                ExprDenotes W.E .all BPre preArenas.nodes preArenas.levels params hnodup Ξ (fun _ => none) body₂ e₂ →
                W.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T →
                W.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T →
                W.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T
        | .defEq, .flag false => True
        | _, _ => False

/-! ### Physical equations of the M4 inspections and view naming -/

/-- Physical lookup of key `n` in a `U32`-keyed storage map through the extracted lookup. -/
noncomputable def lookupU32Key {V : Type} [MapRecord (U32 × V)] (m : Kernel.storage.Map U32 V) (n : U32) :
    Result (Option V) :=
  Kernel.storage.Map.get
    Kernel.U32.Insts.CoreHashHash
    core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    Kernel.U32.Insts.CoreHashHash
    core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    (Kernel.core.borrow.Borrow.Blanket U32)
    MapRecord.record
    m n

/-- The current view routes display name `n` to `c`: its view-local copy, else `n` itself. -/
def RoutesTo (inp : Kernel.parse.Input) (n c : U32) : Prop :=
  lookupU32Key inp.views.«local» n = Result.ok (some c) ∨
  (lookupU32Key inp.views.«local» n = Result.ok none ∧ c = n)

/-- `n` is neither a recorded nor a minted copy in `inp`'s views. -/
def NotCopy (inp : Kernel.parse.Input) (n : U32) : Prop :=
  lookupU32Key inp.views.copy_of n = Result.ok none ∧ lookupU32Key inp.views.minted n = Result.ok none

/-- `r` is the display name of `n` (`parse/views.rs:826-848`): a copy's original, also inside the
names derived from a copy, read in the views of `inp` with the names keyed by `keys` after the
call. -/
inductive DisplayOf (inp : Kernel.parse.Input) (keys : Nat → Option Kernel.env.NameKey) :
    U32 → U32 → Prop where
  | copy {n d} : lookupU32Key inp.views.copy_of n = Result.ok (some d) → DisplayOf inp keys n d
  | minted {n d} : lookupU32Key inp.views.copy_of n = Result.ok none →
      lookupU32Key inp.views.minted n = Result.ok (some d) → DisplayOf inp keys n d
  | root {n} : NotCopy inp n → keys n.val = some .Root → DisplayOf inp keys n n
  | strSame {n p s} : NotCopy inp n → keys n.val = some (.Str p s) → DisplayOf inp keys p p →
      DisplayOf inp keys n n
  | strNew {n p s p' r} : NotCopy inp n → keys n.val = some (.Str p s) → DisplayOf inp keys p p' →
      p' ≠ p → keys r.val = some (.Str p' s) → DisplayOf inp keys n r
  | numSame {n p k} : NotCopy inp n → keys n.val = some (.Num p k) → DisplayOf inp keys p p →
      DisplayOf inp keys n n
  | numNew {n p k p' r} : NotCopy inp n → keys n.val = some (.Num p k) → DisplayOf inp keys p p' →
      p' ≠ p → keys r.val = some (.Num p' k) → DisplayOf inp keys n r

/-- The value an inspection returns, read from the input's physical cells and maps. -/
def InspectSpec (inp : Kernel.parse.Input) : (op : InspectOp) → op.Ret → Prop
  | .getDecl n, .Ok d => lookupDeclInMap inp.env.decls n = Result.ok (some d)
  | .getDecl n, .Err _ => lookupDeclInMap inp.env.decls n = Result.ok none
  | .nameKey n, k => arenaCell inp.env.name_keys n.val = some k
  | .nameText n, t => arenaCell inp.env.names n.val = some t
  | .nameCount, c => c.val = arenaLen inp.env.names
  | .getLevel l, u => arenaCell inp.t.u.levels l.val = some u
  | .getNode e, x => termCell inp.t.scope e.val = some x
  | .termCounts, c => c.1.val = arenaLen inp.t.scope.packed ∧ c.2.val = arenaLen inp.t.u.levels
  | .visibleConstant n, c => RoutesTo inp n c
  | .declared n, r => r = true ↔ ∃ c d, RoutesTo inp n c ∧
      lookupDeclInMap inp.env.decls c = Result.ok (some d) ∧
      Kernel.parse.views.ModuleViews.visible inp.views c = Result.ok true
  | .repeated n, r => r = true ↔ (∃ v, lookupU32Key inp.views.copies n = Result.ok (some v)) ∨
      ∃ c, lookupU32Key inp.views.«local» n = Result.ok (some c)
  | .viewGeneration, g => g = inp.views.generation

/-! ### Unconditional physical accounting `PhysicalAt` and semantic `ExactAt` (Block 6) -/

/-- Exact bidirectional row-level equality `map(inp) ≐ entries`: `entries` has duplicate-free
keys, every `(key, decl)` in `entries` equals
`lookupDeclInMap inp.env.decls key`, and every entry in `inp.env.decls` appears in `entries` with
the exact same `Decl` (catching missing rows, extra rows, AND replaced rows at the same key!). -/
def PhysicalCatalogueEq (inp : Kernel.parse.Input) (entries : List InstalledEntry) : Prop :=
  (entries.map InstalledEntry.key).Nodup ∧
  (∀ e ∈ entries, lookupDeclInMap inp.env.decls e.key = Result.ok (some e.decl)) ∧
  (∀ (k : U32) (d : Kernel.env.Decl),
    lookupDeclInMap inp.env.decls k = Result.ok (some d) →
    ∃ e ∈ entries, e.key = k ∧ e.decl = d)

/-- Retained-prefix inclusion `entries ⊑ map(inp)`:
used on poisoned/failed inputs and `retainedPrefix`, where working debris may remain in `inp`. -/
def PhysicalCatalogueSub (inp : Kernel.parse.Input) (entries : List InstalledEntry) : Prop :=
  (entries.map InstalledEntry.key).Nodup ∧
  ∀ e ∈ entries, lookupDeclInMap inp.env.decls e.key = Result.ok (some e.decl)

/-- Exact settled `InstalledEntry` list reconstructed from a completed M1–M3 `HistoryCut`. -/
def cutInstalledEntries (h : HistoryCut) : List InstalledEntry :=
  (cutNamedRows h).map fun (k, o, d, _) => { key := k, occ := o, settled := true, decl := d }

/-! ### Independent 128-bit structural fingerprint specification -/

def specFpSeed : Nat := 0x243f6a8885a308d313198a2e03707344

def specFpMix (h word : UInt64) : UInt64 :=
  let h := h ^^^ word
  let h := h * 0x9e3779b97f4a7c15
  let h := h ^^^ (h >>> 31)
  let h := h * 0xbf58476d1ce4e5b9
  let h := h ^^^ (h >>> 29)
  h * 0x94d049bb133111eb

def specFpRotL29 (w : UInt64) : UInt64 :=
  (w <<< 29) ||| (w >>> 35)

def specFpAbsorb (h : Nat) (word : UInt64) : Nat :=
  let hi64 : UInt64 := UInt64.ofNat (h >>> 64)
  let lo64 : UInt64 := UInt64.ofNat (h % (2 ^ 64))
  let hi := specFpMix hi64 word
  let lo := specFpMix lo64 (specFpRotL29 word ^^^ 0xa4093822299f31d0)
  (hi.toNat <<< 64) ||| lo.toNat

def specFpAbsorbWide (h word : Nat) : Nat :=
  specFpAbsorb (specFpAbsorb h (UInt64.ofNat (word >>> 64))) (UInt64.ofNat (word % (2 ^ 64)))

def specFpPackLe (shift : Nat) : List UInt8 → UInt64
  | [] => 0
  | b :: rest => (b.toUInt64 <<< UInt64.ofNat shift) ||| specFpPackLe (shift + 8) rest

def specFpBytesLoop (h : Nat) : List UInt8 → Nat
  | [] => h
  | b :: rest =>
    let bs := b :: rest
    let word := specFpPackLe 0 (bs.take 8)
    specFpBytesLoop (specFpAbsorb h word) (bs.drop 8)
termination_by bs => bs.length
decreasing_by
  simp_wf

def specFpAbsorbBytes (h : Nat) (bs : List UInt8) : Nat :=
  specFpBytesLoop (specFpAbsorb h (UInt64.ofNat bs.length)) bs

def specFpNatToWords (n : Nat) : List UInt64 :=
  if h : n = 0 then []
  else UInt64.ofNat (n % (2 ^ 64)) :: specFpNatToWords (n / (2 ^ 64))
termination_by n
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def specFpAbsorbNat (h n : Nat) : Nat :=
  let ws := specFpNatToWords n
  ws.foldl specFpAbsorb (specFpAbsorb h (UInt64.ofNat ws.length))

/-- Independent 128-bit structural fingerprint of a `NameKey` in `keys` (`identical.rs:217-240`). -/
inductive SpecFpName (keys : Nat → Option Kernel.env.NameKey) : U32 → Nat → Prop where
  | root {n} :
      keys n.val = some .Root →
      SpecFpName keys n (specFpAbsorb specFpSeed 30)
  | str {n p s hp} :
      keys n.val = some (.Str p s) →
      SpecFpName keys p hp →
      SpecFpName keys n
        (specFpAbsorbBytes (specFpAbsorbWide (specFpAbsorb specFpSeed 31) hp)
          (s.val.map fun b => b.val.toUInt8))
  | num {n p k hp} :
      keys n.val = some (.Num p k) →
      SpecFpName keys p hp →
      SpecFpName keys n
        (specFpAbsorbNat (specFpAbsorbWide (specFpAbsorb specFpSeed 32) hp) k.val)

/-- Independent 128-bit structural fingerprint of a `Univ` in `(keys, levels)` (`identical.rs:241-271`). -/
inductive SpecFpLevel (keys : Nat → Option Kernel.env.NameKey)
    (levels : Nat → Option Kernel.level_ast.Univ) : U32 → Nat → Prop where
  | zero {l} :
      levels l.val = some .Zero →
      SpecFpLevel keys levels l (specFpAbsorb specFpSeed 0)
  | param {l p hp} :
      levels l.val = some (.Param p) →
      SpecFpName keys p hp →
      SpecFpLevel keys levels l (specFpAbsorbWide (specFpAbsorb specFpSeed 1) hp)
  | succ {l a ha} :
      levels l.val = some (.Succ a) →
      SpecFpLevel keys levels a ha →
      SpecFpLevel keys levels l (specFpAbsorbWide (specFpAbsorb specFpSeed 2) ha)
  | max {l a b ha hb} :
      levels l.val = some (.Max a b) →
      SpecFpLevel keys levels a ha →
      SpecFpLevel keys levels b hb →
      SpecFpLevel keys levels l (specFpAbsorbWide (specFpAbsorbWide (specFpAbsorb specFpSeed 3) ha) hb)
  | imax {l a b ha hb} :
      levels l.val = some (.IMax a b) →
      SpecFpLevel keys levels a ha →
      SpecFpLevel keys levels b hb →
      SpecFpLevel keys levels l (specFpAbsorbWide (specFpAbsorbWide (specFpAbsorb specFpSeed 4) ha) hb)

/-- Independent declaration-identity fingerprint of constant `n` in `preInp` (M1–M3 local identity:
present in `preInp.env.decls` → `ModuleIdentity::Local(0), row = n`; `identical.rs:201-215`). -/
def SpecFpConstId (preInp : Kernel.parse.Input) (n : U32) (h : Nat) : Prop :=
  (∃ d, lookupDeclInMap preInp.env.decls n = Result.ok (some d)) ∧
  h = specFpAbsorb (specFpAbsorb (specFpAbsorb specFpSeed 41) 0) (UInt64.ofNat n.val)

/-- Independent 128-bit structural fingerprint of an expression `e` in `preInp`
 (`declaration/identical.rs:273-331`).
Stated directly as the specified structural fold rather than re-invoking the extracted
`Fingerprints.expr` implementation. -/
inductive SpecFpExpr (preInp : Kernel.parse.Input) : U32 → Nat → Prop where
  | bound {e i} :
      termCell preInp.t.scope e.val = some (.Bound i) →
      SpecFpExpr preInp e (specFpAbsorb (specFpAbsorb specFpSeed 10) (UInt64.ofNat i.val))
  | free {e i} :
      termCell preInp.t.scope e.val = some (.Free i) →
      SpecFpExpr preInp e (specFpAbsorb (specFpAbsorb specFpSeed 11) (UInt64.ofNat i.val))
  | sort {e l hl} :
      termCell preInp.t.scope e.val = some (.«Sort» l) →
      SpecFpLevel (arenaCell preInp.env.name_keys) (arenaCell preInp.t.u.levels) l hl →
      SpecFpExpr preInp e (specFpAbsorbWide (specFpAbsorb specFpSeed 12) hl)
  | const {e n us hid hls} :
      termCell preInp.t.scope e.val = some (.Const n us) →
      SpecFpConstId preInp n hid →
      List.Forall₂ (SpecFpLevel (arenaCell preInp.env.name_keys) (arenaCell preInp.t.u.levels))
        (UniverseArgs.toList us) hls →
      SpecFpExpr preInp e
        (hls.foldl specFpAbsorbWide
          (specFpAbsorb (specFpAbsorbWide (specFpAbsorb specFpSeed 13) hid)
            (UInt64.ofNat (UniverseArgs.toList us).length)))
  | app {e a b ha hb} :
      termCell preInp.t.scope e.val = some (.App a b) →
      SpecFpExpr preInp a ha →
      SpecFpExpr preInp b hb →
      SpecFpExpr preInp e (specFpAbsorbWide (specFpAbsorbWide (specFpAbsorb specFpSeed 14) ha) hb)
  | lam {e a b ha hb} :
      termCell preInp.t.scope e.val = some (.Lam a b) →
      SpecFpExpr preInp a ha →
      SpecFpExpr preInp b hb →
      SpecFpExpr preInp e (specFpAbsorbWide (specFpAbsorbWide (specFpAbsorb specFpSeed 15) ha) hb)
  | pi {e a b ha hb} :
      termCell preInp.t.scope e.val = some (.Pi a b) →
      SpecFpExpr preInp a ha →
      SpecFpExpr preInp b hb →
      SpecFpExpr preInp e (specFpAbsorbWide (specFpAbsorbWide (specFpAbsorb specFpSeed 16) ha) hb)
  | letE {e a b c ha hb hc} :
      termCell preInp.t.scope e.val = some (.Let a b c) →
      SpecFpExpr preInp a ha →
      SpecFpExpr preInp b hb →
      SpecFpExpr preInp c hc →
      SpecFpExpr preInp e
        (specFpAbsorbWide (specFpAbsorbWide (specFpAbsorbWide (specFpAbsorb specFpSeed 17) ha) hb) hc)
  | proj {e n i a hid ha} :
      termCell preInp.t.scope e.val = some (.Proj n i a) →
      SpecFpConstId preInp n hid →
      SpecFpExpr preInp a ha →
      SpecFpExpr preInp e
        (specFpAbsorbWide (specFpAbsorb (specFpAbsorbWide (specFpAbsorb specFpSeed 18) hid)
          (UInt64.ofNat i.val)) ha)
  | natLit {e n} :
      termCell preInp.t.scope e.val = some (.Nat n) →
      SpecFpExpr preInp e (specFpAbsorbNat (specFpAbsorb specFpSeed 19) n.val)
  | strLit {e s} :
      termCell preInp.t.scope e.val = some (.Str s) →
      SpecFpExpr preInp e (specFpAbsorbBytes (specFpAbsorb specFpSeed 20) s.toUTF8.toList)

/-- Independent 128-bit structural fingerprint relation `fingerprint(preInp, v) = some f`. -/
def preInputFingerprint (preInp : Kernel.parse.Input) (v : U32) (f : U128) : Prop :=
  SpecFpExpr preInp v f.val

/-- Unconditional physical/structural accounting `PhysicalAt p o`:
- Anchors **every** observation at its own event `p[idx]?` (never `endState p`), so historical
  observations survive later rollbacks and input drops, and buggy earlier rows are caught
  immediately even if the input is later rolled back or dropped.
- Enforces bidirectional catalogue equality (`PhysicalCatalogueEq`) on ready `currentState`s
  and on every `savedFrame` at its own `checkpoint` event `p[fr.eventIdx]?`.
- Checks mandatory post-state effects on every M1–M3 `boundary` call. -/
def PhysicalAt (p : RustPrefix) : Obs → Prop
  | .discrepancy _ _ => False
  | .boundary idx ev =>
    p[idx]? = some ev ∧
    match ev with
    | ⟨.newInput _, _, ret, post, _⟩ =>
      ∃ inp, post.inputs ret = some inp ∧ drained inp ∧
        ∀ k, lookupDeclInMap inp.env.decls k = Result.ok none
    | ⟨.strName iid pfx s, _, ret, post, _⟩ =>
      ∃ (inp : Kernel.parse.Input) (hs : s.toUTF8.size ≤ Usize.max),
        post.inputs iid = some inp ∧
        arenaCell inp.env.name_keys ret.val = some (.Str pfx (stringToStr s hs))
    | ⟨.numName iid pfx k, _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧
        arenaCell inp.env.name_keys ret.val = some (.Num pfx k)
    | ⟨.level iid u, _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧
        arenaCell inp.t.u.levels ret.val = some u
    | ⟨.node iid e, _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧
        termCell inp.t.scope ret.val = some e
    | ⟨.declare iid _, _, .Ok (), post, obs⟩ =>
      ∃ inp, post.inputs iid = some inp ∧
        obs.removedKeys = [] ∧
        ∀ r ∈ obs.installedDelta, lookupDeclInMap inp.env.decls r.1 = Result.ok (some r.2)
    | ⟨.declare iid _, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ inp.transaction_failed = true
    | ⟨.flush iid, _, .Ok (), post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp
    | ⟨.flush iid, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ inp.transaction_failed = true
    | ⟨.checkpoint iid, _, .Ok tid, post, _⟩ =>
      ∃ inp cp oid, post.inputs iid = some inp ∧ drained inp ∧
        post.tokens tid = some cp ∧
        post.tokenOwnerIds tid = some oid ∧
        (post.activeOwnerIds iid).head? = some oid
    | ⟨.checkpoint iid, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ (drained inp ∨ inp.transaction_failed = true)
    | ⟨.commitCp iid _, _, .Ok (), post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp
    | ⟨.commitCp iid _, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp
    | ⟨.rollbackCp iid tid, _, .Ok (), post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp ∧ post.tokens tid = none
    | ⟨.rollbackCp iid tid, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ post.tokens tid = none
    | ⟨.whnfUnder iid _ _ _, _, .Ok _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp
    | ⟨.whnfUnder iid _ _ _, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp
    | ⟨.inferUnder iid _ _ _, _, .Ok _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp
    | ⟨.inferUnder iid _ _ _, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp
    | ⟨.defEqUnder iid _ _ _ _, _, .Ok _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp
    | ⟨.defEqUnder iid _ _ _ _, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp
    | ⟨.inspect iid op, _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ InspectSpec inp op ret
    | ⟨.viewOp iid (.declarationName n), _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ RoutesTo inp n ret
    | ⟨.viewOp iid (.displayName n), pre, ret, post, _⟩ =>
      ∃ inp0 inp, pre.inputs iid = some inp0 ∧ post.inputs iid = some inp ∧
        DisplayOf inp0 (arenaCell inp.env.name_keys) n ret
    | ⟨.releaseMem iid, _, .Ok (), post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp
    | ⟨.releaseMem iid, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp
    | ⟨.takeRelease iid, pre, ret, post, _⟩ =>
      ∃ inp0 inp, pre.inputs iid = some inp0 ∧ post.inputs iid = some inp ∧
        ret = inp0.large_checking_release ∧ inp.large_checking_release = false
  | .currentState idx iid H _ failed arenas installedKeys =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      inp.transaction_failed = failed ∧
      arenas = captureArenas inp ∧
      (if failed then PhysicalCatalogueSub inp (cutInstalledEntries H)
       else PhysicalCatalogueEq inp installedKeys)
  | .savedFrame idx iid fr =>
    ∃ ev inp saveEv saveInp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      fr.ownerId ∈ ev.post.activeOwnerIds iid ∧
      fr.eventIdx ≤ idx ∧
      p[fr.eventIdx]? = some saveEv ∧
      saveEv.post.inputs iid = some saveInp ∧
      (saveEv.post.activeOwnerIds iid).head? = some fr.ownerId ∧
      saveEv.post.tokenOwnerIds fr.tokenId = some fr.ownerId ∧
      drained saveInp ∧
      fr.capturedArenas = captureArenas saveInp ∧
      PhysicalCatalogueEq saveInp fr.capturedEntries
  | .settledState idx iid H arenas =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      drained inp ∧
      arenas = captureArenas inp ∧
      PhysicalCatalogueEq inp (cutInstalledEntries H)
  | .retainedPrefix idx iid H arenas =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      arenas = captureArenas inp ∧
      PhysicalCatalogueSub inp (cutInstalledEntries H)
  | .freshReceipt idx iid _ _ sub =>
    ∃ ev preInp inp,
      p[idx]? = some ev ∧
      ev.call = .declare iid sub.captured.decl ∧
      HEq ev.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some inp ∧
      (∀ nm ∈ submittedPrimaryNames sub.captured.decl,
        lookupDeclInMap preInp.env.decls nm = Result.ok none) ∧
      ExactFreshRows sub.captured.preArenas (preInputFingerprint preInp) sub.captured.decl sub.rows ∧
      (∀ r ∈ sub.rows.rows, lookupDeclInMap inp.env.decls r.1 = Result.ok (some r.2))
  | .duplicateReceipt idx iid H Q decl preArenas existing delta =>
    ∃ ev preInp inp,
      p[idx]? = some ev ∧
      ev.call = .declare iid decl ∧
      HEq ev.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some inp ∧
      preArenas = captureArenas preInp ∧
      DuplicateMatches H Q preArenas (preInputFingerprint preInp) decl existing ∧
      delta.rows = [] ∧
      delta.removed = []
  | .queryObs idx iid H _ _ _ _ _ _ preArenas postArenas =>
    ∃ ev preInp postInp,
      p[idx]? = some ev ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some postInp ∧
      drained postInp ∧
      PhysicalCatalogueEq postInp (cutInstalledEntries H) ∧
      preArenas = captureArenas preInp ∧
      postArenas = captureArenas postInp ∧
      -- Existing entry arena cells are preserved across queries (no overwriting input handles):
      (∀ i n, preArenas.nodes i = some n → postArenas.nodes i = some n) ∧
      (∀ i u, preArenas.levels i = some u → postArenas.levels i = some u) ∧
      (∀ i k, preArenas.keys i = some k → postArenas.keys i = some k)

/-- Per-observation semantic exactness `ExactAtCore fullInd D o`. -/
def ExactAtCore (fullInd : Bool) {p : RustPrefix} {J : Selection p}
    (D : WorldFamily p J) : Obs → Prop
  | .boundary _ _ => True
  | .currentState _ _ H _ _ _ _ =>
    ∃ hh : D.diagram.inDom H, CutOKCore fullInd D.diagram H hh
  | .savedFrame _ _ fr =>
    ∃ hh : D.diagram.inDom fr.cut, CutOKCore fullInd D.diagram fr.cut hh
  | .settledState _ _ H _ =>
    ∃ hh : D.diagram.inDom H, CutOKCore fullInd D.diagram H hh
  | .retainedPrefix _ _ H _ =>
    ∃ hh : D.diagram.inDom H, CutOKCore fullInd D.diagram H hh
  | .freshReceipt _ _ settledBase _ sub =>
    (∃ hh : D.diagram.inDom settledBase, CutOKCore fullInd D.diagram settledBase hh) ∧
    ExactFreshRows sub.captured.preArenas (fun _ _ => True) sub.captured.decl sub.rows
  | .duplicateReceipt _ _ H Q decl preArenas existing delta =>
    (∃ hh : D.diagram.inDom H, CutOKCore fullInd D.diagram H hh) ∧
    DuplicateMatches H Q preArenas (fun _ _ => True) decl existing ∧
    delta.rows = [] ∧ delta.removed = []
  | .queryObs eventIdx iid H kind params arg1 arg2 n result preArenas postArenas =>
    ∃ hh : D.diagram.inDom H,
      CutOKCore fullInd D.diagram H hh ∧
      QueryPost (D.diagram.world H hh) iid eventIdx kind params arg1 arg2 n result preArenas postArenas
  | .discrepancy _ _ => False

/-- Full per-observation exactness `ExactAt`. -/
def ExactAt {p : RustPrefix} {J : Selection p} (D : WorldFamily p J) (o : Obs) : Prop :=
  ExactAtCore true D o

/-- Joint family satisfaction `FamilyOKCore` / `FamilyOK`. -/
def FamilyOKCore (fullInd : Bool) {p : RustPrefix} {J : Selection p}
    (D : WorldFamily p J) : Prop :=
  Coherent D ∧
  (∀ h (hh : requiredCompletedCuts J h), CutOKCore fullInd D.diagram h (D.coversReq h hh)) ∧
  ∀ j (hj : j ∈ J), ExactAtCore fullInd D (observations p)[j]

def FamilyOK {p : RustPrefix} {J : Selection p} (D : WorldFamily p J) : Prop :=
  FamilyOKCore true D

/-! ### Concrete M1 non-vacuity witnesses (`GoodTranscript`, `BadTranscript`, `M1Witnesses`) -/

/-- Exact 7-call positive M1 transcript:
`new(1)`, `str_name(0, "D")`, `level(Succ(0)) = one`, `node(Sort(0)) = p`, `node(Sort(one)) = t`,
`declare(Definition ⟨D, [], t⟩ p Abbrev Safe) = Ok ()`, `flush = Ok ()`, with uncancelled host
limits, fresh receipt at `e5`, and one-step settled cut at `e6`. -/
def GoodTranscript (p : RustPrefix) : Prop :=
  ∃ (e0 e1 e2 e3 e4 e5 e6 : CallEvent)
    (threads : NonZeroUsize) (iid : InputId)
    (dName one pNode tNode : U32),
    p = [e0, e1, e2, e3, e4, e5, e6] ∧
    (∀ ev ∈ p, ev.hostObs.limitsBefore.cancel = false ∧ ev.hostObs.limitsBefore.maxRecDepth = none) ∧
    _root_.core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = Result.ok threads ∧
    e0.call = .newInput threads ∧
    HEq e0.ret iid ∧
    e1.call = .strName iid 0#u32 "D" ∧
    HEq e1.ret dName ∧
    e2.call = .level iid (.Succ 0#u32) ∧
    HEq e2.ret one ∧
    e3.call = .node iid (.«Sort» 0#u32) ∧
    HEq e3.ret pNode ∧
    e4.call = .node iid (.«Sort» one) ∧
    HEq e4.ret tNode ∧
    e5.call = .declare iid (.Definition ⟨dName, alloc.vec.Vec.new U32, tNode⟩ pNode .Abbrev .Safe) ∧
    HEq e5.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
    e6.call = .flush iid ∧
    HEq e6.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
    (∃ sub, Obs.freshReceipt 5 iid (.fresh iid) (.fresh iid) sub ∈ observations p) ∧
    (∃ sub arenas, Obs.settledState 6 iid (.snoc (.fresh iid) sub) arenas ∈ observations p)

/-- Exact 7-call negative M1 transcript:
same builders, `declare(Definition ⟨D, [], p⟩ p Abbrev Safe) = Ok ()`, `flush = Err (.Invalid diag)`,
with uncancelled host limits, retained empty seed cut at `e6`, and exact diagnostic
`diag.exception = .DeclTypeMismatch rejected given` where `rejected` decodes in `e6.post`'s arenas
to the submitted safe definition `D` (`params = []`, `ty = Sort 0`, `val = Sort 0`, `Abbrev`, `Safe`)
and `given` decodes to `Sort 1` (excluding resource limits, cancellation, worker panics, and
unrelated diagnostics). -/
def BadTranscript (p : RustPrefix) : Prop :=
  ∃ (e0 e1 e2 e3 e4 e5 e6 : CallEvent)
    (threads : NonZeroUsize) (iid : InputId)
    (dName one pNode tNode : U32)
    (diag : Kernel.error.Diagnostic) (rejected : Kernel.declaration.Declaration) (given : U32)
    (postInp6 : Kernel.parse.Input) (rejSig : Kernel.declaration.Signature) (rejVal : U32),
    p = [e0, e1, e2, e3, e4, e5, e6] ∧
    (∀ ev ∈ p, ev.hostObs.limitsBefore.cancel = false ∧ ev.hostObs.limitsBefore.maxRecDepth = none) ∧
    _root_.core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = Result.ok threads ∧
    e0.call = .newInput threads ∧
    HEq e0.ret iid ∧
    e1.call = .strName iid 0#u32 "D" ∧
    HEq e1.ret dName ∧
    e2.call = .level iid (.Succ 0#u32) ∧
    HEq e2.ret one ∧
    e3.call = .node iid (.«Sort» 0#u32) ∧
    HEq e3.ret pNode ∧
    e4.call = .node iid (.«Sort» one) ∧
    HEq e4.ret tNode ∧
    e5.call = .declare iid (.Definition ⟨dName, alloc.vec.Vec.new U32, pNode⟩ pNode .Abbrev .Safe) ∧
    HEq e5.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
    e6.call = .flush iid ∧
    HEq e6.ret (core.result.Result.Err (.Invalid diag) : core.result.Result Unit KernelError) ∧
    diag.exception = .DeclTypeMismatch rejected given ∧
    e6.post.inputs iid = some postInp6 ∧
    let a6 := captureArenas postInp6
    a6.levels 0 = some .Zero ∧
    a6.levels one.val = some (.Succ 0#u32) ∧
    a6.nodes pNode.val = some (.«Sort» 0#u32) ∧
    a6.nodes tNode.val = some (.«Sort» one) ∧
    (∃ dRow, lookupDeclInMap postInp6.env.decls dName = Result.ok (some dRow) ∧
      dRow.kind = .Definition pNode .Abbrev ∧ SafeDecl dRow) ∧
    rejected = .Definition rejSig rejVal .Abbrev .Safe ∧
    NameKeyDenotes a6.keys rejSig.«name» (.str .anonymous "D") ∧
    rejSig.params.val = [] ∧
    ExprTreeEq a6 a6 rejSig.ty pNode ∧
    ExprTreeEq a6 a6 rejVal pNode ∧
    ExprTreeEq a6 a6 given tNode ∧
    (∃ arenas, Obs.retainedPrefix 6 iid (.fresh iid) arenas ∈ observations p)

/-- Closed non-vacuity conjunct included in every milestone. -/
def M1Witnesses (b : BuildIdentity) : Prop :=
  (∃ p, ExecPinned b p ∧ Live p ∧ GoodTranscript p) ∧
  (∃ p, ExecPinned b p ∧ Live p ∧ BadTranscript p)

/-! ### Headline theorem predicate (`KernelSound`) and named weaker variant (M1–M3) -/

/-- Exact M1–M3 end-statement soundness proposition `KernelSound A`. -/
def KernelSound (b : BuildIdentity) (A : Call → Prop) : Prop :=
  M1Witnesses b ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ (J : Selection p), ∃ D : WorldFamily p J, FamilyOK D

/-- Named weaker positional-only variant `PositionalInductiveOnlySound A`. -/
def PositionalInductiveOnlySound (b : BuildIdentity) (A : Call → Prop) : Prop :=
  M1Witnesses b ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ (J : Selection p), ∃ D : WorldFamily p J, FamilyOKCore false D

/-! ### Premises: `ExtractionAndHostPremises` -/

/-- Lawfulness of a Rust `PartialEq` instance against Lean's `DecidableEq`, scoping
`hashMapLaws`, `hashSetLaws`, and `Option.eq` to structural comparators. -/
def LawfulRustPartialEq {K : Type} [DecidableEq K] (peq : core.cmp.PartialEq K K) : Prop :=
  ∀ a b : K, peq.eq a b = Result.ok (decide (a = b))

/-- Lawfulness of a Rust `Eq` instance against Lean's `DecidableEq`. -/
def LawfulRustEq {K : Type} [DecidableEq K] (eqI : core.cmp.Eq K) : Prop :=
  LawfulRustPartialEq eqI.partialEqInst

/-- Totality of a `(Hash, BuildHasher)` dictionary pair, scoping `hashMapLaws` and `hashSetLaws`
to non-panicking hasher instances. -/
def LawfulTotalHasher {K S H : Type} (hashI : core.hash.Hash K)
    (bhI : Kernel.core.hash.BuildHasher S H) : Prop :=
  (∀ s : S, ∃ h : H, bhI.build_hasher s = Result.ok h) ∧
  (∀ (k : K) (h : H), ∃ h' : H, hashI.hash bhI.HasherInst k h = Result.ok h')

/-- Total preorder predicate on an `Ordering`-valued comparator. -/
def TotalPreorder {K : Type} (cmp : K → K → Ordering) : Prop :=
  (∀ a, cmp a a = .eq) ∧
  (∀ a b, cmp a b = .lt ↔ cmp b a = .gt) ∧
  (∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt)

/-- Lawfulness of a Rust `Ord` instance against a total preorder `cmp`: every comparison method
on the `Ord` dictionary and its `PartialOrd` parent (`cmp`, `partial_cmp`, `lt`, `le`, `gt`, `ge`)
returns the matching result of `cmp`. -/
def LawfulRustOrd {K : Type} (ord : core.cmp.Ord K) (cmp : K → K → Ordering) : Prop :=
  TotalPreorder cmp ∧
  ∀ a b : K,
    ord.cmp a b = Result.ok (cmp a b) ∧
    ord.partialOrdInst.partial_cmp a b = Result.ok (some (cmp a b)) ∧
    ord.partialOrdInst.lt a b = Result.ok (cmp a b == .lt) ∧
    ord.partialOrdInst.le a b = Result.ok (cmp a b != .gt) ∧
    ord.partialOrdInst.gt a b = Result.ok (cmp a b == .gt) ∧
    ord.partialOrdInst.ge a b = Result.ok (cmp a b != .lt)

/-- `core::slice::sort_unstable_by_key`: for any pure total key closure and lawful `Ord K` instance
over a total preorder `cmp`, a returning sort produces a permutation of the input slice pairwise
non-descending under `cmp ∘ key` (no stability assumed). -/
def SortUnstableByKeyLaw : Prop :=
  ∀ {T K F : Type} (fnInst : core.ops.function.FnMut F T K) (ordInst : core.cmp.Ord K)
    (cmp : K → K → Ordering) (key : T → K) (f : F) (s out : Slice T),
    LawfulRustOrd ordInst cmp →
    (∀ x : T, fnInst.call_mut f x = Result.ok (key x, f)) →
    _root_.core.slice.Slice.sort_unstable_by_key fnInst ordInst s f = Result.ok out →
    out.val.Perm s.val ∧ out.val.Pairwise (fun a b => cmp (key a) (key b) ≠ .gt)

/-- `core::slice::sort_unstable_by`: for any pure total-preorder comparator closure `f`, a returning
sort produces a permutation of the input slice pairwise non-descending under `cmp`. -/
def SortUnstableByLaw : Prop :=
  ∀ {T F : Type} (fnInst : core.ops.function.FnMut F (T × T) Ordering)
    (cmp : T → T → Ordering) (f : F) (s out : Slice T),
    TotalPreorder cmp →
    (∀ a b : T, fnInst.call_mut f (a, b) = Result.ok (cmp a b, f)) →
    _root_.core.slice.Slice.sort_unstable_by fnInst s f = Result.ok out →
    out.val.Perm s.val ∧ out.val.Pairwise (fun a b => cmp a b ≠ .gt)

/-- The standard-library and target laws: the operational laws of
the Rust standard library and the 64-bit target that the fixed Aeneas translation calls into.
Host non-vacuity uses the target size law, and mapped bootstrap uses library laws.
The pure session soundness theorem takes a run of the simple generated session program.

Every field is lawful against real Rust and contains **no** typing, `EnvWF`, or batch-validity
premise. Pure deterministic stdlib externals are additionally linked as concrete Lean definitions
in `KernelModel.*`. -/
structure StdLibraryLaws : Prop where
  /-- Assumes `NonZeroUsize::MIN` evaluates to a `NonZeroUsize` whose `get` returns `1#usize`
  and `NonZeroUsize::get` returns a nonzero `Usize` for every `NonZeroUsize`. -/
  nonZeroUsizeLaws :
    (∃ nz, _root_.core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = Result.ok nz ∧
      _root_.core.num.nonzero.NonZero.get Kernel.Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner nz = Result.ok 1#usize) ∧
    (∀ nz, ∃ v : Usize,
      _root_.core.num.nonzero.NonZero.get Kernel.Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner nz = Result.ok v ∧
      v.val > 0)
  /-- Assumes `HashMap` (`default`, `insert`, `remove`, `clear`, `get`, `contains_key`) obeys
  exact finite partial-map laws for every **lawful** Rust `Eq` comparator (`LawfulRustEq eqI`),
  total hasher (`LawfulTotalHasher hashI bhI`), and successful `Default::default` for `S`. -/
  hashMapLaws :
    ∀ {K V S A H : Type} [DecidableEq K]
      (eqI : core.cmp.Eq K) (hashI : core.hash.Hash K)
      (bhI : Kernel.core.hash.BuildHasher S H),
      LawfulRustEq eqI →
      LawfulTotalHasher hashI bhI →
      (∀ (dS : core.default.Default S) (s0 : S),
        dS.default = Result.ok s0 →
        ∃ empty,
          _root_.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V dS =
            Result.ok empty ∧
          ∀ k, _root_.std.collections.hash.map.HashMap.get eqI hashI bhI
            (Kernel.core.borrow.Borrow.Blanket K) hashI eqI empty k = Result.ok none) ∧
      ∀ (m m' : _root_.std.collections.hash.map.HashMap K V S A) (k k' : K) (v : V) (old : Option V),
        (_root_.std.collections.hash.map.HashMap.insert eqI hashI bhI m k v = Result.ok (old, m') →
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k =
            Result.ok old ∧
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' =
            if k' = k then Result.ok (some v)
            else _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k') ∧
        (_root_.std.collections.hash.map.HashMap.remove eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok (old, m') →
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k =
            Result.ok old ∧
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' =
            if k' = k then Result.ok none
            else _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k') ∧
        (_root_.std.collections.hash.map.HashMap.clear m = Result.ok m' →
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' = Result.ok none) ∧
        (∀ b, _root_.std.collections.hash.map.HashMap.contains_key eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok b →
          ∃ r, _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok r ∧ r.isSome = b)
  /-- Assumes `HashSet` (`default`, `insert`, `remove`, `contains`) obeys exact finite set laws
  for every **lawful** Rust `Eq` comparator (`LawfulRustEq eqI`), total hasher, and successful
  `Default::default` for `S`. -/
  hashSetLaws :
    ∀ {T S A H : Type} [DecidableEq T]
      (eqI : core.cmp.Eq T) (hashI : core.hash.Hash T)
      (bhI : Kernel.core.hash.BuildHasher S H),
      LawfulRustEq eqI →
      LawfulTotalHasher hashI bhI →
      (∀ (dS : core.default.Default S) (s0 : S),
        dS.default = Result.ok s0 →
        ∃ empty,
          _root_.std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default T dS =
            Result.ok empty ∧
          ∀ x, _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI
            (Kernel.core.borrow.Borrow.Blanket T) hashI eqI empty x = Result.ok false) ∧
      ∀ (s s' : _root_.std.collections.hash.set.HashSet T S A) (x y : T) (ch : Bool),
        (_root_.std.collections.hash.set.HashSet.insert eqI hashI bhI s x = Result.ok (ch, s') →
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s x =
            Result.ok (!ch) ∧
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s' y =
            if y = x then Result.ok true
            else _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s y) ∧
        (_root_.std.collections.hash.set.HashSet.remove eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s x = Result.ok (ch, s') →
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s x =
            Result.ok ch ∧
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s' y =
            if y = x then Result.ok false
            else _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s y)
  /-- Assumes `core.mem.take`, `Result.is_err`, `Option.eq` (under `LawfulRustPartialEq`),
  and `Str.eq` obey exact kernel-independent Rust stdlib semantics. -/
  coreStdLaws :
    (∀ {T : Type} (dI : core.default.Default T) (x d : T),
      dI.default = Result.ok d → _root_.core.mem.take dI x = Result.ok (x, d)) ∧
    (∀ {T E : Type} (r : core.result.Result T E),
      _root_.core.result.Result.is_err r = Result.ok (match r with | .Ok _ => false | .Err _ => true)) ∧
    (∀ {T : Type} [DecidableEq T] (peq : core.cmp.PartialEq T T),
      LawfulRustPartialEq peq →
      ∀ a b : Option T,
        _root_.core.option.Option.Insts.CoreCmpPartialEqOption.eq peq a b =
          Result.ok (decide (a = b))) ∧
    (∀ a b : Str,
      _root_.Str.Insts.CoreCmpPartialEqStr.eq a b = Result.ok (decide (a.val = b.val)))
  /-- Assumes `Vec` external operations (`is_empty`, `clear`, `truncate`, `pop`) obey exact
  sequence laws on the underlying Lean list `v.val`. -/
  vecLaws :
    ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize),
      _root_.alloc.vec.Vec.is_empty alloc.alloc.Global v = Result.ok v.val.isEmpty ∧
      (∀ v', _root_.alloc.vec.Vec.clear alloc.alloc.Global v = Result.ok v' → v'.val = []) ∧
      (∀ v', _root_.alloc.vec.Vec.truncate alloc.alloc.Global v n = Result.ok v' → v'.val = v.val.take n.val) ∧
      (∀ o v', _root_.alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v') →
        match v.val.reverse with
        | [] => o = none ∧ v'.val = []
        | last :: initRev => o = some last ∧ v'.val = initRev.reverse)
  /-- Assumes the build targets a 64-bit platform. -/
  platform64 : System.Platform.numBits = 64
  /-- Assumes `core::mem::size_of::<T>()` returns, for every `T`: in Rust it is a compile-time constant. -/
  sizeOfTotal : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n
  /-- Assumes `core::mem::size_of::<usize>()` is `8`, the 64-bit target. -/
  sizeOfUsize : _root_.core.mem.size_of Usize = Result.ok 8#usize
  /-- Assumes `slice::sort_unstable_by_key` sorts into a permutation, non-descending by key. -/
  sortUnstableByKeyLaw : SortUnstableByKeyLaw
  /-- Assumes `slice::sort_unstable_by` sorts into a permutation, non-descending by comparator. -/
  sortUnstableByLaw : SortUnstableByLaw

/-- Premises of both soundness theorems: the Rust standard-library laws (`StdLibraryLaws`) plus equality between `b.kernel` and `extractedImage`.
Closed set of premises for the fixed Aeneas translation and Rust/host primitive implementations: the kernel of build `b` is the extracted image, and the
standard-library laws hold. -/
structure ExtractionAndHostPremises (b : BuildIdentity) : Prop extends StdLibraryLaws where
  /-- Assumes the kernel of build `b` is the image `Kernel.Funs` was extracted from. -/
  kernelImage : b.kernel = extractedImage

/-! ### Consistency corollary (`Support`, `Extend`, `ModeledPrefix`, `KernelConsistentStmt`) -/

/-- Entry-level model support predicate at declaring predecessor `E`. -/
abbrev Support := ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop

/-- Single-step non-axiom model extension preserving old atoms. -/
abbrev Extend (S : Support) :=
  ∀ {ζ sig} {E : Env ζ} {e : Entry ζ sig}, EnvWF E → EntryWF E e →
    ¬ IsAxiom e → S E e → (m : Env.Model.{0} E) →
    {m' : Env.Model.{0} (E.snoc e) //
      AtomsMap ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc e)).sigs) m.atoms m'.atoms}

/-- Model fold indexed by the exact realized prefix `Env.Prefix E₀ E` and its endpoint model,
requiring a predecessor-model witness at every retained axiom. -/
inductive ModeledPrefix (S : Support) (ext : Extend S)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (m₀ : Env.Model.{0} E₀) :
    {ζ : Sigs} → {E : Env ζ} → Env.Prefix E₀ E → Env.Model.{0} E → Type 1 where
  | refl : ModeledPrefix (@S) (@ext) m₀ .refl m₀
  | nonAx {ζ sig} {E : Env ζ} {e : Entry ζ sig} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m) (hw : EnvWF E) (he : EntryWF E e)
      (hn : ¬ IsAxiom e) (hs : S E e) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (ext hw he hn hs m).1
  | ax {ζ ℓ} {E : Env ζ} {ty : Expr ζ ℓ 0} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m)
      (hv : ∀ ls : Fin ℓ → Level 0, ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (m.addAxiom hv)

/-! ### Exact M1–M3 target theorem statements (types only — no proofs, no `sorry`) -/

/-- Exact statement type of `kernel_entry_points_sound_interim` for an M1–M3 alphabet `A`. -/
def KernelEntryPointsSoundInterimStmt (b : BuildIdentity) (A : Call → Prop) : Prop :=
  (host : ExtractionAndHostPremises b) → KernelSound b A

/-- Exact statement type of `kernel_entry_points_sound` over the consumer alphabet of `b`:
every entry the two inventories name is modeled by a call, and the build is sound on them. -/
def KernelEntryPointsSoundStmt (b : BuildIdentity) : Prop :=
  (host : ExtractionAndHostPremises b) → InventoryModeled b ∧ KernelSound b (LeapAlphabet b)

/-- Exact statement type of `kernel_consistent`:
applies to any selected required cut `h` of `D` whose retained axioms all carry a predecessor-model
witness in `ModeledPrefix` (a cut containing an unmodeled axiom such as `sorryAx` does not
satisfy the `ModeledPrefix` antecedent; restriction to an axiom-free sub-catalogue is a separate
open target). -/
def KernelConsistentStmt : Prop :=
  ∀ {p : RustPrefix} {J : Selection p} {D : WorldFamily p J}
    (_hD : FamilyOK D)
    (h : HistoryCut) (hh : requiredCompletedCuts J h)
    (S : Support) (ext : Extend S)
    (m₀ : Env.Model.{0} (D.diagram.world h (D.coversReq h hh)).seedEnv)
    (_hm : Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ (D.diagram.world h (D.coversReq h hh)).aboveSeed m)),
    (D.diagram.world h (D.coversReq h hh)).E.Con ∧
    ¬ ∃ e : Expr (D.diagram.world h (D.coversReq h hh)).ζ 0 0,
      (D.diagram.world h (D.coversReq h hh)).E[.nil] ⊢ e : Expr.falseTy

end Leap.EndStatement
