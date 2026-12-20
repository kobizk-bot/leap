module

public import LeapRefinement.EndStatement.Realizes
public import LeapRefinement.Statement.BuildPremises

/-!
# End Statement: `WorldFamily`, `Coherent`, `QueryPost`, `ExactAt`, Premises, and `KernelConsistentStmt`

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
    List (U32 ⊕ (U32 × U32)) → {n m : Nat} → LocalContext ζ ps.length n m → Prop where
  | nil : PeelTeleDenotes E B arenas ps hnodup List.nil .nil
  | snocVar {bs n m} {Ξ : LocalContext ζ ps.length n m} {t A} :
      PeelTeleDenotes E B arenas ps hnodup bs Ξ →
      ExprDenotes E .all B arenas.nodes arenas.levels ps hnodup Ξ (fun _ => none) t A →
      PeelTeleDenotes E B arenas ps hnodup (bs ++ [.inl t]) (Ξ.snocVar A)
  | snocLet {bs n m} {Ξ : LocalContext ζ ps.length n m} {t v A V} :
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
    {n m : Nat} → LocalContext ζ ps.length n m → List U32 → Prop where
  | nil :
      ReturnedDomainsMatch E BPost postArenas ps hnodup .nil List.nil
  | snocVar {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {A : Expr ζ ps.length n}
      {doms : List U32} {d : U32} {D : Expr ζ ps.length n} {u : Level ps.length} :
      ReturnedDomainsMatch E BPost postArenas ps hnodup Ξ doms →
      TypedRead E .all BPost postArenas.nodes postArenas.levels ps hnodup Ξ (fun _ => none)
        d D (.sort u) →
      E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ A.subst Ξ.letSubst : .sort u →
      ReturnedDomainsMatch E BPost postArenas ps hnodup (Ξ.snocVar A) (doms ++ [d])
  | snocLet {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {A v : Expr ζ ps.length n}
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
      ∀ (m : Nat) (Ξ : LocalContext W.ζ params.length n.val m),
        PeelTeleDenotes W.E BPre preArenas params hnodup bs₁ Ξ →
        LocalContextWF W.E Ξ →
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
def InspectSpec (inp : Kernel.parse.Input) : (op : Leap.Statement.InspectOp) → op.Ret → Prop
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

/-! ### Physical catalogue equality and semantic `ExactAt` -/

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
