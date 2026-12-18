module

public import Model.Pred

/-!
# Host-parametric checks: spelled/fixed names, dependency cones, and renamings

`spelledNames`, `fixedNames`, `Term.mentions`, `Decl.mentions`, `Row.refs`,
`cone`, `Renaming`, `Term/Row/Decl.rename`, `RecStable`, `Hosts`, `rename_id`, and `cone_sublist`.
-/

@[expose] public section

namespace Model

/-! ### Spelled names and fixed names -/

/-- The 25 names the kernel resolves by spelling (`synthetic::SPELLINGS`, `synthetic.rs:29-33`). -/
def spelledNames : List Name :=
  ([`And, `Bool, `Bool.false, `Bool.true, `Char, `Char.ofNat, `Eq, `Iff, `List, `List.cons,
    `List.nil, `Nat, `Nat.succ, `Nat.zero, `Nonempty, `Quot, `Quot.mk, `String, `String.ofList,
    `True, `autoParam, `eagerReduce, `optParam, `outParam, `semiOutParam])

/-- The names an artifact may not relocate (`builtins::fixed_artifact_name`, `builtins.rs:55-60`):
the 19 reserved shapes, 4 quotient names, remaining literal-support names (`term.rs:70-73`),
`eagerReduce`, and the 14 native `Nat` operations (`nbe.rs:894-896`). -/
def fixedNames : List Name :=
  ([`False, `True, `True.intro, `Eq, `Eq.refl, `Nat, `Nat.zero, `Nat.succ,
    `Bool, `Bool.false, `Bool.true, `Nonempty, `Nonempty.intro, `Iff, `Iff.intro,
    `propext, `Classical.choice, `Quot.sound, `Lean.trustCompiler,
    `Quot, `Quot.mk, `Quot.lift, `Quot.ind,
    `String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
    `eagerReduce,
    `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.div, `Nat.mod, `Nat.gcd,
    `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight])

/-! ### Mentions, row references, and dependency cone -/

/-- The constant names and projection owners occurring in a term tree. -/
def Term.mentions : Term → List Name
  | .const n _ => ([n])
  | .proj owner _ s => owner :: s.mentions
  | .app f a => f.mentions ++ a.mentions
  | .lam d b | .pi d b => d.mentions ++ b.mentions
  | .letE t v b => t.mentions ++ v.mentions ++ b.mentions
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => List.nil

/-- The names a declaration mentions in its types and values. -/
def Decl.mentions : Decl → List Name
  | .axiom s _ | .quotient s _ => s.type.mentions
  | .definition s v _ _ | .theorem s v | .opaque s v _ => s.type.mentions ++ v.mentions
  | .inductive _ types =>
      types.flatMap fun t => t.sig.type.mentions ++ t.ctors.flatMap (·.sig.type.mentions)
  | .mutualDefs defs _ => defs.flatMap fun m => m.sig.type.mentions ++ m.value.mentions

/-- The names referenced inside a row's `Kind`. -/
def Kind.refs : Kind → List Name
  | .axiom => List.nil
  | .definition v _ => v.mentions
  | .opaque => List.nil
  | .former _ _ ctors _ _ _ all _ _ => ctors ++ all
  | .ctor ind _ _ => ([ind])
  | .recursor _ _ _ _ rules _ ind => ind :: rules.flatMap (fun rl => rl.ctor :: rl.rhs.mentions)
  | .quotient _ fam eqName => ([fam, eqName])

/-- The names a row refers to: its type's mentions and its kind's references. -/
def Row.refs (r : Row) : List Name :=
  r.type.mentions ++ r.kind.refs

/-- All row names installed by any inductive block entry in `before` that contains `n`. -/
def indBlockSiblings (before : List Entry) (n : Name) : List Name :=
  before.flatMap fun e =>
    match e.decl with
    | .inductive _ _ =>
        if e.rows.any (fun r => r.name == n) then e.rows.map (·.name) else List.nil
    | _ => List.nil

/-- One closure step expanding a name set `cur` inside `rows = logical before` along `Row.refs`
and inductive-block siblings. -/
def coneStep (before : List Entry) (rows : List Row) (cur : List Name) : List Name :=
  cur ++ rows.flatMap fun r =>
    if cur.contains r.name then r.refs ++ indBlockSiblings before r.name else List.nil

/-- Iterate `coneStep` `k` times. -/
def coneIter (before : List Entry) (rows : List Row) : Nat → List Name → List Name
  | 0, cur => cur
  | k + 1, cur => coneIter before rows k (coneStep before rows cur)

/-- The rows `d` depends on, when its check resolved the spelled names `spelled`: the least
sublist of `logical before` containing every row named in `d.mentions`, `spelled`, or
`rs.flatMap Row.refs`, closed under `Row.refs` and inductive-block siblings. -/
def cone (spelled : List Name) (before : List Entry) (d : Decl) (rs : List Row) : List Row :=
  let rows := logical before
  let seed := d.mentions ++ spelled ++ rs.flatMap Row.refs
  let closed := coneIter before rows rows.length seed
  rows.filter fun r => closed.contains r.name

theorem cone_sublist (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row) :
    (cone sp before d rs).Sublist (logical before) :=
  List.filter_sublist

/-! ### Renamings, `RecStable`, and `Hosts` -/

/-- An injective renaming of constant names that fixes `fixedNames`. Universe parameter names are
not renamed. -/
structure Renaming where
  f : Name → Name
  inj : Function.Injective f
  fixed : ∀ n ∈ fixedNames, f n = n

def Renaming.id : Renaming where
  f := _root_.id
  inj _ _ h := h
  fixed _ _ := rfl

def Term.rename (ν : Renaming) : Term → Term
  | .bound i => .bound i
  | .free i => .free i
  | .sort l => .sort l
  | .const n us => .const (ν.f n) us
  | .app f a => .app (f.rename ν) (a.rename ν)
  | .lam d b => .lam (d.rename ν) (b.rename ν)
  | .pi d b => .pi (d.rename ν) (b.rename ν)
  | .letE t v b => .letE (t.rename ν) (v.rename ν) (b.rename ν)
  | .proj owner idx s => .proj (ν.f owner) idx (s.rename ν)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def Rule.rename (ν : Renaming) (rl : Rule) : Rule :=
  ⟨ν.f rl.ctor, rl.nfields, rl.rhs.rename ν⟩

def Kind.rename (ν : Renaming) : Kind → Kind
  | .axiom => .axiom
  | .definition v h => .definition (v.rename ν) h
  | .opaque => .opaque
  | .former np ni ctors rec refl nst all res idx =>
      .former np ni (ctors.map ν.f) rec refl nst (all.map ν.f) res idx
  | .ctor ind np nf => .ctor (ν.f ind) np nf
  | .recursor np ni nm nmin rules k ind =>
      .recursor np ni nm nmin (rules.map (·.rename ν)) k (ν.f ind)
  | .quotient q fam eqName => .quotient q (ν.f fam) (ν.f eqName)

def Row.rename (ν : Renaming) (r : Row) : Row :=
  ⟨ν.f r.name, r.params, r.type.rename ν, r.kind.rename ν, r.unsafeFlag, r.partialFlag⟩

def Signature.rename (ν : Renaming) (s : Signature) : Signature :=
  ⟨ν.f s.name, s.params, s.type.rename ν⟩

def CtorDecl.rename (ν : Renaming) (c : CtorDecl) : CtorDecl :=
  ⟨c.sig.rename ν, c.fields, c.unsafeFlag⟩

def IndDecl.rename (ν : Renaming) (i : IndDecl) : IndDecl :=
  ⟨i.sig.rename ν, i.indices, i.ctors.map (·.rename ν), i.unsafeFlag⟩

def MutualDef.rename (ν : Renaming) (m : MutualDef) : MutualDef :=
  ⟨m.sig.rename ν, m.value.rename ν, m.hints⟩

def Decl.rename (ν : Renaming) : Decl → Decl
  | .axiom s u => .axiom (s.rename ν) u
  | .definition s v h sf => .definition (s.rename ν) (v.rename ν) h sf
  | .theorem s v => .theorem (s.rename ν) (v.rename ν)
  | .opaque s v u => .opaque (s.rename ν) (v.rename ν) u
  | .inductive np types => .inductive np (types.map (·.rename ν))
  | .quotient s qk => .quotient (s.rename ν) qk
  | .mutualDefs defs sf => .mutualDefs (defs.map (·.rename ν)) sf

/-- `ν` sends each recursor row of `rs` to the recursor name generated from its image. -/
def RecStable (ν : Renaming) (rs : List Row) : Prop :=
  ∀ r ∈ rs, (∃ p i m mi rules k T, r.kind = .recursor p i m mi rules k T) →
    ∀ base s, r.name = .str base s → ν.f r.name = .str (ν.f base) s

/-- `P` holds the rows `C` under `ν`. -/
def Hosts (P : Pred) (ν : Renaming) (C : List Row) : Prop :=
  ∀ r ∈ C, r.rename ν ∈ P.rows

/-! ### Identity-renaming lemmas -/

theorem Term.rename_id : ∀ (t : Term), t.rename .id = t
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => rfl
  | .const _ _ => rfl
  | .app f a => by simp [Term.rename, Term.rename_id f, Term.rename_id a]
  | .lam d b => by simp [Term.rename, Term.rename_id d, Term.rename_id b]
  | .pi d b => by simp [Term.rename, Term.rename_id d, Term.rename_id b]
  | .letE t v b => by simp [Term.rename, Term.rename_id t, Term.rename_id v, Term.rename_id b]
  | .proj _ _ s => by simp only [Term.rename, Term.rename_id s]; rfl

theorem Rule.rename_id (rl : Rule) : rl.rename .id = rl := by
  cases rl; simp only [Rule.rename, Term.rename_id]; rfl

theorem Kind.rename_id : ∀ (k : Kind), k.rename .id = k
  | .axiom => rfl
  | .definition v h => by simp only [Kind.rename, Term.rename_id]
  | .opaque => rfl
  | .former _ _ ctors _ _ _ all _ _ => by
      simp [Kind.rename, Renaming.id, List.map_id]
  | .ctor _ _ _ => rfl
  | .recursor _ _ _ _ rules _ _ => by
      simp only [Kind.rename]
      have hr : rules.map (·.rename .id) = rules :=
        (List.map_congr_left fun rl _ => rl.rename_id).trans (List.map_id rules)
      rw [hr]; rfl
  | .quotient _ _ _ => rfl

theorem Row.rename_id (r : Row) : r.rename .id = r := by
  cases r; simp only [Row.rename, Term.rename_id, Kind.rename_id]; rfl

theorem Signature.rename_id (s : Signature) : s.rename .id = s := by
  cases s; simp only [Signature.rename, Term.rename_id]; rfl

theorem CtorDecl.rename_id (c : CtorDecl) : c.rename .id = c := by
  cases c; simp [CtorDecl.rename, Signature.rename_id]

theorem IndDecl.rename_id (i : IndDecl) : i.rename .id = i := by
  cases i with | mk sig idx ctors u =>
  simp only [IndDecl.rename, Signature.rename_id]
  congr 1
  exact (List.map_congr_left (fun c _ => c.rename_id)).trans (List.map_id ctors)

theorem MutualDef.rename_id (m : MutualDef) : m.rename .id = m := by
  cases m; simp [MutualDef.rename, Signature.rename_id, Term.rename_id]

theorem Decl.rename_id : ∀ (d : Decl), d.rename .id = d
  | .axiom s u => by simp [Decl.rename, Signature.rename_id]
  | .definition s v h sf => by simp [Decl.rename, Signature.rename_id, Term.rename_id]
  | .theorem s v => by simp [Decl.rename, Signature.rename_id, Term.rename_id]
  | .opaque s v u => by simp [Decl.rename, Signature.rename_id, Term.rename_id]
  | .inductive np types => by
      simp only [Decl.rename]
      congr 1
      exact (List.map_congr_left (fun t _ => t.rename_id)).trans (List.map_id types)
  | .quotient s qk => by simp [Decl.rename, Signature.rename_id]
  | .mutualDefs defs sf => by
      simp only [Decl.rename]
      congr 1
      exact (List.map_congr_left (fun m _ => m.rename_id)).trans (List.map_id defs)

theorem RecStable.id (rs : List Row) : RecStable .id rs :=
  fun _ _ _ _ _ h => h

end Model
