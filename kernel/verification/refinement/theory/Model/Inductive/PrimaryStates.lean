module

public import Model.Inductive.FlatSupport
public import Model.Inductive.StageMaps

/-!
# Primary fields and nested states (`Model.Inductive.PrimaryStates`)

N1 (`nested_ordSmall`, `nested_recSmall`,
`nested_recIdxNoHere`) and N3 (`nestedStates`, `nestedStates_paramsTyping`, `nestedStates_levelRel`,
`nestedStates_levelOk`, `nestedStates_haux`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory

/-! ### 1. The three primary fields of `NestedSupported₀` (N1) -/

theorem nested_ordSmall (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ s c f, (blockOf P b syn bev).LevelOK (((blockOf P b syn bev).ctors s c).ordinary f).level :=
  primary_ord_levelOK P b syn bev

theorem nested_recSmall (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ s c f,
      TeleWF P.E (blockOf P b syn bev).LevelOK
        ((blockOf P b syn bev).params ++ ((blockOf P b syn bev).ctors s c).ordinaryTele)
        (((blockOf P b syn bev).ctors s c).recursive f).tele :=
  primary_recursive_teleWF_levelOK P b syn bev

theorem nested_recIdxNoHere (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ s c f i, ∃ e₀ : Expr P.ζ (blockSig P b syn bev).nlevels
      ((blockSig P b syn bev).nparams + ((blockSig P b syn bev).ctors s c).nfields +
        ((blockSig P b syn bev).ctors s c).recursiveArity f),
      (((blockOf P b syn bev).ctors s c).recursive f).indices i = e₀.map (.step .refl) :=
  fun s c f i => ⟨primaryRecIdxPre P b syn bev s c f i,
    (primaryRecIdxPre_map_eq P b syn bev s c f i).symm⟩

/-! ### 2. The states (N3) -/

/-- The state of registry entry `a`: container `(bev.entry a).J` at head `(bev.entry a).η`, sort
`(bev.entry a).sort`, levels `(bev.entry a).us`, parameters `auxParams P b syn bev a`. -/
def nestedStates (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Fin syn.registry.length → NestedState P.E (blockOf P b syn bev) :=
  fun a => NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a

theorem nestedStates_paramsTyping (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length) :
    ∀ q,
      DefeqNoRec P.E (blockOf P b syn bev) ((blockOf P b syn bev).params.map (.step .refl))
        ((nestedStates P b syn bev a).params q) ((nestedStates P b syn bev a).params q)
        (((P.E.snoc (.inductive (blockOf P b syn bev))).get
          (.there (nestedStates P b syn bev a).head)).block.paramType
          (nestedStates P b syn bev a).levels (nestedStates P b syn bev a).params q) :=
  auxSort_params_typed P b syn bev a

theorem nestedStates_levelRel (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length) :
    (blockOf P b syn bev).level ≤ Level.imax (blockOf P b syn bev).level
      ((P.E.get (nestedStates P b syn bev a).head).block.level{(nestedStates P b syn bev a).levels}) :=
  levelRel_of_eval_eq (fun ν => by
    change ((P.E.get (bev.entry a).η).block.level{(bev.entry a).us}).eval ν = bev.fe.level.eval ν
    rw [(bev.entry a).level_eq])

theorem nestedStates_levelOk (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length) :
    (blockOf P b syn bev).LevelOK
      ((P.E.get (nestedStates P b syn bev a).head).block.level{(nestedStates P b syn bev a).levels}) :=
  levelOk_of_eval_eq (fun ν => by
    change ((P.E.get (bev.entry a).η).block.level{(bev.entry a).us}).eval ν = bev.fe.level.eval ν
    rw [(bev.entry a).level_eq])

theorem nestedStates_haux (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length) :
    StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev a)
      (NestedState.ofAux (blockOf P b syn bev) a) :=
  ⟨(nestedStates P b syn bev a).params, rfl, nestedStates_paramsTyping P b syn bev a⟩

end Model
