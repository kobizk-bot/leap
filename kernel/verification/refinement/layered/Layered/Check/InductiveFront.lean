import Layered.Check.InductiveObligations
import Layered.Check.AddTypedFlat

/-!
# Generation from the block front

On a non-nested block, `generate_inner`'s run at its four captured stages with
every certificate `generate_inner_ok` and `recursor_declarations_ok` give.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- With the same name lookups and views, retaining the old rows retains every positive cached head. -/
private theorem generation_heads_kept {inp out : parse.Input} {rows rows' : U32 → Option env.Decl}
    (initial : CacheTrack inp inp) (final : CacheTrackedAt inp.env out)
    (tablesOut : EnvRows out.env rows') (tablesIn : EnvRows inp.env rows)
    (hviews : out.views = inp.views)
    (kept : ∀ n d, rows n = some d → rows' n = some d) :
    HeadsKept inp.env inp.context out.env out.context := by
  intro text htext key head
  have fixed := known_spelling htext
  obtain ⟨result, read⟩ := spelling_returns tablesIn initial.total initial.route fixed
  have readKey : parse.views.Input.spelling inp text = Result.ok (some key) := by
    have same := Result.ok_injective ((initial.cached.2.2.2 text fixed result read).symm.trans head)
    simpa only [same] using read
  obtain ⟨lookup, present, route, visible⟩ := spelling_positive tablesIn readKey
  obtain ⟨d, row⟩ := Option.isSome_iff_exists.mp present
  have retained : (rows' key).isSome := Option.isSome_iff_exists.mpr ⟨d, kept key d row⟩
  have routeOut : parse.views.Input.visible_constant out key = Result.ok key := by
    unfold parse.views.Input.visible_constant at route ⊢
    rwa [hviews]
  have readOut : parse.views.Input.spelling out text = Result.ok (some key) := by
    rw [spelling_rows tablesOut ((final.names text fixed).trans lookup)]
    simp [spellingWithRows, routeOut, hviews, visible, retained, bind_ok, core.bool.Bool.then_some]
  exact ((cacheTrackedAt_trackPred inp.env).tracked final).cached.2.2.2 text fixed _ readOut

/-- Every recursor row `recursor_declarations` builds is total, recurses on an inductive of the block, and has
rules only for constructors of the block. -/
private theorem recursor_decls_inds {self : inductive.Recursors} {inds : List inductive.Ind}
    {ctors : List inductive.Ctor} {N : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np0 nInds : Usize} {k0 : Bool}
    {decls : List env.Decl} {cas : List CtorArgsT}
    (hDeclOut : List.Forall₂ (DeclOut self inds N Pv Mv Miv P M Mi Rs Is np0 nInds k0) decls (inds.zipIdx 0))
    (hRuleIn : List.Forall₂ (RuleIn self N locals) (ctors.zip cas) Rs) :
    ∀ d ∈ decls, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
      d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.map (·.d.name) ∧
        ∀ r ∈ rules.val, r.ctor ∈ ctors.map (·.d.name) := by
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨_, _, _, _, _, hpart, _, rules, hdk, hro⟩ := hDeclOut.get (i := j) hj (hDeclOut.length_eq ▸ hj)
  refine ⟨hpart, fun np ni nm nmin rules' k ind hk => ?_⟩
  have he := hk.symm.trans hdk
  cases he
  refine ⟨List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx (List.getElem_mem _)), fun r hr => ?_⟩
  obtain ⟨yk, hyk, hrow⟩ := forall₂_left_exists hro r hr
  have hy1 : yk.1 ∈ Rs := List.mem_of_mem_filter (List.fst_mem_of_mem_zipIdx hyk)
  obtain ⟨x, hx, hri⟩ := forall₂_left_exists hRuleIn.flip _ hy1
  rw [hrow.1, hri.1]
  exact List.mem_map_of_mem (List.of_mem_zip hx).1

/-- The recursors' certificates of the block, from what `recursor_declarations_ok` gives. -/
private theorem rec_decl_certs {rows : U32 → Option env.Decl} {ds : List env.Decl} {ck5 ck7 ck8 : check.Checker}
    {selfRec : inductive.Recursors} {NOut : scope_backend.Storage} {LOut : verified_arena.Arena level_ast.Univ}
    {Δ : Ctx} {T : LocalTable} {inds : List inductive.Ind} {ctors : List inductive.Ctor} {i0 : inductive.Ind}
    {levels : Slice U32} {elim : U32} {Pv Miv qsM : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {infos : List inductive.Info}
    {ms : List U32} {cas : List CtorArgsT} {opens : List (List (U32 × RawTerm))}
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    {shapes : List (alloc.vec.Vec (Option (U32 × Usize)))} {N7 : scope_backend.Storage}
    {gs : Option inductive.Gadgets} {n0 np : Nat} {lv : List U32} {mqs : List (U32 × RawTerm)}
    (hPeel : ∃ e', PiPeel (engineWorld ck8.en) T Δ (termCell ck8.en.t.scope) ck8.gadgets i0.d.ty Pv e')
    (hPvLen : Pv.length = i0.params.val)
    (hVarP : List.Forall₂ (VarOK ck8.en.t.scope ck8.en.locals) selfRec.params.val Pv)
    (hMC : List.Forall₂ (fun i info => ∃ n, MotiveCert (engineWorld ck8.en) T Δ ck8.en ck8.gadgets n Pv levels elim i info)
      inds infos)
    (hII : List.Forall₂ (InfoIn ck8.en.t.scope ck8.en.locals) infos Is)
    (hqsM : qsM = Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]))
    (hpw : (Pv ++ qsM ++ opens.flatten).Pairwise (fun a b => a.1.val < b.1.val))
    (hminEq : selfRec.minors.val = ms)
    (hMivVar : List.Forall₂ (VarOK ck8.en.t.scope ck8.en.locals) ms Miv) (hMivLen : Miv.length = ctors.length)
    (hMinC : List.Forall₂ (fun cr x => MinorCert ck8.en.t.scope ck8.en.locals gs n0 np inds lv Pv mqs cr x.1 x.2.1 x.2.2)
      crs (ms.zip (cas.zip opens)))
    (hRuleIn : List.Forall₂ (RuleIn selfRec ck8.en.t.scope ck8.en.locals) (ctors.zip cas) Rs)
    (hcrs : List.Forall₂ (CtorRaw N7) (ctors.zip shapes) crs) (hlen : ctors.length = shapes.length)
    (hMinLen : selfRec.minors.val.length = ctors.length)
    (hgI8 : GadgetsInv ck8.en.t (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
        Function.update r c.d.name (some (ctorRow i0.params c)))
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
      ck8.gadgets)
    (hxN5O : TermArenasExtend ck5.en.t.scope NOut) (hxL5O : ArenaExtends ck5.en.t.u.levels LOut)
    (hxN8O : TermArenasExtend ck8.en.t.scope NOut) (hxL8O : ArenaExtends ck8.en.t.u.levels LOut)
    (hxL78 : ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels) (hzero : arenaCell LOut 0 = some .Zero)
    (hlv : List.Forall₂ (fun l p => arenaCell LOut l.val = some (.Param p)) levels.val i0.d.params.val) :
    RecDeclCerts rows ds ck5 ck7 ck8 selfRec NOut LOut Δ inds ctors i0 levels elim Pv (Is.map (·.2.2)) Miv Rs Is := by
  obtain ⟨e08, hPeel8⟩ := hPeel
  have h1 : crs.length = (ms.zip (cas.zip opens)).length := hMinC.length_eq
  have h2 : (ctors.zip shapes).length = crs.length := hcrs.length_eq
  have h3 : ms.length = Miv.length := hMivVar.length_eq
  have h4 : (ctors.zip cas).length = Rs.length := hRuleIn.length_eq
  simp only [List.length_zip] at h1 h2 h4
  subst hqsM
  exact ⟨T, infos, e08, selfRec.params.val, opens, hPeel8, hPvLen, hVarP, hMC, hII, rfl, hpw,
    miv_sublist_opens hMivVar hMinC (by simp only [List.length_zip]; omega),
    (by rw [hminEq]; exact hMivVar), hMivLen, by omega, hMinLen, hgI8, hxN5O, hxL5O, hxN8O, hxL8O,
    hxL78.trans hxL8O, hzero, hlv⟩

/-- The certificates `inductive_generate_inner_of_front` gives past the calls of the run of `generate_inner`. -/
private theorem generate_inner_front_certs {cfg : limits.Config}
    {rows : U32 → Option env.Decl} {input recorded input3 inp2 out4 : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {recnames : alloc.vec.Vec U32} {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {res : U32} {ils : alloc.vec.Vec U32} {i0 : inductive.Ind} {checks2 checksOut : nbe.Store}
    (Tail : parse.Input → alloc.vec.Vec env.Decl → Bool → Bool → U32 → alloc.vec.Vec U32 → List env.Decl →
      check.Checker → alloc.vec.Vec U32 → Prop)
    (hnames : header.names.val = inds.val.map (·.d.name))
    (hi0 : inds.val[0]? = some i0)
    (hrecLen : recnames.val.length = header.names.val.length)
    (ht3 : input3.t = recorded.t)
    (hxNm3 : ArenaExtends input.env.names input3.env.names)
    (hE3 : EnvOK recorded.t input3.env input3.context rows)
    (cached3 : CachedContextOK input3)
    (hnames3 : NameMapTotal input3.env) (hroute3 : SpellingRouteTotal input3)
    (base3 : HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2)
    (hnt3 : NameTablesOK input3.env) (hc3 : input3.env.compact_name_intern = none)
    (hrecR : ∀ rn ∈ recnames.val, RecGood input3.env rn)
    (hlw3 : LevelArenaWF input3.t.u.levels)
    (hxN3 : TermArenasExtend input.t.scope input3.t.scope)
    (hxL3 : ArenaExtends input.t.u.levels input3.t.u.levels)
    (hgen : inductive.generate_inner inp2 cfg checks2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4, checksOut))
    (hinp2 : inp2 = { input3 with t := inp2.t })
    (hxN2 : TermArenasExtend input3.t.scope inp2.t.scope)
    (hxL2 : ArenaExtends input3.t.u.levels inp2.t.u.levels)
    (hok2 : StoreOK inp2.t.u.levels inp2.t.scope) (hlw2 : LevelArenaWF inp2.t.u.levels) (hinst2 : InstOK inp2.t)
    (holder2 : HolderOK inp2.t input3.env checks2.verdict_known checks2.native)
    (hst2 : ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' checks2
      input3.env)
    (hfs : ∀ i ∈ inds.val, DeclFacts recorded.t input3.env i.d)
    (hcfs : ∀ c ∈ ctors.val, (DeclFacts recorded.t input3.env c.d ∧ c.fields.val ≤ 2 ^ 32) ∧ c.d.unsafe_ = false)
    (hflags : ∀ c ∈ ctors.val, ∀ i ∈ inds.val, c.d.unsafe_ = i.d.unsafe_)
    (hTail : ∀ (ds : List env.Decl) (ck5 : check.Checker) (names : alloc.vec.Vec U32),
      StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels → InstOK out4.t →
      res.val < arenaLen out4.t.u.levels →
      TermArenasExtend input.t.scope out4.t.scope → ArenaExtends input.t.u.levels out4.t.u.levels →
      TermArenasExtend ck5.en.t.scope out4.t.scope → ArenaExtends ck5.en.t.u.levels out4.t.u.levels →
      ArenaExtends input.env.names out4.env.names → NameTablesOK out4.env →
      HeadsKept input3.env input3.context out4.env out4.context →
      (∀ W', NativeOK W' ⟨checksOut, out4.env⟩ → StoreInv W' Ghost.init checksOut out4.env) →
      HolderOK out4.t out4.env checksOut.verdict_known checksOut.native →
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds →
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) →
      (∀ d ∈ decls.val, RowOK out4.t out4.env d) →
      GenFrame out4 input3 →
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) →
      (∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
        d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
          ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name)) →
      (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
      EnvOK out4.t out4.env out4.context
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                Function.update r c.d.name (some (ctorRow i0.params c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) →
      Tail out4 decls recursive reflexive res ils ds ck5 names)
    {t : term.Terms} {levels params names recps : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {elim : U32} {b k : Bool}
    {ck0 ck1 ck2 ck3 ck4 ck5 ck7 ck8 : check.Checker} {before2 before3 : parse.Input} {t7 : term.Terms}
    {e7 : env.Environment} {p1 : PackageCapture { inp2 with t } checks2} {p2 : PackageCapture before2 ck1.en.s}
    {p3 : PackageCapture { before2 with t := ck3.en.t } ck3.en.s} {p4 : PackageCapture { before3 with t := t7, env := e7 } ck5.en.s}
    {depCtx : synthetic.Context} {declared checked : parse.Input} {rulesChecks : nbe.Store}
    {without : alloc.vec.Vec env.Decl}
    (hpl : term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t))
    (hws : check.Checker.with_safety cfg t inp2.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0)
    (hfd : inductive.check_formers_and_domains ck0 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) i0.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (res, ils), ck1, params))
    (hrec : inductive.has_recursive_ctor ck1.en.t inp2.env (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref names) = Result.ok recursive)
    (hdci : inductive.declare_checked_inductives { inp2 with t := ck1.en.t } (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2))
    (hc2 : check.Checker.continuing cfg before2.t before2.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
        ck1.en.locals ck1.en.local_binders = Result.ok ck2)
    (hcc : inductive.check_ctors ck2 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
        (alloc.vec.Vec.deref names) .Positive = Result.ok (.Ok (reflexive, shapes), ck3))
    (hc4 : check.Checker.continuing cfg ck3.en.t before2.env p3.ctx p3.selected i0.d.params i0.d.unsafe_
        ck3.en.locals ck3.en.local_binders = Result.ok ck4)
    (heo : inductive.eliminates_only_into_prop ck4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref params) res = Result.ok (.Ok b, ck5))
    (hk : (if Slice.len (alloc.vec.Vec.deref inds) = 1#usize then do
            let isZero ← universe.Terms.level_eq ck5.en.t res 0#u32
            if isZero then
              if Slice.len (alloc.vec.Vec.deref ctors) = 1#usize then do
                let ctor ← Slice.index_usize (alloc.vec.Vec.deref ctors) 0#usize
                Result.ok (ck5, decide (ctor.fields = 0#usize))
              else Result.ok (ck5, false)
            else Result.ok (ck5, false)
          else Result.ok (ck5, false)) = Result.ok (ck5, k))
    (hdc : inductive.declare_constructors { before2 with t := ck5.en.t } (alloc.vec.Vec.deref ctors) i0.params =
        Result.ok (.Ok (), before3))
    (hbr : (if b then Result.ok (before3.t, before3.env, i0.d.params, 0#u32) else do
            let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params)
            let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
            let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
            Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recps, elim))
    (hws7 : check.Checker.with_safety cfg t7 e7 p4.ctx p4.selected recps i0.d.unsafe_ = Result.ok ck7)
    (hrd : inductive.recursor_declarations ck7 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref recnames)
        (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, ck8))
    (hdep : parse.views.Input.context { before3 with t := ck8.en.t, env := e7 } = Result.ok depCtx)
    (hwr : inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without)
    (hdcl : inductive.declare { before3 with t := ck8.en.t, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared))
    (hcr : inductive.check_computation_rules declared cfg ck8.en.s (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks))
    (hir : inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out4, checksOut)) :
  ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G5 : Ghost) (Δ5 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ (s : Fin inds.val.length),
        ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
            (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
      (∀ (s : Fin inds.val.length),
        ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
      GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs ∧ params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp2.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp2.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      (p2.ctx = p1.ctx → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = p2.ctx ∧
        CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
          (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
      LevelArenaWF ck5.en.t.u.levels ∧
      WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧
      TermArenasExtend ck3.en.t.scope ck5.en.t.scope ∧
      ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
      (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
      t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
      ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧
      (p4.ctx = p3.ctx → WorldExtends (engineWorld ck5.en) (engineWorld ck7.en)) ∧
      OuterOK (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
        ck7.en ∧
      ck7.en.t = t7 ∧
      ck7.en.env = e7 ∧ ck7.en.context = p4.ctx ∧
      (b = true → e7 = before3.env ∧ t7 = ck5.en.t) ∧
      (b = false → ∃ n, inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
        term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) ∧
      Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < termLen ck7.en.t.scope) ∧
      (∀ i ∈ inds.val, RawScoped ck7.en.t.scope i.d.ty (fun _ => False)) ∧
      (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope) (ctors.val.zip shapes.val) crs) ∧
      ctors.val.length = shapes.val.length ∧
      (k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
        ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
      (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      StoreOK out4.t.u.levels out4.t.scope ∧ LevelArenaWF out4.t.u.levels ∧ InstOK out4.t ∧
      res.val < arenaLen out4.t.u.levels ∧
      TermArenasExtend inp2.t.scope out4.t.scope ∧ ArenaExtends inp2.t.u.levels out4.t.u.levels ∧
      TermArenasExtend ck5.en.t.scope out4.t.scope ∧ ArenaExtends ck5.en.t.u.levels out4.t.u.levels ∧
      TermArenasExtend ck8.en.t.scope out4.t.scope ∧ ArenaExtends ck8.en.t.u.levels out4.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp2.env.names out4.env.names ∧ NameTablesOK out4.env ∧
      HeadsKept inp2.env inp2.context out4.env out4.context ∧
      (∀ W', NativeOK W' ⟨checksOut, out4.env⟩ → StoreInv W' Ghost.init checksOut out4.env) ∧
      (∀ d ∈ decls.val, RowOK out4.t out4.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out4.t out4.env out4.context (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom checksOut checks2 inp2.base_verdicts ∧
      IndexExtends inp2.env.name_keys out4.env.name_keys ∧
      out4 = { before3 with t := out4.t, env := out4.env, context := out4.context, generations := out4.generations } ∧
      (∃ (selfRec : inductive.Recursors) (Pv Mv Miv : List (U32 × RawTerm))
          (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
          (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
        selfRec.names = recnames.slice ∧ selfRec.universes = recps.slice ∧ selfRec.k = k ∧
        RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope out4.t.u.levels Δ7 inds.val ctors.val i0
          (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
        List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope Pv Mv Miv
          (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
          (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) k)
          decls.val (inds.val.zipIdx 0)) ∧
      Tail out4 decls recursive reflexive res ils ds ck5 names ∧
      -- the inputs of the second stage's literal transport
      ((∀ ind ∈ inds.val, RawLit inp2.t.scope ind.d.ty) →
        (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit inp2.t.scope root) →
        ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧
      ((∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o → parse.views.Input.spelling inp2 text = Result.ok o) ∧
        (∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
          o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ ds.map (·.name), o3 = some n ∧ arenaCell inp2.env.names n.val = some text)) ∧
        ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck3.en.known)[i]? = some (some m) →
          nameGet ck3.en.env text = Result.ok (some m) ∧
            ((ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
              m).isSome) ∧
      NameTablesOK ck3.en.env ∧
      WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }) ∧
      TermArenasExtend inp2.t.scope ck1.en.t.scope ∧
      TeleScoped (fun _ => False) pqs ∧ ValueFree ck1.en.locals pqs ∧
      SpellingAgrees { inp2 with t } p1.ctx ∧ SpellingAgrees before2 p2.ctx ∧
      SpellingAgrees { before2 with t := ck3.en.t } p3.ctx ∧ SpellingAgrees { before3 with t := t7, env := e7 } p4.ctx ∧
      ContextProgress out4 before3 := by
  have he2 : inp2.env = input3.env := by rw [hinp2]
  have hctx2 : inp2.context = input3.context := by rw [hinp2]
  have hb2 : inp2.base_verdicts = input3.base_verdicts := by rw [hinp2]
  have hE3t : EnvOK input3.t input3.env input3.context rows := by rw [ht3]; exact hE3
  have hE2 : EnvOK inp2.t inp2.env input3.context rows := by
    rw [he2]; exact hE3t.grow hxN2 hlw3.mem hlw2.mem hxL2
  have hw2 : ArenaWF inp2.env.names := by rw [he2]; exact hnt3.1
  have hnm32 : ArenaExtends input3.env.names inp2.env.names := by rw [he2]; exact ArenaExtends.refl _
  have hfs2 : ∀ i ∈ inds.val, DeclFacts inp2.t inp2.env i.d := fun i hi => by
    have h := hfs i hi
    rw [← ht3] at h
    exact h.grow hxN2 hnt3.1 hw2 hnm32
  have hcfs2 : ∀ c ∈ ctors.val, DeclFacts inp2.t inp2.env c.d ∧ c.fields.val ≤ 2 ^ 32 := fun c hc => by
    have h := (hcfs c hc).1
    rw [← ht3] at h
    exact ⟨h.1.grow hxN2 hnt3.1 hw2 hnm32, h.2⟩
  have dI : ∀ {x : inductive.Ind}, x ∈ (alloc.vec.Vec.deref inds).val → x ∈ inds.val := fun hx => by
    rwa [vec_deref_val] at hx
  have dC : ∀ {x : inductive.Ctor}, x ∈ (alloc.vec.Vec.deref ctors).val → x ∈ ctors.val := fun hx => by
    rwa [vec_deref_val] at hx
  have dR : ∀ {x : U32}, x ∈ (alloc.vec.Vec.deref recnames).val → x ∈ recnames.val := fun hx => by
    rwa [vec_deref_val] at hx
  have hiv : (alloc.vec.Vec.deref inds).val[0]? = some i0 := by
    rw [vec_deref_val]
    exact hi0
  have T : CacheTrack inp2 inp2 :=
    CacheTrack.start (by rw [hinp2]; exact cached3)
      (hroute3.of_frame (by rw [hinp2]) (fun _ _ => by rw [he2]))
      (by rw [he2]; exact hnames3) (by rw [he2]; exact hE3.table) (by rw [he2]; exact hnt3)
  have hc2Compact : inp2.env.compact_name_intern = none := by rw [he2]; exact hc3
  have hHolder : HolderOK inp2.t inp2.env checks2.verdict_known checks2.native := by
    rw [he2]; exact holder2
  have hBase : HolderOK inp2.t inp2.env inp2.base_verdicts.1 inp2.base_verdicts.2 := by
    rw [he2, hb2]
    exact HolderOK.grow base3 hxN2 hxL2 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
  have hrlen : (alloc.vec.Vec.deref inds).val.length ≤ (alloc.vec.Vec.deref recnames).val.length := by
    rw [vec_deref_val, vec_deref_val, hrecLen, hnames, List.length_map]
  obtain ⟨G2, hst2'⟩ := hst2
  obtain ⟨G1, Δ1, ul, pqs, ds, G3, Δ3, G5, Δ5, G7, Δ7, hinv1, hX1, hE1ck, ⟨hev1, hmap3⟩, hΔ1p, hΔ1u, hΔ1pa, hres1,
    hlv1, hlvC1, hall1, hCleanRaw1, hgI1, hrun1, hlitP, hTP1, hvf1, hplen1, hrecF, hCtorsFilt, hds1, hils1, hck3, hKS, hnt3k, hlw3',
    hX13, hX13k, hxNi1, hxN13, hxL13, hΔ3p, hΔ3u, hΔ3pa, hcerts3, hinv5, hlw5, hX35, hxN35, hxL35, hΔ5p, hΔ5u, hΔ5pa, hb5, ht7sc, ht7ip,
    hxL57, hinv7, hX57, ho7, ht7, hev7, hctx7, hbt7, hbf7, hp7, htys7, hcls7, ⟨crs, hcrs7⟩, hlen7, hkEq, hbt,
    hbf, hokO, hlwO, hinstO, hresO, hxNO, hxLO, hxN5O, hxL5O, hxN8O, hxL8O, hxL78, hnmO, hntO, hknO, hstO, hRowO,
    hkeepO, hEOLive, hDeclRec, hDeclNames, hfromO, hkeysO, hOutEq, hProgress, -, hsp1, hsp2, hsp3, hsp4, -⟩ :=
    generate_inner_ok (inp := inp2) (inds := alloc.vec.Vec.deref inds)
      (ctx := synthetic.Context.LIVE) (ctors := alloc.vec.Vec.deref ctors) (recnames := alloc.vec.Vec.deref recnames) (G := G2) hok2 hlw2 hinst2
      (hE2.live_of_nameTables T.tables) T.tables hc2Compact
      (fun x hx => ((hfs2 x (dI hx)).1).lt (TermArenasExtend.refl _) hok2.terms.store)
      (fun c hc => ((hcfs2 c (dC hc)).1.1).lt (TermArenasExtend.refl _) hok2.terms.store)
      (fun x hx => hfs2 x (dI hx)) (fun c hc => hcfs2 c (dC hc))
      (fun c hc i hi => hflags c (dC hc) i (dI hi)) hrlen
      (fun n hn => by rw [he2]; exact (hrecR n (dR hn)).1)
      (fun _ n _ hn _ text hc ht => absurd ht
        ((hrecR n (dR (List.mem_of_getElem? hn))).2 text (by rw [← he2]; exact hc)))
      p1 p2 p3 p4 hiv hpl hws hfd hrec hdci hc2 hcc hc4 heo hk hdc hbr hws7 hrd hdep hwr hdcl hcr hir T
      hHolder hBase (.refl _)
      (by rw [he2, hctx2]; exact hst2')
  -- the recursors' certificates
  obtain ⟨_, selfRec, i0R, Pv, infos, Is, qsM, _, ms, cas, opens, Miv, Rs,
    _, hgI8, _, hsn, hsu, hsk, hi0R, _, hPvLen, hVarP, hPeel, _, hMC, hII, _, hqsM, hminEq, hMivVar, hMivLen, _,
    _, hMinC, hRuleIn, hpw, hDeclOut, _⟩ :=
    recursor_declarations_ok hrd hinv7 ho7 htys7 (by simpa only [vec_deref_val] using hcrs7)
      (by simpa only [vec_deref_val] using hlen7) hrlen hcls7 (by rw [with_safety_gadgets hws7]; exact gadgetsInv_none)
  simp only [vec_deref_val] at hi0R hMivLen hRuleIn hDeclOut hMinC hMC hgI8
  simp only [vec_deref_val] at hall1 hCleanRaw1 hCtorsFilt hds1 hils1 hcerts3 hb5 htys7 hcls7 hcrs7
  simp only [vec_deref_val] at hlen7 hkEq hRowO hkeepO hEOLive hDeclRec hDeclNames hrlen
  have hEqDeref : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
    fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
  -- The selected telescope walks
  have hClean1 : ∀ (s : Fin inds.val.length),
      ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
        FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
          (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
        (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
          ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
        ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
          (decide (s.val = 0)) i0.params.val k (xs[k]'hk) := by
    exact fun s => hCleanRaw1 s.val s.isLt
  have hNoFree1 : ∀ (s : Fin inds.val.length),
      ∀ i', ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i' := by
    intro s
    obtain ⟨raw, hraw, hfb0⟩ := (hfs2 _ (List.getElem_mem s.isLt)).1
    exact (freeBound_zero_iff_noFrees (fun _ => rfl) (hraw.mono hxNi1.cells)).mp hfb0
  have hi0REq : i0R = i0 := by
    have h1 := hi0R
    rw [hi0] at h1
    exact (Option.some.inj h1).symm
  subst i0R
  have hMinLen : selfRec.minors.val.length = ctors.val.length := by
    rw [hminEq, hMivVar.length_eq, hMivLen]
  have hDeclInd := recursor_decls_inds hDeclOut hRuleIn
  have hRecs : RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope out4.t.u.levels Δ7 inds.val ctors.val i0
      (alloc.vec.Vec.deref levels) elim Pv (Is.map (·.2.2)) Miv Rs Is :=
    rec_decl_certs hPeel hPvLen hVarP hMC hII hqsM hpw hminEq hMivVar hMivLen hMinC hRuleIn hcrs7 hlen7 hMinLen
      hgI8 hxN5O hxL5O hxN8O hxL8O hxL78 hlwO.zeroAt0
      (by rw [vec_deref_val]; exact hlvC1.imp fun _ _ h => (((hxL13.trans hxL35).trans hxL5O) _ _ h))
  -- the tail
  have hxN0O : TermArenasExtend input.t.scope out4.t.scope := (hxN3.trans hxN2).trans hxNO
  have hxL0O : ArenaExtends input.t.u.levels out4.t.u.levels := (hxL3.trans hxL2).trans hxLO
  have hnm0O : ArenaExtends input.env.names out4.env.names := by
    have h := hnmO; rw [he2] at h; exact hxNm3.trans h
  have hindF4 : ∀ x ∈ inds.val, DeclFacts out4.t out4.env x.d := fun x hx =>
    (hfs2 x hx).grow hxNO hw2 hntO.1 hnmO
  have trackedOut : CacheTrackedAt inp2.env out4 :=
    generate_inner_trackP (cacheTrackedAt_trackPred inp2.env) hgen ⟨inp2, T, fun _ _ => rfl⟩ hc2Compact
  have trackOut := (cacheTrackedAt_trackPred inp2.env).tracked trackedOut
  have hEO := input_context_envOK hEOLive trackOut.cached trackOut.total trackOut.route
    (show parse.views.Input.context out4 = Result.ok out4.context from rfl)
  have hholdO : HolderOK out4.t out4.env checksOut.verdict_known checksOut.native :=
    HolderOK.of_provenance (s := checks2) (base := inp2.base_verdicts) hHolder hBase
      hfromO hxNO hxLO hkeysO (IndexExtends.of_extends hnmO) (rowsKept_of_rows hE2.table hEO.table hkeepO)
  have hgf2 := generate_inner_outer_eq hgen
  have hheads := generation_heads_kept T trackedOut hEO.table hE2.table hgf2.1.2.2.1 hkeepO
  have hgf : GenFrame out4 input3 := by
    exact hgf2.trans (by rw [hinp2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩)
  have heads3 : HeadsKept input3.env input3.context out4.env out4.context := by
    rw [← he2, ← hctx2]
    exact hheads
  exact ⟨G1, Δ1, ul, pqs, ds, G3, Δ3, G5, Δ5, G7, Δ7, hinv1, hX1, hE1ck, ⟨hev1, hmap3⟩, hΔ1p, hΔ1u, hΔ1pa, hres1, hlv1,
    hlvC1, hall1, hClean1, hNoFree1, hgI1, hrun1, hplen1, by simpa only [vec_deref_val] using hrecF, hCtorsFilt, hds1, hils1, hck3, hlw3', hX13, hxN13,
    hxL13, hΔ3p, hΔ3u, hΔ3pa, hcerts3, hinv5, hlw5, hX35, hxN35, hxL35, hΔ5p, hΔ5u, hΔ5pa, hb5, ht7sc, ht7ip, hxL57,
    hinv7, hX57, by simpa only [vec_deref_val] using ho7, ht7, hev7, hctx7, hbt7, hbf7, hp7, htys7, hcls7, ⟨crs, hcrs7⟩, hlen7, hkEq, hbt, hbf,
    hokO, hlwO, hinstO, hresO, hxNO, hxLO, hxN5O, hxL5O, hxN8O, hxL8O, hxL78, hnmO, hntO, hheads, hstO, hRowO, hkeepO,
    hEO, hDeclRec, hDeclNames, hfromO, hkeysO, hOutEq,
    ⟨selfRec, Pv, Is.map (·.2.2), Miv, Rs, Is, by rw [hsn, hEqDeref], by rw [hsu, hEqDeref], hsk, hRecs, by rw [← hEqDeref]; exact hDeclOut⟩,
    hTail ds ck5 names hokO hlwO hinstO hresO hxN0O hxL0O hxN5O hxL5O hnm0O hntO heads3 hstO hholdO
      hds1 hDeclRec hRowO hgf hDeclNames hDeclInd hindF4 hEO, by simpa only [vec_deref_val] using hlitP, hKS, hnt3k, hX13k, hxNi1, hTP1, hvf1, hsp1, hsp2, hsp3, hsp4, hProgress⟩

/-- **Generation from the block front (`generate_inner` → `recursor_declarations_ok`):**
on the flat route of the generated block check, the generation `generate_inner` runs four stages, each at the
store `stage_store` selects (`generate_inner_calls`), with every certificate `generate_inner_ok` and
`recursor_declarations_ok` give, and the caller's tail `Tail` of the run's output, which the caller derives
from the generation output's physical invariants and its frame (`GenFrame`). -/
theorem inductive_generate_inner_of_front {cfg : limits.Config}
    {rows : U32 → Option env.Decl} {input recorded input3 inp2 out4 : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {recnames : alloc.vec.Vec U32} {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {res : U32} {ils : alloc.vec.Vec U32} {i0 : inductive.Ind} {checks2 checksOut : nbe.Store}
    (Tail : parse.Input → alloc.vec.Vec env.Decl → Bool → Bool → U32 → alloc.vec.Vec U32 → List env.Decl →
      check.Checker → alloc.vec.Vec U32 → Prop)
    (hnames : header.names.val = inds.val.map (·.d.name))
    (hi0 : inds.val[0]? = some i0)
    (hrecLen : recnames.val.length = header.names.val.length)
    (ht3 : input3.t = recorded.t)
    (hxNm3 : ArenaExtends input.env.names input3.env.names)
    (hE3 : EnvOK recorded.t input3.env input3.context rows)
    (cached3 : CachedContextOK input3)
    (hnames3 : NameMapTotal input3.env) (hroute3 : SpellingRouteTotal input3)
    (base3 : HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2)
    (hnt3 : NameTablesOK input3.env) (hc3 : input3.env.compact_name_intern = none)
    (hrecR : ∀ rn ∈ recnames.val, RecGood input3.env rn)
    (hlw3 : LevelArenaWF input3.t.u.levels)
    (hxN3 : TermArenasExtend input.t.scope input3.t.scope)
    (hxL3 : ArenaExtends input.t.u.levels input3.t.u.levels)
    (hgen : inductive.generate_inner inp2 cfg checks2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4, checksOut))
    (hinp2 : inp2 = { input3 with t := inp2.t })
    (hxN2 : TermArenasExtend input3.t.scope inp2.t.scope)
    (hxL2 : ArenaExtends input3.t.u.levels inp2.t.u.levels)
    (hok2 : StoreOK inp2.t.u.levels inp2.t.scope) (hlw2 : LevelArenaWF inp2.t.u.levels) (hinst2 : InstOK inp2.t)
    (holder2 : HolderOK inp2.t input3.env checks2.verdict_known checks2.native)
    (hst2 : ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' checks2
      input3.env)
    (hfs : ∀ i ∈ inds.val, DeclFacts recorded.t input3.env i.d)
    (hcfs : ∀ c ∈ ctors.val, (DeclFacts recorded.t input3.env c.d ∧ c.fields.val ≤ 2 ^ 32) ∧ c.d.unsafe_ = false)
    (hflags : ∀ c ∈ ctors.val, ∀ i ∈ inds.val, c.d.unsafe_ = i.d.unsafe_)
    (hTail : ∀ (ds : List env.Decl) (ck5 : check.Checker) (names : alloc.vec.Vec U32),
      StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels → InstOK out4.t →
      res.val < arenaLen out4.t.u.levels →
      TermArenasExtend input.t.scope out4.t.scope → ArenaExtends input.t.u.levels out4.t.u.levels →
      TermArenasExtend ck5.en.t.scope out4.t.scope → ArenaExtends ck5.en.t.u.levels out4.t.u.levels →
      ArenaExtends input.env.names out4.env.names → NameTablesOK out4.env →
      HeadsKept input3.env input3.context out4.env out4.context →
      (∀ W', NativeOK W' ⟨checksOut, out4.env⟩ → StoreInv W' Ghost.init checksOut out4.env) →
      HolderOK out4.t out4.env checksOut.verdict_known checksOut.native →
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds →
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) →
      (∀ d ∈ decls.val, RowOK out4.t out4.env d) →
      GenFrame out4 input3 →
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) →
      (∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
        d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
          ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name)) →
      (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
      EnvOK out4.t out4.env out4.context
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                Function.update r c.d.name (some (ctorRow i0.params c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) →
      Tail out4 decls recursive reflexive res ils ds ck5 names) :
  ∃ (t : term.Terms) (levels params names recps : alloc.vec.Vec U32)
      (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) (elim : U32) (b k : Bool)
      (ck0 ck1 ck2 ck3 ck4 ck5 ck7 ck8 : check.Checker) (before2 before3 : parse.Input) (t7 : term.Terms)
      (e7 : env.Environment) (p1 : PackageCapture { inp2 with t } checks2) (p2 : PackageCapture before2 ck1.en.s)
      (p3 : PackageCapture { before2 with t := ck3.en.t } ck3.en.s) (p4 : PackageCapture { before3 with t := t7, env := e7 } ck5.en.s)
      (depCtx : synthetic.Context) (declared checked : parse.Input) (rulesChecks : nbe.Store)
      (without : alloc.vec.Vec env.Decl)
      (known : nbe.Known),
      names.val = inds.val.map (·.d.name) ∧
      term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t) ∧
      check.Checker.with_safety cfg t inp2.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0 ∧
      inductive.check_formers_and_domains ck0 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) i0.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (res, ils), ck1, params) ∧
      inductive.has_recursive_ctor ck1.en.t inp2.env (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref names) = Result.ok recursive ∧
      inductive.declare_checked_inductives { inp2 with t := ck1.en.t } (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2) ∧
      check.Checker.continuing cfg before2.t before2.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
        ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
      inductive.check_ctors ck2 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
        (alloc.vec.Vec.deref names) .Positive = Result.ok (.Ok (reflexive, shapes), ck3) ∧
      check.Checker.continuing cfg ck3.en.t before2.env p3.ctx p3.selected i0.d.params i0.d.unsafe_
        ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
      inductive.eliminates_only_into_prop ck4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref params) res = Result.ok (.Ok b, ck5) ∧
      (if Slice.len (alloc.vec.Vec.deref inds) = 1#usize then do
            let isZero ← universe.Terms.level_eq ck5.en.t res 0#u32
            if isZero then
              if Slice.len (alloc.vec.Vec.deref ctors) = 1#usize then do
                let ctor ← Slice.index_usize (alloc.vec.Vec.deref ctors) 0#usize
                Result.ok (ck5, decide (ctor.fields = 0#usize))
              else Result.ok (ck5, false)
            else Result.ok (ck5, false)
          else Result.ok (ck5, false)) = Result.ok (ck5, k) ∧
      inductive.declare_constructors { before2 with t := ck5.en.t } (alloc.vec.Vec.deref ctors) i0.params =
        Result.ok (.Ok (), before3) ∧
      (if b then Result.ok (before3.t, before3.env, i0.d.params, 0#u32) else do
            let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params)
            let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
            let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
            Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recps, elim) ∧
      check.Checker.with_safety cfg t7 e7 p4.ctx p4.selected recps i0.d.unsafe_ = Result.ok ck7 ∧
      inductive.recursor_declarations ck7 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref recnames)
        (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, ck8) ∧
      parse.views.Input.context { before3 with t := ck8.en.t, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := ck8.en.t, env := e7 } known (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref decls) = Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := ck8.en.t, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared cfg ck8.en.s (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out4, checksOut) ∧
  ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G5 : Ghost) (Δ5 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ (s : Fin inds.val.length),
        ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
            (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
      (∀ (s : Fin inds.val.length),
        ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
      GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs ∧ params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp2.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp2.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      (p2.ctx = p1.ctx → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = p2.ctx ∧
        CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
          (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
      LevelArenaWF ck5.en.t.u.levels ∧
      WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧
      TermArenasExtend ck3.en.t.scope ck5.en.t.scope ∧
      ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
      (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
      t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
      ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧
      (p4.ctx = p3.ctx → WorldExtends (engineWorld ck5.en) (engineWorld ck7.en)) ∧
      OuterOK (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
        ck7.en ∧
      ck7.en.t = t7 ∧
      ck7.en.env = e7 ∧ ck7.en.context = p4.ctx ∧
      (b = true → e7 = before3.env ∧ t7 = ck5.en.t) ∧
      (b = false → ∃ n, inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
        term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) ∧
      Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < termLen ck7.en.t.scope) ∧
      (∀ i ∈ inds.val, RawScoped ck7.en.t.scope i.d.ty (fun _ => False)) ∧
      (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope) (ctors.val.zip shapes.val) crs) ∧
      ctors.val.length = shapes.val.length ∧
      (k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
        ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
      (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      StoreOK out4.t.u.levels out4.t.scope ∧ LevelArenaWF out4.t.u.levels ∧ InstOK out4.t ∧
      res.val < arenaLen out4.t.u.levels ∧
      TermArenasExtend inp2.t.scope out4.t.scope ∧ ArenaExtends inp2.t.u.levels out4.t.u.levels ∧
      TermArenasExtend ck5.en.t.scope out4.t.scope ∧ ArenaExtends ck5.en.t.u.levels out4.t.u.levels ∧
      TermArenasExtend ck8.en.t.scope out4.t.scope ∧ ArenaExtends ck8.en.t.u.levels out4.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp2.env.names out4.env.names ∧ NameTablesOK out4.env ∧
      HeadsKept inp2.env inp2.context out4.env out4.context ∧
      (∀ W', NativeOK W' ⟨checksOut, out4.env⟩ → StoreInv W' Ghost.init checksOut out4.env) ∧
      (∀ d ∈ decls.val, RowOK out4.t out4.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out4.t out4.env out4.context (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom checksOut checks2 inp2.base_verdicts ∧
      IndexExtends inp2.env.name_keys out4.env.name_keys ∧
      out4 = { before3 with t := out4.t, env := out4.env, context := out4.context, generations := out4.generations } ∧
      (∃ (selfRec : inductive.Recursors) (Pv Mv Miv : List (U32 × RawTerm))
          (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
          (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
        selfRec.names = recnames.slice ∧ selfRec.universes = recps.slice ∧ selfRec.k = k ∧
        RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope out4.t.u.levels Δ7 inds.val ctors.val i0
          (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
        List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope Pv Mv Miv
          (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
          (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) k)
          decls.val (inds.val.zipIdx 0)) ∧
      Tail out4 decls recursive reflexive res ils ds ck5 names ∧
      -- the inputs of the second stage's literal transport
      ((∀ ind ∈ inds.val, RawLit inp2.t.scope ind.d.ty) →
        (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit inp2.t.scope root) →
        ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧
      ((∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o → parse.views.Input.spelling inp2 text = Result.ok o) ∧
        (∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
          o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ ds.map (·.name), o3 = some n ∧ arenaCell inp2.env.names n.val = some text)) ∧
        ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck3.en.known)[i]? = some (some m) →
          nameGet ck3.en.env text = Result.ok (some m) ∧
            ((ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
              m).isSome) ∧
      NameTablesOK ck3.en.env ∧
      WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }) ∧
      TermArenasExtend inp2.t.scope ck1.en.t.scope ∧
      TeleScoped (fun _ => False) pqs ∧ ValueFree ck1.en.locals pqs ∧
      SpellingAgrees { inp2 with t } p1.ctx ∧ SpellingAgrees before2 p2.ctx ∧
      SpellingAgrees { before2 with t := ck3.en.t } p3.ctx ∧ SpellingAgrees { before3 with t := t7, env := e7 } p4.ctx ∧
      ContextProgress out4 before3 := by
  -- the run of `generate_inner`
  obtain ⟨t, i, ps, levels, params, local1, binders1, local2, binders2, names, shapes, b, k, recps, elim,
    p1, ck0, ck1, t2, chk1, before2, p2, ck2, ck3, t4, chk3, before3, p3, ck4, ck5, t6, chk5,
    t7, e7, p4, ck7, ck8, t9, chk8, depCtx, known, without, declared, checked, rulesChecks,
    hat0, hps, hnmv, hl1, hb1, hl2, hb2', hpl, hws, hfd, parts1, hrec, hdci, hc2, hcc, parts2,
    hc4, heo, hk, parts3, hdc, hbr, hws7, hrd, parts4, hdep, hknown, hdeps, hwr, hdcl, hcr, hir⟩ :=
    generate_inner_calls hgen
  subst ps local1 binders1 local2 binders2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective parts1).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective parts2).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective parts3).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective parts4).symm
  have hiv : (alloc.vec.Vec.deref inds).val[0]? = some i := by
    simpa using Layered.Nbe.slice_index_usize_eq hat0
  have hi0i : i = i0 := by
    rw [vec_deref_val, hi0] at hiv
    exact (Option.some.inj hiv).symm
  subst i
  exact ⟨t, levels, params, names, recps, shapes, elim, b, k, ck0, ck1, ck2, ck3, ck4, ck5, ck7, ck8, before2,
    before3, t7, e7, p1, p2, p3, p4, depCtx, declared, checked, rulesChecks, without, known,
    by rw [hnmv, vec_deref_val], hpl, hws, hfd, hrec, hdci, hc2, hcc, hc4, heo, hk, hdc, hbr, hws7, hrd, hdep, hknown, hdeps, hwr,
    hdcl, hcr, hir,
    generate_inner_front_certs Tail hnames hi0 hrecLen ht3 hxNm3 hE3 cached3 hnames3 hroute3 base3 hnt3 hc3 hrecR hlw3 hxN3 hxL3 hgen hinp2 hxN2 hxL2 hok2 hlw2 hinst2 holder2 hst2 hfs hcfs hflags hTail
      hpl hws hfd hrec hdci hc2 hcc hc4 heo hk hdc hbr hws7 hrd hdep hwr hdcl hcr hir⟩


end Layered.Check
