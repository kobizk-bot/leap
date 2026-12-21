import Layered.Nbe.Physical.SpineChain
import Layered.Nbe.Physical.ChainReplay
import Layered.Nbe.Physical.Inv
import LeapRefinement.Transfer.Twin.Env
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Transfer.Twin.NbeEngine
import LeapRefinement.Transfer.Twin.NbeEngineExtra
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.NbeEngineFunctions
import LeapRefinement.Transfer.Twin.NbeEngineImport
import LeapRefinement.Transfer.Twin.NbeEngineString
import LeapRefinement.Transfer.Twin.NbeView
import LeapRefinement.Transfer.Twin.NbeViewImpl
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Transfer.Twin.Term
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.Universe
import LeapRefinement.Transfer.Twin.UniverseSubstitute
import LeapRefinement.Transfer.Twin.VerifiedInterner
import LeapRefinement.Transfer.Twin.VerifiedLevelScope

/-!
# `Inv`-indexed external-callee source-equation adapters for `evaluator_knot`

Each wrapper adapts the corresponding `Leap.Host.Transfer.*_src` theorem on `Twin` bodies
to take `Inv W G Δ en` (and `en.view = ok vw` for `nbe.View` receivers), unpacking the
well-formedness fields maintained by `WorldMatches`, `LevelArenaWF`, and `StoreClearable`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
  Leap.Host.Transfer Leap.Statement Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Nbe.Physical.KnotSrc

open Layered.Nbe.Physical

private theorem view_t_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = ok vw) :
    vw.t = en.t := by
  unfold nbe.Engine.view at h; cases Result.ok_injective h; rfl

private theorem view_env_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = ok vw) :
    vw.env = en.env := by
  unfold nbe.Engine.view at h; cases Result.ok_injective h; rfl

private theorem terms_deref_eq {t : term.Terms} {st : scope_backend.Storage}
    (h : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = ok st) :
    st = t.scope := by
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  exact (Result.ok_injective h).symm

private theorem env_decls_eq {e : env.Environment}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (h : env.Environment.impl.decls e = ok m) :
    m = alloc.sync.Arc.deref e.decls := by
  unfold env.Environment.impl.decls at h
  exact (Result.ok_injective h).symm

private theorem env_name_map_eq {e : env.Environment}
    {m : storage.Map (alloc.sync.Arc Str) U32}
    (h : env.Environment.impl.name_map e = ok m) :
    m = alloc.sync.Arc.deref e.name_map := by
  unfold env.Environment.impl.name_map at h
  exact (Result.ok_injective h).symm

private theorem declsFlat_deref {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en) :
    ∀ m, env.Environment.impl.decls en.env = ok m →
      ∀ fm, m.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
          (alloc.sync.Arc.deref fm).entries := fun _ hm fm hfm =>
  hinv.world.declsFlat fm (env_decls_eq hm ▸ hfm)

private theorem nameMapFlat_deref {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en) :
    ∀ m, env.Environment.impl.name_map en.env = ok m →
      ∀ fm, m.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
          (alloc.sync.Arc.deref fm).entries := fun _ hm fm hfm =>
  hinv.world.nameMapFlat fm (env_name_map_eq hm ▸ hfm)

theorem contains_decl_src {W G Δ} {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.contains_decl en.env n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.contains_decl en.env n).entry q = ok (r, rest)) :
    env.Environment.contains_decl en.env n = ok r :=
  env.Environment.contains_decl_src hinv.world.declsFlat hq h

theorem universe_arity_src {W G Δ} {en : nbe.Engine} {n : U32} {i i' : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : error_ast.Error error.Diagnostic}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.universe_arity en.env n i i').eval
      (Leap.Host.Twin.Body.Kernel.error.universe_arity en.env n i i').entry q = ok (r, rest)) :
    error.universe_arity en.env n i i' = ok r :=
  error.universe_arity_src hinv.world.namesWF hq h

theorem absent_arguments_src {W G Δ} {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U64 × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments en n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments en n).entry q = ok (r, rest)) :
    nbe.Engine.absent_arguments en n = ok r :=
  nbe.Engine.absent_arguments_src hinv.world.storeWF.packed hinv.world.storeWF.wide_masks
    hinv.world.declsFlat hq h

theorem apply_many_loop0_loop0_src {W G Δ} {args : Slice nbe.V} {en : nbe.Engine} {f : nbe.V}
    {i : Usize} {i1 : U32} {env1 : nbe.EnvId} {body : U32} {env2 : nbe.EnvId} {body1 : U32}
    {i2 : Usize} {body2 : U32} {e1 : env.Environment} {c : synthetic.Context}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Engine × Usize × U32}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).entry q = ok (r, rest)) :
    nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c = ok r :=
  nbe.Engine.apply_many_loop0_loop0_src hinv.world.storeWF.packed hq h

theorem binds_unused_src {W G Δ} {en : nbe.Engine} {p : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en p).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en p).entry q = ok (r, rest)) :
    nbe.Engine.binds_unused en p = ok r :=
  nbe.Engine.binds_unused_src
    (fun _ hv => view_t_eq hv ▸ hinv.world.storeWF.packed)
    (fun _ hv => view_t_eq hv ▸ hinv.world.storeWF.wide_masks) hq h

theorem check_constant_src {W G Δ} {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant en n levels).entry q = ok (r, rest)) :
    nbe.Engine.check_constant en n levels = ok r :=
  nbe.Engine.check_constant_src hinv.world.declsFlat hinv.world.namesWF hinv.levels.mem hq h

theorem const_levels_src {W G Δ} {en : nbe.Engine} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels en e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels en e).entry q = ok (r, rest)) :
    nbe.Engine.const_levels en e = ok r :=
  nbe.Engine.const_levels_src hinv.world.storeWF.packed
    (fun _ hd => terms_deref_eq hd ▸ hinv.world.storeWF.level_args)
    hinv.world.srcLevelArenaWF.mem hinv.levels.mem hinv.clearable.uFlat hq h

theorem constant_src {W G Δ} {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.V × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant en n levels).entry q = ok (r, rest)) :
    nbe.Engine.constant en n levels = ok r :=
  nbe.Engine.constant_src hinv.world.declsFlat hq h

theorem decl_src {W G Δ} {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result env.Decl nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (r, rest)) :
    nbe.Engine.decl en n = ok r :=
  nbe.Engine.decl_src hinv.world.declsFlat hinv.world.namesWF hq h

theorem eval_const_head_src {W G Δ} {en : nbe.Engine} {env1 : nbe.EnvId} {head : U32}
    {hp_node : scope_backend.PackedNode} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Head × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).entry q = ok (r, rest)) :
    nbe.Engine.eval_const_head en env1 head hp_node = ok r :=
  nbe.Engine.eval_const_head_src hinv.world.storeWF.packed
    (fun _ hd => terms_deref_eq hd ▸ hinv.world.storeWF.level_args)
    hinv.world.srcLevelArenaWF.mem hinv.levels.mem hinv.clearable.uFlat (declsFlat_deref hinv) hq h

theorem fast_key_env_inline_src {W G Δ} {en : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {m : scope_backend.PackedMeta} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).entry q = ok (r, rest)) :
    nbe.Engine.fast_key_env_inline en env1 e m = ok r :=
  nbe.Engine.fast_key_env_inline_src hinv.world.storeWF.packed hinv.world.storeWF.extra
    hinv.world.storeWF.wide_masks hq h

theorem known_src {W G Δ} {en : nbe.Engine} {k : Option U32} {what : Str}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result U32 nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).entry q = ok (r, rest)) :
    nbe.Engine.impl.known en k what = ok r :=
  nbe.Engine.impl.known_src hinv.world.declsFlat (nameMapFlat_deref hinv) hinv.world.namesWF hq h

theorem string_expansion_supported_src {W G Δ} {en : nbe.Engine} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).entry q = ok (r, rest)) :
    nbe.Engine.impl.string_expansion_supported en = ok r :=
  nbe.Engine.impl.string_expansion_supported_src hinv.world.declsFlat
    hinv.world.storeWF.packed hinv.world.storeWF.extra hinv.world.storeWF.level_args
    hinv.world.srcLevelArenaWF.mem hq h

theorem import_level_src {W G Δ} {en : nbe.Engine} {l : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level en l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level en l).entry q = ok (r, rest)) :
    nbe.Engine.import_level en l = ok r :=
  nbe.Engine.import_level_src hinv.world.srcLevelArenaWF.mem hinv.levels.mem
    hinv.clearable.uFlat hq h

theorem infer_compound_loop1_loop0_src {W G Δ} {iter : core.ops.range.Range Usize}
    {en : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {first_f first_a head : U32}
    {hp_node : scope_backend.PackedNode} {args : Slice U32} {head_env : nbe.EnvId}
    {args_len : Usize} {t : nbe.Ty} {idx : Usize} {function i : U32}
    {e1 : env.Environment} {c : synthetic.Context} {args1 : Slice U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)}
    {s2 : Slice env.DeclMeta} {e2 : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array U32 2#usize)}
    {s5 : Slice env.DeclMeta} {e3 : env.Environment} {c2 : synthetic.Context}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Engine × U32}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
      first_f first_a head hp_node args head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1
      s3 s4 s5 e3 c2).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
        first_f first_a head hp_node args head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1
        s3 s4 s5 e3 c2).entry q = ok (r, rest)) :
    nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p first_f first_a head hp_node args
      head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 = ok r :=
  nbe.Engine.infer_compound_loop1_loop0_src hinv.world.storeWF.packed.base hq h

theorem level_eq_src {W G Δ} {en : nbe.Engine} {a b : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (r, rest)) :
    nbe.Engine.level_eq en a b = ok r :=
  nbe.Engine.level_eq_src hinv.levels.mem hq h

theorem levels_eq_src {W G Δ} {en : nbe.Engine} {a b : nbe.List} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en a b).entry q = ok (r, rest)) :
    nbe.Engine.levels_eq en a b = ok r :=
  nbe.Engine.levels_eq_src hinv.levels.mem hq h

theorem literal_src {W G Δ} {en : nbe.Engine} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.V × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.literal en e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.literal en e).entry q = ok (r, rest)) :
    nbe.Engine.literal en e = ok r :=
  nbe.Engine.literal_src hinv.world.storeWF.packed.base hinv.world.storeWF.nats.base hq h

theorem major_function_expected_src {W G Δ} {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {args : Slice nbe.V} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).entry q = ok (r, rest)) :
    nbe.Engine.major_function_expected en n levels args = ok r :=
  nbe.Engine.major_function_expected_src hinv.world.declsFlat hq h

theorem named_src {W G Δ} {en : nbe.Engine} {n : U32} {levels : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.V × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n levels).entry q = ok (r, rest)) :
    nbe.Engine.named en n levels = ok r :=
  nbe.Engine.named_src hinv.world.declsFlat hinv.world.namesWF hq h

theorem nat_constructor_src {W G Δ} {en : nbe.Engine} {v : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = ok (r, rest)) :
    nbe.Engine.nat_constructor en v = ok r :=
  nbe.Engine.nat_constructor_src hinv.world.declsFlat (nameMapFlat_deref hinv) hinv.world.namesWF hq h

theorem never_zero_src {W G Δ} {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = ok (r, rest)) :
    nbe.Engine.never_zero en n = ok r :=
  nbe.Engine.never_zero_src hinv.world.declsFlat hinv.world.namesWF hinv.world.srcLevelArenaWF.mem hq h

theorem pi_uses_binder_src {W G Δ} {en : nbe.Engine} {pi : nbe.Pi} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).entry q = ok (r, rest)) :
    nbe.Engine.pi_uses_binder en pi = ok r :=
  nbe.Engine.pi_uses_binder_src
    (fun _ hv => view_t_eq hv ▸ hinv.world.storeWF.packed)
    (fun _ hv => view_t_eq hv ▸ hinv.world.storeWF.wide_masks) hq h

theorem positive_instance_src {W G Δ} {en : nbe.Engine} {l : U32} {params : Slice U32}
    {levels : nbe.List} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_instance en l params levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_instance en l params levels).entry q = ok (r, rest)) :
    nbe.Engine.positive_instance en l params levels = ok r :=
  nbe.Engine.positive_instance_src hinv.world.srcLevelArenaWF.mem hinv.levels.mem hq h

theorem same_closure_src {W G Δ} {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).entry q = ok (r, rest)) :
    nbe.Engine.same_closure en x y = ok r :=
  nbe.Engine.same_closure_src hinv.world.storeWF.packed hinv.world.storeWF.wide_masks hq h

theorem same_head_src {W G Δ} {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (r, rest)) :
    nbe.Engine.same_head en x y = ok r :=
  nbe.Engine.same_head_src hinv.levels.mem hq h

theorem check_proj_opaque_src {W G Δ} {en : nbe.Engine} {v : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).entry q = ok (r, rest)) :
    nbe.Engine.check_proj_opaque en v = ok r :=
  nbe.Engine.check_proj_opaque_src hinv.world.declsFlat hinv.world.namesWF hq h

theorem same_opaque_atom_src {W G Δ} {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).entry q = ok (r, rest)) :
    nbe.Engine.same_opaque_atom en x y = ok r :=
  nbe.Engine.same_opaque_atom_src hinv.levels.mem hq h

theorem string_parts_src {W G Δ} {en : nbe.Engine} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (U32 × U32 × U32 × U32 × U32) nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).entry q = ok (r, rest)) :
    nbe.Engine.string_parts en = ok r :=
  nbe.Engine.string_parts_src hinv.world.declsFlat (nameMapFlat_deref hinv) hinv.world.namesWF hq h

theorem string_type_src {W G Δ} {en : nbe.Engine} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en).entry q = ok (r, rest)) :
    nbe.Engine.string_type en = ok r :=
  nbe.Engine.string_type_src hinv.world.declsFlat (nameMapFlat_deref hinv) hinv.world.namesWF
    hinv.world.storeWF.packed hinv.world.storeWF.extra hinv.world.storeWF.level_args
    hinv.world.srcLevelArenaWF.mem hq h

theorem subst_level_src {W G Δ} {en : nbe.Engine} {envId : nbe.EnvId} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level en envId l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level en envId l).entry q = ok (r, rest)) :
    nbe.Engine.subst_level en envId l = ok r :=
  nbe.Engine.subst_level_src hinv.levels.mem hinv.clearable.uFlat hq h

theorem subst_list_src {W G Δ} {en : nbe.Engine} {envId : nbe.EnvId} {list : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list en envId list).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list en envId list).entry q = ok (r, rest)) :
    nbe.Engine.subst_list en envId list = ok r :=
  nbe.Engine.subst_list_src hinv.levels.mem hinv.clearable.uFlat hq h

theorem subst_root_src {W G Δ} {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n levels).entry q = ok (r, rest)) :
    nbe.Engine.subst_root en n levels = ok r :=
  nbe.Engine.subst_root_src hinv.world.declsFlat hinv.world.namesWF hinv.levels.mem hq h

theorem view_class_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Class}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.class vw n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.class vw n).entry q = ok (r, rest)) :
    nbe.View.class vw n = ok r :=
  nbe.View.class_src (view_env_eq hvw ▸ declsFlat_deref hinv) hq h

theorem view_extra_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {idx : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).entry q = ok (r, rest)) :
    nbe.View.impl.extra vw idx = ok r :=
  nbe.View.impl.extra_src (view_t_eq hvw ▸ hinv.world.storeWF.extra) hq h

theorem view_packed_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = ok (r, rest)) :
    nbe.View.impl.packed vw e = ok r :=
  nbe.View.impl.packed_src (view_t_eq hvw ▸ hinv.world.storeWF.packed) hq h

theorem view_mask_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U64}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = ok (r, rest)) :
    nbe.View.mask vw e = ok r :=
  nbe.View.mask_src (view_t_eq hvw ▸ hinv.world.storeWF.packed)
    (view_t_eq hvw ▸ hinv.world.storeWF.wide_masks) hq h

theorem view_name_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Str}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.name vw n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.name vw n).entry q = ok (r, rest)) :
    nbe.View.name vw n = ok r :=
  nbe.View.name_src (view_env_eq hvw ▸ hinv.world.namesWF) hq h

theorem view_nonrec_structure_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw n).entry q = ok (r, rest)) :
    nbe.View.nonrec_structure vw n = ok r :=
  nbe.View.nonrec_structure_src (view_env_eq hvw ▸ declsFlat_deref hinv) hq h

theorem view_peel_apps_from_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {n : Usize} {buf : Array U32 16#usize} {spill : alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (U32 × scope_backend.PackedNode × Slice U32) × (Array U32 16#usize × alloc.vec.Vec U32)}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw e n buf spill).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw e n buf spill).entry q = ok (r, rest)) :
    nbe.View.peel_apps_from vw e n buf spill = ok r :=
  nbe.View.peel_apps_from_src (view_t_eq hvw ▸ hinv.world.storeWF.packed) hq h

theorem view_str_literal_src {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Str}
    (hinv : Inv W G Δ en) (hvw : en.view = ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).entry q = ok (r, rest)) :
    nbe.View.str_literal vw e = ok r :=
  nbe.View.str_literal_src (view_t_eq hvw ▸ hinv.world.storeWF.packed)
    (fun _ hd => terms_deref_eq hd ▸ view_t_eq hvw ▸ hinv.world.storeWF.strs) hq h

theorem mask_from_packed_src {W G Δ} {en : nbe.Engine} {p : scope_backend.PackedNode}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U64}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed en.t.scope p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed en.t.scope p).entry q = ok (r, rest)) :
    scope_backend.Storage.mask_from_packed en.t.scope p = ok r :=
  scope_backend.Storage.mask_from_packed_src hinv.world.storeWF.wide_masks hq h

theorem terms_positive_src {W G Δ} {en : nbe.Engine} {a : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Terms.positive en.t a).eval
      (Leap.Host.Twin.Body.Kernel.term.Terms.positive en.t a).entry q = ok (r, rest)) :
    term.Terms.positive en.t a = ok r :=
  term.Terms.positive_src hinv.world.srcLevelArenaWF.mem hq h

theorem universes_imax_src {W G Δ} {en : nbe.Engine} {a b : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).entry q = ok (r, rest)) :
    term.Universes.imax en.s.u a b = ok r :=
  term.Universes.imax_src hinv.levels.mem hinv.clearable.uFlat hq h

theorem universes_level_allowed_src {W G Δ} {en : nbe.Engine} {l : U32} {params : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l params).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l params).entry q = ok (r, rest)) :
    term.Universes.level_allowed en.s.u l params = ok r :=
  term.Universes.level_allowed_src hinv.levels.mem hq h

theorem universes_param_levels_src {W G Δ} {en : nbe.Engine} {ps : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : alloc.vec.Vec U32 × term.Universes}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels en.s.u ps).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels en.s.u ps).entry q = ok (r, rest)) :
    term.Universes.param_levels en.s.u ps = ok r :=
  term.Universes.param_levels_src hinv.levels.mem hinv.clearable.uFlat hq h

theorem universes_positive_src {W G Δ} {en : nbe.Engine} {a : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u a).entry q = ok (r, rest)) :
    term.Universes.positive en.s.u a = ok r :=
  term.Universes.positive_src hinv.levels.mem hq h

theorem universes_succ_src {W G Δ} {en : nbe.Engine} {a : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u a).entry q = ok (r, rest)) :
    term.Universes.succ en.s.u a = ok r :=
  term.Universes.succ_src hinv.levels.mem hinv.clearable.uFlat hq h

theorem universe_terms_level_eq_src {W G Δ} {en : nbe.Engine} {av bv : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hinv : Inv W G Δ en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.universe.Terms.level_eq en.t av bv).eval
      (Leap.Host.Twin.Body.Kernel.universe.Terms.level_eq en.t av bv).entry q = ok (r, rest)) :
    universe.Terms.level_eq en.t av bv = ok r :=
  universe.Terms.level_eq_src hinv.world.srcLevelArenaWF.mem hq h

open Leap.Refinement.Fixpoint

theorem congruent_chain_src {W G Δ} {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hinv : Inv W G Δ en) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
      (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.congruent_chain en x y = Result.ok r := by
  refine ChainReplay.congruent_chain_src ?_ (by intros; exact absent_arguments_src (by assumption) (by assumption) (by assumption)) ?_ hinv hq h
  · intro e x y own q rest b e' hinv legal run
    have src := same_head_src hinv legal run
    refine ⟨src, ?_⟩
    have h := src
    unfold nbe.Engine.same_head at h
    obtain ⟨_, hv, h⟩ := bind_eq_ok h
    obtain ⟨_, hx, h⟩ := bind_eq_ok h
    obtain ⟨_, hv', h⟩ := bind_eq_ok h
    obtain ⟨_, hy, _⟩ := bind_eq_ok h
    obtain ⟨sx, hsx, _⟩ := view_val_spec hv hx
    obtain ⟨sy, hsy, _⟩ := view_val_spec hv' hy
    obtain ⟨_, rx⟩ := hinv.valsRead x sx hsx
    obtain ⟨_, ry⟩ := hinv.valsRead y sy hsy
    exact (hinv.of_same_head rx ry src).1.inv
  · intro e x y b e' hinv src
    have h := src
    unfold nbe.Engine.absent_pair at h
    obtain ⟨_, hv, h⟩ := bind_eq_ok h
    obtain ⟨_, hx, h⟩ := bind_eq_ok h
    obtain ⟨_, hv', h⟩ := bind_eq_ok h
    obtain ⟨_, hy, _⟩ := bind_eq_ok h
    obtain ⟨sx, hsx, _⟩ := view_val_spec hv hx
    obtain ⟨sy, hsy, _⟩ := view_val_spec hv' hy
    obtain ⟨_, rx⟩ := hinv.valsRead x sx hsx
    obtain ⟨_, ry⟩ := hinv.valsRead y sy hsy
    exact (chain_absent hinv rx ry src).1.inv

end Layered.Nbe.Physical.KnotSrc
