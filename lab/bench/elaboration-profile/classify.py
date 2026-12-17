#!/usr/bin/env python3
"""Attribute perf samples of `lean` to the innermost meaningful Lean component.

Usage: classify.py STACKS.txt.gz...   (gzipped `perf script -F tid,period,ip,sym --no-inline`)

Each sample's cycles go to the first frame, from the leaf outward, that matches a
component rule; frames matching SKIP (runtime, containers, Expr and Name helpers,
monad plumbing) pass through, so their cost lands on the component that called them.
Separately, the leaf frame is classified to show where the time is physically spent, and
the inclusive shares of the term core and of instance search count every sample with such a
frame anywhere on its (possibly truncated) stack.
"""
import collections, gzip, re, sys

SKIP = re.compile('|'.join([
    r'^\[unknown\]$', r'^lean_apply', r'^lean_(dec|inc|alloc|free|del|mark|ctor|closure|mk_|copy|array|string|nat|int|uint|usize|io_|st_|thunk|task|sharecommon|box|unbox|nat_|name_|runtime)',
    r'^_?mi_', r'^lean::(object|dealloc|deactivate|free|run|apply|task|lthread|instantiate|abstract|replace|has_loose|lift_loose|lower_loose|expr|find|for_each|level|name|hash|mpz|mpn|cache|small|alloc|io|mutex|sharecommon|ir::interpreter::with_interpreter)',
    r'^l_(Array|List|Std|Nat|Int|String|Option|Prod|Id|EStateM|StateT|StateRefT|ReaderT|ExceptT|ExceptCpsT|IO|EIO|BaseIO|Except|Function|Char|Subarray|ByteArray|UInt\d*|Fin|Bool|Substring|Task|ST|Thunk|instMonad|instInhabited|instBEq|instHashable|panic|mkPanic)',
    r'PersistentHashMap|PersistentArray|HashMap|HashSet|RBNode|RBMap|RBTree|AssocList|PHashMap|SMap|NameMap|NameSet|FVarIdMap|MVarIdMap|ExprMap|ExprSet|ExprStructEq',
    r'^l_Lean_(Name|Expr|Level|LocalContext|LocalDecl|MetavarContext_(get|find|is)|KVMap|Syntax_(get|is)|SourceInfo|Option|Options|Json|Position|FileMap|MessageData|Format|Std_Format|instantiateLevelParams|ShareCommon|mkConst|mkApp|mkAppN|mkLambda|mkForall|mkLet|mkSort|mkFVar|mkMVar|mkBVar|mkLevel|mkNatLit|mkStrLit|mkRawNatLit|Core_(checkSystem|checkMaxHeartbeats|checkInterrupted|withIncRecDepth|liftIOCore|instMonad)|addTrace|isTracingEnabledFor|checkTraceOption|profileit|withTraceNode|withRef|getRef|MonadRef|liftM|monadLift|instMonadLift|throwError|Exception|InternalExceptionId|MonadExcept|catchInternal|withReader|modifyGet|EnvExtension_getState|PersistentEnvExtension_getState|ScopedEnvExtension_getState|Environment_find|Kernel_Environment_find|Environment_contains|ConstantInfo|isRec|getConstInfo|throwKernelException|withOptions|Meta_(withLocal|withNew|withReader|liftMetaM|MetaM_run|withLCtx|withLetDecl|withConfig|withTransparency|withReducible|withDefault|withInstances|savingCache|withIncRecDepth|checkSystem|checkpointDefEq|saveState|SavedState|withAtLeastTransparency|getConfig|getTransparency|mkFreshExprMVar|mkFreshLevelMVar|mkFreshId|mkFreshFVarId|instMonad|instAlternative|instMonadBacktrack|instantiateForall|instantiateLambda|getLocalDecl|getMVarDecl|getFVarLocalDecl|findLocalDecl|forallTelescope|lambdaTelescope|forallBoundedTelescope|withLocalDecl|mapForall|withExistingLocalDecls|Cache|withCatchingRuntimeEx))',
    r'^lean::(?!type_checker|inductive|quot|ir::interpreter|add_inductive|environment::add|kernel|check_)',
    r'^lean_(?!whnf|is_expr_def_eq|infer_type|synth_pending|instantiate_(expr|level)_mvars|kernel|add_decl|ir_|run_init|eval_const|read_module|replace_expr|find_expr|find_ext_expr)',
    r'^(void |bool |unsigned |lean_object\* |std::)', r'^operator', r'_boxed$', r'^l___private_Init_', r'^l___private_Std_', r'^std::', r'^__', r'^(mem|str)', r'^pthread', r'^_init', r'^__libc',
]))

RULES = [
    ('import',            r'importModules|finalizeImport|readModuleData|lean_read_module_data|compacted_region|importModulesCore|ImportM|mkInitialExtensionStates|setImportedEntries|finalizePersistentExtensions|Lean_Environment_ofKernelEnv|lean_import'),
    ('kernel',            r'lean::type_checker|lean::inductive|lean::quot|lean_kernel_|lean::environment::add|lean_add_decl|lean::add_inductive|lean::kernel|lean::check_'),
    ('interpretation',    r'lean::ir::interpreter|lean_ir_find_env_decl|findEnvDecl|lean_run_init|lean_eval_const|lean_run_mod_init'),
    ('instantiateMVars',  r'instantiate_mvars|lean_instantiate_(expr|level)_mvars|instantiateMVars|instantiateLevelMVars'),
    ('isDefEq',           r'ExprDefEq|isExprDefEq|isDefEq|LevelDefEq|isLevelDefEq|UnificationHint|CheckAssignment|checkAssignment|processPostponed|lean_is_expr_def_eq'),
    ('whnf',              r'Meta_WHNF|whnf|unfoldDefinition|reduceMatcher|reduceRec|reduceProj|reduceNat|reduceBinNat|Meta_reduce|smartUnfolding|getStuckMVar|unfoldProjInst|getUnfoldableConst|lean_whnf'),
    ('inferType',         r'InferType|inferType|lean_infer_type|Meta_isProp|Meta_isProof|Meta_isType|Meta_getLevel|throwFunctionExpected|Meta_isTypeFormer'),
    ('typeclass search',  r'SynthInstance|synthInstance|synthPending|lean_synth_pending|Meta_Instances|getInstances|getDefaultInstances|getGlobalInstances'),
    ('discrimination trees', r'DiscrTree'),
    ('simp',              r'Simp|_simp|dsimp|simproc|Simproc'),
    ('grind/omega/decide',r'Grind|grind|Omega|omega|Cutsat|cutsat|BVDecide|Linarith|Decide'),
    ('other term operations', r'InstantiateLevelParams|instantiateLevelParams|Level_substParams|instantiateTypeLevelParams|instantiateValueLevelParams|lean_replace_expr|lean_find_expr|lean_find_ext_expr|mkLambdaFVars|mkForallFVars|mkLetFVars|elimMVarDeps|MetavarContext_MkBinding|abstractRange|Expr_abstractM|headBeta|betaRev|Meta_instantiateForall|Meta_instantiateLambda|Expr_replace|replaceFVar|Lean_Expr_instantiate'),
    ('compilation',       r'Lean_Compiler|Lean_IR|LCNF|_lcnf|lean_ir_|EmitC|compileDecl'),
    ('linting',           r'Linter|runLinters|linter'),
    ('parsing',           r'Lean_Parser|lean_parse|Parser_|tokenFn|whitespace'),
    ('pretty printing',   r'PrettyPrinter|Delaborator|delab|Formatter|ppExpr|ppGoal|MessageData_format|MessageData_toString'),
    ('tactic framework',  r'Lean_Elab_Tactic|Lean_Meta_Tactic|evalTactic|TacticM'),
    ('environment and names', r'AddDecl|addDecl|ResolveName|NameTrie|PrivateName|privateToUserName|MacroScopes|Lean_Environment|EnvExtension|Attribute|getReducibilityStatus|ReducibilityStatus|getAliases|DeclarationExtension|AsyncConst|PrefixTree|isReservedName|Lean_Name|replaceRef|mainModule|realizeConst|Lean_Elab_InfoTree|InfoTree|pushInfo|Lean_Elab_ContextInfo|addCompletionInfo|addTermInfo|DocString|declRange|DeclarationRange|getModuleIdx|findModuleIdx'),
    ('term/command elab', r'Lean_Elab'),
    ('other Meta',        r'Lean_Meta'),
    ('other Lean',        r'^l_Lean|^l___private_Lean|^lean_'),
    ('other',             r'.'),
]
RULES = [(n, re.compile(p)) for n, p in RULES]

LEAF = [
    ('RC and allocation', r'^lean_(dec|inc|alloc|free|del|mark)|^_?mi_|lean::(dealloc|deactivate|free|small|alloc)|del_core|free_object|^l_lean_(dec|inc)'),
    ('C++ Expr primitives', r'^lean::(instantiate|abstract|replace|has_loose|lift_loose|lower_loose|expr|find|for_each|level|hash)|^lean_expr_|^lean_level_|expr_eq_fn|expr_lt'),
    ('hash maps and tries', r'PersistentHashMap|HashMap|HashSet|RBNode|RBMap|AssocList|PHashMap|DiscrTree|binSearch|PersistentArray'),
    ('Expr/Name/Level helpers in Lean', r'^l_Lean_(Expr|Name|Level)|^lean_name|^l_Lean_mk|instantiateLevelParams'),
    ('interpreter', r'lean::ir::interpreter'),
    ('kernel', r'lean::type_checker|lean::inductive'),
    ('other', r'.'),
]
LEAF = [(n, re.compile(p)) for n, p in LEAF]

CORE = ['isDefEq', 'whnf', 'inferType', 'instantiateMVars', 'other term operations']
CORE_FRAME = re.compile(r'ExprDefEq|isExprDefEq|isDefEq|LevelDefEq|Meta_WHNF|whnf|InferType|inferType|instantiate_mvars|instantiateMVars|lean_is_expr_def_eq|lean_whnf|lean_infer_type')
SEARCH_FRAME = re.compile(r'SynthInstance|synthInstance|synthPending|lean_synth_pending')

def classify(frames):
    comp = None
    for f in frames:
        if SKIP.search(f):
            continue
        for n, r in RULES:
            if r.search(f):
                comp = n
                break
        break
    if comp is None:
        comp = 'unattributed'
    # A sample anywhere under import belongs to it, whatever it calls.
    for f in frames:
        if RULES[0][1].search(f):
            comp = 'import'
            break
    leaf = next((f for f in frames if not re.match(r'^(\[unknown\]|lean_apply)', f)), '')
    leafc = next(n for n, r in LEAF if r.search(leaf)) if leaf else 'other'
    return comp, leafc

def samples(path):
    with gzip.open(path, 'rt', errors='replace') as fh:
        period, frames = None, []
        for line in fh:
            line = line.rstrip('\n')
            if not line:
                if period is not None:
                    yield period, frames
                period, frames = None, []
            elif re.match(r'^\s*\d+\s+\d+\s*$', line):
                period = int(line.split()[-1])
            else:
                parts = line.strip().split(' ', 1)
                frames.append(parts[1] if len(parts) > 1 else '[unknown]')
        if period is not None:
            yield period, frames

def main():
    comp_tot = collections.Counter()
    cross = collections.Counter()
    core_incl = search_incl = 0
    for path in sys.argv[1:]:
        for period, frames in samples(path):
            comp, leafc = classify(frames)
            comp_tot[comp] += period
            cross[(comp, leafc)] += period
            if comp != 'import':
                core_incl += period if any(CORE_FRAME.search(f) for f in frames) else 0
                search_incl += period if any(SEARCH_FRAME.search(f) for f in frames) else 0
    total = sum(comp_tot.values())
    noimp = total - comp_tot['import']
    print(f'{"component":28} {"share":>7} {"excl. import":>13}')
    for n, v in comp_tot.most_common():
        print(f'{n:28} {100*v/total:6.1f}% {"" if n=="import" else f"{100*v/noimp:12.1f}%"}')
    print()
    leaf_tot = collections.Counter()
    for (comp, leafc), v in cross.items():
        if comp != 'import':
            leaf_tot[leafc] += v
    print('leaf frame, excluding import:')
    for n, v in leaf_tot.most_common():
        print(f'  {n:34} {100*v/noimp:5.1f}%')
    print()
    core_v = sum(comp_tot[n] for n in CORE)
    print(f'term core ({", ".join(CORE)}): {100*core_v/noimp:.1f}% of non-import')
    for leafc in [n for n, _ in LEAF]:
        v = sum(cross[(n, leafc)] for n in CORE)
        print(f'  leaf {leafc:34} {100*v/max(core_v, 1):5.1f}% of core')
    print()
    print(f'inclusive, at least: term core {100*core_incl/noimp:.1f}%, instance search {100*search_incl/noimp:.1f}% of non-import')

main()
