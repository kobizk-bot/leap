#[test]
fn synchronous_auxiliary_declarations_see_their_checked_prefix() {
    check_project(&[("CompPoly", include_str!("../fixtures/synchronous_auxiliary_declarations.lean"))]);
}

#[test]
fn nested_term_elaborators_see_the_callers_extension_state() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/term_elab_caller_extensions_producer.lean")),
        ("CompPoly", include_str!("../fixtures/term_elab_caller_extensions_consumer.lean")),
    ]);
}

#[test]
fn scoped_reducibility_is_exported_and_ends_with_its_scope() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/scoped_reducibility_producer.lean")),
        ("CompPoly", include_str!("../fixtures/scoped_reducibility_consumer.lean")),
    ]);
}

#[test]
fn by_elab_runs_bracketed_and_indented_sequences() {
    check_project(&[("Aeneas", include_str!("../fixtures/by_elab.lean"))]);
}

#[test]
fn synthesis_scope_keeps_outer_pending_metavariables_out() {
    check_project(&[("CompPoly", include_str!("../fixtures/synthesis_scope_pending.lean"))]);
}

/// A postponed term keeps its info hole for the tactics and variable uses recorded when it resumes.
#[test]
fn postponed_term_keeps_its_info_hole() {
    check_project(&[("CompPoly", include_str!("../fixtures/postponed_term_info_hole.lean"))]);
}

/// AutoTry runs with the metavariable context kept by a native unsolved-goals message.
#[test]
fn auto_try_message_goal() {
    check_project(&[("CompPoly", include_str!("../fixtures/auto_try_message_goal.lean"))]);
}

/// A double-quoted name in an exported declaration resolves outside the exporting scope, as stock's does: it may name
/// a constant the module only meta-imports.
#[test]
fn quoted_names_resolve_outside_the_exporting_scope() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/quoted_name_meta_import_producer.lean")),
        ("CompPoly", include_str!("../fixtures/quoted_name_meta_import.lean")),
    ]);
}

/// A pattern variable a match leaves inaccessible, in a later field's type inside a `let`, is erased of its annotation
/// as Lean's `eraseInaccessibleAnnotations` erases every subterm's: Qq unquotes its occurrences as one term.
#[test]
fn inaccessible_annotations_are_erased_inside_lets() {
    check_project(&[("CompPoly", include_str!("../fixtures/inaccessible_in_let.lean"))]);
}

/// `@(t)` elaborates `t`, a macro's expansion included, without implicit lambdas.
#[test]
fn explicit_terms_expand_macros_without_implicit_lambdas() {
    check_project(&[("CompPoly", include_str!("../fixtures/explicit_macro_expansion.lean"))]);
}

/// Expected type propagation instantiates the function type before the next explicit argument: a function argument
/// keeps the beta redex of an earlier argument substituted into its expected type's unfolding.
#[test]
fn fun_argument_keeps_beta_redex() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_arg_beta_redex.lean"))]);
}

/// A failing structure command's handlers take up the records logged since it began, not its predecessors': the
/// module fails with the command's own error.
#[test]
fn structure_handlers_take_their_command_records() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name,
    // one whose imports are in the project's dependency set.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/structure_handler_records.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let reason = row["reason"].as_str().unwrap();
    assert!(reason.starts_with("Type mismatch") && !reason.contains("meta layer"), "{reason}");
}

/// A message is formatted in the environment it was logged in, the scoped notation of an `open … in` in force, though
/// it is reported after the scope ends; a message of a branch a backtracking point drops is not reported.
#[test]
fn messages_format_in_their_logged_scope() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/scoped_notation_messages.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/scoped_notation_messages.messages"));
}

/// An exception a Lean term elaborator throws keeps its message data and reference in the native elaborator: logged at
/// the command for a reference with no position, at its reference otherwise, its terms printed by Lean's formatter. The
/// fixture's `#guard_msgs` hold stock's messages and positions.
#[test]
fn thrown_term_errors_keep_message_and_reference() {
    check_project(&[("CompPoly", include_str!("../fixtures/thrown_term_errors.lean"))]);
}

/// A parser function defined by a `partial def` that refers to itself through the parser it is the function of
/// reads as a cyclic parser, which quotations of it parse with.
#[test]
fn self_referential_parser_fn_reads() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/recursive_parser_fn.lean"))]);
}

/// A nested occurrence whose container's parameter is a lambda has its auxiliary's minor premises, named and kinded as
/// the container's constructors, and the next auxiliary keeps its own: `Star.refl`'s binder stays explicit.
#[test]
fn nested_lambda_parameter_minors() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_lambda_parameter_minors.lean"))]);
}

/// Compiled code that applies an erased proof gets the erased value back.
#[test]
fn erased_proof_application() {
    check_project(&[("CompPoly", include_str!("../fixtures/erased_proof_application.lean"))]);
}

/// `suppress_compilation`'s local command elaborator of declarations, a dependency's, elaborates the module's
/// declarations as stock does: a declaration named `A.b` inside namespace `A`, each `def` noncomputable, and the local
/// attributes Lean's `elabDeclaration` gives in force.
#[test]
fn suppress_compilation_elaborates_declarations() {
    check_project(&[("CompPoly", include_str!("../fixtures/suppress_compilation.lean"))]);
}

#[test]
fn direct_declaration_uses_the_callers_command_state() {
    check_project(&[("CompPoly", include_str!("../fixtures/forwarded_declaration.lean"))]);
}

/// A synchronous `addDecl` of a decidability instance applied to its arguments in the wrong order is refused, as
/// stock refuses it, for a concrete instance and for an instance hypothesis over a relation; in order, it is accepted.
/// Lean code's synchronous `addDecl` of `Nat.decLt` with its arguments swapped, at a `Π` type and at `DecidableRel`,
/// throws the kernel's refusal at the call, as stock's does; in order it returns.
#[test]
fn swapped_decidability_probe_throws_at_the_call() {
    check_project(&[("CompPoly", include_str!("../fixtures/decidable_swapped_probe.lean"))]);
}

#[test]
fn swapped_decidability_arguments_are_refused() {
    check_project(&[("CompPoly", include_str!("../fixtures/decidable_swapped_arguments.lean"))]);
}

/// A definition's inline proofs compare free, as a theorem's proof does: the fixture's build adopted as stock's, the
/// same definition with another inline proof in its structural recursion's functional (`_f`) is compatible with it,
/// though the proofs mention other definitions and so give the functional and the definition other heights. The other
/// proof runs the same tactics, so the module's extra module uses stay stock's.
#[test]
fn inline_proofs_compare_free() {
    let source = include_str!("../fixtures/inline_proof_free.lean");
    let project = fixture(&[("CompPoly", source)]);
    let variant = source.replace("by have := (inlineProofDown n).2; omega", "by have := (inlineProofDown n).2; have := Nat.zero_le n; omega");
    assert_ne!(variant, source);
    std::fs::write(project.0.join("CompPoly.lean"), variant).unwrap();
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["compatible"], true, "{row}\n{stderr}");
}

/// The instance check after a `CoeFun` answer compares beta-reduced argument types, as Lean's `checkApp` does.
#[test]
fn instance_check_compares_beta_reduced_argument_types() {
    check_project(&[("CompPoly", include_str!("../fixtures/coe_fun_dependent_outer_mvar.lean"))]);
}

/// `isDefEq` fails with the error inferring a type raises in its proof irrelevance check, as Lean's `isProof` does:
/// under an unfolding predicate that hides `DecidableLT`, `inst 1 2` has no type.
#[test]
fn defeq_fails_with_the_type_inference_error() {
    check_project(&[("CompPoly", include_str!("../fixtures/defeq_infer_error.lean"))]);
}

/// The declaration ranges of the macros `macro_rules`, `macro`, `notation` and `infixl` declare: a `macro_rules`'s and
/// a `macro`'s start at their keyword, past their documentation and modifiers; a notation's cover the whole command.
#[test]
fn macro_declaration_ranges() {
    check_project(&[("CompPoly", include_str!("../fixtures/macro_rules_decl_ranges.lean"))]);
}

/// A mutual block's non-recursive first declaration is added before the cliques after it are, as `addNonRec` adds it.
#[test]
fn mutual_non_recursive_first_declaration_is_visible_to_later_cliques() {
    check_project(&[("CompPoly", include_str!("../fixtures/mutual_nonrec_first.lean"))]);
}

/// `getFunInfo` of a constant whose realizations are enabled, at universe metavariables of the caller's context: its
/// realization context sees them as Lean's does (an argument of type `α : Sort ?u` is no proof).
#[test]
fn fun_info_at_level_metavariables() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_info_level_mvars.lean"))]);
}

/// A syntax command's declarations take the scope's options, not those an earlier `set_option … in` left.
#[test]
fn syntax_command_scope_options() {
    check_project(&[("CompPoly", include_str!("../fixtures/local_notation_scope_options.lean"))]);
}

/// A scoped command keeps free-variable uses in the same info-tree conversion as their binders.
#[test]
fn scoped_variable_use_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/scoped_variable_use.lean"))]);
}

/// A namespaced instance's selection range is its whole `declId`, universe parameters included.
#[test]
fn namespaced_instance_selection_covers_universes() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_universe_selection.lean"))]);
}

#[test]
fn dotted_declarations_use_their_namespace() {
    check_project(&[("CompPoly", include_str!("../fixtures/dotted_declarations.lean"))]);
}

/// Lean code's `addDecl` exports a private declaration as is under `backward.privateInPublic`: a private definition's
/// `simps` lemma is visible to public declarations.
#[test]
fn private_in_public_lean_add_decl() {
    check_project(&[("CompPoly", include_str!("../fixtures/private_in_public_simps.lean"))]);
}

/// A term postpones when its expected type's reducible weak head normal form is a metavariable application.
#[test]
fn postpone_at_reducible_mvar_head() {
    check_project(&[("CompPoly", include_str!("../fixtures/postpone_reducible_mvar_head.lean"))]);
}

/// A metavariable Lean's `elimMVarDeps` declared keeps its `numScopeArgs`, so the engine's constant approximation of
/// an application of it to arguments that differ (`isDefEqMVarSelf`) applies after more abstractions.
#[test]
fn lean_mvar_decl_keeps_scope_args() {
    check_project(&[("CompPoly", include_str!("../fixtures/qq_match_scope_args.lean"))]);
}

/// `Expr.containsFVar` on a term that shares its subterms, directly and as `fun_prop` calls it, agrees with stock's.
#[test]
fn contains_fvar_on_shared_terms() {
    check_project(&[("CompPoly", include_str!("../fixtures/contains_fvar_shared.lean"))]);
}

/// A notation whose right-hand side has a choice node mentioning a variable in each alternative (`{x}`) gets its
/// unexpander: the duplicate-antiquotation check visits a choice's first alternative only.
#[test]
fn notation_unexpander_counts_a_choice_once() {
    check_project(&[("CompPoly", include_str!("../fixtures/notation_unexpander_choice_antiquot.lean"))]);
}

/// `isDefEq`'s offset check looks at the right side only when the left is an offset or a numeral: the instance check
/// of an `Add.add` whose instance waits on the search's own instance problem would throw `isDefEqStuck` there, and
/// type class resolution then report the problem stuck.
#[test]
fn offset_check_leaves_the_right_side_alone() {
    check_project(&[("CompPoly", include_str!("../fixtures/offset_stuck_instance.lean"))]);
}

/// An exposed declaration's body is elaborated in the public scope, where a definition whose body is not exposed does
/// not unfold.
#[test]
fn exposed_body_hides_definitions() {
    check_project(&[("CompPoly", include_str!("../fixtures/exposed_body_hides_definitions.lean"))]);
}

/// A type inferred at transparency `all` is not reused at `default`: the inference cache is keyed by the transparency
/// `withInferTypeConfig` puts in force.
#[test]
fn infer_type_cache_keeps_transparency() {
    check_project(&[("Aeneas", include_str!("../fixtures/infer_type_cache_transparency.lean"))]);
}

/// Unification's quick check compares terms as Lean's `Expr.eqv` does, up to binder names: one `Meta.isDefEq` node.
#[test]
fn defeq_quick_ignores_binder_names() {
    check_project(&[("Aeneas", include_str!("../fixtures/defeq_quick_binder_names.lean"))]);
}

/// A declaration's body context strips its locals' type annotations under the same FVarIds, so instance answers the
/// header found are cached for the body, with the header's binder names.
#[test]
fn synth_cache_spans_cleaned_locals() {
    check_project(&[("Aeneas", include_str!("../fixtures/synth_cache_cleaned_locals.lean"))]);
}

/// Instance retrieval keeps a goal's candidates per reduction settings: a let-bound type a search under simp's
/// `zetaDelta := false` left folded unfolds in a later search under `zetaDelta := true`.
#[test]
fn instance_candidates_follow_zeta_delta() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_candidates_zeta_delta.lean"))]);
}

/// `instantiateMVars` and `instantiateLevelMVars` rebuild a level Lean code made with the C++ `mk_max`, which keeps
/// `max 1 (u+1)`.
#[test]
fn instantiate_level_mvars_keeps_cpp_max() {
    check_project(&[("Aeneas", include_str!("../fixtures/instantiate_level_mvars_cpp_max.lean"))]);
}

/// An `Elab.step` trace prints a missing expected type as `<not-available>`.
#[test]
fn elab_step_trace_prints_missing_expected_type() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_step_trace_no_expected_type.lean"))]);
}

/// `open _root_.A in` opens the root namespace `A`.
#[test]
fn open_root_namespace_in() {
    check_project(&[("CompPoly", include_str!("../fixtures/open_root_namespace.lean"))]);
}

/// A scoped instance named `A.b` outside any namespace is declared in namespace `A`.
#[test]
fn scoped_instance_with_namespaced_name() {
    check_project(&[("CompPoly", include_str!("../fixtures/scoped_instance_namespaced_name.lean"))]);
}

/// A macro's `Macro.trace` messages are traced after its expansion.
#[test]
fn macro_trace_messages_are_traced() {
    check_project(&[("Aeneas", include_str!("../fixtures/macro_trace_messages.lean"))]);
}

/// A constructor's unassigned metavariables become fields (`extraCtorParams`), the constructor's own parameters
/// excepted: a field whose type is such a parameter's metavariable keeps it, and the declaration reports what it could
/// not synthesize.
#[test]
fn extra_ctor_params_except_ctor_params() {
    check_project(&[("CompPoly", include_str!("../fixtures/ctor_param_mvar_field.lean"))]);
}

/// `match`'s `withToClear` keeps a generalized variable the alternative's type may depend on through a metavariable.
#[test]
fn match_keeps_variables_the_type_may_depend_on() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_keeps_generalized_var.lean"))]);
}

/// `deprecated_syntax`'s warning at each elaboration step of a deprecated kind, in terms, tactics and commands: at the
/// syntax the user wrote, else at the macro that produced it.
#[test]
fn deprecated_syntax_warns_at_each_step() {
    check_project(&[("Aeneas", include_str!("../fixtures/deprecated_syntax_steps.lean"))]);
}

/// The native elaborator's info trees name their universe metavariables `_uniq.n`, as Lean's name generator does.
#[test]
fn info_tree_variables_take_uniq_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/info_tree_uniq_names.lean"))]);
}

/// `isExprDefEqAuxImpl`'s `Meta.isDefEq` trace node for each unification, with a metavariable application's
/// assignability.
#[test]
fn is_def_eq_traces() {
    check_project(&[("Aeneas", include_str!("../fixtures/is_def_eq_traces.lean"))]);
}

/// A `let rec`'s parameters are the variables its value uses, for the unused variables linter.
#[test]
fn let_rec_parameter_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_rec_parameter_info.lean"))]);
}

/// Syntax commands (`elab`, `elab_rules`) wrap their bodies in `BodyInfo` like `def`, so `let rec` parameters
/// inside `do` with tactics match stock's `unusedVariables` linter while genuine unused variables still warn.
#[test]
fn elab_let_rec_body_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_let_rec_body_info.lean"))]);
}

/// A delayed let value records the uses of its binders when it is elaborated after the body.
#[test]
fn let_delayed_binder_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_delayed_binder_info.lean"))]);
}

/// An erased variable without a type ascription: `withErasedProj` instantiates its carried binding's type.
#[test]
fn erased_variable_without_ascription() {
    check_project(&[("CompPoly", include_str!("../fixtures/erased_unannotated.lean"))]);
}

/// Lean code's `elabTerm` resolves names in its Core reader's `currNamespace`.
#[test]
fn lean_code_elaborates_in_its_namespace() {
    check_project(&[("Aeneas", include_str!("../fixtures/caller_namespace.lean"))]);
}

/// A term macro's expansion is elaborated under a term node of the macro, and an elaborator that does not take the
/// syntax leaves no node.
#[test]
fn macro_expansion_under_its_term_node() {
    check_project(&[("CompPoly", include_str!("../fixtures/macro_term_info.lean"))]);
}

/// The delaborator's syntax, whose synthetic positions grow beyond 32 bits with a term's depth, elaborates.
#[test]
fn delaborated_syntax_with_large_positions() {
    check_project(&[("Aeneas", include_str!("../fixtures/delab_large_positions.lean"))]);
}

/// The trees the native elaborator hands Lean code (`#check`'s `elabTerm`) show their terms' types under the
/// assignments Lean code's later synthesis makes (the coercions' `Int`).
#[test]
fn handed_tree_types() {
    check_project(&[("CompPoly", include_str!("../fixtures/handed_tree_types.lean"))]);
}

/// `method_specs` on a definition whose type is not a class names that type, as `getMethodSpecsInfo` does.
#[test]
fn method_specs_non_class() {
    check_project(&[("CompPoly", include_str!("../fixtures/method_specs_non_class.lean"))]);
}

/// An example elaborates the section variables in the scope's universe names, a `universe` among them.
#[test]
fn example_section_variables_take_scope_universes() {
    check_project(&[("CompPoly", include_str!("../fixtures/example_section_universe.lean"))]);
}

/// `instantiateMVars` of a metavariable Lean code assigned is the value it assigned, the same object wherever the
/// metavariable occurs; a term's own subterms and the values the unifier assigned stay the objects Lean holds, in
/// `instantiateMVars` and in the body `mkLambdaFVars` closes (grind's pointer-keyed tables rely on it).
#[test]
fn instantiate_mvars_sharing() {
    check_project(&[("CompPoly", include_str!("../fixtures/instantiate_mvars_sharing.lean"))]);
}

/// The fast import parser and the state parser agree on names, flags and diagnostic positions.
#[test]
fn parse_imports() {
    check_project(&[("CompPoly", include_str!("../fixtures/parse_imports.lean"))]);
}

#[test]
fn unassigned_metavariables_follow_the_callers_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/unassigned_metavariables.lean"))]);
}

/// `inferType` of a free variable outside the local context throws: a variable that escaped its `withLetDecl` has no type.
#[test]
fn infer_fvar_scope() {
    check_project(&[("Aeneas", include_str!("../fixtures/infer_fvar_scope.lean"))]);
}

/// `pp.macroStack` adds the macro stack an error was thrown under to its message.
#[test]
fn macro_stack() {
    check_project(&[("CompPoly", include_str!("../fixtures/macro_stack.lean"))]);
}

/// A syntax-extending command traces the commands it expands to and their definitions' bodies.
#[test]
fn syntax_command_traces() {
    check_project(&[("Aeneas", include_str!("../fixtures/syntax_command_traces.lean"))]);
}

/// An instance found through a local instance whose type leaves a universe open fixes that universe (`check` in
/// `applyAbstractResult?`), also when the answer comes from another declaration's search.
#[test]
fn xcache_hit_fixes_local_instance_levels() {
    check_project(&[("CompPoly", include_str!("../fixtures/xcache_hit_level_check.lean"))]);
}

/// A `let rec` whose body elaboration postponed records its value as a metavariable delayed-assigned over the
/// parameters; the unused variables linter instantiates it through the info trees' metavariable context, so the
/// variables the body uses are used, as in stock. Its inferred type mentions no `let` of the enclosing body.
#[test]
fn postponed_let_rec_bodies_use_their_variables() {
    let project = check_project(&[("AeneasMeta", include_str!("../fixtures/let_rec_postponed_uses.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/AeneasMeta.messages")).unwrap_or_default();
    assert!(!messages.contains("is not explicitly referenced"), "{messages}");
}

/// A Lean command elaborator of a module the build compiled elaborates a parser declaration it made
/// (`elabCommand` of an `@[term_parser]` definition), as StrataDDM's `declare_tagged_region` does.
#[test]
fn lean_command_elaborates_parser_declaration() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/tagged_region_a.lean")),
        ("CompPoly", include_str!("../fixtures/tagged_region_root.lean")),
    ]);
}

/// Unifying a `let`-bound structure through a projection chain must reuse `defeq_local` across
/// rolled-back speculative checkpoints instead of re-evaluating the chain exponentially.
#[test]
fn let_subalgebra_tc_stays_within_stock_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_subalgebra_tc_budget.lean"))]);
}

/// `cmd₁ in cmd₂` and `mutual` preambles run their inner commands with nested deriving handlers so
/// instances derived in `cmd₁` (e.g. `deriving instance Repr for ModuleDoc in inductive … deriving Repr`)
/// are visible to `cmd₂` and its deriving handlers.
#[test]
fn deriving_instance_in_command_visible_to_body_deriving() {
    check_project(&[("CompPoly", include_str!("../fixtures/deriving_in_cmd.lean"))]);
}

/// Rolling back speculative environment checkpoints (`mk_instance_name`, `with_discarded_environment`) must also
/// roll back `marked_meta` so re-declaring an auto-param `_auto_N` on the real declaration still emits its
/// `meta` record.
#[test]
fn section_auto_param_anon_instance_keeps_meta_record() {
    check_project(&[("CompPoly", include_str!("../fixtures/section_auto_param_anon_instance.lean"))]);
}

/// `Nat` options beyond a machine word (`synthInstance.maxSize`, `maxHeartbeats`, `maxRecDepth`) are limits nothing
/// reaches, as Lean's unbounded `Nat`s are.
#[test]
fn nat_options_beyond_u64() {
    check_project(&[("CompPoly", include_str!("../fixtures/nat_options_beyond_u64.lean"))]);
}

/// `sparseCasesOnCacheExt` keys on `isModule && !isExporting` rather than `isPrivateName`, so private
/// declarations in non-`module` files share their `_sparseCasesOn` and matcher, while `module` files isolate
/// non-exporting and exporting sparse `casesOn` combinators.
#[test]
fn private_sparse_cases_on_cache_privacy() {
    check_project(&[("CompPoly", include_str!("../fixtures/private_sparse_cases_on_reuse.lean"))]);
    check_project(&[("CompPoly", include_str!("../fixtures/private_sparse_cases_on_module.lean"))]);
}

/// `ident.` and `(term).` (`Term.completion`, `Term.pipeCompletion`): the missing field's error, as stock reports it.
#[test]
fn dangling_dot_completion() {
    check_project(&[("CompPoly", include_str!("../fixtures/dangling_dot_completion.lean"))]);
}

/// `warn.classDefReducibility` is reported at the declaration's whole command, doc comment and modifiers included, or
/// at the `mutual` block, as `elabMutualDef` logs it.
#[test]
fn class_def_warning_at_command() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/class_def_warning_ref.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    let starts: Vec<&str> = messages.lines().filter(|l| l.contains("of class type is semireducible"))
        .filter_map(|l| l.split('-').next()).collect();
    assert_eq!(starts, ["4:0", "8:0", "11:0", "11:0"], "{messages}");
}

/// The parameters a mutual `partial def`'s `let rec` uses only in its `do` block are used: no unused-variable warning,
/// as stock gives none (StrataDDM.Format's `formatArguments`).
#[test]
fn let_rec_do_block_uses_parameters() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/let_rec_do_uses.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap_or_default();
    assert!(!messages.contains("is not explicitly referenced"), "{messages}");
}

/// A mutual block declared under the kernel's copies of names another module also declares (`Tree`) refers to its
/// members by their display names: its `_unsafe_rec` clique builds and kernel-checks.
#[test]
fn a_mutual_block_under_copied_names_refers_to_its_members_by_their_copies() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_structural_unsafe_rec.lean"))]);
}

#[test]
fn hygienic_structure_helpers_are_named_before_the_macro_scopes() {
    check_project(&[("Aeneas", include_str!("../fixtures/hygienic_structure_names.lean"))]);
}

/// A term elaborator that declines after elaborating a subterm takes the subterm's pending instance problem and logged
/// error with it.
#[test]
fn declining_term_elaborator_restores_pending_work() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/term_elab_decline_producer.lean")),
        ("CompPoly", include_str!("../fixtures/term_elab_decline_consumer.lean")),
    ]);
}

/// The syntax the `have`, `let` and `suffices` tactics elaborate has the positions of the quotations that make it: an
/// error about a placeholder left in a `have`'s value is reported at the tactic.
#[test]
fn refine_lift_syntax_has_its_reference_positions() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_refine_lift_positions.lean"))]);
}

/// A `·` function's expansion rebuilds the nodes it passes through as synthetic: a deprecated syntax inside one is
/// reported at the macro.
#[test]
fn cdot_expansion_nodes_are_synthetic() {
    check_project(&[("CompPoly", include_str!("../fixtures/cdot_deprecated_syntax.lean"))]);
}

/// A `Simp.mainCore` run on the state an earlier one returned finds what that one simplified in its cache.
#[test]
fn simp_state_carries_its_cache() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_state_cache.lean"))]);
}

/// `instantiateMVars` visits a shared subterm once at whatever binder depths it occurs.
#[test]
fn instantiate_visits_shared_subterms_once() {
    check_project(&[("CompPoly", include_str!("../fixtures/instantiate_shared_subterms.lean"))]);
}

/// The engine's `maxRecDepth` error reaches Lean code as Lean's runtime exception: a plain `catch` lets it through.
#[test]
fn engine_rec_depth_is_a_runtime_exception() {
    check_project(&[("CompPoly", include_str!("../fixtures/runtime_limit_exceptions.lean"))]);
}

/// `constructorApp'?`'s `catch` of a failed `whnf` lets a runtime exception through to the caller.
#[test]
fn constructor_app_lets_runtime_exceptions_through() {
    check_project(&[("CompPoly", include_str!("../fixtures/constructor_app_runtime.lean"))]);
}

/// Hygienic names are stock's exactly: derived instances' names (`mkInstName` elaborates their binders and type),
/// an inductive type's constructions and default header, compilation in the declaration's quotation context (and
/// under `Elab.async` in its task), an anonymous instance's name taking no scopes, `c₁ in c₂` as its expansion,
/// `DecidableEq`'s field names, a `syntax` command's parser definition and section variables, rules commands'
/// definitions in their own quotation contexts, an unnamed initializer, and the injectivity proof of a structure whose
/// field depends on two earlier fields. The fixture prints its macro-scoped constants; stock's `lean` prints this line.
#[test]
fn hygienic_names_take_stocks_scopes() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/macro_scope_parity.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    let stock = "hygienic: #[Shape.sides._@.Aeneas.3548809076._hygCtx._hyg.9, \
        Shape.sides.match_1._@.Aeneas.3548809076._hygCtx._hyg.9, \
        _private.Aeneas.0.initFn._@.Aeneas.1612109336._hygCtx._hyg.47, \
        _private.Aeneas.0.initFn._@.Aeneas.2067713595._hygCtx._hyg.29, \
        _private.Aeneas.0.initFn._@.Aeneas.2067713595._hygCtx._hyg.5, inst._@.Aeneas.1612109336._hygCtx._hyg.52, \
        inst._@.Aeneas.2856133654._hygCtx._hyg.16, inst._@.Aeneas.3280892102._hygCtx._hyg.24, \
        inst._@.Aeneas.3548809076._hygCtx._hyg.25, inst._@.Aeneas.3683263797._hygCtx._hyg.47, \
        inst._@.Aeneas.968124086._hygCtx._hyg.21, instImpl._@.Aeneas.1612109336._hygCtx._hyg.52, \
        instImpl._@.Aeneas.2856133654._hygCtx._hyg.16, instImpl._@.Aeneas.3280892102._hygCtx._hyg.24, \
        instImpl._@.Aeneas.3548809076._hygCtx._hyg.25, instImpl._@.Aeneas.3683263797._hygCtx._hyg.47, \
        instImpl._@.Aeneas.968124086._hygCtx._hyg.21]";
    assert!(messages.contains(stock), "{messages}");
}

/// The parts of a public declaration stock elaborates with exporting on (headers, constructor and field types,
/// default values, axioms, opaques, theorem statements, class parameters, instance types) see a definition whose body
/// is not exposed as an axiom.
#[test]
fn exporting_scopes_hide_definitions() {
    check_project(&[("CompPoly", include_str!("../fixtures/exporting_scopes_hide_definitions.lean"))]);
}

/// Native term elaboration that Lean code calls with exporting on sees a definition whose body is not exposed as an
/// axiom, as stock does, also outside any declaration's header.
#[test]
fn exporting_lean_callback_hides_definitions() {
    check_project(&[("CompPoly", include_str!("../fixtures/exporting_lean_callback.lean"))]);
}

/// Consecutive `let` and `have` declarations, which elaborate as one chain, elaborate as stock's: plain ones, with
/// binders, anonymous, dependent, under a lambda, in a proof and an instance, and where a chain stops and resumes.
#[test]
fn let_have_chains() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_have_chains.lean"))]);
}

/// Errors and postponement in `let` and `have` chains a macro makes, which elaborate as one chain: the module fails with
/// stock's messages, an error inside a value or a type and one outside its elaboration, which makes the rest of its
/// chain `sorry`, each at its macro's call.
#[test]
fn let_have_chain_errors() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/let_have_chain_errors.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap();
    assert_eq!(messages, include_str!("../fixtures/let_have_chain_errors.messages"));
}

/// Recursive definitions Lean code adds (a command elaborator's `addPreDefinitions` on a pre-definition it builds, as
/// derive handlers do) have stock's equation lemmas: a structural one's one per constructor, which `simp` rewrites
/// with, and a well-founded one's unfolding.
#[test]
fn lean_code_recursive_definition_equations() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/lean_code_recursive_eqns.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/lean_code_recursive_eqns.messages"));
}

/// A computed field of a nested inductive whose value folds the field over an `Array` of the inductive (Metalean's
/// `FExpr.data`) is defined as stock defines it.
#[test]
fn computed_field_folds_over_a_nested_array() {
    check_project(&[("CompPoly", include_str!("../fixtures/computed_field_nested_array.lean"))]);
}

/// Replaying the engine journal during a read of an earlier environment keeps uncommitted auxiliary registrations
/// (matcher, sparse casesOn, reducibility) made after the journal base.
#[test]
fn read_select_preserves_uncommitted_aux_registrations() {
    check_project(&[("Aeneas", include_str!("../fixtures/read_select_splitter.lean"))]);
}

/// Re-selecting a layer that modifies reducibility after a read of an earlier environment hid it rebuilds the
/// instance cache from the outer answers instead of discarding them.
#[test]
fn read_select_rebuilds_synth_cache_from_outer() {
    check_project(&[("Aeneas", include_str!("../fixtures/read_select_synth_cache.lean"))]);
}

#[test]
fn nested_projections_reduce_before_assigning_the_structure() {
    check_project(&[("Aeneas", include_str!("../fixtures/projection_dependent_width.lean"))]);
}

#[test]
fn application_mismatches_keep_local_and_private_bindings() {
    check_project(&[("Aeneas", include_str!("../fixtures/builder_mismatch.lean"))]);
}

#[test]
fn forwarded_tactic_info_survives_the_next_declaration() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/forwarded_tactic_info.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert!(messages.contains("Variable name `unused` is not explicitly referenced"), "{messages}");
    assert_eq!(messages.matches("is not explicitly referenced").count(), 1, "{messages}");
}

#[test]
fn outer_tactic_info_resumes_after_nested_commands() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/resumed_tactic_info.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap_or_default();
    assert!(!messages.contains("is not explicitly referenced"), "{messages}");
}

/// Lean starts each liftTermElabM with its own Core budget, including native Meta calls.
#[test]
fn lifted_term_uses_its_own_heartbeat_origin() {
    check_project(&[("Aeneas", include_str!("../fixtures/lift_term_budget.lean"))]);
}

#[test]
fn class_test_respects_reducibility_and_draws_the_telescope_names() {
    check_project(&[("Aeneas", include_str!("../fixtures/class_telescope.lean"))]);
}

#[test]
fn variable_binders_use_scoped_instances() {
    check_project(&[("Aeneas", include_str!("../fixtures/variable_scoped_instance.lean"))]);
}

#[test]
fn syntax_match_splices_keep_generated_references() {
    check_project(&[("Aeneas", include_str!("../fixtures/quotation_splice_references.lean"))]);
}

#[test]
fn kernel_check_closes_over_the_current_declaration_of_a_dependency() {
    check_project(&[("Aeneas", include_str!("../fixtures/kernel_check_local_alias.lean"))]);
}

#[test]
fn instantiated_local_contexts_keep_their_own_types_and_let_values() {
    check_project(&[("CompPoly", include_str!("../fixtures/instantiated_local_contexts.lean"))]);
}

#[test]
fn metavariable_types_and_assignments_use_the_callers_local_declarations() {
    check_project(&[("CompPoly", include_str!("../fixtures/indirect_local_contexts.lean"))]);
}

#[test]
fn unresolvable_delayed_pending_compression_applies_pass1_and_pass2() {
    check_project(&[("CompPoly", include_str!("../fixtures/unresolvable_delayed_compression.lean"))]);
}

/// Lean linters read the terms of a declaration's info trees uninstantiated, as Lean records them: the index variable
/// linter flags no variable that unification put in place after the term was recorded, as stock flags none.
#[test]
fn info_tree_terms_keep_their_metavariables() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/info_terms_uninstantiated.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap_or_default();
    assert!(!messages.contains("Forbidden variable"), "{messages}");
}

/// Metaprograms can see the value and original header before an asynchronous
/// proof completes. Synchronous bodies also record their auxiliary locals.
#[test]
fn declaration_values_use_source_headers_and_proof_local_contexts() {
    check_project(&[("CompPoly", include_str!("../fixtures/declaration_values.lean"))]);
}

/// Forwarded commands (`elabCommand` inside `withNewMCtxDepth`, such as `ToJson`/`FromJson` deriving)
/// must preserve the caller's metavariable context depth across `reset_settings`.
#[test]
fn nested_command_preserves_mctx_depth() {
    check_project(&[("Aeneas", include_str!("../fixtures/nested_command_mctx_depth.lean"))]);
}

#[test]
fn tactic_diagnostics_keep_enclosing_term_and_command_macros() {
    check_project(&[("Aeneas", include_str!("../fixtures/term_macro_diagnostics.lean"))]);
}

#[test]
fn commands_and_proof_tasks_capture_their_own_output() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/isolated_output.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert_eq!(messages, concat!(
        "20:21-20:32: info: logged\n20:0: info: first second\n\n",
        " second\n23:21-23:32: info: logged\n23:0: info: first\n",
    ));
}

#[test]
fn custom_eqns_extension_and_reused_eqns_attribute_name_are_generic() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/custom_eqns_ext_def.lean")),
        ("CompPoly.Bivariate.Kronecker", include_str!("../fixtures/custom_eqns_ext_producer.lean")),
        ("CompPoly", include_str!("../fixtures/custom_eqns_ext_consumer.lean")),
    ]);
}

/// Deprecated declarations preserve deprecation-warning suppression across deferred attributes (`@[simp]`)
/// and nested commands preserve outer declaration compile work (`SavedCommandWork`).
#[test]
fn deprecated_decl_attrs_and_nested_commands() {
    check_project(&[("Aeneas", include_str!("../fixtures/deprecated_simp_and_nested_cmd.lean"))]);
}

/// Forwarded `syntax` commands register parser entries once and Verso doc comments elaborate in
/// the pre-`addDecl` section-variable local context.
#[test]
fn forwarded_syntax_and_verso_section_var_docs() {
    check_project(&[("Aeneas", include_str!("../fixtures/forwarded_syntax_and_verso_doc.lean"))]);
}

/// Direct `maxRecDepth` reporting in `decide`, pointer-identity preservation in `instantiateMVars`,
/// mutual-clique smart unfolding, and caller message scope in `mkAuxTheorem`.
#[test]
fn decide_rec_depth_and_meta_boundary_fixes() {
    check_project(&[("Aeneas", include_str!("../fixtures/decide_rec_depth_and_meta_fixes.lean"))]);
}

/// Without `Elab.async`, the linters of a command whose theorem is elaborated under `set_option Elab.async true in`
/// run in place (`runLintersAsync`), also `#guard_msgs`'s and in trees frozen early: they see the proof's info trees
/// as the hole `elabAsync` leaves, and their messages come before the proof's, as stock's.
#[test]
fn in_place_linters_see_async_proofs_as_holes() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/async_option_linters.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/async_option_linters.messages"));
}

/// `set_option trace.Elab.do true` (and `trace.Elab.do.step`, `trace.Elab.do.match`) emits the same traces as stock.
#[test]
fn do_elaborator_traces_match_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/do_trace.lean"))]);
}

/// List and array literals of 64+ elements-and-separators expand to `listTreeLit` (`%[ ... ]`) and elaborate to
/// Lean 4.37's balanced `let x : List α := ...` tree, matching stock on definitions and `.eq_1` equation lemmas.
#[test]
fn list_tree_lit_matches_stock_let_tree() {
    check_project(&[("CompPoly", include_str!("../fixtures/list_tree_lit.lean"))]);
}

/// The type, constructor and recursor are published before compilation. A synchronous
/// compiler exception stops the remaining constructions. An async task reports its
/// exception independently of the elaborator building the projections.
#[test]
fn compiler_failure_stops_synchronous_inductive_constructions() {
    let mut source = String::from("import Lean.Elab.BuiltinCommand\nopen Lean Elab Command\n");
    let fields = (0..129).map(|i| format!("  field{i} : UInt64\n")).collect::<String>();
    for (name, asynchronous) in [("SyncFields", false), ("AsyncFields", true)] {
        source.push_str(&format!(r#"
set_option Elab.async {asynchronous}
/-- error: constructor '{name}.mk' has too many scalar fields -/
#guard_msgs in
structure {name} where
{fields}
run_cmd do
  let env ← getEnv
  let n := `{name}
  for decl in #[n, n ++ `mk, n ++ `rec] do
    unless env.contains decl do throwError "missing {{decl}}"
  for suffix in #[`casesOn, `ctorIdx, `mk.inj, `field0, `field128] do
    unless env.contains (n ++ suffix) == {asynchronous} do
      throwError "unexpected visibility of {{n ++ suffix}}"
"#));
    }
    check_project(&[("CompPoly", &source)]);
}

/// A definition whose compiler raises is in the environment. Its after-compilation
/// work, including publication of its source range, has not run.
#[test]
fn compiler_failure_keeps_the_definition_without_its_range() {
    check_project(&[("CompPoly", r#"import Lean.Elab.BuiltinCommand
open Lean Elab Command
set_option Elab.async false
noncomputable def unavailable (n : Nat) : Nat := n
/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'unavailable', which is 'noncomputable'
-/
#guard_msgs in
def failedCode (n : Nat) : Nat := unavailable n
run_cmd do
  unless (← getEnv).contains `failedCode do throwError "definition missing"
  unless (← findDeclarationRangesCore? `unavailable).isSome do throwError "missing source range"
  unless (← findDeclarationRangesCore? `failedCode).isNone do throwError "unexpected source range"
"#)]);
}

/// `addDecl` registers prefixes and protected constructors before compiling. The
/// records are immediately visible in a nested command and belong to its environment.
#[test]
fn compiler_failure_publishes_records_in_the_declaring_environment() {
    let args = "UInt64 → ".repeat(129);
    let source = format!(r#"import Lean.Elab.BuiltinCommand
open Lean Elab Command
set_option Elab.async false
set_option hygiene false

inductive Published where | protected mk : {args}Published
run_cmd do
  let env ← getEnv
  unless env.isNamespace `Published && isProtected env `Published.mk do
    throwError "missing top-level records"

run_cmd do
  withoutModifyingEnv do
    elabCommand (← `(command| inductive LocalOnly where | protected mk : {args}LocalOnly))
    let env ← getEnv
    unless env.isNamespace `LocalOnly && isProtected env `LocalOnly.mk do
      throwError "missing nested records"
  let env ← getEnv
  if env.isNamespace `LocalOnly || isProtected env `LocalOnly.mk then
    throwError "records escaped withoutModifyingEnv"

run_cmd do
  let env ← getEnv
  if env.isNamespace `LocalOnly || isProtected env `LocalOnly.mk then
    throwError "records escaped into the next command"
  logInfo "checked both environments"
"#);
    let project = fixture_failing(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    run_build(&project, &out, "CompPoly", &[]);
    let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    assert_eq!(messages.matches("error:").count(), 2, "{messages}");
    for name in ["Published", "LocalOnly"] {
        assert!(messages.contains(&format!("constructor '{name}.mk' has too many scalar fields")), "{messages}");
    }
    assert!(messages.contains("checked both environments"), "{messages}");
}

/// The frontend reports the completed tree after the command's own messages and
/// isolated output. An asynchronous linter contributes a tree and a later snapshot.
#[test]
fn frontend_info_report_preserves_linter_locals_and_message_order() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/frontend_info_report.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    let mut reports = messages.split("command message").skip(1);
    let asynchronous = reports.next().unwrap();
    let synchronous = reports.next().unwrap();
    assert!(reports.next().is_none(), "{messages}");
    let ordered = |mut text: &str, parts: &[&str]| {
        for part in parts {
            text = text.split_once(part).unwrap_or_else(|| panic!("missing {part} in {text}")).1;
        }
    };
    ordered(asynchronous, &["captured output", "[Elab.info]", "[Term] localIndex.succ : Nat", "linter message"]);
    ordered(synchronous, &["linter message", "captured output", "[Elab.info]"]);
    assert!(!synchronous.contains("localIndex"), "{messages}");
}
/// Reusing reductions inside UTF-8 decoding and encoding keeps both decisions within the default recursion depth.
#[test]
fn decide_utf8_length_and_prefix() {
    check_project(&[("CompPoly", include_str!("../fixtures/decide_utf8.lean"))]);
}

/// Projection targets and smart unfolding steps share completed reductions at the caller's transparency.
#[test]
fn whnf_caches_projection_targets_and_smart_unfolding_steps() {
    check_project(&[("CompPoly", include_str!("../fixtures/whnf_projection_cache.lean"))]);
}

#[test]
fn deep_inference_shares_arguments_and_respects_the_cache_setting() {
    check_project(&[("CompPoly", include_str!("../fixtures/deep_infer_sharing.lean"))]);
}

#[test]
fn budgeted_equality_visits_children_before_binder_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/budgeted_equality.lean"))]);
}
/// `elabAppArgs` enables `resultIsOutParamSupport` only when `Lean.Internal.coeM` is in scope, matching
/// stock Lean's expected-type propagation of `@&` (`borrowed`) metadata in prelude modules.
#[test]
fn result_out_param_support_requires_coe_m() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/out_param_coe_m_prelude.lean")),
        ("CompPoly", include_str!("../fixtures/out_param_coe_m_check.lean")),
    ]);
}

/// Native `let_expr`-based simprocs (`reduceIte`, `reduceDIte`, `reduceCtorEq`, `USize.reduceToNat`,
/// `Nat.reducePow`, etc.) clean up annotations (`MData`), while `isAppOfArity` simprocs preserve outer `MData`.
#[test]
fn native_simprocs_match_mdata_like_stock() {
    check_project(&[("Aeneas", include_str!("../fixtures/simproc_mdata.lean"))]);
}

/// Parser and macro output can be leaves. Missing elaborators and elaborators that
/// decline also have distinct diagnostics. In all cases the next command still runs.
#[test]
fn command_recovery_matches_lean_for_leaves_and_unhandled_nodes() {
    let project = fixture_failing(&[("CompPoly", include_str!("../fixtures/command_recovery.lean"))]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let errors: Vec<_> = messages.lines().filter_map(|s| s.split_once(": error: ").map(|(_, msg)| msg)).collect();
    assert_eq!(errors, [
        "elaboration function for `unhandledCommand` has not been implemented",
        "unexpected command",
        "unexpected command",
        "unexpected command",
        "unexpected syntax",
        "elaboration function for `declinedMacro` has not been implemented",
    ], "{messages}");
    assert!(messages.contains("unexpected syntax\n  declined\n"), "{messages}");
    assert_eq!(messages.matches("elaborator tried").count(), 1, "{messages}");
    assert_eq!(messages.matches("macro tried").count(), 1, "{messages}");
    assert!(messages.contains(": info: List.{u}"), "{messages}");
}

/// Lazily compiled imported `Lean.ParserDescr` parsers match stock Lean when forced via
/// `runParserCategory`, `collectTokens`, and `collectKinds`.
#[test]
fn lazy_imported_parsers_match_stock_when_forced() {
    check_project(&[("Aeneas", include_str!("../fixtures/lazy_imported_parser.lean"))]);
}

/// A bare delayed metavariable survives `instantiateMVars` unchanged while Pass 1 still compresses its
/// pending assignment back into `MetavarContext.eAssignment`.
#[test]
fn bare_delayed_pending_compression_normalizes_in_pass1() {
    check_project(&[("CompPoly", include_str!("../fixtures/bare_delayed_pending_compression.lean"))]);
}

/// A shared `parser-ft-*.bin` snapshot cache populated by a permissive import closure must still
/// refuse hits when a second target in the same workspace lacks a required helper constant
/// visibility (`all_dep_consts_visible`) or a required syntax category (`all_cats_present`),
/// falling back to Lean's decoder and failing just like stock Lean.
#[test]
fn parser_ft_disk_cache_refuses_invisible_helper_and_missing_category() {
    use std::fs;
    let fixture = Project::temporary("parser_ft_refused");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let dep_lakefile = "name = \"dep\"\ndefaultTargets = [\"Dep\", \"DepCat\", \"DepCatParser\"]\n\
        [[lean_lib]]\nname = \"Dep\"\n\
        [[lean_lib]]\nname = \"DepCat\"\n\
        [[lean_lib]]\nname = \"DepCatParser\"\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"AppAll\"]\n\
        [[require]]\nname = \"dep\"\npath = \"packages/dep\"\n\
        [[lean_lib]]\nname = \"AppAll\"\n\
        [[lean_lib]]\nname = \"AppPub\"\n\
        [[lean_lib]]\nname = \"AppWithCat\"\n\
        [[lean_lib]]\nname = \"AppNoCat\"\n";

    let dep_src = r#"module
public import Lean.Parser.Types
public import Lean.Parser.Extension
meta import Lean.Elab.Command

meta def depPrivHelper : Lean.ParserDescr := .symbol "priv_kw_refused_test"

public meta def pubParser : Lean.ParserDescr :=
  .parser (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr .anonymous "_private") "Dep") 0) "depPrivHelper")

run_cmd Lean.Elab.Command.liftCoreM <| do
  let st := Lean.Parser.parserExtension.getState (← Lean.getEnv)
  let (leading, p) ← Lean.ofExcept <| ← (Lean.Parser.mkParserOfConstant st.categories `pubParser).run { env := ← Lean.getEnv, opts := {} } |>.toBaseIO
  Lean.Parser.parserExtension.add (.parser `term `pubParser leading p 1024) .global
"#;
    let dep_cat_src = r#"module
public section
declare_syntax_cat myRefusedCat
end
"#;
    let dep_cat_parser_src = r#"module
public import Lean.Parser.Types
meta import DepCat

public meta def pubCatParser : Lean.ParserDescr := .cat `myRefusedCat 0
attribute [term_parser] pubCatParser
"#;
    let app_all_seed = "module\nimport all Dep\ndef seedAll : Nat := 0\n";
    let app_all_src = "module\nimport all Dep\nmeta import Lean.Elab.Command\nrun_cmd do Lean.logInfo m!\"hasTerm={(Lean.Parser.parserExtension.getState (← Lean.getEnv)).categories.contains `term}\"\ndef okAll : Nat := 1\n";
    let app_pub_src = "module\npublic import Dep\nmeta import Lean.Elab.Command\nrun_cmd do Lean.logInfo m!\"hasTerm={(Lean.Parser.parserExtension.getState (← Lean.getEnv)).categories.contains `term}\"\ndef failPub : Nat := 1\n";
    let app_with_cat_seed = "module\nmeta import DepCat\npublic import DepCatParser\ndef seedCat : Nat := 0\n";
    let app_with_cat_src = "module\nmeta import DepCat\npublic import DepCatParser\nmeta import Lean.Elab.Command\nrun_cmd do Lean.logInfo m!\"hasTerm={(Lean.Parser.parserExtension.getState (← Lean.getEnv)).categories.contains `term}\"\ndef okCat : Nat := 1\n";
    let app_no_cat_src = "module\npublic import DepCatParser\nmeta import Lean.Elab.Command\nrun_cmd do Lean.logInfo m!\"hasTerm={(Lean.Parser.parserExtension.getState (← Lean.getEnv)).categories.contains `term}\"\ndef failCat : Nat := 1\n";

    let list_ft_files = |snaps: &std::path::Path| -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = fs::read_dir(snaps)
            .into_iter()
            .flatten()
            .flatten()
            .flat_map(|snap| fs::read_dir(snap.path()).into_iter().flatten().flatten())
            .filter(|e| {
                let n = e.file_name();
                let s = n.to_string_lossy();
                s.starts_with("parser-ft-") && s.ends_with(".bin")
            })
            .map(|e| e.path())
            .collect();
        out.sort();
        out
    };

    for (name, bin) in [("stock", elan.join("toolchains").join(toolchain).join("bin/lake")), ("leap", leap)] {
        let workspace = root.join(name);
        fs::create_dir_all(workspace.join("packages/dep")).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep/lakefile.toml", dep_lakefile),
            ("packages/dep/Dep.lean", dep_src),
            ("packages/dep/DepCat.lean", dep_cat_src),
            ("packages/dep/DepCatParser.lean", dep_cat_parser_src),
            ("AppAll.lean", if name == "leap" { app_all_seed } else { app_all_src }),
            ("AppPub.lean", app_pub_src),
            ("AppWithCat.lean", if name == "leap" { app_with_cat_seed } else { app_with_cat_src }),
            ("AppNoCat.lean", app_no_cat_src),
        ] {
            fs::write(workspace.join(path), source).unwrap();
        }
        let run = |target: &str, log_startup: bool| {
            let mut command = Command::new(&bin);
            if name == "leap" {
                command.env("HOME", &leap_home).env("ELAN_HOME", &elan);
                if log_startup {
                    command.env("LEAP_LOG_STARTUP", "1");
                }
            }
            command
                .current_dir(&workspace)
                .args(["build", target])
                .env("LAKE_NO_CACHE", "1")
                .env("LEAP_BUILD_LANES", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE");
            run_fixture_command(&mut command)
        };
        let log_of = |out: &std::process::Output| {
            format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
        };

        // 1. Sub-scenario A: invisible private helper (`all_dep_consts_visible`) over shared `{Dep}` snapshot.
        let out = run("AppAll", false);
        assert!(out.status.success(), "{name} AppAll (seed/first) must succeed:\n{}", log_of(&out));
        if name == "leap" {
            // Re-elaborate AppAll over the cached `{Dep}` dependency snapshot so `parser-ft-*.bin`
            // is populated for `pubParser` with `required_consts = [_private.Dep.0.depPrivHelper]`.
            fs::write(workspace.join("AppAll.lean"), app_all_src).unwrap();
            let out2 = run("AppAll", false);
            let log2 = log_of(&out2);
            assert!(out2.status.success(), "leap AppAll (cached dep set) must succeed:\n{log2}");
            assert!(
                log2.contains("Dependencies cached (1 module).") && !log2.contains("Building dependency set"),
                "expected AppAll second build to reuse cached Dep snapshot:\n{log2}",
            );
        }
        let ft_after_dep = if name == "leap" {
            let files = list_ft_files(&leap_home.join(".cache/leap/snapshots"));
            assert!(!files.is_empty(), "expected parser-ft-*.bin after cached AppAll build");
            files
        } else {
            Vec::new()
        };

        let pub_out = run("AppPub", true);
        let pub_msg = log_of(&pub_out);
        assert!(!pub_out.status.success(), "{name} AppPub must fail when depPrivHelper is not visible:\n{pub_msg}");
        if name == "leap" {
            assert!(
                pub_msg.contains("Dependencies cached (1 module).") && !pub_msg.contains("Building dependency set"),
                "expected AppPub to run over the same cached Dep snapshot:\n{pub_msg}",
            );
            assert_eq!(
                list_ft_files(&leap_home.join(".cache/leap/snapshots")),
                ft_after_dep,
                "AppPub must share the existing parser-ft-*.bin file rather than creating another",
            );
            let worker_log = fs::read_to_string(workspace.join(".lake/leap/build.log")).unwrap_or_default();
            assert!(
                worker_log.contains("refused_cat=0, refused_const=1"),
                "expected AppPub to attempt and refuse a disk-cache hit on depPrivHelper (not miss):\n{worker_log}",
            );
        }
        assert!(pub_msg.contains("depPrivHelper"), "{name} AppPub error should mention depPrivHelper:\n{pub_msg}");

        // 2. Sub-scenario B: missing category (`all_cats_present`) over shared `{DepCat, DepCatParser}` snapshot.
        let out = run("AppWithCat", false);
        assert!(out.status.success(), "{name} AppWithCat (seed/first) must succeed:\n{}", log_of(&out));
        if name == "leap" {
            fs::write(workspace.join("AppWithCat.lean"), app_with_cat_src).unwrap();
            let out2 = run("AppWithCat", false);
            let log2 = log_of(&out2);
            assert!(out2.status.success(), "leap AppWithCat (cached dep set) must succeed:\n{log2}");
            assert!(
                log2.contains("Dependencies cached (") && !log2.contains("Building dependency set"),
                "expected AppWithCat second build to reuse cached DepCat+DepCatParser snapshot:\n{log2}",
            );
        }
        let ft_after_cat = if name == "leap" {
            let files = list_ft_files(&leap_home.join(".cache/leap/snapshots"));
            assert!(
                files.len() > ft_after_dep.len(),
                "expected parser-ft-*.bin in the DepCat+DepCatParser snapshot after cached AppWithCat build: {files:?}",
            );
            files
        } else {
            Vec::new()
        };

        let cat_out = run("AppNoCat", true);
        let cat_msg = log_of(&cat_out);
        assert!(!cat_out.status.success(), "{name} AppNoCat must fail when myRefusedCat is absent:\n{cat_msg}");
        if name == "leap" {
            assert!(
                cat_msg.contains("Dependencies cached (") && !cat_msg.contains("Building dependency set"),
                "expected AppNoCat to run over the same cached DepCat+DepCatParser snapshot:\n{cat_msg}",
            );
            assert_eq!(
                list_ft_files(&leap_home.join(".cache/leap/snapshots")),
                ft_after_cat,
                "AppNoCat must share the existing parser-ft-*.bin file rather than creating another",
            );
            let worker_log = fs::read_to_string(workspace.join(".lake/leap/build.log")).unwrap_or_default();
            assert!(
                worker_log.contains("refused_cat=1, refused_const=0"),
                "expected AppNoCat to attempt and refuse a disk-cache hit on myRefusedCat (not miss):\n{worker_log}",
            );
        }
        assert!(cat_msg.contains("myRefusedCat"), "{name} AppNoCat error should mention myRefusedCat:\n{cat_msg}");
    }
}

#[test]
fn inference_shares_deep_arguments_and_respects_disabled_caching() {
    check_project(&[("CompPoly", include_str!("../fixtures/deep_infer_sharing.lean"))]);
}

#[test]
fn inference_and_checking_report_the_constant_with_its_universe_arguments() {
    check_project(&[("CompPoly", include_str!("../fixtures/constant_universes.lean"))]);
}

#[test]
fn exporting_unknown_constant_preserves_exporting_reader() {
    check_project(&[("CompPoly", include_str!("../fixtures/exporting_unknown_constant.lean"))]);
}

/// Lean callbacks in a realization take hygienic names from the
/// realization's anonymous quotation context and private scope counter.
#[test]
fn a_realization_has_its_own_macro_scopes() {
    check_project(&[("Aeneas", include_str!("../fixtures/realization_scope.lean"))]);
}
