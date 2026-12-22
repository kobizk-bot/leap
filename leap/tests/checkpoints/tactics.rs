#[test]
fn lean_tactic_handlers_keep_their_ambient_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_ambient_context.lean"))]);
}

#[test]
fn trythis_rw_preserves_fvars() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/trythis_rw_preserves_fvars.lean"))]);
}

#[test]
fn mvcgen_suggests_instantiated_local_type() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/mvcgen_suggests_instantiated_local_type.lean"))]);
}

#[test]
fn scoped_simp_and_instance_survive_failed_branch() {
    check_project(&[("CompPoly", include_str!("../fixtures/scoped_rollback.lean"))]);
}

#[test]
fn local_simp_entries_end_with_their_module() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/local_simp_producer.lean")),
        ("CompPoly", include_str!("../fixtures/local_simp_consumer.lean")),
    ]);
}

/// Lean code that adds a declaration the kernel refuses, goes back to the environment from before it and adds a
/// corrected declaration of the same name (as `to_dual` retries a translation with casts) gets the corrected one, in a
/// command and after another declaration.
#[test]
fn retried_declaration_replaces_the_refused_one() {
    check_project(&[("CompPoly", include_str!("../fixtures/retried_add_decl.lean"))]);
}

/// Parallel tactic suggestions can share pending task results through references across runtimes.
#[test]
fn parallel_tactic_suggestions_share_pending_tasks() {
    check_project(&[("CompPoly", include_str!("../fixtures/parallel_tactic_pending_tasks.lean"))]);
}

#[test]
fn forwarded_declarations_have_fresh_metavariable_counters() {
    check_project(&[("CompPoly", include_str!("../fixtures/forwarded_declaration_indices.lean"))]);
}

/// A custom unassigned-metavariable error is Lean's `MessageData`, formatted with the metavariables assigned since.
#[test]
fn custom_mvar_errors_show_later_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/custom_mvar_error_context.lean"))]);
}

/// `all_goals` that fails on a goal restores the metavariable context it started from for the next goal's Lean code,
/// also after a nested `by` assigned a metavariable of it.
#[test]
fn all_goals_restores_for_the_next_goal() {
    check_project(&[("CompPoly", include_str!("../fixtures/all_goals_restore.lean"))]);
}

/// Aesop restores the goal states of its search tree: each comes back with its own branch's assignments only.
#[test]
fn aesop_branches_keep_their_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/aesop_branch_restore.lean"))]);
}

/// Native simp records belong to the Aesop branch that ran it.
#[test]
fn aesop_branches_keep_only_their_records() {
    assert_eq!(extra_mod_use_modules(include_str!("../fixtures/aesop_branch_records.lean")),
        ["Aesop.Frontend.Tactic", "Aesop.Main", "Init.Notation"]);
}

/// A simproc that one native `simp` run calls several times sees the metavariables its earlier calls made, as in
/// stock's one `MetaM`, also when one discharges through the run's methods and the run calls simprocs inside it.
#[test]
fn simproc_callbacks_continue_the_run_metavariable_context() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/simproc_callback_frames.lean"))]);
}

/// `simp +arith` normalizes natural coefficients larger than a machine word.
#[test]
fn simp_arith_unbounded_nat_coefficients() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_arith_unbounded_nat_coefficients.lean"))]);
}

/// A simp theorem with declaration origin uses the proof stored in its theorem entry.
#[test]
fn simp_decl_origin_stored_proof() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_decl_origin_stored_proof.lean"))]);
}

/// Records Lean code drops with an environment leave the module's log before later ones: those stay in the states.
#[test]
fn grind_attribute_after_dropped_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/grind_attr_after_dropped_records.lean"))]);
}

/// Records Lean code drops with an environment leave the module's log after a state took them up: the state takes up
/// the records logged after the latest it holds, wherever they are in the log.
#[test]
fn simp_lemma_after_dropped_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_lemma_after_dropped_records.lean"))]);
}

/// The tactic `suffices` puts the new goals of its `from` term before the supposed statement's, as `refine_lift` does.
#[test]
fn suffices_puts_its_terms_goals_first() {
    check_project(&[("CompPoly", include_str!("../fixtures/suffices_goal_order.lean"))]);
}

/// The tactics `if` and `by_cases` elaborate their conditions with `Classical` open.
#[test]
fn if_and_by_cases_open_classical() {
    check_project(&[("CompPoly", include_str!("../fixtures/classical_if_condition.lean"))]);
}

/// Simprocs run in the caller's `zetaDelta`: Mathlib's `field` simproc sees through a let variable.
#[test]
fn simprocs_run_in_the_callers_zeta_delta() {
    check_project(&[("CompPoly", include_str!("../fixtures/simproc_caller_zeta_delta.lean"))]);
}

/// `show T from e` coerces its body to the expected type, inside its `have`.
#[test]
fn show_coerces_its_body() {
    check_project(&[("CompPoly", include_str!("../fixtures/show_coerced_body.lean"))]);
}

/// `h ▸ e` takes the equation type's level from its constant's type instantiated with the universe metavariables
/// the application wrote, which instantiate afterwards without simplification.
#[test]
fn subst_level_keeps_its_instantiation() {
    check_project(&[("CompPoly", include_str!("../fixtures/subst_level_unsimplified.lean"))]);
}

/// A command that gives a simp set two simprocs runs Lean's handler twice; the second run's records leave out the
/// first one's simproc, logged in the same command, whose entry carries the simproc as the extension's state adds it.
#[test]
fn two_simprocs_in_one_command() {
    check_project(&[("CompPoly", include_str!("../fixtures/two_simprocs_one_command.lean"))]);
}

/// One command adding several simprocs to a simproc set Lean code registered in an import: each addition's frame takes
/// up the records the earlier ones logged, which hold the simprocs themselves (`SimprocEntry`), not their olean entries.
#[test]
fn simproc_set_additions_take_up_logged_simprocs() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/simproc_set_producer.lean")),
        ("CompPoly", include_str!("../fixtures/simproc_set_importer.lean")),
    ]);
}

/// A fixture is a `module` file as its header says, though the module it stands in for is one.
#[test]
fn fixture_header_decides_module_file() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/print_header.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/print_header.messages"));
}

/// `simp`'s unused arguments as stock's linter finds them: a `let` the simprocs' discrimination tree unfolds while it
/// matches a term, in a branch `reduceIte` then drops, is used, and what a discharger's `simp` records is not the
/// command's. In Lean 4.37, a single-entry `.suffix` (`simp only [↓reduceIte]`) skips wildcard reduction, so the `let`
/// of `let_with_reduce_ite` (line 19), `untouched` (line 31), and `let_with_reduce_ite_and_default_simprocs` (line 65,
/// where table 0's `.visit` short-circuits table 1's `simprocAttr`) are unused, while duplicate `↓reduceIte` (line 58)
/// forces the path and marks `s` used.
#[test]
fn unused_simp_args_as_stock() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/unused_simp_args.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    let unused: Vec<&str> = messages.lines().filter(|l| l.contains("This simp argument is unused")).collect();
    assert_eq!(unused.len(), 3, "{messages}");
    assert!(unused[0].starts_with("19:"), "{messages}");
    assert!(unused[1].starts_with("31:"), "{messages}");
    assert!(unused[2].starts_with("65:"), "{messages}");
}

/// The linters that read info trees find stock's: Batteries' `unnecessarySeqFocus` and Mathlib's `unusedTactic` on
/// `<;>`'s nodes, none on tactic blocks Lean code's terms postpone (`notation3`, `use`), and a command's `cmdPos` (the
/// header linter's test) at the top-level command's first token. The fixture's `#guard_msgs` hold stock's messages.
#[test]
fn linters_read_stock_info_trees() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/linter_info_trees.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    let positions: Vec<&str> = messages.lines().filter(|l| l.contains("cmdPos is")).collect();
    assert_eq!(positions.len(), 1, "{messages}");
    assert!(positions[0].ends_with("cmdPos is the command's first token: true"), "{messages}");
}

/// `simp`'s discharger decides a hypothesis's parts, not the hypothesis with its metavariables, as stock's does: the
/// simp arguments that close what is left are used.
#[test]
fn simp_discharges_hypotheses_before_instantiating_them() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_discharge_decide.lean"))]);
}

/// `simp`'s discharger tactic runs in the caller's `zetaDelta`, so that it unfolds the let variables simp's own steps
/// leave folded.
#[test]
fn simp_discharger_tactic_runs_in_the_callers_zeta_delta() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_discharger_zeta_delta.lean"))]);
}

/// The equation lemma of an alternative an earlier one overlaps keeps `simpH`'s local-context order of the overlap
/// hypothesis: the equation `injection` splits off the first discriminant comes after the second discriminant's.
#[test]
fn overlap_hypotheses_in_context_order() {
    check_project(&[("CompPoly", include_str!("../fixtures/overlap_hypotheses_order.lean"))]);
}

/// `split` reduces a nested `if` whose condition a hypothesis about a let variable proves.
#[test]
fn split_discharges_by_let_hypothesis() {
    check_project(&[("CompPoly", include_str!("../fixtures/split_let_hypothesis.lean"))]);
}

/// An `induction` alternative after a tactic `have` keeps the implicit lambdas of its goal's binders.
#[test]
fn have_then_induction_implicit_lambda() {
    check_project(&[("CompPoly", include_str!("../fixtures/have_then_induction_implicit_lambda.lean"))]);
}

/// `generalize … at h` reverts `h` when its type has an occurrence of the term up to instance unfolding.
#[test]
fn generalize_at_hypothesis_instances() {
    check_project(&[("CompPoly", include_str!("../fixtures/generalize_at_hypothesis_instances.lean"))]);
}

/// `exact?` finds a lemma of an imported module of the dependency set, whose `ModuleData.constants` it walks.
#[test]
fn library_search_finds_imported_lemmas() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/imported_library_search.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("Equiv.symm_apply_apply"), "{messages}");
}

/// `convert` resumes the term elaborators it postponed, also those unification assigned to a hole meanwhile: each
/// `(↑)` in a named argument elaborates to `Subtype.val`.
#[test]
fn convert_resumes_postponed_coe() {
    check_project(&[("CompPoly", include_str!("../fixtures/convert_postponed_coe.lean"))]);
}

/// `convert`'s `ignoreTCFailures` reaches the native elaboration inside a Lean elaborator its term calls: Mathlib's
/// `Finset` set builder leaves an instance no search finds to unification.
#[test]
fn convert_ignores_instance_failures_in_lean_elaborators() {
    check_project(&[("CompPoly", include_str!("../fixtures/convert_ignored_instance_failure.lean"))]);
}

/// `simp` refuses a rewrite whose proof keeps an assignable universe metavariable.
#[test]
fn simp_refuses_rewrites_leaving_universe_metavariables() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_level_mvar_rewrite.lean"))]);
}

/// An `ext` theorem's `ext_iff` proves each hypothesis's converse by `rfl`, `@[refl]` relations included, or `simp`.
#[test]
fn ext_iff_converse_by_rfl_or_simp() {
    check_project(&[("CompPoly", include_str!("../fixtures/ext_iff_refl_simp.lean"))]);
}

/// A local notation naming a section variable, elaborated by Lean tactic code, captures the declaration's section
/// variable.
#[test]
fn section_variable_notation_in_lean_tactic() {
    check_project(&[("CompPoly", include_str!("../fixtures/section_var_notation_lean_tactic.lean"))]);
}

/// `split_ifs` does not reuse a then-branch simp result in the else-branch.
#[test]
fn split_ifs_does_not_reuse_then_branch_results() {
    check_project(&[("CompPoly", include_str!("../fixtures/split_ifs_branch_cache.lean"))]);
}

/// `convert` makes the instance it could not synthesize a new goal when its function is an overloaded name.
#[test]
fn convert_collects_instance_goals_of_an_overloaded_function() {
    check_project(&[("CompPoly", include_str!("../fixtures/convert_overloaded_instance_goal.lean"))]);
}

/// `omega` splits disjunctions as deep as they nest.
#[test]
fn omega_splits_without_a_depth_bound() {
    check_project(&[("CompPoly", include_str!("../fixtures/omega_deep_case_splits.lean"))]);
}

/// `norm_cast` changes a hypothesis in place when its new type is definitionally equal.
#[test]
fn norm_cast_replaces_defeq_hypotheses_in_place() {
    check_project(&[("CompPoly", include_str!("../fixtures/norm_cast_defeq_hyp_in_place.lean"))]);
}

/// A hypothesis simp rewrites definitionally stays the same local theorem at its new type for the later locations.
#[test]
fn simp_local_thm_after_defeq_replace() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_local_thm_after_defeq_replace.lean"))]);
}

/// An erased simp theorem is out of the set Lean code's simp calls use.
#[test]
fn simp_erase_reaches_lean_state() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_erase_lean_state.lean"))]);
}

/// Lean code in an `induction` alternative elaborates in the alternative's goal context.
#[test]
fn induction_alts_tactic_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/induction_alts_tactic_context.lean"))]);
}

/// Tactics beneath `·` retain the placeholder's source range for tactic linters.
#[test]
fn cdot_tactic_source_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/cdot_tactic_source_info.lean"))]);
}

/// A scoped term keeps tactic info for branch proofs solved after the scope is captured.
#[test]
fn scoped_pending_tactic_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/scoped_pending_tactic_info.lean"))]);
}

/// `exact` elaborates against the goal's type with its metavariables uninstantiated.
#[test]
fn exact_elaborates_against_the_raw_goal_type() {
    check_project(&[("CompPoly", include_str!("../fixtures/exact_raw_goal_type.lean"))]);
}

/// `convert` orders holes by creation even when an intervening Lean frame projects the earlier holes.
#[test]
fn convert_orders_holes_by_creation() {
    check_project(&[("CompPoly", include_str!("../fixtures/convert_goal_order.lean"))]);
}

/// `dsimp` visits the goal's target with its assigned metavariables uninstantiated, so it rewrites the binder domain
/// of a lambda assigned to an applied metavariable before the lambda's body.
#[test]
fn dsimp_visits_assigned_metavariable_lambdas() {
    check_project(&[("CompPoly", include_str!("../fixtures/dsimp_binder_domain_backward_rfl.lean"))]);
}

/// `dsimp` reduces the root until nothing changes before visiting it again, so a projection of a reducible structure
/// that an unfolding exposes is reduced without visiting the structure.
#[test]
fn dsimp_reduces_to_a_fixpoint_before_visiting() {
    check_project(&[("CompPoly", include_str!("../fixtures/dsimp_reduce_to_fixpoint.lean"))]);
}

/// `mod_cast` on an integer numeral's disequality records the extra module uses stock's does.
#[test]
fn norm_cast_int_numeral_ne_records_stock_uses() {
    check_project(&[("CompPoly", include_str!("../fixtures/norm_cast_int_numeral_ne.lean"))]);
}

/// A function's parameter dependencies take its result type unreduced: simp realizes no `congr_simp` theorem for an
/// abbreviation whose result type mentions its instance argument.
#[test]
fn congr_simp_result_dependencies_use_the_unreduced_type() {
    check_project(&[("CompPoly", include_str!("../fixtures/congr_simp_result_type_unreduced.lean"))]);
}

/// A `@[congr]` hypothesis proved by a proof-free simp step is `Iff.of_eq rfl` at the simplified side, which rejects
/// the congruence theorem when the step unfolded a non-reducible definition.
#[test]
fn congr_hypothesis_iff_of_eq_takes_the_proof_sides() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_congr_hypothesis_unfold_rfl.lean"))]);
}

/// A `simp` argument that fails to elaborate is dropped with the messages its elaboration logged.
#[test]
fn failed_simp_argument_drops_its_messages() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_arg_failure_restores_messages.lean"))]);
}

/// `by_cases` and the tactic `if` elaborate as `refine if h : c then ?pos else ?neg`, which introduces the target's
/// instance-implicit binders first; the tactic `if` solves its tactic branches with `case`.
#[test]
fn by_cases_refines_with_implicit_lambda() {
    check_project(&[("CompPoly", include_str!("../fixtures/by_cases_implicit_lambda.lean"))]);
}

/// Lean code's `dsimp` rewrites with an imported `@[backward_defeq]` equation lemma, added to the local simp set, only
/// under `backward.defeqAttrib.useBackward`.
#[test]
fn lean_dsimp_uses_backward_defeq_lemmas() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/dsimp_backward_producer.lean")),
        ("CompPoly", include_str!("../fixtures/dsimp_backward_consumer.lean")),
    ]);
}

/// A tactic starts on the unsolved goals: `swap` after an `apply` whose `by` argument it solved exchanges the two
/// goals left.
#[test]
fn tactics_start_on_the_unsolved_goals() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_info_prunes_goals.lean"))]);
}

#[test]
fn fin_cases_names_goals_by_index() {
    check_project(&[("CompPoly", include_str!("../fixtures/fin_cases_tags.lean"))]);
}

/// The tactic `if` tags its branch goals as its expansion's `refine` does.
#[test]
fn tactic_if_tags_its_branches_as_refine() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_if_branch_tags.lean"))]);
}

/// An anonymous `replace` clears the `this` it shadows.
#[test]
fn replace_clears_the_hypothesis_it_shadows() {
    check_project(&[("CompPoly", include_str!("../fixtures/replace_clears_this.lean"))]);
}

/// `decreasing_by` proves its goals outside the exported scope, where a private lemma is visible.
#[test]
fn decreasing_by_uses_private_lemma() {
    check_project(&[("CompPoly", include_str!("../fixtures/decreasing_by_private_lemma.lean"))]);
}

/// `decide +kernel` gets the kernel's verdict on its lemma within the tactic.
#[test]
fn decide_kernel_checks_its_lemma_in_the_tactic() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/decide_kernel_verdict.lean"))]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["CompPoly"], "{log}");
    assert!(log.contains("resumed=1 ") || log.contains("resumed=2 "), "{log}");
    for file in ["CompPoly.bin", "CompPoly.jsonl"] {
        assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
    }
}

/// `evalTactic`'s `Elab.step` trace node for each tactic step.
#[test]
fn tactic_steps_are_traced() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_elab_step_trace.lean"))]);
}

/// GuessLex's tactic runs on a recursive call's goal after `MVarId.cleanup`.
#[test]
fn guess_lex_tactic_goal_is_cleaned_up() {
    check_project(&[("CompPoly", include_str!("../fixtures/guess_lex_cleanup.lean"))]);
}

/// Match branch variables retain their link to generalized binders for info-tree linters.
#[test]
fn match_generalized_binder_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_generalized_binder_info.lean"))]);
}

/// `trivial` and `<;>` expand as Lean's macros where their nodes show: each step's `Elab.step` trace node.
#[test]
fn trivial_expands_as_its_macro() {
    check_project(&[("CompPoly", include_str!("../fixtures/trivial_macro_steps.lean"))]);
}

/// Lean tactics read the same scoped simproc erasures as native `simp`.
#[test]
fn scoped_simproc_erasure_is_visible_to_lean_tactics() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/scoped_simproc_erasure.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages.matches("dupLogProc fired").count(), 2, "expected dupLogProc to fire once per example:\n{messages}");
}

/// A hypothesis whose statement applies a `let`-bound predicate rewrites the predicate's occurrences to `True`, with or
/// without a `let` variable among the arguments to unfold.
#[test]
fn simp_uses_a_let_predicate_hypothesis() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_let_predicate_hypothesis.lean"))]);
}

/// A `simp` run's callbacks into Lean code rebuild its simp sets without recording their extensions.
#[test]
fn simp_callbacks_record_no_simp_set_extension() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_simp_callback_sets.lean"))]);
}

/// A `simp` callback's entry `MetavarContext` stays pinned across periodic `Sync::collect_versions()`
/// sweeps when Lean derives and restores a newer context (e.g. `withoutModifyingElabMetaStateWithInfo`).
#[test]
fn simp_callback_checkpoint_survives_version_collection() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_callback_version_gc.lean"))]);
}

/// Callback and frame `MetavarContext` floors prevent rollback below entry across erasures, replacements,
/// delayed unshadowing, declaration removal, depth drops, error exits, and instantiation path compression.
#[test]
fn mctx_floor_reconciles_mutations_and_compression() {
    check_project(&[("CompPoly", include_str!("../fixtures/mctx_floor_reconcile.lean"))]);
}

#[test]
fn erased_declarations_and_kept_assignments_match_lean() {
    check_project(&[("CompPoly", include_str!("../fixtures/kept_assignments.lean"))]);
}

/// Each of Lean code's frontend runs (`IO.processCommands`, Lake's `lakefile.lean` elaboration) names its
/// metavariables with a name generator of its own: the second run's coercion `"widget" : FilePath` finds its
/// instance, though its instance search names a metavariable as the first run named another.
/// A later run publishes an inductive block and its helpers using the declarations of that run's environment.
#[test]
fn frontend_runs_have_their_own_metavariable_names() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/frontend_run_metavariable_names.lean"))]);
}

#[test]
fn grind_set_config_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/grind_set_config_records.lean"))]);
}

/// Lean's `cbv` under `conv` shares each step's terms with `shareCommonAlphaInc`. The terms it gets back from native
/// operations are handles, rebuilt from their children on every visit; with each handle's shared form remembered,
/// a step shares only its new nodes.
#[test]
fn conv_cbv_shares_handles_once() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/cbv_conv_dedup.lean"))]);
}

/// One `attribute [grind =]` command for 600 theorems costs each application what a fresh command's does, not more
/// the more the command has applied: it builds within stock's heartbeat budget.
#[test]
fn grind_attribute_applications_in_one_command() {
    check_project(&[("CompPoly", include_str!("../fixtures/grind_attr_one_command.lean"))]);
}

/// `WF.preprocess` leaves the marks its cleanup leaves: a match pushed into twice keeps one `wfParam` on its arm's
/// variables, which a `decreasing_by` proof sees and unfolds.
#[test]
fn wf_param_marks_left_by_preprocessing() {
    check_project(&[("CompPoly", include_str!("../fixtures/wf_param_pushed_twice.lean"))]);
}

/// `simp` and `dsimp` at a hypothesis they leave as it was make no progress, and a macro's `obtain` pattern takes the
/// macro's identifier.
#[test]
fn unchanged_hypotheses_and_macro_patterns() {
    check_project(&[("CompPoly", include_str!("../fixtures/unchanged_hypothesis_tactics.lean"))]);
}

/// `change ... at h` wraps the reverted goal in `replaceTargetDefEq`'s `@id` checkpoint so `instantiateMVars`
/// does not beta-reduce away the changed hypothesis type before `decreasing_by` collects its local context.
#[test]
fn change_local_decl_preserves_type_for_decreasing_by() {
    check_project(&[("CompPoly", include_str!("../fixtures/change_local_decl_wf_decreasing.lean"))]);
}

/// Passing a local hypothesis explicitly to `simp_all [h]` replaces its `.stx` entry with `.fvar h`
/// (`DiscrTree.insertVal` + `BEq SimpTheorem`) so `h` does not self-simplify to `True` and get cleared.
#[test]
fn simp_all_explicit_local_hyp_does_not_self_simplify() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_all_local_hyp_arg.lean"))]);
}

/// `simp`'s congruence through an instance argument synthesizes the new instance in the caller's `zetaDelta`, which
/// unfolds a let variable simp's own configuration does not.
#[test]
fn simp_congruence_instances_in_the_callers_zeta_delta() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_congr_instance_caller_zeta.lean"))]);
}

/// Postponed `by` tactic blocks inside `Term.withSynthesize` follow `Term.State` rather than `MetavarContext`:
/// `Meta.setMCtx` rollbacks (even after `MetavarContext` version collection) keep pending tactics intact, while
/// `Term.SavedState.restore` rolls them back.
#[test]
fn grw_rule_tactic_block_runs_after_unification() {
    check_project(&[("CompPoly", include_str!("../fixtures/grw_by_after_unification.lean"))]);
}

/// A theorem given to `simp` erases its converse from the simp set in both directions, so a forward argument under a
/// local `simp ←` attribute does not loop.
#[test]
fn simp_arg_erases_its_converse() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_arg_erases_converse.lean"))]);
}

/// A simp theorem that is no equation rewrites its statement as stated to `True`: an abbreviation in it stays folded
/// for the match.
#[test]
fn simp_prop_theorem_matches_as_stated() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_prop_theorem_as_stated.lean"))]);
}

#[test]
fn dsimp_assigned_mvars_are_no_progress() {
    check_project(&[("CompPoly", include_str!("../fixtures/dsimp_assigned_mvars_no_progress.lean"))]);
}

#[test]
fn size_of_fields_in_exported_view() {
    check_project(&[("CompPoly", include_str!("../fixtures/size_of_fields_in_exported_view.lean"))]);
}

#[test]
fn simp_arg_nested_simp_unfolds_listed_let() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_arg_nested_simp_unfolds_listed_let.lean"))]);
}

/// A postponed term and a tactic block resume in their metavariable's local context (`mvarId.withContext`), not the one
/// they were postponed in: `grw`'s rule matching under a binder extends it with the bound variable.
#[test]
fn grw_postponed_rule_resumes_in_its_mvar_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/grw_postponed_rule_context.lean"))]);
}

#[test]
fn simp_arg_nested_simp_unfolds_listed_let_argument() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_arg_nested_simp_unfolds_listed_let_argument.lean"))]);
}

#[test]
fn a_scoped_backward_simp_lemma_erases_the_forward_one_only_where_its_namespace_is_open() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/scoped_simp_backward_producer.lean")),
        ("CompPoly", include_str!("../fixtures/scoped_simp_backward_consumer.lean")),
    ]);
}

#[test]
fn norm_cast_configuration_reaches_its_simp_passes() {
    check_project(&[("CompPoly", include_str!("../fixtures/norm_cast_config.lean"))]);
}

/// `cases` on an equation about a variable whose declaration `convert` replaced builds its `HEq` over that one variable.
#[test]
fn cases_after_convert_replaces_a_local() {
    check_project(&[("CompPoly", include_str!("../fixtures/convert_replaced_local_cases.lean"))]);
}

/// Ground character and finite-index operations reduce before cbv requests equations.
/// The fixture still realizes the equation of the definition it unfolds.
#[test]
fn cbv_ground_projections_match_stock_equation_metadata() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/cbv_ground_projections.lean"))]);
}

/// `split` at a hypothesis under `backward.split` simplifies each branch with `SplitIf`'s discharger as simp's, which
/// starts a fresh cache under each binder: a hypothesis whose levels sit under binders of their own takes simp past its
/// step limit, and `split` fails, as in stock.
#[test]
fn split_backward_discharge_restarts_the_cache_under_binders() {
    check_project(&[("Aeneas", include_str!("../fixtures/split_backward_discharge.lean"))]);
}

/// `guard_hyp` resolves its hypothesis via `getFVarId` (`location_fvar`), suppressing implicit argument insertion on
/// hypotheses with leading implicit or instance binders while preserving stock mismatch and non-FVar diagnostics.
#[test]
fn guard_hyp_handles_leading_implicit_binders() {
    check_project(&[("CompPoly", include_str!("../fixtures/guard_hyp_implicit_binder.lean"))]);
}

/// `preprocess` passes `inferType h` without eager `instantiateMVars`, matching Lean's `preprocessProof`, so a
/// negated metavariable `¬ ?m` (such as after `Decidable.byContradiction` / `by_contra`) yields `eq_false` rather than
/// `Bool.of_not_eq_true`.
#[test]
fn simp_preprocess_leaves_not_mvar_as_eq_false() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_preprocess_uninstantiated_not.lean"))]);
}

/// `repeat'`, `repeat`, `any_goals`, and `try` propagate runtime-limit exceptions (heartbeat timeout and
/// `maxRecDepth`) with their logged diagnostics intact, while ordinary tactic failures still backtrack.
#[test]
fn tactics_propagate_runtime_limits_and_backtrack_ordinary_errors() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_runtime_propagation.lean"))]);
}

/// `exact?` scans only the modules whose data the build imports: a module imported for its IR alone (privately, below
/// a `meta import`) contributes no candidates, as its constants are not in the environment.
#[test]
fn library_search_skips_ir_only_modules() {
    check_project(&[
        ("CompPoly.Fields.BLS12_377", include_str!("../fixtures/library_search_ir_only_box.lean")),
        ("CompPoly.Fields.BLS12_381", include_str!("../fixtures/library_search_ir_only_user.lean")),
        ("CompPoly.Fields.BN254", include_str!("../fixtures/library_search_ir_only_meta.lean")),
        ("CompPoly", include_str!("../fixtures/library_search_ir_only_root.lean")),
    ]);
}

/// `simp`'s congruence step for an argument beyond a function's parameters reduces the function's type in the caller's
/// `zetaDelta`, which unfolds a let variable heading it, as Lean's does.
#[test]
fn simp_congruence_unfolds_let_variable_types() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_congr_let_family.lean"))]);
}

/// Tactic subgoal tag suffixes (`split` `isTrue`/`isFalse`, `refine` `refine_i`, `match` `match_i`, `calc`
/// `calc.step`, and `conv` `congr` parameter tags) append before macro scopes (`hygiene::append_tag`), so `case`
/// selects them after hygienic parents such as `by_cases`.
#[test]
fn hygienic_goal_tag_suffixes_resolve_in_case() {
    check_project(&[("CompPoly", include_str!("../fixtures/hygienic_goal_tag_suffixes.lean"))]);
}

#[test]
fn contextual_simp_hypotheses_reach_lean_callbacks() {
    check_project(&[("Aeneas", include_str!("../fixtures/contextual_callback.lean"))]);
}

#[test]
fn cases_and_induction_use_active_scoped_eliminators() {
    check_project(&[("Aeneas", include_str!("../fixtures/scoped_eliminators.lean"))]);
}

/// A level created inside a read-only scope stays assignable in its nested instance-search scope.
#[test]
fn nested_level_assignment_depth() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/nested_level_assignment_depth.lean"))]);
}

#[test]
fn push_cast_discharges_side_conditions_at_each_location() {
    check_project(&[("Aeneas", include_str!("../fixtures/push_cast_discharger.lean"))]);
}

#[test]
fn tactic_attempts_keep_their_messages_and_info_trees() {
    check_project(&[("Aeneas", include_str!("../fixtures/tactic_attempts.lean"))]);
}

#[test]
fn postponed_tactic_info_survives_context_restoration() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/info_hole_context.lean")),
        ("AeneasMeta", include_str!("../fixtures/info_hole_resume.lean")),
    ]);
}

/// A Lean simproc `simp` calls back runs with the run's let variables to unfold (`zetaDeltaSet`), as Lean's
/// `withSimpContext` gives them: Mathlib's `field` discharger proves a side goal from an argument that states it of a
/// let variable the run unfolds.
#[test]
fn simp_callbacks_unfold_the_runs_let_variables() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_callback_zeta_delta.lean"))]);
}

/// `exact_mod_cast` handles `BigNat` numerals above `u64::MAX` in both `numeralToCoe` and `splittingProcedure`.
#[test]
fn norm_cast_handles_bignat_numerals() {
    check_project(&[("CompPoly", include_str!("../fixtures/norm_cast_bignat_numeral.lean"))]);
}

/// A simp set name used in an attribute invokes its registered handler with the attribute's own grammar.
#[test]
fn simp_set_with_custom_attribute_syntax() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/simp_set_custom_attr.lean")),
        ("CompPoly", include_str!("../fixtures/simp_set_custom_use.lean")),
    ]);
}

/// The let-bound record updates share subterms that local simp indexing must leave untouched.
#[test]
fn simp_local_proof_arguments_are_wildcards() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_local_proof_args.lean"))]);
}

/// `simp` unfolds local `let` abbreviations of function and equality types when constructing congruence proofs.
#[test]
fn simp_congr_fun_unfolds_let_abbreviated_function_type() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_congr_fun_let_type.lean"))]);
}

/// Erasing a custom simp rule updates its own set in native tactics and in Lean for the current scope.
#[test]
fn simp_erase_uses_the_registered_set() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/simp_erase_sets.lean")),
        ("CompPoly", include_str!("../fixtures/simp_erase_set_use.lean")),
    ]);
}

/// Repeated library searches preserve candidate order and append the local star lemmas once per query.
/// Later batches use the first query’s environment across rollbacks and realizations.
#[test]
fn library_search_reuses_the_imported_tree_across_queries() {
    check_project(&[("CompPoly", include_str!("../fixtures/library_search_queries.lean"))]);
}

/// `solve_by_elim` matches stock Lean on elaborating failing lemma terms, `(config := ...)` resetting
/// earlier options, scope-dependent enum names like bare `default`, and multiple `@[symm]` lemmas.
#[test]
fn solve_by_elim_edge_cases_match_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/solve_by_elim_edge_cases.lean"))]);
}

/// Native `with_reducible_and_instances`, `with_implicit`, `with_unfolding_all`, `with_unfolding_none`,
/// `with_annotate_state`, and `end_local_scope` match stock Lean across nested scopes.
#[test]
fn wrapper_builtins_match_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/wrapper_builtins.lean"))]);
}

/// The first search opens imported telescopes in the scope that initialized the tree.
/// A hidden binder type fails even if the result is a single wildcard.
#[test]
fn library_search_checks_binder_visibility_when_exporting() {
    check_project(&[
        ("CompPoly.Fields.BN254", include_str!("../fixtures/library_search_visibility_import.lean")),
        ("CompPoly", include_str!("../fixtures/library_search_visibility.lean")),
    ]);
}

/// Conditional match equation proving (`proveCondEqThm`) handles `simpIfTarget` and `splitIfTarget?` + `trySubst` natively.
#[test]
fn match_cond_eq_if_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_cond_eq_if.lean"))]);
}

#[test]
fn match_cond_eq_simp_if_state_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_cond_eq_simp_if_state.lean"))]);
}

/// Native `fun_induction` and `fun_cases` match stock Lean across explicit args, bare-identifier call
/// collection, `generalizing`, non-fvar/let target generalization, `tactic.fun_induction.unfolding`,
/// multi-LHS alternatives, imported definitions, and error paths.
#[test]
fn fun_induction_cases_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_induction_cases.lean"))]);
}

/// Realizing functional induction and cases principles for imported `.olean` recursive definitions
/// via `Lean.Meta.getFunInduct?` matches stock Lean.
#[test]
fn fun_induction_imported_realize_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_induction_imported_realize.lean"))]);
}
