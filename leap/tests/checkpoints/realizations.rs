/// Lean code that restores the state from before a cached auxiliary theorem and makes it again gets one its restored
/// environment has, in a declaration's tactic and in a command.
#[test]
fn restored_lean_code_remakes_cached_aux_theorem() {
    check_project(&[("CompPoly", include_str!("../fixtures/aux_theorem_restore.lean"))]);
}

/// Lean code that makes a cached auxiliary theorem, makes it again in a state from before it and returns to the later
/// state finds the first one there, and the proof using it checks.
#[test]
fn returning_lean_code_finds_its_aux_theorem() {
    check_project(&[("CompPoly", include_str!("../fixtures/aux_theorem_forward.lean"))]);
}

/// Lean tactic code that realizes a definition's equations natively, restores the state from before it and uses them
/// natively again finds the realization.
#[test]
fn restored_lean_code_finds_realized_equations() {
    check_project(&[("CompPoly", include_str!("../fixtures/equations_restore.lean"))]);
}

/// The equations and splitters `grind` realizes for the matchers of a `#check` term leave with those matchers, as the
/// `#check`'s environment does, and a later `grind` in the file checks.
#[test]
fn realizations_leave_with_their_matchers() {
    check_project(&[("CompPoly", include_str!("../fixtures/check_matchers_realized.lean"))]);
}

/// Two modules that do not import each other, built one after the other in one process, each realize the congruence
/// theorem of a dependency's function, natively and from Lean code, with its argument kinds entry, as stock realizes
/// it in each.
#[test]
fn sibling_modules_realize_on_their_own() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/sibling_congr_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/sibling_congr_b.lean")),
        ("CompPoly", include_str!("../fixtures/sibling_congr_root.lean")),
    ]);
}

/// A structure default filled by `aesop` over an instance's locals, also in declarations Lean's `elabDeclaration`
/// elaborates: the declaration's own local reaches Lean code with its full name, so instantiating the metavariables
/// of a goal keeps the goal's local context.
#[test]
fn aux_decls_reach_lean_code_with_their_full_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/aesop_struct_default.lean"))]);
}

/// Two modules whose environments do not have each other realize the same equation of an imported definition, each
/// its own copy (Lean merges them on import), and a module importing both sees one.
#[test]
fn sibling_modules_realize_their_own_equation() {
    check_project(&[
        ("CompPoly.Fields.Goldilocks.Fast", include_str!("../fixtures/sibling_realization_base.lean")),
        ("CompPoly.Fields.Goldilocks", include_str!("../fixtures/sibling_realization_a.lean")),
        ("CompPoly.Fields.Goldilocks.Bytes", include_str!("../fixtures/sibling_realization_b.lean")),
        ("CompPoly", include_str!("../fixtures/sibling_realization_importer.lean")),
    ]);
}

/// A message keeps the environment it was logged in: `#check`'s rendering sees the matcher its elaboration made.
#[test]
fn check_message_sees_its_matcher() {
    check_project(&[("CompPoly", include_str!("../fixtures/check_match_message.lean"))]);
}

/// A realization first made in an environment Lean code leaves, and then found memoized by a kept theorem's `simp`,
/// is the module's: an importer finds it among the module's constants.
#[test]
fn replayed_realization_is_exported() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/held_realization_producer.lean")),
        ("CompPoly", include_str!("../fixtures/held_realization_importer.lean")),
    ]);
}

/// The matcher a Lean deriving handler registers (`deriving Ord`'s `mkCasesOnSameCtor`) is the module's, for its
/// importers, as the one a native handler makes is.
#[test]
fn derived_matchers_reach_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/deriving_ord_producer.lean")),
        ("CompPoly", include_str!("../fixtures/deriving_ord_importer.lean")),
    ]);
}

/// Lean code in an `example` that matches with a fallback (`let some x := e | alt`) compiles, sparse `casesOn`
/// auxiliary of the `example`'s private name included.
#[test]
fn example_lean_code_with_a_sparse_match_compiles() {
    check_project(&[("CompPoly", include_str!("../fixtures/example_sparse_cases.lean"))]);
}

/// A realization is one unit of constants and records: a command that leaves its environment holds a congruence
/// theorem with its argument kinds and an unfolding lemma with its `eq_def`, and later requests replay them.
/// A later declaration replays the realization an earlier declaration's asynchronous proof made of an imported
/// function's induction principle.
#[test]
fn imported_functional_induction_is_replayed() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_induction_replay.lean"))]);
}

#[test]
fn realizations_replay_their_constants_and_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/realization_replay.lean"))]);
}

/// An equation getter can return a previously declared theorem. Using it on a proof branch
/// leaves the theorem visible from other branches.
#[test]
fn registered_equation_remains_visible_after_async_proof() {
    check_project(&[("CompPoly", include_str!("../fixtures/registered_equation_visibility.lean"))]);
}

/// Natively realized equation lemmas are visible to Lean code's `contains` and `find?` where Lean's `realizeConst`
/// makes them visible: not after the command that realized them left its environment, and once Lean code asks.
#[test]
fn realizations_visible_where_lean_realizes_them() {
    check_project(&[("CompPoly", include_str!("../fixtures/realization_visibility.lean"))]);
}

/// Unrelated modules each realize `repeatedRealizationCast.congr_simp`. A module whose closure loads the first one's
/// copy without seeing it realizes the theorem itself and so adopts that copy. A module that sees the adopter finds the
/// adopted copy, not one an unrelated module built just before it, and realizes nothing: its export is the one a build
/// of its own closure makes.
#[test]
fn repeated_realization_resolves_to_the_seen_theorem() {
    let importer = "CompPoly.Bivariate.Kronecker";
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/repeated_realization_base.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/repeated_realization_producer1.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/repeated_realization_hider.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("../fixtures/repeated_realization_adopter.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation.ApproximantBasis", include_str!("../fixtures/repeated_realization_producer3.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation.Hybrid", include_str!("../fixtures/repeated_realization_producer2.lean")),
        (importer, include_str!("../fixtures/repeated_realization_importer.lean")),
        ("CompPoly", include_str!("../fixtures/repeated_realization_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    for row in rows(&out) {
        assert_eq!((&row["status"], &row["compatible"]), (&serde_json::json!("built"), &serde_json::json!(true)), "{row}\n{stderr}");
    }
    let messages = std::fs::read_to_string(out.join(format!("{importer}.messages"))).unwrap();
    assert!(messages.contains("repeatedRealizationImporter") && !messages.contains("congr_simp"), "{messages}");
}

#[test]
fn functional_induction_of_imported_recursion() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/fun_induction_producer.lean")),
        ("CompPoly", include_str!("../fixtures/fun_induction_importer.lean")),
    ]);
}

/// A module restored from another lane's checkpoint keeps its recursive functions' equation information: an importer
/// derives their functional induction principles as in a build that elaborated them.
#[test]
fn restored_module_keeps_functional_induction() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/fun_induction_producer.lean")),
        ("CompPoly", include_str!("../fixtures/fun_induction_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    let stderr = run_build(&project, &first, "CompPoly.Bivariate.Bytes", &[("LEAP_BUILD_STRIPE", "1/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())]);
    assert_eq!(statuses(&first, &stderr), ["CompPoly.Bivariate.Bytes"]);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[("LEAP_BUILD_STRIPE", "0/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints)]);
    assert_eq!(statuses(&second, &stderr), ["CompPoly"], "Bytes is restored, not elaborated");
}

/// `#check` of a realized equation lemma prints the lemma its environment saw, though the command goes back from that
/// environment before the message is reported, with the scoped notation of the `open … in` it was logged under.
#[test]
fn messages_print_realized_constants_of_their_environment() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/realized_equation_messages.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/realized_equation_messages.messages"));
}

/// The splitter of a matcher Lean code made and compiled (a linear `BEq`'s `match_on_same_ctor`) compiles in that
/// matcher's realization environment.
#[test]
fn linear_beq_splitter_compiles() {
    check_project(&[("CompPoly", include_str!("../fixtures/linear_beq_splitter.lean"))]);
}

/// `set_option genSizeOfSpec false` keeps the `SizeOf` instance and leaves out the constructors' `sizeOf_spec`
/// theorems, as stock's `mkSizeOfInstances` does.
#[test]
fn size_of_spec_theorems_follow_gen_size_of_spec() {
    check_project(&[("CompPoly", include_str!("../fixtures/size_of_spec_option.lean"))]);
}

/// Lean's `grind norm` handler and the native `simp` attribute make a preprocessed or inverted statement's auxiliary
/// lemma as stock does: Lean code's lemmas are the module's, the two share the lemma cache, and each names its new
/// lemmas past those the other made.
#[test]
fn grind_and_simp_share_aux_lemmas() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/inverted_aux_lemmas.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/inverted_aux_lemmas.messages"));
}

/// An instance's generated name elaborates its type as the declaration does, on the command's name generator.
#[test]
fn instance_name_private_matcher() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_name_private_matcher.lean"))]);
}

/// `SizeOf`'s auxiliary lemmas recurse under `withIncRecDepth`, and their recursion limit is not prefixed as a failure
/// to generate the instance.
#[test]
fn size_of_aux_lemma_counts_recursion_depth() {
    check_project(&[("CompPoly", include_str!("../fixtures/size_of_aux_lemma_rec_depth.lean"))]);
}

/// An inductive predicate whose type is a definition of a proposition-valued function has no `noConfusionType`.
#[test]
fn prop_former_inductive_has_no_no_confusion() {
    check_project(&[("CompPoly", include_str!("../fixtures/prop_former_inductive_no_confusion.lean"))]);
}

/// Equation statements are made under the options of the caller that first asks for them, with only the equation
/// options reset (`withEqnOptions`); their proofs under the definition's options.
#[test]
fn eqn_statements_use_caller_options() {
    check_project(&[("CompPoly", include_str!("../fixtures/eqn_statement_caller_options.lean"))]);
}

/// `reduceCtorEq` reads literals of a type that reduces to `Int` as `Int` constructors.
#[test]
fn ctor_eq_reads_literals_of_a_reduced_type() {
    check_project(&[("CompPoly", include_str!("../fixtures/ctor_eq_literal_reduced_type.lean"))]);
}

/// A realization Lean code asks for reports its messages at the caller's reference.
#[test]
fn realization_messages_at_caller_reference() {
    check_project(&[("Aeneas", include_str!("../fixtures/realization_message_reference.lean"))]);
}

/// A `partial_fixpoint` monotonicity term is elaborated without the definition's parameters in context.
#[test]
fn partial_fixpoint_hint_outside_parameters() {
    check_project(&[("CompPoly", include_str!("../fixtures/partial_fixpoint_hint_context.lean"))]);
}

/// Each guarded check can render its saved matcher before the next check reuses its name.
#[test]
fn guarded_checks_reuse_matcher_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/guarded_check_matchers.lean"))]);
}

/// The existential form of a coinductive predicate's functor is traced under `trace.Meta.MkIffOfInductiveProp`.
#[test]
fn mk_iff_of_inductive_prop_traces() {
    check_project(&[("CompPoly", include_str!("../fixtures/mk_iff_traces.lean"))]);
}

/// An `#eval`'s matcher is gone with the environment `#eval` goes back from: the next `#eval` makes its own under the
/// same name.
#[test]
fn eval_matcher_reuse() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_matcher_reuse.lean"))]);
}

/// Constants Lean code copies from a branch with `Environment.replayConsts` keep their realizations' records
/// (`congrKindsExt`'s argument kinds of a congruence theorem) in the export, as `replayKernel` replays them.
#[test]
fn replayed_constants_keep_realization_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/replayed_realization_records.lean"))]);
}

/// An importer's Lean code finds a build module's definitions by well-founded recursion in `WF.eqnInfoExt`, private
/// ones included, with their clique, non-recursive definition, argument packer and fixed parameters.
#[test]
fn imported_wf_eqn_info() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/wf_eqn_info_a.lean")),
        ("CompPoly", include_str!("../fixtures/wf_eqn_info_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("half: #[wfHalf] wfHalf #[#[n]] 0 []"), "{messages}");
    assert!(messages.contains("down: #[_private.CompPoly.Data.Bytes.Bias.0.wfDown] _private.CompPoly.Data.Bytes.Bias.0.wfDown #[#[n]] 1 []"), "{messages}");
}

/// Lean code's `mkEmptyEnvironment` (Duper's `main` builds its problem's environment from it) is the engine's
/// environment of no imports: declarations added to it, and Lean code run over it, see them.
/// `SizeOf` of a structure with a private constructor over a private structure's field, and of an inductive with
/// private constructors, in a module: the spec theorems' statements and proofs agree.
#[test]
fn size_of_specs_of_private_constructors() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/size_of_private_ctor.lean"))]);
}

/// A module that realizes a reserved name another module of the build already holds, behind a private import it
/// cannot see, lists the realization among its own constants, as stock's own realization of it is.
#[test]
fn hidden_realization_is_the_realizers_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/adopted_realization_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/adopted_realization_middle.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/adopted_realization_last.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/adopted_realization_hidden.lean")),
        ("CompPoly", include_str!("../fixtures/adopted_realization_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("CompPoly.Data.Classes.LawfulBEq: true"), "{messages}");
    assert!(messages.contains("CompPoly.Multilinear.Unique: true"), "{messages}");
}

/// An importer's Lean code finds a build module's `partial_fixpoint` definition in `PartialFixpoint.eqnInfoExt`, with
/// its clique, packed non-recursive definition and fixed parameters.
#[test]
fn imported_partial_fixpoint_eqn_info() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/pf_eqn_info_a.lean")),
        ("CompPoly", include_str!("../fixtures/pf_eqn_info_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("pf: [pfLoop] pfLoop 1 1 []"), "{messages}");
}

/// `fun_induction` of a private function defined by structural recursion through a nested inductive (a list of a
/// structure of the type), in a module, as of a public one.
#[test]
fn private_nested_structural_fun_induction() {
    check_project(&[("CompPoly", include_str!("../fixtures/funind_private_nested.lean"))]);
}

/// Two modules that realize a function's match congruence equations (`fun_induction`) independently name the
/// auxiliary sparse `casesOn` their realizations make each under their own module, so that an importer of both has
/// no two declarations of one name.
#[test]
fn diamond_realizations_keep_auxiliary_names_apart() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/sparse_diamond_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/sparse_diamond_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/sparse_diamond_c.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_diamond_root.lean")),
    ]);
}

/// An exposed definition's equation, whose statement takes an instance its module imports only privately (re-synthesized
/// in a theorem's proof), is proved in the realization's exporting environment: `rfl` fails there, so the equation is
/// no `rfl` theorem to validate against the public view.
#[test]
fn equations_of_exposed_definitions_are_proved_in_the_public_view() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/private_instance_eqn_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/private_instance_eqn_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/private_instance_eqn_c.lean")),
        ("CompPoly", include_str!("../fixtures/private_instance_eqn_root.lean")),
    ]);
}

/// Cross-module `.eq_def` and `.fixpoint_induct` realizations for `partial_fixpoint` definitions
/// with non-prefix fixed parameters and mutual cliques read `PartialFixpoint.eqnInfoExt`, in an importer the lanes
/// build in a process of its own, from the defining module's artifact.
#[test]
fn imported_partial_fixpoint_eq_def_non_prefix_and_mutual() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/pf_eq_def_a.lean")),
        ("CompPoly", include_str!("../fixtures/pf_eq_def_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 2, "{stderr}");
}

/// In a module file, a `congr_simp` theorem the flexible linter's `simp` realizes after the command, in a tactic's
/// saved context (the proof's, not exporting), is exported with its theorem, as stock exports it, not as an axiom.
#[test]
fn linter_realized_congr_simp_is_a_theorem() {
    check_project(&[("CompPoly", include_str!("../fixtures/flexible_linter_congr_simp.lean"))]);
}

/// A match splitter this module realizes for an imported function, with a sparse `casesOn` of its own: the sparse
/// `casesOn` is recorded reducible in this module, as stock records it.
#[test]
fn a_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_user.lean")),
    ]);
}

/// The same in module files: a private theorem unfolds a function imported with `import all`, and the sparse `casesOn`
/// of its realized splitter, private to this module, is recorded reducible here.
#[test]
fn a_private_proof_s_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_module_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_module_user.lean")),
    ]);
}

/// Lean code's auxiliary lemmas are local to the theorem body that makes them (`auxLemmasExt` is
/// `asyncMode := .local`): a second theorem doing the same makes its own.
#[test]
fn lean_code_s_aux_lemmas_are_local_to_each_theorem_body() {
    check_project(&[("CompPoly", include_str!("../fixtures/aux_lemma_branch_local.lean"))]);
}

/// A realization the native elaborator replays after Lean code's `evalExpr` added its `_tmp` to the environment after
/// import (`importEnv?`) and went back extends the declaration's constants epoch, not that dropped branch: the constants
/// Lean code added before stay in view of the declaration and the kernel.
#[test]
fn replay_after_eval_in_import_env() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_import_env_replay.lean"))]);
}

/// A realization sees the realization contexts of the constants enabled before its own: the unfolding equation of the
/// first function of a mutual block cannot realize the second's `congr_simp`, which stock then realizes nowhere here.
#[test]
fn a_realization_sees_only_the_contexts_enabled_before_its_constant() {
    check_project(&[("CompPoly", include_str!("../fixtures/realization_context_order.lean"))]);
}

/// The splitter of an overlapping match (a constructor of the second argument, then a catch-all destructuring the
/// first), realized for an imported function in a private theorem after `cases`: its sparse `casesOn` is recorded
/// reducible in this module, as stock records it.
#[test]
fn an_overlapping_match_s_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_overlap_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_overlap_user.lean")),
    ]);
}

/// The splitter of a well-founded function's match with an equation hypothesis and an overlapping catch-all, realized
/// for the imported function by a public theorem's `simp only`: its sparse `casesOn` is recorded reducible here.
#[test]
fn a_well_founded_match_s_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_wf_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_wf_user.lean")),
    ]);
}

/// `unfold` of a non-recursive definition whose `eq_def` an earlier theorem's proof realized delta-expands it, as Lean's
/// `getUnfoldEqnFor?` finds no `eq_def` on this branch.
#[test]
fn unfold_does_not_take_an_eq_def_another_proof_realized() {
    check_project(&[("CompPoly", include_str!("../fixtures/unfold_eq_def_other_branch.lean"))]);
}

/// A mutual clique's `induct` principles and a structural function's `eq_def` are realized for the clique's first
/// function, whose realization context sees the others' (`projectMutualInduct`, structural `mkUnfoldEq`).
#[test]
fn a_clique_s_functional_induction_is_realized_for_its_first_function() {
    check_project(&[("CompPoly", include_str!("../fixtures/funind_clique_realization_owner.lean"))]);
}

/// The unfolding theorem realized inside a numbered equation keeps its own visibility when
/// publication waits for the private proof's pending matcher auxiliaries.
#[test]
fn nested_realization_keeps_its_export_form() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_realization_export.lean"))]);
}

/// `fun_induction` and `fun_cases` of a `module`'s public definitions whose bodies are not exposed, one well-founded
/// recursive: the realization's environment does not export, as the definitions were added in, so the principles are
/// derived from the bodies the module sees.
#[test]
fn unexposed_module_definitions_fun_induction() {
    check_project(&[("CompPoly", include_str!("../fixtures/funind_unexposed_module.lean"))]);
}

/// A congruence theorem two proofs of a module realize is one of its constants, with one `exportedAxiomsExt` entry, as
/// stock exports it.
#[test]
fn a_constant_realized_twice_has_one_exported_axioms_entry() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/exported_axioms_twice_a.lean")),
        ("CompPoly", include_str!("../fixtures/exported_axioms_twice_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("names 1, constants 1, axiom entries 1"), "{messages}");
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=2 resumed=0 "), "{log}");
    let from_readers = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    assert_eq!(messages, from_readers, "{log}");
}

/// The splitter an attribute realizes after its definition compiles (`@[grind]`'s equations of an overlapping match)
/// compiles, as within stock's realization, and code that uses it compiles.
#[test]
fn attribute_realized_splitter_compiles() {
    check_project(&[("CompPoly", include_str!("../fixtures/attr_realized_splitter.lean"))]);
}

/// A definition realizes a congruence theorem whose first installation is hidden behind a private import.
/// Its importer sees the theorem as an axiom, but exports its dependencies from the visible holder's entries.
#[test]
fn exported_axioms_use_the_visible_realization() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/repeated_realization_base.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/repeated_realization_producer3.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/repeated_realization_hider.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("../fixtures/exported_axioms_holder.lean")),
        ("CompPoly.Bivariate.Kronecker", include_str!("../fixtures/exported_axioms_use.lean")),
        ("CompPoly", include_str!("../fixtures/exported_axioms_root.lean")),
    ]);
    for module in ["CompPoly.Bivariate.Kronecker", "CompPoly"] {
        let messages = std::fs::read_to_string(project.0.join(format!("out/{module}.messages"))).unwrap();
        assert!(messages.contains("axiomProbe") && !messages.contains("congr_simp"), "{messages}");
    }
}

/// An importer can realize both forms of induction using the recursion metadata
/// of definitions restored before the importing file begins.
#[test]
fn imported_recursion_keeps_induction_principles() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/imported_induct_source.lean")),
        ("CompPoly", include_str!("../fixtures/imported_induct_use.lean")),
    ]);
}

/// `@[method_specs]` (used by `deriving BEq` and `deriving Ord`) is recorded and restored across modules so
/// downstream modules can realize `inst.op_spec` theorems and rewrite with `reduceBEq`.
#[test]
fn imported_method_specs_realizes_across_modules() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/imported_method_specs_source.lean")),
        ("CompPoly", include_str!("../fixtures/imported_method_specs_use.lean")),
    ]);
}

/// A module restored from another lane's checkpoint keeps its `@[method_specs]` records so importers can realize
/// `inst.op_spec` theorems and use `reduceBEq` without re-elaborating the producer.
#[test]
fn restored_module_keeps_method_specs() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/imported_method_specs_source.lean")),
        ("CompPoly", include_str!("../fixtures/imported_method_specs_use.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    let stderr = run_build(&project, &first, "CompPoly.Data.Bytes.Bias", &[
        ("LEAP_BUILD_STRIPE", "1/2".into()),
        ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone()),
    ]);
    assert_eq!(statuses(&first, &stderr), ["CompPoly.Data.Bytes.Bias"]);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[
        ("LEAP_BUILD_STRIPE", "0/2".into()),
        ("LEAP_BUILD_CHECKPOINTS", checkpoints),
    ]);
    assert_eq!(statuses(&second, &stderr), ["CompPoly"], "Bias is restored from checkpoint, not re-elaborated");
}

/// A declaration's type can have its own auxiliaries. An attribute can also
/// generate new declarations using the proof. Check the owner, readers,
/// kernel and frontend linters together across both ordering boundaries.
#[test]
fn shared_proof_versions_match_owner_messages_and_checked_output() {
    let source = include_str!("../fixtures/published_proofs.lean");
    let project = fixture(&[("CompPoly", source)]);
    let owner = project.0.join("owner");
    let workers = project.0.join("readers");
    let run = |out: &std::path::Path, width: &str| {
        let stderr = run_build(&project, out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert_eq!(statuses(out, &stderr), ["CompPoly"], "{stderr}");
        (stderr, rows(out).remove(0))
    };
    let (_, reference) = run(&owner, "0");
    let (stderr, actual) = run(&workers, "2");
    for key in ["irCompatible", "irDifference"] {
        assert_eq!(actual[key], reference[key], "{key}: {stderr}");
    }
    assert!(stderr.contains("proof reader: completed=15 "), "{stderr}");
    let messages = |out: &std::path::Path| std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let expected = messages(&owner);
    assert!(expected.contains("from the proof"), "{expected}");
    assert_eq!(expected.matches("is not explicitly referenced").count(), 1, "{expected}");
    assert_eq!(messages(&workers), expected);
    for filename in ["CompPoly.jsonl", "CompPoly.bin"] {
        let a = std::fs::read(owner.join(filename)).unwrap();
        let b = std::fs::read(workers.join(filename)).unwrap();
        if a != b {
            let at = a.iter().zip(b.iter()).position(|(x, y)| x != y).unwrap_or(a.len());
            panic!("different {filename} from byte {at} out of {} and {}: {stderr}", a.len(), b.len());
        }
    }
    assert_eq!(actual["selfDigests"], reference["selfDigests"]);
}

/// A proof can run user-defined metaprograms. Its writes are visible
/// exactly once, including through an explicit demand for the proof.
#[test]
fn a_proof_with_an_initialized_reference_finishes_on_the_owner() {
    let source = r#"import Lean
open Lean Elab Tactic

initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "observeProof" : tactic => do
  observations.modify (· + 1)
  logInfo "observed proof"

elab "checkedType " n:ident : term => do
  let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
  if info.value.hasSorry then throwError "missing proof in the next header"
  return info.type
"#;
    let use_proof = r#"import Aeneas
open Lean Elab Command

theorem beforeEffect : True := by trivial
theorem effectful : True := by
  observeProof
  exact beforeEffect
theorem afterEffect (p : True) : checkedType effectful := p

run_cmd do
  let .thmInfo info ← getConstInfo `effectful | throwError "expected theorem"
  if info.value.hasSorry then throwError "missing proof"
  logInfo m!"observations {← observations.get}"
"#;
    let files = [("Aeneas", source), ("AeneasMeta", use_proof)];
    let project = fixture(&files);
    let uses = |path: &std::path::Path| {
        std::fs::read_to_string(path.join("AeneasMeta.jsonl")).unwrap().lines()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
            .filter(|record| record.get("extraModUse").is_some()).collect::<Vec<_>>()
    };
    let expected = uses(&scratch().join("fixture-stock").join(stock_key(&project, &files)));
    let run = |width: &str| {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("observations 1"), "{messages}");
        assert_eq!(messages.matches("observed proof").count(), 1, "{messages}");
        if width == "2" { assert!(log.contains("command reader retired: initialized reference write"), "{log}"); }
        let actual = uses(&out);
        assert_eq!(actual, expected, "proof readers {width}");
        (messages, row["selfDigests"].clone())
    };
    assert_eq!(run("0"), run("2"));
}

/// An initialized reference can hold expressions from a native lookup.
/// After an owner update the next proof must read those same Lean terms.
#[test]
fn proof_readers_resume_after_owner_caches_terms() {
    let source = r#"import Lean
open Lean Elab Tactic

initialize cachedTypes : IO.Ref (Array Expr) ← IO.mkRef #[]

elab "checkCached " n:ident : tactic => do
  let some type := (← cachedTypes.get).back? | throwError "empty cache"
  unless type == (← getConstInfo n.getId).type do throwError "different cached type"
  evalTactic (← `(tactic| trivial))
"#;
    let use_cache = r#"import Aeneas
open Lean Elab Command

theorem beforeCache : True := by trivial
run_cmd do
  let type := (← getConstInfo ``List.map).type
  cachedTypes.modify (·.push type)
theorem firstRead : True := by checkCached List.map
run_cmd do
  let type := (← getConstInfo ``Nat.add).type
  cachedTypes.modify (·.push type)
theorem secondRead : True := by checkCached Nat.add
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_cache)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=3 resumed=0 "), "{log}");
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
    assert_eq!(row["status"], "built", "{row}\n{log}");
    for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
        assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
    }
}

/// A declaration attribute can use the proof immediately, including the
/// matchers that were created inside the theorem's asynchronous branch.
#[test]
fn an_attribute_sees_the_proofs_nested_declarations() {
    let source = r#"import Lean
open Lean

syntax (name := check_nested) "check_nested" : attr

initialize registerBuiltinAttribute {
  name := `check_nested
  descr := "read a matcher's declaration from the proof"
  add := fun decl _ _ => do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    let mut found := false
    for name in info.value.getUsedConstants do
      if (privateToUserName decl).isPrefixOf (privateToUserName name) then
        let _ ← getConstInfo name
        if (← Meta.getMatcherInfo? name).isSome then
          found := true
    unless found do throwError "missing matcher metadata"
}
"#;
    let use_attr = r#"import Aeneas

@[check_nested] theorem casesNat (n : Nat) : n = n :=
  match n with
  | 0 => rfl
  | k+1 => congrArg Nat.succ (Eq.refl k)

@[check_nested] private theorem casesBool (b : Bool) : b = b :=
  match b with
  | true => rfl
  | false => rfl
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_attr)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=2 resumed=0 "), "{log}");
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
    assert_eq!(row["status"], "built", "{row}\n{log}");
    for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
        assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
    }
}

/// A tactic can catch an immediate kernel refusal. The branch keeps
/// the preliminary declaration while the kernel retains its axiom.
#[test]
fn an_interrupted_proof_keeps_the_checked_auxiliary() {
    let source = r#"import Lean
open Lean Elab Tactic

elab "refuseAux" : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `bad
  let check : CoreM Unit := do
    let returned ← try
      withOptions (Elab.async.set · false) do
        addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkNatLit 0 })
      pure true
    catch _ => pure false
    if returned then throwError "accepted invalid declaration"
    unless (← getEnv).contains name do throwError "missing preliminary constant"
  liftM check
"#;
    let use_aux = r#"import Aeneas
open Lean

theorem catches : True := by
  refuseAux
  trivial

run_meta do
  let some (.axiomInfo _) := (← getEnv).toKernelEnv.find? `catches.bad
    | throwError "missing checked axiom"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_aux)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=0 resumed=1 "), "{log}");
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
    assert_eq!(row["status"], "built", "{row}\n{log}");
    for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
        assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
    }
}

/// A proof first requests a congruence theorem. An attribute on its
/// statement then requests the same name on the main branch.
#[test]
fn an_attribute_promotes_a_realization_read_from_a_proof() {
    let source = r#"module
public import Init
public section

namespace CheckedIndex

def descend (n : Nat) (i : Nat) (_h : i < n) : Nat :=
  if step : i + 1 < n then descend n (i + 1) step else n
termination_by n - i
decreasing_by exact Nat.sub_succ_lt_self _ _ _h

@[simp, grind =]
theorem descend_eq (n i : Nat) (h : i < n) : descend n i h = n := by
  induction i, h using descend.induct with
  | case1 i h step ih =>
    unfold descend
    simp [step, ih]
  | case2 i h step =>
    unfold descend
    simp [step]

end CheckedIndex
"#;
    let project = check_project(&[("CompPoly", source)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=1 resumed=0 "), "{log}");
    assert_eq!(statuses(&out, &log), ["CompPoly"], "{log}");
    let expected = rows(&project.0.join("out")).remove(0);
    let actual = rows(&out).remove(0);
    assert_eq!(actual["selfDigests"], expected["selfDigests"], "{log}");
}

/// A macro can leave exactly one theorem or introduce declarations that
/// need to finish together. The syntax before expansion is only a hint.
#[test]
fn proof_admission_checks_macro_expansions() {
    let source = r#"import Lean
open Lean Parser Command

syntax (name := claim) declModifiers group("claim " declId ppIndent(declSig) declVal) : command
@[macro «claim»] def expandClaim : Macro := fun stx => do
  let stx := stx.modifyArg 1 fun stx =>
    let stx := stx.modifyArg 0 (mkAtomFrom · "theorem" (canonical := true))
    stx.setKind ``Parser.Command.theorem
  pure <| stx.setKind ``Parser.Command.declaration

syntax (name := pairCmd) declModifiers group("pairOf " declId ppIndent(declSig) declVal) : command
macro_rules
  | `(pairOf $n:ident : $ty := $t) => `(theorem $n : $ty := helper where helper : $ty := $t)

open Lean.Elab.Command
initialize claims : StatefulLinter Nat Unit ←
  registerStatefulLinter (init := 0) (τ := Unit)
    (post := fun stx n _ _ _ => pure (if stx.isOfKind ``«claim» then n+1 else n))

def visitedClaims : CommandElabM Nat := do
  let prev ← prevLinterStatesTask (← get).prevLinterStates
  return claims.prevState prev.get

syntax (name := observeCmd) declModifiers group("observeAs " declId ppIndent(declSig) declVal) : command
@[command_elab observeCmd] def observeDeclared : CommandElab := fun _ => do
  logInfo m!"elaborator saw {← visitedClaims} claims"

syntax (name := reportCmd) declModifiers group("reportAs " declId ppIndent(declSig) declVal) : command
macro_rules
  | `(reportAs $_:ident : $_ := $_) => `(run_cmd do logInfo m!"macro saw {← visitedClaims} claims")
"#;
    let use_macro = r#"import Aeneas

claim one : True := by trivial
claim two : True := one
observeAs seen : True := two
pairOf three : True := two
claim four : True := three
reportAs again : True := four
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", use_macro)]);
    let run = |width: &str| {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        if width == "2" { assert!(log.contains("proof reader: completed=3 resumed=0 "), "{log}"); }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("elaborator saw 2 claims"), "{messages}");
        assert!(messages.contains("macro saw 3 claims"), "{messages}");
        (messages, row["selfDigests"].clone(), std::fs::read(out.join("AeneasMeta.jsonl")).unwrap())
    };
    assert_eq!(run("0"), run("2"));
}

/// An attribute can submit a synchronous check against both a preceding
/// proof's auxiliaries and the declaration receiving the attribute.
#[test]
fn an_attribute_can_check_against_the_current_proof() {
    let source = r#"import Lean
open Lean Parser Command

syntax (name := claim) declModifiers group("claim " declId ppIndent(declSig) declVal) : command
@[macro «claim»] def expandClaim : Macro := fun stx => do
  let stx := stx.modifyArg 1 fun stx =>
    let stx := stx.modifyArg 0 (mkAtomFrom · "theorem" (canonical := true))
    stx.setKind ``Parser.Command.theorem
  pure <| stx.setKind ``Parser.Command.declaration

syntax (name := mirror) "mirror" : attr

initialize registerBuiltinAttribute {
  name := `mirror
  descr := "check a theorem derived from this one"
  add := fun decl _ _ => do
    let .thmInfo info ← getConstInfo decl | throwError "expected theorem"
    let thm := { info with name := decl ++ `copy, value := info.value }
    withOptions (Elab.async.set · false) do
      addDecl (.thmDecl thm)
      addDecl (.thmDecl { thm with name := decl ++ `aliasOf, value := mkConst decl })
}
"#;
    let use_attr = r#"import Aeneas

private claim earlier (n : Nat) : n = n :=
  match n with
  | 0 => rfl
  | k+1 => congrArg Nat.succ (Eq.refl k)

@[mirror] claim outer (n : Nat) : n = n := earlier n
theorem afterCopy (n : Nat) : n = n := (outer.copy n).trans (outer.aliasOf n)
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_attr)]);
    for width in ["1", "2"] {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert!(log.contains("proof reader: completed=3 resumed=0 "), "{log}");
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
            assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
        }
    }
}

/// A lookup below a pending theorem's namespace can wait on an
/// interrupted proof just as a lookup of the full constant can.
#[test]
fn interrupted_proof_resolves_nested_lookups() {
    let source = r#"import Lean
open Lean Elab Tactic

initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "recordObservation" : tactic => do
  observations.modify (· + 1)

elab "probeNested " n:ident : term => do
  if (← getEnv).contains (n.getId ++ `missing) then throwError "unexpected auxiliary"
  let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
  if info.value.hasSorry then throwError "unresolved proof"
  return info.type
"#;
    let use_proof = r#"import Aeneas
open Lean

theorem observed : 1 = 1 := by
  recordObservation
  rfl
theorem consumer : probeNested observed := observed.symm

run_cmd do
  unless (← observations.get) == 1 do throwError "proof effect count"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("resumed=1 ") || log.contains("resumed=2 "), "{log}");
}

/// A proof requested before the end of its command sequence can ask
/// the kernel to check an auxiliary built from an earlier theorem.
#[test]
fn interrupted_proof_checks_against_earlier_pending_declarations() {
    let source = r#"import Lean
open Lean Elab Tactic

elab "checkEarlier " n:ident : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `checked
  let check : CoreM Unit := withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst n.getId })
  liftM check

elab "readChecked " n:ident : term => do
  let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
  if info.value.hasSorry then throwError "missing checked proof"
  return info.type
"#;
    let use_proof = r#"import Aeneas
open Lean

theorem earlier : True := by
  have : 1 + 1 = 2 := by decide
  trivial
theorem dependent : True := by
  checkEarlier earlier
  exact earlier
theorem demand : readChecked dependent := dependent

run_meta do
  let some (.thmInfo _) := (← getEnv).toKernelEnv.find? `dependent.checked
    | throwError "missing checked theorem"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("resumed=1 ") || log.contains("resumed=2 ") || log.contains("resumed=3 "), "{log}");
}

/// An immediate kernel operation in the next header reads the checked
/// prefix even if it never asked for a theorem's value.
#[test]
fn an_immediate_kernel_check_in_a_header_sees_the_proof_prefix() {
    let source = r#"import Lean
open Lean Elab

elab "checkStatement " n:ident : term => do
  let check : CoreM Unit := withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name := `checked, levelParams := [], type := mkConst ``True, value := mkConst n.getId })
  liftM check
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas

theorem earlier : True := by
  have : 1 + 1 = 2 := by decide
  trivial
theorem consumer : checkStatement earlier := earlier
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("proof reader: completed="), "{log}");
}

/// A realization can read a proof from a declaration-time environment.
/// Completing that proof belongs to the enclosing module, even when
/// the first demand comes from the saved context.
#[test]
fn frozen_lookup_of_an_interrupted_proof() {
    let source = r#"import Lean
open Lean Elab Tactic

deriving instance TypeName for Nat
initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "observeProof" : tactic => do
  observations.modify (· + 1)

elab "checkInContext " n:ident : term => do
  let env ← (← getEnv).enableRealizationsForConst (← getOptions) n.getId
  let checked ← withEnv env do
    Meta.realizeValue n.getId (0 : Nat) do
      let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
      if info.value.hasSorry then throwError "unresolved proof"
      return (1 : Nat)
  unless checked == 1 do throwError "missing result"
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas
open Lean

theorem earlier : True := by
  observeProof
  trivial
theorem consumer : checkInContext earlier := earlier

run_cmd do
  unless (← observations.get) == 1 do throwError "proof effect count"
  unless (← getEnv).contains `earlier do throwError "lost proof"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("resumed=1 ") || log.contains("resumed=2 "), "{log}");
}

/// A speculative header checks both the earlier theorem and a helper
/// produced by its proof, rolls back, then needs the same prefix again.
/// Neither the previous command's records nor its checks belong to the header.
#[test]
fn restoring_a_header_keeps_the_earlier_proofs_checked_branch() {
    let source = r#"import Lean
open Lean Elab Tactic

elab "makeHelper" : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `helper
  let check : CoreM Unit := do
    addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
  liftM check
  closeMainGoalUsing `makeHelper fun _ _ => pure (mkConst name)

elab "checkBacktracked " n:ident : term => do
  let check : CoreM Unit := withOptions (Elab.async.set · false) do
    for (name, value) in [(`checkHelper, n.getId ++ `helper), (`checkProof, n.getId)] do
      addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst value })
  let saved ← Term.saveState
  liftM check
  saved.restore
  liftM check
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas

theorem earlier : True := by makeHelper
theorem consumer : checkBacktracked earlier := earlier
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("proof reader: completed="), "{log}");
}

/// An initialized reference belongs to the whole runtime. A write in a
/// saved context still follows the effects of earlier source commands,
/// including a theorem that is absent from that context.
#[test]
fn an_owner_write_in_a_saved_scope_resumes_the_proof_queue_in_order() {
    let source = r#"import Lean
open Lean Elab Tactic

deriving instance TypeName for Nat
initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "writeProof" : tactic => do
  observations.modify (· * 10 + 1)

elab "writeInContext " n:ident : term => do
  let _ ← Meta.realizeValue n.getId (0 : Nat) do
    if (← getEnv).contains `earlier then throwError "expected the saved environment"
    if let .ok _ := Kernel.check (← getEnv) {} (mkConst `earlier) then
      throwError "kernel accepted a theorem from another branch"
    observations.modify (· * 10 + 2)
    return (3 : Nat)
  let .ok _ := Kernel.check (← getEnv) {} (mkConst `earlier)
    | throwError "missing theorem in the current environment"
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas
open Lean

def anchor := 1
theorem earlier (n : Nat) : True := by
  have h : 37 + 5 = 42 := by decide
  writeProof
  match n with
  | 0 => trivial
  | _ + 1 => trivial
theorem consumer : writeInContext anchor := earlier 0

run_cmd do logInfo m!"observations {← observations.get}"
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    for width in ["0", "2"] {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("observations 12"), "{width}: {messages}");
        if width == "2" { assert!(log.contains("resumed=1 ") || log.contains("resumed=2 "), "{log}"); }
    }
}

/// Checking a native tactic in a later signature demands the earlier
/// installations even when the tactic never unfolds the theorem.
#[test]
fn a_native_kernel_check_in_a_header_sees_the_proof_prefix() {
    let source = r#"import Lean

theorem p0 : 0 < 1 := by
  have h : 2 ^ 10 = (1024 : Nat) := by decide
  exact Nat.zero_lt_succ 0
theorem consumer : (fun (_ : (⟨0, p0⟩ : Fin 1) = ⟨0, p0⟩) => True) (by decide +kernel) := trivial
"#;
    let project = check_project(&[("Aeneas", source)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas"], "{log}");
    assert!(log.contains("proof reader: completed="), "{log}");
}

/// Functional induction and `mutual_induct` on recursive functions defined in a dependency package
/// resolve through the dependency snapshot's lazy `set-data.bin` (`LSDT0002`) recursion index,
/// matching stock Lean.
#[test]
fn dependency_set_functional_and_mutual_induction() {
    use std::fs;
    let fixture = Project::temporary("dep_set_fun_ind");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let dep_src = r#"def depWf (n : Nat) : Nat :=
  if h : n < 2 then n else depWf (n - 2) + 1
termination_by n

def depStruct : List Nat → Nat
  | [] => 0
  | x :: xs => x + depStruct xs

mutual
  def depEven : Nat → Bool
    | 0 => true
    | n + 1 => depOdd n

  def depOdd : Nat → Bool
    | 0 => false
    | n + 1 => depEven n
end
"#;
    let app_src = r#"import Dep

theorem depWf_self (n : Nat) : depWf n = depWf n := by
  fun_induction depWf n <;> rfl

theorem depStruct_self (xs : List Nat) : depStruct xs = depStruct xs := by
  fun_induction depStruct xs <;> rfl

theorem depEven_mutual_self :
    (∀ n, depEven n = depEven n) ∧ (∀ n, depOdd n = depOdd n) :=
  depEven.mutual_induct
    (motive_1 := fun n => depEven n = depEven n)
    (motive_2 := fun n => depOdd n = depOdd n)
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)

theorem depEven_mutual_unfold_self :
    (∀ n, depEven n = depEven n) ∧ (∀ n, depOdd n = depOdd n) :=
  depEven.mutual_induct_unfolding
    (motive_1 := fun n r => depEven n = r)
    (motive_2 := fun n r => depOdd n = r)
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
"#;
    let seed_app_src = "import Dep\ndef seed : Nat := 0\n";
    let dep_lakefile = "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \"packages/dep\"\n[[lean_lib]]\nname = \"App\"\n";

    for (name, bin) in [("stock", elan.join("toolchains").join(toolchain).join("bin/lake")), ("leap", leap)] {
        let workspace = root.join(name);
        fs::create_dir_all(workspace.join("packages/dep")).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep/lakefile.toml", dep_lakefile),
            ("packages/dep/Dep.lean", dep_src),
            ("App.lean", if name == "leap" { seed_app_src } else { app_src }),
        ] {
            fs::write(workspace.join(path), source).unwrap();
        }
        let run_app = || {
            let mut command = Command::new(&bin);
            if name == "leap" {
                command.env("HOME", &leap_home).env("ELAN_HOME", &elan);
            }
            command.current_dir(&workspace).args(["build", "App"]).env("LAKE_NO_CACHE", "1")
                .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE");
            run_fixture_command(&mut command)
        };
        let first = run_app();
        assert!(
            first.status.success(),
            "{name} (first):\n{}\n{}",
            String::from_utf8_lossy(&first.stdout),
            String::from_utf8_lossy(&first.stderr),
        );
        if name == "leap" {
            // Second build: overwrite App.lean with the induction theorems so App is elaborated
            // over the cached `Dep` dependency snapshot (`BaseRecEqnIndex` from `set-data.bin`),
            // not the cold same-process build.
            fs::write(workspace.join("App.lean"), app_src).unwrap();
            let second = run_app();
            let second_log = format!(
                "{}\n{}",
                String::from_utf8_lossy(&second.stdout),
                String::from_utf8_lossy(&second.stderr),
            );
            assert!(second.status.success(), "leap (cached dep set):\n{second_log}");
            assert!(
                second_log.contains("Dependencies cached (1 module).")
                    && !second_log.contains("Building dependency set"),
                "expected second build to reuse the cached Dep dependency set:\n{second_log}",
            );
            let status_rows = rows(&workspace.join(".lake/leap/build"));
            let app_row = status_rows
                .iter()
                .find(|r| r["module"] == "App")
                .unwrap_or_else(|| panic!("missing App status row:\n{second_log}"));
            assert_eq!(app_row["status"], "built", "{app_row}\n{second_log}");
            assert_ne!(app_row["cached"], true, "App must elaborate fresh over cached Dep:\n{app_row}\n{second_log}");
        }
    }

    // Confirm the dependency snapshot wrote `set-data.bin` in LSDT0002 format.
    let snaps = leap_home.join(".cache/leap/snapshots");
    let mut found_lsdt2 = false;
    if let Ok(rd) = fs::read_dir(&snaps) {
        for entry in rd.flatten() {
            let p = entry.path().join("set-data.bin");
            if let Ok(bytes) = fs::read(&p) && bytes.starts_with(b"LSDT0002") {
                found_lsdt2 = true;
            }
        }
    }
    assert!(found_lsdt2, "expected an LSDT0002 set-data.bin snapshot under {}", snaps.display());
}

/// `#check` requests the induction principle and discards its environment.
/// Both proofs replay the same realizations. Only the first kept request
/// contributes the splitters and their generated code to the module.
#[test]
fn proof_replay_compiles_a_held_splitter_once() {
    let definition = r#"def pairLists {α β} : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | x::xs, y::ys => (x, y) :: pairLists xs ys
termination_by structural x => x

#guard_msgs (drop info) in
#check pairLists.induct
"#;
    let discarded = check_project(&[("Aeneas", definition)]);
    let splitter = |name: &&String| name.ends_with(".pairLists.match_1.splitter");
    assert_eq!(ir_names(&discarded, "Aeneas").iter().filter(splitter).count(), 0);

    let proofs = r#"
theorem pairLength {α β} (xs : List α) (ys : List β) :
    (pairLists xs ys).length = xs.length.min ys.length := by
  induction xs, ys using pairLists.induct <;> simp [pairLists, *]

theorem pairBound {α β} (xs : List α) (ys : List β) :
    (pairLists xs ys).length ≤ xs.length := by
  induction xs, ys using pairLists.induct <;> simp [pairLists, *]
"#;
    let project = check_project(&[("Aeneas", &[definition, proofs].concat())]);
    let ir = ir_names(&project, "Aeneas");
    assert_eq!(ir.iter().filter(splitter).count(), 1, "{ir:?}");
    let reference = rows(&project.0.join("out")).remove(0);
    for mode in ["1", "2", "3"] {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", mode.into())]);
        assert_eq!(statuses(&out, &log), ["Aeneas"], "{log}");
        let actual = rows(&out).remove(0);
        assert!(log.contains("proof reader: completed=2 "), "{mode}: {log}");
        assert_eq!(actual["artifact"], reference["artifact"], "{mode}: {log}");
    }
}

/// A guarded check realizes an equation on a discarded environment. A later command can use its equations.
#[test]
fn guarded_equations_keep_their_kernel_dependencies() {
    check_project(&[("Aeneas", r#"def find42 : Nat → Bool
  | 42 => true
  | n => find42 (n + 1)
partial_fixpoint

#guard_msgs (drop info) in
#check find42.eq_def

#guard_msgs (drop info) in
#print equations find42
"#)]);
}

/// The equations a check realizes and discards depend on each other. The module keeps none of them, and the kernel
/// still checks the theorem that was layered above them.
#[test]
fn a_discarded_equation_leaves_with_its_splitter() {
    let project = check_project(&[("Aeneas", r#"def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

#guard_msgs (drop info) in
#check fact.eq_def

#guard_msgs (drop info) in
#check fact.eq_2

theorem factZero : fact 0 = 1 := rfl
"#)]);
    let names = ir_names(&project, "Aeneas");
    assert!(!names.iter().any(|n| n.ends_with(".splitter")), "{names:?}");
}

/// Two proofs realize a theorem whose name is not reserved. It stays on their branches, so the extensions keyed by the
/// module's declarations export no entry of it, for the proof that made it or for the one that found it.
#[test]
fn proofs_sharing_a_branch_realization_export_no_entries() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/branch_realization_entries_a.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/branch_realization_entries_b.lean")),
        ("CompPoly", include_str!("../fixtures/branch_realization_entries_root.lean")),
    ]);
    let expected = "constant true, congruence entries 0, induction entries 0";
    for width in ["0", "1", "2"] {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert_eq!(log.contains("proof reader: completed=2 resumed=0 "), width != "0", "{log}");
        let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
        assert!(messages.contains(expected), "{width}: {messages}");
        let records = std::fs::read_to_string(out.join("CompPoly.Data.Bytes.Bias.jsonl")).unwrap();
        let entries: Vec<_> = records.lines()
            .filter(|line| (line.contains("congrKinds") || line.contains("funIndInfo")) && line.contains(r#"["base","entry"]"#)).collect();
        assert!(entries.is_empty(), "{width}: {entries:?}");
    }
}
