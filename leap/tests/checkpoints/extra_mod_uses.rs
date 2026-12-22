/// The extra module uses an attribute's tactic scripts record, when Lean code applies the attribute and goes back from
/// the state they ran in, leave with that state.
#[test]
fn restored_attribute_scripts_leave_their_mod_uses() {
    check_project(&[("CompPoly", include_str!("../fixtures/additive_ext_restored_mod_use.lean"))]);
}

/// The extra module uses a realization records (a matcher's splitter and equations, which `split` realizes) stay out
/// of the module, as `realizeConst` replays none of them.
#[test]
fn realized_match_equations_leave_no_mod_uses() {
    check_project(&[("CompPoly", include_str!("../fixtures/realized_match_equations_mod_uses.lean"))]);
}

#[test]
fn reset_extra_mod_uses_allows_recording_again() {
    assert_eq!(extra_mod_use_modules(include_str!("../fixtures/reset_extra_mod_uses.lean")), ["Init.Data.List.Basic"]);
}

/// A macro of a module with no recorded use records one without dropping persistent `synthInstance` answers: the
/// body reuses the instance the header synthesized.
#[test]
fn extra_mod_use_keeps_instance_cache() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_use_cache.lean"))]);
}

/// A tactic block elaborated asynchronously contributes its synchronized import dependencies to the module.
#[test]
fn async_tactic_block_extra_mod_uses_reach_export() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/inline_proof_free.lean"))]);
    let metadata = std::fs::read_to_string(project.0.join("out/CompPoly.jsonl")).unwrap();
    let uses: Vec<_> = metadata.lines().filter_map(|line| {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        let module = row["extraModUse"].as_array()?;
        let name = module.iter().map(|part| part.as_str().unwrap()).collect::<Vec<_>>().join(".");
        Some((name, row["exported"].as_bool().unwrap(), row["meta"].as_bool().unwrap()))
    }).collect();
    assert_eq!(uses, [
        ("Init.Notation".into(), true, false),
        ("Init.Tactics".into(), false, false),
        ("Init.Omega".into(), false, false),
        ("Init.Notation".into(), false, false),
    ]);
}

/// `recordSimpUses` leaves out Lean's builtin simproc declarations, `grind`'s among them.
#[test]
fn extra_mod_uses_skip_builtin_simprocs() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_builtin_simprocs.lean"))]);
}

/// An `ext_iff` theorem's proof records its dependencies outside the exporting context.
#[test]
fn extra_mod_uses_of_ext_iff_proofs_are_private() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_ext_iff.lean"))]);
}

/// A simp set argument records its extension's module, and a theorem `simp` uses the module that gave it the set's
/// attribute.
#[test]
fn extra_mod_uses_of_simp_sets_and_attributes() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/extra_mod_uses_attribute_producer.lean")),
        ("CompPoly", include_str!("../fixtures/extra_mod_uses_simp_set.lean")),
    ]);
}

/// Mathlib's `letI` records the macro of Lean's `letI`, which it evaluates, as an exported dependency in an exposed
/// definition's body.
#[test]
fn extra_mod_uses_of_mathlib_leti() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_mathlib_leti.lean"))]);
}

/// A `do` block's `if` records the `if-then-else` macro its term expands with, exported in an exposed body.
#[test]
fn extra_mod_uses_of_do_if() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_do_if.lean"))]);
}

/// `syntax_abbrev` names its parsers in the exporting view of its visibility: a public one's are exported `meta` uses.
#[test]
fn extra_mod_uses_of_public_syntax_abbrev() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_syntax_abbrev.lean"))]);
}

/// `norm_cast` proves numeral casts with the `down` set outside `Simp.main`: those lemmas are not recorded.
#[test]
fn extra_mod_uses_skip_norm_cast_down_proofs() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_mod_cast.lean"))]);
}

/// A macro is recorded by its declaration's name, a component of which may contain a dot (`Rat.«…term_/.__1»`).
#[test]
fn extra_mod_uses_of_dotted_macro_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_dotted_macro.lean"))]);
}

/// `match` expands the macros of every alternative of an overloaded pattern before collecting its variables.
#[test]
fn extra_mod_uses_of_pattern_choice_alternatives() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_pattern_choice.lean"))]);
}

/// A conv tactic records the macro or non-builtin elaborator Lean runs for its kind, as a tactic does.
#[test]
fn extra_mod_uses_of_conv_macros() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_conv_macro.lean"))]);
}

/// The theorems a simproc's own `simp` uses are the calling run's, recorded with its other simp uses.
#[test]
fn extra_mod_uses_of_simproc_nested_simps() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_simproc_nested_simp.lean"))]);
}

/// `syntax` evaluates its priority in its exporting view, `macro` and `notation` theirs at the command's.
#[test]
fn extra_mod_uses_of_syntax_priorities() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_syntax_prio.lean"))]);
}

/// A dynamic quotation names its parser without exporting, as a term and as a syntax match's pattern.
#[test]
fn extra_mod_uses_of_dynamic_quotations() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_dynamic_quot.lean"))]);
}

/// Native code Lean code calls runs in the caller's exporting view, `withoutExporting` included.
#[test]
fn extra_mod_uses_in_lean_callers_exporting_view() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_lean_without_exporting.lean"))]);
}

/// Well-founded recursion preprocesses in an environment it discards: what that records is not kept.
#[test]
fn extra_mod_uses_skip_wf_preprocessing() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_wf_preprocess.lean"))]);
}

/// A priority is evaluated by expanding its macros, which records them.
#[test]
fn extra_mod_uses_of_priority_macros() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_eval_prio.lean"))]);
}

/// A declaration elaborates the section variables in the scope's exporting view.
#[test]
fn extra_mod_uses_of_public_section_variables() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_section_vars.lean"))]);
}

/// The `ext` attribute evaluates `default` as its priority when it has none, which records the macro.
#[test]
fn extra_mod_uses_of_ext_default_priority() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_ext_default_prio.lean"))]);
}

/// The `ext` attribute proves `ext_iff` by elaborating Lean's tactic script, which records the macros it expands.
#[test]
fn extra_mod_uses_of_ext_iff_scripts() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_ext_iff_script.lean"))]);
}

/// `unfold` records the `eq_def` it rewrote with, as `Simp.tryTheorem?` does.
#[test]
fn extra_mod_uses_of_unfold_equations() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_unfold_eq_def.lean"))]);
}

/// A declaration that two imports realized independently is a use of the first of them in the importer's import order,
/// whichever the build installed first.
#[test]
fn extra_mod_uses_of_a_twice_realized_declaration() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_realized_twice_a.lean"))]);
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_realized_twice_b.lean"))]);
}

/// The same in lanes, whose processes restore both imports from their checkpoints: the importer sees both copies of the
/// declaration, and its use is one of the first of their modules in its import order.
#[test]
fn extra_mod_uses_of_a_twice_realized_declaration_in_lanes() {
    // Either import order: the build installs the two copies in one order, and stock takes the first import's.
    for user in [include_str!("../fixtures/realized_twice_lanes_use.lean"), include_str!("../fixtures/realized_twice_lanes_use_b.lean")] {
        let project = fixture(&[
            ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/realized_twice_lanes_a.lean")),
            ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/realized_twice_lanes_b.lean")),
            ("CompPoly", user),
        ]);
        let out = project.0.join("out");
        let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
        let mut built = statuses(&out, &stderr);
        built.sort();
        assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    }
}

/// A simp theorem that matched and whose rewrite simp then rejected for unassigned metavariables counts as used: its
/// module is a dependency (`tryTheoremCore` records it before the rejection).
#[test]
fn extra_mod_uses_of_a_rejected_simp_rewrite() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/simp_rejected_rewrite_box.lean")),
        ("CompPoly", include_str!("../fixtures/simp_rejected_rewrite_use.lean")),
    ]);
}

/// A macro that macro code expands through `expandMacro?` (`low`, inside `eval_prio`) is recorded with the macro that
/// ran it, as `liftMacroM` records `expandedMacroDecls`.
#[test]
fn extra_mod_uses_of_a_nested_macro() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_nested_macro.lean"))]);
}

/// A `dsimp` run on a recursor at `n + 1` reduces the recursor before visiting its reduction's constructor terms.
#[test]
fn extra_mod_uses_of_dsimp_on_a_recursor_at_a_literal() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_dsimp_nat_rec.lean"))]);
}

/// A `public instance`'s named priority outside a `public section` is expanded under the declaration's own visibility
/// (`mkDefView` under `isInferredPublic`), so the priority's macro is an exported use.
#[test]
fn extra_mod_uses_of_a_public_instance_priority() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_public_instance_priority.lean"))]);
}

/// A tactic elaborator over a quotation pattern records the `Init.Coe` use stock's expansion of its coercions does.
#[test]
fn extra_mod_uses_of_coercions_in_a_tactic() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/extra_mod_uses_coe_fcongr.lean"))]);
}

/// `grind`'s term argument `(by aesop : t)` leaves no extra module uses (`extraModUses`) of the lemmas aesop's simp
/// uses, as stock's doesn't: their records are in an environment the Lean code goes back from.
#[test]
fn grind_term_argument_module_uses() {
    check_project(&[("CompPoly", include_str!("../fixtures/grind_aesop_param.lean"))]);
}

/// A `public meta` tactic elaborator whose generated declaration name contains `..` inside a component
/// is recorded by its structural `Name` (not re-parsed from its dotted string), so `isMarkedMeta` sees it.
#[test]
fn extra_mod_uses_of_dotted_meta_tactic() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/extra_mod_uses_dotted_meta_tactic_def.lean")),
        ("CompPoly", include_str!("../fixtures/extra_mod_uses_dotted_meta_tactic_use.lean")),
    ]);
}

/// The extra module uses stock records for the kernel proof's tactic shapes (`Proof.Reader.FastPaths`): imported
/// macros whose `first` alternatives run an imported tactic elaborator and fall back to `dsimp!`, whose macro is a
/// hygienically named `meta` declaration of `Init.Meta`, recorded when Lean's handler search expands it.
#[test]
fn extra_mod_uses_of_tactic_shapes() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/extra_mod_uses_tactic_macro.lean")),
        ("CompPoly", include_str!("../fixtures/extra_mod_uses_tactic_shapes.lean")),
    ]);
}

/// SplitIf's simprocs that an equation proof applies inside its realization record no extra module use: the
/// realization keeps them (`Kernel.Model.BigUint`'s `rw [digits]`).
#[test]
fn extra_mod_uses_of_an_equation_proof_s_split_if_stay_in_its_realization() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_equation_simp_if.lean"))]);
}

/// A public matcher congruence equation realized via `simp` calls `SplitIf.simpIfTarget` inside
/// `realizeConst`: its `Lean.Meta.Tactic.SplitIf` use must stay out of both local and exported
/// `extraModUses` (`CompStark.Poseidon2.ArkLib`'s `getElem_applyM4`).
#[test]
fn extra_mod_uses_of_a_match_congr_realization_split_if_stay_in_its_realization() {
    let uses = extra_mod_use_modules(include_str!("../fixtures/extra_mod_uses_match_congr_split_if.lean"));
    assert!(!uses.iter().any(|m| m == "Lean.Meta.Tactic.SplitIf"), "SplitIf leaked into exported extraModUses: {uses:?}");
}

/// Lean code that elaborates a lemma through `evalTactic` inside a well-founded definition's `decreasing_by` records
/// the lemma's module as an extra module use (Strata's `term_by_mem` in `EliminateExceptions`).
#[test]
fn extra_mod_uses_of_a_lemma_lean_code_elaborates_in_decreasing_by() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/extra_mod_uses_eval_tactic_def.lean")),
        ("CompPoly", include_str!("../fixtures/extra_mod_uses_eval_tactic_use.lean")),
    ]);
}

/// Mutual well-founded definitions whose `decreasing_by` uses simp lemmas behind `try`, and a `match _h :` one, record
/// the extra module uses of those lemmas' modules (Strata's `EliminateExceptions`).
#[test]
fn extra_mod_uses_of_simp_lemmas_in_mutual_decreasing_by() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_mutual_wf.lean"))]);
}

/// The condition of an `if` around a recursive call is in the termination goal's context: `simp_all` there rewrites it,
/// and its lemmas' modules are recorded as extra uses (Strata's `EliminateExceptions.lowerStmts`).
#[test]
fn extra_mod_uses_of_simp_lemmas_on_an_if_condition_in_decreasing_by() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_wf_if_condition.lean"))]);
}

/// A `let` bound by a nested action before a `match` whose or-pattern arm holds an `if` around a recursive call and
/// whose default arm makes the same call (Strata's `EliminateExceptions.lowerStmts`): each arm's termination goal keeps
/// its own context, so the `if` arm's condition stays for `simp_all`, and its lemmas' modules are recorded as stock does.
#[test]
fn extra_mod_uses_of_simp_lemmas_in_match_arms_of_decreasing_by() {
    check_project(&[("CompPoly", include_str!("../fixtures/extra_mod_uses_wf_match_arms.lean"))]);
}

/// A snapshot linter sees its simp dependencies in its own Core state. Reporting its messages returns to the
/// command's environment, where an ordinary simp call can still record the same dependency.
#[test]
fn detached_linter_simp_uses_follow_its_environment() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/snapshot_linter_simp_rule.lean")),
        ("CompPoly", include_str!("../fixtures/snapshot_linter_mod_uses.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert!(messages.contains("simp ran in the detached environment"), "{messages}");
}

/// Lean code that runs native work in an environment it then discards (`withoutModifyingEnv'`, as well-founded
/// recursion runs its decreasing proofs) sees each environment as stock does straight after the restore: the restored
/// one lacks the extra module use the work recorded, the discarded one keeps it, and `copyExtraModUses` carries it.
#[test]
fn extra_mod_uses_of_a_restored_environment() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/extra_mod_uses_restored_environment.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/extra_mod_uses_restored_environment.messages"));
}

/// A Lean elaborator the native elaborator calls back, in a Core run on an environment the command went back to, reads
/// that environment as stock does: it lacks the extra module use an earlier Core run of the command recorded in the
/// environment it went back from, whose layer is another Core state's.
#[test]
fn extra_mod_uses_of_a_callback_environment() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/extra_mod_uses_callback_environment.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/extra_mod_uses_callback_environment.messages"));
}

/// A theorem's proof and a definition after it record the same extra module use, each in the local state of its own
/// branch (the proof's asynchronous one, the main one): the module exports both entries, as stock does.
#[test]
fn a_proof_branch_s_extra_mod_use_is_recorded_again_on_the_main_branch() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/proof_branch_mod_use_a.lean")),
        ("CompPoly", include_str!("../fixtures/proof_branch_mod_use_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert!(messages.contains("private Init.Omega uses 2"), "{messages}");
}

/// A Lean tactic frame run from a native declaration (`theorem` / `def`, outside a Lean command elaborator) that
/// triggers native work inside `withoutModifyingEnv'` sees the restored environment without the discarded record
/// layers, and does not export the discarded `extraModUses`.
#[test]
fn extra_mod_uses_of_a_restored_tactic_frame() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/extra_mod_uses_restored_tactic_frame.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert!(messages.contains("restored lacks list=true omega=true, kept lacks list=false omega=false"), "{messages}");
    let metadata = std::fs::read_to_string(project.0.join("out/Aeneas.jsonl")).unwrap();
    let uses: Vec<String> = metadata.lines().filter_map(|line| {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        let module = row["extraModUse"].as_array()?;
        Some(module.iter().map(|part| part.as_str().unwrap()).collect::<Vec<_>>().join("."))
    }).collect();
    assert!(!uses.iter().any(|m| m == "Init.Data.List.Basic" || m == "Init.Omega"), "unexpected discarded extraModUses: {uses:?}");
}

/// A pending checked branch contributes its dependencies before a simp run on the main branch.
/// A second run in the original environment records the first run's accumulated statistics.
#[test]
fn simp_records_dependencies_in_the_callers_checked_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_checked_mod_uses.lean"))]);
}

/// Lean records two dependencies before handing control to native simp. Check the exported
/// sequence, since a local read in the command can see the right order even if export does not.
#[test]
fn simp_dependencies_follow_the_callers_entries_at_export() {
    let uses = exported_mod_uses(include_str!("../fixtures/simp_mod_use_order.lean"));
    assert_eq!(&uses[..3], ["Lean.Elab.Tactic.Simp", "Lean.Meta.Tactic.Simp.Rewrite", "Init.Core"]);
}

/// The proof and the top-level syntax walk each record the first use of a tactic.
/// Later proofs inherit the main branch's entry. Cover native macro and Lean tactic writes.
#[test]
fn syntax_dependencies_follow_async_proof_entries() {
    let source = include_str!("../fixtures/proof_syntax_mod_uses.lean");
    assert_eq!(exported_mod_uses(source), [
        "Init.Notation", "Init.Tactics", "Init.Notation", "Init.Tactics",
        "Init.Grind.Tactics", "Init.Grind.Tactics",
    ]);
}

#[test]
fn syntax_dependencies_share_synchronous_proof_entries() {
    let source = include_str!("../fixtures/proof_syntax_mod_uses.lean");
    let sync = source.replacen("public theorem", "set_option Elab.async false\n\npublic theorem", 1);
    assert_eq!(exported_mod_uses(&sync), [
        "Init.Notation", "Init.Tactics", "Init.Notation", "Init.Grind.Tactics",
    ]);
}

/// Only the proof has recorded omega. A discarded Lean environment, a rejected tactic
/// alternative and an example must each leave the main branch free to record it.
#[test]
fn proof_mod_uses_follow_environment_rollback() {
    let uses = exported_mod_uses(include_str!("../fixtures/proof_mod_uses_rollback.lean"));
    assert_eq!(uses.iter().filter(|m| *m == "Init.Omega").count(), 2, "{uses:?}");
}
