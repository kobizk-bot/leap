#[test]
fn coercion_unfolding_tags_reach_lean_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/coe_decl_producer.lean")),
        ("CompPoly", include_str!("../fixtures/coe_decl_consumer.lean")),
    ]);
}

#[test]
fn instance_reducibility_is_visible_from_header_onward() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_header_reducibility.lean"))]);
}

/// Lean code that restores earlier environments thousands of times sees the declarations it kept and none it dropped.
#[test]
fn backtracking_lean_code_sees_what_it_kept() {
    check_project(&[("CompPoly", include_str!("../fixtures/epoch_backtracking.lean"))]);
}

/// Lean code's declarations in the environment right after import (`Environment.importEnv?`, a value of its own) are
/// that environment's: replaying the module's constants into it gives them back there, and the module's environment
/// stays as it was. An inductive type Lean code adds, drops with its environment and adds again is the type of the
/// name, recursors included.
#[test]
fn import_env_takes_declarations_of_its_own() {
    check_project(&[("CompPoly", include_str!("../fixtures/import_env_replay.lean"))]);
}

/// Of the entries two imports make for one key (a custom eliminator, a default instance, an alias, an ext theorem), a
/// module sees them in its import order, as Lean's import adds them, not in the order the build loaded them: the build
/// loads `Bivariate.CMvEquiv` (B) before `Data.Bytes.Bias` (A), which the module imports first, so B's come later.
#[test]
fn entries_follow_the_import_order() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/entries_order_base.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/entries_order_b.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/entries_order_a.lean")),
        ("CompPoly", include_str!("../fixtures/entries_import_order.lean")),
    ]);
}

/// Of the copies of a name two imports declare, a module's environment holds the one later in its import order, as
/// Lean's import replaces an earlier copy with a later one that subsumes it, not the one the build loaded later: the
/// build loads `CMvEquiv` before `Bias`, and the two importers import them in the two orders.
#[test]
fn repeated_names_follow_the_import_order() {
    check_project(&[
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/repeated_name_trivial.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/repeated_name_sorry.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/repeated_name_b_then_a.lean")),
        ("CompPoly", include_str!("../fixtures/repeated_name_a_then_b.lean")),
    ]);
}

/// Lean code's `importModules` is the environment of its imports alone: a constant of the importing module is neither
/// found nor listed there, its extensions have their initial states without `loadExts` and the imported ones with it,
/// and an import of the importing module itself is an error.
#[test]
fn import_modules_is_the_environment_of_its_imports() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/import_modules_env.lean"))]);
}

/// An attribute's handler that adds a declaration under `Elab.async := false` gets the kernel's refusal as an exception
/// at once, and the corrected declaration it adds next under the same name is the constant of the name, for importers
/// too.
#[test]
fn attribute_sees_the_kernel_refuse_its_declaration() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/retried_attribute_producer.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/retried_attribute_consumer.lean")),
        ("CompPoly", include_str!("../fixtures/retried_attribute_import.lean")),
    ]);
}

/// Lean code that catches the kernel's refusal of declarations it adds under `Elab.async := false` goes on in an
/// environment that keeps their names, and the module builds; a corrected declaration it adds under a refused name in
/// the environment from before is the constant its importers see.
#[test]
fn caught_kernel_refusal_leaves_the_module_building() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/caught_kernel_refusal.lean")),
        ("CompPoly", include_str!("../fixtures/caught_kernel_refusal_use.lean")),
    ]);
}

/// A file that sets `Elab.async` itself runs Lean code outside the native elaborator's frames (its linters' tasks).
#[test]
fn file_setting_elab_async_builds() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_async_option.lean"))]);
}

/// Under `Elab.async` the messages of the steps Lean runs in tasks (a theorem's body, a definition's `addDecl`) follow
/// the command's own, attribute errors included; `#guard_msgs` checks the order.
#[test]
fn async_steps_report_after_their_command() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_async_snapshots.lean"))]);
}

#[test]
fn lazy_expression_constant_lasts_across_commands() {
    check_project(&[("CompPoly", include_str!("../fixtures/lazy_expr_constant_lasts.lean"))]);
}

/// A command elaborated by Lean code contributes its tasks after the enclosing command's messages.
#[test]
fn nested_command_returns_async_messages_to_lean() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_command_task_order.lean"))]);
}

/// A goal a task closes stays closed when Lean code runs a `MetaM` on a fresh metavariable context before or after
/// the task and then restores the task's state (`try?` with `exact?` indexing the module's constants).
#[test]
fn fresh_context_keeps_restorable_states() {
    check_project(&[("CompPoly", include_str!("../fixtures/fresh_context_restore.lean"))]);
}

/// A newer metavariable context Lean code still holds comes back whole after it restored an older one: around a task,
/// inside one, after `observing?`, after `withoutModifyingElabMetaStateWithInfo`, and back and forth between saved states.
#[test]
fn held_contexts_stay_restorable() {
    check_project(&[("CompPoly", include_str!("../fixtures/held_context_restore.lean"))]);
}

#[test]
fn a_tasks_metavariables_keep_their_identity_when_restored() {
    check_project(&[("CompPoly", include_str!("../fixtures/task_mvar_restore.lean"))]);
}

/// A section variable's instance of a universe-polymorphic class is closed in the local context Lean code checks a
/// term in with `Kernel.check`.
#[test]
fn section_instances_check_with_kernel() {
    check_project(&[("CompPoly", include_str!("../fixtures/section_instance_kernel_check.lean"))]);
}

#[test]
fn kernel_rejects_projection_indices_wider_than_u32() {
    check_project(&[("CompPoly", include_str!("../fixtures/wide_projection_index.lean"))]);
}

/// A fresh `MetaM` names its metavariables from its own context's counters, as stock's does (`#eval`, `run_meta`).
#[test]
fn fresh_contexts_name_metavariables_from_their_counters() {
    check_project(&[("CompPoly", include_str!("../fixtures/fresh_context_names.lean"))]);
}

/// Restoring a saved state brings back its pending synthetic metavariables when the metavariable context is unchanged
/// (`#eval`'s retry of a term in an unknown monad with `CommandElabM`).
#[test]
fn restored_states_bring_back_their_pending_metavariables() {
    check_project(&[("CompPoly", include_str!("../fixtures/restored_term_state.lean"))]);
}

/// The info trees of a command Lean code elaborates are read in their contexts' metavariable contexts once the
/// declaration has ended.
#[test]
fn frozen_info_trees_keep_their_contexts_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/frozen_info_context.lean"))]);
}

/// The proof of an async theorem records the body and its binders under `AsyncBodyInfo`.
#[test]
fn async_proof_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/async_proof_info.lean"))]);
}

/// Lean code keeps the states of sibling applications made from one restored state: each keeps its own assignments.
#[test]
fn sibling_branch_states_keep_their_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/sibling_branch_states.lean"))]);
}

/// A frame's Lean and native records reach importers in the order they were made.
#[test]
fn frame_order_reaches_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/frame_order_producer.lean")),
        ("CompPoly", include_str!("../fixtures/frame_order_importer.lean")),
    ]);
}

/// An `example`'s Lean attributes see `_example`: `to_additive` translates it.
#[test]
fn example_lean_attribute_sees_the_example() {
    check_project(&[("CompPoly", include_str!("../fixtures/example_lean_attribute.lean"))]);
}

/// A one-lane build's trace: the startup unit, a lane-startup unit for each module's process, then each module's stages
/// in its process, the importer's elaboration waiting for its import's restore from the artifact.
#[test]
fn one_lane_trace_orders_modules_by_imports() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("../fixtures/compiler_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "1".into())]);
    assert_eq!(statuses(&out, &stderr), ["CompPoly.Bivariate.Bytes", "CompPoly"]);
    let units = trace(&out);
    assert_eq!(units[0]["unit"], "startup");
    assert!(units[0].get("perModule").is_none());
    assert!(units[0]["instructions"].as_u64().unwrap() > 0);
    let unit = |name: &str| units.iter().find(|u| u["unit"] == name).unwrap_or_else(|| panic!("{name}: {units:?}"));
    assert_eq!(unit("lane-startup")["perModule"], true);
    assert_eq!(unit("CompPoly.Bivariate.Bytes/elaborate")["after"], serde_json::json!(["startup"]));
    assert_eq!(unit("CompPoly/elaborate")["after"], serde_json::json!(["CompPoly.Bivariate.Bytes/restore"]));
    assert_eq!(unit("CompPoly/check")["after"], serde_json::json!(["CompPoly.Bivariate.Bytes/restore"]));
    assert_eq!(unit("CompPoly/write")["after"], serde_json::json!(["CompPoly/elaborate", "CompPoly/check", "CompPoly/compile"]));
    for module in ["CompPoly.Bivariate.Bytes", "CompPoly"] {
        assert!(unit(&format!("{module}/elaborate"))["instructions"].as_u64().unwrap() > 0);
        assert!(unit(&format!("{module}/check"))["instructions"].as_u64().unwrap() > 0);
        // Each unit also weighs its user and kernel cycles, the speed number's weight.
        assert!(unit(&format!("{module}/elaborate"))["cycles"].as_u64().unwrap() > 0);
        assert!(unit(&format!("{module}/check"))["cycles"].as_u64().unwrap() > 0);
    }
    let names: std::collections::HashSet<&str> = units.iter().filter_map(|u| u["unit"].as_str()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
}

/// Two sibling modules declare the same constant, as Lean lets modules outside each other's import closures do (and
/// as realized constructions often are). Each lane builds one (`LEAP_TEST_LANE_BARRIER`), and the zygote restores both
/// for their importer: each restored module keeps its own copy, which its kernel view sees, rather than taking up its
/// sibling's, which it does not import.
#[test]
fn restored_module_keeps_its_own_copy_of_a_sibling_constant() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/checkpoint_duplicate_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/checkpoint_duplicate_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier)]);
    assert!(!stderr.contains("checkpoint restore"), "{stderr}");
    let mut built = statuses(&out, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let units = trace(&out);
    let mut restores: Vec<&str> = units.iter().filter_map(|u| u["unit"].as_str()).filter(|n| n.ends_with("/restore")).collect();
    restores.sort();
    assert_eq!(restores, ["CompPoly.Data.Bytes.Bias/restore", "CompPoly.Data.Classes.LawfulBEq/restore"], "{units:?}");
}

/// The stand-in tests stand stock's `CompPoly.Data.Classes.LawfulBEq` in: it imports only `Mathlib.Init`, which the
/// fixture's kernel base has.
/// A module that fails is stood in for by stock's version, whose artifact (origin stand-in) another lane restores
/// instead of installing stock's export again; its importer builds on it, measured on stand-ins.
#[test]
fn stand_in_restores_from_its_artifact() {
    let project = fixture_on_stock(&[
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/stand_in_failing.lean")),
        ("CompPoly", include_str!("../fixtures/stand_in_importer.lean")),
    ], &["CompPoly.Data.Classes.LawfulBEq"]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    run_build(&project, &first, "CompPoly.Data.Classes.LawfulBEq", &[("LEAP_BUILD_STRIPE", "1/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())]);
    let first_rows = rows(&first);
    assert_eq!(first_rows.len(), 1, "{first_rows:?}");
    assert_eq!(first_rows[0]["standIn"], true, "{first_rows:?}");
    let hash = leap_elab::artifact::of_hex(first_rows[0]["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&checkpoints.join("artifacts"), &hash).unwrap();
    assert_eq!(artifact.header.origin, leap_elab::artifact::Origin::StandIn);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[("LEAP_BUILD_STRIPE", "0/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints)]);
    let rows = rows(&second);
    assert_eq!(rows.len(), 1, "the stand-in is restored, not installed again: {rows:?}\n{stderr}");
    assert_eq!(rows[0]["module"], "CompPoly");
    assert_eq!(rows[0]["status"], "built", "{rows:?}\n{stderr}");
    assert_eq!(rows[0]["onStandIns"], true);
    let restores: Vec<_> = trace(&second).into_iter().filter(|u| u["stage"] == "restore").collect();
    assert_eq!(restores.len(), 1, "{restores:?}");
    assert_eq!(restores[0]["module"], "CompPoly.Data.Classes.LawfulBEq");
}

/// A module that builds but differs from stock's is stood in for by stock's version: the row keeps that its own build
/// was incompatible, and its importer builds on imports equivalent to stock's.
#[test]
fn incompatible_module_is_stood_in() {
    let project = fixture_on_stock(&[
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/stand_in_incompatible.lean")),
        ("CompPoly", include_str!("../fixtures/stand_in_importer.lean")),
    ], &["CompPoly.Data.Classes.LawfulBEq"]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let rows = rows(&out);
    let row = |m: &str| rows.iter().find(|r| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}\n{stderr}"));
    let bias = row("CompPoly.Data.Classes.LawfulBEq");
    assert_eq!((&bias["status"], &bias["compatible"], &bias["standIn"]), (&"built".into(), &false.into(), &true.into()), "{bias}");
    let hash = leap_elab::artifact::of_hex(bias["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
    assert_eq!(artifact.header.origin, leap_elab::artifact::Origin::StandIn);
    let root = row("CompPoly");
    assert_eq!((&root["status"], &root["onStandIns"]), (&"built".into(), &true.into()), "{root}");
    let imports = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &leap_elab::artifact::of_hex(root["artifact"].as_str().unwrap()).unwrap()).unwrap();
    assert_eq!(imports.manifest().unwrap().iter().find(|i| i.module == "CompPoly.Data.Classes.LawfulBEq").map(|i| (i.hash, i.stand_in)), Some((hash, true)));
}

/// A project module that imports only Lean sees Lean's notations alone, as stock does, though modules of its project
/// import Mathlib.
#[test]
fn module_sees_only_its_imports_notations() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/lean_only_notation.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/lean_only_notation.messages"));
}

/// A scoped syntax declared through nested Lean elaborators' `elabCommand` is registered once: its notation is not
/// ambiguous in its namespace or where that is opened.
#[test]
fn scoped_syntax_from_nested_lean_commands_is_registered_once() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/scoped_syntax_nested_lean_commands.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/scoped_syntax_nested_lean_commands.messages"));
}

/// An import's initializer supplies the aliases used by native syntax elaboration and parsing.
#[test]
fn parser_aliases_registered_by_import_initializers() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/parser_alias_producer.lean")),
        ("CompPoly", include_str!("../fixtures/parser_alias_importer.lean")),
    ]);
}

/// Imported parser descriptions can reference earlier categories. Parsing uses each
/// category's full table, including scoped parsers after their namespace opens.
#[test]
fn lazy_imported_parsers_resolve_categories_at_declaration_and_use() {
    check_project(&[
        ("Aeneas.Command", include_str!("../fixtures/parser_categories_producer.lean")),
        ("Aeneas", include_str!("../fixtures/parser_categories_importer.lean")),
    ]);
}

/// A syntax command applies user attributes before its generated parser attribute registers the new category kind.
#[test]
fn syntax_user_attributes_precede_parser_registration() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/syntax_user_attribute_order.lean"))]);
}

/// A fixture imports any module of its pinned project's environment, aggregators such as `Lean` included.
#[test]
fn fixture_imports_lean() {
    let project = check_project(&[("AeneasMeta", include_str!("../fixtures/lean_import.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/AeneasMeta.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/lean_import.messages"));
}

/// A fixture importing a module its pinned environment does not have is refused before it builds.
#[test]
#[should_panic(expected = "fixture CompPoly imports Lean, which the pinned comppoly environment does not have")]
fn fixture_import_outside_its_environment_is_refused() {
    fixture(&[("CompPoly", include_str!("../fixtures/lean_import.lean"))]);
}

/// Lanes build the modules between them: one status row and one set of trace units per module, and a startup unit
/// charged per module. The importer's two imports wait for each other (`LEAP_TEST_LANE_BARRIER`), so each lane builds
/// one, and the zygote restores both before it forks the importer's process.
#[test]
fn lanes_build_each_module_once() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier.clone())]);
    // The lanes are forked from the process that loaded the dependencies once. Each lane's log reaches the build's
    // whole: no line of one lane runs into another's.
    let loaded: Vec<&str> = stderr.lines().filter(|l| l.contains("dependencies loaded:")).collect();
    assert_eq!(loaded.len(), 1, "{stderr}");
    // A process per module.
    let built_lines: Vec<&str> = stderr.lines().filter(|l| l.contains("file build: ")).collect();
    assert_eq!(built_lines.len(), 3, "{stderr}");
    for line in built_lines {
        let rest = line.strip_prefix("file build: ").unwrap_or_else(|| panic!("an interleaved line: {line}"));
        assert!(rest.strip_suffix(" G instructions").is_some_and(|g| g.parse::<f64>().is_ok()), "{line}");
    }
    let mut built = statuses(&out, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let units = trace(&out);
    // The shared load once, then a lane process's own setup, charged to every module.
    assert_eq!(units[0]["unit"], "startup");
    assert_eq!(units[0].get("perModule"), None);
    assert_eq!(units[1]["unit"], "lane-startup");
    assert_eq!(units[1]["perModule"], true);
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq", "CompPoly"] {
        for stage in ["elaborate", "check", "compile", "write"] {
            let name = format!("{module}/{stage}");
            assert_eq!(units.iter().filter(|u| u["unit"] == name.as_str()).count(), 1, "{name}: {units:?}");
        }
    }
    // The importer waits for the zygote's restores of its imports.
    let importer = units.iter().find(|u| u["unit"] == "CompPoly/elaborate").expect("the importer's unit");
    let mut after: Vec<&str> = importer["after"].as_array().unwrap().iter().map(|a| a.as_str().unwrap()).collect();
    after.sort();
    assert_eq!(after, ["CompPoly.Data.Bytes.Bias/restore", "CompPoly.Data.Classes.LawfulBEq/restore"], "{units:?}");
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"] {
        let restore = units.iter().find(|u| u["unit"] == format!("{module}/restore").as_str()).unwrap_or_else(|| panic!("{module}: {units:?}"));
        assert_eq!(restore["resource"], "zygote");
    }
    // The merged trace weighs by cycles as well: every unit keeps its process's.
    assert!(units.iter().all(|u| u["cycles"].as_u64().is_some()), "{units:?}");
    assert!(out.join("CompPoly.bin").is_file());
    // Lanes import each other's modules from their artifacts. A sequential build elaborates every module in one
    // process, and each module's artifact is byte-identical either way.
    let sequential = project.0.join("sequential");
    let stderr = run_build(&project, &sequential, "CompPoly", &[]);
    assert_eq!(statuses(&sequential, &stderr).len(), 3);
    let hashes = artifacts(&out);
    assert_eq!(artifacts(&sequential), hashes);
    for (module, hash) in hashes {
        let path = PathBuf::from("artifacts").join(format!("{hash}.oleap"));
        assert_eq!(std::fs::read(sequential.join(&path)).unwrap(), std::fs::read(out.join(path)).unwrap(), "{module}");
    }
}

/// Lanes resuming from a checkpoint store build again, once each, a module whose checkpoint is not this build's (its
/// artifact is another build's) and its importer, whose manifest names that artifact, and restore the rest.
#[test]
fn lanes_rebuild_a_stale_checkpoint_once() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    let vars = [("LEAP_BUILD_LANES", "2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())];
    let first = project.0.join("first");
    run_build(&project, &first, "CompPoly", &vars);
    // The checkpoint of `Bias` names `LawfulBEq`'s artifact, as a store of a build of other inputs would have it.
    let rows: Vec<(std::path::PathBuf, serde_json::Value)> = std::fs::read_dir(&checkpoints).unwrap().flatten()
        .filter(|e| e.file_name().to_string_lossy().chars().all(|c| c.is_ascii_digit()))
        .map(|e| { let path = e.path().join("status.json"); let row = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap(); (path, row) })
        .collect();
    let row = |m: &str| rows.iter().find(|(_, r)| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}")).clone();
    let (bias_path, mut bias) = row("CompPoly.Data.Bytes.Bias");
    let own = bias["artifact"].clone();
    bias["artifact"] = row("CompPoly.Data.Classes.LawfulBEq").1["artifact"].clone();
    std::fs::write(&bias_path, format!("{bias}\n")).unwrap();
    let second = project.0.join("second");
    let stderr = run_build(&project, &second, "CompPoly", &vars);
    let built_lines: Vec<&str> = stderr.lines().filter(|l| l.contains("file build: ")).collect();
    assert_eq!(built_lines.len(), 2, "{stderr}");
    assert_eq!(stderr.lines().filter(|l| l.contains("withdrew 2 checkpoints")).count(), 1, "{stderr}");
    let mut built = statuses(&second, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let republished: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&bias_path).unwrap()).unwrap();
    assert_eq!(republished["artifact"], own, "{stderr}");
}

/// Lanes resuming from a checkpoint store build without what an earlier build's lanes learned there: a learned row
/// names a declaration at an address of that build's processes, which no process of this build maps.
#[test]
fn lanes_resuming_a_store_leave_an_earlier_builds_learned_files() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    let vars = [("LEAP_BUILD_LANES", "2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())];
    run_build(&project, &project.0.join("first"), "CompPoly.Data.Classes.LawfulBEq", &vars);
    // A row at an address in the zygote IR pack's range, past what this small build appends to it.
    let learned = checkpoints.join("learned");
    std::fs::create_dir_all(&learned).unwrap();
    let rows: (Vec<(Vec<u8>, usize, bool)>, Vec<(usize, u32)>) = (vec![(b"Nat.add".to_vec(), 0x5800_0008_b2b8, false)], Vec::new());
    std::fs::write(learned.join("CompPoly.Data.Bytes.Bias.bin"), bincode::serialize(&rows).unwrap()).unwrap();
    let second = project.0.join("second");
    let stderr = run_build(&project, &second, "CompPoly", &vars);
    let mut built = statuses(&second, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"], "{stderr}");
}

/// A lane that crashes in a module, after building another, replays without it: the module fails, and the build's
/// trace still has a unit for everything a unit waits on, the crashed lane's earlier module, the crashed module and the
/// importer it blocks included.
#[test]
fn lane_trace_keeps_its_units_across_a_crash() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/lanes_crash_once.lean")),
        ("CompPoly", include_str!("../fixtures/lanes_crash_importer.lean")),
    ]);
    let out = project.0.join("out");
    let (barrier, crash) = (project.0.join("barrier"), project.0.join("crash"));
    std::fs::create_dir(&barrier).unwrap();
    std::fs::create_dir(&crash).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier),
        ("LEAP_TEST_CRASH_ONCE", crash.clone())]);
    assert!(crash.join("crashed").is_file(), "{stderr}");
    let rows = rows(&out);
    let crashed = rows.iter().find(|r| r["module"] == "CompPoly.Data.Option.Lemmas").expect("the crashed module's row");
    assert_eq!((&crashed["status"], &crashed["stage"]), (&serde_json::json!("failed"), &serde_json::json!("crash")), "{crashed}\n{stderr}");
    let units = trace(&out);
    let names: std::collections::HashSet<&str> = units.iter().map(|u| u["unit"].as_str().unwrap()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq", "CompPoly.Data.Option.Lemmas", "CompPoly"] {
        assert_eq!(units.iter().filter(|u| u["unit"] == format!("{module}/write").as_str()).count(), 1, "{module}: {units:?}");
    }
}

/// A lane that ends for good never stalls the build: lane 0 exits in the module it builds. Its supervisor publishes that
/// module as failed, releases its claims and marks it gone; the other lane builds the rest (the importer, blocked by the
/// failed module) and the build ends, failing.
#[test]
fn a_lane_that_ends_for_good_leaves_its_modules_to_the_others() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let result = build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier),
        ("LEAP_TEST_LANE_EXIT", "1".into())]);
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(3), "{stderr}");
    assert!(stderr.contains("lane 0 ended for good with exit code 3"), "{stderr}");
    let rows = rows(&out);
    let row = |m: &str| rows.iter().find(|r| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}\n{stderr}")).clone();
    let (a, b) = (row("CompPoly.Data.Bytes.Bias"), row("CompPoly.Data.Classes.LawfulBEq"));
    let [failed, built]: [&serde_json::Value; 2] = if a["status"] == "failed" { [&a, &b] } else { [&b, &a] };
    assert_eq!((&failed["status"], &failed["stage"]), (&"failed".into(), &"lane".into()), "{rows:?}");
    assert_eq!(built["status"], "built", "{rows:?}");
    assert_eq!(row("CompPoly")["status"], "blocked", "{rows:?}");
    let units = trace(&out);
    let names: std::collections::HashSet<&str> = units.iter().map(|u| u["unit"].as_str().unwrap()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
}

#[test]
fn fixture_header_reads_imports_after_comments() {
    let (is_module, imports) = header("/- Copyright /- nested -/ -/\nmodule\nprelude\n\
        public /- import modifiers -/ meta import Lean.Elab.Command -- body follows\n\
        import all Lean.Meta\npublic section\n/-! import Ignored -/");
    assert!(is_module);
    let imports: Vec<_> = imports.iter().map(|i| (i.module.as_str(), i.exported, i.all, i.meta)).collect();
    assert_eq!(imports, [("Lean.Elab.Command", true, false, true), ("Lean.Meta", false, true, false)]);
}

/// Lean code reads an imported module's constants off its `ModuleData` (`constNames`), the module one of the
/// dependency set's artifacts.
#[test]
fn imported_module_data_lists_its_constants() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/imported_const_names.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("toPerm listed: true"), "{messages}");
}

/// Lean code that imports a module the current module does not see (`importModules`) reads that module's constants
/// off its `ModuleData`, the module one of the dependency set's artifacts: they are the module's whoever reads them.
#[test]
fn imported_module_data_is_the_modules_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/import_root_unseen_middle.lean")),
        ("CompPoly", include_str!("../fixtures/import_root_unseen_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("toPerm listed: true true"), "{messages}");
}

/// Lean code that imports a build module the current module does not see (`importModules`) reads that module's
/// constants off its `ModuleData`: they are the module's whoever reads them, as for an artifact module.
#[test]
fn build_module_data_is_the_modules_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/build_module_data_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/build_module_data_middle.lean")),
        ("CompPoly", include_str!("../fixtures/build_module_data_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("listed: true true"), "{messages}");
}

/// Lean code reads imported constants via `Environment.constants.map₁`: folding over its keys and looking up module indices.
#[test]
fn const2modidx_reads_as_a_map() {
    check_project(&[("CompPoly", include_str!("../fixtures/const2modidx_keys.lean"))]);
}

/// A constant's `FunInfo` is the environment's, made in a fresh `Meta.Context` (`realizeValue`): the caller's
/// unfolding predicate does not hide a `Decidable` instance parameter behind `DecidableLT`.
#[test]
fn fun_info_of_a_constant_is_made_in_a_fresh_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_info_default_context.lean"))]);
}

/// A structure named `A.B` elaborates inside namespace `A` through its last attribute: `mk_iff` names its theorem
/// there.
#[test]
fn structure_attributes_run_in_its_namespace() {
    check_project(&[("CompPoly", include_str!("../fixtures/structure_namespace_attrs.lean"))]);
}

/// In the public scope a default instance of a privately imported module is not tried (`getDefaultInstances`).
#[test]
fn public_scope_skips_privately_imported_default_instances() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/default_instance_private_producer.lean")),
        ("CompPoly", include_str!("../fixtures/default_instance_private_consumer.lean")),
    ]);
}

/// A source with CRLF line endings parses as its LF form.
#[test]
fn crlf_sources_parse_as_lf() {
    check_project(&[("CompPoly", include_str!("../fixtures/crlf_source.lean"))]);
}

/// `Meta.check`'s application type mismatch prints in the local context it was thrown in.
#[test]
fn check_app_type_mismatch_in_its_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/check_app_type_mismatch_context.lean"))]);
}

/// An eta argument for a left-out explicit parameter has a fresh name: a named argument's value refers to the outer
/// local of the parameter's name.
#[test]
fn eta_arguments_take_fresh_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/eta_arg_fresh_name.lean"))]);
}

/// A match alternative's constraints are solved in the goal's local context, where its discriminants are.
#[test]
fn match_leaf_goal_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_leaf_goal_context.lean"))]);
}

/// Lean code's `Kernel.check` runs the kernel on the term itself, and a refusal is the kernel's structured exception
/// (`Kernel.Exception.invalidProj` for an out-of-range projection), as `addDecl`'s is.
#[test]
fn kernel_check_exception() {
    check_project(&[("CompPoly", include_str!("../fixtures/kernel_check_exception.lean"))]);
}

/// `leap` as an install under `root` has it: `ROOT/bin/leap`, and a home whose user cache holds the toolchain set this
/// checkout's revision reads (and the host's native objects); with Lean's toolchains' `ELAN_HOME`.
fn leap_install(root: &std::path::Path) -> (PathBuf, PathBuf, PathBuf) {
    use std::{fs, os::unix::fs::symlink};
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let elan = std::env::var_os("ELAN_HOME").map_or_else(|| home.join(".elan"), PathBuf::from);
    let set = toolchain_set();
    let leap = root.join("bin/leap");
    fs::create_dir(leap.parent().unwrap()).unwrap();
    symlink(env!("CARGO_BIN_EXE_leap-elab"), &leap).unwrap();
    let leap_home = root.join("home");
    let cache = leap_home.join(".cache/leap");
    fs::create_dir_all(cache.join("toolchains")).unwrap();
    symlink(set, cache.join("toolchains").join(env!("LEAN_ELAN"))).unwrap();
    symlink(home.join(".cache/leap/native"), cache.join("native")).unwrap();
    (leap, leap_home, elan)
}

/// Each lakefile elaborates with its own declarations, including Lake's generated `_package`.
#[test]
fn frontend_lakefiles_check_in_separate_environments() {
    use std::fs;
    let fixture = Project::temporary("lakefiles");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    for (name, bin) in [("stock", elan.join("toolchains").join(toolchain).join("bin/lake")), ("leap", leap)] {
        let workspace = root.join(name);
        fs::create_dir_all(workspace.join("dependency")).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.lean", include_str!("../fixtures/frontend_lakefiles/lakefile.lean")),
            ("dependency/lakefile.lean", include_str!("../fixtures/frontend_lakefiles/dependency/lakefile.lean")),
            ("Root.lean", "import Dep\nexample : dependencyValue = 2 := rfl\n"),
            ("dependency/Dep.lean", "def dependencyValue : Nat := 2\n"),
        ] {
            fs::write(workspace.join(path), source).unwrap();
        }
        let mut command = Command::new(bin);
        if name == "leap" {
            command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache());
        }
        command.current_dir(&workspace).args(["build", "Root"]).env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        assert!(output.status.success(), "{name}:\n{}\n{}", String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr));
    }
}

/// A workspace whose `lakefile.lean` declares a `script update` (colliding with a root-level helper name if
/// `LakeOptions.lean` were un-namespaced) resolves options both on the cold run that writes `lakefile.olean`
/// and on the warm run that reads the cached `lakefile.olean` back.
#[test]
fn lake_options_reads_cached_script_named_update() {
    let fixture = Project::temporary("lake_script_update");
    let root = &fixture.0;
    let (_leap, leap_home, elan) = leap_install(root);
    let workspace = root.join("ws");
    std::fs::create_dir_all(&workspace).unwrap();
    for (path, source) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.lean", "import Lake\nopen Lake DSL\n\npackage testpkg\n\nscript update do\n  return 0\n\n@[default_target]\nlean_lib TestLib\n"),
        ("TestLib.lean", "def x : Nat := 1\n"),
    ] {
        std::fs::write(workspace.join(path), source).unwrap();
    }
    let run_once = |label: &str| {
        let _ = std::fs::remove_dir_all(leap_home.join(".cache/leap/options"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        command.current_dir(&workspace)
            .args(["lake-options", workspace.to_str().unwrap(), "TestLib"])
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        assert!(
            output.status.success(),
            "{label}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        let parsed: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{label}: parse stdout JSON ({e}): {}", String::from_utf8_lossy(&output.stdout)));
        assert!(parsed.get("TestLib").is_some(), "{label}: missing TestLib in {parsed}");
    };
    run_once("cold (writes lakefile.olean)");
    assert!(
        !workspace.join(".lake/config").exists(),
        "cold lake-options run must not create or touch stock .lake/config",
    );
    let has_olean = std::fs::read_dir(workspace.join(".lake/leap/config"))
        .into_iter().flatten().flatten()
        .any(|e| e.path().join("lakefile.olean").is_file());
    assert!(has_olean, "expected cold lake-options run to write a cached lakefile.olean under .lake/leap/config");
    run_once("warm (reads cached lakefile.olean)");
    assert!(
        !workspace.join(".lake/config").exists(),
        "warm lake-options run must not create or touch stock .lake/config",
    );
}

/// Native `toml_workspace` must serialize module `settings` byte-identically to `LakeOptions` (alphabetical object
/// keys matching `Lean.Json.compress`) so a `lakefile.toml` workspace reuses `UserCache` artifacts produced by a
/// `lakefile.lean` workspace without rebuilding modules that declare `leanOptions`.
#[test]
fn toml_workspace_settings_match_lake_options_and_reuse_user_cache() {
    use std::fs;
    let fixture = Project::temporary("toml_settings_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);

    let ws_lean = root.join("ws_lean");
    let ws_toml = root.join("ws_toml");
    fs::create_dir_all(&ws_lean).unwrap();
    fs::create_dir_all(&ws_toml).unwrap();
    let src = "def x : Nat := 1\n";
    let tc = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    fs::write(ws_lean.join("lean-toolchain"), tc).unwrap();
    fs::write(
        ws_lean.join("lakefile.lean"),
        concat!(
            "import Lake\nopen Lake DSL\n\n",
            "package testpkg where\n",
            "  leanOptions := #[\n",
            "    ⟨`pp.unicode.fun, true⟩,\n",
            "    ⟨`autoImplicit, false⟩,\n",
            "    ⟨`maxSynthPendingDepth, 3⟩,\n",
            "    ⟨`weak.linter.mathlibStandardSet, true⟩\n",
            "  ]\n\n",
            "@[default_target]\n",
            "lean_lib TestLib\n",
        ),
    )
    .unwrap();
    fs::write(ws_lean.join("TestLib.lean"), src).unwrap();

    fs::write(ws_toml.join("lean-toolchain"), tc).unwrap();
    fs::write(
        ws_toml.join("lakefile.toml"),
        concat!(
            "name = \"testpkg\"\n",
            "defaultTargets = [\"TestLib\"]\n\n",
            "[leanOptions]\n",
            "pp.unicode.fun = true\n",
            "autoImplicit = false\n",
            "maxSynthPendingDepth = 3\n",
            "weak.linter.mathlibStandardSet = true\n\n",
            "[[lean_lib]]\n",
            "name = \"TestLib\"\n",
        ),
    )
    .unwrap();
    fs::write(ws_toml.join("TestLib.lean"), src).unwrap();

    let run_build_in = |ws: &std::path::Path, label: &str| {
        let mut command = Command::new(&leap);
        command
            .current_dir(ws)
            .args(["build", "TestLib"])
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        assert!(
            output.status.success(),
            "{label}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        String::from_utf8_lossy(&output.stdout).into_owned()
    };

    let extract_settings = |ws: &std::path::Path| -> String {
        #[derive(serde::Deserialize)]
        struct PlanMod {
            name: String,
            settings: Box<serde_json::value::RawValue>,
        }
        #[derive(serde::Deserialize)]
        struct Plan {
            modules: Vec<PlanMod>,
        }
        let bytes = fs::read(ws.join(".lake/leap/plan.json")).expect("plan.json");
        let plan: Plan = serde_json::from_slice(&bytes).expect("parse plan.json");
        plan.modules
            .into_iter()
            .find(|m| m.name == "TestLib")
            .expect("TestLib in plan.json")
            .settings
            .get()
            .to_owned()
    };

    let lean_out = run_build_in(&ws_lean, "lakefile.lean build");
    assert!(lean_out.contains("Built TestLib"), "expected cold build in ws_lean:\n{lean_out}");
    let lean_settings = extract_settings(&ws_lean);

    let toml_out = run_build_in(&ws_toml, "lakefile.toml build");
    let toml_settings = extract_settings(&ws_toml);
    assert_eq!(
        toml_settings, lean_settings,
        "toml_workspace and LakeOptions must emit byte-identical settings JSON"
    );
    assert!(
        !toml_out.contains("Built TestLib") && toml_out.contains("1 module cached"),
        "expected lakefile.toml workspace to hit UserCache from lakefile.lean build:\n{toml_out}"
    );
    assert!(
        !ws_toml.join(".lake/leap/config").exists(),
        "expected ws_toml to resolve via native toml_workspace without LakeOptions"
    );
}

#[test]
fn empty_environment_is_the_engines() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/empty_environment.lean"))]);
}

/// An import root of a running program may not import a module of the build its own module does not import: the
/// process building a module holds only its imports, so it has neither that module's constants nor its kernel section,
/// and `importModules` says so. Stock imports any module built before.
#[test]
fn an_import_root_refuses_a_build_module_its_module_does_not_import() {
    let files = [
        ("Aeneas", include_str!("../fixtures/root_build_module_producer.lean")),
        ("AeneasMeta", include_str!("../fixtures/root_build_module_consumer.lean")),
    ];
    let project = fixture(&files);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "AeneasMeta", &[]);
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap_or_default();
    assert!(stderr.contains("importModules: Aeneas is not loaded in this process") || status.contains("importModules: Aeneas is not loaded in this process"),
        "{stderr}\n{status}");
}

/// An importer's `#print axioms` of a structure reads the axioms its module exported for it, which stock collects
/// walking the module's constants in its constant map's order: a structure first reached from its constructor's
/// type has none of its fields' axioms (`S9`, `S15` and `S27` of the fixture's).
#[test]
fn exported_axioms_in_stocks_walk_order() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/exported_axioms_order_a.lean")),
        ("CompPoly", include_str!("../fixtures/exported_axioms_order_root.lean")),
    ]);
}

/// `leap exe` runs a program that imports Lean and whose imports' initializers run a task before its `main` runs: the
/// task begins and ends with no elaborator.
#[test]
fn leap_exe_runs_a_program_whose_initializer_runs_a_task() {
    use std::fs;
    let fixture = Project::temporary("exe");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let workspace = root.join("workspace");
    fs::create_dir_all(&workspace).unwrap();
    for (path, source) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.lean", "import Lake\nopen Lake DSL\n\npackage prog\n\nlean_lib Prog\n\nlean_exe prog where\n  root := `Main\n"),
        // `IO.Process.output` reads the child's output in a task it waits for, as Mathlib's `Cache.IO` does in one.
        ("Prog.lean", "initialize answer : Nat ← do\n  let out ← IO.Process.output { cmd := \"echo\", args := #[\"41\"] }\n  return out.stdout.trimAscii.toString.toNat!\n"),
        ("Main.lean", "import Lean\nimport Prog\n\ndef main : IO Unit :=\n  IO.println s!\"task said {answer + 1}\"\n"),
    ] {
        fs::write(workspace.join(path), source).unwrap();
    }
    let mut command = Command::new(leap);
    command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
        .current_dir(&workspace).args(["exe", "prog"]).env("LAKE_NO_CACHE", "1")
        .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
    let output = run_fixture_command(&mut command);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success() && stdout.contains("task said 42"), "{stdout}\n{}", String::from_utf8_lossy(&output.stderr));
}

/// A lanes build whose kernel worker restages after every module it installs (`LEAP_KERNEL_RESTAGE_BYTES`) builds
/// what a build that never restages builds, artifact for artifact: the importer's lane takes its kernel worker from a
/// worker that maps an image of its imports.
#[test]
fn a_restaged_kernel_worker_builds_what_one_that_never_restages_builds() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let build = |name: &str, bytes: &str| {
        let out = project.0.join(name);
        let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_KERNEL_RESTAGE_BYTES", bytes.into())]);
        assert_eq!(statuses(&out, &stderr).len(), 3);
        (out, stderr)
    };
    let (restaged, stderr) = build("restaged", "1");
    assert!(stderr.lines().any(|l| l.starts_with("kernel restage 1: ")), "{stderr}");
    assert!(!stderr.contains("skipped"), "{stderr}");
    let (unrestaged, stderr) = build("unrestaged", "18446744073709551615");
    assert!(!stderr.contains("kernel restage"), "{stderr}");
    let hashes = artifacts(&restaged);
    assert_eq!(artifacts(&unrestaged), hashes);
    for (module, hash) in hashes {
        let path = PathBuf::from("artifacts").join(format!("{hash}.oleap"));
        assert_eq!(std::fs::read(unrestaged.join(&path)).unwrap(), std::fs::read(restaged.join(path)).unwrap(), "{module}");
    }
}

/// Restoring a module artifact in a lanes build keeps imported theorem proofs lazy (`K_THM_VAL`) and
/// materializes the exact proof expression when Lean meta code projects `TheoremVal.value`.
#[test]
fn restored_artifact_materializes_lazy_theorem_proof_on_value_projection() {
    let producer = "\
theorem lazy_proof_thm (a b : Nat) (h : a = b) : b = a := Eq.symm h
";
    let consumer = "\
import CompPoly.Data.Bytes.Bias
import Lean.Elab.Command

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some (.thmInfo val) := env.find? `lazy_proof_thm
    | throwError \"missing lazy_proof_thm\"
  unless val.levelParams.isEmpty do
    throwError \"unexpected levelParams\"
  -- Projecting `val.value` forces the lazy `K_THM_VAL` handle to decode the proof from the mapped `.oleap`.
  let proof := val.value
  let mut hasSymm := false
  for c in proof.getUsedConstants do
    if c == ``Eq.symm then hasSymm := true
  unless hasSymm do
    throwError \"materialized theorem proof missing Eq.symm: {proof}\"
  -- Add a renamed theorem using the materialized proof so the kernel also checks it.
  liftCoreM <| addDecl <| .thmDecl {
    name := `lazy_proof_thm_copy
    levelParams := val.levelParams
    type := val.type
    value := proof
  }

example (x y : Nat) (h : x = y) : y = x := lazy_proof_thm_copy x y h
";
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", producer),
        ("CompPoly", consumer),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 2, "{stderr}");
}

/// A module sees the initializers of its import closure alone. In one lane, a module built after a sibling it does not
/// import sees neither the option the sibling registers nor what the dependency modules the sibling imports register
/// (a parser alias, an option, a simp set), and their importer sees them.
#[test]
fn a_sibling_module_s_initializers_do_not_leak() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/initializers_sibling_a.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/initializers_sibling_b.lean")),
        ("CompPoly", include_str!("../fixtures/initializers_sibling_c.lean")),
    ]);
}

/// The build's kernel process killed mid-build (a module's `#eval` kills it once): the zygote starts another from its
/// sources, the lanes that lost their sessions build their modules again, and every module builds.
#[test]
fn a_killed_kernel_process_costs_no_module() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/kernel_host_killed_once.lean")),
        ("CompPoly", include_str!("../fixtures/lanes_crash_importer.lean")),
    ]);
    let out = project.0.join("out");
    let killed = project.0.join("killed");
    std::fs::create_dir(&killed).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_KILL_KERNEL_ONCE", killed.clone())]);
    assert!(killed.join("killed").is_file(), "{stderr}");
    assert!(stderr.contains("starting one from its sources"), "{stderr}");
    let rows = rows(&out);
    assert_eq!(rows.len(), 4, "{rows:?}\n{stderr}");
    for row in &rows {
        assert_eq!(row["status"], "built", "{row}\n{stderr}");
    }
}

/// A workspace capture omits its root. The root's replay must survive a lost kernel
/// so that a later module can still use its theorem after the restart.
#[test]
fn a_killed_kernel_recovers_a_projected_workspace_root() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("CompPoly");
    let dir = &project.0;
    let write = |path: &str, body: &str| std::fs::write(dir.join(path), body).unwrap();
    write("lean-toolchain", include_str!("../../lean-meta/lean-toolchain"));
    write("lakefile.toml", "name = \"CompPoly\"\n[[lean_lib]]\nname = \"CompPoly\"\n");
    for subdir in ["Bytes", "Classes", "Option"] {
        std::fs::create_dir_all(dir.join("CompPoly/Data").join(subdir)).unwrap();
    }
    // A cold capture requires at least 256 installed workspace modules.
    let mut imports = String::from("module\n");
    for i in 0..256 {
        write(&format!("CompPoly/Data/A{i}.lean"), &format!("module\npublic def part{i} := {i}\n"));
        imports.push_str(&format!("public import CompPoly.Data.A{i}\n"));
    }
    write("CompPoly/Data/Bytes/Bias.lean", &imports);
    write("CompPoly/Data/Classes/LawfulBEq.lean",
        "module\npublic import CompPoly.Data.Bytes.Bias\npublic theorem checkpointFixtureUsesDup : 2 + 2 = 4 := rfl\n");
    write("CompPoly/Data/Option/Lemmas.lean", include_str!("../fixtures/kernel_host_killed_once.lean"));
    write("CompPoly.lean", "import CompPoly.Data.Option.Lemmas\nexample : 2 + 2 = 4 := checkpointFixtureAfterKill\n");

    let build = |target: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(["build", "--offline", "--no-olean", "-j", "3", target]).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_CACHE").env("LEAP_LOG_STARTUP", "1")
            .env("LEAP_NO_INSTR", "1").env("LEAP_TEST_KILL_KERNEL_ONCE", dir);
        let output = run_fixture_command(&mut cmd);
        assert!(output.status.success(), "{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    };
    build("+CompPoly.Data.Classes.LawfulBEq");
    build("+CompPoly");
    let log = std::fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap();
    assert!(dir.join("killed").is_file(), "{log}");
    assert!(log.contains("kernel.image: projected") && log.contains("replaying 1"), "{log}");
    assert!(log.contains("starting one from its sources"), "{log}");
}

/// Lean metaprograms query string literals in the imported String environment.
#[test]
fn kernel_queries_accept_string_literals() {
    check_project(&[("CompPoly", include_str!("../fixtures/kernel_query_string.lean"))]);
}

#[test]
fn kernel_queries_follow_the_checked_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/checked_query_environment.lean"))]);
}

#[test]
fn staged_kernel_queries_use_the_declarations_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/staged_query.lean"))]);
}

#[test]
fn pending_auxiliary_times_out_before_publication() {
    let source = concat!(include_str!("../fixtures/staged_query.lean"), r#"
theorem pendingLow : True := by stageQuery 100 deferred

run_meta do
  let env ← getEnv
  let _ ← getConstInfo `pendingLow.auxiliary
  if (env.toKernelEnv.find? `pendingLow.auxiliary).isSome || (Kernel.check env {} (mkConst `pendingLow.auxiliary)).isOk then
    throwError "published exhausted auxiliary"
"#);
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, source)], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert_eq!(messages.matches("error:").count(), 1, "{messages}\n{stderr}");
    assert!(messages.contains("error: (kernel) deterministic timeout"), "{messages}\n{stderr}");
}

/// Auxiliary declarations queued during a Lean command survive a speculative rollback even when a nested Lean callback
/// ran `commit_command_aux` inside the rolled-back branch.
#[test]
fn command_aux_survives_speculative_commit_rollback() {
    check_project(&[("Aeneas", include_str!("../fixtures/command_aux_backtrack.lean"))]);
}

/// Two parallel `leap build` runs in separate worktrees sharing one `~/.cache/leap` at default parallelism both pass
/// cleanly without kernel import races, duplicate-module errors, or skipped kernel restages.
#[test]
fn concurrent_worktree_builds_sharing_user_cache_both_pass() {
    use std::fs;
    let fixture = Project::temporary("concurrent-worktrees");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lakefile = "import Lake\nopen Lake DSL\n\npackage shared\n\n@[default_target]\nlean_lib Shared\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let mut files: Vec<(String, String)> = vec![
        ("lean-toolchain".into(), toolchain.into()),
        ("lakefile.lean".into(), lakefile.into()),
        ("Shared/Base.lean".into(), "def sharedBase : Nat := 7\n".into()),
    ];
    for i in 0..6 {
        files.push((
            format!("Shared/Mid{i}.lean"),
            format!("import Shared.Base\ndef sharedMid{i} : Nat := sharedBase + {i}\n"),
        ));
    }
    for i in 0..6 {
        let j = (i + 1) % 6;
        files.push((
            format!("Shared/Hi{i}.lean"),
            format!("import Shared.Mid{i}\nimport Shared.Mid{j}\ndef sharedHi{i} : Nat := sharedMid{i} + sharedMid{j}\n"),
        ));
    }
    let mut top = String::new();
    for i in 0..6 {
        top.push_str(&format!("import Shared.Hi{i}\n"));
    }
    top.push_str("theorem sharedTop : sharedHi0 + sharedHi1 + sharedHi2 + sharedHi3 + sharedHi4 + sharedHi5 = 114 := rfl\n");
    files.push(("Shared.lean".into(), top));

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2");
    for ws in [&ws1, &ws2] {
        fs::create_dir_all(ws.join("Shared")).unwrap();
        for (rel, body) in &files {
            fs::write(ws.join(rel), body).unwrap();
        }
    }

    let spawn_build = |ws: &std::path::Path| {
        let mut command = Command::new(&leap);
        command.env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_KERNEL_RESTAGE_BYTES", "1")
            .env_remove("LEAP_BUILD_LANES")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(ws)
            .args(["build"]);
        command
    };

    // Launch both worktrees simultaneously on the same shared user cache (with a slight stagger on the second so its
    // lanes encounter mid-build cache hits written by the first worktree).
    let (out1, out2) = std::thread::scope(|s| {
        let h1 = s.spawn(|| {
            let mut c = spawn_build(&ws1);
            run_fixture_command(&mut c)
        });
        let h2 = s.spawn(|| {
            std::thread::sleep(std::time::Duration::from_millis(150));
            let mut c = spawn_build(&ws2);
            run_fixture_command(&mut c)
        });
        (h1.join().unwrap(), h2.join().unwrap())
    });

    for (label, ws, output) in [("wt1", &ws1, out1), ("wt2", &ws2, out2)] {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let log = fs::read_to_string(ws.join(".lake/leap/build.log")).unwrap_or_default();
        assert!(output.status.success(), "{label} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}\nlog:\n{log}");
        assert!(!stdout.contains("kernel artifact import is not installed"), "{label} stdout:\n{stdout}");
        assert!(!stderr.contains("kernel artifact import is not installed"), "{label} stderr:\n{stderr}");
        assert!(!log.contains("kernel artifact import is not installed"), "{label} log:\n{log}");
        assert!(!stdout.contains("is entered already"), "{label} stdout:\n{stdout}");
        assert!(!stderr.contains("is entered already"), "{label} stderr:\n{stderr}");
        assert!(!log.contains("is entered already"), "{label} log:\n{log}");
        assert!(!log.contains("must contain exactly the requested modules in replay order"), "{label} log:\n{log}");
    }
}

/// A fresh worktree whose paths have lengths of the other parity reuses dependency modules an earlier worktree cached
/// once their linters that observe `Core.Context.fileName` (reading package-relative files and memoizing in a
/// `Std.Mutex`) give the same result there, and the entries verified so serve any other worktree with no
/// verification; static relative `include_str`, self-created temp files and external binaries stay portable. A
/// package-file edit invalidates; a checkout-dependent output, derived length or `IO.Ref` memoization of one is the
/// worktree's own.
#[test]
fn cross_worktree_dependency_set_verifies_file_name_linter_and_temp_reads() {
    use std::fs;
    let fixture = Project::temporary("cross-wt-deps");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let ext_tool = root.join("ext-tool/tool.bin");
    fs::create_dir_all(ext_tool.parent().unwrap()).unwrap();
    fs::write(&ext_tool, "tool-v1\n").unwrap();

    let dep_lakefile = "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n";
    let app_lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\nrequire dep from \"packages/dep\"\n\n@[default_target]\nlean_lib App\n";

    let rules_linter_mod = r#"import Lean
import Std.Sync.Mutex
open Lean Elab Command

namespace Dep.Rules

initialize rootCheckedMutex : Std.Mutex (Option Bool) ← Std.Mutex.new none

def rulesLinter : Linter where
  name := `Dep.Rules.rulesLinter
  run := fun stx => do
    if Parser.isTerminalCommand stx || stx.isOfKind ``Lean.Parser.Command.«set_option» then return
    let fn ← getFileName
    let fp : System.FilePath := fn
    let some depDir := fp.parent.bind (·.parent) | return
    let rootOk ← rootCheckedMutex.atomically do
      match ← get with
      | some b => return b
      | none =>
        let ok ← if ← (depDir / "Dep.lean").pathExists then
          pure !(← IO.FS.readFile (depDir / "Dep.lean")).isEmpty
        else
          pure false
        set (some ok)
        return ok
    unless rootOk do return
    let rulesTxt ← IO.FS.readFile (depDir / "config" / "rules.json")
    if rulesTxt.isEmpty then
      throwError "unexpected package layout"

initialize addLinter rulesLinter

end Dep.Rules
"#;

    // The first command leaves a code-quality task in the frontend.
    // The header linter observes the file name on the next command.
    let dep_linted_user = r#"import Dep.Rules.Linter

set_option pp.universes true

/-! A module with a header linter. -/

def lintedVal : Nat := 11
"#;

    let dep_include_str = r#"def assetMsg : String := include_str ".." / "assets" / "msg.txt"
"#;

    let dep_temp_and_tool = format!(
        r#"import Lean
open Lean Elab Command

#eval show CommandElabM Unit from do
  let toolTxt ← IO.FS.readFile "{}"
  let tmpOut ← IO.FS.withTempFile fun h p => do
    h.putStr "scratch"
    h.flush
    IO.FS.readFile p
  if toolTxt.isEmpty || tmpOut != "scratch" then
    throwError "unexpected temp/tool output"

def tempVal : Nat := 22
"#,
        ext_tool.display()
    );

    let dep_root = "import Dep.Rules.Linter\nimport Dep.LintedUser\nimport Dep.IncludeStr\nimport Dep.TempAndTool\n";
    let app_use = "import Dep.LintedUser\nimport Dep.IncludeStr\nimport Dep.TempAndTool\ndef appSum : Nat := lintedVal + tempVal + assetMsg.length\n";
    let app_embed = r#"import Lean
open Lean Elab Term

elab "this_file_path%" : term => do
  return mkStrLit (← getFileName)

def embeddedPath : String := this_file_path%
"#;
    let app_embed_len = r#"import Lean
open Lean Elab Term

elab "this_file_len%" : term => do
  return mkNatLit (← getFileName).utf8ByteSize

def embeddedLen : Nat := this_file_len%
"#;
    let app_len_linter = r#"import Lean
open Lean Elab Command

def lenLinter : Linter where
  name := `App.lenLinter
  run := fun _stx => do
    let n := (← getFileName).utf8ByteSize
    logInfo m!"lint.len={n}"

initialize addLinter lenLinter
"#;
    let app_use_len = r#"import App.LenLinter
def lenVal : Nat := 7
"#;
    // Adversarial negative control: caches `fileName.utf8ByteSize` into a global `IO.Ref` silently on command 1,
    // then logs the cached number on command 2 without touching `getFileName` again.
    let app_memo_linter = r#"import Lean
open Lean Elab Command

initialize leakedLenRef : IO.Ref (Option Nat) ← IO.mkRef none

def memoLinter : Linter where
  name := `App.memoLinter
  run := fun _stx => do
    match ← leakedLenRef.get with
    | none =>
      let n := (← getFileName).utf8ByteSize
      leakedLenRef.set (some n)
    | some n =>
      logInfo m!"memo.len={n}"

initialize addLinter memoLinter
"#;
    let app_use_memo = r#"import App.MemoLinter
def memoFirst : Nat := 1
def memoSecond : Nat := 2
"#;
    // Negative control: reading outside the package root (`../outside.txt`), a file another worktree names otherwise.
    let app_escape_linter = r#"import Lean
open Lean Elab Command

def escapeLinter : Linter where
  name := `App.escapeLinter
  run := fun _stx => do
    let fp : System.FilePath := (← getFileName)
    let some pkgDir := fp.parent.bind (·.parent) | return
    let outTxt ← IO.FS.readFile (pkgDir / ".." / "outside.txt")
    logInfo m!"escape.out={outTxt.trimAscii}"

initialize addLinter escapeLinter
"#;
    let app_use_escape = r#"import App.EscapeLinter
def escapeVal : Nat := 3
"#;

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2-longer");
    let ws3 = root.join("wt3");
    for (ws, tag) in [(&ws1, "wt1"), (&ws2, "wt2-longer"), (&ws3, "wt3")] {
        let dep = ws.join("packages/dep");
        fs::create_dir_all(dep.join("Dep/Rules")).unwrap();
        fs::create_dir_all(dep.join("config")).unwrap();
        fs::create_dir_all(dep.join("assets")).unwrap();
        fs::create_dir_all(ws.join("App")).unwrap();
        fs::write(dep.join("lean-toolchain"), toolchain).unwrap();
        fs::write(dep.join("lakefile.lean"), dep_lakefile).unwrap();
        fs::write(dep.join("Dep.lean"), dep_root).unwrap();
        fs::write(dep.join("Dep/Rules/Linter.lean"), rules_linter_mod).unwrap();
        fs::write(dep.join("config/rules.json"), "{\"ok\": true}\n").unwrap();
        fs::write(dep.join("assets/msg.txt"), "hello-widget").unwrap();
        fs::write(dep.join("Dep/LintedUser.lean"), dep_linted_user).unwrap();
        fs::write(dep.join("Dep/IncludeStr.lean"), dep_include_str).unwrap();
        fs::write(dep.join("Dep/TempAndTool.lean"), &dep_temp_and_tool).unwrap();

        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), app_lakefile).unwrap();
        fs::write(ws.join("App/Use.lean"), app_use).unwrap();
        fs::write(ws.join("App/EmbedPath.lean"), app_embed).unwrap();
        fs::write(ws.join("App/EmbedLen.lean"), app_embed_len).unwrap();
        fs::write(ws.join("App/LenLinter.lean"), app_len_linter).unwrap();
        fs::write(ws.join("App/UseLen.lean"), app_use_len).unwrap();
        fs::write(ws.join("App/MemoLinter.lean"), app_memo_linter).unwrap();
        fs::write(ws.join("App/UseMemo.lean"), app_use_memo).unwrap();
        fs::write(ws.join("App/EscapeLinter.lean"), app_escape_linter).unwrap();
        fs::write(ws.join("App/UseEscape.lean"), app_use_escape).unwrap();
        let expected_len = ws.join("App/EmbedLen.lean").to_string_lossy().len();
        fs::write(
            ws.join("App/CheckEmbed.lean"),
            format!(
                "import App.EmbedPath\nimport App.EmbedLen\nimport Lean\nopen Lean Elab Command\n#eval show CommandElabM Unit from do\n  unless (embeddedPath.splitOn \"/\").contains \"{tag}\" do\n    throwError s!\"stale path: {{embeddedPath}}\"\n  unless embeddedLen == {expected_len} do\n    throwError s!\"stale len: {{embeddedLen}} != {expected_len}\"\n"
            ),
        )
        .unwrap();
    }
    fs::write(root.join("outside.txt"), "from-parent\n").unwrap();

    let run_build = |ws: &std::path::Path, targets: &[&str]| {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env("LEAP_TEST_LINT_MODE", "worker")
            .env_remove("LEAP_BUILD_LANES")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(ws)
            .arg("build")
            .args(targets);
        run_fixture_command(&mut command)
    };

    // 1. Build in wt1 populates the shared user cache.
    let out1 = run_build(&ws1, &["App.Use", "App.CheckEmbed", "App.UseLen", "App.UseMemo", "App.UseEscape"]);
    let stdout1 = String::from_utf8_lossy(&out1.stdout);
    let stderr1 = String::from_utf8_lossy(&out1.stderr);
    assert!(out1.status.success(), "wt1 build failed:\nstdout:\n{stdout1}\nstderr:\n{stderr1}");

    let log = fs::read_to_string(ws1.join(".lake/leap/build.log")).unwrap();
    assert!(log.contains("linter worker: App.UseMemo:0"), "the silent write must reach the command worker:\n{log}");

    let mut rules_read = false;
    for entry in fs::read_dir(leap_home.join(".cache/leap/index")).unwrap() {
        let row: serde_json::Value = serde_json::from_slice(&fs::read(entry.unwrap().path()).unwrap()).unwrap();
        for read in row["reads"].as_array().into_iter().flatten() {
            if read["path"].as_str().is_some_and(|p| p.ends_with("/config/rules.json")) {
                assert_eq!(read["kind"], "parent_rel", "{read}");
                rules_read = true;
            }
        }
    }
    assert!(rules_read, "the header linter must read config/rules.json");

    // 2. Fresh worktree wt2-longer verifies Dep.LintedUser's linter and reuses every Dep module, building none.
    let out2 = run_build(&ws2, &["App.Use"]);
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(out2.status.success(), "wt2-longer build failed:\nstdout:\n{stdout2}\nstderr:\n{stderr2}");
    assert!(
        !stdout2.contains("Built Dep.") && !stderr2.contains("Built Dep."),
        "wt2-longer must not rebuild any Dep module:\nstdout:\n{stdout2}\nstderr:\n{stderr2}",
    );

    // 3. Verified at two paths of opposite parity, the entries are portable: wt3 reuses the dependency set whole.
    let out3 = run_build(&ws3, &["App.Use"]);
    let stdout3 = String::from_utf8_lossy(&out3.stdout);
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(out3.status.success(), "wt3 build failed:\nstdout:\n{stdout3}\nstderr:\n{stderr3}");
    assert!(
        !stdout3.contains("Building dependency set") && !stderr3.contains("Building dependency set"),
        "wt3 must reuse Dep from the shared cache without building the dependency set:\nstdout:\n{stdout3}\nstderr:\n{stderr3}",
    );

    // 4. Checkout-dependent outputs: direct path, derived length, length linter, cross-command IO.Ref memoizing linter
    // and out-of-package read are wt2-longer's own.
    let out_neg = run_build(&ws2, &["App.CheckEmbed", "App.UseLen", "App.UseMemo", "App.UseEscape"]);
    let stdout_e = String::from_utf8_lossy(&out_neg.stdout);
    let stderr_e = String::from_utf8_lossy(&out_neg.stderr);
    assert!(
        out_neg.status.success(),
        "wt2-longer negative controls failed:\nstdout:\n{stdout_e}\nstderr:\n{stderr_e}",
    );
    let len2 = ws2.join("App/UseLen.lean").to_string_lossy().len();
    let len_msg2 = fs::read_to_string(ws2.join(".lake/leap/build/App.UseLen.messages")).unwrap_or_default();
    assert!(
        len_msg2.contains(&format!("lint.len={len2}")),
        "length-leaking linter must give wt2-longer's length (expected lint.len={len2}):\n{len_msg2}",
    );
    let memo_len2 = ws2.join("App/UseMemo.lean").to_string_lossy().len();
    let memo_msg2 = fs::read_to_string(ws2.join(".lake/leap/build/App.UseMemo.messages")).unwrap_or_default();
    assert!(
        memo_msg2.contains(&format!("memo.len={memo_len2}")),
        "cross-command IO.Ref memoizing linter must give wt2-longer's length (expected memo.len={memo_len2}):\n{memo_msg2}",
    );
    assert!(
        stdout_e.contains("Built App.UseEscape") || stderr_e.contains("Built App.UseEscape"),
        "out-of-package read linter must build in wt2-longer:\nstdout:\n{stdout_e}\nstderr:\n{stderr_e}",
    );

    // 5. Editing wt2-longer's package-relative `config/rules.json` invalidates Dep.LintedUser.
    fs::write(ws2.join("packages/dep/config/rules.json"), "{\"ok\": false}\n").unwrap();
    let out5 = run_build(&ws2, &["App.Use"]);
    let stdout5 = String::from_utf8_lossy(&out5.stdout);
    let stderr5 = String::from_utf8_lossy(&out5.stderr);
    assert!(out5.status.success(), "wt2-longer rebuild after rules.json edit failed:\nstdout:\n{stdout5}\nstderr:\n{stderr5}");
    assert!(
        stdout5.contains("Building dependency set") || stderr5.contains("Building dependency set") || stdout5.contains("Built Dep.LintedUser"),
        "editing wt2-longer's config/rules.json must invalidate Dep.LintedUser:\nstdout:\n{stdout5}\nstderr:\n{stderr5}",
    );
}

/// Attributes and commands that observe `Core.Context.fileName` and strip the checkout prefix (storing only a
/// checkout-independent relative path in an environment extension) build again in a worktree whose paths have
/// lengths of the other parity, and their entries, the same there, then serve any worktree; invocations whose
/// extension state, logged messages, or parity-branching behavior depend on the checkout prefix are each worktree's
/// own.
#[test]
fn cross_worktree_dependency_set_promotes_file_name_attributes() {
    use std::fs;
    let fixture = Project::temporary("cross-wt-attr-file-name");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let pkg_lakefile = "import Lake\nopen Lake DSL\n\npackage pkg\n\n@[default_target]\nlean_lib Pkg\n";
    let app_lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\nrequire pkg from \"packages/pkg\"\n\n@[default_target]\nlean_lib App\n";

    let attr_mod = r#"import Lean
open Lean Elab Command

namespace Pkg.Tag

def relativeToPkg : AttrM String := do
  let name ← getFileName
  let elems := name.splitOn "/"
  let elems := (elems.map (String.splitOn (sep := "\\"))).flatten
  let elems := elems.filterMap (fun s => if s = "" then none else some s)
  let mut out := []
  let mut found := false
  for e in elems.reverse do
    if e = "Pkg" then
      found := true
      break
    out := e :: out
  if found
  then pure (List.foldl (fun s0 s1 => s0 ++ "/" ++ s1) "Pkg" out)
  else pure name

def mkExtension (name : Name := by exact decl_name%) :
    IO (SimpleScopedEnvExtension (String × String) (Array (String × String))) :=
  registerSimpleScopedEnvExtension {
    name := name
    initial := #[]
    addEntry := Array.push
  }

def mkTagAttr (extName : Name) (attrName : Name) (descr : String)
    : IO (SimpleScopedEnvExtension (String × String) (Array (String × String))) := do
  let ext ← mkExtension extName
  let attr : AttributeImpl := {
    name := attrName
    descr
    add := fun _declName stx attrKind => do
      let fileName ← relativeToPkg
      let pat := match stx with
        | Syntax.node _ _ args => if h : 1 < args.size then args[1].isStrLit?.getD "" else ""
        | _ => ""
      ScopedEnvExtension.add ext (pat, fileName) attrKind
  }
  registerBuiltinAttribute attr
  pure ext

syntax (name := tagItem) "tag_item" str : attr
initialize taggedItems : SimpleScopedEnvExtension (String × String) (Array (String × String)) ←
  mkTagAttr `taggedItemsExt `tagItem "Register tagged items"

syntax (name := tagType) "tag_type" str : attr
initialize taggedTypes : SimpleScopedEnvExtension (String × String) (Array (String × String)) ←
  mkTagAttr `taggedTypesExt `tagType "Register tagged types"

syntax (name := wrapDef) "wrap_def " ident : command

@[command_elab wrapDef] def elabWrapDef : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  elabCommand (← `(@[tag_item "wrap"] def $id : Nat := 7))

end Pkg.Tag
"#;

    let pkg_sub_alpha = r#"import Pkg.Tag.Attr

@[tag_item "sub::alpha"]
def alphaVal : Nat := 1
"#;
    let pkg_sub_beta = r#"import Pkg.Tag.Attr

def BetaTy : Type := String
attribute [tag_type "sub::beta"] BetaTy
"#;
    // A command elaborator forwarding a declaration whose attribute reads the file name, inside the command that adds
    // the declaration.
    let pkg_sub_delta = "import Pkg.Tag.Attr\n\nwrap_def deltaVal\n";
    let pkg_root = "import Pkg.Tag.Attr\nimport Pkg.Sub.Alpha\nimport Pkg.Sub.Beta\nimport Pkg.Sub.Delta\n";

    let app_use = r#"import Pkg.Sub.Alpha
import Pkg.Sub.Beta
import Pkg.Sub.Delta
import Lean
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let items := Pkg.Tag.taggedItems.getState env
  let tys := Pkg.Tag.taggedTypes.getState env
  unless items.any (fun (p, f) => p == "sub::alpha" && f == "Pkg/Sub/Alpha.lean") do
    throwError s!"unexpected taggedItems: {items}"
  unless tys.any (fun (p, f) => p == "sub::beta" && f == "Pkg/Sub/Beta.lean") do
    throwError s!"unexpected taggedTypes: {tys}"
  unless items.any (fun (p, f) => p == "wrap" && f == "Pkg/Sub/Delta.lean") && deltaVal == 7 do
    throwError s!"unexpected wrapped declaration: {items}"

def okVal : Nat := alphaVal
"#;

    // Negative control 1: module outside `Pkg.*` applying `@[tag_item]` falls back to the full checkout path.
    let app_outside = r#"import Pkg.Tag.Attr

@[tag_item "app::outside"]
def outsideVal : Nat := 2
"#;

    // Negative control 2: attribute branching on `fileName.utf8ByteSize % 2` (parity leak).
    let app_parity_attr = r#"import Lean
open Lean Elab Command

syntax (name := parityTag) "parity_tag" : attr

initialize do
  let attr : AttributeImpl := {
    name := `parityTag
    descr := "Logs filename byte-length parity"
    add := fun _declName _stx _kind => do
      let p := (← getFileName).utf8ByteSize % 2
      logInfo m!"attr.parity={p}"
  }
  registerBuiltinAttribute attr
"#;
    // Negative control 3: one command keeps the file name in a reference cell without inspecting it, and a linter
    // (which adds nothing) branches on the kept name's parity.
    let app_stash = r#"import Lean
open Lean Elab Command

initialize fileNameStash : IO.Ref String ← IO.mkRef ""

def stashLinter : Linter where
  name := `App.stashLinter
  run := fun _stx => do
    let s ← fileNameStash.get
    unless s.isEmpty do
      logInfo m!"stash.parity={s.utf8ByteSize % 2}"

initialize addLinter stashLinter
"#;
    let app_use_stash = "import App.Stash\nopen Lean Elab Command\nrun_cmd do fileNameStash.set (← getFileName)\ndef stashVal : Nat := 5\n";
    // Negative control 4: a command branching on the current directory's parity.
    let app_use_cwd = "import Lean\nopen Lean Elab Command\nrun_cmd do logInfo m!\"cwd.parity={(← IO.currentDir).toString.utf8ByteSize % 2}\"\n";
    let app_use_parity = r#"import App.ParityAttr

@[parity_tag]
def parityVal : Nat := 3
"#;

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2-longer");
    let ws3 = root.join("wt3");
    assert_ne!(
        ws1.join("App/UseParity.lean").to_string_lossy().len() % 2,
        ws2.join("App/UseParity.lean").to_string_lossy().len() % 2,
        "test workspaces must have opposite path length parity",
    );
    for (ws, tag) in [(&ws1, "wt1"), (&ws2, "wt2-longer"), (&ws3, "wt3")] {
        let pkg = ws.join("packages/pkg");
        fs::create_dir_all(pkg.join("Pkg/Tag")).unwrap();
        fs::create_dir_all(pkg.join("Pkg/Sub")).unwrap();
        fs::create_dir_all(ws.join("App")).unwrap();
        fs::write(pkg.join("lean-toolchain"), toolchain).unwrap();
        fs::write(pkg.join("lakefile.lean"), pkg_lakefile).unwrap();
        fs::write(pkg.join("Pkg.lean"), pkg_root).unwrap();
        fs::write(pkg.join("Pkg/Tag/Attr.lean"), attr_mod).unwrap();
        fs::write(pkg.join("Pkg/Sub/Alpha.lean"), pkg_sub_alpha).unwrap();
        fs::write(pkg.join("Pkg/Sub/Beta.lean"), pkg_sub_beta).unwrap();
        fs::write(pkg.join("Pkg/Sub/Delta.lean"), pkg_sub_delta).unwrap();

        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), app_lakefile).unwrap();
        fs::write(ws.join("App/Use.lean"), app_use).unwrap();
        fs::write(ws.join("App/Outside.lean"), app_outside).unwrap();
        fs::write(
            ws.join("App/CheckOutside.lean"),
            format!(
                "import App.Outside\nimport Lean\nopen Lean Elab Command\n#eval show CommandElabM Unit from do\n  let items := Pkg.Tag.taggedItems.getState (← getEnv)\n  unless items.any (fun (p, f) => p == \"app::outside\" && (f.splitOn \"/\").contains \"{tag}\") do\n    throwError s!\"stale outside span: {{items}}\"\n"
            ),
        )
        .unwrap();
        fs::write(ws.join("App/ParityAttr.lean"), app_parity_attr).unwrap();
        fs::write(ws.join("App/UseParity.lean"), app_use_parity).unwrap();
        fs::write(ws.join("App/Stash.lean"), app_stash).unwrap();
        fs::write(ws.join("App/UseStash.lean"), app_use_stash).unwrap();
        fs::write(ws.join("App/UseCwd.lean"), app_use_cwd).unwrap();
    }

    let run_build = |ws: &std::path::Path, targets: &[&str]| {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_LANES")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(ws)
            .arg("build")
            .args(targets);
        run_fixture_command(&mut command)
    };

    let out1 = run_build(&ws1, &["App.Use", "App.CheckOutside", "App.UseParity", "App.UseStash", "App.UseCwd"]);
    assert!(
        out1.status.success(),
        "wt1 build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr),
    );

    // 1. Fresh worktree wt2-longer builds the modules whose attributes observed their path again, the same.
    let out2 = run_build(&ws2, &["App.Use"]);
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(out2.status.success(), "wt2-longer App.Use failed:\nstdout:\n{stdout2}\nstderr:\n{stderr2}");

    // 2. The same at two paths of opposite parity, the entries are portable: wt3 reuses the dependency set whole.
    let out3 = run_build(&ws3, &["App.Use"]);
    let stdout3 = String::from_utf8_lossy(&out3.stdout);
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(out3.status.success(), "wt3 App.Use failed:\nstdout:\n{stdout3}\nstderr:\n{stderr3}");
    assert!(
        !stdout3.contains("Building dependency set") && !stderr3.contains("Building dependency set"),
        "wt3 must reuse the Pkg dependency set from the shared cache:\nstdout:\n{stdout3}\nstderr:\n{stderr3}",
    );

    // 3. Negative controls: a module outside `Pkg` (full path), a parity-branching attribute, a file name kept across
    // commands and the current directory give wt2-longer's own outputs.
    let out_neg = run_build(&ws2, &["App.CheckOutside", "App.UseParity", "App.UseStash", "App.UseCwd"]);
    let stdout_n = String::from_utf8_lossy(&out_neg.stdout);
    let stderr_n = String::from_utf8_lossy(&out_neg.stderr);
    assert!(
        out_neg.status.success(),
        "wt2-longer negative controls failed:\nstdout:\n{stdout_n}\nstderr:\n{stderr_n}",
    );
    let parity2 = ws2.join("App/UseParity.lean").to_string_lossy().len() % 2;
    let parity_msg2 = fs::read_to_string(ws2.join(".lake/leap/build/App.UseParity.messages")).unwrap_or_default();
    assert!(
        parity_msg2.contains(&format!("attr.parity={parity2}")),
        "parity-branching attribute must fail closed (expected attr.parity={parity2}):\n{parity_msg2}",
    );
    let stash_parity2 = ws2.join("App/UseStash.lean").to_string_lossy().len() % 2;
    let stash_msg2 = fs::read_to_string(ws2.join(".lake/leap/build/App.UseStash.messages")).unwrap_or_default();
    assert!(
        stash_msg2.contains(&format!("stash.parity={stash_parity2}")),
        "a file name kept across commands must fail closed (expected stash.parity={stash_parity2}):\n{stash_msg2}",
    );
    let cwd_parity2 = ws2.to_string_lossy().len() % 2;
    let cwd_msg2 = fs::read_to_string(ws2.join(".lake/leap/build/App.UseCwd.messages")).unwrap_or_default();
    assert!(
        cwd_msg2.contains(&format!("cwd.parity={cwd_parity2}")),
        "a command reading the current directory must fail closed (expected cwd.parity={cwd_parity2}):\n{cwd_msg2}",
    );
}

/// A module at its canonical path has the snapshot tasks (the linters) of its commands run inside each command, which is
/// watched for observing `fileName`. Lean runs them as tasks of their own, so the auxiliary declaration names after a
/// linted command are stock's, with one lane and with the default lanes.
#[test]
fn watched_commands_keep_auxiliary_names_after_linted_commands() {
    use std::fs;
    let fixture = Project::temporary("file-name-probe-aux-names");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let ws = root.join("ws");
    fs::create_dir_all(ws.join("App")).unwrap();
    fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(ws.join("lakefile.lean"), "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n").unwrap();
    // Stock Lean 4.36 names the matcher `f.match_1` and the auxiliary declaration after `f` `match_5`.
    let source = "module\npublic meta import Lean.Elab.Tactic.BuiltinTactic\npublic section\ndef f : Nat → Nat\n  | 0 => 1\n  | _ => 2\nrun_meta do Lean.logInfo (toString (← Lean.mkAuxDeclName `match))\n";
    for (module, lanes) in [("Probe", Some("1")), ("ProbeLanes", None)] {
        fs::write(ws.join(format!("App/{module}.lean")), source).unwrap();
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build", &format!("App.{module}")]);
        match lanes {
            Some(n) => command.env("LEAP_BUILD_LANES", n),
            None => command.env_remove("LEAP_BUILD_LANES"),
        };
        let out = run_fixture_command(&mut command);
        assert!(
            out.status.success(),
            "App.{module} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let messages = fs::read_to_string(ws.join(format!(".lake/leap/build/App.{module}.messages"))).unwrap_or_default();
        assert!(
            messages.contains(&format!("_private.App.{module}.0.match_5")),
            "App.{module} (lanes {lanes:?}) must name the auxiliary declaration as stock does:\n{messages}",
        );
    }
}

/// When a ready wave of modules whose `module_key`s are already in the user cache (`!unrecorded`) all miss the cache
/// because a shared import was rebuilt with a new artifact/interface, `publish_cached` must return `true` after marking
/// them uncached so `install` settles their imports (including cached siblings) before lane claim.
#[test]
fn uncached_importer_after_rebuild_settles_cached_sibling_import() {
    use std::fs;
    let fixture = Project::temporary("publish-cached-install");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n";
    let cached_src = "def cachedVal : Nat := 10\n";

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2");
    for (ws, dyn_val) in [(&ws1, "1"), (&ws2, "2")] {
        fs::create_dir_all(ws.join("App")).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("App/Dyn.lean"), format!("def dynVal : Nat := {dyn_val}\n")).unwrap();
        fs::write(ws.join("App/Cached.lean"), cached_src).unwrap();
        let mut root_imports = String::new();
        for i in 0..12 {
            fs::write(
                ws.join(format!("App/Top{i}.lean")),
                format!("import App.Dyn\nimport App.Cached\ndef topVal{i} : Nat := dynVal + cachedVal + {i}\n"),
            )
            .unwrap();
            root_imports.push_str(&format!("import App.Top{i}\n"));
        }
        fs::write(ws.join("App.lean"), root_imports).unwrap();
    }

    let run_build = |ws: &std::path::Path| {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "2")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(ws)
            .args(["build", "App"]);
        run_fixture_command(&mut command)
    };

    let out1 = run_build(&ws1);
    assert!(
        out1.status.success(),
        "wt1 build failed:\n{}\n{}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr),
    );
    let out2 = run_build(&ws2);
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    let log2 = fs::read_to_string(ws2.join(".lake/leap/build.log")).unwrap_or_default();
    assert!(
        out2.status.success(),
        "wt2 build failed:\nstdout:\n{stdout2}\nstderr:\n{stderr2}\nlog:\n{log2}",
    );
}

/// When two sibling modules privately imported into a `module` file independently realize the same
/// equation theorems (e.g. `eq_def` / catch-all `eq_N` whose proofs mention module-private
/// `_sparseCasesOn` auxiliaries), a downstream `module` that adopts those realizations from its
/// imports must not re-submit the adopted constants to the kernel worker as new declarations.
#[test]
fn diamond_private_realizations_reuse_imported_equations() {
    use std::fs;
    let fixture = Project::temporary("diamond-private-realize");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n";

    let ws = root.join("ws");
    fs::create_dir_all(ws.join("App")).unwrap();
    fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
    fs::write(ws.join("lakefile.lean"), lakefile).unwrap();

    fs::write(
        ws.join("App/Base.lean"),
        r#"module

public inductive T where
  | c0 (x : T)
  | c1 (x : T)
  | c2
  | c3
  | c4
  | c5
  | c6
  | c7
  | c8
  | c9

@[expose] public def peel : T → Nat
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/PrivA.lean"),
        r#"module
public import App.Base

theorem privA_eq_def (t : T) : peel t = match t with
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0 := peel.eq_def t

theorem privA_catch (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 :=
  peel.eq_3 t h h2
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/PrivB.lean"),
        r#"module
public import App.Base

theorem privB_eq_def (t : T) : peel t = match t with
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0 := peel.eq_def t

theorem privB_catch (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 :=
  peel.eq_3 t h h2
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/Mid.lean"),
        r#"module
public import App.Base
import App.PrivA
import App.PrivB

public def midTag : Nat := 1
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/User.lean"),
        r#"module
public import App.Mid

public theorem user_eq_def (t : T) : peel t = match t with
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0 := peel.eq_def t

public theorem user_catch (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 :=
  peel.eq_3 t h h2
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/Downstream.lean"),
        r#"module
public import App.User

public theorem downstream_uses_both (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 := by
  have _ := user_eq_def t
  exact peel.eq_3 t h h2
"#,
    )
    .unwrap();

    let run_build = || {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build", "App.Downstream"]);
        run_fixture_command(&mut command)
    };

    let out1 = run_build();
    let stdout1 = String::from_utf8_lossy(&out1.stdout);
    let stderr1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        out1.status.success(),
        "initial diamond private realization build failed:\nstdout:\n{stdout1}\nstderr:\n{stderr1}",
    );

    // Edit Downstream so User is restored from cache with its adopted realizations.
    fs::write(
        ws.join("App/Downstream.lean"),
        r#"module
public import App.User

public theorem downstream_uses_both (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 := by
  have _ := user_eq_def t
  have _ := user_catch t h h2
  exact peel.eq_3 t h h2
"#,
    )
    .unwrap();

    let out2 = run_build();
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        out2.status.success(),
        "warm diamond private realization build failed:\nstdout:\n{stdout2}\nstderr:\n{stderr2}",
    );
}

/// `subst_core` / `intro_subst_eq` must reject `let`-bound motives (matching Lean's `mkEqNDRec`/`mkEqRec`
/// binder-arity checks) so `unifyEq?` and `nomatch` fall back cleanly on equalities over `let`-declarations.
#[test]
fn nomatch_on_let_bound_equality_rejects_let_motive() {
    use std::fs;
    let fixture = Project::temporary("nomatch-let-eq");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n";

    let ws = root.join("ws");
    fs::create_dir_all(ws.join("App")).unwrap();
    fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
    fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
    fs::write(
        ws.join("App/NomatchLet.lean"),
        r#"inductive Tag where
  | ind (n : Nat)
  | ctor (n : Nat) (m : Nat)
  | recInfo (a b c : Nat)

def consumer (x : Tag)
    (_h1 : ∀ a b c, x = Tag.recInfo a b c → False)
    (_h2 : ∀ n m, x = Tag.ctor n m → False) : Nat :=
  match x with
  | .ind n => n
  | .ctor n m => False.elim (_h2 n m rfl)
  | .recInfo a b c => False.elim (_h1 a b c rfl)

def let_bound_nomatch (n : Nat) : Nat :=
  let c0 : Tag := .ind n
  consumer c0 (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)

theorem let_bound_nomatch_with_dep (n : Nat) : True := by
  let c0 : Tag := .ind n
  have hdep : c0 = .ind n := rfl
  let _ := hdep
  have _ : ∀ a b c, c0 = Tag.recInfo a b c → False := fun _ _ _ h => nomatch h
  exact trivial
"#,
    )
    .unwrap();

    let mut command = Command::new(&leap);
    command
        .env("HOME", &leap_home)
        .env("XDG_CACHE_HOME", leap_home.join(".cache"))
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_NATIVE", "off")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .current_dir(&ws)
        .args(["build", "App.NomatchLet"]);
    let out = run_fixture_command(&mut command);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "nomatch_on_let_bound_equality_rejects_let_motive failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
    );
}

/// `addDecl` of an inductive declaration refuses a type or constructor with metavariables, free variables or a
/// `_nested` name with stock's exception, before any other check and whatever the parameter count
/// (`environment::add_inductive`).
#[test]
fn inductive_declaration_terms_are_checked_first() {
    check_project(&[("Aeneas", include_str!("../fixtures/inductive_term_checks.lean"))]);
}

/// `addDecl` of an inductive declaration refuses loose bound variables in a type or constructor with Lean 4.37's
/// exception, after the metavariable and free-variable checks of the same term and before any other check.
#[test]
fn inductive_declaration_loose_bound_variables_are_checked_first() {
    check_project(&[("Aeneas", include_str!("../fixtures/inductive_loose_bvar_checks.lean"))]);
}

/// An asynchronous theorem whose proof never reaches `commitConst` (its type is not a proposition; its proof has
/// universe parameters its signature lacks; a runtime error) keeps the signature `commitSignature` committed and its
/// attributes: `#check`, `findConstVal?` and `findTask`'s signature show it, `find?` gives `mkFallbackConstInfo`, and
/// the kernel has no declaration, so `collectAxioms` finds none and a later proof using it fails there, its error before
/// the next command's messages, as stock's.
#[test]
fn abandoned_async_theorem_keeps_its_signature() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/async_theorem_abandoned.lean"))], &[module]);
    for width in ["0", "2"] {
        let out = project.0.join(width);
        let stderr = run_build(&project, &out, module, &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
        assert_eq!(row["status"], "failed", "{row}\n{stderr}");
        let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
        assert_eq!(messages, include_str!("../fixtures/async_theorem_abandoned.messages"), "width {width}: {row}\n{stderr}");
    }
}

/// Global import callbacks run before scoped entries are decoded against their result. Finalization
/// affects the global accumulator, and opening a scope adds the already decoded entries.
/// A hygienic name keeps its summary. An unrelated extension ending in `moduleSummary`
/// exports its own entries.
#[test]
fn scoped_imports_decode_after_globals_before_finalization() {
    check_project(&[
        ("Aeneas.Command", include_str!("../fixtures/scoped_import_definitions.lean")),
        ("Aeneas.Data", include_str!("../fixtures/scoped_import_entries.lean")),
        ("Aeneas.Tactic", include_str!("../fixtures/scoped_import_more.lean")),
        ("Aeneas", include_str!("../fixtures/scoped_import_consumer.lean")),
    ]);
}

#[test]
fn instance_priorities_preserve_natural_number_order_across_imports() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/instance_priority_producer.lean")),
        ("CompPoly", include_str!("../fixtures/instance_priority_consumer.lean")),
    ]);
}

/// Depth-1 bounded linter deferral runs every command's linters once in its own frozen environment after its
/// kernel batch finishes, so linters that only log on errors, silent `IO.Ref`-mutating linters, environment-reading
/// linters and stateful linters match stock Lean across async and `Elab.async false` commands.
#[test]
fn deferred_linters_observe_kernel_refusals_and_frozen_env() {
    let project = fixture_failing(&[
        ("Aeneas", include_str!("../fixtures/strict_linter_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/strict_linter_use.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "AeneasMeta", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/strict_linter_use.messages"));

    // A snapshot task whose error was already marked reported makes `hasErrors` true for async linters
    // while leaving the CLI build succeeding with no error reported (`Language/Basic.lean:417-423`).
    let clean = fixture_failing(&[
        ("Aeneas", include_str!("../fixtures/strict_linter_defs.lean")),
        ("AeneasMeta", "import Aeneas\nchildReportedErr\n"),
    ]);
    let clean_out = clean.0.join("out");
    let clean_stderr = run_build(&clean, &clean_out, "AeneasMeta", &[]);
    let clean_row = rows(&clean_out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap_or_else(|| panic!("{clean_stderr}"));
    assert_eq!(clean_row["status"], "built", "{clean_row}\n{clean_stderr}");
    let clean_msgs = std::fs::read_to_string(clean_out.join("AeneasMeta.messages")).unwrap();
    assert_eq!(clean_msgs, "2:0-2:16: info: ERR_ONLY_LINTER_SAW_ERROR\n");
}

/// In-place linters keep diagnostics on exceptions, discard their other state, and
/// leave each guarded command in the module linter's input exactly once.
#[test]
fn sync_linters_restore_state_and_keep_guarded_commands() {
    let project = fixture_failing(&[("Aeneas", include_str!("../fixtures/sync_linters.lean"))]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "Aeneas", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "Aeneas").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap();
    let actual: Vec<_> = messages.lines().map(|line| line.split_once(": ").unwrap().1).collect();
    assert_eq!(actual, [
        "info: elaboration",
        "info: first linter",
        "info: second linter",
        "info: first linter",
        "error: linter writingLinter failed: diagnostic",
        "info: second linter",
        "info: guards: 1",
    ]);
}

/// Two modules that declare a theorem of one name whose types differ only in a `let`'s `nonDep` (`have` against `let`):
/// Lean's import compares the types by `Expr` equality, so a module importing both is refused, naming the module that
/// declared the name first.
#[test]
fn import_refuses_copies_whose_types_differ_in_non_dep() {
    let importer = "CompPoly";
    let project = fixture_header_references(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/import_conflict_have.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/import_conflict_let.lean")),
        (importer, include_str!("../fixtures/import_conflict_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build_header_references(&project, &out, importer, &[]);
    let all = rows(&out);
    for dep in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"] {
        let r = all.iter().find(|r| r["module"] == dep).unwrap_or_else(|| panic!("{dep}: {stderr}"));
        assert_eq!((&r["status"], &r["onStandIns"]), (&"built".into(), &false.into()), "{r}\n{stderr}");
    }
    let row = all.into_iter().find(|r| r["module"] == importer).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!((&row["status"], &row["stage"]), (&"failed".into(), &"import".into()), "{row}\n{stderr}");
    assert_eq!(row["reason"], "import CompPoly.Data.Classes.LawfulBEq failed, environment already contains 'importConflictT' \
        from CompPoly.Data.Bytes.Bias", "{row}");
}

/// When module B transitively loads module A behind a private import (`Mid` does `module; import A`,
/// `B` does `module; import Mid`, so `A`'s theorem is in `B`'s `loaded` closure but not `visible`)
/// and declares the same theorem name with a type differing only in `let`'s `nonDep`, B must not
/// adopt A's loaded slot, so a module importing both A and B still sees both copies and fails.
#[test]
fn import_refuses_private_import_adopted_copies_differing_in_non_dep() {
    let importer = "CompPoly";
    let project = fixture_header_references(&[
        ("CompPoly.Bivariate.Bytes", "module\npublic theorem importConflictT : (have x := 1; x = x) := rfl\n"),
        ("CompPoly.Bivariate.CMvEquiv", "module\nimport CompPoly.Bivariate.Bytes\n"),
        ("CompPoly.Bivariate.Kronecker", "module\nimport CompPoly.Bivariate.CMvEquiv\nset_option cleanup.letToHave false in\npublic theorem importConflictT : (let x := 1; x = x) := rfl\n"),
        (importer, "import CompPoly.Bivariate.Bytes\nimport CompPoly.Bivariate.Kronecker\n"),
    ]);
    let out = project.0.join("out");
    let stderr = run_build_header_references(&project, &out, importer, &[]);
    let all = rows(&out);
    for dep in ["CompPoly.Bivariate.Bytes", "CompPoly.Bivariate.CMvEquiv", "CompPoly.Bivariate.Kronecker"] {
        let r = all.iter().find(|r| r["module"] == dep).unwrap_or_else(|| panic!("{dep}: {stderr}"));
        assert_eq!((&r["status"], &r["onStandIns"]), (&"built".into(), &false.into()), "{r}\n{stderr}");
    }
    let row = all.into_iter().find(|r| r["module"] == importer).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!((&row["status"], &row["stage"]), (&"failed".into(), &"import".into()), "{row}\n{stderr}");
    assert_eq!(row["reason"], "import CompPoly.Bivariate.Kronecker failed, environment already contains 'importConflictT' \
        from CompPoly.Bivariate.Bytes", "{row}");
}

/// Read-only diagnostic and frontend-linter frames must not shift `rt.host.runs` (`_uniq` IDs) for subsequent
/// elaboration commands: a `set_option doc.verso true` module whose preceding declaration is deferred
/// (`LEAP_TEST_LINT_MODE=defer`) on one build and linted synchronously in place (`LEAP_TEST_LINT_MODE=sync` →
/// `run_prepared_frontend_linters_sync`) on another must produce bit-identical artifacts and promote to a portable
/// user-cache entry across worktrees of opposite path-length parity.
#[test]
fn verso_docstring_artifact_matches_across_sync_and_deferred_linting() {
    use std::fs;
    let fixture = Project::temporary("verso-sync-defer");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let dep_lakefile = "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n";
    let app_lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\nrequire dep from \"packages/dep\"\n\n@[default_target]\nlean_lib App\n";

    // A module that:
    // 1. Triggers `FileNameVerdict::Full` (like `ProofWidgets.Data.Html.Elab`), so a second worktree must
    //    rebuild from scratch and compare artifacts via `write_conditional` to become portable.
    // 2. Has a preceding declaration whose frontend linting is forced deferred in wt1 (`LEAP_TEST_LINT_MODE=defer`)
    //    and forced in-place synchronous in wt2-longer (`LEAP_TEST_LINT_MODE=sync`).
    // 3. Follows with a `doc.verso true` declaration referencing a local parameter (`{name}`x``), which serializes
    //    the parameter's `_uniq` FVarId (encoding `rt.host.runs`) into `Lean.versoDocStringExt`.
    let dep_verso = r#"import Lean
set_option doc.verso true

open Lean Elab Command in
elab "observe_filename_def" n:ident : command => do
  let _ ← getFileName
  elabCommand (← `(def $n : Nat := 1))

observe_filename_def observedTag

def precedingDecl : Nat := observedTag + 1

/-- References the local parameter {name}`x` in a Verso docstring. -/
def versoWithLocalRef (x : Nat) : Nat := x + precedingDecl
"#;
    let dep_root = "import Dep.VersoFull\n";
    let app_use = "import Dep.VersoFull\ndef appVal : Nat := versoWithLocalRef 41\n";

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2-longer");
    let ws3 = root.join("wt3");
    for ws in [&ws1, &ws2, &ws3] {
        let dep = ws.join("packages/dep");
        fs::create_dir_all(dep.join("Dep")).unwrap();
        fs::create_dir_all(ws.join("App")).unwrap();
        fs::write(dep.join("lean-toolchain"), toolchain).unwrap();
        fs::write(dep.join("lakefile.lean"), dep_lakefile).unwrap();
        fs::write(dep.join("Dep.lean"), dep_root).unwrap();
        fs::write(dep.join("Dep/VersoFull.lean"), dep_verso).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), app_lakefile).unwrap();
        fs::write(ws.join("App/Use.lean"), app_use).unwrap();
    }

    let run_build = |ws: &std::path::Path, mode: &str| {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_LANES")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_PROFILE_BUILD")
            .env_remove("LEAP_TEST_LINT_MODE")
            .current_dir(ws)
            .args(["build", "App.Use"]);
        match mode {
            "defer" => { command.env("LEAP_TEST_LINT_MODE", "defer"); }
            "sync" => { command.env("LEAP_TEST_LINT_MODE", "sync"); }
            _ => {}
        }
        run_fixture_command(&mut command)
    };

    // Build 1 (wt1): force deferred linting on `precedingDecl`.
    let out1 = run_build(&ws1, "defer");
    assert!(
        out1.status.success(),
        "wt1 build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr),
    );

    // Build 2 (wt2-longer, opposite length parity): force synchronous linting on `precedingDecl`.
    let out2 = run_build(&ws2, "sync");
    assert!(
        out2.status.success(),
        "wt2-longer build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out2.stdout),
        String::from_utf8_lossy(&out2.stderr),
    );

    // Build 3 (wt3): Dep.VersoFull must now be portable in the shared cache (zero Dep rebuilds).
    let out3 = run_build(&ws3, "default");
    let stdout3 = String::from_utf8_lossy(&out3.stdout);
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(out3.status.success(), "wt3 build failed:\nstdout:\n{stdout3}\nstderr:\n{stderr3}");
    assert!(
        !stdout3.contains("Building dependency set") && !stderr3.contains("Building dependency set"),
        "wt3 must reuse Dep.VersoFull as portable after wt1 (deferred) + wt2-longer (sync):\nstdout:\n{stdout3}\nstderr:\n{stderr3}",
    );
}

/// Ordinary imports hide the body during kernel checking. A second path through an
/// `import all` makes the same body available to a private proof.
#[test]
fn kernel_observes_imported_definition_visibility() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/import_body_source.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/import_body_ordinary.lean")),
        ("CompPoly", include_str!("../fixtures/import_body_all.lean")),
    ]);
}

/// Both exports are unsafe axioms of the same proposition, so the two import paths agree.
#[test]
fn kernel_merges_unexposed_unsafe_proof_with_unsafe_axiom() {
    let files = [
        ("CompPoly.Bivariate.Bytes", "module\npublic unsafe def sameUnsafe : True := True.intro\n"),
        ("CompPoly.Bivariate.CMvEquiv", "module\npublic unsafe axiom sameUnsafe : True\n"),
        ("CompPoly", "module\nimport CompPoly.Bivariate.Bytes\nimport CompPoly.Bivariate.CMvEquiv\n"),
    ];
    let project = fixture_header_references(&files);
    let out = project.0.join("out");
    let stderr = run_build_header_references(&project, &out, "CompPoly", &[]);
    let all = rows(&out);
    for (name, _) in files {
        let row = all.iter().find(|r| r["module"] == name).unwrap_or_else(|| panic!("{name}: {stderr}"));
        assert_eq!((&row["status"], &row["onStandIns"]), (&"built".into(), &false.into()), "{row}\n{stderr}");
    }
}

/// Lean exports both members of an unsafe mutual declaration with their bodies.
#[test]
fn kernel_preserves_unexposed_mutual_definitions() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/import_body_mutual.lean")),
        ("CompPoly", include_str!("../fixtures/import_body_mutual_use.lean")),
    ]);
    let out = project.0.join("out");
    let hash = leap_elab::artifact::of_hex(&artifacts(&out)["CompPoly.Bivariate.Bytes"]).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
    let section = artifact.section(leap_elab::artifact::Section::Module).unwrap();
    let data: serde_json::Value = serde_json::from_slice(section).unwrap();
    let axioms = data["visibility"]["axioms"].as_array().unwrap();
    assert!(axioms.contains(&serde_json::json!(["fixtureSingleton"])));
    for member in ["fixtureLeft", "fixtureRight"] {
        assert!(!axioms.contains(&serde_json::json!([member])), "{member} exported as an axiom");
    }
}

#[test]
fn checker_thread_failure_is_an_internal_error() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("checker_failure.so");
    let marker = dir.join("failed");
    let cc = Command::new("cc").args(["-shared", "-fPIC", "tests/fixtures/checker_failure.c", "-ldl", "-pthread", "-o"])
        .arg(&shim).output().unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
    std::fs::write(dir.join("lean-toolchain"), include_str!("../../lean-meta/lean-toolchain")).unwrap();
    std::fs::write(dir.join("lakefile.toml"), "name = \"Example\"\ndefaultTargets = [\"Example\"]\n[[lean_lib]]\nname = \"Example\"\n").unwrap();
    let source = dir.join("Example.lean");
    let run = |inject: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(["-j", "3", "build", "--offline", "--no-olean"]).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "2").env("LEAP_NO_INSTR", "1");
        if inject {
            cmd.env("LD_PRELOAD", &shim).env("CHECKER_FAILURE_MARKER", &marker);
        }
        let output = run_fixture_command(&mut cmd);
        let text = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.status.code(), Some(i32::from(inject)), "{text}");
        text
    };
    std::fs::write(&source, "def a := 0\n").unwrap();
    run(false);
    std::fs::write(&source, "def a := 1\n").unwrap();
    let text = run(true);
    assert!(marker.exists(), "{text}");
    assert_eq!(text.lines().filter(|l| l.starts_with("error:")).count(), 1, "{text}");
    assert!(text.contains("error: unexpected internal error: kernel: cannot create checker thread:"), "{text}");
    assert!(!text.contains("(kernel)") && !text.contains("panicked") && !text.contains("✖"), "{text}");
    run(false);

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/checker_failure.py"]).arg(env!("CARGO_BIN_EXE_leap-elab")).arg(dir).arg(&shim).arg(&marker)
        .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_SOCKET").env_remove("LEAP_RUN_CACHE_DIR");
    let output = run_fixture_command(&mut cmd);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

fn compile_enospc_shim(shim: &std::path::Path) {
    let cc = Command::new("cc").args(["-shared", "-fPIC", "tests/fixtures/enospc.c", "-o"]).arg(shim).output().unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
}

#[test]
fn disk_full_cleans_up_dependency_sets_and_bundle_outputs() {
    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("enospc.so");
    compile_enospc_shim(&shim);
    let temp = dir.join("tmp");
    std::fs::create_dir(&temp).unwrap();
    let run = |args: &[&str], target: &str, path: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.args(args).current_dir(dir)
            .env("HOME", dir).env("TMPDIR", &temp).env("LEAP_TOOLCHAIN", toolchain_set())
            .env_remove("LEAP_RUN_CACHE_DIR").env_remove("LEAP_BUILD_CACHE")
            .env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
            .env("LD_PRELOAD", &shim).env("FULL_PATH", target);
        let output = run_fixture_command(&mut cmd);
        let text = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{target}: {text}");
        assert_eq!(text.lines().filter(|l| l.starts_with("error:")).count(), 1, "{text}");
        assert!(text.contains(path) && text.contains("No space left on device") && !text.contains("panicked"), "{text}");
        assert!(std::fs::read_dir(&temp).unwrap().next().is_none(), "{target}");
        assert!(!dir.join("programs").exists(), "{target}");
        if target == "bundle-copy" { assert!(text.contains("/lsp-server/"), "{text}"); }
    };
    std::fs::write(dir.join("head"), "").unwrap();
    std::fs::write(dir.join("parse"), r#"{"builtin":{"inits":[],"kinds":[]}}"#).unwrap();
    run(&["deps-empty", "head", "parse", "empty"], "builtin-parser.jsonl", "builtin-parser.jsonl");
    assert!(!std::fs::read_dir(dir).unwrap().any(|e| e.unwrap().file_name().as_encoded_bytes().starts_with(b"empty")));
    let bundle = ["bundle-programs", "programs"];
    run(&bundle, "StartupSeed.lean", "StartupSeed.lean");
    std::fs::create_dir(dir.join("existing")).unwrap();
    let marker = dir.join("existing/keep");
    std::fs::write(&marker, "keep").unwrap();
    run(&["bundle-programs", "existing"], "StartupSeed.lean", "StartupSeed.lean");
    assert_eq!(std::fs::read(marker).unwrap(), b"keep");
    run(&bundle, "bundle-copy", ".oleap");
    let cache = dir.join(".cache/leap");
    assert!(!cache.join("lsp-server").exists());
    assert!(!cache.join("resolver").exists());
    run(&["bundle-programs", "existing"], "bundle-copy", ".oleap");
    assert_eq!(std::fs::read(dir.join("existing/keep")).unwrap(), b"keep");
    assert!(!std::fs::read_dir(dir.join("existing")).unwrap().any(|e| e.unwrap().file_name().as_encoded_bytes().starts_with(b"helpers.capture.")));
}

#[test]
fn disk_full_in_raw_header_cleans_up_the_cli_directory() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("enospc.so");
    compile_enospc_shim(&shim);
    let temp = dir.join("tmp");
    std::fs::create_dir(&temp).unwrap();
    // A nested antiquotation loads the builtin parser from the toolchain snapshot.
    std::fs::write(dir.join("Example.lean"), "import $(x)\n").unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
    cmd.arg0("leap").args(["env", "lean", "Example.lean"]).current_dir(dir)
        .env("HOME", dir).env("TMPDIR", &temp).env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_BUILD_CACHE", dir.join("snapshots")).env("LEAP_NATIVE", "off")
        .env("LD_PRELOAD", shim).env("FULL_PATH", ".tmp/set-data.bin");
    let output = run_fixture_command(&mut cmd);
    let text = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert_eq!(text.lines().filter(|l| l.starts_with("error:")).count(), 1, "{text}");
    assert!(text.contains(".tmp/set-data.bin") && text.contains("No space left on device"), "{text}");
    assert!(!std::fs::read_dir(&temp).unwrap().any(|e| e.unwrap().file_name().as_encoded_bytes().starts_with(b"leap-raw-header-")));
}

/// Exercise the template protocol with the same eviction file and socket name the watchdog uses.
#[test]
fn lsp_template_reports_startup_failures() {
    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("faults.so");
    compile_enospc_shim(&shim);
    // Excluding no modules makes the whole toolchain the template base (DependencySet::key).
    let mut hash = blake3::Hasher::new();
    for line in std::fs::read_to_string(toolchain_set().join("modules.txt")).unwrap().lines() {
        let (_, artifact) = line.split_once(' ').unwrap();
        hash.update(blake3::Hash::from_hex(artifact).unwrap().as_bytes());
    }
    let base_key = serde_json::to_string(hash.finalize().as_bytes()).unwrap();
    let set = serde_json::to_string(&toolchain_set()).unwrap();
    let watchdog = std::process::id();
    let template = format!(r#"{{"spec":{{"set_dir":{set},"base":{{"Excluding":[]}},"base_key":{base_key},"roots":["Init"],"build_modules":[],"natives":{{}},"precompiled":[]}},"toolchain":{set},"src_search_path":null,"watchdog":{watchdog}}}"#);
    let key = blake3::hash(template.as_bytes());
    let socket = format!("leap-lsp-template-{watchdog}-{}", &key.to_hex()[..32]);
    let mut cmd = Command::new("python3");
    cmd.arg("tests/fixtures/template_failures.py").arg(env!("CARGO_BIN_EXE_leap-elab")).arg(template).arg(socket)
        .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_SOCKET").env_remove("LEAP_RUN_CACHE_DIR");
    let output = run_fixture_command(&mut cmd);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

/// A warm build cannot rely on its own output files to tell the caller it ran out of space.
#[test]
fn disk_full_skips_cache_writes_and_stops_on_required_output() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("enospc.so");
    let attempts = dir.join("attempts");
    compile_enospc_shim(&shim);
    std::fs::write(dir.join("lean-toolchain"), include_str!("../../lean-meta/lean-toolchain")).unwrap();
    std::fs::write(dir.join("lakefile.toml"), "name = \"Example\"\ndefaultTargets = [\"Example\"]\n[[lean_lib]]\nname = \"Example\"\n").unwrap();
    std::fs::create_dir(dir.join("Example")).unwrap();
    std::fs::write(dir.join("Example.lean"), "import Example.B\n").unwrap();
    std::fs::write(dir.join("Example/B.lean"), "import Example.A\ndef b := a\n").unwrap();
    let snapshots = dir.join("ws-snapshots");
    let run = |target: &str, code: i32| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(["-j", "3", "build", "--offline"]).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "2").env("LEAP_NO_INSTR", "1");
        if target == "lose-worker" {
            cmd.arg("+Example.A");
        }
        if target.starts_with(".tmp/") || target == "lose-worker" {
            // Require a fresh bootstrap image even when the toolchain bundles a complete one.
            cmd.env("LEAP_BUILD_CACHE", &snapshots);
        }
        if !target.is_empty() {
            cmd.env("LD_PRELOAD", &shim).env("FULL_PATH", target).env("IMAGE_ATTEMPTS", &attempts);
        }
        if target.starts_with("kernel") { cmd.env("LEAP_KERNEL_RESTAGE_BYTES", "1"); }
        let output = run_fixture_command(&mut cmd);
        let text = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.status.code(), Some(code), "{target}: {text}");
        text
    };
    let source = dir.join("Example/A.lean");
    std::fs::write(&source, "def a := 0\n#check a\n").unwrap();
    // A worker that dies before reporting the result must still be replayed in a single-module build.
    let replay = run("lose-worker", 0);
    assert!(attempts.exists(), "{replay}");
    std::fs::remove_file(&attempts).unwrap();
    std::fs::remove_dir_all(&snapshots).unwrap();
    run("", 0);
    for (i, (target, code, diagnostic)) in [
        (".tmp/kernel.image", 1, "error: prepare dependency kernel image"),
        (".tmp/sections.bin", 1, "error: prepare dependency kernel image"),
        (".tmp/set-data.bin", 1, "error: prepare dependency snapshot"),
        ("kernel", 0, "warning: write cache"),
        ("kernel-without-marker", 0, "warning: write cache"),
        ("kernel-then-claim", 1, "error: write module claim"),
        ("/index/", 0, "warning: write cache"),
        ("/claim-", 1, "error: write module claim"),
        ("/checkpoints/.", 1, "error: stage module checkpoint"),
        (".messages", 1, "error: write module messages"),
        ("/artifacts/.module-", 1, "error: store artifact"),
        ("/progress.jsonl", 1, "error: write"),
    ].into_iter().enumerate() {
        std::fs::write(&source, format!("def a := {}\n#check a\n", i + 1)).unwrap();
        let text = run(target, code);
        let messages: Vec<_> = text.lines().filter(|l| l.starts_with("error:") || l.starts_with("warning:")).collect();
        assert_eq!(messages.len(), 1, "{text}");
        assert!(messages[0].starts_with(diagnostic) && messages[0].contains("No space left on device"), "{text}");
        assert!(messages[0].contains(dir.to_str().unwrap()), "{text}");
        assert!(!text.contains("panicked") && !text.contains("✖"), "{text}");
        if target.starts_with(".tmp/") {
            assert!(messages[0].contains(snapshots.to_str().unwrap()) && messages[0].contains(target), "{text}");
            for entry in std::fs::read_dir(&snapshots).unwrap() {
                let path = entry.unwrap().path();
                assert!(!path.extension().is_some_and(|e| e == "tmp"), "partial snapshot: {path:?}");
            }
            // The snapshot can be complete even when writing its kernel image failed.
            std::fs::remove_dir_all(&snapshots).unwrap();
        }
        if target.starts_with("kernel") {
            if code == 0 { assert!(messages[0].contains("/lanes/kernel-"), "{text}"); }
            // A buffered writer may flush on drop. Every failed write must be for the very same staged image.
            let paths = std::fs::read_to_string(&attempts).unwrap();
            let mut images = paths.split_terminator('\0');
            let first = images.next().unwrap();
            assert!(images.all(|image| image == first), "{paths:?}");
            std::fs::remove_file(&attempts).unwrap();
        }
    }
    run("", 0);
}

/// The same inference steps after asynchronous declarations must see the
/// same fractional starting point whether the kernel or info conversion finishes first.
#[test]
fn asynchronous_lint_timing_preserves_heartbeat_reads() {
    let project = fixture(&[("CompPoly", include_str!("../fixtures/lint_heartbeats.lean"))]);
    let read = |mode: &str| {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &log), ["CompPoly"]);
        let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
        assert!(messages.contains("readings #["), "{messages}");
        messages
    };
    let expected = read("sync");
    assert_eq!(expected, read("defer"));
    assert_eq!(expected, read("worker"));
}

/// Ordinary linters can have ordered effects without registering as
/// stateful linters. A command that reads them observes all earlier jobs.
#[test]
fn command_reader_preserves_linter_effects_and_reports() {
    let defs = r#"import Lean
open Lean Elab Command

initialize observedDecls : IO.Ref Nat ← IO.mkRef 0

def observingLinter : Linter where
  run stx := do
    unless stx.isOfKind ``Parser.Command.declaration do return
    let n ← observedDecls.modifyGet fun n => (n + 1, n + 1)
    let env ← getEnv
    logInfoAt stx m!"visit {n}, later visible {env.contains `later}"

initialize addLinter observingLinter
"#;
    let body = r#"import Aeneas
open Lean Elab Command
initialize localObserved : IO.Ref Nat ← IO.mkRef 0
def earlier := 10
section
theorem checked : earlier = 10 := by rfl
end
def later := earlier + 1
run_cmd do logInfo m!"completed {← observedDecls.get}"
set_option Elab.async false
def synchronous := later + 1
run_cmd do logInfo m!"completed {← observedDecls.get}"
"#;
    let project = fixture_failing(&[("Aeneas", defs), ("AeneasMeta", body)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").expect("module status");
        assert_eq!(row["status"], "built", "{row}\n{stderr}");
        if mode == "worker" {
            assert!(stderr.lines().any(|l| l.starts_with("linter worker: AeneasMeta:")), "no linter reached the reader: {stderr}");
        }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        (messages, row["artifact"].clone())
    };
    let expected = run("sync");
    assert!(expected.0.contains("visit 1, later visible false"), "{}", expected.0);
    assert!(expected.0.contains("visit 3, later visible true"), "{}", expected.0);
    assert!(expected.0.contains("completed 3"), "{}", expected.0);
    assert!(expected.0.contains("completed 4"), "{}", expected.0);
    assert_eq!(run("worker"), expected);
}

