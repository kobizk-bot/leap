#[test]
fn wide_naturals_do_not_alias_expression_indices_or_parameter_counts() {
    check_project(&[("CompPoly", include_str!("../fixtures/wide_meta_nat.lean"))]);
}

#[test]
fn native_simp_preserves_callback_import_dependencies() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_callback_import_dependencies.lean"))]);
}

#[test]
fn runtime_pointer_sharing_references_floats_and_eval_errors() {
    for (module, source) in [
        ("CompPoly", include_str!("../fixtures/runtime_sharecommon_state.lean")),
        ("Aeneas", include_str!("../fixtures/runtime_sharecommon_mpz.lean")),
        ("CompPoly", include_str!("../fixtures/runtime_st_ref_identity.lean")),
        ("CompPoly", include_str!("../fixtures/runtime_float_nan_bits.lean")),
        ("Aeneas", include_str!("../fixtures/runtime_eval_const_sorry.lean")),
    ] {
        check_project(&[(module, source)]);
    }
}

/// `#eval` of a command action elaborating the commands it generates runs them in the environment it restored, and
/// the next `#eval` adds its own `_eval`.
#[test]
fn evaluated_command_actions_elaborate_in_the_restored_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_generated_commands.lean"))]);
}

/// A forwarded declaration gives the module an epoch of its own before `include_str` evaluates a path in a
/// temporary environment.
#[test]
fn evaluated_file_paths_discard_their_records() {
    let modules = extra_mod_use_modules(include_str!("../fixtures/extra_mod_uses_include_str.lean"));
    assert!(!modules.iter().any(|module| module == "Init.System.FilePath"), "{modules:?}");
}

/// Proofs and definitions that run within about 15% of the heartbeats stock spends on them, the first of the module
/// to read the simp, grind and instance extensions among them.
#[test]
fn heartbeats_stay_within_stock_limits() {
    check_project(&[("CompPoly", include_str!("../fixtures/near_heartbeat_limit.lean"))]);
}

/// Attribute expansion and generated equations accept Lean's unbounded recursion-depth option.
#[test]
fn unbounded_recursion_depth_in_attributes() {
    check_project(&[("CompPoly", include_str!("../fixtures/unbounded_rec_depth_attributes.lean"))]);
}

/// Lean code that adds an extension entry and then runs native work adding another to the same extension, in one
/// frame, leaves both in the module, each once: an instance, a class and a matcher.
#[test]
fn frame_keeps_lean_and_native_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/frame_mixed_records.lean"))]);
}

/// `#eval`'s Lean `elabTermForEval` reports the metavariables the native term elaborator left, with their argument
/// names, through the term state's error registry.
#[test]
fn eval_reports_unassigned_mvars() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_mvar_errors.lean"))]);
}

/// Lean code goes on after native work that dropped an alternative in which Lean code added a declaration.
#[test]
fn lean_code_goes_on_after_native_backtracking_drops_its_declarations() {
    check_project(&[("CompPoly", include_str!("../fixtures/epoch_restored_branch.lean"))]);
}

#[test]
fn declarations_compile_in_their_own_module() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("../fixtures/compiler_importer.lean")),
    ]);
    let producer = ir_names(&project, "CompPoly.Bivariate.Bytes");
    let importer = ir_names(&project, "CompPoly");
    for name in ["compilerFixtureProducer", "compilerFixtureDirect", "compilerFixtureUnused"] {
        assert!(producer.iter().any(|n| n == name), "{name}: {producer:?}");
    }
    for name in ["compilerFixtureImporter", "compilerFixtureLocal", "compilerFixtureEvaluated", "compilerFixtureUnusedLean"] {
        assert!(importer.iter().any(|n| n == name), "{name}: {importer:?}");
    }
    assert!(!importer.iter().any(|name| name.starts_with("compilerFixtureProducer") || name.starts_with("compilerFixtureDirect")), "{importer:?}");
}

/// The formatter and parenthesizer the parser attribute hooks generate for a parser compile with the `where` helper
/// they call.
#[test]
fn parser_hooks_where_helper_compiles() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/parser_hooks_where_helper.lean"))]);
}

/// A module's initializers run from its IR when its importer imports only its IR: here the ref of a `meta section`
/// reached through a private import of a `meta import`ed module (Aesop's of Batteries' unreachable-tactic linter), which a
/// `meta initialize` of another import writes. Each lane imports the others' modules from their artifacts, so the
/// importer's lane runs the ref's initializer only as the importer's own imports reach it.
#[test]
fn initializers_of_imports_with_ir_alone_run_in_every_lane() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/meta_init_ref.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/meta_init_private_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/meta_init_meta_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("../fixtures/meta_init_writer.lean")),
        ("CompPoly", include_str!("../fixtures/meta_init_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "5".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 5, "{stderr}");
}

/// A definition's compiler errors are logged at its declaration name, where Lean compiles it.
#[test]
fn compile_errors_at_the_declaration_reference() {
    check_project(&[("CompPoly", include_str!("../fixtures/compile_error_reference.lean"))]);
}

/// `interpreter.prefer_native` is a known option.
#[test]
fn interpreter_prefer_native_is_an_option() {
    check_project(&[("CompPoly", include_str!("../fixtures/interpreter_prefer_native_option.lean"))]);
}

/// `#guard_msgs` around an `#eval` that derives the instance it needs restores the scope state the deriving added.
#[test]
fn guard_msgs_eval_deriving() {
    check_project(&[("CompPoly", include_str!("../fixtures/guard_msgs_eval_deriving.lean"))]);
}

/// `#eval` of a term with `let rec`s: Lean code's `elabTerm` runs the native `let rec` elaborator, which registers
/// them in Lean code's term state for its `elabMutualDef` to lift.
#[test]
fn eval_let_rec() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_let_rec.lean"))]);
}

/// A discrimination key names its constant so that the name reads back, a name with macro scopes and a digit-only
/// component included: its instances are found.
#[test]
fn key_names_read_back() {
    check_project(&[("Aeneas", include_str!("../fixtures/key_name_escapes.lean"))]);
}

/// A native operation Lean code calls traces in Lean code's trace options, before Lean code's next own trace node.
#[test]
fn native_call_traces() {
    check_project(&[("Aeneas", include_str!("../fixtures/native_call_traces.lean"))]);
}

#[test]
fn native_binding_uses_the_core_name_generator() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/native_binding_mvar_names.lean"))]);
}

/// The code Lean compiles does not depend on the Lean runs before it in the module: code whose compilation follows the
/// hashes of the compiler's free variables compiles to the same IR after one, two or three extra runs.
#[test]
fn compiled_code_is_independent_of_earlier_runs() {
    let source = include_str!("../fixtures/join_point_context.lean");
    let (header, rest) = source.split_once('\n').unwrap();
    let ir = |runs: usize| {
        let project = check_project(&[("AeneasMeta", &format!("{header}\n{}{rest}", "run_cmd pure ()\n".repeat(runs)))]);
        ir_decls(&project, "AeneasMeta", |d| (d.field(0).downcast::<lean_rt::views::Name>().unwrap().to_string(), object_text(d)))
    };
    let plain = ir(0);
    assert!(plain.iter().any(|(n, _)| n == "postDefaultCopy"), "{plain:?}");
    for runs in 1..=3 {
        assert_eq!(ir(runs), plain, "after {runs} extra runs");
    }
}

/// Each command Lean code elaborates (`elabCommand`) runs its steps on a heartbeat budget of their own, as
/// `Command.liftCoreM` starts one: many small generated declarations within one command stay within `maxHeartbeats`.
#[test]
fn nested_commands_have_their_own_heartbeat_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_command_heartbeats.lean"))]);
}

/// The zygote computes only the constants a module's process computed: a closed term of a function the process only
/// prepared (`pick`'s `loop ()`, which never terminates) stays uncomputed, as Lean's interpreter computes a constant at
/// its first use.
#[test]
fn zygote_leaves_constants_no_process_computed() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/uncomputed_constant_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/uncomputed_constant_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/uncomputed_constant_c.lean")),
        ("CompPoly", include_str!("../fixtures/uncomputed_constant_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 4, "{stderr}");
}

/// Closing a kernel worker's stdin at a request boundary (e.g. when a `--run-main` program exits)
/// ends the worker quietly without writing `kernel worker read: io error: failed to fill whole buffer`
/// to stderr.
#[test]
fn kernel_worker_clean_eof_produces_no_stderr() {
    use std::io::Read;
    use std::process::Stdio;

    let bin = env!("CARGO_BIN_EXE_leap-elab");
    for i in 0..40 {
        let mut child = Command::new(bin)
            .arg("kernel-worker")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn kernel-worker");
        let stdin = child.stdin.take().unwrap();
        let mut stdout = child.stdout.take().unwrap();
        // Wait for the worker's startup ready response so it is blocked reading its first request.
        let mut header = [0u8; 4];
        stdout.read_exact(&mut header).expect("worker ready response");
        // Drop stdin abruptly without sending `Quit`, simulating process exit.
        drop(stdin);
        let output = child.wait_with_output().expect("wait kernel-worker");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "iter {i}: status={:?} stderr={stderr}", output.status);
        assert!(stderr.is_empty(), "iter {i}: unexpected worker stderr: {stderr}");
    }
}

/// A `--run-main` program that opens an import root (`mkEmptyEnvironment`, as `docparse/run_test.lean`
/// does) shuts down its root kernel cleanly and never leaks kernel-worker diagnostics into `M.run`.
#[test]
fn run_main_import_root_clean_exit_repeated() {
    let source = r#"import Lean
open Lean

def main : List String → IO UInt32
  | ["exit"] => do
    let env ← mkEmptyEnvironment
    let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
    let _ ← (addDecl (.axiomDecl { name := `leapP, levelParams := [], type := .sort 0, isUnsafe := false })).toIO ctx { env }
    IO.print "All input consumed."
    IO.Process.exit 0
  | _ => do
    let env ← mkEmptyEnvironment
    let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
    let _ ← (addDecl (.axiomDecl { name := `leapP, levelParams := [], type := .sort 0, isUnsafe := false })).toIO ctx { env }
    IO.print "All input consumed."
    return 0
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let scratch = scratch();
    let lean_path = project.lean_path(&scratch);
    let bin = env!("CARGO_BIN_EXE_leap-elab");

    for (i, arg) in (0..12).map(|i| (i, if i % 2 == 0 { "normal" } else { "exit" })) {
        let out = project.0.join(format!("out-{i}"));
        let mut command = Command::new(bin);
        command
            .arg("build")
            .arg(&project.0)
            .arg(scratch.join(format!("deps/{}", project.1)))
            .arg(project.0.join("export"))
            .arg(project.0.join("meta"))
            .arg(project.0.join("parse.jsonl"))
            .arg(&out)
            .arg("AeneasMeta")
            .arg("--run-main")
            .arg(arg)
            .env("LEAP_LEAN_PATH", &lean_path)
            .env("LEAP_TOOLCHAIN", toolchain_set())
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LEAP_BUILD_LANES", "1");
        let output = run_fixture_command(&mut command);
        assert!(
            output.status.success(),
            "iter {i} ({arg}): build failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let run_out = std::fs::read_to_string(out.join("AeneasMeta.run")).expect("AeneasMeta.run");
        let run_exit = std::fs::read_to_string(out.join("AeneasMeta.run-exit")).expect("AeneasMeta.run-exit");
        assert_eq!(run_exit.trim(), "0", "iter {i} ({arg}): exit={run_exit}");
        assert_eq!(run_out, "All input consumed.", "iter {i} ({arg}): output={run_out:?}");
    }
}

/// Non-reducing `whnf` on stuck projections charges stock's light cost rather than a reducing step's, so `isDefEq` on
/// deep `PProdN.proj` chains stays within stock's heartbeat budget.
#[test]
fn non_reducing_whnf_stays_within_stock_heartbeats() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/deep_proj_whnf_heartbeats.lean"))]);
}

/// A build's lanes hand the code they prepared to the zygote, which writes the prepared-code store at the build's end:
/// a lane build with the interpreter alone leaves the store holding code.
#[test]
fn a_lane_build_s_prepared_code_reaches_the_store() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/uncomputed_constant_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/uncomputed_constant_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/uncomputed_constant_c.lean")),
        ("CompPoly", include_str!("../fixtures/uncomputed_constant_root.lean")),
    ]);
    let (out, home) = (project.0.join("out"), project.0.join("home"));
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_NATIVE", "off".into()), ("HOME", home.clone())]);
    assert_eq!(statuses(&out, &stderr).len(), 4, "{stderr}");
    let store = home.join(".cache/leap/prepared");
    let bytes: u64 = std::fs::read_dir(&store).unwrap_or_else(|e| panic!("{}: {e}\n{stderr}", store.display()))
        .map(|f| f.unwrap().metadata().unwrap().len()).sum();
    assert!(bytes > 0, "an empty prepared-code store\n{stderr}");
}

/// Imported definition and theorem lazy value roots keep their pointer identity across `Expr.app`, `getAppFn`,
/// `find?`, and `grind`'s alpha-sharing pass.
#[test]
fn lazy_value_roots_preserve_identity_across_app_spine_and_grind() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/lazy_value_identity_producer.lean")),
        ("CompPoly", include_str!("../fixtures/lazy_value_identity_consumer.lean")),
    ]);
}

/// A typeclass loop whose goals nest a type deeper at each step stops at `synthInstance.maxHeartbeats` with Lean's
/// error, its search within a bounded memory: each step's work, keys and restores cost what the step does, not the
/// depth reached.
#[test]
fn a_typeclass_loop_stops_at_its_budget_in_bounded_memory() {
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/typeclass_loop_stops_at_its_budget.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert!(messages.contains("(deterministic) timeout at `typeclass`, maximum number of heartbeats (20000) has been reached"),
        "{messages}\n{stderr}");
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("no status row\n{stderr}"));
    let peak = row["memory"]["peakPrivate"].as_u64().unwrap_or_else(|| panic!("no peak memory: {row}"));
    assert!(peak < 1 << 30, "peak private memory {peak} bytes\n{row}");
}

#[test]
fn compiler_types_follow_the_saved_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/compiler_base_type_restore.lean"))]);
}

#[test]
fn lowering_inlines_a_matcher_lean_code_registers() {
    check_project(&[("CompPoly", include_str!("../fixtures/compiler_lean_matcher.lean"))]);
}

/// Recursive calls' syntax in expression metadata shares the module's source text across conversions between native
/// and Lean expressions: a recursive clique in a module of 16 MiB takes far less memory at its build's peak than a copy of
/// the text per recursive call.
#[test]
fn recursive_calls_share_the_module_text() {
    let source = format!("{}\n/-{}-/\n", include_str!("../fixtures/rec_app_long_source.lean"), " ".repeat(16 << 20));
    let project = check_project(&[("CompPoly", &source)]);
    let memory = &rows(&project.0.join("out"))[0]["memory"];
    let peak = memory["peakPrivate"].as_u64().unwrap() - memory["before"]["private"].as_u64().unwrap();
    assert!(peak < 256 << 20, "the module's build took {} MiB more at its peak", peak >> 20);
}

/// Lean code's terms keep meaning what their metavariables name across restores of the metavariable context, which
/// retire, undo and declare again expression and universe metavariables, with native terms inside them too.
#[test]
fn held_terms_follow_restored_metavariable_contexts() {
    check_project(&[("CompPoly", include_str!("../fixtures/conversion_memo_restore.lean"))]);
}

/// A scoped declaration budget reaches the kernel and expires before the next theorem.
#[test]
fn native_declaration_limits_follow_the_scope() {
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/native_declaration_limits.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert!(messages.contains("17:8-17:15: error: (kernel) deterministic timeout"), "{messages}\n{stderr}");
    for line in ["37:", "38:"] {
        assert!(messages.lines().any(|m| m.starts_with(line) && m.ends_with("error: (kernel) deterministic timeout")), "{messages}");
    }
    assert_eq!(messages.matches("error:").count(), 3, "{messages}");
}

/// A module whose kernel refusal has its Lean diagnostic suppressed (`Lean.logAt` drops messages containing synthetic
/// `sorryAx`) must still fail `leap build` (non-zero exit) with no artifact written, on both async and sync `addDecl` paths.
#[test]
fn suppressed_kernel_refusal_fails_build_without_artifact() {
    use std::fs;
    let base_src = include_str!("../fixtures/suppressed_kernel_refusal_fails_build.lean");
    let sync_src = base_src.replacen(
        "open Lean Elab Command in",
        "set_option Elab.async false in\nopen Lean Elab Command in",
        1,
    );
    let lakefile = "import Lake\nopen Lake DSL\n\npackage suppressed\n\n@[default_target]\nlean_lib Bad\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    for (label, src) in [("async", base_src.to_owned()), ("sync", sync_src)] {
        let fixture = Project::temporary("suppressed-kernel-refusal");
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let ws = root.join(format!("ws-{label}"));
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("Bad.lean"), &src).unwrap();

        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build"]);
        let output = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{label}: leap build must fail (non-zero exit)\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(!ws.join(".lake/build/lib/lean/Bad.olean").exists(), "{label}: .olean must not be written");
        assert!(stdout.contains("error: build failed"), "{label}: expected build failure summary:\nstdout:\n{stdout}\nstderr:\n{stderr}");

        // Verify no user-cache entry for `Bad` and no build output artifact was published.
        let user_index = leap_home.join(".cache/leap/index");
        for entry in fs::read_dir(&user_index).into_iter().flatten().filter_map(Result::ok) {
            let text = fs::read_to_string(entry.path()).unwrap_or_default();
            assert!(!text.contains("\"Bad\""), "{label}: Bad must not be cached in user cache ({}): {text}", entry.path().display());
        }

        let leap_dir = ws.join(".lake/leap");
        let mut status_row = None;
        for entry in fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
            let status_path = entry.path().join("status.jsonl");
            if status_path.is_file() {
                let messages = fs::read_to_string(entry.path().join("Bad.messages")).unwrap_or_default();
                assert!(!messages.contains("error:"), "{label}: expected suppressed diagnostic in Bad.messages: {messages}");
                let artifacts_dir = entry.path().join("artifacts");
                let written_artifacts = fs::read_dir(&artifacts_dir)
                    .into_iter()
                    .flatten()
                    .filter_map(Result::ok)
                    .count();
                assert_eq!(written_artifacts, 0, "{label}: no artifact file should be written in {}", artifacts_dir.display());
                status_row = rows(&entry.path()).into_iter().find(|r| r["module"] == "Bad");
            }
        }
        let row = status_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad\nstdout:\n{stdout}\nstderr:\n{stderr}"));
        assert_eq!(row["status"], "failed", "{label}: expected failed status, got {row}");
        assert!(row.get("artifact").is_none() || row["artifact"].is_null(), "{label}: artifact must not be published: {row}");
        let reason = row["reason"].as_str().unwrap_or("");
        assert!(
            reason.contains("badSuppressedKernelRefusal") || reason.contains("type mismatch") || reason.contains("value does not have the declared type"),
            "{label}: unexpected failure reason: {row}"
        );
    }
}

/// A module whose kernel refusal is suppressed by caller-set `suppressElabErrors` (`withReader`) must still
/// fail `leap build` (non-zero exit) with no artifact written, on both async and sync `addDecl` paths, while
/// leaving the module's diagnostic messages empty (matching stock's suppressed message output).
#[test]
fn caller_suppressed_kernel_refusal_fails_build_without_artifact() {
    use std::fs;
    let async_src = r##"import Lean
open Lean Elab Command

elab "#add_bad" : command => do
  let d := Declaration.thmDecl {
    name := `suppressedRefusal
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }
  liftCoreM <| addDecl d

elab "#wrap_bad" : command => do
  withReader (fun ctx => { ctx with suppressElabErrors := true }) do
    elabCommand (← `(#add_bad))

#wrap_bad
"##;
    let sync_src = async_src.replace("\n#wrap_bad\n", "\nset_option Elab.async false in\n#wrap_bad\n");
    let use_src = "import Bad\n#print axioms suppressedRefusal\n";
    let lakefile = "import Lake\nopen Lake DSL\n\npackage caller_suppressed\n\n@[default_target]\nlean_lib Bad\n\n@[default_target]\nlean_lib Use\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    for (label, src) in [("async", async_src.to_owned()), ("sync", sync_src)] {
        let fixture = Project::temporary("caller-suppressed-refusal");
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let ws = root.join(format!("ws-{label}"));
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("Bad.lean"), &src).unwrap();
        fs::write(ws.join("Use.lean"), use_src).unwrap();

        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build"]);
        let output = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{label}: leap build must fail (non-zero exit)\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(!ws.join(".lake/build/lib/lean/Bad.olean").exists(), "{label}: Bad.olean must not be written");
        assert!(!ws.join(".lake/build/lib/lean/Use.olean").exists(), "{label}: Use.olean must not be written");
        assert!(stdout.contains("error: build failed"), "{label}: expected build failure summary:\nstdout:\n{stdout}\nstderr:\n{stderr}");

        let user_index = leap_home.join(".cache/leap/index");
        for entry in fs::read_dir(&user_index).into_iter().flatten().filter_map(Result::ok) {
            let text = fs::read_to_string(entry.path()).unwrap_or_default();
            assert!(!text.contains("\"Bad\""), "{label}: Bad must not be cached in user cache ({}): {text}", entry.path().display());
        }

        let leap_dir = ws.join(".lake/leap");
        let mut bad_row = None;
        let mut use_row = None;
        for entry in fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
            let status_path = entry.path().join("status.jsonl");
            if status_path.is_file() {
                let messages = fs::read_to_string(entry.path().join("Bad.messages")).unwrap_or_default();
                assert!(!messages.contains("error:"), "{label}: expected suppressed diagnostic in Bad.messages: {messages}");
                let artifacts_dir = entry.path().join("artifacts");
                let written_artifacts = fs::read_dir(&artifacts_dir)
                    .into_iter()
                    .flatten()
                    .filter_map(Result::ok)
                    .count();
                assert_eq!(written_artifacts, 0, "{label}: no artifact file should be written in {}", artifacts_dir.display());
                for r in rows(&entry.path()) {
                    if r["module"] == "Bad" { bad_row = Some(r); }
                    else if r["module"] == "Use" { use_row = Some(r); }
                }
            }
        }
        let bad = bad_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad\nstdout:\n{stdout}\nstderr:\n{stderr}"));
        assert_eq!(bad["status"], "failed", "{label}: expected failed status for Bad, got {bad}");
        assert!(bad.get("artifact").is_none() || bad["artifact"].is_null(), "{label}: Bad artifact must not be published: {bad}");
        let use_r = use_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Use\nstdout:\n{stdout}\nstderr:\n{stderr}"));
        assert_eq!(use_r["status"], "blocked", "{label}: expected blocked status for Use, got {use_r}");
    }
}

/// Restoring the message log (and awaited snapshot tasks under `Elab.async true`, as `#guard_msgs`
/// does) after a kernel refusal was logged leaves the module building, publishing the fallback axiom
/// so an importer's `#print axioms` reports it. Under `Elab.async true`, restoring only `messages`
/// leaves the async checking task in `snapshotTasks`, so the build fails with the kernel error just
/// as stock Lean does.
#[test]
fn captured_kernel_refusal_leaves_module_building() {
    use std::fs;
    let base = r##"import Lean
open Lean Elab Command

elab "#add_bad" : command => do
  let d := Declaration.thmDecl {
    name := `suppressedRefusal
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }
  liftCoreM <| addDecl d

elab "#drop_bad" : command => do
  let saved := (← get).messages
  elabCommand (← `(#add_bad))
  modify fun st => { st with messages := saved }

elab "#drop_bad_captured" : command => do
  let saved := (← get).messages
  let savedTasks := (← get).snapshotTasks
  elabCommand (← `(#add_bad))
  let newTasks := (← get).snapshotTasks
  for t in newTasks[savedTasks.size:] do
    let _ := t.task.get
  modify fun st => { st with messages := saved, snapshotTasks := savedTasks }

"##;
    let cases = [
        ("drop-async", false, format!("{base}#drop_bad\n")),
        ("drop-async-captured", true, format!("{base}#drop_bad_captured\n")),
        ("drop-sync", true, format!("{base}set_option Elab.async false in\n#drop_bad\n")),
        ("guard-async", true, format!("{base}/-- error: (kernel) declaration type mismatch, 'suppressedRefusal' has type\n  True\nbut it is expected to have type\n  False -/\n#guard_msgs in\n#add_bad\n")),
        ("guard-sync", true, format!("{base}set_option Elab.async false in\n/-- error: (kernel) declaration type mismatch, 'suppressedRefusal' has type\n  True\nbut it is expected to have type\n  False -/\n#guard_msgs in\n#add_bad\n")),
    ];
    let use_src = "import Bad\n#print axioms suppressedRefusal\n";
    let lakefile = "import Lake\nopen Lake DSL\n\npackage captured_refusal\n\n@[default_target]\nlean_lib Bad\n\n@[default_target]\nlean_lib Use\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    for (label, expect_ok, src) in cases {
        let fixture = Project::temporary("captured-kernel-refusal");
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let ws = root.join(format!("ws-{label}"));
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("Bad.lean"), &src).unwrap();
        fs::write(ws.join("Use.lean"), use_src).unwrap();

        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build"]);
        let output = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let leap_dir = ws.join(".lake/leap");
        let mut bad_row = None;
        let mut use_row = None;
        let mut bad_msgs = String::new();
        let mut use_msgs = String::new();
        let mut written_artifacts = 0usize;
        for entry in fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
            if entry.path().join("status.jsonl").is_file() {
                bad_msgs = fs::read_to_string(entry.path().join("Bad.messages")).unwrap_or_default();
                use_msgs = fs::read_to_string(entry.path().join("Use.messages")).unwrap_or_default();
                written_artifacts = fs::read_dir(entry.path().join("artifacts"))
                    .into_iter()
                    .flatten()
                    .filter_map(Result::ok)
                    .count();
                for r in rows(&entry.path()) {
                    if r["module"] == "Bad" { bad_row = Some(r); }
                    else if r["module"] == "Use" { use_row = Some(r); }
                }
            }
        }
        if !expect_ok {
            assert!(!output.status.success(), "{label}: leap build must fail when async task survives message-only restore\nstdout:\n{stdout}\nstderr:\n{stderr}");
            assert!(
                bad_msgs.contains("(kernel) declaration type mismatch"),
                "{label}: expected kernel type mismatch in Bad.messages, got {bad_msgs:?}"
            );
            let bad = bad_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad"));
            assert_eq!(bad["status"], "failed", "{label}: expected failed status for Bad, got {bad}");
            assert_eq!(written_artifacts, 0, "{label}: failed build must not publish artifacts");
            continue;
        }
        assert!(output.status.success(), "{label}: leap build must exit 0\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(bad_msgs.is_empty(), "{label}: expected empty Bad.messages, got {bad_msgs:?}");
        assert!(
            use_msgs.contains("'suppressedRefusal' depends on axioms: [suppressedRefusal]"),
            "{label}: expected fallback axiom in Use.messages, got {use_msgs:?}"
        );
        assert_eq!(written_artifacts, 2, "{label}: expected published artifacts for Bad and Use");
        let bad = bad_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad"));
        assert_eq!(bad["status"], "built", "{label}: expected built status for Bad, got {bad}");
        let use_r = use_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Use"));
        assert_eq!(use_r["status"], "built", "{label}: expected built status for Use, got {use_r}");
    }
}

#[test]
fn native_evaluation_can_retry_after_state_restore() {
    check_project(&[("Aeneas", include_str!("../fixtures/retry_native_evaluation.lean"))]);
}

/// `Nat.shiftLeft` with base `0` and `Nat.pow` with base `0`/`1` or exponent `0` take fast paths
/// without overflowing `usize` on huge `BigInt` shift/exponent operands.
#[test]
fn nat_shift_left_and_pow_fast_paths() {
    check_project(&[("Aeneas", include_str!("../fixtures/nat_shift_pow_fast_paths.lean"))]);
}

/// Dynamically added `@[extern]` IR declarations link against imported `@[export]` symbols.
#[test]
fn dynamic_extern_links_imported_export_symbol() {
    check_project(&[("Aeneas", include_str!("../fixtures/export_extern_link.lean"))]);
}

#[test]
fn duplicate_extension_registration_leaves_the_registry_unchanged() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/duplicate_extension.lean")),
        ("CompPoly", include_str!("../fixtures/duplicate_extension_import.lean")),
    ]);
}

/// Shared thunks retain heartbeat isolation through reference writes, task and promise results, and in-place updates.
#[test]
fn task_thunk_sharing() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/task_thunk_edits.lean")),
        ("CompPoly", include_str!("../fixtures/task_thunk_sharing.lean")),
    ]);
}

#[test]
fn trim_ascii_preserves_slice_offsets_and_shared_input() {
    check_project(&[("Aeneas", include_str!("../fixtures/slice_trim_ascii.lean"))]);
}

#[test]
fn syntax_left_preserves_edits_and_shared_parents() {
    check_project(&[("Aeneas", include_str!("../fixtures/syntax_left.lean"))]);
}

#[test]
fn formatter_concat_preserves_structure_and_state() {
    check_project(&[("Aeneas", include_str!("../fixtures/formatter_concat.lean"))]);
}

/// A checked compiler result affects both the next compilation and any
/// command that executes the generated code. Exercise both consumers
/// across a switch to an in-place command, with the same closed terms.
#[test]
fn command_reader_publishes_compiler_results_in_order() {
    let source = r#"import Lean
def prefixTable : List Nat := [3, 5, 8]
def shift (x : Nat) := x + prefixTable.length
@[noinline] def twice (x : Nat) := shift (shift x)
def withDefault (x : Nat) := ([3, 5, 8] : List Nat).getD x (twice x)
#eval withDefault 10
set_option Elab.async false
def immediate (n : Nat) := twice n + 4
#eval immediate 2
set_option Elab.async true
def lastStep (n : Nat) := withDefault (immediate n)
#eval lastStep 2
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"]);
        if mode == "worker" {
            let count = stderr.lines().filter(|l| l.starts_with("compiler worker: AeneasMeta:")).count();
            assert!(count >= 3, "only {count} compiler jobs reached the reader: {stderr}");
        }
        let row = rows(&out).pop().unwrap();
        assert!(row["artifact"].is_string(), "{row}");
        (std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap(), row["artifact"].clone())
    };
    let expected = run("sync");
    for n in ["16", "12", "18"] { assert!(expected.0.contains(n), "{}", expected.0); }
    assert_eq!(run("worker"), expected);
}

/// A realization compiles the splitter with the cache its matcher saw.
/// Intervening compiler results extend the history of the same module.
#[test]
fn command_reader_keeps_the_matcher_cache_for_later_realizations() {
    let source = r#"import Lean

def earlier (a b : Nat) : String :=
  match a, b with
  | 0, 0 => "at zero"
  | _, _ => "otherwise"

def unrelated (n : Nat) : String := toString n ++ "otherwise"
def nextGroup : List String := ["at zero", "otherwise"]
#print equations earlier
def earlierSplit := @earlier.match_1.splitter
#eval earlier 0 0
#eval earlier 9 2
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"], "{stderr}");
        if mode == "worker" {
            for i in 0..3 {
                assert!(stderr.contains(&format!("compiler worker: AeneasMeta:{i}\n")), "{stderr}");
            }
            assert!(!stderr.contains("compiler owner:"), "{stderr}");
        }
        let row = rows(&out).pop().unwrap();
        assert!(row["artifact"].is_string(), "{row}");
        (std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap(), row["artifact"].clone())
    };
    let expected = run("sync");
    assert!(expected.0.contains("earlier.eq_2"), "{}", expected.0);
    assert_eq!(run("worker"), expected);
}

/// A compiler task inherits the command log with its messages already
/// reported. It must return only the diagnostics of the task itself.
#[test]
fn command_reader_keeps_diagnostics_before_command_output() {
    let source = r#"import Lean
set_option Elab.inServer true
def priorDiagnostic : Nat := by
  trace "before compilation"
  exact 9
class HasValue where
  value : Nat
def logged : HasValue := by
  run_tac IO.println "from body"
  exact ⟨priorDiagnostic⟩
#eval logged.value
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"], "{stderr}");
        if mode == "worker" {
            assert!(stderr.contains("compiler worker: AeneasMeta:"), "{stderr}");
            assert!(!stderr.contains("compiler owner:"), "{stderr}");
        }
        std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap()
    };
    let messages = run("sync");
    assert_eq!(messages.matches("before compilation").count(), 1);
    let warning = messages.find("of class type is semireducible").unwrap();
    let printed = messages.find("from body").unwrap();
    assert!(warning < printed, "{messages}");
    assert_eq!(run("worker"), messages);
}

/// An error reported before the task is part of its input. Returning the
/// compiler snapshot must neither reject nor report that error again.
#[test]
fn command_reader_preserves_an_invalid_implementation_diagnostic() {
    let source = r#"import Lean
def wrong (a : String) := a
@[implemented_by wrong] def original (a : Nat) := a + 1
def stillComputes (n : Nat) := n + 3
#eval stillComputes 5
"#;
    let project = fixture_failing(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).pop().unwrap();
        assert_eq!(row["status"], "failed", "{row}\n{stderr}");
        if mode == "worker" {
            assert!(stderr.contains("compiler worker: AeneasMeta:1"), "{stderr}");
            assert!(!stderr.contains("compiler owner:"), "{stderr}");
        }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert_eq!(messages.matches("Invalid `implemented_by`").count(), 1);
        (messages, row["reason"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

/// The compiler records noncomputability before the declaration's
/// source ranges. A later command must see the entries in that order.
#[test]
fn command_reader_publishes_compiler_records_before_ranges() {
    let source = r#"import Lean
noncomputable section
abbrev chosen : Nat := Classical.choice ⟨7⟩
def anotherChoice (x : Nat) := chosen + x
end
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"]);
        if mode == "worker" {
            assert!(stderr.contains("compiler worker: AeneasMeta:"), "{stderr}");
        }
        let entries = std::fs::read_to_string(out.join("AeneasMeta.jsonl")).unwrap();
        let tag = entries.find(r#""noncomputable":["chosen"]"#).expect("compiler tag");
        let range = entries.find(r#""declRanges":["chosen"]"#).expect("declaration range");
        assert!(tag < range, "{entries}");
        (entries, rows(&out).pop().unwrap()["artifact"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

/// A failed compiler task retains its source reference and sets the
/// noncomputable tag before the next definition is compiled.
#[test]
fn command_reader_reports_compiler_failures_in_order() {
    let source = r#"import Lean
set_option compiler.postponeCompile false
noncomputable def seed : Nat := Classical.choice ⟨7⟩
def firstFailure : Nat := seed + 1
def secondFailure : Nat := firstFailure + 2
def stillComputes (n : Nat) := n + 1
#eval stillComputes 8
"#;
    let project = fixture_failing(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).pop().unwrap();
        assert_eq!(row["status"], "failed", "{row}\n{stderr}");
        let log = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert_eq!(log.matches("failed to compile definition").count(), 2, "{log}\n{stderr}");
        (log, row["reason"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

#[test]
fn command_reader_keeps_nested_compilation_and_class_checks_in_scope() {
    let source = r#"import Lean
class Stage5Class where
  x : Nat
def stage5First := 1 in def stage5Second := stage5First + 1
#eval stage5Second
set_option warn.classDefReducibility false in def stage5Quiet : Stage5Class := ⟨1⟩
def stage5Loud : Stage5Class := ⟨2⟩
def stage5After := stage5Second + 3
#eval stage5After
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(format!("nested-{mode}"));
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"]);
        let row = rows(&out).pop().unwrap();
        (std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap(), row["artifact"].clone())
    };
    let expected = run("sync");
    assert!(expected.0.contains("stage5Loud"), "{}", expected.0);
    assert!(!expected.0.contains("stage5Quiet"), "{}", expected.0);
    assert!(expected.0.contains("2") && expected.0.contains("5"), "{}", expected.0);
    assert_eq!(run("worker"), expected);
}

/// An imported compiler pass writes an initialized reference. The reader
/// yields before the first write. The owner resumes with the declaration's
/// non-exporting environment and quotation scope, then restores the caller.
#[test]
fn command_reader_resumes_an_effectful_compiler_pass() {
    let source = r#"module
public meta import Lean
public meta section

open Lean Compiler LCNF

initialize passStates : IO.Ref (Array (Name × Bool × Nat)) ← IO.mkRef #[]

@[cpass] def recordPass : PassInstaller :=
  .installAtEnd .base {
    name := `recordPass
    phase := .base
    run := fun decls => do
      for decl in decls do
        let exporting := (← getEnv).isExporting
        let scope ← getCurrMacroScope
        passStates.modify fun entries => entries.push (decl.name, exporting, scope)
      return decls
  }
"#;
    let target = r#"module
meta import Aeneas
import Lean

open Lean
public def testDefault (x : Nat) := x + ([4, 5, 6] : List Nat).length
public def testUse (x : Nat) := testDefault x + 5

run_cmd do
  let entries ← passStates.get
  logInfo m!"passes: {entries.extract 0 2}"
  logInfo m!"next scope: {(← get).nextMacroScope}"
#eval testUse 2
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", target)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        if mode == "worker" {
            assert!(log.contains("compiler worker: AeneasMeta:"), "{log}");
            assert!(log.contains("compiler owner: reader retired:"), "{log}");
        }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("passes: [(testDefault, (false, 1)), (testUse, (false, 1))]"), "{messages}");
        assert!(messages.contains("next scope:"), "{messages}");
        (messages, row["artifact"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

/// A compiler pass runs in the child of the declaration generator. Its
/// parent continues on the command, independently of the compiler's own
/// generator for ordinary names.
#[test]
fn command_reader_forks_the_declaration_generator() {
    let source = r#"import Lean
open Lean Compiler LCNF

@[cpass] def reportGenerator : PassInstaller :=
  .installAtEnd .base {
    name := `reportGenerator
    phase := .base
    run := fun decls => do
      let g ← getDeclNGen
      logInfo m!"compiler generator {g.namePrefix} {g.idx} {g.parentIdxs}"
      return decls
  }
"#;
    let target = r#"import Aeneas
open Lean
def firstGenerator (x : Nat) := x + ([4, 5, 6] : List Nat).length
theorem basic (x : Nat) : firstGenerator x = x + 3 := by rfl
def secondGenerator (x : Nat) := firstGenerator (x + 5)
run_cmd do
  let g ← getDeclNGen
  logInfo m!"command generator {g.namePrefix} {g.idx} {g.parentIdxs}"
syntax "passthrough%" term : term
macro_rules
  | `(passthrough% $x) => do
    let rec loop (n : Nat) : MacroM (TSyntax `term) := do
      match n with
      | 0 => pure x
      | k+1 => loop k
    loop 3
def generated : Nat := passthrough% 6
def distinct (x y : Nat) := match x, y with
  | 0, 0 => 10
  | 0, k+1 => k
  | k+1, _ => k
def overlap (x y : Nat) := match x, y with
  | 0, 0 => 10
  | _, _ => 5
def split1 := @distinct.match_1.splitter
def split2 := @overlap.match_1.splitter
run_cmd do
  let g ← getDeclNGen
  logInfo m!"command generator {g.namePrefix} {g.idx} {g.parentIdxs}"
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", target)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"]);
        if mode == "worker" {
            assert!(log.matches("compiler worker: AeneasMeta:").count() >= 2, "{log}");
            assert!(!log.contains("compiler owner:"), "{log}");
        }
        std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap()
    };
    let expected = run("sync");
    let generators: Vec<_> = expected.lines().filter_map(|line| line.split_once(": info: ").map(|(_, g)| g)).collect();
    // Lean's addDecl and compiler each take a child at the declaration.
    // The macro's lifted group compiles once, and the two splitters each
    // use their realization's private generator after the equations.
    assert_eq!(generators, [
        "compiler generator _private.AeneasMeta.0 1 [3]",
        "compiler generator _private.AeneasMeta.0 1 [7]",
        "command generator _private.AeneasMeta.0 9 []",
        "compiler generator _private.AeneasMeta.0._eval 1 [2]",
        "compiler generator _private.AeneasMeta.0 1 [11]",
        "compiler generator _private.AeneasMeta.0 1 [20]",
        "compiler generator _private.AeneasMeta.0 1 [23]",
        "compiler generator _private.AeneasMeta.0 1 [26]",
        "compiler generator _private.AeneasMeta.0 1 [29]",
        "compiler generator _private.AeneasMeta.0 1 [32]",
        "compiler generator _private.AeneasMeta.0.distinct.match_1.splitter 1 [5]",
        "compiler generator _private.AeneasMeta.0 1 [35]",
        "compiler generator _private.AeneasMeta.0.overlap.match_1.splitter 1 [5]",
        "compiler generator _private.AeneasMeta.0 1 [38]",
        "command generator _private.AeneasMeta.0 40 []",
        "compiler generator _private.AeneasMeta.0._eval 1 [2]",
    ], "{expected}");
    assert_eq!(run("worker"), expected);
}

/// Release-binary checkpoint covering `dependency-set.bin` `fast_key` cross-check (`LEAP_VERIFY_DEP_MEMO_KEY`)
/// across real Lake workspace flows: cold/warm `leap build`, warm source edit, restricted target `leap build App.A`,
/// `leap lean App/A.lean`, and dependency invalidation.
#[test]
fn dep_memo_fast_key_verified_across_cached_restricted_and_lean_flows() {
    use std::fs;
    let fixture = Project::temporary("dep-memo-fast-key");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let dep_dir = root.join("dep");
    let app_dir = root.join("app");
    fs::create_dir_all(dep_dir.join("Dep")).unwrap();
    fs::create_dir_all(app_dir.join("App")).unwrap();

    fs::write(dep_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        dep_dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n",
    ).unwrap();
    fs::write(dep_dir.join("Dep.lean"), "import Dep.Core\n").unwrap();
    fs::write(dep_dir.join("Dep/Core.lean"), "def depVal : Nat := 41\n").unwrap();

    fs::write(app_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        app_dir.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\n\npackage app\n\nrequire dep from \"{}\"\n\n@[default_target]\nlean_lib App\n",
            dep_dir.display()
        ),
    ).unwrap();
    fs::write(app_dir.join("App.lean"), "import App.A\nimport App.B\n").unwrap();
    fs::write(app_dir.join("App/A.lean"), "import Dep.Core\ndef aVal : Nat := depVal + 1\n#eval aVal\n").unwrap();
    fs::write(app_dir.join("App/B.lean"), "import Dep.Core\ndef bVal : Nat := depVal + 2\n").unwrap();

    // Backdate files beyond plan_cache's RACY window (2s) so initial memo and plan stamps are immediately settled.
    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
    for p in [
        dep_dir.join("lean-toolchain"),
        dep_dir.join("lakefile.lean"),
        dep_dir.join("Dep.lean"),
        dep_dir.join("Dep/Core.lean"),
        app_dir.join("lean-toolchain"),
        app_dir.join("lakefile.lean"),
        app_dir.join("App.lean"),
        app_dir.join("App/A.lean"),
        app_dir.join("App/B.lean"),
    ] {
        fs::OpenOptions::new().write(true).open(&p).unwrap().set_modified(old).unwrap();
    }

    let run = |args: &[&str]| -> (String, String) {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env("LEAP_VERIFY_DEP_MEMO_KEY", "log")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&app_dir)
            .args(args);
        let out = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "leap {args:?} failed\nstdout:\n{stdout}\nstderr:\n{stderr}");
        (stdout, stderr)
    };

    // 1. Cold build writes `dependency-set.json` and `dependency-set.bin` (with `fast_key`).
    let (stdout1, stderr1) = run(&["build"]);
    let both1 = format!("{stdout1}\n{stderr1}");
    assert!(both1.contains("42"), "expected #eval 42 on cold build:\n{both1}");
    assert!(app_dir.join(".lake/leap/dependency-set.bin").is_file(), "expected dependency-set.bin after cold build");

    // 2. Warm no-change build hits cached plan + `fast_key` and runs the full-inputs cross-check.
    let (stdout2, stderr2) = run(&["build"]);
    let both2 = format!("{stdout2}\n{stderr2}");
    assert!(both2.contains("Using cached workspace plan."), "expected cached plan:\n{both2}");
    assert!(stderr2.contains("[verify-dep-memo-key] fast_key hit verified"), "expected fast_key hit verified:\n{stderr2}");

    // 3. Warm edit below header in `App/A.lean` still hits cached plan + `fast_key` and rebuilds `App.A`.
    fs::write(app_dir.join("App/A.lean"), "import Dep.Core\ndef aVal : Nat := depVal + 10\n#eval aVal\n").unwrap();
    let (stdout3, stderr3) = run(&["build"]);
    let both3 = format!("{stdout3}\n{stderr3}");
    assert!(both3.contains("51"), "expected #eval 51 after warm edit:\n{both3}");
    assert!(stderr3.contains("[verify-dep-memo-key] fast_key hit verified"), "expected fast_key hit on warm edit:\n{stderr3}");

    // 4. Restricted target `leap build App.A`: first run resolves/caches the restricted plan and refreshes
    //    `dependency-set.bin`'s `fast_key`; second run hits `fast_key` on the restricted plan and cross-checks.
    let _ = run(&["build", "App.A"]);
    let (_, stderr4b) = run(&["build", "App.A"]);
    assert!(stderr4b.contains("[verify-dep-memo-key] fast_key hit verified"), "expected fast_key hit on restricted plan:\n{stderr4b}");

    // 5. `leap lean App/A.lean` takes the cached workspace plan, restricts it to `App.A`, and clears `source_hash`;
    //    the command succeeding under `LEAP_VERIFY_DEP_MEMO_KEY=log` verifies no stale fast-key hit occurred.
    let (stdout5, stderr5) = run(&["lean", "App/A.lean"]);
    let both5 = format!("{stdout5}\n{stderr5}");
    assert!(both5.contains("51"), "expected #eval 51 from leap lean:\n{both5}");
    assert!(
        !stderr5.contains("[verify-dep-memo-key] fast_key hit verified"),
        "leap lean clears source_hash and must not take a fast_key hit:\n{stderr5}"
    );

    // 6. Editing a dependency invalidates the dependency-set memo cleanly even when `fast_key` matches.
    fs::write(dep_dir.join("Dep/Core.lean"), "def depVal : Nat := 100\n").unwrap();
    let (stdout6, stderr6) = run(&["build"]);
    let both6 = format!("{stdout6}\n{stderr6}");
    assert!(both6.contains("110"), "expected #eval 110 after dependency edit:\n{both6}");
}

/// Without `LEAP_VERIFY_DEP_MEMO_KEY`, a small workspace (<64 dependency files) keeps the production JSON-only
/// dependency memo path: no `dependency-set.bin` is written, and warm builds still report dependencies as cached.
#[test]
fn dep_memo_small_workspace_uses_json_without_bin_when_unverified() {
    use std::fs;
    let fixture = Project::temporary("dep-memo-small-json");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let dep_dir = root.join("dep");
    let app_dir = root.join("app");
    fs::create_dir_all(&dep_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();

    fs::write(dep_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        dep_dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n",
    ).unwrap();
    fs::write(dep_dir.join("Dep.lean"), "def depVal : Nat := 7\n").unwrap();

    fs::write(app_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        app_dir.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\n\npackage app\n\nrequire dep from \"{}\"\n\n@[default_target]\nlean_lib App\n",
            dep_dir.display()
        ),
    ).unwrap();
    fs::write(app_dir.join("App.lean"), "import Dep\ndef appVal : Nat := depVal + 1\n").unwrap();

    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
    for p in [
        dep_dir.join("lean-toolchain"),
        dep_dir.join("lakefile.lean"),
        dep_dir.join("Dep.lean"),
        app_dir.join("lean-toolchain"),
        app_dir.join("lakefile.lean"),
        app_dir.join("App.lean"),
    ] {
        fs::OpenOptions::new().write(true).open(&p).unwrap().set_modified(old).unwrap();
    }

    let run = || -> String {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAP_VERIFY_DEP_MEMO_KEY")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&app_dir)
            .args(["build"]);
        let out = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "leap build failed\nstdout:\n{stdout}\nstderr:\n{stderr}");
        format!("{stdout}\n{stderr}")
    };

    let _ = run();
    assert!(app_dir.join(".lake/leap/dependency-set.json").is_file(), "expected dependency-set.json");
    assert!(!app_dir.join(".lake/leap/dependency-set.bin").exists(), "small workspace must not write dependency-set.bin");

    let out2 = run();
    assert!(out2.contains("Dependencies cached (1 module)."), "expected cached dependency set via JSON:\n{out2}");
    assert!(!app_dir.join(".lake/leap/dependency-set.bin").exists(), "warm small workspace must stay JSON-only");
}

/// A constant's message (`dbg_trace`, `panic!`) is part of each module that computes it, also through another constant,
/// and also once a lane learned that other constant after its own module had the first one's value.
#[test]
fn messages_of_constants_reach_every_module_of_a_lanes_build() {
    use std::fs;
    let fixture = Project::temporary("constant-messages");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let (dep_dir, app_dir) = (root.join("dep"), root.join("app"));
    fs::create_dir_all(&dep_dir).unwrap();
    fs::create_dir_all(app_dir.join("App")).unwrap();
    for dir in [&dep_dir, &app_dir] { fs::write(dir.join("lean-toolchain"), toolchain).unwrap(); }
    fs::write(dep_dir.join("lakefile.toml"), "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\n").unwrap();
    fs::write(app_dir.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n[[lean_lib]]\nname = \"App\"\n").unwrap();
    fs::write(dep_dir.join("Dep.lean"), "\
def tracedInner : Nat := dbg_trace \"computing inner\"; 5
def tracedOuter : Nat := tracedInner + 10
def panicInner : Nat := panic! \"inner panicked\"
def panicOuter : Nat := panicInner + 10
").unwrap();
    // `First` has the inner constants' values when it computes the outer ones. The last modules start after the lanes
    // that built the ones before them ended.
    let uses = "#eval tracedOuter\n#eval panicOuter\n";
    let modules = [
        ("First", format!("import Dep\n#eval tracedInner\n#eval panicInner\n{uses}")),
        ("UseA", format!("import App.First\n{uses}")),
        ("UseB", format!("import App.First\n{uses}")),
        ("LateA", format!("import App.UseA\nimport App.UseB\n{uses}")),
        ("LateB", format!("import App.UseA\nimport App.UseB\n{uses}")),
    ];
    fs::write(app_dir.join("App.lean"), "import App.LateA\nimport App.LateB\n").unwrap();
    // The first build makes the dependency set; the second one's zygote has the constants' code from it.
    for build in ["-- first\n", "-- second\n"] {
        for (name, text) in &modules { fs::write(app_dir.join(format!("App/{name}.lean")), format!("{text}{build}")).unwrap(); }
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "2")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&app_dir)
            .args(["build"]);
        let out = run_fixture_command(&mut command);
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "leap build failed\n{text}");
        for (name, _) in &modules {
            for message in ["computing inner", "inner panicked"] {
                assert!(text.lines().any(|l| l.contains(&format!("App/{name}.lean:")) && l.contains(message)),
                    "{name} lost {message:?} in the build after {build:?}:\n{text}");
            }
        }
    }
}

/// A folder of leap's own cache that cannot be written ends a build with one error that names it and says what to do,
/// not with a crash.
#[test]
fn an_unwritable_cache_folder_is_a_plain_error() {
    use std::{fs, os::unix::fs::{PermissionsExt, symlink}};
    let fixture = Project::temporary("cache-folder");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let cache = leap_home.join(".cache/leap");
    let app = root.join("app");
    fs::create_dir(&app).unwrap();
    fs::write(app.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(app.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n").unwrap();
    fs::write(app.join("App.lean"), "def one := 1\n").unwrap();
    let run = |program: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(program);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_TOOLCHAIN", toolchain_set())
            .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env_remove("XDG_CACHE_HOME")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").current_dir(&app).args(args);
        let out = run_fixture_command(&mut command);
        (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let refused = |(code, text): (Option<i32>, String), folder: &std::path::Path| {
        assert!(code.is_some_and(|c| c != 0 && c < 128), "exit {code:?}\n{text}");
        assert!(!text.contains("panicked"), "{text}");
        assert_eq!(text.matches("cannot use leap's folder").count(), 1, "{text}");
        assert!(text.contains(&format!("Make {} a folder your user can read and write, or remove it", folder.display())), "{text}");
    };

    let startup = cache.join("startup");
    fs::create_dir(&startup).unwrap();
    // One that cannot be written, and one that cannot be listed.
    for mode in [0o500, 0o300] {
        fs::set_permissions(&startup, fs::Permissions::from_mode(mode)).unwrap();
        refused(run(&leap, &["build"]), &startup);
    }
    fs::set_permissions(&startup, fs::Permissions::from_mode(0o700)).unwrap();
    // The last build made its own folder in there: one that cannot be opened, and one that cannot be filled.
    let keys: Vec<_> = fs::read_dir(&startup).unwrap().map(|e| e.unwrap().path()).collect();
    let [key] = &keys[..] else { panic!("one build's startup folder: {keys:?}") };
    for mode in [0o000, 0o500] {
        fs::set_permissions(key, fs::Permissions::from_mode(mode)).unwrap();
        refused(run(&leap, &["build"]), key);
    }
    fs::set_permissions(key, fs::Permissions::from_mode(0o700)).unwrap();

    let native = cache.join("native");
    fs::remove_file(&native).unwrap();
    symlink(root.join("missing"), &native).unwrap();
    let native_env = || run(std::path::Path::new(env!("CARGO_BIN_EXE_leap-elab")), &["native-env", "--cache"]);
    refused(native_env(), &native);
    // The folders the compiler writes in, below a cache that is otherwise fine.
    fs::remove_file(&native).unwrap();
    for (folder, broken) in [("objects", true), ("work", false)] {
        let dir = native.join(folder);
        fs::create_dir_all(&native).unwrap();
        if broken { symlink(root.join("missing"), &dir).unwrap(); } else {
            fs::create_dir(&dir).unwrap();
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o500)).unwrap();
        }
        refused(native_env(), &dir);
        if broken { fs::remove_file(&dir).unwrap(); }
    }
}
