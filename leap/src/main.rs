use leap_elab::artifact;
mod build;
mod cli;
mod launch;
mod lsp;
mod shared;
mod elab;
mod env;
mod expr;
mod branch_terms;
mod instr;
mod info;
mod ingest;
mod json;
mod kernel;
mod known;
mod lean_map;
mod level;
mod meta;
mod modules;
mod name;
mod parse;
mod core;
mod pp;
mod pretty;
mod tactic_dump;
mod record;
mod record_bin;
mod stack;
mod syntax;
mod term;
mod units;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    cli::configure_release_env();
    stack::run(command)
}

/// Flush Rust and C `stdout`/`stderr` plus tracked output-capable C [`leap_sys::stdio::Stream`]
/// buffers, run registered temporary-directory cleanups, and exit without walking thread-local
/// Lean runtime state or `dlclose`-ing the native library.
fn fast_exit(code: i32) -> ! {
    use std::io::Write;
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    leap_sys::process::run_registered_dir_cleanups();
    leap_sys::process::exit_flushing_stdio(code)
}

fn command() {
    // Artifacts and Lean's images map at offsets that are multiples of 4 KiB, which a kernel with larger pages refuses
    // to map. x86-64 has 4 KiB pages; an AArch64 kernel may be built with 16 or 64 KiB ones.
    #[cfg(target_arch = "aarch64")]
    if build::startup_files::page_size() != 4096 {
        eprintln!("leap needs a Linux kernel with 4 KiB pages, and this one has {} KiB pages", build::startup_files::page_size() >> 10);
        std::process::exit(1);
    }
    let args: Vec<String> = std::env::args().collect();
    // Run as `leap`, the command line that replaces Lake's.
    if std::path::Path::new(&args[0]).file_name().is_some_and(|name| name == "leap") {
        std::process::exit(cli::main(&args[1..]));
    }
    // Run as `lake`, when invoked through an elan custom toolchain (`vscode-lean4` runs `lake serve`).
    if std::path::Path::new(&args[0]).file_name().is_some_and(|name| name == "lake") {
        std::process::exit(cli::lake_main(&args[1..]));
    }
    // Run as `lean4export`, the exporter comparator starts (`COMPARATOR_LEAN4EXPORT`) with its arguments: Landlock
    // lets it execute this one binary, so it cannot be a script running `leap export`.
    if std::path::Path::new(&args[0]).file_name().is_some_and(|name| name == "lean4export") {
        let export: Vec<String> = std::iter::once("export".to_string()).chain(args[1..].iter().cloned()).collect();
        std::process::exit(cli::main(&export));
    }
    // Run as `lean`, for `--server`, `--version`, `--run`, and Lake target helpers (`cli::lean_main`).
    if std::path::Path::new(&args[0]).file_name().is_some_and(|name| name == "lean") {
        std::process::exit(cli::lean_main(&args[1..]));
    }
    let command = args.get(1).map(String::as_str);
    if matches!(command, Some("build" | "build-worker" | "kernel-worker" | "lsp-worker" | "lsp-template")) {
        leap_sys::allocator::configure_build_allocator();
    }
    match command {
        Some("serve") => std::process::exit(lsp::serve(&args[2..], false)),
        Some("lsp-worker") => std::process::exit(lsp::worker(&args[2..])),
        Some("lsp-template") => std::process::exit(lsp::template::serve()),
        Some("kernel-worker") => kernel::worker::serve(),
        Some("native-env") => elab::lean_meta::native_env(&args[2..]),
        Some("tactic-dump") => {
            // tactic-dump PROJECT DEPS EXPORT META PARSE OUT MODULE START END [--parser-bootstrap SET] [TRACE…]:
            // MODULE's tactic trace in a build of MODULE and the project modules it imports over the dependency set DEPS.
            lean_rt::obj::prepare_file_build_allocator();
            let p = |i: usize| std::path::Path::new(&args[i]);
            let (bootstrap, traces) = match &args[11..] {
                [flag, dir, traces @ ..] if flag == "--parser-bootstrap" => (Some(std::path::Path::new(dir)), traces),
                traces => (None, traces),
            };
            tactic_dump::init(&build::layout::source(p(2), &args[8]), p(7), args[9].parse().expect("START"), args[10].parse().expect("END"), traces);
            let targets = build::Targets { only: args[8..9].to_vec(), parser_bootstrap: bootstrap, lake_workspace: None, toolchain: false,
                header_references: false, startup_only: false, run_main: None, app_path: None };
            let (inputs, _) = build::Inputs::parse(&args[2..]);
            build::driver::build(&inputs, p(7), &targets);
        }
        Some("run-program") => {
            // run-program EXECUTABLE [ARG…]: the program executable run (`launch::run_program`).
            std::process::exit(launch::run_program(std::path::Path::new(&args[2]), &args[3..]));
        }
        Some("measure-memory") => {
            assert!(args.len() >= 4, "measure-memory OUT PROGRAM [ARG…]");
            let out = &args[2];
            let code = build::memory::measure_command(std::path::Path::new(out), &args[3..]).expect("measure command memory");
            std::process::exit(code);
        }
        Some("build") => {
            let status = build::recovery::supervise(&args[2..]);
            if std::env::var_os("LEAP_PROFILE_BUILD").is_none() {
                fast_exit(status);
            }
            std::process::exit(status);
        }
        Some("artifact-format") => {
            // artifact-format: the artifact toolchain identity, a dependency set's `format` (build/deps.rs).
            println!("{}", artifact::hex(&artifact::toolchain()));
        }
        Some("deps-empty") => {
            // deps-empty HEAD PARSE SET: the empty dependency set, with HEAD as its head.jsonl and the parser export
            // PARSE's builtin state (build/deps.rs).
            build::deps::empty(std::path::Path::new(&args[2]), std::path::Path::new(&args[3]), std::path::Path::new(&args[4]));
        }
        Some("deps-set") => {
            // deps-set OUT BASE SET: the dependency set of the build in OUT over its dependency set BASE (build/deps.rs).
            let p = |i: usize| std::path::Path::new(&args[i]);
            build::deps::from_build(p(2), p(3), p(4));
        }
        Some("meta-export") => std::process::exit(cli::meta_export(&args[2..])),
        Some("lake-options") => std::process::exit(cli::lake_options_command(&args[2..])),
        Some("bundle-programs") => std::process::exit(cli::bundle_programs_command(&args[2..])),
        Some("export-stock") => {
            // export-stock DIR [-- NAME…]: `leap export` over stock's environment, the per-module binary export of a
            // closure in DIR (build/export.rs), to check the exporter against stock lean4export's on equal input.
            let targets = args.iter().position(|a| a == "--").map(|k| args[k + 1..].to_vec());
            let stdout = std::io::stdout();
            if let Err(e) = build::export::run_stock(std::path::Path::new(&args[2]), targets.as_deref(), Default::default(), &mut stdout.lock()) {
                eprintln!("uncaught exception: {e}");
                std::process::exit(1);
            }
        }
        Some("cache-identity") => std::process::exit(cli::cache_identity_command()),
        Some("compare-artifacts") => {
            assert_eq!(args.len(), 8, "compare-artifacts SET STATUS STOCK_EXPORT STOCK_META STOCK_PARSE OUT");
            let p = |i: usize| std::path::Path::new(&args[i]);
            build::compare_artifacts::compare(p(2), p(3), p(4), p(5), p(6), p(7));
        }
        Some("build-worker") => {
            lean_rt::obj::prepare_file_build_allocator();
            // build INPUTS OUT [--parser-bootstrap EXPORT] [--toolchain] [--header-references] [MODULE…] [--run-main ARG…]:
            // build every module of the project INPUTS name (build::Inputs: PROJECT DEPS EXPORT META PARSE, or --plan
            // PLAN DEPS) over its dependency set, or the named ones and the project modules they import
            // (build/driver.rs); with --toolchain, each module is stock's, stood in.
            let (inputs, rest) = build::Inputs::parse(&args[2..]);
            let t = build::targets(&rest[1..]);
            build::driver::build(&inputs, std::path::Path::new(&rest[0]), &t);
            if std::env::var_os("LEAP_PROFILE_BUILD").is_none() {
                fast_exit(0);
            }
        }
        Some("equiv") => {
            // equiv STOCK.bin OURS.bin [STOCK.jsonl OURS.jsonl]
            let read = |i: usize| std::fs::read(&args[i]).unwrap_or_else(|e| panic!("{}: {e}", args[i]));
            let st = env::Store::empty();
            let (st, mut r) = build::equiv::constants(st, &read(2), &read(3));
            if args.len() > 5 {
                let s = |i: usize| String::from_utf8(read(i)).expect("UTF-8");
                build::equiv::records(&st.names, &s(4), &s(5), &mut r);
            }
            let show = |n: name::Name| st.names.display(n);
            for n in &r.missing { println!("missing {}", show(*n)); }
            for n in &r.extra { println!("extra {}", show(*n)); }
            for (n, f) in &r.differ { println!("differs {}: {f}", show(*n)); }
            for x in &r.missing_records { println!("missing record {x}"); }
            for x in &r.extra_records { println!("extra record {x}"); }
            for (a, b) in &r.renamed { println!("renamed {} to {}", show(*a), show(*b)); }
            println!("{}", if r.first_difference(&st.names).is_none() { "compatible" } else { "not compatible" });
        }
        Some("equiv-show") => {
            // equiv-show STOCK.bin OURS.bin NAME [DEPTH]: where the constant NAME differs.
            let read = |i: usize| std::fs::read(&args[i]).unwrap_or_else(|e| panic!("{}: {e}", args[i]));
            let depth = args.get(5).map_or(6, |d| d.parse().expect("a depth"));
            println!("{}", build::equiv::show_difference(&read(2), &read(3), &args[4], depth));
        }
        Some("equiv-diff") => {
            // equiv-diff STOCK.bin OURS.bin NAME[=OURNAME]: structural subterm and path as JSON.
            let read = |i: usize| std::fs::read(&args[i]).unwrap_or_else(|e| panic!("{}: {e}", args[i]));
            println!("{}",build::equiv::term_difference(&read(2),&read(3),&args[4]));
        }
        Some("build-env") => {
            // build-env MODULES META DIR: the snapshot of an environment exported per module with its elaboration data,
            // reusing DIR's snapshot up to the first module that changed since it was built.
            let dir = std::path::Path::new(&args[4]);
            let export = std::path::Path::new(&args[2]);
            let (mut st, env, modules, table, dups, _) = ingest::build(export, dir);
            let env_names = st.names.len() as u32;
            let info = info::Info::load(&mut st.names, std::path::Path::new(&args[3]));
            eprintln!("{} constants, {} nodes, {} names, {} levels", env.len(), st.ex.len(), st.names.len(), st.lv.len());
            let stamp = env::save(dir, &st, &env, env_names, export, &modules, &table, &dups).expect("save");
            info.save(dir, stamp).expect("save elaboration data");
        }
        Some("build-meta") => {
            // build-meta META DIR: replace the elaboration data of the snapshot in DIR by META's.
            let dir = std::path::Path::new(&args[3]);
            let mut names = env::env_names(dir);
            let info = info::Info::load(&mut names, std::path::Path::new(&args[2]));
            let stamp = env::save_names(dir, &names).expect("save names");
            info.save(dir, stamp).expect("save elaboration data");
        }
        Some("rehash") => env::rehash(std::path::Path::new(&args[2])).expect("rehash"),
        Some("lparams") => {
            let (mut st, env, _) = env::load(std::path::Path::new(&args[2]));
            for a in &args[3..] {
                let n = st.names.of(a);
                match env.get(&st, n) {
                    Some(c) => println!("{a}: {:?}", c.lparams.iter().map(|p| st.names.display(*p)).collect::<Vec<_>>()),
                    None => println!("{a}: not found"),
                }
            }
        }
        Some("type") => {
            let m = load(&args[2]);
            for a in &args[3..] {
                let mut m2 = m;
                let n = m2.st.names.of(a);
                let t = m2.env.get(&m2.st, n).map(|c| (c.ty, m2.env.value(&m2.st, c)));
                match t {
                    Some((t, v)) => {
                        println!("{a} : {}", pp::pp(&m2, t, 20));
                        if let Some(v) = v {
                            println!("  := {}", pp::pp(&m2, v, 12));
                        }
                    }
                    None => println!("{a}: not found"),
                }
                return;
            }
        }
        Some("predef-lines") => {
            // predef-lines ENV OUT: the development corpus of the definition machinery (leap/src/elab/predef/dev.rs).
            let mut m = load(&args[2]);
            elab::predef::dev::lines(&mut m, &args[3]);
        }
        Some("match-eqs-check") => {
            // match-eqs-check ENV: the match equations leap-elab makes against the stock ones in the environment.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::match_eqs_check(&mut e);
        }
        Some("splitter-check") => {
            // splitter-check ENV: the splitters leap-elab makes against the stock ones in the environment.
            let m = load(&args[2]);
            let mut e = elab::Elab::new(m);
            elab::matcher::splitter_check(&mut e);
        }
        Some("rec-census") => {
            // rec-census ENV: the environment's theorems by structural recursion, over inductive predicates or not.
            let m = load(&args[2]);
            let mut e = elab::Elab::new(m);
            elab::predef::dev::rec_census(&mut e);
        }
        Some("match-congr-check") => {
            // match-congr-check ENV: the match congruence equations leap-elab makes against the stock ones.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::match_congr_check(&mut e);
        }
        Some("matcher-transform-check") => {
            // matcher-transform-check ENV: every matcher transformed onto its splitter, type-checked.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::matcher_transform_check(&mut e);
        }
        Some("eqns-check") => {
            // eqns-check ENV: the equation lemmas leap-elab makes against the stock ones in the environment.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::eqns_check(&mut e);
        }
        Some("constructions-check") => {
            // constructions-check ENV: casesOn and recOn made for every inductive type against the stock ones.
            let m = load(&args[2]);
            let mut e = elab::Elab::new(m);
            elab::constructions::constructions_check(&mut e);
        }
        Some("parse-diff") => {
            // parse-diff STOCK P=ROOT... [--stock-state-scaffold]: leap's parser against stock's trees (bench/file-build).
            parse::diff::main(&args[2..]);
        }
        Some("pretty-check") => {
            // pretty-check FORMATS: Std.Format layouts against Lean's (FormatCases.lean).
            pretty::check::main(&args[2..]);
        }
        Some("parse-stage") => {
            // parse-stage PROJECT DEPS EXPORT STOCK OUT: the parse stage of a file build over the dependency set DEPS,
            // against stock's trees.
            parse::stage::main(&args[2..]);
        }
        Some("syntax-check") => {
            // syntax-check STOCK P=ROOT=ENV...: the syntax-extending commands' constants and parser entries against stock's.
            elab::syntax_cmds::check::main(&args[2..]);
        }
        _ => {
            eprintln!("usage: leap-elab build-env MODULES META DIR");
            std::process::exit(2);
        }
    }
}

/// Load the environment snapshot and its elaboration data.
pub fn load(env_dir: &str) -> meta::Meta {
    load_from(std::path::Path::new(env_dir), None)
}

/// Like [`load`], resolving lazy `.oleap` dependency artifacts against `artifacts_dir`.
pub fn load_with_artifacts(env_dir: &str, artifacts_dir: &std::path::Path) -> meta::Meta {
    load_from(std::path::Path::new(env_dir), Some(artifacts_dir))
}

fn load_from(dir: &std::path::Path, artifacts_dir: Option<&std::path::Path>) -> meta::Meta {
    let (st, env, stamp) = env::load_in(dir, artifacts_dir);
    let info = info::Info::read(dir, stamp);
    let data_names = st.names.len() as u32;
    let mut m = meta::Meta::new(st, env, info);
    m.data_names = data_names;
    m.initialize_instance_view();
    m.st.set_checkpoint();
    m
}
