//! `leap`, the command line that replaces Lake's: this binary run under the name `leap`.
//!
//! - `leap build [TARGET…]`: the targets (the root package's default targets when none is named) and the workspace
//!   modules they import, as Lake resolves them (`LakeOptions`' `plan`, Lake's own code, run from leap's build of it
//!   over the base set: [`resolver`]), built from source over the
//!   toolchain's base dependency set with no stock input (`build --plan`). The modules' messages print as Lake prints
//!   them; the exit status is 1 when a module failed. The workspace's own modules build over the set of its other
//!   packages' modules over the base set ([`Workspace::dependency_set`]), which a build of those makes first while the
//!   user's cache lacks one of them ([`Workspace::build`]). The built modules
//!   and the set built over make the workspace's set, `.lake/leap/set`. An executable target also gets its file, a
//!   program executable (`crate::launch`) that runs its root's `main` from the workspace's set with its arguments.
//!   The plan is cached while what the resolver observed holds (`build::plan_cache`).
//! - `leap exe NAME [ARG…]`: executable NAME built, its file written and run with ARG…: the program's output, then its
//!   exit status.
//! - `leap lean FILE`: the workspace module whose source is FILE built, its messages printed.
//! - `leap cache get`: the workspace's dependency modules from the release server's cache
//!   (`build::dependency_cache`) into the user's cache, which `leap build` and `leap exe` also try before building them
//!   from source; `leap cache key` prints the archives' paths on the server, one per dependency package; `leap cache
//!   pack DIR PACKAGE` writes the archive of the dependency package `PACKAGE`'s modules a build put in the user's cache
//!   to `DIR`, for the server.
//!
//! `-d DIR` before the command names the workspace's directory, the current directory otherwise. The toolchain is
//! leap's ([`TOOLCHAIN`]), installed by elan, as Lake's is the one it comes with; its base dependency set, Lean core and
//! the meta layer's LeapMeta built by leap, is the set installed at `~/.cache/leap/toolchains/NAME`, NAME the
//! toolchain's directory name under elan's: every build and program runs on it ([`use_toolchain`]), and the runtime
//! refuses a set whose LeapMeta is not the binary's.
use crate::build::plan::Plan;
use crate::build::plan_cache;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The Lean toolchain leap builds with (`artifact`'s Lean version).
const TOOLCHAIN: &str = env!("LEAN_TOOLCHAIN");
pub(crate) const LEAN_VERSION: &str = env!("LEAN_VERSION");
const LEAN_VERSION_TAG: &str = concat!(env!("LEAN_VERSION"), "-leap");
const LAKE_VERSION: &str = "5.0.0-leap";
/// Stock Lean's githash, which its `.olean` files and the traces of Lake's builds with it hold.
pub(crate) const STOCK_GITHASH: &str = env!("LEAN_GITHASH");
const LEAP_VERSION: &str = env!("LEAP_VERSION");
const LEAP_COMMIT: &str = env!("LEAP_COMMIT");

/// `leap --version`'s line: the release's tag, which publishing writes into the release root's metadata.json (a build
/// names no release), or for a binary outside a release its compiled version.
fn leap_version_line() -> String {
    let format = crate::artifact::hex(&crate::artifact::toolchain());
    let version = exe_root().and_then(|root| release_tag(&root)).unwrap_or_else(|| LEAP_VERSION.to_owned());
    format!("leap {version} ({LEAP_COMMIT}, Lean {LEAN_VERSION}, artifact format {})", &format[..8])
}

/// The release tag in ROOT/metadata.json, when ROOT is a published release's root.
fn release_tag(root: &Path) -> Option<String> {
    let text = std::fs::read_to_string(root.join("metadata.json")).ok()?;
    let val = serde_json::from_str::<serde_json::Value>(&text).ok()?;
    val["tag"].as_str().filter(|tag| is_valid_release_tag(tag)).map(str::to_owned)
}

fn print_leap_help() {
    println!(
        "\
Usage: leap [OPTIONS] <command> [args...]

Commands:
  build [OPTIONS] [TARGET...]   Build targets (or default targets) and their imports
  exe NAME [ARG...]             Build and run an executable target (alias: exec)
  test [-- ARG...]              Run the root package's test driver
  lint [-- ARG...]              Run the root package's lint driver
  check-test, check-lint        Exit 0 when a test or lint driver is configured, 1 otherwise
  lean [OPTIONS] FILE           Build a workspace or standalone Lean file
  update [OPTIONS] [TAG]        Update leap to the newest releases (alias: self-update)
  toolchain <subcommand>        Manage leap's toolchains, one per Lean version
  cache <get|status|clean>      Manage leap's dependency and build caches
  serve [-- ARGS...]            Run the Lean language server
  clean                         Remove .lake/leap and .lake/build
  export MODULE... [-- NAME...] Write built modules' constants as lean4export NDJSON

Options:
  -d, --dir DIR                 Use DIR as the workspace directory
  -q, --quiet                   Hide progress and informational output
  -v, --verbose                 Show verbose output (including cached modules)
  --log-level LEVEL             Minimum log level to display (trace|info|warning|error)
  --wfail                       Fail the build if warnings are logged
  --iofail                      Fail the build if info or warnings are logged
  --fail-level LEVEL            Minimum log level that fails a build
  -j, --jobs N                  Build with N parallel lanes
  -R, --reconfigure             Re-evaluate the workspace configuration
  --no-cache, --offline         Skip remote dependency cache downloads
  --no-olean                    Build every module with leap, checked by leap's kernel: no stock .olean files
  -V, --version                 Print version information
  -h, --help                    Print this help message"
    );
}

fn print_export_help() {
    println!(
        "\
Usage: leap export [--export-unsafe] [--ignore-missing] MODULE... [-- NAME...]

Writes the constants of the environment of MODULE (and its imports), as `leap build` built them, to stdout in
lean4export's NDJSON format 3.1.0: the NAMEs and their dependencies, or every constant whose name is not internal.
With NAMEs, the output is lean4export's for the same environment, byte for byte after the header; without, the same
declarations in another order.

The export is what .lake/leap/set holds, as the last builds left it; it carries no claim of leap's own about the
proofs. A checker that replays it in Lean's kernel, as comparator does, is what makes it sound.

Run as `lean4export` (the leap-elab binary under that name, not the installed launcher), it takes lean4export's
arguments: [--export-unsafe] [--ignore-missing] MODULE... [-- NAME...]; lean4export's other options are refused."
    );
}

fn print_cache_help() {
    println!(
        "\
Usage: leap [OPTIONS] cache <subcommand>

Subcommands:
  get [--full]        Download the workspace's dependencies from the leap cache (with --full, also the parts of
                      their artifacts a build fetches when it needs them: theorem proofs, kernel sections, cold
                      entries)
  get --baseline=ID   Take the workspace's dependencies as the published build ID (another binary's, of the same
                      Lean core and artifact format) built them, as its dependency set, which builds then use as it
                      is, rebuilding none of it: for comparing binaries over the same dependencies. A plain `get`
                      returns the workspace to its own builds of them
  status              Show ~/.cache/leap disk usage by category
  clean               Clear cached build data under ~/.cache/leap (keeps toolchains)
  key                 Print the dependency cache archive keys for this workspace
  pack DIR PACKAGE    Pack the dependency PACKAGE's default targets (@PACKAGE) from the user's cache into DIR
  build-baseline      Build the workspace's dependency modules alone from source, downloading nothing, for pack-baseline
  pack-baseline DIR   Pack this binary's baseline of the workspace's dependency modules into DIR, a manifest per package

When ~/.cache/leap cannot be written (a sandbox whose image warmed it read-only), a command that opens a workspace
first removes its .lake/leap, whose contents the project could have written, and caches in .lake/leap/run-cache. It
takes cached modules, snapshots and precompiled module libraries from ~/.cache/leap alone, never from anything the run
or the project wrote, and downloads no dependencies. One such command at a time runs in a workspace, and it builds in
no other; `lean --run` scripts run over the toolchain alone."
    );
}

fn print_update_help() {
    println!(
        "\
Usage: leap update [OPTIONS] [TAG]
       leap self-update [OPTIONS] [TAG]

Install the newest release for each Lean version leap has installed and for the
latest release's Lean version (or the release TAG, like 4.35-0.6), keeping the elan
`leap` toolchain link and editor setup up to date.

Options:
  --check             Check for newer releases without installing
  --force             Reinstall even the releases already installed
  --prune             Remove the installed releases older than their Lean version's newest
  -h, --help          Print this help message"
    );
}

fn print_build_help() {
    println!(
        "\
Usage: leap [OPTIONS] build [OPTIONS] [TARGET...]

Build targets (or default targets when none are given) and their imports.

Options:
  -d, --dir DIR         Use DIR as the workspace directory
  -q, --quiet           Hide progress and informational output
  -v, --verbose         Show verbose output (including cached modules)
  --log-level LEVEL     Minimum log level to display (trace|info|warning|error)
  --wfail               Fail the build if warnings are logged
  --iofail              Fail the build if info or warnings are logged
  --fail-level LEVEL    Minimum log level that fails a build
  -j, --jobs N          Build with N parallel lanes
  -R, --reconfigure     Re-evaluate the workspace configuration
  --no-cache, --offline Skip remote dependency cache downloads
  --no-olean            Build every module with leap, checked by leap's kernel: no stock .olean files
  -h, --help            Print this help message"
    );
}

fn print_exe_help() {
    println!(
        "\
Usage: leap [OPTIONS] exe [OPTIONS] NAME [ARG...]

Build executable target NAME and run it with ARG...
Options before NAME configure the build; all arguments after NAME are passed to NAME."
    );
}

fn print_driver_help(kind: &str) {
    println!(
        "\
Usage: leap [OPTIONS] {kind} [-- ARG...]

Run the root package's {kind} driver as `lake {kind}` runs it: a script, an executable{lib}, with the
driver's configured arguments followed by ARG...",
        lib = if kind == "test" { " (built, then run) or a library (built)" } else { " (built, then run)" },
    );
}

fn print_lake_update_help() {
    println!(
        "\
Usage: lake update [OPTIONS] [PACKAGE...]

Update the root package's dependencies (all, or the PACKAGEs and what they require) as Lake does: resolve them, fetch
them, write lake-manifest.json and run the packages' post-update hooks."
    );
}

fn print_lean_help() {
    println!(
        "\
Usage: leap [OPTIONS] lean [OPTIONS] [-D name=value]... FILE [-- [-D name=value]...]

Elaborate and check a workspace module or standalone .lean file.

Lean options:
  -D name=value         Set a configuration option for FILE (matching stock `lean -D`)"
    );
}

fn print_serve_help() {
    println!(
        "\
Usage: leap [OPTIONS] serve [-- ARGS...]

Run the Lean language server."
    );
}

fn print_clean_help() {
    println!(
        "\
Usage: leap [OPTIONS] clean

Remove .lake/leap and .lake/build."
    );
}

fn print_env_help() {
    println!(
        "\
Usage: lake env [OPTIONS] <cmd> [args...]

Run a command in the workspace environment (with leap's toolchain on PATH).
`lake env lean FILE` elaborates FILE with leap."
    );
}

fn print_lean_shim_help() {
    println!(
        "\
Usage: lean [OPTIONS] [FILE]

Leap Lean toolchain shim (Lean {LEAN_VERSION_TAG}).

Options:
  -v, --version         Print version information
  -h, --help            Print this help message
  --print-prefix        Print the toolchain prefix directory
  --print-libdir        Print the toolchain Lean library directory
  --server [ARGS...]    Run the Lean language server
  --worker [ARGS...]    Run a Lean language server file worker
  --run FILE [ARG...]   Elaborate and run FILE
  -D name=value         Set a configuration option for FILE"
    );
}

/// Diagnostic and output log level, ordered from least to most severe (`Lake.LogLevel`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum LogLevel {
    Trace,
    Info,
    Warning,
    Error,
}

impl LogLevel {
    fn parse(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "trace" => Some(Self::Trace),
            "info" | "information" => Some(Self::Info),
            "warn" | "warning" => Some(Self::Warning),
            "error" => Some(Self::Error),
            _ => None,
        }
    }

    fn of_severity(s: &str) -> Self {
        match s {
            "error" => Self::Error,
            "warning" => Self::Warning,
            "info" => Self::Info,
            _ => Self::Trace,
        }
    }
}

/// Output verbosity (`-q` / `--quiet`, default, `-v` / `--verbose`), matching `Lake.Verbosity`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verbosity {
    Quiet,
    Normal,
    Verbose,
}

impl Verbosity {
    fn min_log_level(self) -> LogLevel {
        match self {
            Self::Quiet => LogLevel::Warning,
            Self::Normal => LogLevel::Info,
            Self::Verbose => LogLevel::Trace,
        }
    }
}

/// Where a command's build log goes, as Lake's `mkBuildConfig` sends it: `build`'s to standard output, ending
/// with its success line; the others' (`exe`, `lean`) to standard error, without it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LogStream {
    Build,
    Other,
}

/// Terminal ANSI output mode (matching Lake's `--ansi` / `--no-ansi`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum AnsiMode {
    #[default]
    Auto,
    Ansi,
    NoAnsi,
}

/// How module diagnostics and build status are rendered.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum OutputMode {
    /// Lake build monitor format (`✔/⚠/✖ [i/n] Built M`, `severity: file:line:col: text`,
    /// progress banners, and failure summary).
    Lake,
    /// Stock `lean` CLI format (`SerialMessage.toString` on stdout, empty stderr on normal runs,
    /// no Lake progress banners or failure summary).
    RawLean { include_end_pos: bool },
}

/// Resolved per-build logging and execution settings derived from [`CliOptions`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct BuildCfg {
    stream: LogStream,
    output: OutputMode,
    verbosity: Verbosity,
    out_level: LogLevel,
    fail_level: LogLevel,
    jobs: Option<usize>,
    reconfigure: bool,
    no_cache: bool,
    use_ansi: bool,
    /// Leap's own builds alone: stock's `.olean` files are not converted, and the user's cache's stand-ins of them, and
    /// what was built over those, are not taken (`--no-olean`).
    no_olean: bool,
    /// Convert existing up-to-date stock `.olean` files and reuse cached artifacts only; never elaborate from source
    /// (`--olean-only`, used by LSP `dependencyBuildMode = "never"`).
    olean_only: bool,
    /// Whether cached/packed upstream dependency diagnostics are replayed (true for `leap build` / `leap lean` /
    /// `leap exe` / `leap test`, matching Lake's build monitor; false for raw `leap env lean` / `lean` shim).
    replay_deps: bool,
}

impl BuildCfg {
    fn new(stream: LogStream, opts: &CliOptions) -> Self {
        use std::io::IsTerminal;
        // No download from the leap cache, by this process or those it starts: a deferred part a build needs is then a
        // cache failure (`build::partial`).
        if (opts.no_cache || opts.offline) && std::env::var_os(crate::build::partial::NO_FETCH_VAR).is_none() {
            leap_sys::process::set_env_var(crate::build::partial::NO_FETCH_VAR, "1");
        }
        let use_ansi = match opts.ansi {
            AnsiMode::Ansi => true,
            AnsiMode::NoAnsi => false,
            AnsiMode::Auto => match stream {
                LogStream::Build => std::io::stdout().is_terminal(),
                LogStream::Other => std::io::stderr().is_terminal(),
            },
        };
        Self {
            stream,
            output: OutputMode::Lake,
            verbosity: opts.verbosity,
            out_level: opts.out_level(),
            fail_level: opts.fail_level,
            jobs: opts.jobs,
            reconfigure: opts.reconfigure,
            no_cache: opts.no_cache || opts.offline,
            use_ansi,
            no_olean: opts.no_olean,
            olean_only: opts.olean_only,
            replay_deps: true,
        }
    }

    fn is_raw_lean(self) -> bool {
        matches!(self.output, OutputMode::RawLean { .. })
    }

    fn show_progress(self) -> bool {
        !self.is_raw_lean() && self.verbosity != Verbosity::Quiet
    }

    fn show_info(self) -> bool {
        self.show_progress() && self.out_level <= LogLevel::Info
    }

    fn is_verbose(self) -> bool {
        !self.is_raw_lean() && self.verbosity == Verbosity::Verbose
    }
}

/// Lake-compatible CLI options shared across `leap` and `lake` entry points, accepted both before and after
/// subcommands (matching `Lake/CLI/Main.lean`'s `processLeadingOptions` / `processOptions`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct CliOptions {
    dir: Option<PathBuf>,
    wants_help: bool,
    wants_version: bool,
    verbosity: Verbosity,
    out_level: Option<LogLevel>,
    fail_level: LogLevel,
    jobs: Option<usize>,
    reconfigure: bool,
    no_cache: bool,
    offline: bool,
    ansi: AnsiMode,
    no_olean: bool,
    olean_only: bool,
}

impl Default for CliOptions {
    fn default() -> Self {
        Self {
            dir: None,
            wants_help: false,
            wants_version: false,
            verbosity: Verbosity::Normal,
            out_level: None,
            fail_level: LogLevel::Error,
            jobs: None,
            reconfigure: false,
            no_cache: false,
            offline: false,
            ansi: AnsiMode::Auto,
            no_olean: false,
            olean_only: false,
        }
    }
}

fn parse_jobs_value(value: &str) -> Result<usize, String> {
    let n: usize = value
        .parse()
        .map_err(|_| format!("invalid value `{value}` for `--jobs`: expected a positive integer"))?;
    if n == 0 {
        return Err("invalid value `0` for `--jobs`: must be at least 1".to_owned());
    }
    Ok(n)
}

fn parse_log_level_value(flag: &str, value: &str) -> Result<LogLevel, String> {
    LogLevel::parse(value).ok_or_else(|| {
        format!("invalid value `{value}` for `{flag}`: expected `trace`, `info`, `warning`, or `error`")
    })
}

impl CliOptions {
    fn out_level(&self) -> LogLevel {
        self.out_level.unwrap_or_else(|| self.verbosity.min_log_level())
    }

    fn workspace_dir(&self) -> (PathBuf, bool) {
        match &self.dir {
            Some(d) => (d.clone(), true),
            None => (std::env::current_dir().expect("the current directory"), false),
        }
    }

    /// Consume one Lake/leap option at `args[*i]`, advancing `*i`. Returns `Ok(false)` when `args[*i]` is not
    /// an option (`--`, `-`, or a positional argument).
    fn parse_one(&mut self, args: &[String], i: &mut usize) -> Result<bool, String> {
        let Some(arg) = args.get(*i) else { return Ok(false) };
        if arg == "--" || arg == "-" || !arg.starts_with('-') {
            return Ok(false);
        }
        if arg.starts_with("--") {
            let (flag, eq_val) = match arg.split_once('=') {
                Some((f, v)) => (f, Some(v)),
                None => (arg.as_str(), None),
            };
            let take_val = |i: &mut usize, what: &str| -> Result<&str, String> {
                if let Some(v) = eq_val {
                    *i += 1;
                    Ok(v)
                } else if let Some(v) = args.get(*i + 1) {
                    *i += 2;
                    Ok(v.as_str())
                } else {
                    Err(format!("expected {what} after `{flag}`"))
                }
            };
            let no_val = |i: &mut usize| -> Result<(), String> {
                if eq_val.is_some() {
                    Err(format!("option `{flag}` does not take a value"))
                } else {
                    *i += 1;
                    Ok(())
                }
            };
            match flag {
                "--help" => {
                    no_val(i)?;
                    self.wants_help = true;
                }
                "--version" => {
                    no_val(i)?;
                    self.wants_version = true;
                }
                "--dir" => {
                    let v = take_val(i, "a directory")?;
                    self.dir = Some(PathBuf::from(v));
                }
                "--quiet" => {
                    no_val(i)?;
                    self.verbosity = Verbosity::Quiet;
                }
                "--verbose" => {
                    no_val(i)?;
                    self.verbosity = Verbosity::Verbose;
                }
                "--log-level" => {
                    let v = take_val(i, "a log level")?;
                    self.out_level = Some(parse_log_level_value(flag, v)?);
                }
                "--fail-level" => {
                    let v = take_val(i, "a log level")?;
                    self.fail_level = parse_log_level_value(flag, v)?;
                }
                "--wfail" => {
                    no_val(i)?;
                    self.fail_level = LogLevel::Warning;
                }
                "--iofail" => {
                    no_val(i)?;
                    self.fail_level = LogLevel::Info;
                }
                "--jobs" => {
                    let v = take_val(i, "a positive integer")?;
                    self.jobs = Some(parse_jobs_value(v)?);
                }
                "--reconfigure" => {
                    no_val(i)?;
                    self.reconfigure = true;
                }
                "--no-cache" => {
                    no_val(i)?;
                    self.no_cache = true;
                }
                "--try-cache" => {
                    no_val(i)?;
                    self.no_cache = false;
                }
                "--offline" => {
                    no_val(i)?;
                    self.offline = true;
                }
                "--ansi" => {
                    no_val(i)?;
                    self.ansi = AnsiMode::Ansi;
                }
                "--no-ansi" => {
                    no_val(i)?;
                    self.ansi = AnsiMode::NoAnsi;
                }
                "--no-olean" => {
                    no_val(i)?;
                    self.no_olean = true;
                }
                "--olean-only" => {
                    no_val(i)?;
                    self.olean_only = true;
                }
                // Standard Lake flags whose semantics leap already satisfies or treats as benign no-ops.
                "--allow-empty" | "--keep-toolchain" | "--old" | "--rehash" | "--fail-fast" => {
                    no_val(i)?;
                }
                _ => return Err(format!("unknown option `{arg}` (run `leap --help` for usage)")),
            }
            return Ok(true);
        }

        // Short options (`-x`, `-dDIR`, `-d=DIR`, `-jN`, `-j=N`).
        match arg.as_str() {
            "-h" => {
                self.wants_help = true;
                *i += 1;
            }
            "-V" => {
                self.wants_version = true;
                *i += 1;
            }
            "-q" => {
                self.verbosity = Verbosity::Quiet;
                *i += 1;
            }
            "-v" => {
                self.verbosity = Verbosity::Verbose;
                *i += 1;
            }
            "-R" => {
                self.reconfigure = true;
                *i += 1;
            }
            "-H" => {
                *i += 1;
            }
            "-d" => {
                let Some(v) = args.get(*i + 1) else {
                    return Err("expected a directory after `-d`".to_owned());
                };
                self.dir = Some(PathBuf::from(v));
                *i += 2;
            }
            s if s.starts_with("-d=") => {
                self.dir = Some(PathBuf::from(&s[3..]));
                *i += 1;
            }
            s if s.starts_with("-d") => {
                self.dir = Some(PathBuf::from(&s[2..]));
                *i += 1;
            }
            "-j" => {
                let Some(v) = args.get(*i + 1) else {
                    return Err("expected a positive integer after `-j`".to_owned());
                };
                self.jobs = Some(parse_jobs_value(v)?);
                *i += 2;
            }
            s if s.starts_with("-j=") => {
                self.jobs = Some(parse_jobs_value(&s[3..])?);
                *i += 1;
            }
            s if s.starts_with("-j") => {
                self.jobs = Some(parse_jobs_value(&s[2..])?);
                *i += 1;
            }
            _ => return Err(format!("unknown option `{arg}` (run `leap --help` for usage)")),
        }
        Ok(true)
    }

    /// Consume leading options until the first non-option argument or `--` (matching Lake's `processLeadingOptions`).
    fn parse_leading(&mut self, args: &[String], i: &mut usize) -> Result<(), String> {
        while self.parse_one(args, i)? {}
        Ok(())
    }

    /// Consume all options interleaved with positional arguments until `--`, returning `(positionals, after_dash_dash)`
    /// (matching Lake's `processOptions`).
    fn parse_all(&mut self, args: &[String], i: &mut usize) -> Result<(Vec<String>, Vec<String>), String> {
        let mut positionals = Vec::new();
        let mut after_dd = Vec::new();
        while *i < args.len() {
            if args[*i] == "--" {
                *i += 1;
                after_dd.extend_from_slice(&args[*i..]);
                *i = args.len();
                break;
            }
            if self.parse_one(args, i)? {
                continue;
            }
            positionals.push(args[*i].clone());
            *i += 1;
        }
        Ok((positionals, after_dd))
    }

    /// Like [`CliOptions::parse_all`], also accepting stock Lean `-Dname=value` / `-D name=value` options
    /// for `leap lean`.
    fn parse_all_for_lean(
        &mut self,
        args: &[String],
        i: &mut usize,
    ) -> Result<(Vec<String>, Vec<String>, Vec<(String, String)>), String> {
        let mut positionals = Vec::new();
        let mut after_dd = Vec::new();
        let mut defines = Vec::new();
        while *i < args.len() {
            if args[*i] == "--" {
                *i += 1;
                after_dd.extend_from_slice(&args[*i..]);
                *i = args.len();
                break;
            }
            if let Some(def) = parse_one_define(args, i)? {
                defines.push(def);
                continue;
            }
            if self.parse_one(args, i)? {
                continue;
            }
            positionals.push(args[*i].clone());
            *i += 1;
        }
        Ok((positionals, after_dd, defines))
    }
}

fn parse_define_arg(spec: &str) -> Result<(String, String), String> {
    let Some((name, value)) = spec.split_once('=') else {
        return Err("invalid -D parameter, argument must contain '='".to_owned());
    };
    Ok((name.to_owned(), value.to_owned()))
}

fn parse_one_define(args: &[String], i: &mut usize) -> Result<Option<(String, String)>, String> {
    let Some(arg) = args.get(*i) else { return Ok(None) };
    if arg == "-D" {
        let Some(v) = args.get(*i + 1) else {
            return Err("expected `name=value` after `-D`".to_owned());
        };
        let def = parse_define_arg(v)?;
        *i += 2;
        return Ok(Some(def));
    }
    if let Some(rest) = arg.strip_prefix("-D") {
        let def = parse_define_arg(rest)?;
        *i += 1;
        return Ok(Some(def));
    }
    Ok(None)
}

/// Parse single-file `lean` / `lake env lean` invocations with optional `-D name=value` overrides.
/// Returns `Ok(Some((defines, file)))` on match, `Ok(None)` if other flags or != 1 positional are present,
/// or `Err(msg)` on malformed `-D`.
fn parse_lean_shim_file_args(args: &[String]) -> Result<Option<(Vec<(String, String)>, String)>, String> {
    let mut defines = Vec::new();
    let mut file: Option<String> = None;
    let mut i = 0;
    let mut end_opts = false;
    while i < args.len() {
        if !end_opts && args[i] == "--" {
            end_opts = true;
            i += 1;
            continue;
        }
        if !end_opts {
            if let Some(def) = parse_one_define(args, &mut i)? {
                defines.push(def);
                continue;
            }
            if args[i].starts_with('-') && args[i] != "-" {
                return Ok(None);
            }
        }
        if file.is_some() {
            return Ok(None);
        }
        file = Some(args[i].clone());
        i += 1;
    }
    Ok(file.map(|f| (defines, f)))
}

/// A copy of `from` at `to`, writable by its owner whatever `from`'s mode (Lake rewrites a configuration's trace in
/// place, and stock's builds leave theirs read-only): whether it was made.
fn copy_writable(from: &Path, to: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    std::fs::copy(from, to).is_ok() && std::fs::set_permissions(to, std::fs::Permissions::from_mode(0o644)).is_ok()
}

fn has_lakefile(dir: &Path) -> bool {
    dir.join("lakefile.lean").is_file() || dir.join("lakefile.toml").is_file()
}

fn is_supported_toolchain(tc: &str) -> bool {
    let tc = tc.trim();
    if tc.is_empty() {
        return true;
    }
    // Path-based toolchains (used by Lean's own tests and local builds) and custom leap elan link names.
    if tc.starts_with('/') || tc.starts_with("./") || tc.starts_with("../") {
        return true;
    }
    if tc == "leap" || tc.starts_with("leap-") || tc.starts_with("leap:") {
        return true;
    }
    [
        TOOLCHAIN,
        concat!("leanprover/lean4:", env!("LEAN_VERSION")),
        concat!(env!("LEAN_TOOLCHAIN"), "-leap"),
        concat!("v", env!("LEAN_VERSION")),
        LEAN_VERSION,
        concat!("v", env!("LEAN_VERSION"), "-leap"),
        LEAN_VERSION_TAG,
    ]
    .contains(&tc)
}

/// Fast-fail only when `lean-toolchain` exists and explicitly names a different Lean version.
/// Like Lake, missing or empty `lean-toolchain` files are allowed.
fn check_lean_toolchain(dir: &Path) {
    let path = dir.join("lean-toolchain");
    match std::fs::read_to_string(&path) {
        Ok(text) => {
            if !is_supported_toolchain(&text) {
                fail(&format!(
                    "unsupported lean-toolchain '{}' in {}: leap builds Lean {LEAN_VERSION} ({TOOLCHAIN})",
                    text.trim(),
                    dir.display()
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => fail(&format!("{}: {e}", path.display())),
    }
}

fn validate_workspace_dir(dir: &Path) {
    if !dir.exists() {
        fail(&format!("{}: directory does not exist", dir.display()));
    }
    if !dir.is_dir() {
        fail(&format!("{}: not a directory", dir.display()));
    }
}

/// Active temporary directories created by this process (e.g. `/tmp/leap-run-*`, `/tmp/leap-lean-*`),
/// cleaned up on normal exit, error exit, and `SIGINT`/`SIGTERM`.
static TEMP_DIRS: std::sync::Mutex<Vec<PathBuf>> = std::sync::Mutex::new(Vec::new());
static TEMP_SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        Self::try_new(prefix).unwrap_or_else(|e| fail(&e))
    }

    /// [`TempDir::new`], its directory's failure an error.
    fn try_new(prefix: &str) -> Result<Self, String> {
        let seq = TEMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let name = if seq == 0 {
            format!("{prefix}-{}", std::process::id())
        } else {
            format!("{prefix}-{}-{seq}", std::process::id())
        };
        let dir = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner()).push(dir.clone());
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let mut dirs = TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(pos) = dirs.iter().rposition(|p| p == &self.0) {
            dirs.remove(pos);
        }
        drop(dirs);
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn cleanup_temp_dirs() {
    let dirs = {
        let mut guard = TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner());
        std::mem::take(&mut *guard)
    };
    for dir in dirs {
        let _ = std::fs::remove_dir_all(&dir);
    }
    let paths = std::mem::take(&mut *TEMP_PATHS.lock().unwrap_or_else(|e| e.into_inner()));
    for p in paths {
        remove_temp_path(&p);
    }
}

fn exit_clean(code: i32) -> ! {
    clear_any_transient();
    cleanup_temp_dirs();
    std::process::exit(code)
}

fn format_duration_ms(ms: u64) -> String {
    if ms < 1000 {
        format!("{ms}ms")
    } else if ms < 60_000 {
        format!("{:.1}s", ms as f64 / 1000.0)
    } else {
        let mins = ms / 60_000;
        let secs = (ms % 60_000) as f64 / 1000.0;
        format!("{mins}m{secs:.1}s")
    }
}

/// The caller's `ELAN_HOME` captured before [`configure_release_env`] points `ELAN_HOME` at the bundled `elan/`.
static CALLER_ELAN_HOME: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();

/// Configure environment variables that a packaged release provides for itself and its children.
/// Must be called on the main thread before spawning worker threads.
pub fn configure_release_env() {
    let _ = CALLER_ELAN_HOME.set(std::env::var_os("ELAN_HOME").map(PathBuf::from));
    if let Some(root) = exe_root() {
        let elan = root.join("elan");
        if elan.join("toolchains").is_dir() {
            leap_sys::process::set_env_var("ELAN_HOME", &elan);
        }
    }
}

pub(crate) fn exe_root() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let bin = exe.parent()?;
    bin.parent().map(Path::to_path_buf)
}

/// The installed release root when the executable lives in a release layout (`<root>/bin/leap-elab`
/// alongside `<root>/toolchain` or `<root>/programs`).
pub(crate) fn distribution_root() -> Option<PathBuf> {
    let root = exe_root()?;
    (root.join("toolchain").is_dir() || root.join("programs").is_dir())
        .then(|| std::fs::canonicalize(&root).unwrap_or(root))
}

/// Whether `path` lies inside the running release distribution, which builds and the language server treat as
/// immutable read-only inputs.
pub(crate) fn is_in_distribution(path: &Path) -> bool {
    let Some(root) = distribution_root() else { return false };
    let p = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    p.starts_with(&root)
}

/// Format a concise summary of distinct non-root package names (up to 4) for phase banners.
fn format_dep_packages(deps: &[&crate::build::plan::Module]) -> String {
    let mut pkgs: Vec<&str> = Vec::new();
    for m in deps {
        if let Some(pkg) = m.package.as_deref()
            && !pkgs.contains(&pkg)
        {
            pkgs.push(pkg);
        }
    }
    if pkgs.is_empty() {
        return String::new();
    }
    if pkgs.len() <= 4 {
        format!(": {}", pkgs.join(", "))
    } else {
        format!(": {}, +{} more", pkgs[..4].join(", "), pkgs.len() - 4)
    }
}

/// Extract the most informative trailing lines (preferring any panic/fatal line) from a child build log.
fn extract_log_tail(text: &str, max_lines: usize) -> String {
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    if lines.is_empty() {
        return String::new();
    }
    let window_start = lines.len().saturating_sub(60);
    let anchor = lines[window_start..]
        .iter()
        .rposition(|l| l.contains("panicked at") || l.contains("fatal runtime error"))
        .or_else(|| lines[window_start..].iter().rposition(|l| l.starts_with("error:")));
    if let Some(rel) = anchor {
        let start = window_start + rel;
        let end = (start + max_lines).min(lines.len());
        return lines[start..end].join("\n");
    }
    let start = lines.len().saturating_sub(max_lines);
    lines[start..].join("\n")
}

fn fail_with_log(summary: &str, log: &Path) -> ! {
    fail(&error_with_log(summary, log))
}

fn error_with_log(summary: &str, log: &Path) -> String {
    let tail = std::fs::read_to_string(log)
        .ok()
        .map(|s| extract_log_tail(&s, 20))
        .unwrap_or_default();
    if tail.is_empty() {
        format!("{summary} (see {})", log.display())
    } else {
        format!("{summary} (log: {}):\n{tail}", log.display())
    }
}

pub fn main(args: &[String]) -> i32 {
    dispatch(args, false)
}

/// Entry point when invoked under the name `lake` (from an `elan` custom toolchain).
pub fn lake_main(args: &[String]) -> i32 {
    dispatch(args, true)
}

fn print_version(as_lake: bool) {
    if as_lake {
        println!("Lake version {LAKE_VERSION} (Lean version {LEAN_VERSION_TAG})");
    } else {
        println!("{}", leap_version_line());
    }
}

/// Keep the running release intact while this command and its children use it. The release
/// directory itself is the lock, so read-only installations need no extra file.
fn running_release() -> Option<std::fs::File> {
    let root = exe_root()?;
    if !root.join("metadata.json").is_file() { return None; }
    let dir = std::fs::File::open(&root).unwrap_or_else(|e| fail(&format!("{}: {e}", root.display())));
    dir.try_lock_shared().unwrap_or_else(|e| fail(&format!("cannot use {} during an update: {e}", root.display())));
    if !root.join("metadata.json").is_file() {
        fail("leap was replaced during startup; retry the command");
    }
    Some(dir)
}

/// A busy release must remain at its original path until the last command finishes.
fn lock_for_removal(path: &Path) -> Result<Option<std::fs::File>, String> {
    let dir = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    match dir.try_lock() {
        Ok(()) => Ok(Some(dir)),
        Err(std::fs::TryLockError::WouldBlock) => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

fn dispatch(args: &[String], as_lake: bool) -> i32 {
    if args.is_empty() {
        print_leap_help();
        return 0;
    }
    let mut opts = CliOptions::default();
    let mut i = 0;
    if let Err(e) = opts.parse_leading(args, &mut i) {
        fail_usage(&e);
    }
    if opts.wants_version && i == args.len() {
        print_version(as_lake);
        maybe_hint_update(as_lake, opts.verbosity == Verbosity::Quiet, opts.offline);
        return 0;
    }
    if i == args.len() {
        if opts.wants_help {
            print_leap_help();
            return 0;
        }
        fail_usage("expected a command (run `leap --help` for usage)");
    }
    if opts.wants_version {
        print_version(as_lake);
        return 0;
    }

    let cmd = args[i].as_str();
    i += 1;
    let _release = if !as_lake && matches!(cmd, "update" | "self-update" | "toolchain") {
        None
    } else {
        running_release()
    };

    if as_lake && !matches!(cmd, "build" | "update" | "exe" | "exec" | "test" | "check-test" | "lint" | "check-lint" | "lean" | "serve" | "clean" | "env" | "help") {
        // Matches vscode-lean4's `lake.ts` SubCommandNotFound check.
        eprintln!("error: unknown command '{cmd}'");
        return 1;
    }
    if matches!(cmd, "build" | "exe" | "exec" | "test" | "lint" | "lean") && !opts.wants_help
        && std::env::var_os(crate::build::partial::EVICT_VAR).is_none()
    {
        return rerun_past_cache_misses();
    }

    match cmd {
        "help" => {
            match args.get(i).map(String::as_str) {
                Some("build") => print_build_help(),
                Some("exe" | "exec") => print_exe_help(),
                Some(kind @ ("test" | "lint")) => print_driver_help(kind),
                Some("lean") => print_lean_help(),
                Some("update" | "self-update") => print_update_help(),
                Some("toolchain") => print_toolchain_help(),
                Some("cache") => print_cache_help(),
                Some("serve") => print_serve_help(),
                Some("clean") => print_clean_help(),
                Some("env") => print_env_help(),
                _ => print_leap_help(),
            }
            0
        }
        "build" => {
            let (mut targets, extra) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_build_help();
                return 0;
            }
            targets.extend(extra);
            let ws = workspace_at(&opts.workspace_dir().0);
            // Use small pages for the first plan, before sparse allocations can pin huge
            // pages throughout a dependency build. Keep huge pages for fast warm builds.
            if !ws.state.join("plans").is_dir() {
                leap_sys::allocator::configure_build_allocator();
            }
            let cfg = BuildCfg::new(LogStream::Build, &opts);
            let mut plan = ws.plan(&targets, cfg);
            let modules = plan_modules(&plan);
            let failed = ws.build_with_exes(&mut plan, &modules, cfg, true, true);
            maybe_hint_update(as_lake, opts.verbosity == Verbosity::Quiet, opts.offline);
            if !failed && !opts.offline && !opts.no_cache && !opts.olean_only { ws.complete_in_background(); }
            if failed { 1 } else { 0 }
        }
        "export" => {
            if opts.wants_help || args[i..].first().is_some_and(|a| a == "--help" || a == "-h") {
                print_export_help();
                return 0;
            }
            let rest = &args[i..];
            let (flags, rest): (Vec<&String>, Vec<&String>) = rest.iter().partition(|a| a.starts_with("--") && a.len() > 2);
            let mut export = crate::build::export::Options::default();
            for f in flags {
                match f.as_str() {
                    "--export-unsafe" => export.export_unsafe = true,
                    "--ignore-missing" => export.ignore_missing = true,
                    _ => fail_usage(&format!("unknown option {f} (`--export-mdata` is not supported)")),
                }
            }
            let split = rest.iter().position(|a| a.as_str() == "--");
            let (modules, targets) = match split {
                Some(k) => (&rest[..k], Some(rest[k + 1..].iter().map(|s| s.to_string()).collect::<Vec<_>>())),
                None => (&rest[..], None),
            };
            if modules.is_empty() {
                fail_usage("expected a module (run `leap export --help` for usage)");
            }
            let modules: Vec<String> = modules.iter().map(|s| s.to_string()).collect();
            let workspace = std::path::absolute(opts.workspace_dir().0).expect("the workspace's directory");
            let set = workspace.join(".lake/leap/set");
            if !std::fs::read_to_string(set.join("format")).is_ok_and(|f| f.trim() == crate::artifact::hex(&crate::artifact::toolchain())) {
                fail(&format!("{}: no build of this leap's artifact format; run `leap build` first", set.display()));
            }
            let stdout = std::io::stdout();
            let mut lock = stdout.lock();
            match crate::build::export::run(&set, &modules, targets.as_deref(), export, &mut lock) {
                Ok(()) => 0,
                Err(e) => {
                    eprintln!("uncaught exception: {e}");
                    1
                }
            }
        }
        // Lake's `lake update`; `leap update` updates leap.
        "update" if as_lake => {
            let (packages, rest) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_lake_update_help();
                return 0;
            }
            if !rest.is_empty() {
                fail(&format!("unexpected arguments: {}", rest.join(" ")));
            }
            let ws = workspace_at(&opts.workspace_dir().0);
            ws.update(&packages, BuildCfg::new(LogStream::Build, &opts))
        }
        "update" | "self-update" => run_self_update(&args[i..], &opts),
        "toolchain" => run_toolchain(&args[i..], &opts),
        "exe" | "exec" => {
            if let Err(e) = opts.parse_leading(args, &mut i) {
                fail_usage(&e);
            }
            if opts.wants_help {
                print_exe_help();
                return 0;
            }
            if args.get(i).map(String::as_str) == Some("--") {
                i += 1;
            }
            let Some(name) = args.get(i) else {
                fail_usage("expected `exe NAME [ARG...]` (run `leap exe --help` for usage)");
            };
            let rest = &args[i + 1..];
            let (workspace, _) = opts.workspace_dir();
            run_exe(&workspace_at(&workspace), name, rest, BuildCfg::new(LogStream::Other, &opts))
        }
        "test" | "lint" | "check-test" | "check-lint" => {
            let (positionals, rest) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            let kind = cmd.trim_start_matches("check-");
            if opts.wants_help {
                print_driver_help(kind);
                return 0;
            }
            if !positionals.is_empty() {
                fail(&format!("unexpected arguments: {}", positionals.join(" ")));
            }
            let ws = workspace_at(&opts.workspace_dir().0);
            let cfg = BuildCfg::new(LogStream::Other, &opts);
            let driver = ws.driver(kind);
            if cmd.starts_with("check-") {
                return if driver.kind != "none" || driver.builtin_lint { 0 } else { 1 };
            }
            if driver.builtin_lint {
                fail("the root package enables builtin linting (`builtinLint`), which runs on stock Lean's .olean files: leap does not build them");
            }
            let args = [driver.args, rest].concat();
            match driver.kind.as_str() {
                "script" => ws.run_script(&driver.package, &driver.name, &args),
                "exe" => run_exe(&ws, &driver.target, &args, cfg),
                "lib" => {
                    if !args.is_empty() {
                        fail(&format!("{}: arguments cannot be passed to a library test driver", driver.package));
                    }
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    let mut plan = ws.plan(std::slice::from_ref(&driver.target), cfg);
                    let modules = plan_modules(&plan);
                    if ws.build_with_exes(&mut plan, &modules, cfg, true, true) { 1 } else { 0 }
                }
                _ => fail(&driver.message),
            }
        }
        "cache" => {
            if let Err(e) = opts.parse_leading(args, &mut i) {
                fail_usage(&e);
            }
            if opts.wants_help {
                print_cache_help();
                return 0;
            }
            let (workspace, _) = opts.workspace_dir();
            match &args[i..] {
                [sub] if sub == "status" => cache_status(&crate::elab::lean_meta::home_cache_dir()),
                [sub] if sub == "clean" => cache_clean(&crate::elab::lean_meta::home_cache_dir()),
                [sub] if sub == "key" => {
                    let cfg = BuildCfg::new(LogStream::Other, &opts);
                    let ws = workspace_at(&workspace);
                    let plan = ws.plan(&[], cfg);
                    for (package, key) in ws.package_keys(&plan) {
                        println!("{package} {}", crate::build::dependency_cache::manifest_path(&key));
                    }
                    0
                }
                [sub, ..] if (sub == "get" || sub == "complete") && (opts.offline || opts.no_cache) => {
                    fail_usage(&format!("`leap cache {sub}` downloads from the leap cache, which --offline and --no-cache forbid"))
                }
                [sub] if sub == "get" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).cache_get(cfg, false)
                }
                [sub, full] if sub == "get" && full == "--full" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).cache_get(cfg, true)
                }
                [sub, baseline] if sub == "get" && baseline.starts_with("--baseline=") => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).cache_get_baseline(&baseline["--baseline=".len()..], cfg)
                }
                // What a build starts when archives brought partial artifacts (`Workspace::complete_in_background`).
                [sub] if sub == "complete" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).cache_complete(cfg)
                }
                [sub] if sub == "build-baseline" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).build_baseline(cfg)
                }
                [sub, out] if sub == "pack-baseline" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).pack_baseline(Path::new(out), cfg)
                }
                [sub, out, package] if sub == "pack" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).pack_dependencies(Path::new(out), package, cfg)
                }
                _ => fail_usage("expected `cache <get [--full|--baseline=ID]|status|clean|key|pack DIR PACKAGE|build-baseline|pack-baseline DIR>` (run `leap cache --help` for usage)"),
            }
        }
        "lean" => {
            let (positionals, after_dd, mut defines) = match opts.parse_all_for_lean(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_lean_help();
                return 0;
            }
            let file = match (positionals.as_slice(), after_dd.as_slice()) {
                ([f], []) | ([], [f]) => f.as_str(),
                ([f], extra) => {
                    let mut j = 0;
                    while j < extra.len() {
                        match parse_one_define(extra, &mut j) {
                            Ok(Some(def)) => defines.push(def),
                            Ok(None) => fail_usage(&format!("unknown option `{}` (run `leap lean --help` for usage)", extra[j])),
                            Err(e) => fail_usage(&e),
                        }
                    }
                    f.as_str()
                }
                ([], []) => fail_usage("expected `lean FILE` (run `leap lean --help` for usage)"),
                _ => fail_usage("expected a single FILE for `leap lean` (run `leap lean --help` for usage)"),
            };
            let (workspace, workspace_explicit) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            let cfg = BuildCfg::new(LogStream::Other, &opts);
            run_leap_lean(&workspace, workspace_explicit, file, cfg, &defines, LeanInvocationMode::LakeSetup)
        }
        "serve" => {
            let (positionals, after_dd) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_serve_help();
                return 0;
            }
            if !positionals.is_empty() {
                fail_usage(&format!(
                    "unexpected argument `{}` for `leap serve` (pass server arguments after `--`)",
                    positionals[0]
                ));
            }
            let (workspace, _) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            if opts.verbosity == Verbosity::Verbose {
                VERBOSE.store(true, std::sync::atomic::Ordering::Relaxed);
            }
            // Its workspace's, while the server starts no thread: the documents it opens are in this workspace.
            crate::elab::lean_meta::claim_workspace(&workspace).unwrap_or_else(|e| fail(&e));
            let _ = std::env::set_current_dir(&workspace);
            crate::lsp::serve(&after_dd, true)
        }
        "env" => {
            let mut rest = &args[i..];
            if rest.first().is_some_and(|a| a == "--help" || a == "-h") || opts.wants_help {
                print_env_help();
                return 0;
            }
            if rest.first().is_some_and(|a| a == "--") {
                rest = &rest[1..];
            }
            let Some((prog, prog_args)) = rest.split_first() else {
                fail_usage("expected a command after `env` (run `lake env --help` for usage)");
            };
            let (workspace, workspace_explicit) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            if prog == "lean" {
                let is_shim_flag = prog_args.first().is_some_and(|a| {
                    matches!(
                        a.as_str(),
                        "--version" | "-v" | "--help" | "-h" | "--print-prefix" | "--print-libdir" | "--server" | "--worker" | "--run"
                    )
                });
                // A file or script, which may read a dependency's deferred part, runs past the cache's failures.
                let runs_file = !is_shim_flag && !prog_args.is_empty() || prog_args.first().is_some_and(|a| a == "--run");
                if runs_file && std::env::var_os(crate::build::partial::EVICT_VAR).is_none() {
                    return rerun_past_cache_misses();
                }
                if let [run, file, rest @ ..] = prog_args
                    && run == "--run"
                {
                    let ws_set = workspace.join(".lake/leap/set");
                    let ws_ok = std::fs::read_to_string(ws_set.join("format"))
                        .is_ok_and(|f| f.trim() == crate::artifact::hex(&crate::artifact::toolchain()));
                    return run_lean_script(ws_ok.then_some(ws_set.as_path()), file, rest);
                }
                if is_shim_flag || prog_args.is_empty() {
                    return lean_main(prog_args);
                }
                match parse_lean_shim_file_args(prog_args) {
                    Ok(Some((defines, file))) => {
                        let cfg = BuildCfg::new(LogStream::Other, &opts);
                        return run_leap_lean(&workspace, workspace_explicit, &file, cfg, &defines, LeanInvocationMode::RawLean);
                    }
                    Ok(None) => {}
                    Err(e) => fail_usage(&e),
                }
            }
            let mut path_entries: Vec<PathBuf> = Vec::new();
            if let Ok(exe) = std::env::current_exe()
                && let Some(dir) = exe.parent()
            {
                path_entries.push(dir.to_path_buf());
            }
            let bin_dir = workspace.join(".lake/build/bin");
            if bin_dir.is_dir() {
                path_entries.push(bin_dir);
            }
            if let Some(existing) = std::env::var_os("PATH") {
                path_entries.extend(std::env::split_paths(&existing));
            }
            let joined_path = std::env::join_paths(path_entries).unwrap_or_default();
            let mut command = std::process::Command::new(prog);
            command.args(prog_args).env("PATH", joined_path);
            // Lake's `lake env` names the toolchain as `lean --print-prefix` does; a verifier's runner puts its `bin` on PATH.
            if let Some(root) = exe_root() {
                command.env("LEAN_SYSROOT", root);
            }
            let status = command
                .status()
                .unwrap_or_else(|e| fail(&format!("{prog}: {e}")));
            status.code().unwrap_or(1)
        }
        "clean" => {
            let (positionals, after_dd) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_clean_help();
                return 0;
            }
            if !positionals.is_empty() || !after_dd.is_empty() {
                fail_usage("`leap clean` takes no arguments");
            }
            let (workspace, _) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            for rel in [".lake/leap", ".lake/build"] {
                let p = workspace.join(rel);
                if p.exists() {
                    std::fs::remove_dir_all(&p).unwrap_or_else(|e| fail(&format!("{}: {e}", p.display())));
                }
            }
            0
        }
        other => fail_usage(&format!("unknown command `{other}` (run `leap --help` for usage)")),
    }
}

/// Process-wide verbose flag set by `leap serve -v` without mutating process environment variables.
static VERBOSE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub(crate) fn is_verbose() -> bool {
    VERBOSE.load(std::sync::atomic::Ordering::Relaxed) || std::env::var_os("LEAP_VERBOSE").is_some()
}

/// The installation of [`TOOLCHAIN`] in elan's directory (`ELAN_HOME`, `~/.elan`), or the release's bundled
/// `elan/toolchains/<name>` directory beside the binary: the toolchain prefix Lake is given, of which leap runs and
/// reads nothing.
pub(crate) fn toolchain_prefix() -> PathBuf {
    try_toolchain_prefix().unwrap_or_else(|e| fail(&e))
}

/// elan's directory name of [`TOOLCHAIN`] (`leanprover/lean4:v4.35.0` is `leanprover--lean4---v4.35.0`).
fn toolchain_name() -> String {
    TOOLCHAIN.replace(':', "---").replace('/', "--")
}

/// The toolchain's base dependency set, installed for leap (`LEAP_TOOLCHAIN`, the release's bundled `toolchain/`
/// beside the binary, or `~/.cache/leap/toolchains/NAME`, NAME [`toolchain_name`]), resolved once (the installation
/// may be a link to a published set), so that what this command and the processes it starts read stays that set while
/// the installation is relinked.
pub(crate) fn toolchain_set() -> PathBuf {
    try_toolchain_set().unwrap_or_else(|e| fail(&e))
}

/// Make the toolchain set `set` the one every build and program this process starts runs on (`LEAP_TOOLCHAIN`): its
/// Lean core's and LeapMeta's images and code from its artifacts, and no stock file (`LEAP_LEAN_PATH`).
pub(crate) fn use_toolchain(set: &Path) {
    leap_sys::process::set_env_var("LEAP_TOOLCHAIN", set);
    leap_sys::process::remove_env_var("LEAP_LEAN_PATH");
}

/// The packages of the dependency modules `modules`, each with its number of them, the most first.
fn packages_by_size<'a>(modules: &[&'a crate::build::plan::Module]) -> Vec<(&'a str, usize)> {
    let mut counts: Vec<(&str, usize)> = Vec::new();
    for m in modules {
        let p = m.package.as_deref().unwrap_or("?");
        match counts.iter_mut().find(|(q, _)| *q == p) {
            Some((_, n)) => *n += 1,
            None => counts.push((p, 1)),
        }
    }
    counts.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    counts
}

/// The dependency modules `modules` by their largest package: `mathlib and its 7 dependencies`.
fn dependencies_label(modules: &[&crate::build::plan::Module]) -> String {
    match packages_by_size(modules).as_slice() {
        [] => String::from("no dependencies"),
        [(p, _)] => p.to_string(),
        [(p, _), rest @ ..] => format!("{p} and its {} dependencies", rest.len()),
    }
}

/// The repository's files that find releases (`install.sh`, `release/tags.txt`,
/// `release/versions.txt`), on its main branch; the releases themselves are its GitHub Releases.
const DEFAULT_RELEASE_URL: &str = "https://raw.githubusercontent.com/zksecurity/leap/main";
const UPDATE_CHECK_INTERVAL_SECS: u64 = 24 * 60 * 60;

fn leap_home() -> PathBuf {
    if let Some(h) = std::env::var_os("LEAP_HOME")
        && !h.is_empty()
    {
        return PathBuf::from(h);
    }
    PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".leap")
}

fn release_url() -> String {
    match std::env::var("LEAP_RELEASE_URL") {
        Ok(u) if !u.trim().is_empty() => u.trim().trim_end_matches('/').to_owned(),
        _ => DEFAULT_RELEASE_URL.to_owned(),
    }
}

/// Parse a release tag for ordering: either legacy `v<major>.<minor>.<patch>[-<pre>]` (epoch 0) or
/// `<lean>-<leap>[-<pre>]` such as `4.35-0.6`, `4.36-0.6` or `4.36-0.7-rc1` (epoch 1).
/// Stable releases sort after prereleases of the same version.
fn parse_release_tag(tag: &str) -> Option<(u8, Vec<u64>, Vec<u64>, bool, String)> {
    let valid_pre = |p: &str| {
        !p.is_empty() && p.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    };
    let parse_nums = |s: &str, min_parts: usize| -> Option<Vec<u64>> {
        let parts: Vec<u64> = s
            .split('.')
            .map(|p| (!p.is_empty() && p.bytes().all(|b| b.is_ascii_digit())).then(|| p.parse().ok()).flatten())
            .collect::<Option<Vec<_>>>()?;
        (parts.len() >= min_parts).then_some(parts)
    };
    if let Some(rest) = tag.strip_prefix('v') {
        let (core, pre) = match rest.split_once('-') {
            Some((c, p)) if valid_pre(p) => (c, p.to_owned()),
            Some(_) => return None,
            None => (rest, String::new()),
        };
        let nums = parse_nums(core, 3)?;
        if nums.len() != 3 {
            return None;
        }
        return Some((0, Vec::new(), nums, pre.is_empty(), pre));
    }
    let (lean, rest) = tag.split_once('-')?;
    let lean_nums = parse_nums(lean, 2)?;
    let (leap, pre) = match rest.split_once('-') {
        Some((c, p)) if valid_pre(p) => (c, p.to_owned()),
        Some(_) => return None,
        None => (rest, String::new()),
    };
    let leap_nums = parse_nums(leap, 2)?;
    Some((1, lean_nums, leap_nums, pre.is_empty(), pre))
}

fn is_valid_release_tag(tag: &str) -> bool {
    parse_release_tag(tag).is_some()
}

fn is_newer_release(candidate: &str, current: &str) -> bool {
    match (parse_release_tag(candidate), parse_release_tag(current)) {
        (Some(c), Some(cur)) => c > cur,
        _ => false,
    }
}

/// Currently installed release tag: `$LEAP_HOME/current/metadata.json`'s `tag`, else `$LEAP_HOME/current`
/// symlink target basename, else compiled `LEAP_VERSION` when it is a release tag.
fn installed_release_tag(home: &Path) -> Option<String> {
    if let Some(tag) = release_tag(&home.join("current")) {
        return Some(tag);
    }
    if let Ok(target) = std::fs::read_link(home.join("current"))
        && let Some(name) = target.file_name().and_then(|s| s.to_str())
        && is_valid_release_tag(name)
    {
        return Some(name.to_owned());
    }
    if is_valid_release_tag(LEAP_VERSION) {
        return Some(LEAP_VERSION.to_owned());
    }
    None
}

#[derive(Debug, PartialEq, Eq)]
struct UpdateArgs {
    help: bool,
    check: bool,
    force: bool,
    prune: bool,
    tag: Option<String>,
}

fn parse_update_args(args: &[String]) -> Result<UpdateArgs, String> {
    let mut out = UpdateArgs { help: false, check: false, force: false, prune: false, tag: None };
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => out.help = true,
            "--check" => out.check = true,
            "--force" => out.force = true,
            "--prune" => out.prune = true,
            s if s.starts_with('-') => {
                return Err(format!("unknown option `{s}` for `leap update` (run `leap update --help` for usage)"));
            }
            tag => {
                if out.tag.is_some() {
                    return Err("expected at most one release TAG for `leap update`".to_owned());
                }
                if !is_valid_release_tag(tag) {
                    return Err(format!("invalid release tag `{tag}` (expected e.g. `4.35-0.6`)"));
                }
                out.tag = Some(tag.to_owned());
            }
        }
    }
    Ok(out)
}

fn unix_now_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

fn latest_check_path() -> PathBuf {
    crate::elab::lean_meta::cache_dir().join("latest-check.json")
}

fn write_latest_check(latest: &str) {
    let path = latest_check_path();
    let Some(parent) = path.parent() else { return };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let body = serde_json::json!({ "checked_at": unix_now_secs(), "latest": latest }).to_string();
    let tmp = path.with_extension(format!("json.tmp.{}", std::process::id()));
    if std::fs::write(&tmp, body).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    }
}

/// A Lean version's ordering key: its numeric components, then a release after its prereleases (`4.36.0-rc1`).
fn lean_version_key(version: &str) -> (Vec<u64>, bool, String) {
    let (core, pre) = version.split_once('-').unwrap_or((version, ""));
    (core.split('.').map(|p| p.parse().unwrap_or(0)).collect(), pre.is_empty(), pre.to_owned())
}

/// A Lean version as `leap toolchain` takes it, `4.35.0`, `v4.35.0` or `leanprover/lean4:v4.35.0`, as the release
/// site and `$LEAP_HOME/toolchains` name it: `4.35.0`.
fn parse_lean_version(arg: &str) -> Result<String, String> {
    let version = arg.rsplit(':').next().unwrap_or(arg);
    let version = version.strip_prefix('v').unwrap_or(version);
    let core = version.split_once('-').map_or(version, |(core, _)| core);
    let numeric = core.split('.').count() == 3 && core.split('.').all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()));
    if numeric && version.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-')) {
        Ok(version.to_owned())
    } else {
        Err(format!("not a Lean version: `{arg}` (expected e.g. `4.35.0`)"))
    }
}

/// A line of `release/versions.txt`: a Lean version leap has releases for, its newest release, and its
/// status (`active` for the latest release's Lean version, `maintenance` for the others).
#[derive(Debug, PartialEq, Eq)]
struct SiteLine {
    lean: String,
    tag: String,
    status: String,
}

fn parse_versions(text: &str) -> Result<Vec<SiteLine>, String> {
    let mut out = Vec::new();
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        match line.split_whitespace().collect::<Vec<_>>()[..] {
            [lean, tag, status] if parse_lean_version(lean).as_deref() == Ok(lean) && is_valid_release_tag(tag) => {
                out.push(SiteLine { lean: lean.to_owned(), tag: tag.to_owned(), status: status.to_owned() });
            }
            _ => return Err(format!("unexpected line in release/versions.txt: `{line}`")),
        }
    }
    Ok(out)
}

/// `curl ARGS URL`, its output captured, with `LEAP_GITHUB_TOKEN`'s authorization when it is set (a token that can read
/// zksecurity/leap, which a private repository needs): the header goes through curl's stdin, not its command line.
fn curl(args: &[&str], url: &str) -> Result<std::process::Output, String> {
    use std::io::Write;
    let mut child = Command::new("curl")
        .args(args)
        .args(["-H", "@-", url])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to run `curl`: {e}"))?;
    let mut stdin = child.stdin.take().expect("curl's stdin is piped");
    if let Ok(token) = std::env::var("LEAP_GITHUB_TOKEN")
        && !token.is_empty()
    {
        // A curl that ended before reading it reports its own failure.
        let _ = stdin.write_all(format!("Authorization: Bearer {token}\n").as_bytes());
    }
    drop(stdin);
    child.wait_with_output().map_err(|e| format!("failed to run `curl`: {e}"))
}

/// The repository's file `name`.
fn fetch_site_file(url: &str, name: &str) -> Result<String, String> {
    let file_url = format!("{url}/{name}");
    let out = curl(&["-fsSL", "--max-time", "15"], &file_url)?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr).trim().to_owned();
        return Err(if err.is_empty() {
            format!("failed to fetch {file_url} ({})", out.status)
        } else {
            format!("failed to fetch {file_url}: {err}")
        });
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The Lean versions leap has releases for, from `release/versions.txt`; the active one's tag is the latest release.
fn fetch_versions(url: &str) -> Result<Vec<SiteLine>, String> {
    let lines = parse_versions(&fetch_site_file(url, "release/versions.txt")?)?;
    if let Some(active) = lines.iter().find(|l| l.status == "active") {
        write_latest_check(&active.tag);
    }
    Ok(lines)
}

/// The installed releases, each `$LEAP_HOME/toolchains/LEAN/TAG` holding `bin/leap`: per Lean version, oldest first,
/// its tags, oldest first.
fn installed_toolchains(home: &Path) -> Vec<(String, Vec<String>)> {
    let names = |dir: &Path| -> Vec<String> {
        std::fs::read_dir(dir)
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|e| e.file_name().into_string().ok())
            .collect()
    };
    let root = home.join("toolchains");
    let mut out: Vec<(String, Vec<String>)> = names(&root)
        .into_iter()
        .filter(|lean| parse_lean_version(lean).as_deref() == Ok(lean.as_str()))
        .filter_map(|lean| {
            let dir = root.join(&lean);
            let mut tags: Vec<String> = names(&dir)
                .into_iter()
                .filter(|t| parse_release_tag(t).is_some() && dir.join(t).join("bin/leap").is_file())
                .collect();
            tags.sort_by_key(|t| parse_release_tag(t));
            (!tags.is_empty()).then_some((lean, tags))
        })
        .collect();
    out.sort_by_key(|(lean, _)| lean_version_key(lean));
    out
}

/// Install the release `tag` with the repository's `install.sh`, which keeps download, SHA256 check, layout,
/// `current`, the toolchain link, the front and the elan link in one place.
fn run_installer(url: &str, home: &Path, tag: &str) -> Result<(), String> {
    let tmp = TempDir::new("leap-update");
    let script = tmp.path().join("install.sh");
    let install_url = format!("{url}/install.sh");
    let script_path = script.to_string_lossy();
    let dl = curl(&["-fsSL", "--max-time", "30", "-o", &script_path], &install_url)?;
    if !dl.status.success() {
        return Err(format!("failed to download {install_url}: {}", String::from_utf8_lossy(&dl.stderr).trim()));
    }
    let status = Command::new("sh")
        .arg(&script)
        .arg(tag)
        .env("LEAP_HOME", home)
        .env("LEAP_RELEASE_URL", url)
        .stdin(Stdio::null())
        .status()
        .map_err(|e| format!("failed to run installer: {e}"))?;
    if !status.success() {
        return Err(format!("installing leap {tag} failed ({status})"));
    }
    Ok(())
}

/// Remove the links in `toolchain_links` that point into one of `removed` and dangle now.
fn remove_links_into(toolchain_links: &Path, removed: &[PathBuf]) -> Result<(), String> {
    for entry in std::fs::read_dir(toolchain_links).into_iter().flatten().flatten() {
        let link = entry.path();
        if let Ok(target) = std::fs::read_link(&link) {
            let target = if target.is_absolute() { target } else { toolchain_links.join(target) };
            if removed.iter().any(|d| target.starts_with(d)) && !link.exists() {
                std::fs::remove_file(&link).map_err(|e| format!("{}: {e}", link.display()))?;
            }
        }
    }
    Ok(())
}

/// Remove the installed releases that are neither the newest of their Lean version nor the one `current` points to:
/// each other `$LEAP_HOME/toolchains/LEAN/TAG`, and each `$LEAP_HOME/releases/TAG` of the layout before the Lean
/// version was in it but current's, with the toolchain links in `~/.cache/leap/toolchains` that pointed into them.
/// Returns `(count_removed, bytes_freed)`.
fn prune_old_releases(home: &Path) -> Result<(usize, u64), String> {
    prune_old_releases_in(home, &crate::elab::lean_meta::home_cache_dir().join("toolchains"))
}

fn prune_old_releases_in(home: &Path, toolchain_links: &Path) -> Result<(usize, u64), String> {
    let current = std::fs::canonicalize(home.join("current")).ok();
    let read = |dir: &Path| -> Result<Vec<PathBuf>, String> {
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for entry in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            out.push(entry.map_err(|e| format!("{}: {e}", dir.display()))?.path());
        }
        out.sort();
        Ok(out)
    };
    let tag_of = |path: &Path| path.file_name().and_then(|n| n.to_str()).and_then(parse_release_tag);
    let is_release = |path: &Path| path.is_dir() && !path.is_symlink() && tag_of(path).is_some();
    let is_current = |path: &Path| current.is_some() && std::fs::canonicalize(path).ok() == current;
    let mut doomed = Vec::new();
    for version in read(&home.join("toolchains"))? {
        if !version.is_dir() || version.is_symlink() {
            continue;
        }
        let releases: Vec<PathBuf> = read(&version)?.into_iter().filter(|r| is_release(r)).collect();
        let newest = releases.iter().max_by_key(|r| tag_of(r)).cloned();
        doomed.extend(releases.into_iter().filter(|r| Some(r) != newest.as_ref() && !is_current(r)));
    }
    doomed.extend(read(&home.join("releases"))?.into_iter().filter(|r| is_release(r) && !is_current(r)));
    let mut freed = 0u64;
    let mut removed = Vec::new();
    for path in doomed {
        let Some(_lock) = lock_for_removal(&path)? else { continue };
        freed = freed.saturating_add(freed_by(std::slice::from_ref(&path)));
        std::fs::remove_dir_all(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        removed.push(path);
    }
    let releases_dir = home.join("releases");
    if releases_dir.is_dir() && read(&releases_dir)?.is_empty() {
        std::fs::remove_dir(&releases_dir).map_err(|e| format!("{}: {e}", releases_dir.display()))?;
    }
    remove_links_into(toolchain_links, &removed)?;
    Ok((removed.len(), freed))
}

/// Remove the leap toolchain of Lean version `lean`, all its releases, with the toolchain links that pointed into it.
/// When `current` is one of them, it moves to the newest release of the newest Lean version left; the only Lean
/// version installed is not removed. Returns the bytes freed.
fn remove_toolchain_in(home: &Path, lean: &str, toolchain_links: &Path) -> Result<u64, String> {
    let dir = home.join("toolchains").join(lean);
    if !dir.is_dir() {
        return Err(format!("no leap toolchain for Lean {lean} is installed in {}", home.display()));
    }
    let mut locks = Vec::new();
    for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = entry.map_err(|e| e.to_string())?.path();
        if path.is_dir() && !path.is_symlink() {
            locks.push(lock_for_removal(&path)?.ok_or_else(|| format!("{} is in use", path.display()))?);
        }
    }
    let canonical = std::fs::canonicalize(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    if std::fs::canonicalize(home.join("current")).is_ok_and(|c| c.starts_with(&canonical)) {
        let Some((other, tags)) = installed_toolchains(home).into_iter().filter(|(l, _)| l != lean).next_back() else {
            return Err(format!(
                "Lean {lean} is the only Lean version leap has installed: to uninstall leap, delete {}",
                home.display()
            ));
        };
        let newest = tags.last().expect("installed_toolchains lists Lean versions with releases");
        let tmp = home.join("current.tmp");
        let _ = std::fs::remove_file(&tmp);
        std::os::unix::fs::symlink(format!("toolchains/{other}/{newest}"), &tmp)
            .and_then(|()| std::fs::rename(&tmp, home.join("current")))
            .map_err(|e| format!("{}: {e}", home.join("current").display()))?;
    }
    let freed = freed_by(std::slice::from_ref(&dir));
    std::fs::remove_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    remove_links_into(toolchain_links, &[dir])?;
    Ok(freed)
}

fn print_toolchain_help() {
    println!(
        "\
Usage: leap toolchain <subcommand>

leap has a toolchain per Lean version, in ~/.leap/toolchains/VERSION; `leap` runs the one of the project's
`lean-toolchain`, installing it first when it is missing.

Subcommands:
  list                List the installed toolchains and the Lean versions leap has releases for
  install VERSION     Install the newest release for Lean VERSION (e.g. 4.35.0)
  remove VERSION      Remove the toolchain for Lean VERSION, all its releases"
    );
}

fn run_toolchain(args: &[String], leading: &CliOptions) -> i32 {
    if leading.wants_help || args.iter().any(|a| a == "-h" || a == "--help") {
        print_toolchain_help();
        return 0;
    }
    let url = release_url();
    let home = leap_home();
    let version = |arg: &String| parse_lean_version(arg).unwrap_or_else(|e| fail_usage(&e));
    match args {
        [sub] if sub == "list" => {
            let installed = installed_toolchains(&home);
            let current = std::fs::canonicalize(home.join("current")).ok();
            if installed.is_empty() {
                println!("No leap toolchain is installed in {}.", home.display());
            } else {
                println!("Installed in {}:", home.join("toolchains").display());
                for (lean, tags) in &installed {
                    let tags: Vec<String> = tags
                        .iter()
                        .map(|t| {
                            let path = std::fs::canonicalize(home.join("toolchains").join(lean).join(t)).ok();
                            if path.is_some() && path == current { format!("{t} (current)") } else { t.clone() }
                        })
                        .collect();
                    println!("  Lean {lean}: {}", tags.join(", "));
                }
            }
            match fetch_versions(&url) {
                Ok(site) => {
                    println!("Released at {url}:");
                    for line in &site {
                        println!("  Lean {}: {} ({})", line.lean, line.tag, line.status);
                    }
                    0
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    1
                }
            }
        }
        [sub, arg] if sub == "install" => {
            let lean = version(arg);
            let site = fetch_versions(&url).unwrap_or_else(|e| fail(&e));
            let Some(line) = site.iter().find(|l| l.lean == lean) else {
                let supported: Vec<&str> = site.iter().map(|l| l.lean.as_str()).collect();
                fail(&format!("leap has no release for Lean {lean}: it supports Lean {}", supported.join(", ")));
            };
            let installed = installed_toolchains(&home);
            if installed.iter().any(|(l, tags)| *l == lean && tags.last() == Some(&line.tag)) {
                println!("leap {} for Lean {lean} is installed.", line.tag);
                return 0;
            }
            run_installer(&url, &home, &line.tag).unwrap_or_else(|e| fail(&e));
            0
        }
        [sub, arg] if sub == "remove" => {
            let lean = version(arg);
            let links = crate::elab::lean_meta::home_cache_dir().join("toolchains");
            let freed = remove_toolchain_in(&home, &lean, &links).unwrap_or_else(|e| fail(&e));
            println!("Removed the leap toolchain for Lean {lean} ({}).", format_bytes(freed));
            0
        }
        _ => fail_usage("expected `leap toolchain list`, `leap toolchain install VERSION` or `leap toolchain remove VERSION`"),
    }
}

fn elan_leap_linked() -> bool {
    let elan = CALLER_ELAN_HOME
        .get()
        .and_then(|v| v.clone())
        .or_else(|| std::env::var_os("ELAN_HOME").map(PathBuf::from))
        .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"));
    elan.join("toolchains/leap").exists()
}

fn print_pruned(result: Result<(usize, u64), String>) {
    match result {
        Ok((0, _)) => {}
        Ok((n, bytes)) => {
            let noun = if n == 1 { "release" } else { "releases" };
            println!("Pruned {n} older {noun} ({}).", format_bytes(bytes));
        }
        Err(e) => eprintln!("warning: could not prune older releases: {e}"),
    }
}

/// `leap update`: the newest release of each installed Lean version and of the latest release's, or the release TAG.
fn run_self_update(args: &[String], leading: &CliOptions) -> i32 {
    let parsed = match parse_update_args(args) {
        Ok(p) => p,
        Err(e) => fail_usage(&e),
    };
    if leading.wants_help || parsed.help {
        print_update_help();
        return 0;
    }
    let url = release_url();
    let home = leap_home();
    let installed = installed_toolchains(&home);
    let newest_installed = |lean: &str| installed.iter().find(|(l, _)| l == lean).and_then(|(_, tags)| tags.last());

    if let Some(tag) = &parsed.tag {
        let have = installed.iter().any(|(_, tags)| tags.contains(tag));
        if parsed.check {
            if have {
                println!("leap {tag} is installed.");
            } else {
                println!("leap {tag} is not installed: `leap update {tag}` installs it.");
            }
            return 0;
        }
        if have && !parsed.force {
            println!("leap {tag} is already installed.");
        } else {
            run_installer(&url, &home, tag).unwrap_or_else(|e| fail(&e));
            println!("Installed leap {tag}.");
        }
        if parsed.prune {
            print_pruned(prune_old_releases(&home));
        }
        return 0;
    }

    let site = fetch_versions(&url).unwrap_or_else(|e| fail(&e));
    for (lean, tags) in &installed {
        if !site.iter().any(|l| l.lean == *lean) {
            let tag = tags.last().expect("installed_toolchains lists Lean versions with releases");
            println!("Lean {lean}: leap {tag} (no releases are published for Lean {lean}).");
        }
    }
    let targets = site.iter().filter(|l| l.status == "active" || newest_installed(&l.lean).is_some());
    let mut changed = false;
    let mut failed = false;
    for SiteLine { lean, tag, .. } in targets {
        let have = newest_installed(lean);
        if parsed.check {
            match have {
                Some(h) if h == tag => println!("Lean {lean}: leap is up to date ({tag})."),
                Some(h) => println!("Lean {lean}: leap {tag} is available (installed: {h}). Run `leap update` to upgrade."),
                None => println!("Lean {lean}: leap {tag} is available. Run `leap update` to install it."),
            }
            continue;
        }
        if have == Some(tag) && !parsed.force {
            println!("Lean {lean}: leap is up to date ({tag}).");
            continue;
        }
        if let Err(e) = run_installer(&url, &home, tag) {
            eprintln!("error: Lean {lean}: {e}");
            failed = true;
            continue;
        }
        changed = true;
        match have {
            Some(h) if h == tag => println!("Lean {lean}: reinstalled leap {tag}."),
            Some(h) => println!("Lean {lean}: updated leap from {h} to {tag}."),
            None => println!("Lean {lean}: installed leap {tag}."),
        }
    }
    if parsed.check {
        return 0;
    }
    if parsed.prune {
        print_pruned(prune_old_releases(&home));
    }
    if changed && elan_leap_linked() {
        println!("If VS Code is open, run \"Lean 4: Restart Server\" to pick up the update.");
    }
    i32::from(failed)
}

/// Non-intrusive, zero-latency check for a newer release: reads `~/.cache/leap/latest-check.json` and prints
/// a one-line hint on interactive stdout when a newer release is known, refreshing the cache asynchronously
/// at most once per day. Skipped in `lake` mode, non-TTY output, quiet/offline runs, dev builds, and when
/// `LEAP_NO_UPDATE_CHECK` is set.
fn maybe_hint_update(as_lake: bool, quiet: bool, offline: bool) {
    use std::io::IsTerminal;
    if as_lake
        || quiet
        || offline
        || std::env::var_os("LEAP_NO_UPDATE_CHECK").is_some()
        || !std::io::stdout().is_terminal()
    {
        return;
    }
    let home = leap_home();
    let Some(current) = installed_release_tag(&home) else { return };
    let path = latest_check_path();
    let now = unix_now_secs();
    let mut needs_refresh = true;
    if let Ok(text) = std::fs::read_to_string(&path)
        && let Ok(val) = serde_json::from_str::<serde_json::Value>(&text)
    {
        let checked_at = val["checked_at"].as_u64().unwrap_or(0);
        if now.saturating_sub(checked_at) < UPDATE_CHECK_INTERVAL_SECS {
            needs_refresh = false;
        }
        if let Some(latest) = val["latest"].as_str()
            && is_newer_release(latest, &current)
        {
            println!("note: leap {latest} is available (you have {current}); run `leap update` to upgrade");
        }
    }
    if needs_refresh {
        let Some(parent) = path.parent() else { return };
        let _ = std::fs::create_dir_all(parent);
        let url = format!("{}/release/versions.txt", release_url());
        let tmp = path.with_extension(format!("json.bg.{}", std::process::id()));
        // Detached best-effort refresh: never blocks the current command.
        let _ = Command::new("sh")
            .args([
                "-c",
                "tag=$({ [ -z \"$LEAP_GITHUB_TOKEN\" ] || printf 'Authorization: Bearer %s\\n' \"$LEAP_GITHUB_TOKEN\"; } | curl -fsSL --max-time 3 -H @- \"$1\" 2>/dev/null | awk '$3 == \"active\" {print $2}') && case \"$tag\" in v[0-9]*|[0-9]*.*-[0-9]*.*) printf '{\"checked_at\":%s,\"latest\":\"%s\"}\\n' \"$(date +%s)\" \"$tag\" > \"$2\" && mv -f \"$2\" \"$3\" ;; esac",
                "sh",
            ])
            .arg(&url)
            .arg(&tmp)
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn();
    }
}

fn format_bytes(bytes: u64) -> String {
    const KB: f64 = 1024.0;
    const MB: f64 = 1024.0 * 1024.0;
    const GB: f64 = 1024.0 * 1024.0 * 1024.0;
    let b = bytes as f64;
    if bytes >= 1024 * 1024 * 1024 {
        format!("{:.1} GB", b / GB)
    } else if bytes >= 1024 * 1024 {
        format!("{:.1} MB", b / MB)
    } else if bytes >= 1024 {
        format!("{:.1} KB", b / KB)
    } else {
        format!("{bytes} B")
    }
}

/// A file: its identity (device and inode), its bytes on disk and its number of links.
type DiskFile = ((u64, u64), u64, u64);

/// The files under `path` (`path` itself when a file), without following symlinks: one row per link found.
fn files_under(path: &Path, out: &mut Vec<DiskFile>) {
    use std::os::unix::fs::MetadataExt;
    let Ok(meta) = std::fs::symlink_metadata(path) else { return };
    if meta.is_file() {
        out.push(((meta.dev(), meta.ino()), meta.blocks() * 512, meta.nlink()));
    } else if meta.is_dir() {
        for entry in std::fs::read_dir(path).into_iter().flatten().flatten() {
            files_under(&entry.path(), out);
        }
    }
}

/// Each file of `links` once, with its bytes on disk and whether `links` holds all of its links (so that removing
/// them frees the file).
fn on_disk(links: &[DiskFile]) -> rustc_hash::FxHashMap<(u64, u64), (u64, bool)> {
    let mut found: rustc_hash::FxHashMap<(u64, u64), (u64, u64, u64)> = Default::default();
    for &(id, bytes, nlink) in links {
        found.entry(id).or_insert((bytes, nlink, 0)).2 += 1;
    }
    found.into_iter().map(|(id, (bytes, nlink, seen))| (id, (bytes, seen >= nlink))).collect()
}

/// The bytes on disk that removing everything under `paths` frees: those of the files all of whose links are there.
fn freed_by(paths: &[PathBuf]) -> u64 {
    let mut links = Vec::new();
    for p in paths { files_under(p, &mut links); }
    on_disk(&links).values().filter(|(_, all)| *all).map(|(bytes, _)| bytes).sum()
}

/// `leap cache status`: the cache's bytes on disk, each file counted once however many hard links it has, and for each
/// entry the bytes removing it alone frees; files linked from several entries, or from outside the cache, are summed
/// on a line of their own.
fn cache_status(root: &Path) -> i32 {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    if !root.is_dir() {
        let _ = writeln!(out, "{} (empty)", root.display());
        return 0;
    }
    let mut entries: Vec<(String, u64)> = Vec::new();
    let mut all = Vec::new();
    let mut toolchains = false;
    if let Ok(rd) = std::fs::read_dir(root) {
        for entry in rd.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name == "toolchains" {
                toolchains = true;
                continue;
            }
            let mut links = Vec::new();
            files_under(&entry.path(), &mut links);
            entries.push((name, on_disk(&links).values().filter(|(_, own)| *own).map(|(bytes, _)| bytes).sum()));
            all.extend(links);
        }
    }
    let total: u64 = on_disk(&all).values().map(|(bytes, _)| bytes).sum();
    let shared = total - entries.iter().map(|(_, bytes)| bytes).sum::<u64>();
    entries.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    if writeln!(out, "{} ({} on disk)", root.display(), format_bytes(total)).is_err() {
        return 0;
    }
    for (name, bytes) in entries {
        if writeln!(out, "  {:>9}  {name}", format_bytes(bytes)).is_err() {
            return 0;
        }
    }
    if shared > 0 {
        let _ = writeln!(out, "  {:>9}  hard-linked from several entries or from projects", format_bytes(shared));
    }
    if toolchains {
        let _ = writeln!(out, "  (toolchains preserved by `leap cache clean`)");
    }
    0
}

/// Remove all regenerable cache entries inside `root`, preserving `toolchains/`. Returns bytes freed.
fn clean_cache_dir(root: &Path) -> Result<u64, String> {
    if !root.is_dir() {
        return Ok(0);
    }
    let mut removed = Vec::new();
    let rd = std::fs::read_dir(root).map_err(|e| format!("{}: {e}", root.display()))?;
    for entry in rd {
        let entry = entry.map_err(|e| format!("{}: {e}", root.display()))?;
        if entry.file_name() != "toolchains" {
            removed.push(entry.path());
        }
    }
    let freed = freed_by(&removed);
    for path in removed {
        let meta = std::fs::symlink_metadata(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if meta.file_type().is_dir() {
            std::fs::remove_dir_all(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        } else {
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    Ok(freed)
}

fn cache_clean(root: &Path) -> i32 {
    match clean_cache_dir(root) {
        Ok(0) => {
            println!("{} is already clean.", root.display());
            0
        }
        Ok(freed) => {
            println!("Cleared {} from {} (kept toolchains).", format_bytes(freed), root.display());
            0
        }
        Err(e) => fail(&e),
    }
}

/// Clean `.` components and anchor a relative path without resolving symlinks.
fn clean_lexical_path(path: &Path) -> PathBuf {
    let abs = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let mut out = PathBuf::new();
    for comp in abs.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

/// The Lake workspace in the directory `workspace`, which must have a lakefile and a supported toolchain.
fn workspace_at(workspace: &Path) -> Workspace {
    let workspace = clean_lexical_path(workspace);
    let workspace = std::fs::canonicalize(&workspace).unwrap_or(workspace);
    validate_workspace_dir(&workspace);
    if !has_lakefile(&workspace) {
        fail(&format!("no `lakefile.lean` or `lakefile.toml` in {}", workspace.display()));
    }
    check_lean_toolchain(&workspace);
    Workspace::new(workspace)
}

/// A package's test or lint driver as LakeOptions' `driver` resolves it: `kind` is `script`, `exe` or `lib` (the
/// driver `name` of `package`, built as the target spec `target`, with its configured arguments `args`), `error` for a
/// driver Lake cannot resolve, or `none` when none is configured, `message` Lake's error for both; `builtin_lint` is
/// whether the package enables builtin linting.
#[derive(serde::Deserialize)]
#[serde(rename_all = "camelCase")]
struct Driver {
    kind: String,
    #[serde(default)]
    package: String,
    #[serde(default)]
    name: String,
    #[serde(default)]
    target: String,
    #[serde(default)]
    args: Vec<String>,
    #[serde(default)]
    message: String,
    builtin_lint: bool,
}

/// `lake exe NAME REST…`: build the executable target NAME and run it with the arguments `rest`, in the workspace's
/// augmented environment.
fn run_exe(ws: &Workspace, name: &str, rest: &[String], cfg: BuildCfg) -> i32 {
    let (mut plan, exe) = if let Some(mut cached) = ws.try_cached_plan(&[], cfg)
        && let Some(exe) = find_cached_exe_target(&cached, name).cloned()
    {
        restrict_plan_to_module(&mut cached, &exe.root, true);
        (cached, exe)
    } else {
        let plan = ws.plan(&[name.to_string()], cfg);
        let Some(exe) = plan.targets[0].exe.clone() else { fail(&format!("`{name}` is not an executable")) };
        (plan, exe)
    };
    if ws.build(&mut plan, std::slice::from_ref(&exe.root), cfg, true) { return 1; }
    ws.launcher(&exe);
    // As `lake exe` runs it: in the workspace's augmented environment.
    crate::launch::run_program_with_env(&ws.exe_path(&exe), rest, &plan.env)
}

pub(crate) fn fail(message: &str) -> ! {
    clear_any_transient();
    eprintln!("error: {message}");
    exit_clean(1)
}

fn fail_usage(message: &str) -> ! {
    clear_any_transient();
    eprintln!("error: {message}");
    exit_clean(2)
}

fn format_resolver_output(output: &[u8]) -> String {
    let text = String::from_utf8_lossy(output);
    let mut lines = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("uncaught exception: ") {
            lines.push(format!("error: {rest}"));
        } else {
            lines.push(line.to_owned());
        }
    }
    let mut out = lines.join("\n");
    if !out.is_empty() && text.ends_with('\n') {
        out.push('\n');
    }
    out
}

fn resolve_lean_file(file: &str, workspace: &Path, workspace_explicit: bool) -> PathBuf {
    let p = Path::new(file);
    if p.is_absolute() {
        return p.to_path_buf();
    }
    if workspace_explicit {
        let in_ws = workspace.join(p);
        if in_ws.is_file() {
            return in_ws;
        }
    }
    let in_cwd = std::env::current_dir().expect("the current directory").join(p);
    if in_cwd.is_file() {
        return in_cwd;
    }
    workspace.join(p)
}

fn is_valid_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

fn cli_standalone_module_name(file: &Path, existing: &[crate::build::plan::Module]) -> String {
    let taken = |name: &str| existing.iter().any(|m| m.name == name);
    if let Some(stem) = file.file_stem().and_then(|s| s.to_str())
        && is_valid_simple_ident(stem)
        && !taken(stem)
    {
        return stem.to_owned();
    }
    let mut candidate = String::from("Leap.Standalone");
    let mut i = 1usize;
    while taken(&candidate) {
        candidate = format!("Leap.Standalone{i}");
        i += 1;
    }
    candidate
}

/// Sentinel target spec for `LakeOptions meta` to load root workspace metadata (`rootLeanOptions`,
/// `rootLeanArgs`, `rootServerOptions`, `moreGlobalServerArgs`) without scanning default targets.
const NO_TARGETS_SPEC: &str = "--no-targets";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LeanInvocationMode {
    /// `leap lean` / `lake lean`: match stock `lake lean` (Lake `--setup` options + CLI `-D`).
    LakeSetup,
    /// `leap env lean` / `lake env lean` / `lean` shim: match stock raw `lean` (no Lake `--setup`,
    /// raw Lean defaults + CLI `-D` only; imports still resolve against workspace dependencies).
    RawLean,
}

fn apply_lean_invocation(module: &mut crate::build::plan::Module, mode: LeanInvocationMode, defines: &[(String, String)]) {
    match mode {
        LeanInvocationMode::LakeSetup => crate::build::plan::apply_cli_defines(module, defines),
        LeanInvocationMode::RawLean => crate::build::plan::apply_raw_lean(module, defines),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_standalone_file(
    base: &Path,
    file_abs: &Path,
    display_root: &Path,
    raw_target_file: Option<&str>,
    is_module: bool,
    imports: &[crate::build::plan::Import],
    cfg: BuildCfg,
    defines: &[(String, String)],
    mode: LeanInvocationMode,
    root_lean_options: Option<&serde_json::value::RawValue>,
    root_lean_args: &[String],
) -> i32 {
    let temp = TempDir::new("leap-lean");
    let module_name = cli_standalone_module_name(file_abs, &[]);
    let settings = root_lean_options
        .map(ToOwned::to_owned)
        .unwrap_or_else(|| serde_json::value::RawValue::from_string("[]".to_owned()).expect("empty settings"));
    let mut module = crate::build::plan::Module {
        name: module_name.clone(),
        file: file_abs.to_path_buf(),
        package: None,
        module: is_module,
        imports: imports.to_vec(),
        settings,
        precompile: false,
        warnings: Vec::new(),
        olean: None,
        lean_args: root_lean_args.to_vec(),
        weak_lean_args: Vec::new(),
        server_options: None,
        skip_stock_olean: false,
        cli_defines: Vec::new(),
        raw_lean: false,
        by_src_owner: false,
    };
    apply_lean_invocation(&mut module, mode, defines);
    let plan = Plan {
        root: None,
        targets: Vec::new(),
        modules: vec![module],
        env: Vec::new(),
        natives: Vec::new(),
        custom_targets: Vec::new(),
        elab_only_targets: vec![module_name.clone()],
        leap_only: cfg.no_olean,
        olean_only: cfg.olean_only,
        native_files: None,
        root_lean_options: None,
        root_lean_args: Vec::new(),
        more_global_server_args: Vec::new(),
        root_server_options: None,
        source_hash: None,
    };
    let plan_path = temp.path().join("plan.json");
    let json = serde_json::to_string(&plan).expect("serialize standalone plan");
    std::fs::write(&plan_path, json).unwrap_or_else(|e| fail(&format!("{}: {e}", plan_path.display())));
    let out = temp.path().join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    own_build(&mut build);
    build
        .arg("build")
        .arg("--plan")
        .arg(&plan_path)
        .arg(base)
        .arg(&out)
        .arg(&module_name)
        .env("LEAP_BUILD_LANES", cfg.jobs.unwrap_or(1).to_string());
    let requested = std::slice::from_ref(&module_name);
    let scope = ReportScope::new(&plan, requested, raw_target_file);
    let files = plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
    let stream_warnings: rustc_hash::FxHashMap<String, Vec<String>> = plan
        .modules
        .iter()
        .filter(|m| !m.warnings.is_empty())
        .map(|m| (m.name.clone(), m.warnings.clone()))
        .collect();
    let failed = run_build_streaming(
        build.current_dir(display_root).stdin(Stdio::null()),
        &out,
        &temp.path().join("build.log"),
        display_root,
        &files,
        &stream_warnings,
        0,
        1,
        cfg,
        false,
        &scope,
    );
    if failed.is_empty() { 0 } else { 1 }
}

/// Write `.lake/leap/dependencies.txt` only when the kept external-dependency list changes: whether it wrote it.
/// Leaves a missing file absent when `dependencies` is empty so `LakeOptions`' `keep.pathExists`
/// observation stays valid in the plan cache on fresh workspaces with no external dependencies.
fn write_kept_dependencies(path: &Path, dependencies: &[&crate::build::plan::Module]) -> Option<Vec<u8>> {
    let names: std::collections::BTreeSet<&str> = dependencies.iter().map(|m| m.name.as_str()).collect();
    let lines: String = names.iter().map(|n| format!("{n}\n")).collect();
    if lines.is_empty() && !path.exists() {
        return None;
    }
    if std::fs::read_to_string(path).is_ok_and(|text| text == lines) {
        return None;
    }
    let bytes = lines.into_bytes();
    let staging = path.with_extension(format!("tmp-{}", unique_suffix()));
    std::fs::write(&staging, &bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", staging.display())));
    std::fs::rename(&staging, path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    Some(bytes)
}

/// Match an executable target named `name` (handling Lean guillemet-escaped target names like `«cli-test»`).
fn find_cached_exe_target<'a>(plan: &'a Plan, name: &str) -> Option<&'a crate::build::plan::Exe> {
    plan.targets.iter().find_map(|t| {
        let exe = t.exe.as_ref()?;
        let unescaped = t.target.trim_start_matches('«').trim_end_matches('»');
        (t.target == name || unescaped == name).then_some(exe)
    })
}

/// Restrict `plan` to a single module (`target_name`) and its transitive import closure, also keeping all
/// external dependency modules when `keep_external_deps` is true (preserving the workspace's shared
/// dependency set). Drops unrelated custom targets, executables, native libraries, stale `native_files` and the
/// requested module facets.
fn restrict_plan_to_module(plan: &mut Plan, target_name: &str, keep_external_deps: bool) {
    let by_name: rustc_hash::FxHashMap<&str, usize> = plan
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    let Some(&root_idx) = by_name.get(target_name) else { return };
    let mut keep: Vec<bool> = plan
        .modules
        .iter()
        .map(|m| keep_external_deps && m.package != plan.root)
        .collect();
    let mut stack = vec![root_idx];
    while let Some(i) = stack.pop() {
        if keep[i] {
            continue;
        }
        keep[i] = true;
        for imp in &plan.modules[i].imports {
            if let Some(&j) = by_name.get(imp.module.as_str())
                && !keep[j]
            {
                stack.push(j);
            }
        }
    }
    let mut keep_iter = keep.into_iter();
    plan.modules.retain(|_| keep_iter.next().unwrap_or(false));
    plan.source_hash = None;
    let kept_names: rustc_hash::FxHashSet<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
    for n in &mut plan.natives {
        n.modules.retain(|m| kept_names.contains(m.as_str()));
    }
    plan.natives.retain(|n| !n.modules.is_empty());
    plan.custom_targets.clear();
    plan.elab_only_targets.clear();
    plan.native_files = None;
    plan.targets = vec![crate::build::plan::Target {
        target: target_name.to_owned(),
        modules: vec![target_name.to_owned()],
        exe: None,
    }];
}

fn run_leap_lean(
    workspace: &Path,
    workspace_explicit: bool,
    file: &str,
    mut cfg: BuildCfg,
    defines: &[(String, String)],
    mode: LeanInvocationMode,
) -> i32 {
    let mut raw_max_errors: usize = 100;
    if mode == LeanInvocationMode::RawLean {
        let mut include_end_pos = false;
        for (k, v) in defines {
            match k.as_str() {
                "printMessageEndPos" => match v.as_str() {
                    "true" => include_end_pos = true,
                    "false" => include_end_pos = false,
                    _ => {
                        eprintln!(
                            "error: invalid -D parameter, invalid configuration option '{v}' value, it must be true/false"
                        );
                        return 1;
                    }
                },
                "maxErrors" => {
                    if v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()) {
                        eprintln!(
                            "error: invalid -D parameter, invalid configuration option '{v}' value, it must be a natural number"
                        );
                        return 1;
                    }
                    raw_max_errors = v.parse::<usize>().unwrap_or(usize::MAX);
                }
                _ => {}
            }
        }
        cfg.replay_deps = false;
        cfg.use_ansi = false;
        cfg.output = OutputMode::RawLean { include_end_pos };
    }
    let raw_target_file = (mode == LeanInvocationMode::RawLean).then_some(file);
    let resolved = resolve_lean_file(file, workspace, workspace_explicit);
    if !resolved.is_file() {
        fail(&format!("{file}: No such file or directory"));
    }
    let file_lex = clean_lexical_path(&resolved);
    let file_canon = std::fs::canonicalize(&resolved).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
    let ws_lex = clean_lexical_path(workspace);
    let ws_abs = std::fs::canonicalize(workspace).unwrap_or_else(|e| fail(&format!("{}: {e}", workspace.display())));
    // Rebase under the resolved workspace root while preserving individual file/subdirectory symlinks.
    let file_in_ws = file_lex
        .strip_prefix(&ws_lex)
        .map(|rel| ws_abs.join(rel))
        .unwrap_or_else(|_| file_lex.clone());
    let is_ad_hoc = mode == LeanInvocationMode::RawLean || !defines.is_empty();
    let update_set = !is_ad_hoc;

    // Raw Lean diagnoses the header before workspace resolution. Lake scans it as part of
    // resolution, including for scratch files that do not belong to a library.
    let raw_header = if mode == LeanInvocationMode::RawLean {
        let bytes = std::fs::read(&file_in_ws).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
        let decoded = crate::build::driver::decode_lossy_utf8(&bytes);
        let stripped = match crate::parse::module::strip_hash_lang(&decoded) {
            Ok(s) => s,
            Err(msg) => {
                eprintln!("{msg}");
                return 1;
            }
        };
        let source = crate::lsp::file_map::crlf_to_lf(stripped);
        let parsed = crate::parse::module::parse_raw_header_or_builtin(&source, |src_text| {
            let base = try_toolchain_set().ok()?;
            if !crate::build::deps::DependencySet::is_complete(&base) {
                return None;
            }
            let set = crate::build::deps::DependencySet::load(&base);
            let temp = TempDir::new("leap-raw-header");
            let snap = temp.path().join("snap");
            let _lease = crate::build::driver::deps_snapshot(&set, &snap, &base)
                .unwrap_or_else(|e| fail(&format!("prepare dependency snapshot: {e}")));
            let mut m = crate::load_with_artifacts(snap.to_str()?, &set.dir.join("artifacts"));
            let pexport = crate::parse::state::Export::load(
                set.dir.join(crate::build::deps::BUILTIN_PARSER).to_str()?,
                &mut m.st.names,
            );
            let mut tables = crate::parse::parsers::PlainStore {
                st: &mut m.st,
                env: &m.env,
                ns: &crate::parse::parsers::TopScope,
            };
            let mut src_env = crate::parse::parsers::Src::new(&mut tables, None);
            let ps = crate::parse::parsers::Parsers::new(&mut src_env, &pexport);
            let mut preds = crate::parse::eval::Preds::new(Default::default());
            let mut rt = crate::parse::eval::Rt::new(&mut src_env, &ps.k, src_text.into(), &mut preds);
            Some(crate::parse::module::parse_raw_header_with_parsers(src_text, &ps, &mut rt))
        });
        match parsed {
            Ok(parsed) => Some(parsed),
            Err(errors) => {
                let include_end_pos = matches!(cfg.output, OutputMode::RawLean { include_end_pos: true });
                let fmap = crate::parse::module::LeanFileMap::new(&source);
                let mut num_errors = 0usize;
                for (pos, end_pos, msg) in errors {
                    num_errors += 1;
                    let max_reached = raw_max_errors != 0 && num_errors > raw_max_errors;
                    let (line, col) = fmap.to_position(pos);
                    let end = match (include_end_pos, end_pos) {
                        (true, Some(ep)) => {
                            let (el, ec) = fmap.to_position(ep);
                            format!("-{el}:{ec}")
                        }
                        _ => String::new(),
                    };
                    if max_reached {
                        println!(
                            "{file}:{line}:{col}{end}: error: maximum number of errors ({raw_max_errors}; from option `maxErrors`) reached, exiting"
                        );
                        break;
                    }
                    println!("{file}:{line}:{col}{end}: error: {msg}");
                }
                return 1;
            }
        }
    } else {
        None
    };
    let standalone_header = |path: &Path| {
        if raw_header.is_some() { return raw_header; }
        let source = std::fs::read_to_string(path).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
        crate::build::plan::lake_imports(&source).map_err(|(pos, msg)| {
            let (line, col) = crate::build::plan::line_col(&source, pos);
            eprintln!("error: {file}:{line}:{col}: {msg}");
        }).ok()
    };

    if has_lakefile(&ws_abs) {
        check_lean_toolchain(&ws_abs);
        let ws = Workspace::new(ws_abs.clone());
        let mut announced_resolving = false;
        let mut cached_default_plan: Option<Plan> = None;
        if file_in_ws.starts_with(&ws_abs) || file_canon.starts_with(&ws_abs) {
            // Resolve by the workspace-rebased lexical path so `LakeOptions` resolves default/non-default libraries,
            // nontrivial `srcDir`, and individual symlinked `.lean` files to their own lexical module.
            let file_spec = file_in_ws.display().to_string();
            // 1. Exact `[file_spec]` cached plan (already resolved via `Workspace.findModuleBySrc?` with zero custom targets).
            if let Some(mut plan) = ws.try_cached_plan(std::slice::from_ref(&file_spec), cfg) {
                let modules = plan_modules(&plan);
                let stripped_weak = if mode == LeanInvocationMode::LakeSetup {
                    modules.iter().fold(false, |acc, m| plan.strip_target_weak_lean_args(m) || acc)
                } else {
                    false
                };
                for m in &mut plan.modules {
                    if modules.iter().any(|name| name == &m.name) {
                        apply_lean_invocation(m, mode, defines);
                    }
                }
                plan.source_hash = None;
                log_progress(cfg, "Using cached workspace plan.");
                return if ws.build_with_target_file(&mut plan, &modules, cfg, update_set && !stripped_weak, raw_target_file) { 1 } else { 0 };
            }
            // 2. Cached default (`&[]`) or cross-target plan: ONLY match when `m.file == file_in_ws` (exact lexical
            //    path, never canonical) AND `m.by_src_owner` (so an executable or shadowed library sharing the same
            //    file with different options never hijacks `Workspace.findModuleBySrc?`). `restrict_plan_to_module`
            //    strips unrelated custom targets, executables, and native libraries before building.
            let mut matched_plan: Option<Plan> = None;
            if let Some(plan) = ws.try_cached_plan(&[], cfg) {
                if plan.modules.iter().any(|m| m.file == file_in_ws && m.by_src_owner) {
                    matched_plan = Some(plan);
                } else {
                    cached_default_plan = Some(plan);
                }
            }
            if matched_plan.is_none() {
                matched_plan = ws.try_cached_plan_for_file(&file_in_ws, cfg, &[&[], std::slice::from_ref(&file_spec)]);
            }
            if let Some(mut plan) = matched_plan
                && let Some((target_name, target_is_root)) = plan
                    .modules
                    .iter()
                    .find(|m| m.file == file_in_ws && m.by_src_owner)
                    .map(|m| (m.name.clone(), m.package == plan.root))
            {
                let stripped_weak = if mode == LeanInvocationMode::LakeSetup {
                    plan.strip_target_weak_lean_args(&target_name)
                } else {
                    false
                };
                let keep_external_deps = (!is_ad_hoc && !stripped_weak) || target_is_root;
                restrict_plan_to_module(&mut plan, &target_name, keep_external_deps);
                if let Some(target_mod) = plan.modules.iter_mut().find(|m| m.name == target_name) {
                    apply_lean_invocation(target_mod, mode, defines);
                }
                plan.source_hash = None;
                log_progress(cfg, "Using cached workspace plan.");
                return if ws.build_with_target_file(&mut plan, std::slice::from_ref(&target_name), cfg, update_set && !stripped_weak, raw_target_file) { 1 } else { 0 };
            }
            match ws.try_plan_inner(std::slice::from_ref(&file_spec), cfg, &mut announced_resolving) {
                Ok(mut plan) => {
                    let modules = plan_modules(&plan);
                    let stripped_weak = if mode == LeanInvocationMode::LakeSetup {
                        modules.iter().fold(false, |acc, m| plan.strip_target_weak_lean_args(m) || acc)
                    } else {
                        false
                    };
                    for m in &mut plan.modules {
                        if modules.iter().any(|name| name == &m.name) {
                            apply_lean_invocation(m, mode, defines);
                        }
                    }
                    plan.source_hash = None;
                    return if ws.build_with_target_file(&mut plan, &modules, cfg, update_set && !stripped_weak, raw_target_file) { 1 } else { 0 };
                }
                Err(PlanError::UnknownTarget) => {
                    // Standalone scratch file (or file outside declared library roots): build against workspace imports below.
                }
                Err(PlanError::Failed(output)) => {
                    let formatted = format_resolver_output(&output);
                    let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                    return 1;
                }
            }
        }
        let Some((is_module, imports)) = standalone_header(&file_in_ws) else { return 1; };
        let ws_imports: Vec<String> = {
            let base_set = load_manifest(&ws.base);
            let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
            imports.iter().map(|i| i.module.clone()).filter(|m| !base_names.contains(m.as_str())).collect()
        };
        if ws_imports.is_empty() {
            if mode == LeanInvocationMode::RawLean {
                return build_standalone_file(&ws.base, &file_in_ws, &ws.dir, raw_target_file, is_module, &imports, cfg, defines, mode, None, &[]);
            }
            // Match stock `Lake/Build/Module.lean:1736-1738` (`prepareLeanCommand` for files outside declared libs):
            // pass `ws.leanOptions` (`root.leanOptions`) and `ws.leanArgs` (`root.moreLeanArgs`), excluding
            // `weakLeanArgs` and server-only options.
            let root_plan = cached_default_plan
                .or_else(|| ws.try_cached_plan(&[], cfg))
                .unwrap_or_else(|| ws.plan_with_state(&[String::from(NO_TARGETS_SPEC)], cfg, &mut announced_resolving));
            return build_standalone_file(
                &ws.base,
                &file_in_ws,
                &ws.dir,
                raw_target_file,
                is_module,
                &imports,
                cfg,
                defines,
                mode,
                root_plan.root_lean_options.as_deref(),
                &root_plan.root_lean_args,
            );
        }
        let mut plan = ws.plan_with_state(&ws_imports, cfg, &mut announced_resolving);
        let synth_name = cli_standalone_module_name(&file_in_ws, &plan.modules);
        let settings = plan
            .root_lean_options
            .clone()
            .unwrap_or_else(|| serde_json::value::RawValue::from_string("[]".to_owned()).expect("empty settings"));
        let lean_args = plan.root_lean_args.clone();
        let mut synth_mod = crate::build::plan::Module {
            name: synth_name.clone(),
            file: file_in_ws,
            package: plan.root.clone(),
            module: is_module,
            imports,
            settings,
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args,
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        apply_lean_invocation(&mut synth_mod, mode, defines);
        plan.modules.push(synth_mod);
        plan.source_hash = None;
        return if ws.build_with_target_file(&mut plan, &[synth_name], cfg, false, raw_target_file) { 1 } else { 0 };
    }

    // Outside a Lake workspace: check standalone file directly over the base toolchain set.
    crate::elab::lean_meta::prepare_script_cache().unwrap_or_else(|e| fail(&e));
    let Some((is_module, imports)) = standalone_header(&file_lex) else { return 1; };
    let base = toolchain_set();
    use_toolchain(&base);
    let base_set = load_manifest(&base);
    let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
    if let Some(missing) = imports.iter().find(|i| !base_names.contains(i.module.as_str())) {
        fail(&format!(
            "cannot find imported module `{}` (no lakefile in {})",
            missing.module,
            workspace.display()
        ));
    }
    build_standalone_file(&base, &file_lex, &ws_lex, raw_target_file, is_module, &imports, cfg, defines, mode, None, &[])
}

enum PlanError {
    UnknownTarget,
    Failed(Vec<u8>),
}

/// The module whose source file is `file`, relative to the workspace.
fn module_of(file: &Path) -> String {
    let parts: Vec<String> = file.with_extension("").components().filter_map(|c| match c {
        std::path::Component::Normal(p) => Some(p.to_string_lossy().into_owned()),
        _ => None,
    }).collect();
    parts.join(".")
}

/// The targets' modules, each once, in the plan's order of targets.
fn plan_modules(plan: &Plan) -> Vec<String> {
    let mut seen = rustc_hash::FxHashSet::default();
    plan.targets.iter().flat_map(|t| &t.modules).filter(|m| seen.insert(m.as_str())).cloned().collect()
}

static CLI_TEMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn unique_suffix() -> String {
    format!("{}-{}", std::process::id(), CLI_TEMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
}

/// The paths of the live [`TempPath`]s, which [`exit_clean`] removes too.
static TEMP_PATHS: std::sync::Mutex<Vec<PathBuf>> = std::sync::Mutex::new(Vec::new());

/// Remove a per-invocation temporary file or directory when dropped unless disarmed, or when the process ends by
/// [`exit_clean`].
pub(crate) struct TempPath(Option<PathBuf>);

impl TempPath {
    pub(crate) fn new(path: PathBuf) -> Self {
        TEMP_PATHS.lock().unwrap_or_else(|e| e.into_inner()).push(path.clone());
        Self(Some(path))
    }
    pub(crate) fn path(&self) -> &Path { self.0.as_deref().expect("active TempPath") }
    fn disarm(&mut self) {
        if let Some(p) = self.0.take() { TEMP_PATHS.lock().unwrap_or_else(|e| e.into_inner()).retain(|q| q != &p); }
    }
}

impl Drop for TempPath {
    fn drop(&mut self) {
        if let Some(p) = self.0.take() {
            TEMP_PATHS.lock().unwrap_or_else(|e| e.into_inner()).retain(|q| q != &p);
            remove_temp_path(&p);
        }
    }
}

/// A temporary file or directory removed.
fn remove_temp_path(p: &Path) {
    if p.is_dir() {
        let _ = std::fs::remove_dir_all(p);
    } else {
        let _ = std::fs::remove_file(p);
    }
}

/// Publish the cached diagnostic plan through a private sibling. Keep the guard armed:
/// if another writer publishes the same inode first, rename succeeds but leaves both links.
fn publish_cached_plan(cached: &Path, path: &Path) -> std::io::Result<()> {
    let staging = TempPath::new(path.with_extension(format!("tmp-{}", unique_suffix())));
    if std::fs::hard_link(cached, staging.path()).is_err() {
        std::fs::copy(cached, staging.path())?;
    }
    std::fs::rename(staging.path(), path)
}

/// Publish a file only after its writer has finished, including a copy across filesystems.
fn publish_file(path: &Path, write: impl FnOnce(&Path) -> std::io::Result<()>) -> std::io::Result<()> {
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let tmp = path.with_file_name(format!("{name}.tmp-{}", unique_suffix()));
    let result = write(&tmp).and_then(|()| std::fs::rename(&tmp, path));
    if result.is_err() { let _ = std::fs::remove_file(&tmp); }
    result
}

pub(crate) fn copy_atomic(from: &Path, to: &Path) -> std::io::Result<()> {
    publish_file(to, |tmp| std::fs::copy(from, tmp).map(|_| ()))
}

pub(crate) fn write_atomic(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    publish_file(path, |tmp| std::fs::write(tmp, bytes))
}

/// A required CLI output. Report its destination and run the command's cleanup on failure.
pub(crate) fn write_output(path: &Path, bytes: impl AsRef<[u8]>) {
    write_atomic(path, bytes.as_ref()).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
}

/// Advisory file lock (`LOCK_SH` or `LOCK_EX`), retrying on `EINTR`.
fn lock_file(path: &Path, exclusive: bool) -> std::io::Result<std::fs::File> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let file = std::fs::File::options().read(true).write(true).create(true).truncate(false).open(path)?;
    loop {
        match if exclusive { file.lock() } else { file.lock_shared() } {
            Ok(()) => return Ok(file),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
}

/// Atomically publish directory `src` into `dest` while preserving the previous `dest` on any failure:
/// never deletes `dest` if retiring it fails, and restores the retired `dest` if renaming `src` into `dest` fails.
fn publish_dir_preserving_old(src: &Path, dest: &Path) -> Result<(), String> {
    if !src.exists() {
        return Err(format!("staging build output {} does not exist", src.display()));
    }
    let parent = dest.parent().ok_or_else(|| format!("{}: missing parent directory", dest.display()))?;
    let name = dest.file_name().and_then(|n| n.to_str()).unwrap_or("build");
    let backup = if dest.exists() {
        let old = parent.join(format!("{name}-old-{}", unique_suffix()));
        std::fs::rename(dest, &old)
            .map_err(|e| format!("retire {} -> {}: {e}", dest.display(), old.display()))?;
        Some(old)
    } else {
        None
    };
    if let Err(err) = std::fs::rename(src, dest) {
        let mut msg = format!("publish {} -> {}: {err}", src.display(), dest.display());
        if let Some(ref old) = backup {
            if let Err(rb_err) = std::fs::rename(old, dest) {
                msg.push_str(&format!(" (rollback {} -> {} failed: {rb_err})", old.display(), dest.display()));
            }
        }
        return Err(msg);
    }
    if let Some(old) = backup {
        remove_dir_all_parallel(&old);
    }
    Ok(())
}

/// Advisory lock guarding a per-invocation `.lake/leap/build-<pid>-<seq>` output directory while it is active.
/// Declared before `TempPath` guards so it drops last, after `run_out` has been published or removed.
struct BuildRunLock {
    run_dir: PathBuf,
    lock_path: PathBuf,
    _lock: crate::build::cache::ExclusiveLock,
}

impl BuildRunLock {
    fn acquire(run_dir: &Path) -> Option<Self> {
        let parent = run_dir.parent()?;
        std::fs::create_dir_all(parent).ok()?;
        let lock_path = run_dir.with_extension("lock");
        let _lock = crate::build::cache::lock_exclusive_path(&lock_path, true).ok()?;
        Some(Self { run_dir: run_dir.to_path_buf(), lock_path, _lock })
    }
}

impl Drop for BuildRunLock {
    fn drop(&mut self) {
        if std::process::id() != self._lock.owner() {
            return;
        }
        if !self.run_dir.exists()
            && matches!(crate::build::cache::same_inode(self._lock.file(), &self.lock_path), Ok(true))
        {
            let _ = std::fs::remove_file(&self.lock_path);
        }
    }
}

/// Parse `<pid>` from a per-invocation build directory stem `build-<pid>-<seq>`.
fn parse_build_run_pid(stem: &str) -> Option<u32> {
    let rest = stem.strip_prefix("build-")?;
    let (pid_s, seq_s) = rest.split_once('-')?;
    if pid_s.is_empty()
        || !pid_s.bytes().all(|b| b.is_ascii_digit())
        || seq_s.is_empty()
        || !seq_s.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    pid_s.parse::<u32>().ok().filter(|&p| p > 0)
}

fn remove_plain_file(path: &Path) {
    if std::fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_file()) {
        let _ = std::fs::remove_file(path);
    }
}

/// Sweep abandoned per-invocation `.lake/leap/build-<pid>-<seq>` directories (and their sibling
/// `.log`/`.targets`/`.lock` files) left by killed or crashed builds, while preserving active builds,
/// live open-handle processes, symlinks, and the published `.lake/leap/build` directory.
/// New builds are protected by advisory `.lock` files; the dead-PID fallback for lock-less leftovers
/// from older binaries assumes a single PID namespace.
fn sweep_abandoned_build_dirs_in(state: &Path) {
    if !state.is_dir() {
        return;
    }
    let Ok(entries) = std::fs::read_dir(state) else { return };
    let mut dirs: Vec<(PathBuf, String)> = Vec::new();
    let mut files: Vec<(PathBuf, String)> = Vec::new();
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else { continue };
        let name = entry.file_name().to_string_lossy().into_owned();
        if !name.starts_with("build-") || name.starts_with("build-old-") {
            continue;
        }
        if ft.is_dir() && parse_build_run_pid(&name).is_some() {
            dirs.push((entry.path(), name));
        } else if ft.is_file() {
            files.push((entry.path(), name));
        }
    }
    if dirs.is_empty() && files.is_empty() {
        return;
    }
    let Ok(_sweep_lock) = crate::build::cache::lock_exclusive_path(&state.join(".build-sweep.lock"), true) else {
        return;
    };
    for (dir, name) in dirs {
        let lock_path = state.join(format!("{name}.lock"));
        let has_lock = std::fs::symlink_metadata(&lock_path).is_ok_and(|m| m.file_type().is_file());
        if has_lock {
            let Ok(Some(lock)) = crate::build::cache::try_lock_existing_exclusive(&lock_path) else { continue };
            if matches!(crate::build::cache::process_holds(&dir), Ok(false)) {
                remove_dir_all_parallel(&dir);
                remove_plain_file(&state.join(format!("{name}.log")));
                remove_plain_file(&state.join(format!("{name}.targets")));
                if matches!(crate::build::cache::same_inode(lock.file(), &lock_path), Ok(true)) {
                    let _ = std::fs::remove_file(&lock_path);
                }
            }
        } else if let Some(pid) = parse_build_run_pid(&name)
            && !crate::build::cache::pid_alive(pid)
            && matches!(crate::build::cache::process_holds(&dir), Ok(false))
        {
            remove_dir_all_parallel(&dir);
            remove_plain_file(&state.join(format!("{name}.log")));
            remove_plain_file(&state.join(format!("{name}.targets")));
        }
    }
    for (path, name) in files {
        if let Some(stem) = name.strip_suffix(".lock")
            && parse_build_run_pid(stem).is_some()
        {
            let dir = state.join(stem);
            if dir.exists() {
                continue;
            }
            if let Ok(Some(lock)) = crate::build::cache::try_lock_existing_exclusive(&path)
                && !dir.exists()
                && matches!(crate::build::cache::same_inode(lock.file(), &path), Ok(true))
            {
                let _ = std::fs::remove_file(&path);
            }
        } else if let Some(stem) = name.strip_suffix(".log").or_else(|| name.strip_suffix(".targets"))
            && let Some(pid) = parse_build_run_pid(stem)
        {
            let dir = state.join(stem);
            let lock_path = state.join(format!("{stem}.lock"));
            if !dir.exists()
                && !lock_path.exists()
                && !crate::build::cache::pid_alive(pid)
                && matches!(crate::build::cache::process_holds(&path), Ok(false))
            {
                let _ = std::fs::remove_file(&path);
            }
        }
    }
}

/// Sweep leftover `build-old-*` directories left if a prior invocation was killed mid-retirement.
/// Caller must hold `.build-publish.lock` exclusively.
fn sweep_abandoned_build_old_dirs_in(state: &Path) {
    let Ok(entries) = std::fs::read_dir(state) else { return };
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else { continue };
        if !ft.is_dir() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        if !name.starts_with("build-old-") {
            continue;
        }
        let path = entry.path();
        if matches!(crate::build::cache::process_holds(&path), Ok(false)) {
            remove_dir_all_parallel(&path);
        }
    }
}

/// Remove a retired build output directory, deleting large flat subdirectories (`artifacts/`,
/// `lanes/checkpoints/`) in parallel without following symlinks at the root, intermediate
/// components, or leaf entries before removing the root.
fn remove_dir_all_parallel(dir: &Path) {
    let is_real_dir = |p: &Path| {
        std::fs::symlink_metadata(p).is_ok_and(|m| m.file_type().is_dir())
    };
    let Ok(meta) = std::fs::symlink_metadata(dir) else { return };
    if !meta.file_type().is_dir() {
        let _ = std::fs::remove_file(dir);
        return;
    }
    let clear_entries = |sub: &Path| {
        if !is_real_dir(sub) {
            return;
        }
        let Ok(rd) = std::fs::read_dir(sub) else { return };
        let entries: Vec<(PathBuf, bool)> = rd
            .flatten()
            .map(|e| (e.path(), e.file_type().is_ok_and(|t| t.is_dir())))
            .collect();
        if entries.len() >= 16 {
            crate::build::par::map(&entries, |(path, is_dir)| {
                if *is_dir {
                    let _ = std::fs::remove_dir_all(path);
                } else {
                    let _ = std::fs::remove_file(path);
                }
            });
        }
    };
    clear_entries(&dir.join("artifacts"));
    let lanes = dir.join("lanes");
    if is_real_dir(&lanes) {
        clear_entries(&lanes.join("checkpoints"));
    }
    let _ = std::fs::remove_dir_all(dir);
}

/// One library's native build outputs as `LakeOptions natives` / inline `LakeOptions meta` writes them.
#[derive(serde::Deserialize, serde::Serialize, Clone, Debug)]
struct BuiltNative {
    package: String,
    library: String,
    objects: Vec<PathBuf>,
    libraries: Vec<PathBuf>,
}

/// One library's read-only freshness check result from `LakeOptions natives-check`.
#[derive(serde::Deserialize, serde::Serialize, Clone, Debug)]
struct CheckedNative {
    package: String,
    library: String,
    #[serde(rename = "upToDate")]
    up_to_date: bool,
    objects: Vec<PathBuf>,
    libraries: Vec<PathBuf>,
}

struct Workspace {
    dir: PathBuf,
    /// The toolchain's installation (elan's directory of it).
    prefix: PathBuf,
    /// The toolchain's base dependency set.
    base: PathBuf,
    /// leap's own files in the workspace.
    state: PathBuf,
    /// Whether the last plan ([`Workspace::plan`]) came from the plan cache: what its resolver run observed, the
    /// dependency packages' checkouts among it, is unchanged.
    cached_plan: std::cell::Cell<bool>,
    /// The plan cache's entry of the last plan, when it has one.
    plan_entry: std::cell::RefCell<Option<(PathBuf, crate::artifact::Hash)>>,
    /// Native build outputs produced inline by the last plan's resolver run, kept in memory so concurrent builds
    /// cannot clobber a shared `natives-built.json`.
    inline_natives: std::cell::RefCell<Option<Vec<BuiltNative>>>,
    inline_stock: std::cell::RefCell<Option<rustc_hash::FxHashMap<String, PathBuf>>>,
    /// In-flight background `plan_cache::store_bytes` thread, joined before refreshing the entry or exiting.
    plan_store: std::cell::RefCell<JoinOnDrop>,
    /// In-flight background region-pack prewarm started alongside the resolver, joined before spawning the build.
    pack_prewarm: std::cell::RefCell<JoinOnDrop>,
    /// Scoped read-only Git query memoization across this command's plan, catalog, and `natives-check` lookups.
    /// Declared after `plan_store` so any background plan store joins before the query scope drops.
    _query_scope: plan_cache::QueryScope,
}

#[derive(Default)]
struct JoinOnDrop(Option<std::thread::JoinHandle<()>>);

impl JoinOnDrop {
    fn join(&mut self) {
        if let Some(h) = self.0.take() {
            let _ = h.join();
        }
    }
}

impl Drop for JoinOnDrop {
    fn drop(&mut self) {
        self.join();
    }
}

impl Workspace {
    fn new(dir: PathBuf) -> Workspace {
        crate::elab::lean_meta::claim_workspace(&dir).unwrap_or_else(|e| fail(&e));
        let prefix = toolchain_prefix();
        let base = toolchain_set();
        use_toolchain(&base);
        let state = dir.join(".lake/leap");
        std::fs::create_dir_all(&state).unwrap_or_else(|e| fail(&format!("{}: {e}", state.display())));
        Workspace {
            dir,
            prefix,
            base,
            state,
            cached_plan: std::cell::Cell::new(false),
            plan_entry: Default::default(),
            inline_natives: Default::default(),
            inline_stock: Default::default(),
            plan_store: Default::default(),
            pack_prewarm: Default::default(),
            _query_scope: plan_cache::QueryScope::enter(),
        }
    }

    fn flush_plan_store(&self) {
        self.plan_store.borrow_mut().join();
    }

    fn join_pack_prewarm(&self) {
        self.pack_prewarm.borrow_mut().join();
    }

    fn start_pack_prewarm(&self) {
        if self.pack_prewarm.borrow().0.is_some() || crate::elab::lean_meta::region_packs_off() {
            return;
        }
        // Only prewarm the 1.4 GiB toolchain region pack on cold runs for multi-package workspaces.
        let has_deps = std::fs::read_to_string(self.dir.join("lake-manifest.json"))
            .ok()
            .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
            .is_some_and(|m| m["packages"].as_array().is_some_and(|ps| !ps.is_empty()));
        if !has_deps {
            return;
        }
        let base_dir = self.base.clone();
        self.pack_prewarm.borrow_mut().0 = Some(std::thread::spawn(move || {
            let set = crate::build::deps::DependencySet::load(&base_dir);
            crate::elab::lean_meta::prewarm_startup_pack_from_set(&set);
        }));
    }

    /// Deterministic path to the resolver program set for this workspace's toolchain, computed
    /// purely from the toolchain key without compiling or materializing `LakeOptions`.
    fn resolver_path(&self) -> PathBuf {
        resolver_path_for(&self.base)
    }

    /// Look up an already-cached plan for `targets` without invoking the resolver or logging progress.
    fn try_cached_plan(&self, targets: &[String], cfg: BuildCfg) -> Option<Plan> {
        if cfg.reconfigure {
            return None;
        }
        let leap = std::env::current_exe().expect("this executable");
        let resolver = self.resolver_path();
        let entry = self.state.join("plans").join(plan_cache::key(&resolver, &leap, &self.dir, &self.prefix, targets));
        let cached = plan_cache::lookup(&entry, &resolver_given(&resolver, &self.base));
        self.cached_plan.set(cached.is_some());
        *self.inline_natives.borrow_mut() = None;
        *self.inline_stock.borrow_mut() = None;
        cached
    }

    /// Look up any valid cached plan in `.lake/leap/plans` for this workspace/toolchain context that already
    /// contains a module with exact lexical path `file` (e.g. reusing a prior `leap build TARGET` plan for
    /// `leap lean FILE` without re-running `LakeOptions`).
    fn try_cached_plan_for_file(&self, file: &Path, cfg: BuildCfg, skip_targets: &[&[String]]) -> Option<Plan> {
        if cfg.reconfigure {
            return None;
        }
        let leap = std::env::current_exe().expect("this executable");
        let resolver = self.resolver_path();
        let ctx = plan_cache::context_key(&resolver, &leap, &self.dir, &self.prefix);
        let skip_owned: Vec<String> = skip_targets
            .iter()
            .map(|t| plan_cache::key(&resolver, &leap, &self.dir, &self.prefix, t))
            .collect();
        let skip_refs: Vec<&str> = skip_owned.iter().map(String::as_str).collect();
        let cached = plan_cache::lookup_for_file(&self.state.join("plans"), &ctx, file, &resolver_given(&resolver, &self.base), &skip_refs);
        self.cached_plan.set(cached.is_some());
        *self.inline_natives.borrow_mut() = None;
        cached
    }

    /// Strip ephemeral temp files (and optionally `.lake/leap/dependencies.txt`) from an [`Observed`] set
    /// and its transient captured values.
    fn strip_observed_paths(obs: &mut lean_rt::prims::io::Observed, paths: &[&Path]) {
        for &p in paths {
            let abs = std::path::absolute(p).unwrap_or_else(|_| p.to_path_buf());
            for q in [p, abs.as_path()] {
                obs.read.remove(q);
                obs.listed.remove(q);
                obs.stat.remove(q);
                obs.lstat.remove(q);
                obs.real.remove(q);
                obs.captured.read.remove(q);
                obs.captured.listed.remove(q);
                obs.captured.stat.remove(q);
                obs.captured.lstat.remove(q);
                obs.captured.real.remove(q);
                obs.captured.changed_paths.remove(q);
            }
        }
    }

    /// Strip `target` and any atomic staging sibling (`<name>.tmp` or `<name>.tmp.<pid>.<nanos>`) in the same
    /// directory from `obs` and its transient captured values (e.g. `frontend-options.json` written by `LakeOptions`).
    fn strip_observed_tmp_siblings(obs: &mut lean_rt::prims::io::Observed, target: &Path) {
        let abs = std::path::absolute(target).unwrap_or_else(|_| target.to_path_buf());
        let Some(name) = abs.file_name().and_then(|n| n.to_str()) else { return };
        let exact_tmp = format!("{name}.tmp");
        let prefix_tmp = format!("{name}.tmp.");
        let parent_raw = target.parent();
        let parent_abs = abs.parent();
        let matches = |p: &Path| {
            if p.components().any(|c| matches!(c, std::path::Component::ParentDir)) {
                return false;
            }
            if p == target || p == abs.as_path() {
                return true;
            }
            let same_parent = p.parent().is_some_and(|pp| parent_raw == Some(pp) || parent_abs == Some(pp));
            same_parent
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n == exact_tmp || n.starts_with(&prefix_tmp))
        };
        obs.read.retain(|p| !matches(p));
        obs.listed.retain(|p| !matches(p));
        obs.stat.retain(|p| !matches(p));
        obs.lstat.retain(|p| !matches(p));
        obs.real.retain(|p| !matches(p));
        obs.captured.read.retain(|p, _| !matches(p));
        obs.captured.listed.retain(|p, _| !matches(p));
        obs.captured.stat.retain(|p, _| !matches(p));
        obs.captured.lstat.retain(|p, _| !matches(p));
        obs.captured.real.retain(|p, _| !matches(p));
        obs.captured.changed_paths.retain(|p| !matches(p));
    }

    /// Strip all paths strictly contained under `prefix` (such as Leap's own `.lake/leap/config` lakefile.olean
    /// cache directory) from an [`Observed`] set and its transient captured values. Rejects a symlinked `prefix`,
    /// `..` components, and any symlink component beneath `prefix` so external files are never stripped.
    fn strip_observed_prefix(obs: &mut lean_rt::prims::io::Observed, prefix: &Path) {
        if std::fs::symlink_metadata(prefix).is_ok_and(|m| m.file_type().is_symlink()) {
            return;
        }
        let abs = std::path::absolute(prefix).unwrap_or_else(|_| prefix.to_path_buf());
        if std::fs::symlink_metadata(&abs).is_ok_and(|m| m.file_type().is_symlink()) {
            return;
        }
        let canon = std::fs::canonicalize(prefix).ok();
        let matches = |p: &Path| {
            if p.components().any(|c| matches!(c, std::path::Component::ParentDir)) {
                return false;
            }
            let matched_root = if let Ok(rel) = p.strip_prefix(prefix) {
                Some((prefix, rel))
            } else if let Ok(rel) = p.strip_prefix(&abs) {
                Some((abs.as_path(), rel))
            } else if let Some(ref c) = canon
                && let Ok(rel) = p.strip_prefix(c)
            {
                Some((c.as_path(), rel))
            } else {
                None
            };
            let Some((root, rel)) = matched_root else {
                return false;
            };
            let mut cur = root.to_path_buf();
            for comp in rel.components() {
                let std::path::Component::Normal(part) = comp else {
                    return false;
                };
                cur.push(part);
                if std::fs::symlink_metadata(&cur).is_ok_and(|m| m.file_type().is_symlink()) {
                    return false;
                }
            }
            true
        };
        obs.read.retain(|p| !matches(p));
        obs.listed.retain(|p| !matches(p));
        obs.stat.retain(|p| !matches(p));
        obs.lstat.retain(|p| !matches(p));
        obs.real.retain(|p| !matches(p));
        obs.captured.read.retain(|p, _| !matches(p));
        obs.captured.listed.retain(|p, _| !matches(p));
        obs.captured.stat.retain(|p, _| !matches(p));
        obs.captured.lstat.retain(|p, _| !matches(p));
        obs.captured.real.retain(|p, _| !matches(p));
        obs.captured.changed_paths.retain(|p| !matches(p));
    }

    fn workspace_catalog_entry(&self, resolver: &Path, leap: &Path) -> PathBuf {
        self.state.join("workspace-meta").join(plan_cache::key(
            resolver,
            leap,
            &self.dir,
            &self.prefix,
            &[String::from("__workspace_catalog_v1")],
        ))
    }

    fn native_check_entry_in(
        state: &Path,
        resolver: &Path,
        leap: &Path,
        dir: &Path,
        prefix: &Path,
    ) -> PathBuf {
        state
            .join("natives-check")
            .join(plan_cache::context_key(resolver, leap, dir, prefix))
    }

    fn standalone_pkg_hash(pkg: &crate::build::plan::StandaloneNativePkg) -> String {
        let mut h = blake3::Hasher::new();
        h.update(b"leap-standalone-native-pkg-v1\0");
        h.update(pkg.dir.as_os_str().as_encoded_bytes()).update(b"\0");
        h.update(pkg.rel_config_file.as_bytes()).update(b"\0");
        for (k, v) in &pkg.lake_opts {
            h.update(k.as_bytes()).update(b"\0").update(v.as_bytes()).update(b"\0");
        }
        h.finalize().to_hex()[..32].to_string()
    }

    fn native_check_entry_for(
        state: &Path,
        resolver: &Path,
        leap: &Path,
        dir: &Path,
        prefix: &Path,
        standalone: Option<&crate::build::plan::StandaloneNativePkg>,
    ) -> PathBuf {
        // Include the package in the key so the table participates in plan_cache's bounded eviction.
        match standalone {
            Some(pkg) => state.join("natives-check").join(plan_cache::key(
                resolver, leap, dir, prefix, &[Self::standalone_pkg_hash(pkg)],
            )),
            None => Self::native_check_entry_in(state, resolver, leap, dir, prefix),
        }
    }

    fn single_standalone_pkg<'a>(
        targets: &[&'a crate::build::plan::Natives],
    ) -> Option<&'a crate::build::plan::StandaloneNativePkg> {
        let first = targets.first()?.standalone.as_ref()?;
        if !first.dir.is_dir() {
            return None;
        }
        targets.iter().all(|t| t.standalone.as_ref() == Some(first)).then_some(first)
    }

    /// Fixed resolver environment shared across `LakeOptions meta` (inline natives), `LakeOptions natives`,
    /// and `LakeOptions natives-check` (all three load the workspace with `self.prefix` under the ambient
    /// process environment and switch `wsNat` to `self.state` + `noCache := true` inside `LakeOptions.lean`).
    fn native_check_given(&self, res: &Path) -> [(&'static str, String); 2] {
        resolver_given(res, &self.base)
    }

    fn store_native_check_snapshots(
        entry: &Path,
        base_obs: &lean_rt::prims::io::Observed,
        base_snap: &plan_cache::Snapshot,
        rows: &[(CheckedNative, lean_rt::prims::io::Observed, plan_cache::Snapshot)],
    ) {
        if !plan_cache::can_cache(base_obs) {
            return;
        }
        let encoded: Vec<(String, Vec<u8>, &lean_rt::prims::io::Observed, &plan_cache::Snapshot)> = rows
            .iter()
            .filter(|(r, obs, _)| r.up_to_date && plan_cache::can_cache(obs))
            .filter_map(|(r, obs, snap)| {
                let spec = format!("{} {}", r.package, r.library);
                let bytes = serde_json::to_vec(r).ok()?;
                Some((spec, bytes, obs, snap))
            })
            .collect();
        if encoded.is_empty() {
            return;
        }
        let pairs: Vec<(&str, &[u8], &lean_rt::prims::io::Observed, &plan_cache::Snapshot)> =
            encoded.iter().map(|(k, b, o, s)| (k.as_str(), b.as_slice(), *o, *s)).collect();
        let _ = plan_cache::store_keyed_values_snapshots(entry, base_obs, base_snap, &pairs);
    }

    /// Resolve `targets` in pure Rust from the cached target-independent [`WorkspaceCatalog`] when valid,
    /// avoiding a `LakeOptions meta` subprocess on sibling `.lean` files and named target switches.
    #[allow(clippy::too_many_arguments)]
    fn try_plan_from_catalog(
        &self,
        resolver: &Path,
        leap: &Path,
        given: &[(&str, String)],
        targets: &[String],
        entry: &Path,
        diag_plan_path: &Path,
        is_no_targets: bool,
        cfg: BuildCfg,
        announced_resolving: &mut bool,
    ) -> Option<Result<Plan, PlanError>> {
        let catalog_entry = self.workspace_catalog_entry(resolver, leap);
        let (bytes, catalog_obs_orig, catalog_snap) = plan_cache::lookup_value_with_snapshot(&catalog_entry, given)?;
        let mut plan_obs = catalog_obs_orig.clone();
        let catalog: crate::build::plan::WorkspaceCatalog = serde_json::from_slice(&bytes).ok()?;
        match crate::build::plan::resolve_targets_from_catalog(&catalog, targets, &self.kept(), &self.dir) {
            crate::build::plan::CatalogResolve::Fallback => None,
            crate::build::plan::CatalogResolve::UnknownTarget => Some(Err(PlanError::UnknownTarget)),
            crate::build::plan::CatalogResolve::Failed(msg) => Some(Err(PlanError::Failed(format!("{msg}\n").into_bytes()))),
            crate::build::plan::CatalogResolve::Resolved {
                mut plan,
                plan_bytes,
                mut scanned,
                listed_dirs,
                checked_paths,
                real_paths,
            } => {
                if !is_no_targets {
                    let _ = write_atomic(diag_plan_path, &plan_bytes);
                }
                let kept = self.kept();
                let kept_abs = std::path::absolute(&kept).unwrap_or(kept);
                plan_obs.read.insert(kept_abs.clone());
                plan_obs.stat.insert(kept_abs);
                for file in &scanned.files {
                    plan_obs.read.insert(file.clone());
                    plan_obs.real.insert(file.clone());
                }
                for dir in listed_dirs {
                    plan_obs.listed.insert(dir);
                }
                for path in checked_paths {
                    plan_obs.stat.insert(path.clone());
                    plan_obs.lstat.insert(path);
                }
                for path in real_paths {
                    plan_obs.real.insert(path);
                }
                self.cached_plan.set(true);
                *self.inline_natives.borrow_mut() = None;
                let source_set: std::collections::HashSet<&Path> = plan
                    .modules
                    .iter()
                    .map(|m| m.file.as_path())
                    .chain(scanned.files.iter().map(PathBuf::as_path))
                    .collect();
                if plan_cache::can_cache(&plan_obs)
                    && let Some(plan_snap) = plan_cache::snapshot_captured(
                        &plan_obs,
                        &source_set,
                        Some(scanned.taken),
                        &mut scanned.captured,
                        Some((&catalog_obs_orig, &catalog_snap)),
                        given,
                    )
                    && std::fs::create_dir_all(entry.parent().expect("the plans' directory")).is_ok()
                {
                    self.flush_plan_store();
                    let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
                    let entry_bg = entry.to_path_buf();
                    let ctx_bg = plan_cache::context_key(resolver, leap, &self.dir, &self.prefix);
                    self.plan_store.borrow_mut().0 = Some(std::thread::spawn(move || {
                        let _ = plan_cache::store_snapshot_in_context(&entry_bg, Some(&ctx_bg), &plan_bytes, &plan_obs, &plan_snap);
                    }));
                    *self.plan_entry.borrow_mut() = Some((entry.to_path_buf(), plan_hash));
                    plan.source_hash = Some(plan_hash);
                }
                if !*announced_resolving {
                    log_progress(cfg, "Using cached workspace plan.");
                }
                Some(Ok(plan))
            }
        }
    }

    /// Resolve a `lakefile.toml` workspace directly in Rust without preparing or spawning `LakeOptions`.
    #[allow(clippy::too_many_arguments)]
    fn try_plan_from_native_toml(
        &self,
        resolver: &Path,
        leap: &Path,
        given: &[(&str, String)],
        targets: &[String],
        entry: &Path,
        diag_plan_path: &Path,
        is_no_targets: bool,
        cfg: BuildCfg,
        announced_resolving: &mut bool,
    ) -> Option<Result<Plan, PlanError>> {
        let githash = resolver_githash(resolver);
        let tc_key = crate::artifact::hex(&load_manifest(&self.base).key());
        let frontend = load_frontend_options(resolver);
        let crate::build::toml_workspace::NativeTomlResult::Resolved {
            catalog,
            observed: catalog_obs,
            snapshot: catalog_snap_opt,
            mutated,
        } = crate::build::toml_workspace::resolve_workspace(
            &self.dir,
            &self.prefix,
            &githash,
            &tc_key,
            frontend.as_ref(),
            given,
        )
        else {
            return None;
        };
        let catalog_snap = if !mutated && plan_cache::can_cache(&catalog_obs) {
            catalog_snap_opt
        } else {
            None
        };
        let mut plan_obs = catalog_obs.clone();
        match crate::build::plan::resolve_targets_from_catalog(&catalog, targets, &self.kept(), &self.dir) {
            crate::build::plan::CatalogResolve::Fallback => None,
            crate::build::plan::CatalogResolve::UnknownTarget => Some(Err(PlanError::UnknownTarget)),
            crate::build::plan::CatalogResolve::Failed(msg) => Some(Err(PlanError::Failed(format!("{msg}
").into_bytes()))),
            crate::build::plan::CatalogResolve::Resolved {
                mut plan,
                plan_bytes,
                mut scanned,
                listed_dirs,
                checked_paths,
                real_paths,
            } => {
                if !*announced_resolving {
                    log_progress(cfg, "Resolving workspace...");
                    *announced_resolving = true;
                }
                if !is_no_targets {
                    let _ = write_atomic(diag_plan_path, &plan_bytes);
                }
                let kept = self.kept();
                let kept_abs = std::path::absolute(&kept).unwrap_or(kept);
                plan_obs.read.insert(kept_abs.clone());
                plan_obs.stat.insert(kept_abs);
                for file in &scanned.files {
                    plan_obs.read.insert(file.clone());
                    plan_obs.real.insert(file.clone());
                }
                for dir in listed_dirs {
                    plan_obs.listed.insert(dir);
                }
                for path in checked_paths {
                    plan_obs.stat.insert(path.clone());
                    plan_obs.lstat.insert(path);
                }
                for path in real_paths {
                    plan_obs.real.insert(path);
                }
                self.cached_plan.set(false);
                *self.inline_natives.borrow_mut() = None;
                *self.inline_stock.borrow_mut() = None;
                let source_set: std::collections::HashSet<&Path> = plan
                    .modules
                    .iter()
                    .map(|m| m.file.as_path())
                    .chain(scanned.files.iter().map(PathBuf::as_path))
                    .collect();
                if let Some(cat_snap) = catalog_snap
                    && plan_cache::can_cache(&plan_obs)
                    && let Some(plan_snap) = plan_cache::snapshot_captured(
                        &plan_obs,
                        &source_set,
                        Some(scanned.taken),
                        &mut scanned.captured,
                        Some((&catalog_obs, &cat_snap)),
                        given,
                    )
                    && std::fs::create_dir_all(entry.parent().expect("the plans' directory")).is_ok()
                {
                    self.flush_plan_store();
                    let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
                    let entry_bg = entry.to_path_buf();
                    let ctx_bg = plan_cache::context_key(resolver, leap, &self.dir, &self.prefix);
                    let catalog_entry_bg = self.workspace_catalog_entry(resolver, leap);
                    let catalog_payload = serde_json::to_vec(&catalog).ok().map(|b| (b, cat_snap));
                    self.plan_store.borrow_mut().0 = Some(std::thread::spawn(move || {
                        let _ = plan_cache::store_snapshot_in_context(&entry_bg, Some(&ctx_bg), &plan_bytes, &plan_obs, &plan_snap);
                        if let Some((cat_bytes, cat_snap)) = catalog_payload {
                            let _ = plan_cache::store_value_snapshot(&catalog_entry_bg, &cat_bytes, &catalog_obs, &cat_snap);
                        }
                    }));
                    *self.plan_entry.borrow_mut() = Some((entry.to_path_buf(), plan_hash));
                    plan.source_hash = Some(plan_hash);
                }
                Some(Ok(plan))
            }
        }
    }

    /// Resolve `targets` into a build plan, distinguishing `unknown target` from other resolver failures.
    /// `announced_resolving` ensures `"Resolving workspace..."` is logged at most once across fallback attempts.
    fn try_plan_inner(&self, targets: &[String], cfg: BuildCfg, announced_resolving: &mut bool) -> Result<Plan, PlanError> {
        let diag_plan_path = self.state.join("plan.json");
        // Lake's resolver is a program of leap's own, run as leap-elab (`IO.appPath`).
        let leap = std::env::current_exe().expect("this executable");
        let resolver = self.resolver_path();
        let given = resolver_given(&resolver, &self.base);
        let entry = self.state.join("plans").join(plan_cache::key(&resolver, &leap, &self.dir, &self.prefix, targets));
        let cached = if cfg.reconfigure { None } else { plan_cache::lookup_with_hash(&entry, &given) };
        self.cached_plan.set(cached.is_some());
        *self.inline_natives.borrow_mut() = None;
        *self.plan_entry.borrow_mut() = cached.as_ref().map(|(_, h)| (entry.clone(), *h));
        let is_no_targets = targets == [NO_TARGETS_SPEC];
        if let Some((mut plan, plan_hash)) = cached {
            plan.source_hash = Some(plan_hash);
            // Write-only diagnostic snapshot for external scripts (`plan-cache.sh`, `mathlib-cold.sh`); never read back.
            // Hard-link the cache entry's existing `plan.json` (skipping if already linked to the same inode) to avoid
            // re-serializing multi-megabyte JSON on every cached invocation.
            if !is_no_targets {
                let cached_plan = entry.join("plan.json");
                let same_inode = {
                    use std::os::unix::fs::MetadataExt;
                    std::fs::metadata(&cached_plan).ok().zip(std::fs::metadata(&diag_plan_path).ok())
                        .is_some_and(|(a, b)| a.dev() == b.dev() && a.ino() == b.ino())
                };
                if !same_inode {
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt;
                        if let Ok(m) = std::fs::metadata(&cached_plan)
                            && m.permissions().mode() & 0o222 != 0
                        {
                            let _ = std::fs::set_permissions(&cached_plan, std::fs::Permissions::from_mode(0o444));
                        }
                    }
                    if publish_cached_plan(&cached_plan, &diag_plan_path).is_err()
                        && let Ok(json) = serde_json::to_vec(&plan)
                    {
                        let _ = write_atomic(&diag_plan_path, &json);
                    }
                }
            }
            if !*announced_resolving {
                log_progress(cfg, "Using cached workspace plan.");
            }
            return Ok(plan);
        }
        if !cfg.reconfigure
            && let Some(res) = self.try_plan_from_catalog(
                &resolver,
                &leap,
                &given,
                targets,
                &entry,
                &diag_plan_path,
                is_no_targets,
                cfg,
                announced_resolving,
            )
        {
            return res;
        }
        if !cfg.reconfigure
            && let Some(res) = self.try_plan_from_native_toml(
                &resolver,
                &leap,
                &given,
                targets,
                &entry,
                &diag_plan_path,
                is_no_targets,
                cfg,
                announced_resolving,
            )
        {
            return res;
        }
        let resolver = self.prepared_resolver(cfg);
        if !*announced_resolving {
            log_progress(cfg, "Resolving workspace...");
            *announced_resolving = true;
        }
        let run_tag = unique_suffix();
        // Under `--olean-only` or `--no-targets`, never prepare a native sysroot or trigger inline native builds in `LakeOptions meta`.
        let (natives_sysroot_arg, natives_search_opt, natives_out_opt) = if cfg.olean_only || is_no_targets {
            (String::new(), None, None)
        } else {
            let (sysroot, search) = self.prepare_lake_sysroot(&leap);
            let out = self.state.join(format!("natives-built-{run_tag}.json"));
            (sysroot.display().to_string(), Some(search), Some(out))
        };
        let inline_stock_eligible = !is_no_targets && !cfg.no_olean && self.has_lake_build();
        let stock_list_opt = inline_stock_eligible.then(|| self.state.join(format!("stock-modules-{run_tag}.txt")));
        let stock_out_opt = inline_stock_eligible.then(|| self.state.join(format!("stock-oleans-{run_tag}.json")));
        let _stock_list_guard = stock_list_opt.as_ref().map(|p| TempPath::new(p.clone()));
        let _stock_out_guard = stock_out_opt.as_ref().map(|p| TempPath::new(p.clone()));
        let _stock_out_tmp_guard = stock_out_opt.as_ref().map(|p| TempPath::new(PathBuf::from(format!("{}.tmp", p.display()))));
        let natives_out_arg = natives_out_opt.as_ref().map_or_else(
            || if inline_stock_eligible { String::from("@stdin") } else { String::new() },
            |p| p.display().to_string(),
        );
        let natives_check_out_opt = natives_out_opt.as_ref().map(|p| PathBuf::from(format!("{}.check", p.display())));
        let natives_check_sep_opt = natives_check_out_opt.as_ref().map(|p| PathBuf::from(format!("{}.sep", p.display())));
        let natives_after_obs_opt = natives_out_opt.as_ref().map(|_| self.state.join(format!("natives-after-obs-{run_tag}.json")));
        let meta_out = self.state.join(format!("meta-{run_tag}.json"));
        let meta_out = std::path::absolute(&meta_out).unwrap_or(meta_out);
        let _meta_guard = TempPath::new(meta_out.clone());
        let _meta_tmp_guard = TempPath::new(PathBuf::from(format!("{}.tmp", meta_out.display())));
        let _natives_guard = natives_out_opt.as_ref().map(|p| TempPath::new(p.clone()));
        let _natives_tmp_guard = natives_out_opt.as_ref().map(|p| TempPath::new(PathBuf::from(format!("{}.tmp", p.display()))));
        let _natives_env_start_guard = natives_out_opt.as_ref().map(|p| TempPath::new(PathBuf::from(format!("{}.env-start", p.display()))));
        let _natives_env_start_tmp_guard = natives_out_opt.as_ref().map(|p| TempPath::new(PathBuf::from(format!("{}.env-start.tmp", p.display()))));
        let _natives_check_guard = natives_check_out_opt.as_ref().map(|p| TempPath::new(p.clone()));
        let _natives_check_tmp_guard = natives_check_out_opt.as_ref().map(|p| TempPath::new(PathBuf::from(format!("{}.tmp", p.display()))));
        let _natives_check_sep_guard = natives_check_sep_opt.as_ref().map(|p| TempPath::new(p.clone()));
        let _natives_check_sep_tmp_guard = natives_check_sep_opt.as_ref().map(|p| TempPath::new(PathBuf::from(format!("{}.tmp", p.display()))));
        let _natives_after_obs_guard = natives_after_obs_opt.as_ref().map(|p| TempPath::new(p.clone()));
        let mut run_env = given.to_vec();
        let frontend_cache_out = frontend_options_cache_path(&resolver);
        if !frontend_options_available(&resolver) {
            run_env.push(("LEAP_FRONTEND_OPTIONS_OUT", frontend_cache_out.display().to_string()));
        }
        // Freeze resolver observations once `LakeOptions meta` atomically publishes `meta_out`, so inline native
        // builds that run afterwards on the same process do not taint the workspace plan's dependencies.
        run_env.push(("LEAP_OBSERVED_UNTIL", meta_out.display().to_string()));
        if let (Some(natives_out), Some(check_sep), Some(after_obs)) =
            (&natives_out_opt, &natives_check_sep_opt, &natives_after_obs_opt)
        {
            let natives_out_abs = std::path::absolute(natives_out).unwrap_or_else(|_| natives_out.clone());
            let check_sep_abs = std::path::absolute(check_sep).unwrap_or_else(|_| check_sep.clone());
            let after_obs_abs = std::path::absolute(after_obs).unwrap_or_else(|_| after_obs.clone());
            run_env.push(("LEAP_OBSERVED_AFTER_RENAME", natives_out_abs.display().to_string()));
            run_env.push(("LEAP_OBSERVED_AFTER_SEP", check_sep_abs.display().to_string()));
            run_env.push(("LEAP_OBSERVED_AFTER_OUT", after_obs_abs.display().to_string()));
            if let Some(ref search) = natives_search_opt {
                let env_start_abs = PathBuf::from(format!("{}.env-start", natives_out_abs.display()));
                run_env.push(("LEAP_NATIVES_CHILD_ENV_START", env_start_abs.display().to_string()));
                run_env.push(("LEAP_NATIVES_CHILD_PATH", search.clone()));
                run_env.push(("LEAP_NATIVES_CHILD_NO_CACHE", "1".into()));
                run_env.push(("LEAP_NATIVES_CHILD_TOOLCHAIN", self.base.display().to_string()));
            }
        }
        let mut args = vec![
            String::from("meta"),
            meta_out.display().to_string(),
            self.prefix.display().to_string(),
            self.kept().display().to_string(),
            natives_sysroot_arg,
            natives_out_arg,
        ];
        args.extend(targets.iter().cloned());
        // A run that changed the workspace (Lake cloned or updated a dependency) is not cached: the run after it, which
        // finds the workspace as it left it, is, so that the next build takes the plan from the cache.
        let githash = resolver_githash(&resolver);
        self.seed_lake_configs(&githash);
        self.start_pack_prewarm();
        let mut announced_natives = false;
        for again in [false, true] {
            let _ = std::fs::remove_file(&meta_out);
            let _ = std::fs::remove_file(format!("{}.tmp", meta_out.display()));
            if let Some(ref natives_out) = natives_out_opt {
                let _ = std::fs::remove_file(natives_out);
                let _ = std::fs::remove_file(format!("{}.tmp", natives_out.display()));
                let _ = std::fs::remove_file(format!("{}.env-start", natives_out.display()));
                let _ = std::fs::remove_file(format!("{}.env-start.tmp", natives_out.display()));
            }
            if let Some(ref check_out) = natives_check_out_opt {
                let _ = std::fs::remove_file(check_out);
                let _ = std::fs::remove_file(format!("{}.tmp", check_out.display()));
            }
            if let Some(ref check_sep) = natives_check_sep_opt {
                let _ = std::fs::remove_file(check_sep);
                let _ = std::fs::remove_file(format!("{}.tmp", check_sep.display()));
            }
            if let Some(ref after_obs) = natives_after_obs_opt {
                let _ = std::fs::remove_file(after_obs);
            }
            let mut meta_handled = false;
            let mut resolved: Option<Result<(Plan, Vec<u8>, crate::build::plan::ScannedHeaders, crate::build::plan::WorkspaceCatalog, Vec<crate::build::toml_workspace::ExtractedPkgConfig>), String>> = None;
            let mut inline_natives_sent = false;
            let mut inline_natives_checked_only = false;
            let mut inline_stock_sent = false;
            let (code, observed, output) = run_resolver_interactive(
                &resolver,
                &args,
                &leap,
                &self.dir,
                &run_env,
                |stdin| {
                    if meta_handled || !meta_out.is_file() {
                        return;
                    }
                    meta_handled = true;
                    let res = std::fs::read(&meta_out)
                        .map_err(|e| format!("{}: {e}", meta_out.display()))
                        .and_then(|bytes| {
                            serde_json::from_slice::<crate::build::plan::WorkspaceMeta>(&bytes)
                                .map_err(|e| format!("{}: {e}", meta_out.display()))
                        })
                        .and_then(|mut meta| {
                            let catalog = meta.to_catalog();
                            let pkg_configs = std::mem::take(&mut meta.pkg_configs);
                            crate::build::plan::resolve_from_meta(meta, &self.kept(), &self.dir)
                                .map(|(plan, scanned)| {
                                    let json = serde_json::to_vec(&plan).expect("serialize build plan");
                                    (plan, json, scanned, catalog, pkg_configs)
                                })
                        });
                    let _ = std::fs::remove_file(&meta_out);
                    if let Ok((ref plan, ref json, _, _, _)) = res {
                        if !is_no_targets {
                            let _ = write_atomic(&diag_plan_path, json);
                        }
                        if let Some(mut pipe) = stdin.take() {
                            let (avail_natives, verified_natives) = if !cfg.olean_only && !plan.natives.is_empty() {
                                if cfg.reconfigure {
                                    (Vec::new(), rustc_hash::FxHashSet::default())
                                } else {
                                    self.available_natives_inner(plan, true)
                                }
                            } else {
                                (Vec::new(), rustc_hash::FxHashSet::default())
                            };
                            if !cfg.olean_only && !plan.natives.is_empty() {
                                let prev_inline = self.inline_natives.borrow();
                                let has_prev_inline = |pkg: &str, lib: &str| {
                                    prev_inline.as_ref().is_some_and(|rows| {
                                        rows.iter().any(|b| b.package == pkg && b.library == lib)
                                    })
                                };
                                let mut to_build_lines = String::new();
                                let mut to_check_lines = String::new();
                                for n in &plan.natives {
                                    if verified_natives.contains(&(n.package.clone(), n.library.clone())) {
                                        continue;
                                    }
                                    if again && has_prev_inline(&n.package, &n.library) {
                                        to_check_lines.push_str(&format!("@NATIVES_CHECK\t{} {}\n", n.package, n.library));
                                    } else {
                                        to_build_lines.push_str(&format!("{} {}\n", n.package, n.library));
                                    }
                                }
                                if !to_build_lines.is_empty() || !to_check_lines.is_empty() {
                                    if !to_build_lines.is_empty() && !announced_natives {
                                        log_progress(cfg, "Building native libraries...");
                                        announced_natives = true;
                                    }
                                    let _ = std::io::Write::write_all(&mut pipe, to_build_lines.as_bytes());
                                    let _ = std::io::Write::write_all(&mut pipe, to_check_lines.as_bytes());
                                    let _ = std::io::Write::flush(&mut pipe);
                                    inline_natives_sent = !to_build_lines.is_empty();
                                    inline_natives_checked_only = to_build_lines.is_empty() && !to_check_lines.is_empty();
                                }
                            }
                            if !again
                                && let (Some(stock_list), Some(stock_out)) = (&stock_list_opt, &stock_out_opt)
                            {
                                let all_mods: Vec<&crate::build::plan::Module> = plan.modules.iter().collect();
                                // Skip Lake's interpreted `noBuild` trace check for modules already present in
                                // `UserCache`: `stock_oleans` only consults `@STOCK` for uncached modules.
                                // Optimistically treat pending inline natives (such as ProofWidgets `extraDep`,
                                // which links no C libraries and resolves to `"none"`) as verified here; if any
                                // inline native actually links C objects/libraries, `inline_stock` is discarded
                                // below so `stock_oleans` falls back to exact validation.
                                let known_native_keys = optimistic_native_fingerprints(
                                    plan,
                                    &avail_natives,
                                    &verified_natives,
                                    inline_natives_sent,
                                );
                                let base_set = load_manifest(&self.base);
                                let cache = crate::build::user_cache::UserCache::open();
                                let settings = plan.settings();
                                let preferred_stand_ins = self.prior_stand_ins(true);
                                let prior_set = self.set();
                                let cached_hits = cached_prefix(
                                    &cache,
                                    crate::build::deps::SetView::Manifest(&base_set),
                                    &all_mods,
                                    &settings,
                                    &known_native_keys,
                                    &self.dir,
                                    Some(&prior_set),
                                    false,
                                    true,
                                    false,
                                    &preferred_stand_ins,
                                );
                                let cached_names: rustc_hash::FxHashSet<&str> =
                                    cached_hits.iter().map(|(m, _, _, _)| m.as_str()).collect();
                                let eligible: Vec<&crate::build::plan::Module> = plan.modules.iter()
                                    .filter(|m| !m.is_ad_hoc_override() && !cached_names.contains(m.name.as_str()))
                                    .collect();
                                if !eligible.is_empty() {
                                    let fresh = lake_fresh_for(&all_mods, &eligible);
                                    let names: String = eligible.into_iter()
                                        .filter(|m| fresh.contains(m.name.as_str()))
                                        .map(|m| format!("{}\n", m.name))
                                        .collect();
                                    if !names.is_empty() && std::fs::write(stock_list, names).is_ok() {
                                        let _ = std::fs::remove_file(stock_out);
                                        let line = format!(
                                            "@STOCK\t{}\t{}\t{}\n",
                                            stock_list.display(),
                                            stock_out.display(),
                                            STOCK_GITHASH,
                                        );
                                        let _ = std::io::Write::write_all(&mut pipe, line.as_bytes());
                                        let _ = std::io::Write::flush(&mut pipe);
                                        inline_stock_sent = true;
                                    }
                                }
                            }
                            drop(pipe);
                        }
                    } else {
                        let _ = stdin.take();
                    }
                    resolved = Some(res);
                },
            );
            let _ = std::fs::remove_file(&meta_out);
            if code == 0 { self.store_lake_configs(&githash); }
            if code != 0 {
                let text = String::from_utf8_lossy(&output);
                if text.contains("unknown target `") {
                    return Err(PlanError::UnknownTarget);
                }
                return Err(PlanError::Failed(output));
            }
            if !output.is_empty() && cfg.show_info() && !again {
                clear_any_transient();
                match cfg.stream {
                    LogStream::Build => std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the resolver's output"),
                    LogStream::Other => std::io::Write::write_all(&mut std::io::stderr(), &output).expect("print the resolver's output"),
                }
            }
            let (mut plan, plan_bytes, mut scanned, catalog, pkg_configs) = match resolved {
                Some(Ok(r)) => r,
                Some(Err(msg)) => return Err(PlanError::Failed(format!("{msg}\n").into_bytes())),
                None => return Err(PlanError::Failed(b"resolver produced no workspace metadata\n".to_vec())),
            };
            let mut inline_natives_linked = false;
            if again {
                *self.inline_natives.borrow_mut() = None;
            }
            if inline_natives_sent
                && let Some(ref natives_out) = natives_out_opt
                && let Ok(text) = std::fs::read_to_string(natives_out)
                && let Ok(mut rows) = serde_json::from_str::<Vec<BuiltNative>>(&text)
            {
                let _ = std::fs::remove_file(natives_out);
                if again
                    && let Some(ref check_out) = natives_check_out_opt
                    && let Ok(nc_bytes) = std::fs::read(check_out)
                    && let Ok(nc_rows) = serde_json::from_slice::<Vec<CheckedNative>>(&nc_bytes)
                {
                    for row in nc_rows {
                        if row.up_to_date
                            && !rows.iter().any(|b| b.package == row.package && b.library == row.library)
                        {
                            rows.push(BuiltNative {
                                package: row.package,
                                library: row.library,
                                objects: row.objects,
                                libraries: row.libraries,
                            });
                        }
                    }
                }
                inline_natives_linked = rows.iter().any(|r| !r.objects.is_empty() || !r.libraries.is_empty());
                *self.inline_natives.borrow_mut() = Some(rows);
            } else if inline_natives_checked_only {
                if let Some(ref natives_out) = natives_out_opt {
                    let _ = std::fs::remove_file(natives_out);
                }
                // Replace pass-1 inline rows with ONLY the libraries verified up-to-date under the retry
                // workspace, using their freshly-resolved paths; any stale library drops out so `natives()`
                // rebuilds it cleanly.
                let fresh_rows: Vec<BuiltNative> = natives_check_out_opt
                    .as_ref()
                    .and_then(|p| std::fs::read(p).ok())
                    .and_then(|bytes| serde_json::from_slice::<Vec<CheckedNative>>(&bytes).ok())
                    .map(|nc_rows| {
                        nc_rows
                            .into_iter()
                            .filter(|row| row.up_to_date)
                            .map(|row| BuiltNative {
                                package: row.package,
                                library: row.library,
                                objects: row.objects,
                                libraries: row.libraries,
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                *self.inline_natives.borrow_mut() = (!fresh_rows.is_empty()).then_some(fresh_rows);
            }
            if inline_stock_sent
                && !inline_natives_linked
                && let Some(ref stock_out) = stock_out_opt
                && let Ok(text) = std::fs::read_to_string(stock_out)
                && let Ok(map) = serde_json::from_str::<rustc_hash::FxHashMap<String, PathBuf>>(&text)
            {
                let _ = std::fs::remove_file(stock_out);
                *self.inline_stock.borrow_mut() = Some(map);
            }
            let Some(mut meta_observed) = observed else { return Ok(plan) };
            let meta_tmp = PathBuf::from(format!("{}.tmp", meta_out.display()));
            let mut ephemeral_strip: Vec<PathBuf> = vec![meta_out.clone(), meta_tmp];
            if let Some(ref natives_out) = natives_out_opt {
                ephemeral_strip.push(natives_out.clone());
                ephemeral_strip.push(PathBuf::from(format!("{}.tmp", natives_out.display())));
                ephemeral_strip.push(PathBuf::from(format!("{}.env-start", natives_out.display())));
                ephemeral_strip.push(PathBuf::from(format!("{}.env-start.tmp", natives_out.display())));
            }
            if let Some(ref check_out) = natives_check_out_opt {
                ephemeral_strip.push(check_out.clone());
                ephemeral_strip.push(PathBuf::from(format!("{}.tmp", check_out.display())));
            }
            if let Some(ref check_sep) = natives_check_sep_opt {
                ephemeral_strip.push(check_sep.clone());
                ephemeral_strip.push(PathBuf::from(format!("{}.tmp", check_sep.display())));
            }
            if let Some(ref after_obs) = natives_after_obs_opt {
                ephemeral_strip.push(after_obs.clone());
            }
            if let Some(ref stock_list) = stock_list_opt {
                ephemeral_strip.push(stock_list.clone());
            }
            if let Some(ref stock_out) = stock_out_opt {
                ephemeral_strip.push(stock_out.clone());
                ephemeral_strip.push(PathBuf::from(format!("{}.tmp", stock_out.display())));
            }
            let ephemeral_refs: Vec<&Path> = ephemeral_strip.iter().map(PathBuf::as_path).collect();
            Self::strip_observed_paths(&mut meta_observed, &ephemeral_refs);
            Self::strip_observed_tmp_siblings(&mut meta_observed, &frontend_cache_out);
            Self::strip_observed_prefix(&mut meta_observed, &self.lake_config_dir());
            meta_observed.env.remove("LEAP_FRONTEND_OPTIONS_OUT");
            meta_observed.captured.env.remove("LEAP_FRONTEND_OPTIONS_OUT");
            let kept_path = self.kept();
            let kept_abs = std::path::absolute(&kept_path).unwrap_or_else(|_| kept_path.clone());
            let mut plan_observed = meta_observed.clone();
            // Always record `dependencies.txt` in `read` and `stat` even when initially absent, so refreshing
            // missing -> present tracks its content hash and invalidates on subsequent dependency changes.
            plan_observed.read.insert(kept_abs.clone());
            plan_observed.stat.insert(kept_abs.clone());
            for file in &scanned.files {
                plan_observed.read.insert(file.clone());
                plan_observed.real.insert(file.clone());
            }
            // Prepare target-independent WorkspaceCatalog and post-build `natives-check` cache payloads.
            let mut catalog_obs = meta_observed;
            Self::strip_observed_paths(&mut catalog_obs, &[kept_path.as_path(), kept_abs.as_path()]);
            let mut strip_list = ephemeral_strip;
            strip_list.push(kept_path);
            let strip_refs: Vec<&Path> = strip_list.iter().map(PathBuf::as_path).collect();
            let inner_given = resolver_given(&resolver, &self.base);
            std::fs::create_dir_all(entry.parent().expect("the plans' directory")).expect("create the plans' directory");
            let source_set: std::collections::HashSet<&Path> = plan
                .modules
                .iter()
                .map(|m| m.file.as_path())
                .chain(scanned.files.iter().map(PathBuf::as_path))
                .collect();
            let catalog_snap = if plan_cache::can_cache(&catalog_obs) {
                plan_cache::snapshot_from_observed(&catalog_obs, &inner_given)
            } else {
                None
            };
            // Pair inline `natives-check` rows only with the same attempt's valid `catalog_snap`, under the
            // shared `inner_given` environment used by `meta`, `natives`, and `natives-check`.
            let natives_check_payload = if (inline_natives_sent || inline_natives_checked_only)
                && let (Some(cat_snap), Some(check_out), Some(after_obs_path)) =
                    (catalog_snap.as_ref(), &natives_check_out_opt, &natives_after_obs_opt)
                && let Ok(nc_bytes) = std::fs::read(check_out)
                && let Ok(nc_rows) = serde_json::from_slice::<Vec<CheckedNative>>(&nc_bytes)
                && let Ok(after_bytes) = std::fs::read(after_obs_path)
                && let Ok(after_segs) = serde_json::from_slice::<Vec<lean_rt::prims::io::Observed>>(&after_bytes)
                && after_segs.len() >= nc_rows.len()
            {
                let mut ok_pairs: Vec<(CheckedNative, lean_rt::prims::io::Observed, plan_cache::Snapshot)> = Vec::new();
                for (row, mut lib_obs) in nc_rows.into_iter().zip(after_segs) {
                    if row.up_to_date {
                        Self::strip_observed_paths(&mut lib_obs, &strip_refs);
                        Self::strip_observed_prefix(&mut lib_obs, &self.lake_config_dir());
                        if plan_cache::can_cache(&lib_obs)
                            && let Some(lib_snap) = plan_cache::snapshot_from_observed(&lib_obs, &inner_given)
                        {
                            lib_obs.clear_captured();
                            ok_pairs.push((row, lib_obs, lib_snap));
                        }
                    }
                }
                if !ok_pairs.is_empty() {
                    let mut base_obs = catalog_obs.clone();
                    base_obs.clear_captured();
                    let nc_entry = Self::native_check_entry_in(&self.state, &resolver, &leap, &self.dir, &self.prefix);
                    Some((nc_entry, base_obs, cat_snap.clone(), ok_pairs))
                } else {
                    None
                }
            } else {
                None
            };
            if plan_cache::can_cache(&plan_observed)
                && catalog_snap.is_some()
                && let Some(plan_snap) = plan_cache::snapshot_captured(
                    &plan_observed,
                    &source_set,
                    Some(scanned.taken),
                    &mut scanned.captured,
                    catalog_snap.as_ref().map(|cs| (&catalog_obs, cs)),
                    &inner_given,
                )
            {
                self.flush_plan_store();
                let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
                let entry_bg = entry.clone();
                let ctx_bg = plan_cache::context_key(&resolver, &leap, &self.dir, &self.prefix);
                if !pkg_configs.is_empty()
                    && output.is_empty()
                    && !self.lake_config_dir().join("has-messages").exists()
                    && plan_cache::can_cache(&catalog_obs)
                {
                    let tc_key = crate::artifact::hex(&load_manifest(&self.base).key());
                    crate::build::toml_workspace::store_lean_pkg_configs(&tc_key, &pkg_configs, &catalog_obs);
                }
                plan_observed.clear_captured();
                catalog_obs.clear_captured();
                let catalog_entry_bg = self.workspace_catalog_entry(&resolver, &leap);
                let catalog_payload = catalog_snap
                    .and_then(|cat_snap| serde_json::to_vec(&catalog).ok().map(|b| (b, cat_snap)));
                self.plan_store.borrow_mut().0 = Some(std::thread::spawn(move || {
                    let _ = plan_cache::store_snapshot_in_context(&entry_bg, Some(&ctx_bg), &plan_bytes, &plan_observed, &plan_snap);
                    if let Some((cat_bytes, cat_snap)) = catalog_payload {
                        let _ = plan_cache::store_value_snapshot(&catalog_entry_bg, &cat_bytes, &catalog_obs, &cat_snap);
                    }
                    if let Some((nc_entry, base_obs, base_snap, ok_pairs)) = natives_check_payload {
                        Self::store_native_check_snapshots(&nc_entry, &base_obs, &base_snap, &ok_pairs);
                    }
                }));
                *self.plan_entry.borrow_mut() = Some((entry, plan_hash));
                plan.source_hash = Some(plan_hash);
                return Ok(plan);
            }
            if again { return Ok(plan); }
        }
        unreachable!("the second run returns")
    }

    /// The build plan of `targets` (`LakeOptions`' `plan`, run in the workspace's directory from the [`resolver`]),
    /// written to `.lake/leap/plan.json`: the cached plan of the same inputs while what its run observed holds
    /// (`build::plan_cache`), `.lake/leap/plans`.
    fn plan(&self, targets: &[String], cfg: BuildCfg) -> Plan {
        let mut announced = false;
        self.plan_with_state(targets, cfg, &mut announced)
    }

    fn plan_with_state(&self, targets: &[String], cfg: BuildCfg, announced_resolving: &mut bool) -> Plan {
        match self.try_plan_inner(targets, cfg, announced_resolving) {
            Ok(plan) => plan,
            Err(PlanError::UnknownTarget) => {
                let target_list = targets.join(", ");
                fail(&format!("unknown target `{target_list}` in {}", self.dir.display()));
            }
            Err(PlanError::Failed(output)) => {
                let formatted = format_resolver_output(&output);
                if !formatted.is_empty() {
                    let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                }
                exit_clean(1);
            }
        }
    }

    /// The builds of `modules`, each made afresh, in order: while the user's cache lacks a module of the workspace's
    /// other packages, first the build of those in `.lake/leap/dependencies`, so that the workspace's own modules build
    /// over the set of them ([`Workspace::dependency_set`]) from the start, as every later build finds them; then the
    /// build of `modules` in `.lake/leap/build`, over that set, or over the base set while a dependency fails. When
    /// `update_set` is true, updates the workspace's set with what this and earlier builds built.
    /// Streams Lake-style progress as modules finish and returns whether any module failed.
    fn build(&self, plan: &mut Plan, modules: &[String], cfg: BuildCfg, update_set: bool) -> bool {
        self.build_inner(plan, modules, cfg, update_set, false, None)
    }

    fn build_with_target_file(
        &self,
        plan: &mut Plan,
        modules: &[String],
        cfg: BuildCfg,
        update_set: bool,
        raw_target_file: Option<&str>,
    ) -> bool {
        // Lake builds the file's setup alone, not its IR.
        plan.elab_only_targets = modules.to_vec();
        self.build_inner(plan, modules, cfg, update_set, false, raw_target_file)
    }

    fn build_with_exes(&self, plan: &mut Plan, modules: &[String], cfg: BuildCfg, update_set: bool, link_exes: bool) -> bool {
        self.build_inner(plan, modules, cfg, update_set, link_exes, None)
    }

    fn build_inner(
        &self,
        plan: &mut Plan,
        modules: &[String],
        cfg: BuildCfg,
        update_set: bool,
        link_exes: bool,
        raw_target_file: Option<&str>,
    ) -> bool {
        let (native_files, verified_natives) = if cfg.olean_only {
            self.available_natives(plan)
        } else {
            let nf = self.natives(plan, cfg);
            self.custom_targets(plan, cfg);
            let verified: rustc_hash::FxHashSet<(String, String)> =
                nf.iter().map(|r| (r.package.clone(), r.library.clone())).collect();
            (nf, verified)
        };
        let mut native_keys = plan.native_fingerprints(&native_files, &verified_natives);
        if modules.is_empty() {
            return finish_report(&[], cfg);
        }
        let has_ad_hoc = plan.modules.iter().any(|m| m.is_ad_hoc_override());
        let dep_count = plan.dependencies_unordered().len();
        let mut failed: Vec<String> = Vec::new();
        let mut dep_match = self.dependency_set_match(plan, &native_keys, cfg.no_olean, true, !cfg.olean_only);
        if !cfg.no_cache && !cfg.olean_only {
            if dep_count == 0 {
                // A workspace that imports none of its dependency packages yet has them ready for when it does.
                self.admit_archives(plan, &native_keys, download_archives(self.archive_keys(plan), dependency_graph(plan), cfg), cfg);
            } else if !matches!(dep_match, DependencySetMatch::Complete(_)) {
                let dep_mods = plan.dependencies();
                let what = dependencies_label(&dep_mods);
                drop(dep_mods);
                match self.admit_archives(plan, &native_keys, download_archives(self.archive_keys(plan), dependency_graph(plan), cfg), cfg) {
                    crate::build::dependency_cache::Got::Missing => log_line(cfg, &format!("{what} not in the leap cache")),
                    crate::build::dependency_cache::Got::Had => {}
                    crate::build::dependency_cache::Got::Unpacked { .. } => {
                        dep_match = self.dependency_set_match(plan, &native_keys, cfg.no_olean, true, !cfg.olean_only);
                    }
                }
            }
        }
        // Reclaim abandoned per-invocation build directories and workspace kernel staging files from
        // interrupted runs before starting this build.
        sweep_abandoned_build_dirs_in(&self.state);
        crate::build::cache::sweep_ws_kernel_staging(&crate::elab::lean_meta::cache_dir());
        // Per-invocation build directory so concurrent CLI and LSP builds never remove or overwrite each other's
        // in-flight `status.jsonl`, `artifacts/`, `lanes/`, `.targets`, or `.log`.
        let run_out = self.state.join(format!("build-{}", unique_suffix()));
        let _run_lock = BuildRunLock::acquire(&run_out);
        let mut run_out_guard = TempPath::new(run_out.clone());
        let mut run_log_guard = TempPath::new(run_out.with_extension("log"));
        let _run_targets_guard = TempPath::new(run_out.with_extension("targets"));
        let exact_set = if std::env::var_os("LEAP_EXACT_SET").is_some_and(|v| v == "1") {
            ExactSet::All
        } else if link_exes {
            let exe_roots: Vec<String> = plan.targets.iter()
                .filter_map(|t| t.exe.as_ref().map(|e| e.root.clone()))
                .collect();
            if exe_roots.is_empty() { ExactSet::None } else { ExactSet::Targets(exe_roots) }
        } else {
            ExactSet::None
        };
        let base_dir = if !matches!(dep_match, DependencySetMatch::Complete(_)) && dep_count > 0 {
            // Cold or partial-cache dependency build: build remaining dependencies and workspace targets together
            // in one process over either the cached dependency prefix set (when a substantial downward-closed
            // subset of dependencies is already cached, e.g. Mathlib behind fresh downstream deps) or `self.base`.
            // The complete dependency set is packed from `UserCache` afterwards for subsequent builds and LSP.
            let (base_path, packed_msgs, cached_covered) = match dep_match {
                DependencySetMatch::Partial { packed, covered } => (packed.dir, packed.messages, Some(covered)),
                DependencySetMatch::None => (self.base.clone(), Vec::new(), None),
                DependencySetMatch::Complete(_) => unreachable!(),
            };
            let dep_mods = plan.dependencies();
            let dependencies: Vec<String> = dep_mods.iter().map(|m| m.name.clone()).collect();
            if let Some(ref covered) = cached_covered {
                let remaining: Vec<_> = dep_mods.iter().copied().filter(|m| !covered.contains(m.name.as_str())).collect();
                let pkgs = format_dep_packages(&remaining);
                let n = remaining.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(
                    cfg,
                    &format!("Building dependency set ({n} {noun}{pkgs}; {} cached)...", covered.len()),
                );
            } else {
                let pkgs = format_dep_packages(&dep_mods);
                let n = dep_mods.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(
                    cfg,
                    &format!("Building dependency set ({n} {noun}{pkgs}; one-time build, cached across projects)..."),
                );
            }
            drop(dep_mods);
            drop(cached_covered);
            let mut all_targets = dependencies;
            let dep_names: rustc_hash::FxHashSet<&str> = all_targets.iter().map(String::as_str).collect();
            let extra: Vec<_> = modules.iter().filter(|m| !dep_names.contains(m.as_str())).cloned().collect();
            drop(dep_names);
            all_targets.extend(extra);
            let warm_natives = native_files.clone();
            failed = self.run(plan, native_files, &verified_natives, &mut native_keys, &base_path, packed_msgs, &run_out, Some(all_targets), modules, cfg, &exact_set, raw_target_file);
            let full = self.dependency_set(plan, &native_keys, cfg.no_olean, true);
            if full.is_some() && !has_ad_hoc {
                let dep_mods = plan.dependencies_unordered();
                self.keep(&dep_mods);
            }
            if failed.is_empty() && !cfg.olean_only && let Some(ref packed) = full {
                self.warm_dependency_set(plan, &warm_natives, &verified_natives, &packed.dir);
            }
            full.map(|p| p.dir).unwrap_or(base_path)
        } else {
            let base = match dep_match {
                DependencySetMatch::Complete(p) => Some(p),
                _ => None,
            };
            if dep_count > 0 {
                let n = dep_count;
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(cfg, &format!("Dependencies cached ({n} {noun})."));
            }
            if !has_ad_hoc && (base.is_some() || dep_count == 0) {
                let dep_mods = plan.dependencies_unordered();
                self.keep(&dep_mods);
            }
            let (base_dir, packed_msgs): (PathBuf, Vec<(String, String)>) = match base {
                Some(p) => (p.dir, p.messages),
                None => (self.base.clone(), Vec::new()),
            };
            let own_failed = self.run(plan, native_files, &verified_natives, &mut native_keys, &base_dir, packed_msgs, &run_out, None, modules, cfg, &exact_set, raw_target_file);
            for m in own_failed {
                if !failed.contains(&m) {
                    failed.push(m);
                }
            }
            base_dir
        };
        let base = base_dir;
        if update_set {
            let _set_lock = lock_file(&self.state.join(".set.lock"), true)
                .unwrap_or_else(|e| fail(&format!("{}: {e}", self.state.join(".set.lock").display())));
            let set_dir = self.set();
            let run_store = run_out.join("artifacts");
            let user_store = crate::build::user_cache::UserCache::open().store().to_path_buf();
            let built_raw = built_modules(&run_out);
            let head = base.join("head.jsonl");
            if !crate::build::deps::DependencySet::try_update_incremental(
                &set_dir,
                &base,
                &[run_store.as_path(), user_store.as_path()],
                &built_raw,
                &head,
            ) {
                let base_set = load_set(&base);
                let in_base: rustc_hash::FxHashSet<&str> = base_set.names().collect();
                let built: Vec<_> = built_raw.into_iter().filter(|(m, _)| !in_base.contains(m.as_str())).collect();
                let made = self.with_earlier(&base_set, built);
                crate::build::deps::DependencySet::update(
                    &set_dir,
                    &base_set,
                    &[run_store.as_path(), user_store.as_path()],
                    &made,
                    &head,
                );
            }
        }
        // The modules converted from stock's `.olean` files, in this build's own output directory.
        let from_oleans: usize = std::fs::read_to_string(run_out.join("status.jsonl"))
            .map_or(0, |text| text.lines().filter(|l| l.contains("\"olean\":true")).count());
        let refused = olean_refusals(&[run_out.with_extension("log")]);
        // Publish this invocation's build directory and log to `.lake/leap/build` and `.lake/leap/build.log` under a
        // short lock so external inspection scripts see the latest completed build without interfering with concurrent runs.
        if let Err(err) = self.publish_build_output(&run_out, &mut run_out_guard, &mut run_log_guard) {
            log_warn(cfg, &format!("warning: failed to publish build output: {err}"));
        }
        if from_oleans > 0 {
            let noun = if from_oleans == 1 { "module" } else { "modules" };
            log_line(cfg, &format!("{from_oleans} {noun} from stock .olean files (`--no-olean` builds them with leap)"));
        }
        if !refused.is_empty() {
            let n: usize = refused.iter().map(|(_, modules)| modules.len()).sum();
            let noun = if n == 1 { "file" } else { "files" };
            log_line(cfg, &format!("{n} stock .olean {noun} not used, their modules built from source (all reasons in .lake/leap/*.log):"));
            for (reason, modules) in refused.iter().take(5) {
                let more = if modules.len() > 1 { format!(", {} more", modules.len() - 1) } else { String::new() };
                log_line(cfg, &format!("  {}× {reason} ({}{more})", modules.len(), modules[0]));
            }
            if let Some(rest) = refused.get(5..).filter(|rest| !rest.is_empty()) {
                let files: usize = rest.iter().map(|(_, modules)| modules.len()).sum();
                let (reasons, noun) = (rest.len(), if files == 1 { "file" } else { "files" });
                log_line(cfg, &format!("  … and {reasons} more reason{} ({files} {noun})", if reasons == 1 { "" } else { "s" }));
            }
        }
        if failed.is_empty() && link_exes {
            for target in &plan.targets {
                if let Some(exe) = &target.exe {
                    self.launcher(exe);
                    if cfg.show_info() {
                        let name = target.target.trim_start_matches('«').trim_end_matches('»');
                        let line = format_status_header(&format!("✔ Built {name}"), cfg.use_ansi, false, false, None);
                        log_line(cfg, &line);
                    }
                }
            }
        }
        finish_report(&failed, cfg)
    }

    /// Populate the shared startup snapshot, parser caches, IR directory, and region pack for a newly
    /// packed external dependency set so the very first incremental edit after `setup` hits warm caches.
    fn warm_dependency_set(
        &self,
        plan: &Plan,
        native_files: &[crate::build::plan::NativeFile],
        verified_natives: &rustc_hash::FxHashSet<(String, String)>,
        dep_dir: &Path,
    ) {
        if plan.dependencies().len() < 32 || !crate::build::deps::DependencySet::is_complete(dep_dir) {
            return;
        }
        let _dep_lease = crate::build::deps::acquire_reader_lease(dep_dir);
        let (dep_roots, dep_natives) = {
            let dep_set = load_set(dep_dir);
            let Some(layers) = dep_set.layers else {
                drop(dep_set);
                release_loaded_sets();
                return;
            };
            let snap_key = crate::build::cache::dependency_set(&dep_set.key());
            let snap_dir = crate::build::cache::cache_root(&crate::elab::lean_meta::cache_dir()).join(&snap_key);
            if crate::build::cache::snapshot_complete(&snap_dir, &snap_key) {
                drop(dep_set);
                release_loaded_sets();
                return;
            }
            let dep_names: rustc_hash::FxHashSet<&str> =
                dep_set.modules.iter().map(|m| m.header.module.as_str()).collect();
            if dep_names.contains("Leap.StartupSeed") {
                drop(dep_set);
                release_loaded_sets();
                return;
            }
            // Warm the shared dependency set across all maximal external modules (not just the current
            // target's direct imports, and excluding unused toolchain modules like `Lake` so the warmed
            // `startup/` prefix matches `Layout::canonical_roots`), because the resulting snapshot,
            // `startup/` cache, and `parsers-base` archive are shared across every target over `dep_set`.
            let ext_end = dep_set.modules.len();
            let ext_names: rustc_hash::FxHashSet<&str> = if ext_end > layers.toolchain {
                dep_set.modules[layers.toolchain..ext_end]
                    .iter()
                    .map(|m| m.header.module.as_str())
                    .collect()
            } else {
                Default::default()
            };
            let dep_names_list: Vec<&str> = dep_set.modules.iter().map(|m| m.header.module.as_str()).collect();
            let edges = dep_set.import_edges();
            let dep_roots: Vec<String> = maximal_dep_roots(&dep_names_list, &edges)
                .into_iter()
                .filter(|name| ext_names.contains(name.as_str()))
                .collect();
            let dep_natives: Vec<crate::build::plan::Natives> = plan
                .natives
                .iter()
                .filter(|n| {
                    verified_natives.contains(&(n.package.clone(), n.library.clone()))
                        && n.modules.iter().any(|m| dep_names.contains(m.as_str()))
                })
                .cloned()
                .collect();
            (dep_roots, dep_natives)
        };
        release_loaded_sets();
        if dep_roots.is_empty() {
            return;
        }
        let work = self.state.join(format!("warm-{}", unique_suffix()));
        let _work_guard = TempPath::new(work.clone());
        if std::fs::create_dir_all(&work).is_err() {
            return;
        }
        let seed_file = work.join("StartupSeed.lean");
        if std::fs::write(&seed_file, "").is_err() {
            return;
        }
        let imports: Vec<serde_json::Value> = dep_roots
            .iter()
            .map(|m| serde_json::json!({"module": m, "importAll": false, "isExported": true, "isMeta": false}))
            .collect();
        let warm_plan = serde_json::json!({
            "targets": [],
            "env": [],
            "natives": dep_natives,
            "nativeFiles": native_files,
            "modules": [{
                "name": "Leap.StartupSeed",
                "file": seed_file,
                "package": null,
                "module": false,
                "imports": imports,
                "settings": [],
                "precompile": false
            }]
        });
        let plan_path = work.join("plan.json");
        if std::fs::write(&plan_path, warm_plan.to_string()).is_err() {
            return;
        }
        drop((dep_roots, dep_natives, imports, warm_plan));
        let build_out = work.join("build");
        let log_path = work.join("warm.log");
        let Ok(log_file) = std::fs::File::create(&log_path) else { return };
        let Ok(err_file) = log_file.try_clone() else { return };
        let Ok(exe) = std::env::current_exe() else { return };
        let mut build = Command::new(exe);
        own_build(&mut build);
        build
            .arg("build")
            .arg("--plan")
            .arg(&plan_path)
            .arg(dep_dir)
            .arg(&build_out)
            .arg("--startup-only")
            .arg("Leap.StartupSeed")
            .stdin(Stdio::null())
            .stdout(log_file)
            .stderr(err_file);
        crate::elab::return_freed_memory();
        let _ = build.status();
    }

    /// Move this invocation's `run_out` (`build-<tag>`) and `run_out.log` into `.lake/leap/build` and
    /// `.lake/leap/build.log` under a short workspace lock, preserving the previous complete `build` directory
    /// and returning an error if publication fails.
    fn publish_build_output(
        &self,
        run_out: &Path,
        run_out_guard: &mut TempPath,
        run_log_guard: &mut TempPath,
    ) -> Result<(), String> {
        let lock_path = self.state.join(".build-publish.lock");
        let _lock = lock_file(&lock_path, true).map_err(|e| format!("{}: {e}", lock_path.display()))?;
        let first = self.state.join("dependencies");
        if first.exists() {
            let _ = std::fs::remove_dir_all(&first);
        }
        let _ = std::fs::remove_file(first.with_extension("log"));
        let dest = self.state.join("build");
        publish_dir_preserving_old(run_out, &dest)?;
        run_out_guard.disarm();
        sweep_abandoned_build_old_dirs_in(&self.state);
        let run_log = run_out.with_extension("log");
        let dest_log = dest.with_extension("log");
        if run_log.is_file() {
            std::fs::rename(&run_log, &dest_log)
                .map_err(|e| format!("rename {} -> {}: {e}", run_log.display(), dest_log.display()))?;
            run_log_guard.disarm();
        } else if dest_log.exists() {
            let _ = std::fs::remove_file(&dest_log);
        }
        Ok(())
    }

    /// Build the requested modules over `base`, scheduling the remaining dependencies with them
    /// when `with_dependencies` supplies the combined target list. Replay a fully cached build in
    /// plan order, otherwise stream the child build's progress. Streaming consumes the plan's
    /// modules and native keys unless dependency packing needs them. Return failed module names.
    #[allow(clippy::too_many_arguments)]
    fn run(
        &self,
        plan: &mut Plan,
        native_files: Vec<crate::build::plan::NativeFile>,
        verified_natives: &rustc_hash::FxHashSet<(String, String)>,
        native_keys: &mut std::collections::HashMap<String, String>,
        base: &Path,
        packed_msgs: Vec<(String, String)>,
        out: &Path,
        with_dependencies: Option<Vec<String>>,
        requested: &[String],
        cfg: BuildCfg,
        exact_set: &ExactSet,
        raw_target_file: Option<&str>,
    ) -> Vec<String> {
        let is_deps = with_dependencies.is_some();
        let scheduled = with_dependencies.as_deref().unwrap_or(requested);
        // The earlier build's outputs and log go: what the parts' logs hold is this build's.
        if out.exists() { std::fs::remove_dir_all(out).expect("remove the earlier build"); }
        let _ = std::fs::remove_file(out.with_extension("log"));
        let base_set = load_manifest(base);
        let base_view = crate::build::deps::SetView::Manifest(&base_set);
        let present: rustc_hash::FxHashSet<&str> = base_set.names().collect();
        let scope = ReportScope::new(plan, requested, raw_target_file);
        let unbuilt: Vec<&crate::build::plan::Module> = plan.modules.iter().filter(|m| !present.contains(m.name.as_str())).collect();

        // Replay diagnostics and Lake plan warnings for packed dependency-set modules in the transitive
        // import closure of `requested`, matching stock Lake's per-command trace replay without re-reading
        // every dependency from `UserCache`.
        let mut dep_failed: Vec<String> = Vec::new();
        let mut replayed_count: usize = 0;
        if cfg.replay_deps && (!packed_msgs.is_empty() || plan.modules.iter().any(|m| !m.warnings.is_empty())) {
            let msg_map: rustc_hash::FxHashMap<&str, &str> =
                packed_msgs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
            let to_replay: Vec<(&crate::build::plan::Module, &str)> = plan
                .modules
                .iter()
                .filter(|m| present.contains(m.name.as_str()) && scope.needed.contains(m.name.as_str()))
                .filter_map(|m| {
                    let raw = msg_map.get(m.name.as_str()).copied().unwrap_or("");
                    (!raw.is_empty() || !m.warnings.is_empty()).then_some((m, raw))
                })
                .collect();
            if !to_replay.is_empty() {
                replayed_count = to_replay.len();
                let total = replayed_count + unbuilt.len();
                let files: rustc_hash::FxHashMap<&str, &Path> =
                    plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
                let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = plan
                    .modules
                    .iter()
                    .filter(|m| !m.warnings.is_empty())
                    .map(|m| (m.name.as_str(), m.warnings.as_slice()))
                    .collect();
                let mut stdout = std::io::stdout().lock();
                let mut stderr = std::io::stderr().lock();
                for (i, (m, raw)) in to_replay.into_iter().enumerate() {
                    let row = StatusRowRef {
                        module: &m.name,
                        status: Some("built"),
                        cached: true,
                        olean: false,
                        elapsed_ms: None,
                        reason: None,
                    };
                    dep_failed.extend(emit_status_row_ref_to_writers(
                        &mut |name| {
                            files
                                .get(name)
                                .map(|f| f.strip_prefix(&self.dir).unwrap_or(f).display().to_string())
                                .unwrap_or_default()
                        },
                        &plan_warnings,
                        row,
                        raw,
                        i + 1,
                        total,
                        cfg,
                        is_deps,
                        &scope,
                        &mut stdout,
                        &mut stderr,
                    ));
                }
            }
        }

        let cache = crate::build::user_cache::UserCache::open();
        let unbuilt_names: rustc_hash::FxHashSet<&str> = unbuilt.iter().map(|m| m.name.as_str()).collect();
        let settings = plan.settings_for(&unbuilt_names);
        let preferred_stand_ins = if cfg.no_olean {
            Default::default()
        } else {
            self.prior_stand_ins(is_deps)
        };
        let prior_set = (!is_deps).then(|| self.set());
        let hits = cached_prefix(&cache, base_view, &unbuilt, &settings, native_keys, &self.dir, prior_set.as_deref(), cfg.no_olean, true, !is_deps, &preferred_stand_ins);
        let any_required_iface_hit = match exact_set {
            ExactSet::None => false,
            ExactSet::All => hits.iter().any(|(_, _, _, is_iface)| *is_iface),
            ExactSet::Targets(roots) => {
                let needed = transitive_module_closure(plan, roots);
                hits.iter().any(|(m, _, _, is_iface)| *is_iface && needed.contains(m.as_str()))
            }
        };
        if hits.len() == unbuilt.len() && !any_required_iface_hit {
            let hits: Vec<(String, crate::build::user_cache::Entry, bool)> =
                hits.into_iter().map(|(m, _, entry, is_iface)| (m, entry, is_iface)).collect();
            cached_build(&cache, plan, out, &hits);
            if !is_deps && !unbuilt.is_empty() {
                let n = unbuilt.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(cfg, &format!("Workspace modules up to date ({n} {noun} cached)."));
            }
            let total = replayed_count + unbuilt.len();
            let own_failed = report_cached_build_rows(&self.dir, plan, &hits, replayed_count, total, cfg, is_deps, &scope);
            for m in own_failed {
                if !dep_failed.contains(&m) {
                    dep_failed.push(m);
                }
            }
            dep_failed
        } else {
            let cached: rustc_hash::FxHashSet<&str> = hits.iter().map(|(m, _, _, _)| m.as_str()).collect();
            let oleans = self.compute_plan_oleans(&unbuilt, &cached, cfg);
            if cfg.olean_only && oleans.is_empty() && !has_any_cached_artifact(&cache, base_view, &unbuilt, &settings, native_keys, &self.dir) {
                std::fs::create_dir_all(out).expect("create the build directory");
                std::fs::write(out.join("status.jsonl"), "").expect("write empty status");
                for m in &unbuilt {
                    if scope.needed.contains(m.name.as_str()) && !dep_failed.contains(&m.name) {
                        dep_failed.push(m.name.clone());
                    }
                }
                return dep_failed;
            }
            if !is_deps && !cfg.olean_only {
                let n = unbuilt.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(cfg, &format!("Building workspace ({n} {noun})..."));
            }
            let exact_hits: Vec<(&str, &crate::build::user_cache::Entry)> = hits
                .iter()
                .filter(|(_, _, _, is_iface)| !*is_iface)
                .map(|(m, _, e, _)| (m.as_str(), e))
                .collect();
            let exact_names: rustc_hash::FxHashSet<&str> = exact_hits.iter().map(|&(m, _)| m).collect();
            let uncached_names: rustc_hash::FxHashSet<&str> = unbuilt
                .iter()
                .map(|m| m.name.as_str())
                .filter(|m| !exact_names.contains(*m))
                .collect();
            let has_uncovered_scheduled = scheduled
                .iter()
                .any(|m| !present.contains(m.as_str()) && !exact_names.contains(m.as_str()));
            let ws_set = if !is_deps
                && !cfg.olean_only
                && has_uncovered_scheduled
                && exact_hits.len() >= WS_PREFIX_MIN_MODULES
            {
                let prefix_hits = common_ws_prefix_hits(&unbuilt, &exact_hits, &uncached_names);
                let covered = crate::build::covers_workspace_hits(base_view, &exact_hits, &uncached_names);
                if covered && (uncached_names.len() != 1 || prefix_hits.len() != exact_hits.len()) {
                    None
                } else {
                    let min = if covered { prefix_hits.len() } else { WS_PREFIX_MIN_MODULES };
                    select_or_create_ws_prefix_set_in(&ws_sets_root(), workspace_hash(&self.dir), base_view,
                        cache.store(), &prefix_hits, cfg.no_olean, min)
                }
            } else {
                None
            };
            let unbuilt_len = unbuilt.len();
            let total = replayed_count + unbuilt_len;
            let mut ws_covered_count: usize = 0;
            let mut ws_covered_names: rustc_hash::FxHashSet<String> = Default::default();
            let mut ws_status_lines = String::new();
            let mut ws_messages: Vec<(String, String)> = Vec::new();
            let mut ws_lease: Option<crate::build::deps::SetLock> = None;
            let mut build_base = base.to_path_buf();
            let targets: Vec<&str> = if let Some(ws) = ws_set {
                let remaining: Vec<&str> = scheduled
                    .iter()
                    .filter(|m| !present.contains(m.as_str()) && !ws.covered.contains(m.as_str()))
                    .map(String::as_str)
                    .collect();
                if remaining.is_empty() {
                    scheduled.iter().filter(|m| !present.contains(m.as_str())).map(String::as_str).collect()
                } else {
                    let files: rustc_hash::FxHashMap<&str, &Path> =
                        plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
                    let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = plan
                        .modules
                        .iter()
                        .filter(|m| !m.warnings.is_empty())
                        .map(|m| (m.name.as_str(), m.warnings.as_slice()))
                        .collect();
                    let plan_imports: rustc_hash::FxHashMap<&str, &[crate::build::plan::Import]> =
                        plan.modules.iter().map(|m| (m.name.as_str(), m.imports.as_slice())).collect();
                    let mut ws_on_stand_ins: rustc_hash::FxHashSet<&str> = Default::default();
                    for &(m, entry) in &exact_hits {
                        if !ws.covered.contains(m) {
                            continue;
                        }
                        let is_stand_in = ws.stand_in.get(m).copied().unwrap_or(false);
                        let upstream = plan_imports
                            .get(m)
                            .is_some_and(|imps| imps.iter().any(|i| ws_on_stand_ins.contains(i.module.as_str())));
                        if is_stand_in || upstream {
                            ws_on_stand_ins.insert(m);
                        }
                        let mut row = serde_json::json!({
                            "module": m,
                            "status": "built",
                            "artifact": crate::artifact::hex(&entry.artifact),
                            "cached": true,
                            "onStandIns": upstream,
                        });
                        if is_stand_in {
                            row["olean"] = serde_json::json!(true);
                        }
                        if let Some(d) = entry.self_digests {
                            row["selfDigests"] = serde_json::to_value(d).expect("selfDigests json");
                        }
                        ws_status_lines.push_str(&format!("{row}\n"));
                        if !entry.messages.is_empty() {
                            ws_messages.push((m.to_owned(), entry.messages.clone()));
                        }
                        ws_covered_count += 1;
                        if !entry.messages.is_empty()
                            || plan_warnings.contains_key(m)
                            || cfg.is_verbose()
                        {
                            for failed_mod in emit_status_row_with_messages(
                                &self.dir,
                                &files,
                                &plan_warnings,
                                &row,
                                &entry.messages,
                                replayed_count + ws_covered_count,
                                total,
                                cfg,
                                is_deps,
                                &scope,
                            ) {
                                if !dep_failed.contains(&failed_mod) {
                                    dep_failed.push(failed_mod);
                                }
                            }
                        }
                    }
                    ws_covered_names = ws.covered;
                    build_base = ws.dir;
                    ws_lease = ws.lease;
                    remaining
                }
            } else {
                scheduled.iter().filter(|m| !present.contains(m.as_str())).map(String::as_str).collect()
            };
            let run_plan_guard = self.write_run_plan(
                plan,
                native_files,
                &oleans,
                (!is_deps && oleans.is_empty()).then_some((&present, &ws_covered_names, &*native_keys)),
                cfg,
            );
            let mut build = Command::new(std::env::current_exe().expect("this executable"));
            own_build(&mut build);
            build.arg("build").arg("--plan").arg(run_plan_guard.path()).arg(&build_base).arg(out);
            if targets.len() > 16 {
                let targets_file = out.with_extension("targets");
                std::fs::write(&targets_file, format!("{}\n", targets.join("\n")))
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", targets_file.display())));
                build.arg("--targets-file").arg(&targets_file);
            } else {
                build.args(&targets);
            }
            if let Some(j) = cfg.jobs {
                build.env("LEAP_BUILD_LANES", j.to_string());
            }
            match exact_set {
                ExactSet::All => {
                    build.env("LEAP_EXACT_SET", "1");
                    build.env_remove("LEAP_EXACT_TARGETS");
                }
                ExactSet::Targets(roots) => {
                    build.env_remove("LEAP_EXACT_SET");
                    build.env(
                        "LEAP_EXACT_TARGETS",
                        serde_json::to_string(roots).expect("serialize exact targets"),
                    );
                }
                ExactSet::None => {
                    build.env_remove("LEAP_EXACT_SET");
                    build.env_remove("LEAP_EXACT_TARGETS");
                }
            }
            let stand_ins_spill = if !preferred_stand_ins.is_empty() {
                let path = out.with_extension("stand-ins");
                let mut text = String::with_capacity(preferred_stand_ins.len() * 80);
                for (module, hash) in &preferred_stand_ins {
                    text.push_str(module);
                    text.push(' ');
                    text.push_str(&crate::artifact::hex(hash));
                    text.push('\n');
                }
                std::fs::write(&path, text)
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
                build.env(crate::build::driver::PREFERRED_STAND_INS_ENV, &path);
                Some(TempPath::new(path))
            } else {
                build.env_remove(crate::build::driver::PREFERRED_STAND_INS_ENV);
                None
            };
            // Retain only the file paths and Lake warnings for modules the child process can emit, and spill
            // workspace-prefix replay buffers to temp files so the parent CLI stays tiny while the child runs.
            let mut stream_files: Vec<(Box<str>, Box<Path>)> = Vec::new();
            let mut stream_warnings: rustc_hash::FxHashMap<String, Vec<String>> = Default::default();
            for m in &unbuilt {
                if ws_covered_names.contains(m.name.as_str()) {
                    continue;
                }
                stream_files.push((m.name.as_str().into(), m.file.as_path().into()));
                if !m.warnings.is_empty() {
                    stream_warnings.insert(m.name.clone(), m.warnings.clone());
                }
            }
            let files = stream_files.iter().map(|(name, file)| (name.as_ref(), file.as_ref())).collect();
            let scope = scope.for_stream(&files);
            let ws_status_spill = if ws_covered_count > 0 {
                let path = out.with_extension("ws-status");
                std::fs::write(&path, &ws_status_lines)
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
                Some(TempPath::new(path))
            } else {
                None
            };
            let ws_messages_spill = if ws_covered_count > 0 && !ws_messages.is_empty() {
                let path = out.with_extension("ws-messages");
                let bytes = bincode::serialize(&ws_messages).expect("serialize ws messages");
                std::fs::write(&path, bytes)
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
                Some(TempPath::new(path))
            } else {
                None
            };
            // While the build runs, this process holds none of the sets, plans, or replay buffers it read to plan it.
            drop(ws_status_lines);
            drop(ws_messages);
            drop(ws_covered_names);
            drop(targets);
            drop(with_dependencies);
            drop(uncached_names);
            drop(exact_names);
            drop(exact_hits);
            drop(cached);
            drop(hits);
            drop(preferred_stand_ins);
            drop(settings);
            drop(unbuilt);
            drop(present);
            drop(base_set);
            drop(cache);
            drop(packed_msgs);
            *native_keys = Default::default();
            // The private run plan has the native files and the original modules in order, with
            // only the stock conversion paths changed. Restore them for packing dependencies.
            // Borrow the modules to collect the paths so collect cannot reuse the module buffer.
            let original_oleans = is_deps.then(|| {
                plan.modules.iter_mut().map(|m| m.olean.take()).collect::<Vec<_>>()
            });
            let saved_source_hash = plan.source_hash.take();
            plan.modules = Vec::new();
            release_loaded_sets();
            self.flush_plan_store();
            self.join_pack_prewarm();
            crate::elab::return_freed_memory();
            let own_failed = run_build_streaming(
                build.current_dir(&self.dir).stdin(Stdio::null()),
                out,
                &out.with_extension("log"),
                &self.dir,
                &files,
                &stream_warnings,
                replayed_count + ws_covered_count,
                total,
                cfg,
                is_deps,
                &scope,
            );
            drop(ws_lease);
            drop(stand_ins_spill);
            if let Some(oleans) = original_oleans {
                let run_plan = Plan::load(run_plan_guard.path());
                assert_eq!(run_plan.modules.len(), oleans.len(), "run plan module count changed");
                plan.modules = run_plan.modules;
                for (module, olean) in plan.modules.iter_mut().zip(oleans) {
                    module.olean = olean;
                }
                plan.source_hash = saved_source_hash;
                *native_keys = plan.native_fingerprints(run_plan.native_files.as_deref().expect("the run plan's native files"), verified_natives);
            }
            drop(run_plan_guard);
            if ws_covered_count > 0 && out.is_dir() {
                if let Some(msg_spill) = ws_messages_spill {
                    let bytes = std::fs::read(msg_spill.path())
                        .unwrap_or_else(|e| fail(&format!("{}: {e}", msg_spill.path().display())));
                    let ws_messages: Vec<(String, String)> =
                        bincode::deserialize(&bytes).expect("deserialize ws messages");
                    for (m, msg) in &ws_messages {
                        let file = out.join(format!("{m}.messages"));
                        std::fs::write(&file, msg).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
                    }
                }
                if let Some(status_spill) = ws_status_spill {
                    let ws_status_lines = std::fs::read_to_string(status_spill.path())
                        .unwrap_or_else(|e| fail(&format!("{}: {e}", status_spill.path().display())));
                    let status_path = out.join("status.jsonl");
                    let existing = std::fs::read_to_string(&status_path).unwrap_or_default();
                    let mut combined = String::with_capacity(ws_status_lines.len() + existing.len());
                    combined.push_str(&ws_status_lines);
                    combined.push_str(&existing);
                    let tmp = out.join(format!("status.jsonl.tmp.{}", unique_suffix()));
                    std::fs::write(&tmp, combined).unwrap_or_else(|e| fail(&format!("{}: {e}", tmp.display())));
                    std::fs::rename(&tmp, &status_path).unwrap_or_else(|e| fail(&format!("{}: {e}", status_path.display())));
                }
            }
            // The modules the build took from the user's cache, which it lists only when verbose.
            let cached = std::fs::read_to_string(out.join("status.jsonl")).map_or(0, |text| text.lines().filter(|l| l.contains("\"cached\":true")).count());
            if cached > 0 && !cfg.is_verbose() {
                let built = unbuilt_len.saturating_sub(cached);
                log_line(cfg, &format!("{cached} {} cached, {built} built", if cached == 1 { "module" } else { "modules" }));
            }
            for m in own_failed {
                if !dep_failed.contains(&m) {
                    dep_failed.push(m);
                }
            }
            dep_failed
        }
    }

    /// Resolve up-to-date stock `.olean` paths ([`Workspace::stock_oleans`]) for eligible unbuilt modules.
    fn compute_plan_oleans(
        &self,
        modules: &[&crate::build::plan::Module],
        cached: &rustc_hash::FxHashSet<&str>,
        cfg: BuildCfg,
    ) -> rustc_hash::FxHashMap<String, PathBuf> {
        let oleans = if cfg.no_olean {
            Default::default()
        } else {
            // Never convert a prebuilt stock `.olean` for a module with ad-hoc CLI overrides
            // (`rawLean`, `-D`, or stripped `weakLeanArgs`): stock's `.olean` was built under Lake's defaults and would bypass them.
            let eligible: Vec<_> = modules.iter().copied().filter(|m| !m.is_ad_hoc_override()).collect();
            self.stock_oleans(&eligible, cached, cfg)
        };
        if !oleans.is_empty() {
            // Each conversion is checked by leap's kernel and kept in the user's cache: the first build over existing
            // `.olean` files takes a while once.
            let n = oleans.len();
            let noun = if n == 1 { "module" } else { "modules" };
            log_progress(cfg, &format!("Converting {n} {noun} from stock .olean files (each checked by leap's kernel; one-time in this workspace)..."));
        }
        oleans
    }

    /// Write a per-invocation run plan file from this caller's in-memory `plan`, `cfg` flags (`leapOnly`, `oleanOnly`),
    /// embedded `native_files`, and `oleans`, without reading or mutating any shared `.lake/leap/plan.json`.
    /// When `trim` is `Some((present, ws_covered, native_keys))` (workspace builds with no stock `.olean` conversions),
    /// omits modules already provided by `build_base` and embeds precomputed transitive native fingerprints for the kept
    /// modules so the child supervisor and worker do not serialize/deserialize thousands of already-built modules.
    #[allow(clippy::type_complexity)]
    fn write_run_plan(
        &self,
        plan: &Plan,
        native_files: Vec<crate::build::plan::NativeFile>,
        oleans: &rustc_hash::FxHashMap<String, PathBuf>,
        trim: Option<(
            &rustc_hash::FxHashSet<&str>,
            &rustc_hash::FxHashSet<String>,
            &std::collections::HashMap<String, String>,
        )>,
        cfg: BuildCfg,
    ) -> TempPath {
        let (run_plan, kept_native_keys, precompiled_deps) = if let Some((present, ws_covered, native_keys)) = trim {
            let mut modules = Vec::new();
            let mut precompiled_deps = Vec::new();
            for m in &plan.modules {
                if present.contains(m.name.as_str()) || ws_covered.contains(m.name.as_str()) {
                    if m.precompile {
                        precompiled_deps.push(m.name.clone());
                    }
                    continue;
                }
                let mut m = m.clone();
                m.olean = None;
                modules.push(m);
            }
            let kept_keys: std::collections::HashMap<String, String> = modules
                .iter()
                .filter_map(|m| native_keys.get(&m.name).map(|v| (m.name.clone(), v.clone())))
                .collect();
            let trimmed = Plan {
                root: plan.root.clone(),
                targets: plan.targets.clone(),
                modules,
                env: plan.env.clone(),
                natives: plan.natives.clone(),
                leap_only: cfg.no_olean,
                olean_only: cfg.olean_only,
                custom_targets: plan.custom_targets.clone(),
                elab_only_targets: plan.elab_only_targets.clone(),
                native_files: Some(native_files),
                root_lean_options: plan.root_lean_options.clone(),
                root_lean_args: plan.root_lean_args.clone(),
                more_global_server_args: plan.more_global_server_args.clone(),
                root_server_options: plan.root_server_options.clone(),
                source_hash: None,
            };
            (trimmed, Some(kept_keys), precompiled_deps)
        } else {
            let mut full = plan.clone();
            full.leap_only = cfg.no_olean;
            full.olean_only = cfg.olean_only;
            full.native_files = Some(native_files);
            full.source_hash = None;
            for m in &mut full.modules {
                m.olean = oleans.get(&m.name).cloned();
            }
            (full, None, Vec::new())
        };
        let path = self.state.join(format!("plan-run-{}.bin", unique_suffix()));
        let guard = TempPath::new(path.clone());
        let bytes = run_plan.to_run_bin(kept_native_keys.as_ref(), &precompiled_deps);
        std::fs::write(&path, bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        guard
    }

    fn has_lake_build(&self) -> bool {
        self.dir.join(".lake/build").is_dir()
            || std::fs::read_dir(self.dir.join(".lake/packages"))
                .into_iter()
                .flatten()
                .flatten()
                .any(|p| p.path().join(".lake/build").is_dir())
    }

    /// The `.olean` files of stock's build of `modules` that Lake's build takes as they are: its no-build check of their
    /// artifacts (`LakeOptions`' `stock`) under stock Lean's githash ([`STOCK_GITHASH`]), by module, of those the user's
    /// cache lacks (`cached`) whose sources Lake's build saw as they are ([`lake_fresh`]). The check reads the traces of
    /// the modules' whole import closure, so a build with none such skips it: a workspace's own modules over a Mathlib
    /// from leap's cache, or an edit over modules the cache has.
    fn stock_oleans(&self, modules: &[&crate::build::plan::Module], cached: &rustc_hash::FxHashSet<&str>, cfg: BuildCfg) -> rustc_hash::FxHashMap<String, PathBuf> {
        let uncached: Vec<&crate::build::plan::Module> = modules
            .iter()
            .copied()
            .filter(|m| !cached.contains(m.name.as_str()))
            .collect();
        let inline_stock = self.inline_stock.borrow_mut().take();
        if uncached.is_empty() || !self.has_lake_build() { return Default::default(); }
        if let Some(mut map) = inline_stock {
            let wanted: rustc_hash::FxHashSet<&str> = uncached.iter().map(|m| m.name.as_str()).collect();
            map.retain(|k, _| wanted.contains(k.as_str()));
            return map;
        }
        let fresh = lake_fresh_for(modules, &uncached);
        let modules: Vec<&crate::build::plan::Module> = uncached
            .into_iter()
            .filter(|m| fresh.contains(m.name.as_str()))
            .collect();
        if modules.is_empty() { return Default::default(); }
        let tag = unique_suffix();
        let list = self.state.join(format!("stock-modules-{tag}.txt"));
        let out = self.state.join(format!("stock-oleans-{tag}.json"));
        let _list_guard = TempPath::new(list.clone());
        let _out_guard = TempPath::new(out.clone());
        let names: String = modules.iter().map(|m| format!("{}\n", m.name)).collect();
        std::fs::write(&list, names).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        let _ = std::fs::remove_file(&out);
        let leap = std::env::current_exe().expect("this executable");
        let res = resolver(&self.base);
        let args = [String::from("stock"), list.display().to_string(), out.display().to_string(), self.prefix.display().to_string(),
            String::from(STOCK_GITHASH)];
        let mut env = resolver_given(&res, &self.base).to_vec();
        env.push(("LAKE_NO_CACHE", "1".into()));
        let (code, _, output) = run_resolver(&res, &args, &leap, &self.dir, &env);
        if code != 0 {
            // Stock's builds are taken when Lake can tell they are up to date; otherwise the modules build from source.
            log_warn(cfg, &format!("warning: the check of stock's .olean files failed: {}", String::from_utf8_lossy(&output).trim()));
            return Default::default();
        }
        let text = std::fs::read_to_string(&out).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())));
        serde_json::from_str(&text).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())))
    }

    /// Read-only stock `.olean` freshness check for `modules`, cached under `.lake/leap/stock-check/` by
    /// `plan_cache` observations (including C sources and lakefiles observed by `LakeOptions stock` under
    /// `noBuild := true`). Used by LSP `never` to validate unverified-native `Origin::StandIn` artifacts
    /// without running any compiler or polluting `.lake/leap/` with temporary files.
    fn check_stock_oleans_cached(
        &self,
        modules: &[&crate::build::plan::Module],
    ) -> Option<rustc_hash::FxHashMap<String, PathBuf>> {
        if !self.has_lake_build() || modules.is_empty() {
            return Some(Default::default());
        }
        if !program_set_cached(&self.base, "resolver", "LakeOptions", LAKE_OPTIONS) {
            return None;
        }
        let leap = std::env::current_exe().ok()?;
        let res = resolver(&self.base);
        let mut names: Vec<String> = modules.iter().map(|m| m.name.clone()).collect();
        names.sort();
        names.dedup();
        let mut given = resolver_given(&res, &self.base).to_vec();
        given.push(("LAKE_NO_CACHE", "1".into()));
        let mut key_parts = Vec::with_capacity(names.len() + 1);
        key_parts.push(String::from(STOCK_GITHASH));
        key_parts.extend(names.iter().cloned());
        let entry = self
            .state
            .join("stock-check")
            .join(plan_cache::key(&res, &leap, &self.dir, &self.prefix, &key_parts));
        if let Some(bytes) = plan_cache::lookup_value(&entry, &given)
            && let Ok(rows) = serde_json::from_slice::<rustc_hash::FxHashMap<String, PathBuf>>(&bytes)
        {
            return Some(rows);
        }
        let temp = TempDir::new("leap-stock-check");
        let list = temp.path().join("modules.txt");
        let out = temp.path().join("oleans.json");
        let out_tmp = PathBuf::from(format!("{}.tmp", out.display()));
        std::fs::write(&list, format!("{}\n", names.join("\n"))).ok()?;
        let args = [
            String::from("stock"),
            list.display().to_string(),
            out.display().to_string(),
            self.prefix.display().to_string(),
            String::from(STOCK_GITHASH),
        ];
        let (code, observed, _) = run_resolver(&res, &args, &leap, &self.dir, &given);
        if code != 0 {
            return None;
        }
        let bytes = std::fs::read(&out).ok()?;
        let rows: rustc_hash::FxHashMap<String, PathBuf> = serde_json::from_slice(&bytes).ok()?;
        if let Some(mut obs) = observed
            && plan_cache::can_cache(&obs)
        {
            Self::strip_observed_paths(&mut obs, &[list.as_path(), out.as_path(), out_tmp.as_path(), temp.path()]);
            Self::strip_observed_prefix(&mut obs, &self.lake_config_dir());
            if let Some(snap) = plan_cache::snapshot_from_observed(&obs, &given) {
                obs.clear_captured();
                let _ = plan_cache::store_value_snapshot(&entry, &bytes, &obs, &snap);
            }
        }
        Some(rows)
    }

    /// Read-only Lake check (`LakeOptions natives-check`, `noBuild := true`) of whether each `(package, library)` in
    /// `libs` is up to date with its sources, Lakefiles (`moreLinkObjs`/`moreLinkLibs`/`extern_lib`), and dependency
    /// packages. Cached per library under `.lake/leap/natives-check/` by `plan_cache` observations so subset sibling
    /// switches and single-file plans hit in <1ms without spawning Lake, while any C source or lakefile edit
    /// immediately invalidates the cache without running any compiler.
    fn check_natives_up_to_date_for(
        &self,
        libs: &[&crate::build::plan::Natives],
        cached_only: bool,
    ) -> Option<Vec<CheckedNative>> {
        if libs.is_empty() {
            return Some(Vec::new());
        }
        // Read-only: never create or mutate `.lake/leap/bin/lean` or headers here. If the Lake sysroot does not
        // exist yet, no leap native build has populated it, so fail closed.
        let bin = self.state.join("bin");
        if !bin.join("lean").exists() {
            return None;
        }
        if !program_set_cached(&self.base, "resolver", "LakeOptions", LAKE_OPTIONS) {
            return None;
        }
        let leap = std::env::current_exe().ok()?;
        let res = resolver(&self.base);
        let githash = resolver_githash(&res);
        let given = self.native_check_given(&res);
        let mut deduped: Vec<&crate::build::plan::Natives> = Vec::with_capacity(libs.len());
        let mut seen = rustc_hash::FxHashSet::default();
        for &n in libs {
            if seen.insert((n.package.as_str(), n.library.as_str())) {
                deduped.push(n);
            }
        }
        deduped.sort_unstable_by(|a, b| (a.package.as_str(), a.library.as_str()).cmp(&(b.package.as_str(), b.library.as_str())));

        let mut found: Vec<CheckedNative> = Vec::new();
        let mut missing: Vec<&crate::build::plan::Natives> = Vec::new();
        // Partition cache lookups by `standalone` package so standalone and full-workspace `ws_obs` never mix;
        // if a standalone package misses its dedicated entry, also consult the workspace-wide entry (which
        // holds rows from multi-package `natives` runs).
        let ws_entry = Self::native_check_entry_in(&self.state, &res, &leap, &self.dir, &self.prefix);
        let mut groups: Vec<(Option<&crate::build::plan::StandaloneNativePkg>, Vec<&crate::build::plan::Natives>)> = Vec::new();
        for n in deduped {
            let pkg = n.standalone.as_ref().filter(|p| p.dir.is_dir());
            if let Some((_, list)) = groups.iter_mut().find(|(p, _)| *p == pkg) {
                list.push(n);
            } else {
                groups.push((pkg, vec![n]));
            }
        }
        for (pkg, group) in groups {
            let entry = Self::native_check_entry_for(&self.state, &res, &leap, &self.dir, &self.prefix, pkg);
            let spec_keys: Vec<String> = group.iter().map(|n| format!("{} {}", n.package, n.library)).collect();
            let key_refs: Vec<&str> = spec_keys.iter().map(String::as_str).collect();
            let cached: std::collections::HashMap<String, Vec<u8>> =
                plan_cache::lookup_keyed_values(&entry, &key_refs, &given).into_iter().collect();
            let mut unresolved: Vec<(&crate::build::plan::Natives, String)> = Vec::new();
            for (n, key) in group.into_iter().zip(spec_keys) {
                if let Some(bytes) = cached.get(&key)
                    && let Ok(row) = serde_json::from_slice::<CheckedNative>(bytes)
                    && row.up_to_date
                    && row.package == n.package
                    && row.library == n.library
                {
                    found.push(row);
                } else {
                    unresolved.push((n, key));
                }
            }
            if pkg.is_some() && !unresolved.is_empty() {
                let fb_refs: Vec<&str> = unresolved.iter().map(|(_, k)| k.as_str()).collect();
                let fb: std::collections::HashMap<String, Vec<u8>> =
                    plan_cache::lookup_keyed_values(&ws_entry, &fb_refs, &given).into_iter().collect();
                for (n, key) in unresolved {
                    if let Some(bytes) = fb.get(&key)
                        && let Ok(row) = serde_json::from_slice::<CheckedNative>(bytes)
                        && row.up_to_date
                        && row.package == n.package
                        && row.library == n.library
                    {
                        found.push(row);
                    } else {
                        missing.push(n);
                    }
                }
            } else {
                missing.extend(unresolved.into_iter().map(|(n, _)| n));
            }
        }
        if missing.is_empty() || cached_only {
            return Some(found);
        }
        let mut standalone = Self::single_standalone_pkg(&missing);
        let missing_lines: Vec<String> = missing.iter().map(|n| format!("{} {}", n.package, n.library)).collect();
        let tag = unique_suffix();
        let list = self.state.join(format!("natives-check-list-{tag}.txt"));
        let out = self.state.join(format!("natives-check-out-{tag}.json"));
        let out_tmp = PathBuf::from(format!("{}.tmp", out.display()));
        let ready = PathBuf::from(format!("{}.ready", out.display()));
        let ready_tmp = PathBuf::from(format!("{}.ready.tmp", out.display()));
        let sep = PathBuf::from(format!("{}.sep", out.display()));
        let sep_tmp = PathBuf::from(format!("{}.sep.tmp", out.display()));
        let after_obs_path = self.state.join(format!("natives-check-after-obs-{tag}.json"));
        let _list_guard = TempPath::new(list.clone());
        let _out_guard = TempPath::new(out.clone());
        let _out_tmp_guard = TempPath::new(out_tmp.clone());
        let _ready_guard = TempPath::new(ready.clone());
        let _ready_tmp_guard = TempPath::new(ready_tmp.clone());
        let _sep_guard = TempPath::new(sep.clone());
        let _sep_tmp_guard = TempPath::new(sep_tmp.clone());
        let _after_obs_guard = TempPath::new(after_obs_path.clone());
        std::fs::write(&list, format!("{}\n", missing_lines.join("\n"))).ok()?;
        let ready_abs = std::path::absolute(&ready).unwrap_or_else(|_| ready.clone());
        let sep_abs = std::path::absolute(&sep).unwrap_or_else(|_| sep.clone());
        let after_obs_abs = std::path::absolute(&after_obs_path).unwrap_or_else(|_| after_obs_path.clone());
        let mut base_env = given.to_vec();
        base_env.push(("LEAP_OBSERVED_UNTIL", ready_abs.display().to_string()));
        base_env.push(("LEAP_OBSERVED_AFTER_RENAME", ready_abs.display().to_string()));
        base_env.push(("LEAP_OBSERVED_AFTER_SEP", sep_abs.display().to_string()));
        base_env.push(("LEAP_OBSERVED_AFTER_OUT", after_obs_abs.display().to_string()));
        let (code, observed) = loop {
            for f in [&out, &out_tmp, &ready, &ready_tmp, &sep, &sep_tmp, &after_obs_path] {
                let _ = std::fs::remove_file(f);
            }
            let mut run_env = base_env.clone();
            let args: Vec<String> = if let Some(pkg) = standalone {
                let pkg_cfg_dir = self.standalone_lake_config_dir(pkg);
                if pkg.rel_config_file.ends_with(".lean") {
                    self.seed_standalone_lake_config(&githash, &pkg.dir.join(&pkg.rel_config_file), &pkg.lake_opts, &pkg_cfg_dir);
                }
                run_env.push(("LEAP_LAKE_CONFIG_TO", pkg_cfg_dir.display().to_string()));
                let opts_json = serde_json::to_string(&pkg.lake_opts).ok()?;
                vec![
                    String::from("pkg-natives-check"),
                    pkg.dir.display().to_string(),
                    pkg.rel_config_file.clone(),
                    opts_json,
                    list.display().to_string(),
                    out.display().to_string(),
                    self.prefix.display().to_string(),
                    self.state.display().to_string(),
                ]
            } else {
                self.seed_lake_configs(&githash);
                vec![
                    String::from("natives-check"),
                    list.display().to_string(),
                    out.display().to_string(),
                    self.prefix.display().to_string(),
                    self.state.display().to_string(),
                ]
            };
            let (code, observed, _) = run_resolver(&res, &args, &leap, &self.dir, &run_env);
            if code != 0 && standalone.is_some() {
                standalone = None;
                continue;
            }
            break (code, observed);
        };
        if code != 0 {
            return (!found.is_empty()).then_some(found);
        }
        let entry = Self::native_check_entry_for(&self.state, &res, &leap, &self.dir, &self.prefix, standalone);
        let bytes = std::fs::read(&out).ok()?;
        let fresh_rows: Vec<CheckedNative> = serde_json::from_slice(&bytes).ok()?;
        if let Some(mut ws_obs) = observed
            && let Ok(after_bytes) = std::fs::read(&after_obs_path)
            && let Ok(after_segs) = serde_json::from_slice::<Vec<lean_rt::prims::io::Observed>>(&after_bytes)
            && fresh_rows.len() == after_segs.len()
        {
            let strip_refs = [
                list.as_path(),
                out.as_path(),
                out_tmp.as_path(),
                ready.as_path(),
                ready_tmp.as_path(),
                sep.as_path(),
                sep_tmp.as_path(),
                after_obs_path.as_path(),
            ];
            let standalone_cfg_root = self.standalone_lake_config_root();
            Self::strip_observed_paths(&mut ws_obs, &strip_refs);
            Self::strip_observed_prefix(&mut ws_obs, &self.lake_config_dir());
            Self::strip_observed_prefix(&mut ws_obs, &standalone_cfg_root);
            if plan_cache::can_cache(&ws_obs)
                && let Some(base_snap) = plan_cache::snapshot_from_observed(&ws_obs, &given)
            {
                ws_obs.clear_captured();
                let mut rows: Vec<(CheckedNative, lean_rt::prims::io::Observed, plan_cache::Snapshot)> =
                    Vec::with_capacity(fresh_rows.len());
                for (row, mut lib_obs) in fresh_rows.iter().cloned().zip(after_segs) {
                    Self::strip_observed_paths(&mut lib_obs, &strip_refs);
                    Self::strip_observed_prefix(&mut lib_obs, &self.lake_config_dir());
                    Self::strip_observed_prefix(&mut lib_obs, &standalone_cfg_root);
                    if row.up_to_date
                        && plan_cache::can_cache(&lib_obs)
                        && let Some(lib_snap) = plan_cache::snapshot_from_observed(&lib_obs, &given)
                    {
                        lib_obs.clear_captured();
                        rows.push((row, lib_obs, lib_snap));
                    }
                }
                Self::store_native_check_snapshots(&entry, &ws_obs, &base_snap, &rows);
            }
        }
        found.extend(fresh_rows);
        Some(found)
    }

    /// Already-built, verified native mappings in `.lake/leap/natives.json` matching `plan.natives` whose linked
    /// `.so` files, recorded input stamps, Lake `noBuild` freshness (`c/add.c`, `lakefile.lean`, dependency C sources),
    /// and exact resolved link input path lists all hold. Never builds natives and never panics when absent or stale.
    fn available_natives(&self, plan: &Plan) -> (Vec<crate::build::plan::NativeFile>, rustc_hash::FxHashSet<(String, String)>) {
        self.available_natives_inner(plan, false)
    }

    fn available_natives_inner(
        &self,
        plan: &Plan,
        cached_only: bool,
    ) -> (Vec<crate::build::plan::NativeFile>, rustc_hash::FxHashSet<(String, String)>) {
        if plan.natives.is_empty() {
            return (Vec::new(), Default::default());
        }
        let path = self.state.join("natives.json");
        let rows: Vec<crate::build::plan::NativeFile> = {
            let Ok(_lock) = lock_file(&self.state.join(".natives.lock"), false) else {
                return (Vec::new(), Default::default());
            };
            let Ok(text) = std::fs::read_to_string(&path) else {
                return (Vec::new(), Default::default());
            };
            let Ok(rows) = serde_json::from_str::<Vec<crate::build::plan::NativeFile>>(&text) else {
                return (Vec::new(), Default::default());
            };
            rows
        };
        let (candidates, _) = plan.match_native_rows(&rows);
        let fresh_candidates: Vec<crate::build::plan::NativeFile> =
            candidates.into_iter().filter(|r| r.is_fresh()).collect();
        if fresh_candidates.is_empty() {
            return (Vec::new(), Default::default());
        }
        let candidate_specs: Vec<&crate::build::plan::Natives> = fresh_candidates
            .iter()
            .filter_map(|r| plan.natives.iter().find(|n| n.package == r.package && n.library == r.library))
            .collect();
        let Some(checked) = self.check_natives_up_to_date_for(&candidate_specs, cached_only) else {
            return (Vec::new(), Default::default());
        };
        let mut matched = Vec::new();
        let mut verified = rustc_hash::FxHashSet::default();
        for row in fresh_candidates {
            let Some(c) = checked.iter().find(|c| c.package == row.package && c.library == row.library && c.up_to_date) else {
                continue;
            };
            let expected_inputs: Vec<PathBuf> = c
                .objects
                .iter()
                .chain(&c.libraries)
                .map(|p| self.dir.join(p))
                .collect();
            if row.matches_input_paths(&expected_inputs) {
                verified.insert((row.package.clone(), row.library.clone()));
                matched.push(row);
            }
        }
        (matched, verified)
    }

    /// The native inputs of the plan's libraries that take more than their modules ([`Plan::natives`]), reusing
    /// already-verified libraries from `.lake/leap/natives.json` + per-library `natives-check` cache and building
    /// only the unverified subset via Lake (`LakeOptions natives`), linking coherently into one shared library per
    /// library and merging results into `.lake/leap/natives.json`.
    fn natives(&self, plan: &Plan, cfg: BuildCfg) -> Vec<crate::build::plan::NativeFile> {
        if plan.natives.is_empty() {
            return Vec::new();
        }
        let inline = self.inline_natives.borrow_mut().take();
        let has_inline_for = |n: &crate::build::plan::Natives| {
            inline.as_ref().is_some_and(|rows| {
                rows.iter().any(|b| {
                    b.package == n.package
                        && b.library == n.library
                        && b.objects.iter().chain(&b.libraries).all(|f| self.dir.join(f).is_file())
                })
            })
        };
        let (avail, verified) = if cfg.reconfigure {
            (Vec::new(), rustc_hash::FxHashSet::default())
        } else {
            self.available_natives_inner(plan, true)
        };
        let mut inline_targets: Vec<&crate::build::plan::Natives> = Vec::new();
        let mut to_build: Vec<&crate::build::plan::Natives> = Vec::new();
        for n in &plan.natives {
            if has_inline_for(n) {
                inline_targets.push(n);
            } else if !cfg.reconfigure && verified.contains(&(n.package.clone(), n.library.clone())) {
                // Reused directly from `avail` without spawning Lake or relinking.
            } else {
                to_build.push(n);
            }
        }
        let mut resolved: std::collections::HashMap<(String, String), crate::build::plan::NativeFile> = avail
            .into_iter()
            .map(|r| ((r.package.clone(), r.library.clone()), r))
            .collect();
        if !inline_targets.is_empty()
            && let Some(rows) = inline.as_deref()
        {
            for r in self.link_natives_of_targets(&inline_targets, rows) {
                resolved.insert((r.package.clone(), r.library.clone()), r);
            }
        }
        if !to_build.is_empty() {
            log_progress(cfg, "Building native libraries...");
            let built = self.build_natives(&to_build, cfg);
            for r in self.link_natives_of_targets(&to_build, &built) {
                resolved.insert((r.package.clone(), r.library.clone()), r);
            }
        }
        plan.natives
            .iter()
            .map(|n| {
                resolved
                    .remove(&(n.package.clone(), n.library.clone()))
                    .unwrap_or_else(|| fail(&format!("missing native mapping for {} {}", n.package, n.library)))
            })
            .collect()
    }

    /// Prepare a Lake sysroot under `.lake/leap` (`bin/lean` -> leap, `include/lean` headers) atomically and return
    /// the augmented `PATH` for Lake build steps (`build_natives`, `custom_targets`).
    fn prepare_lake_sysroot(&self, leap: &Path) -> (&Path, String) {
        let sysroot = &self.state;
        let bin = sysroot.join("bin");
        std::fs::create_dir_all(&bin).unwrap_or_else(|e| fail(&format!("{}: {e}", bin.display())));
        let lean = bin.join("lean");
        if std::fs::read_link(&lean).ok().as_deref() != Some(leap) {
            let tmp_link = bin.join(format!("lean.tmp-{}", unique_suffix()));
            let _ = std::fs::remove_file(&tmp_link);
            std::os::unix::fs::symlink(leap, &tmp_link).unwrap_or_else(|e| fail(&format!("{}: {e}", tmp_link.display())));
            std::fs::rename(&tmp_link, &lean).unwrap_or_else(|e| {
                let _ = std::fs::remove_file(&tmp_link);
                fail(&format!("{}: {e}", lean.display()))
            });
        }
        let include = sysroot.join("include/lean");
        std::fs::create_dir_all(&include).unwrap_or_else(|e| fail(&format!("{}: {e}", include.display())));
        for (name, text) in LEAN_HEADERS {
            // `version.h` names stock's x86-64 platform (`LEAN_PLATFORM_TARGET`): C code gets the host's.
            let text = &*text.replace("x86_64-unknown-linux-gnu", lean_rt::TARGET_TRIPLE);
            let dest = include.join(name);
            if std::fs::read_to_string(&dest).ok().as_deref() != Some(text) {
                write_atomic(&dest, text.as_bytes()).unwrap_or_else(|e| fail(&format!("{}: {e}", dest.display())));
            }
        }
        let search = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap_or_default());
        (sysroot, search)
    }

    /// The root package's `kind` driver (`test` or `lint`), as Lake resolves it (LakeOptions' `driver`).
    fn driver(&self, kind: &str) -> Driver {
        let out = self.state.join(format!("{kind}-driver-{}.json", unique_suffix()));
        let _out_guard = TempPath::new(out.clone());
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args = [String::from("driver"), kind.into(), out.display().to_string(), sysroot.display().to_string()];
        let res = resolver(&self.base);
        let mut env = resolver_given(&res, &self.base).to_vec();
        env.push(("LAKE_NO_CACHE", "1".into()));
        env.push(("PATH", search));
        let (code, _, output) = run_resolver(&res, &args, &leap, &self.dir, &env);
        if code != 0 {
            std::io::Write::write_all(&mut std::io::stderr(), format_resolver_output(&output).as_bytes()).expect("print the resolver's output");
            exit_clean(1);
        }
        serde_json::from_str(&std::fs::read_to_string(&out).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display()))))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())))
    }

    /// Run package `package`'s script `name` with the arguments `args`, as `lake test` and `lake lint` run a script
    /// driver: its exit status, its output printed as it runs.
    fn run_script(&self, package: &str, name: &str, args: &[String]) -> i32 {
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args: Vec<String> = ["script", package, name, &sysroot.display().to_string()].into_iter().map(String::from)
            .chain(args.iter().cloned()).collect();
        let res = resolver(&self.base);
        let mut env = resolver_given(&res, &self.base).to_vec();
        env.push(("LAKE_NO_CACHE", "1".into()));
        env.push(("PATH", search));
        run_resolver_live(&res, &args, &leap, &self.dir, &env)
    }

    /// Run any custom Lake `target` declarations requested directly (e.g. `leap build auditModules`).
    fn custom_targets(&self, plan: &Plan, cfg: BuildCfg) {
        if plan.custom_targets.is_empty() { return; }
        let list = self.state.join(format!("custom-targets-{}.txt", unique_suffix()));
        let _list_guard = TempPath::new(list.clone());
        let lines: String = plan.custom_targets.iter().map(|t| format!("{} {}\n", t.package, t.target)).collect();
        std::fs::write(&list, &lines).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args = [String::from("custom-targets"), list.display().to_string(), sysroot.display().to_string()];
        let res = resolver(&self.base);
        let mut env = resolver_given(&res, &self.base).to_vec();
        env.push(("LAKE_NO_CACHE", "1".into()));
        env.push(("PATH", search));
        let (code, _, output) = run_resolver(&res, &args, &leap, &self.dir, &env);
        if !output.is_empty() && (code != 0 || cfg.show_info()) {
            let formatted = format_resolver_output(&output);
            match cfg.stream {
                LogStream::Build if code == 0 => std::io::Write::write_all(&mut std::io::stdout(), formatted.as_bytes()).expect("print target output"),
                _ => std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes()).expect("print target output"),
            }
        }
        if code != 0 { exit_clean(1); }
    }

    /// Lake's build of the libraries in `targets` ([`Workspace::natives`]), using per-invocation temp files and
    /// immediately seeding per-library `.lake/leap/natives-check/` entries inline so the next edit or sibling switch
    /// avoids spawning a separate `LakeOptions natives-check` process.
    fn build_natives(&self, targets: &[&crate::build::plan::Natives], cfg: BuildCfg) -> Vec<BuiltNative> {
        let tag = unique_suffix();
        let list = self.state.join(format!("natives-list-{tag}.txt"));
        let built = self.state.join(format!("natives-built-{tag}.json"));
        let built_tmp = PathBuf::from(format!("{}.tmp", built.display()));
        let ready = PathBuf::from(format!("{}.ready", built.display()));
        let ready_tmp = PathBuf::from(format!("{}.ready.tmp", built.display()));
        let check_out = PathBuf::from(format!("{}.check", built.display()));
        let check_tmp = PathBuf::from(format!("{}.check.tmp", built.display()));
        let check_sep = PathBuf::from(format!("{}.sep", check_out.display()));
        let check_sep_tmp = PathBuf::from(format!("{}.sep.tmp", check_out.display()));
        let after_obs_path = self.state.join(format!("natives-after-obs-{tag}.json"));
        let _list_guard = TempPath::new(list.clone());
        let _built_guard = TempPath::new(built.clone());
        let _built_tmp_guard = TempPath::new(built_tmp.clone());
        let _built_env_start_guard = TempPath::new(PathBuf::from(format!("{}.env-start", built.display())));
        let _built_env_start_tmp_guard = TempPath::new(PathBuf::from(format!("{}.env-start.tmp", built.display())));
        let _ready_guard = TempPath::new(ready.clone());
        let _ready_tmp_guard = TempPath::new(ready_tmp.clone());
        let _check_guard = TempPath::new(check_out.clone());
        let _check_tmp_guard = TempPath::new(check_tmp.clone());
        let _check_sep_guard = TempPath::new(check_sep.clone());
        let _check_sep_tmp_guard = TempPath::new(check_sep_tmp.clone());
        let _after_obs_guard = TempPath::new(after_obs_path.clone());
        let lines: String = targets.iter().map(|n| format!("{} {}\n", n.package, n.library)).collect();
        std::fs::write(&list, &lines).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        // The Lean installation the resolver's Lake runs with (`loadWorkspaceHere`'s install path): `bin/lean`, leap, and
        // `include/lean`, Lean's C headers, which a package's `buildO` compiles against (`getLeanIncludeDir`), as stock's
        // toolchain has them.
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let _ = std::fs::remove_file(&built);
        let res = resolver(&self.base);
        let githash = resolver_githash(&res);
        let mut standalone = Self::single_standalone_pkg(targets);
        let ready_abs = std::path::absolute(&ready).unwrap_or_else(|_| ready.clone());
        let built_abs = std::path::absolute(&built).unwrap_or_else(|_| built.clone());
        let check_sep_abs = std::path::absolute(&check_sep).unwrap_or_else(|_| check_sep.clone());
        let after_obs_abs = std::path::absolute(&after_obs_path).unwrap_or_else(|_| after_obs_path.clone());
        let nc_given = self.native_check_given(&res);
        let mut base_env = nc_given.to_vec();
        base_env.push(("LEAP_OBSERVED_UNTIL", ready_abs.display().to_string()));
        base_env.push(("LEAP_OBSERVED_AFTER_RENAME", built_abs.display().to_string()));
        base_env.push(("LEAP_OBSERVED_AFTER_SEP", check_sep_abs.display().to_string()));
        base_env.push(("LEAP_OBSERVED_AFTER_OUT", after_obs_abs.display().to_string()));
        let env_start = PathBuf::from(format!("{}.env-start", built.display()));
        let env_start_tmp = PathBuf::from(format!("{}.env-start.tmp", built.display()));
        let env_start_abs = PathBuf::from(format!("{}.env-start", built_abs.display()));
        base_env.push(("LEAP_NATIVES_CHILD_ENV_START", env_start_abs.display().to_string()));
        base_env.push(("LEAP_NATIVES_CHILD_PATH", search));
        base_env.push(("LEAP_NATIVES_CHILD_NO_CACHE", "1".into()));
        base_env.push(("LEAP_NATIVES_CHILD_TOOLCHAIN", self.base.display().to_string()));
        let (code, observed, output, standalone_cfg_dir) = loop {
            for f in [
                &built,
                &built_tmp,
                &env_start,
                &env_start_tmp,
                &ready,
                &ready_tmp,
                &check_out,
                &check_tmp,
                &check_sep,
                &check_sep_tmp,
                &after_obs_path,
            ] {
                let _ = std::fs::remove_file(f);
            }
            let mut run_env = base_env.clone();
            let mut standalone_cfg_dir: Option<PathBuf> = None;
            let args: Vec<String> = if let Some(pkg) = standalone {
                let pkg_cfg_dir = self.standalone_lake_config_dir(pkg);
                if pkg.rel_config_file.ends_with(".lean") {
                    self.seed_standalone_lake_config(&githash, &pkg.dir.join(&pkg.rel_config_file), &pkg.lake_opts, &pkg_cfg_dir);
                }
                run_env.push(("LEAP_LAKE_CONFIG_TO", pkg_cfg_dir.display().to_string()));
                standalone_cfg_dir = Some(pkg_cfg_dir);
                let opts_json = serde_json::to_string(&pkg.lake_opts).expect("serialize standalone lakeOpts");
                vec![
                    String::from("pkg-natives"),
                    pkg.dir.display().to_string(),
                    pkg.rel_config_file.clone(),
                    opts_json,
                    list.display().to_string(),
                    built.display().to_string(),
                    self.prefix.display().to_string(),
                    sysroot.display().to_string(),
                ]
            } else {
                self.seed_lake_configs(&githash);
                vec![
                    String::from("natives"),
                    list.display().to_string(),
                    built.display().to_string(),
                    self.prefix.display().to_string(),
                    sysroot.display().to_string(),
                ]
            };
            let (code, observed, output) = run_resolver(&res, &args, &leap, &self.dir, &run_env);
            if code != 0 && standalone.is_some() {
                standalone = None;
                continue;
            }
            break (code, observed, output, standalone_cfg_dir);
        };
        drop(_built_env_start_guard);
        drop(_built_env_start_tmp_guard);
        if code == 0 {
            if let (Some(pkg), Some(cfg_dir)) = (standalone, standalone_cfg_dir.as_deref()) {
                if pkg.rel_config_file.ends_with(".lean") {
                    self.store_standalone_lake_config(&githash, &pkg.dir.join(&pkg.rel_config_file), cfg_dir);
                }
            } else {
                self.store_lake_configs(&githash);
            }
        }
        if !output.is_empty() && (code != 0 || cfg.show_info()) {
            let formatted = format_resolver_output(&output);
            match cfg.stream {
                LogStream::Build if code == 0 => std::io::Write::write_all(&mut std::io::stdout(), formatted.as_bytes()).expect("print the resolver's output"),
                _ => std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes()).expect("print the resolver's output"),
            }
        }
        if code != 0 { exit_clean(1); }
        if let Some(mut ws_obs) = observed
            && let Ok(nc_bytes) = std::fs::read(&check_out)
            && let Ok(nc_rows) = serde_json::from_slice::<Vec<CheckedNative>>(&nc_bytes)
            && let Ok(after_bytes) = std::fs::read(&after_obs_path)
            && let Ok(after_segs) = serde_json::from_slice::<Vec<lean_rt::prims::io::Observed>>(&after_bytes)
            && nc_rows.len() == after_segs.len()
        {
            let strip_refs = [
                list.as_path(),
                built.as_path(),
                built_tmp.as_path(),
                ready.as_path(),
                ready_tmp.as_path(),
                check_out.as_path(),
                check_tmp.as_path(),
                check_sep.as_path(),
                check_sep_tmp.as_path(),
                after_obs_path.as_path(),
            ];
            let standalone_cfg_root = self.standalone_lake_config_root();
            Self::strip_observed_paths(&mut ws_obs, &strip_refs);
            Self::strip_observed_prefix(&mut ws_obs, &self.lake_config_dir());
            Self::strip_observed_prefix(&mut ws_obs, &standalone_cfg_root);
            if plan_cache::can_cache(&ws_obs)
                && let Some(base_snap) = plan_cache::snapshot_from_observed(&ws_obs, &nc_given)
            {
                ws_obs.clear_captured();
                let mut rows: Vec<(CheckedNative, lean_rt::prims::io::Observed, plan_cache::Snapshot)> =
                    Vec::with_capacity(nc_rows.len());
                for (row, mut lib_obs) in nc_rows.into_iter().zip(after_segs) {
                    Self::strip_observed_paths(&mut lib_obs, &strip_refs);
                    Self::strip_observed_prefix(&mut lib_obs, &self.lake_config_dir());
                    Self::strip_observed_prefix(&mut lib_obs, &standalone_cfg_root);
                    if row.up_to_date
                        && plan_cache::can_cache(&lib_obs)
                        && let Some(lib_snap) = plan_cache::snapshot_from_observed(&lib_obs, &nc_given)
                    {
                        lib_obs.clear_captured();
                        rows.push((row, lib_obs, lib_snap));
                    }
                }
                let nc_entry = Self::native_check_entry_for(&self.state, &res, &leap, &self.dir, &self.prefix, standalone);
                Self::store_native_check_snapshots(&nc_entry, &ws_obs, &base_snap, &rows);
            }
        }
        serde_json::from_str(&std::fs::read_to_string(&built).unwrap_or_else(|e| fail(&format!("{}: {e}", built.display()))))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", built.display())))
    }

    /// Link each library in `targets` from `built` with coherent input verification through publication,
    /// atomically merge the resulting [`NativeFile`] rows into `.lake/leap/natives.json` keyed by `(package, library)`,
    /// and return those rows.
    fn link_natives_of_targets(
        &self,
        targets: &[&crate::build::plan::Natives],
        built: &[BuiltNative],
    ) -> Vec<crate::build::plan::NativeFile> {
        let rows: Vec<crate::build::plan::NativeFile> = targets.iter().map(|n| {
            let b = built.iter().find(|b| b.package == n.package && b.library == n.library)
                .unwrap_or_else(|| fail(&format!("the resolver built no natives of {} {}", n.package, n.library)));
            let objects: Vec<PathBuf> = b.objects.iter().map(|p| self.dir.join(p)).collect();
            let libraries: Vec<PathBuf> = b.libraries.iter().map(|p| self.dir.join(p)).collect();
            let (file, hash, inputs) = if !objects.is_empty() || !libraries.is_empty() {
                let (lib, hex, inputs) = link_natives(&objects, &libraries)
                    .unwrap_or_else(|e| fail(&format!("linking natives of {} {}: {e}", n.package, n.library)));
                (Some(lib), hex, inputs)
            } else {
                (None, String::new(), Vec::new())
            };
            crate::build::plan::NativeFile {
                package: n.package.clone(),
                library: n.library.clone(),
                modules: n.modules.clone(),
                file,
                hash,
                inputs,
            }
        }).collect();
        let path = self.state.join("natives.json");
        let _lock = lock_file(&self.state.join(".natives.lock"), true)
            .unwrap_or_else(|e| fail(&format!("{}: {e}", self.state.join(".natives.lock").display())));
        let mut persisted: Vec<crate::build::plan::NativeFile> = std::fs::read_to_string(&path)
            .ok()
            .and_then(|t| serde_json::from_str(&t).ok())
            .unwrap_or_default();
        // Drop legacy rows lacking `(package, library)` identity and merge this plan's fresh rows.
        persisted.retain(|r| !r.package.is_empty() && !r.library.is_empty() && r.is_fresh());
        for row in &rows {
            if let Some(slot) = persisted.iter_mut().find(|r| r.package == row.package && r.library == row.library) {
                *slot = row.clone();
            } else {
                persisted.push(row.clone());
            }
        }
        let bytes = serde_json::to_vec(&persisted).expect("serialize natives.json");
        write_atomic(&path, &bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        rows
    }

    /// `built`, the modules the build made, then those of the workspace's earlier set that it did not make and that
    /// are still over `base` with the same artifacts of their imports: a module built before stays importable, as the
    /// `.olean` files of Lake's earlier builds do.
    fn with_earlier(&self, base: &crate::build::deps::DependencySet, built: Vec<(String, crate::artifact::Hash)>)
        -> Vec<(String, crate::artifact::Hash)>
    {
        let set = self.set();
        // A set a leap of another artifact format wrote has nothing this one imports.
        if !crate::build::deps::DependencySet::is_complete(&set) { return built; }
        let n = base.modules.len();
        // Check `modules.txt` before deserializing `set-index.bin`: if the earlier set's base prefix
        // differs, or `built` already covers every module past the base prefix, nothing carries forward.
        if let Ok(manifest) = std::fs::read_to_string(set.join("modules.txt")) {
            let mut lines = manifest.lines();
            let mut base_matches = true;
            for b in &base.modules {
                let Some(line) = lines.next() else { base_matches = false; break; };
                let Some((name, hex_hash)) = line.split_once(' ') else { base_matches = false; break; };
                if name != b.header.module || crate::artifact::of_hex(hex_hash).ok() != Some(b.hash) {
                    base_matches = false;
                    break;
                }
            }
            if !base_matches {
                return built;
            }
            let built_names: rustc_hash::FxHashSet<&str> = built.iter().map(|(m, _)| m.as_str()).collect();
            let mut has_uncovered = false;
            for line in lines {
                if let Some((name, _)) = line.split_once(' ')
                    && !built_names.contains(name)
                {
                    has_uncovered = true;
                    break;
                }
            }
            if !has_uncovered {
                return built;
            }
        }
        let earlier = crate::build::deps::DependencySet::load(&set);
        if earlier.modules.len() < n || earlier.modules[..n].iter().zip(&base.modules).any(|(a, b)| a.hash != b.hash) {
            return built;
        }
        let earlier_ws: Vec<(&crate::artifact::Header, crate::artifact::Hash)> =
            earlier.modules[n..].iter().map(|m| (&m.header, m.hash)).collect();
        crate::build::deps::DependencySet::carry_forward_workspace_modules(
            base.modules.iter().map(|m| m.header.module.as_str()),
            base.toolchain_key(),
            &earlier_ws,
            built,
        )
    }

    /// `.lake/leap/dependencies.txt`: the modules of other packages the workspace's last plan took, a name a line, which
    /// each later plan takes as well while a module of the root package still imports them (`LakeOptions`' `plan`), so
    /// that the set of them, which the workspace's own modules build over ([`Workspace::dependency_set`]), stays the
    /// same when the targets change and follows the root package's imports.
    fn kept(&self) -> PathBuf {
        self.state.join("dependencies.txt")
    }

    /// [`Workspace::kept`] as the plan's dependency modules `dependencies`; written only when that changes it, as the
    /// plan cache observes the file.
    fn keep(&self, dependencies: &[&crate::build::plan::Module]) {
        let kept = self.kept();
        if let Some(written) = write_kept_dependencies(&kept, dependencies) {
            // The plan's resolver run read the list before it: the plan of the new list is the same plan, whose
            // dependency modules the list now names. Refresh only `kept` (and only if disk bytes and cached plan
            // still match ours) so concurrent edits to source imports, config, or `dependencies.txt` still invalidate.
            self.flush_plan_store();
            if let Some((entry, plan_hash)) = self.plan_entry.borrow().as_ref() {
                plan_cache::refresh_file(entry, &kept, &written, Some(plan_hash));
            }
        }
    }

    /// Prior dependency-set stand-in choices (`Origin::StandIn`) recorded by this workspace's last
    /// `.lake/leap/dependency-set.json` (falling back to `.lake/leap/set`).
    fn prior_dep_stand_ins(&self) -> rustc_hash::FxHashMap<String, crate::artifact::Hash> {
        #[derive(serde::Deserialize)]
        struct MemoSet {
            set: PathBuf,
        }
        let memo = self.state.join("dependency-set.json");
        if let Ok(bytes) = std::fs::read(&memo)
            && let Ok(m) = serde_json::from_slice::<MemoSet>(&bytes)
            && crate::build::deps::DependencySet::is_complete(&m.set)
        {
            return crate::build::deps::DependencySet::stand_in_hashes(&m.set);
        }
        crate::build::deps::DependencySet::stand_in_hashes(&self.set())
    }

    /// Prior stand-in choices (`Origin::StandIn`) for this workspace: `.lake/leap/set`, optionally overlaid with
    /// prior dependency-set stand-ins from `.lake/leap/dependency-set.json` when `include_deps` is true so a
    /// newer repacked dependency set takes precedence over an older workspace set.
    fn prior_stand_ins(&self, include_deps: bool) -> rustc_hash::FxHashMap<String, crate::artifact::Hash> {
        let mut out = crate::build::deps::DependencySet::stand_in_hashes(&self.set());
        if include_deps {
            let deps = self.prior_dep_stand_ins();
            if out.is_empty() {
                return deps;
            }
            out.extend(deps);
        }
        out
    }

    /// The set of the plan's modules outside the root package, the workspace's dependencies, over the base set, once
    /// the user's cache has each of them: in `~/.cache/leap/sets/KEY`, KEY its identity (`DependencySet::key`), which
    /// workspaces that share the same dependencies share. None while the cache lacks one of them, or when there are none.
    ///
    /// `.lake/leap/dependency-set.json` remembers the set with what decided it: the plan's dependency modules (names,
    /// files, settings, headers) and the stamps of their sources and of the files their elaboration read
    /// (`plan_cache::Stamp`); while those hold, the set is the remembered one, and the sources are not read again.
    fn dependency_set(
        &self,
        plan: &Plan,
        native_keys: &std::collections::HashMap<String, String>,
        leap_only: bool,
        check_stock_oleans: bool,
    ) -> Option<PackedDeps> {
        match self.dependency_set_match(plan, native_keys, leap_only, check_stock_oleans, false) {
            DependencySetMatch::Complete(packed) => Some(packed),
            DependencySetMatch::Partial { .. } | DependencySetMatch::None => None,
        }
    }

    fn dependency_set_match(
        &self,
        plan: &Plan,
        native_keys: &std::collections::HashMap<String, String>,
        leap_only: bool,
        check_stock_oleans: bool,
        allow_partial: bool,
    ) -> DependencySetMatch {
        // A baseline the workspace selected ([`Workspace::cache_get_baseline`]) is its set while it is there.
        if let Some(dir) = self.baseline_set(plan) {
            return DependencySetMatch::Complete(PackedDeps { dir, messages: Vec::new() });
        }
        if !plan.modules.iter().any(|m| m.package != plan.root) {
            return DependencySetMatch::None;
        }
        let memo = self.state.join("dependency-set.json");
        // An eviction from the user's store (`build::partial::evict`) takes back a module the set may hold.
        let evictions = crate::build::partial::evictions(&crate::elab::lean_meta::cache_dir());
        let has_external_override = plan
            .modules
            .iter()
            .any(|m| m.package != plan.root && m.is_ad_hoc_override());
        let fast_key = (!has_external_override)
            .then_some(plan.source_hash)
            .flatten()
            .map(|plan_hash| {
                dep_memo_fast_key(
                    &self.base,
                    leap_only,
                    check_stock_oleans,
                    crate::build::plan::synchronous_pass(),
                    &plan_hash,
                    native_keys,
                    evictions,
                )
            });
        #[derive(Clone, serde::Serialize, serde::Deserialize)]
        struct Memo {
            inputs: String,
            set: PathBuf,
            taken: i64,
            files: Vec<(PathBuf, crate::build::plan_cache::Stamp)>,
            #[serde(default)]
            lstats: Vec<crate::build::plan_cache::Stamp>,
            #[serde(default)]
            missing: Vec<PathBuf>,
            #[serde(default, skip_serializing_if = "Vec::is_empty")]
            messages: Vec<(String, String)>,
        }
        const DEP_MEMO_BIN_MAGIC: &[u8; 8] = b"LDSB0002";
        #[derive(serde::Serialize, serde::Deserialize)]
        struct MemoBin {
            json_stamp: crate::build::plan_cache::Stamp,
            fast_key: Option<[u8; 32]>,
            inputs: String,
            set: PathBuf,
            taken: i64,
            files: Vec<(PathBuf, crate::build::plan_cache::Stamp)>,
            lstats: Vec<crate::build::plan_cache::Stamp>,
            missing: Vec<PathBuf>,
            messages: Vec<(String, String)>,
        }
        let verify_fast_key_env = std::env::var_os("LEAP_VERIFY_DEP_MEMO_KEY");
        let verify_fast_key = cfg!(any(debug_assertions, test)) || verify_fast_key_env.is_some();
        let log_verify_fast_key = verify_fast_key_env.as_deref() == Some(std::ffi::OsStr::new("log"));
        let write_memo_bin = |json_path: &Path, memo: &Memo, fast_key: Option<[u8; 32]>| {
            if memo.files.len() < 64 && !verify_fast_key {
                return;
            }
            let Some(json_stamp) = crate::build::plan_cache::stamp(json_path) else { return };
            let bin_path = json_path.with_extension("bin");
            let bin = MemoBin {
                json_stamp,
                fast_key,
                inputs: memo.inputs.clone(),
                set: memo.set.clone(),
                taken: memo.taken,
                files: memo.files.clone(),
                lstats: memo.lstats.clone(),
                missing: memo.missing.clone(),
                messages: memo.messages.clone(),
            };
            if let Ok(body) = bincode::serialize(&bin) {
                let mut out = Vec::with_capacity(DEP_MEMO_BIN_MAGIC.len() + body.len());
                out.extend_from_slice(DEP_MEMO_BIN_MAGIC);
                out.extend_from_slice(&body);
                let _ = write_atomic(&bin_path, &out);
            }
        };
        let validate_memo_stamps = |set: &Path, taken: i64, files: &[(PathBuf, crate::build::plan_cache::Stamp)], lstats: &[crate::build::plan_cache::Stamp], missing: &[PathBuf]| -> bool {
            if !crate::build::deps::DependencySet::is_complete(set) {
                return false;
            }
            let missing_ok = if missing.len() <= 8 {
                missing.iter().all(|f| matches!(std::fs::metadata(f), Err(e) if e.kind() == std::io::ErrorKind::NotFound))
            } else {
                crate::build::par::all_indexed(missing.len(), |i| {
                    matches!(std::fs::metadata(&missing[i]), Err(e) if e.kind() == std::io::ErrorKind::NotFound)
                })
            };
            if !missing_ok {
                return false;
            }
            let has_lstats = lstats.len() == files.len();
            crate::build::par::all_indexed(files.len(), |i| {
                let (ref file, s) = files[i];
                if !s.settled(taken) {
                    return false;
                }
                if has_lstats {
                    let ls = lstats[i];
                    ls.settled(taken) && crate::build::plan_cache::file_stamps(file) == Some((ls, s))
                } else {
                    crate::build::plan_cache::stamp(file) == Some(s)
                }
            })
        };
        let read_memo_bin = |path: &Path| -> Option<MemoBin> {
            let bytes = std::fs::read(path.with_extension("bin")).ok()?;
            let json_stamp = crate::build::plan_cache::stamp(path)?;
            bytes
                .strip_prefix(DEP_MEMO_BIN_MAGIC)
                .and_then(|body| bincode::deserialize::<MemoBin>(body).ok())
                .filter(|b| b.json_stamp == json_stamp)
        };
        // Fast path: when `plan` came unmodified from a hashed plan payload and `dependency-set.bin`
        // records the same `(plan_hash, base, flags, native_keys, evictions)`, validate its stamps directly
        // without sorting every dependency module or hashing ~60k dependency imports.
        let mut prefetched_bin = read_memo_bin(&memo);
        let mut default_memo_failed_stamps = false;
        if let Some(fk) = fast_key
            && let Some(ref b) = prefetched_bin
            && b.fast_key == Some(fk)
        {
            if verify_fast_key {
                let expected = dep_memo_inputs(plan, &self.base, native_keys, leap_only, check_stock_oleans, evictions);
                assert_eq!(
                    b.inputs, expected,
                    "dependency-set fast_key hit diverged from full inputs (stale Plan::source_hash?)"
                );
                if log_verify_fast_key {
                    eprintln!("[verify-dep-memo-key] fast_key hit verified");
                }
            }
            if validate_memo_stamps(&b.set, b.taken, &b.files, &b.lstats, &b.missing) {
                let b = prefetched_bin.take().expect("checked above");
                return DependencySetMatch::Complete(PackedDeps { dir: b.set, messages: b.messages });
            }
            // Same memo file already failed stamp validation; skip re-validating it below.
            prefetched_bin = None;
            default_memo_failed_stamps = true;
        }
        let inputs = dep_memo_inputs(plan, &self.base, native_keys, leap_only, check_stock_oleans, evictions);
        let load_memo = |path: &Path, existing_bin: Option<MemoBin>| -> Option<PackedDeps> {
            let (m, from_bin, bin_fast_key) = if let Some(b) = existing_bin.or_else(|| read_memo_bin(path)) {
                let bfk = b.fast_key;
                (
                    Memo {
                        inputs: b.inputs,
                        set: b.set,
                        taken: b.taken,
                        files: b.files,
                        lstats: b.lstats,
                        missing: b.missing,
                        messages: b.messages,
                    },
                    true,
                    bfk,
                )
            } else {
                let m = std::fs::read(path).ok().and_then(|bytes| serde_json::from_slice::<Memo>(&bytes).ok())?;
                (m, false, None)
            };
            if m.inputs != inputs {
                return None;
            }
            let ok = validate_memo_stamps(&m.set, m.taken, &m.files, &m.lstats, &m.missing);
            if ok && (!from_bin || (fast_key.is_some() && bin_fast_key != fast_key)) {
                write_memo_bin(path, &m, fast_key);
            }
            ok.then_some(PackedDeps { dir: m.set, messages: m.messages })
        };
        let keyed_dir = self.state.join("dep-memos");
        let keyed_memo = keyed_dir.join(format!("{}.json", &inputs[..32]));
        let default_hit = if default_memo_failed_stamps {
            None
        } else {
            load_memo(&memo, prefetched_bin)
        };
        if let Some(packed) = default_hit.or_else(|| load_memo(&keyed_memo, None)) {
            return DependencySetMatch::Complete(packed);
        }
        let dependencies = plan.dependencies();
        let settings = plan.settings();
        let taken = crate::build::plan_cache::now();
        let base = load_set(&self.base);
        let cache = crate::build::user_cache::UserCache::open();
        let preferred_stand_ins = if leap_only {
            Default::default()
        } else {
            self.prior_dep_stand_ins()
        };
        let hits = cached_prefix(&cache, crate::build::deps::SetView::Full(&base), &dependencies, &settings, native_keys, &self.dir, None, leap_only, check_stock_oleans, false, &preferred_stand_ins);
        if hits.len() < dependencies.len() {
            if !allow_partial || hits.len() < PARTIAL_DEP_MIN_MODULES {
                return DependencySetMatch::None;
            }
            let dep_by_name: rustc_hash::FxHashMap<&str, &crate::build::plan::Module> =
                dependencies.iter().map(|m| (m.name.as_str(), *m)).collect();
            let partial_deps: Vec<&crate::build::plan::Module> =
                hits.iter().map(|(m, _, _, _)| dep_by_name[m.as_str()]).collect();
            let partial_entries: Vec<(String, crate::artifact::Hash, crate::build::user_cache::Entry)> =
                hits.into_iter().map(|(m, k, e, _)| (m, k, e)).collect();
            let covered: rustc_hash::FxHashSet<String> =
                partial_entries.iter().map(|(m, _, _)| m.clone()).collect();
            let sets_root = crate::elab::lean_meta::cache_dir().join("sets");
            let packed = pack_canonical_dependency_set_in(
                &sets_root,
                &base,
                &self.base.join("head.jsonl"),
                cache.store(),
                &partial_deps,
                &partial_entries,
            );
            return DependencySetMatch::Partial { packed, covered };
        }
        let entries: Vec<(String, crate::artifact::Hash, crate::build::user_cache::Entry)> =
            hits.into_iter().map(|(m, k, e, _)| (m, k, e)).collect();
        let mut seen_files: rustc_hash::FxHashSet<PathBuf> = Default::default();
        let mut files: Vec<PathBuf> = Vec::new();
        for p in dependencies
            .iter()
            .map(|m| m.file.clone())
            .chain(entries.iter().flat_map(|(_, _, e)| e.reads.iter().chain(&e.stock_files).cloned()))
        {
            if seen_files.insert(p.clone()) {
                files.push(p);
            }
        }
        let mut seen_missing: rustc_hash::FxHashSet<PathBuf> = Default::default();
        let mut missing: Vec<PathBuf> = Vec::new();
        for p in entries.iter().flat_map(|(_, _, e)| e.missing_reads.iter().cloned()) {
            if seen_missing.insert(p.clone()) {
                missing.push(p);
            }
        }
        let stamp_pairs: Option<Vec<(crate::build::plan_cache::Stamp, crate::build::plan_cache::Stamp)>> =
            crate::build::par::map(&files, |f| crate::build::plan_cache::file_stamps(f)).into_iter().collect();
        let sets_root = crate::elab::lean_meta::cache_dir().join("sets");
        let PackedDeps { dir, messages } = pack_canonical_dependency_set_in(
            &sets_root,
            &base,
            &self.base.join("head.jsonl"),
            cache.store(),
            &dependencies,
            &entries,
        );
        let has_any_override = plan.modules.iter().any(|m| m.is_ad_hoc_override());
        if !has_external_override
            && let Some(stamp_pairs) = stamp_pairs
        {
            let mut stat_files = Vec::with_capacity(files.len());
            let mut lstats = Vec::with_capacity(files.len());
            for (f, (ls, s)) in files.into_iter().zip(stamp_pairs) {
                stat_files.push((f, s));
                lstats.push(ls);
            }
            let m = Memo {
                inputs,
                set: dir.clone(),
                taken,
                files: stat_files,
                lstats,
                missing,
                messages: messages.clone(),
            };
            let bytes = serde_json::to_vec(&m).expect("the memo as JSON");
            // Preserve default `.lake/leap/dependency-set.json` byte-for-byte under CLI `-D` overrides;
            // still write the keyed memo under `.lake/leap/dep-memos/` when external inputs are unchanged.
            if !has_any_override {
                write_output(&memo, &bytes);
                write_memo_bin(&memo, &m, fast_key);
            }
            if write_atomic(&keyed_memo, &bytes).is_ok() {
                write_memo_bin(&keyed_memo, &m, fast_key);
                prune_dep_memos(&keyed_dir, &keyed_memo);
            }
        }
        DependencySetMatch::Complete(PackedDeps { dir, messages })
    }

    /// The release server's keys of the workspace's dependency packages that the root's manifest pins by git
    /// revision (`build::dependency_cache::key`), one archive each: the package with the most of the plan's modules
    /// first, those the plan has none of last, in the manifest's order.
    fn package_keys(&self, plan: &Plan) -> Vec<(String, crate::artifact::Hash)> {
        let read = |path: &Path| std::fs::read_to_string(path).ok();
        let Some(manifest) = read(&self.dir.join("lake-manifest.json")) else { return Vec::new() };
        let pins = crate::build::dependency_cache::pinned(&manifest).unwrap_or_default();
        let base = load_manifest(&self.base).key();
        let mut packages: Vec<&str> = packages_by_size(&plan.dependencies()).into_iter().map(|(p, _)| p).collect();
        for (name, _) in &pins {
            if !packages.contains(&name.as_str()) { packages.push(name); }
        }
        packages.into_iter().filter_map(|package| {
            let (_, rev) = pins.iter().find(|(name, _)| name == package)?;
            Some((package.to_string(), crate::build::dependency_cache::key(&base, package, rev, &self.own_pins(package))))
        }).collect()
    }

    /// The archives `leap cache get` fetches: the workspace's dependency packages' keys ([`Workspace::package_keys`]), a
    /// package after those it depends on, each with whether it is the package whose closure is the least to hold the
    /// workspace's whole dependency set, whose archive alone brings what a build derives from that set.
    fn archive_keys(&self, plan: &Plan) -> Vec<(String, crate::artifact::Hash, bool)> {
        let mut keys: Vec<(String, crate::artifact::Hash, std::collections::BTreeSet<String>)> = self.package_keys(plan).into_iter()
            .map(|(p, k)| { let closure = self.package_closure(plan, &p); (p, k, closure) }).collect();
        // A package's closure holds the closure of each package it depends on, and itself besides: it comes after them.
        keys.sort_by_key(|(_, _, closure)| closure.len());
        // The packages of the workspace's dependency set: the plan's, or, while it imports none, every package the
        // manifest pins, which a workspace importing its dependencies builds.
        let mut set: std::collections::BTreeSet<String> = plan.dependencies().iter().filter_map(|m| m.package.clone()).collect();
        if set.is_empty() { set = keys.iter().map(|(p, _, _)| p.clone()).collect(); }
        // The top package: the one whose closure holds the set and the fewest other packages (those its manifest pins and
        // the workspace imports none of, such as Mathlib's Cli), when no other's is as small.
        let covering: Vec<usize> = (0..keys.len()).filter(|&i| keys[i].2.is_superset(&set)).collect();
        let least = covering.iter().map(|&i| keys[i].2.len()).min();
        let tops: Vec<usize> = covering.into_iter().filter(|&i| Some(keys[i].2.len()) == least).collect();
        let top = (tops.len() == 1).then(|| tops[0]);
        keys.into_iter().enumerate().map(|(i, (p, k, _))| (p, k, Some(i) == top)).collect()
    }

    /// The dependency package `package` and the packages it depends on, transitively: those its own manifest pins and
    /// those whose modules the plan's modules of it import.
    fn package_closure(&self, plan: &Plan, package: &str) -> std::collections::BTreeSet<String> {
        let deps = plan.dependencies();
        let package_of: std::collections::HashMap<&str, &str> =
            deps.iter().filter_map(|m| Some((m.name.as_str(), m.package.as_deref()?))).collect();
        let mut imports: std::collections::HashMap<&str, std::collections::BTreeSet<&str>> = Default::default();
        for m in &deps {
            let Some(p) = m.package.as_deref() else { continue };
            imports.entry(p).or_default().extend(m.imports.iter().filter_map(|i| package_of.get(i.module.as_str()).copied()).filter(|&q| q != p));
        }
        let mut closure = std::collections::BTreeSet::new();
        let mut todo = vec![package.to_string()];
        while let Some(p) = todo.pop() {
            if !closure.insert(p.clone()) { continue; }
            todo.extend(self.own_pins(&p).into_iter().map(|(name, _)| name));
            todo.extend(imports.get(p.as_str()).into_iter().flatten().map(|q| q.to_string()));
        }
        closure
    }

    /// Admit the downloaded archives `downloads` ([`download_archives`]), a package's after those it depends on, each
    /// its artifacts of its package's modules alone and its index entries under the keys of those modules
    /// ([`Workspace::package_index_keys`]), saying what came: `Unpacked` when an archive came, `Had` when none did but the
    /// user's cache had one, `Missing` when none was there. An archive with an artifact of another module, or an entry
    /// under another key, is refused, with a warning.
    fn admit_archives(&self, plan: &Plan, native_keys: &std::collections::HashMap<String, String>,
        downloads: impl IntoIterator<Item = (String, crate::build::dependency_cache::Fetched)>, cfg: BuildCfg) -> crate::build::dependency_cache::Got
    {
        use crate::build::dependency_cache::{Fetched, Got};
        let cache = crate::elab::lean_meta::cache_dir();
        let mut got = Got::Missing;
        for (package, fetched) in downloads {
            match fetched {
                Fetched::Staged(mut staged) => {
                    // The package's default targets' plan, with its native libraries built, when the workspace's plan
                    // lacks modules the archive holds.
                    let mut whole = None;
                    let admitted = (|| -> Result<Got, String> {
                        let own_modules = |plan: &Plan| -> std::collections::HashSet<String> {
                            plan.dependencies().iter().filter(|m| m.package.as_deref() == Some(package.as_str())).map(|m| m.name.clone()).collect()
                        };
                        let mut own = own_modules(plan);
                        if staged.modules().any(|m| !own.contains(m)) {
                            let (all, _) = whole.get_or_insert_with(|| self.package_plan(&package, cfg));
                            own.extend(own_modules(all));
                        }
                        staged.admit_artifacts(&cache, |m| own.contains(m))?;
                        // A staging of the derived pack alone holds no entries to compute keys for.
                        let keys = if staged.index_keys().is_empty() { Default::default() } else {
                            self.package_index_keys(plan, native_keys, &package, &staged, &mut whole, cfg)
                        };
                        let got = staged.admit(&cache, &keys)?;
                        // What the build derived from the dependency set, of the top package, once the package is admitted:
                        // one that does not come leaves the package's admission as it is.
                        // The derived image is slim over this binary's toolchain image: a release bundles it, and a
                        // home of another binary makes it when it has none.
                        let home = PathBuf::from(std::env::var_os("HOME").unwrap_or_default());
                        match staged.admit_derived(&cache, |refs| self.reconstruct_set(plan, native_keys, &package, refs, cfg),
                            || toolchain_startup_snapshots(&self.base, &home)) {
                            Some(Ok(bytes)) => log_line(cfg, &format!("downloaded what a build derived from {package}'s dependency set ({} MB) from the leap cache", bytes / 1_000_000)),
                            Some(Err(e)) => log_warn(cfg, &format!("warning: the leap cache: {package}: {e}")),
                            None => {}
                        }
                        Ok(got)
                    })();
                    // The derived packs' download, whose progress bar may still be drawing, ends before what came is said.
                    drop(staged);
                    match admitted {
                        Ok(Got::Unpacked { bytes, modules }) => {
                            log_line(cfg, &format!("downloaded {package} ({modules} modules, {} MB) from the leap cache", bytes / 1_000_000));
                            got = match got {
                                Got::Unpacked { bytes: b, modules: m } => Got::Unpacked { bytes: b + bytes, modules: m + modules },
                                _ => Got::Unpacked { bytes, modules },
                            };
                        }
                        Ok(Got::Had) => if matches!(got, Got::Missing) { got = Got::Had },
                        Ok(Got::Missing) => {}
                        Err(e) => log_warn(cfg, &format!("warning: the leap cache: {package}: {e}")),
                    }
                }
                Fetched::Had => if matches!(got, Got::Missing) { got = Got::Had },
                Fetched::Missing => {}
            }
        }
        // What came holds partial artifacts, which the next build that succeeds completes after it. The marker's token
        // tells a completion that started before it from one that saw it ([`Workspace::complete_dependencies`]).
        if matches!(got, Got::Unpacked { .. }) {
            let pending = self.completion_pending();
            if let Err(e) = std::fs::create_dir_all(&self.state).and_then(|()| write_atomic(&pending, unique_suffix().as_bytes())) {
                log_warn(cfg, &format!("warning: {}: {e}", pending.display()));
            }
        }
        got
    }

    /// The dependency set that `refs`, what the top package `top`'s manifest names its build derived from, is over, made
    /// here ([`crate::build::dependency_cache::VerifiedSet`]): the toolchain's set, then the closure of the roots `refs`
    /// names, each a module of `top`, as the workspace's plan has it when it holds them and a plan of them otherwise, in
    /// canonical order, each with the artifact the user's cache holds under the key this workspace computes for it, which
    /// takes the native libraries built here. Refused when a root is no module of `top`'s or a module of the closure has
    /// no artifact in the cache.
    fn reconstruct_set(&self, plan: &Plan, native_keys: &std::collections::HashMap<String, String>, top: &str,
        refs: &crate::build::dependency_cache::DerivedRefs, cfg: BuildCfg) -> Result<crate::build::dependency_cache::VerifiedSet, String>
    {
        use crate::artifact::Section;
        if refs.roots.is_empty() { return Err("a dependency set of no roots".into()); }
        let roots_plan;
        let roots_keys;
        let (plan, native_keys, closure) = match plan.closure(&refs.roots) {
            Some(closure) => (plan, native_keys, closure),
            None => {
                let targets: Vec<String> = refs.roots.iter().map(|r| format!("@{top}/+{r}")).collect();
                roots_plan = self.try_plan_inner(&targets, cfg, &mut true)
                    .map_err(|_| format!("the roots {} are no modules of {top}'s", refs.roots.join(", ")))?;
                let (rows, verified) = self.available_natives(&roots_plan);
                roots_keys = roots_plan.native_fingerprints(&rows, &verified);
                let closure = roots_plan.closure(&refs.roots).ok_or_else(|| format!("the roots {} are no dependency modules", refs.roots.join(", ")))?;
                (&roots_plan, &roots_keys, closure)
            }
        };
        if let Some(r) = closure.iter().find(|m| refs.roots.contains(&m.name) && m.package.as_deref() != Some(top)) {
            return Err(format!("the root {}: a module of {}, not {top}'s", r.name, r.package.as_deref().unwrap_or("no package")));
        }
        let toolchain = load_set(&self.base);
        let user = crate::build::user_cache::UserCache::open();
        let hits = cached_prefix(&user, crate::build::deps::SetView::Full(&toolchain), &closure, &plan.settings(), native_keys, &self.dir, None, true, true, false, &Default::default());
        if !hits.iter().map(|(name, ..)| name.as_str()).eq(closure.iter().map(|m| m.name.as_str())) {
            return Err(format!("{} of the set's {} modules are not in the user's cache", closure.len() - hits.len(), closure.len()));
        }
        let mut modules: Vec<crate::build::dependency_cache::SetModule> = Vec::with_capacity(toolchain.modules.len() + closure.len());
        let mut index: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
        let mut add = |name: &str, artifact: crate::artifact::Hash, path: PathBuf, header: &crate::artifact::Header, directory: &crate::artifact::Directory|
            -> Result<(), String>
        {
            if header.module != name { return Err(format!("module {name}: an artifact of {}", header.module)); }
            let (offset, len, _) = directory.place(Section::Constants).map_err(|e| format!("module {name}: {e}"))?;
            let (_, _, kernel) = directory.place(Section::Kernel).map_err(|e| format!("module {name}: {e}"))?;
            let imports = header.direct.iter().map(|d| {
                let j = *index.get(&d.module).ok_or_else(|| format!("module {name}: it imports {}, not before it in the set", d.module))?;
                let flags = [(d.public, 'p'), (d.all, 'a'), (d.meta, 'm')].into_iter().filter(|(on, _)| *on).map(|(_, c)| c).collect();
                Ok((j, flags))
            }).collect::<Result<_, String>>()?;
            index.insert(name.to_string(), modules.len());
            modules.push(crate::build::dependency_cache::SetModule {
                name: name.to_string(), artifact, path, constants: (offset as u64, len as u64), kernel, imports,
            });
            Ok(())
        };
        for m in &toolchain.modules {
            add(&m.header.module, m.hash, m.path.clone(), &m.header, &m.directory)?;
        }
        let toolchain_len = toolchain.modules.len();
        let mut authority = Vec::new();
        for (m, (name, _, entry, _)) in closure.iter().zip(hits) {
            let path = crate::artifact::path(user.store(), &entry.artifact);
            let a = crate::artifact::Artifact::map(&path, &entry.artifact).map_err(|e| format!("module {name}: {e}"))?;
            add(&name, entry.artifact, path, &a.header, a.directory())?;
            if m.package.as_deref() == Some(top) { authority.push(entry.artifact); }
        }
        let key = crate::build::deps::DependencySet::key_of(modules.iter().map(|m| &m.artifact));
        let toolchain_artifacts = crate::build::deps::DependencySet::key_of(modules[..toolchain_len].iter().map(|m| &m.artifact));
        Ok(crate::build::dependency_cache::VerifiedSet { key, toolchain: toolchain_len, toolchain_artifacts, modules, authority })
    }

    /// The keys under which the archive `staged` of the dependency package `package` may enter the user's cache: those
    /// this workspace computes for the package's own modules, from their sources, settings and imports, the imports of
    /// other packages as the user's cache has them and the package's own as the archive's entries resolve them. The
    /// modules are the workspace's of the package, and when the archive holds more of them, those of its default
    /// targets (`@PACKAGE`): `whole`, their plan and native fingerprints ([`Workspace::package_plan`]), made when first
    /// needed.
    fn package_index_keys(&self, plan: &Plan, native_keys: &std::collections::HashMap<String, String>, package: &str,
        staged: &crate::build::dependency_cache::Staged, whole: &mut Option<(Plan, std::collections::HashMap<String, String>)>,
        cfg: BuildCfg) -> std::collections::HashSet<crate::artifact::Hash>
    {
        let keys_of = |plan: &Plan, native_keys: &std::collections::HashMap<String, String>| -> std::collections::HashSet<crate::artifact::Hash> {
            let closure = self.package_closure(plan, package);
            let deps = plan.dependencies();
            let modules: Vec<&crate::build::plan::Module> =
                deps.iter().copied().filter(|m| m.package.as_deref().is_some_and(|p| closure.contains(p))).collect();
            let own: std::collections::HashSet<&str> =
                modules.iter().filter(|m| m.package.as_deref() == Some(package)).map(|m| m.name.as_str()).collect();
            let cache = crate::build::user_cache::UserCache::with_staged(staged.index());
            let no_stand_ins = rustc_hash::FxHashMap::default();
            cached_prefix(&cache, crate::build::deps::SetView::Manifest(&load_manifest(&self.base)), &modules, &plan.settings(), native_keys, &self.dir, None, true, true, false, &no_stand_ins)
                .into_iter().filter(|(name, ..)| own.contains(name.as_str())).map(|(_, key, _, _)| key).collect()
        };
        let mut keys = keys_of(plan, native_keys);
        if staged.index_keys().iter().any(|key| !keys.contains(key)) {
            let (all, all_native_keys) = whole.get_or_insert_with(|| self.package_plan(package, cfg));
            keys.extend(keys_of(all, all_native_keys));
        }
        keys
    }

    /// The plan of the dependency package `package`'s default targets (`@PACKAGE`), with the native libraries its
    /// modules take built, and its native fingerprints, which its modules' keys take.
    fn package_plan(&self, package: &str, cfg: BuildCfg) -> (Plan, std::collections::HashMap<String, String>) {
        let mut all = self.plan(&[format!("@{package}")], cfg);
        let modules: rustc_hash::FxHashSet<String> = all.dependencies().into_iter().map(|m| m.name.clone()).collect();
        all.natives.retain(|n| n.modules.iter().any(|m| modules.contains(m)));
        self.natives(&all, cfg);
        let (rows, verified) = self.available_natives(&all);
        let native_keys = all.native_fingerprints(&rows, &verified);
        (all, native_keys)
    }

    /// The packages, with their revisions, that the dependency package `package`'s own manifest pins: those it
    /// depends on. Its manifest is at its root, which the root's manifest names: in the packages directory, at its git
    /// repository's `subDir`.
    fn own_pins(&self, package: &str) -> Vec<(String, String)> {
        let manifest = std::fs::read_to_string(self.dir.join("lake-manifest.json")).ok()
            .and_then(|text| serde_json::from_str::<serde_json::Value>(&text).ok()).unwrap_or_default();
        let packages_dir = self.dir.join(manifest["packagesDir"].as_str().unwrap_or(".lake/packages"));
        let sub_dir = manifest["packages"].as_array().into_iter().flatten()
            .find(|p| p["name"].as_str() == Some(package)).and_then(|p| p["subDir"].as_str()).unwrap_or("");
        std::fs::read_to_string(packages_dir.join(package).join(sub_dir).join("lake-manifest.json")).ok()
            .map_or_else(Vec::new, |m| crate::build::dependency_cache::pinned(&m).unwrap_or_default())
    }

    /// The workspace's packages configured by a `lakefile.lean`, by the name Lake's configuration trace gives each (the
    /// root's `[anonymous]`, a dependency's its manifest name), with the file: the root's, and the manifest's packages'
    /// in its packages directory (or, of a path dependency, at its directory).
    fn lean_configs(&self) -> Vec<(String, PathBuf)> {
        let mut configs = vec![(String::from("[anonymous]"), self.dir.join("lakefile.lean"))];
        let manifest = std::fs::read_to_string(self.dir.join("lake-manifest.json")).ok()
            .and_then(|text| serde_json::from_str::<serde_json::Value>(&text).ok()).unwrap_or_default();
        let packages = self.dir.join(manifest["packagesDir"].as_str().unwrap_or(".lake/packages"));
        for p in manifest["packages"].as_array().into_iter().flatten() {
            let (Some(name), Some(config)) = (p["name"].as_str(), p["configFile"].as_str()) else { continue };
            let dir = match p["dir"].as_str() { Some(dir) => self.dir.join(dir), None => packages.join(name) };
            configs.push((name.to_string(), dir.join(config)));
        }
        configs.retain(|(_, file)| file.extension().is_some_and(|e| e == "lean") && file.is_file());
        configs
    }

    fn lake_config_key(githash: &str, name: &str, bytes: &[u8]) -> String {
        let key = blake3::Hasher::new()
            .update(githash.as_bytes()).update(&[0])
            .update(name.as_bytes()).update(&[0])
            .update(bytes).finalize();
        key.to_hex()[..32].to_string()
    }

    fn lake_config_opts_subdir(idx: u64, opts: &serde_json::Map<String, serde_json::Value>) -> String {
        if opts.is_empty() {
            return idx.to_string();
        }
        let mut pairs: Vec<(&str, String)> = opts.iter().map(|(k, v)| (k.as_str(), v.to_string())).collect();
        pairs.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let mut h = blake3::Hasher::new();
        for (k, v) in pairs {
            h.update(k.as_bytes()).update(&[0]).update(v.as_bytes()).update(&[0]);
        }
        format!("{idx}-{}", &h.finalize().to_hex()[..16])
    }

    fn lake_opts_to_json_map(opts: &[(String, String)]) -> serde_json::Map<String, serde_json::Value> {
        opts.iter().map(|(k, v)| (k.clone(), serde_json::Value::String(v.clone()))).collect()
    }

    /// Where the user cache keeps leap's elaborated configurations of package `name` whose `lakefile.lean` is `file`
    /// under resolver githash `githash` ([`Workspace::store_lake_configs`]), with one subdirectory per package index.
    fn lake_config_entry(githash: &str, name: &str, file: &Path) -> Option<PathBuf> {
        let bytes = std::fs::read(file).ok()?;
        Some(crate::elab::lean_meta::cache_dir().join("lake-config").join(Self::lake_config_key(githash, name, &bytes)))
    }

    fn lake_config_search_dirs(githash: &str, name: &str, file: &Path) -> Vec<PathBuf> {
        let Ok(bytes) = std::fs::read(file) else { return Vec::new() };
        let key = Self::lake_config_key(githash, name, &bytes);
        let mut dirs = vec![crate::elab::lean_meta::cache_dir().join("lake-config").join(&key)];
        if let Some(root) = exe_root() {
            let bundled = root.join("programs/lake-config").join(&key);
            if bundled.is_dir() && !dirs.contains(&bundled) {
                dirs.push(bundled);
            }
        }
        dirs
    }

    /// The configuration trace in the file `file` as Lake writes it: its package index, name and Lean githash.
    fn lake_config_trace(file: &Path) -> Option<(u64, String, String)> {
        let (idx, name, hash, _) = Self::lake_config_trace_full(file)?;
        Some((idx, name, hash))
    }

    /// Like [`Self::lake_config_trace`], also returning the trace's `options` object (empty if absent).
    fn lake_config_trace_full(file: &Path) -> Option<(u64, String, String, serde_json::Map<String, serde_json::Value>)> {
        let trace: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(file).ok()?).ok()?;
        let opts = match trace.get("options") {
            Some(v) => v.as_object()?.clone(),
            None => serde_json::Map::new(),
        };
        Some((trace["idx"].as_u64()?, trace["name"].as_str()?.to_string(), trace["leanHash"].as_str()?.to_string(), opts))
    }

    /// Exclusive advisory lock on the workspace directory, matching `LakeOptions.withWorkspaceLock` so concurrent
    /// Leap processes never race between seeding/storing `.lake/leap/config` and loading the workspace.
    fn lock_workspace_dir(&self) -> Option<std::fs::File> {
        let file = std::fs::File::open(&self.dir).ok()?;
        loop {
            match file.lock() {
                Ok(()) => return Some(file),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => return None,
            }
        }
    }

    /// Leap's isolated Lake configuration cache directory (`.lake/leap/config`), disjoint from stock Lake's `.lake/config`.
    fn lake_config_dir(&self) -> PathBuf {
        self.state.join("config")
    }

    fn standalone_lake_config_root(&self) -> PathBuf {
        self.state.join("config-standalone")
    }

    fn standalone_lake_config_dir(&self, pkg: &crate::build::plan::StandaloneNativePkg) -> PathBuf {
        self.standalone_lake_config_root().join(Self::standalone_pkg_hash(pkg))
    }

    /// Seed `<target_dir>/0/lakefile.{olean,olean.trace}` for a standalone leaf package (`idx = 0`, `name = [anonymous]`)
    /// from the user cache or bundled release `programs/lake-config`, matching `options` exactly.
    fn seed_standalone_lake_config(
        &self,
        githash: &str,
        lakefile: &Path,
        opts: &[(String, String)],
        target_dir: &Path,
    ) {
        let Some(_lock) = self.lock_workspace_dir() else { return };
        let expected_opts = Self::lake_opts_to_json_map(opts);
        let dir = target_dir.join("0");
        if Self::lake_config_trace_full(&dir.join("lakefile.olean.trace")).is_some_and(|(idx, name, hash, tr_opts)| {
            idx == 0 && name == "[anonymous]" && hash == githash && tr_opts == expected_opts
        }) && dir.join("lakefile.olean").is_file() {
            return;
        }
        for base in Self::lake_config_search_dirs(githash, "[anonymous]", lakefile) {
            let Ok(entries) = std::fs::read_dir(&base) else { continue };
            for entry in entries.flatten().map(|e| e.path()) {
                let Some((idx, cached_name, cached_hash, cached_opts)) =
                    Self::lake_config_trace_full(&entry.join("lakefile.olean.trace"))
                else { continue };
                if idx != 0 || cached_name != "[anonymous]" || cached_hash != githash || cached_opts != expected_opts
                    || !entry.join("lakefile.olean").is_file()
                {
                    continue;
                }
                if std::fs::create_dir_all(&dir).is_err() { return; }
                let mut ok = true;
                for f in ["lakefile.olean", "lakefile.olean.trace"] {
                    let staging = dir.join(format!("{f}.tmp-{}", unique_suffix()));
                    if !copy_writable(&entry.join(f), &staging) || std::fs::rename(&staging, dir.join(f)).is_err() {
                        let _ = std::fs::remove_file(&staging);
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    let _ = std::fs::remove_file(dir.join("lakefile.olean.trace"));
                }
                return;
            }
        }
    }

    /// Persist a standalone leaf package's elaborated `lakefile.olean` into `~/.cache/leap/lake-config`
    /// when it produced no diagnostics, imports only toolchain modules, and does not embed `__dir__`.
    fn store_standalone_lake_config(&self, githash: &str, lakefile: &Path, target_dir: &Path) {
        let Some(_lock) = self.lock_workspace_dir() else { return };
        if target_dir.join("has-messages").exists() { return; }
        let Ok(source_bytes) = std::fs::read(lakefile) else { return };
        if source_bytes.windows(7).any(|w| w == b"__dir__") { return; }
        let Ok(source_str) = std::str::from_utf8(&source_bytes) else { return };
        if !crate::build::toml_workspace::lakefile_imports_are_toolchain_only(source_str) { return; }
        let dir = target_dir.join("0");
        let (olean, trace) = (dir.join("lakefile.olean"), dir.join("lakefile.olean.trace"));
        let Some((idx, name, hash, opts)) = Self::lake_config_trace_full(&trace) else { return };
        if idx != 0 || name != "[anonymous]" || hash != githash || !olean.is_file() { return; }
        let entry = crate::elab::lean_meta::cache_dir()
            .join("lake-config")
            .join(Self::lake_config_key(githash, "[anonymous]", &source_bytes))
            .join(Self::lake_config_opts_subdir(idx, &opts));
        if std::fs::read(entry.join("lakefile.olean.trace")).ok() == std::fs::read(&trace).ok() { return; }
        let staging = entry.with_extension(format!("tmp-{}", unique_suffix()));
        let _ = std::fs::remove_dir_all(&staging);
        let written = std::fs::create_dir_all(&staging).is_ok()
            && copy_writable(&olean, &staging.join("lakefile.olean"))
            && copy_writable(&trace, &staging.join("lakefile.olean.trace"));
        let _ = std::fs::remove_dir_all(&entry);
        if !(written && std::fs::rename(&staging, &entry).is_ok()) { let _ = std::fs::remove_dir_all(&staging); }
    }

    /// Leap's elaborations of the workspace's `lakefile.lean`s, made by the resolver (`.lake/leap/config/IDX`, their
    /// traces' githash `githash`), kept in the user cache for any workspace with the same resolver, package, index and
    /// file ([`Workspace::seed_lake_configs`]).
    fn store_lake_configs(&self, githash: &str) {
        let Some(_lock) = self.lock_workspace_dir() else { return };
        // Lake does not replay elaboration diagnostics when importing a configuration olean.
        // Another workspace must elaborate those configurations on its own first load.
        if self.lake_config_dir().join("has-messages").exists() { return; }
        let configs = self.lean_configs();
        let Ok(dirs) = std::fs::read_dir(self.lake_config_dir()) else { return };
        for dir in dirs.flatten().map(|d| d.path()) {
            let (olean, trace) = (dir.join("lakefile.olean"), dir.join("lakefile.olean.trace"));
            let Some((idx, name, hash)) = Self::lake_config_trace(&trace) else { continue };
            if hash != githash || !olean.is_file() { continue; }
            let Some(entry) = configs.iter().find(|(n, _)| *n == name)
                .and_then(|(n, file)| Self::lake_config_entry(githash, n, file))
                .map(|base| base.join(idx.to_string())) else { continue };
            if std::fs::read(entry.join("lakefile.olean.trace")).ok() == std::fs::read(&trace).ok() { continue; }
            // Written beside its place and renamed into it, so that an entry exists only whole.
            let staging = entry.with_extension(format!("tmp-{}", unique_suffix()));
            let _ = std::fs::remove_dir_all(&staging);
            let written = std::fs::create_dir_all(&staging).is_ok()
                && copy_writable(&olean, &staging.join("lakefile.olean")) && copy_writable(&trace, &staging.join("lakefile.olean.trace"));
            let _ = std::fs::remove_dir_all(&entry);
            if !(written && std::fs::rename(&staging, &entry).is_ok()) { let _ = std::fs::remove_dir_all(&staging); }
        }
    }

    /// The user cache's elaborations of the workspace's `lakefile.lean`s ([`Workspace::store_lake_configs`]) put in
    /// Leap's isolated config cache (`.lake/leap/config/IDX`), unless that place has one of leap's already (its
    /// trace's githash `githash`). Never reads or writes stock Lake's `.lake/config`. Lake takes one only when its
    /// trace is the one Lake expects of the package (index, name, Lean githash, file hash, options) and elaborates the
    /// file otherwise, as it does without one. Copies, not links: Lake rewrites a trace in place.
    fn seed_lake_configs(&self, githash: &str) {
        let Some(_lock) = self.lock_workspace_dir() else { return };
        let mut seeded = rustc_hash::FxHashSet::default();
        for (name, file) in self.lean_configs() {
            let is_root = name == "[anonymous]";
            for base in Self::lake_config_search_dirs(githash, &name, &file) {
                let Ok(entries) = std::fs::read_dir(&base) else { continue };
                for entry in entries.flatten().map(|e| e.path()) {
                    let Some((idx, cached_name, cached_hash, cached_opts)) =
                        Self::lake_config_trace_full(&entry.join("lakefile.olean.trace"))
                    else { continue };
                    if cached_hash != githash
                        || cached_name != name
                        || (idx == 0) != is_root
                        || (is_root && !cached_opts.is_empty())
                        || !entry.join("lakefile.olean").is_file()
                        || !seeded.insert(idx)
                    {
                        continue;
                    }
                    let dir = self.lake_config_dir().join(idx.to_string());
                    if Self::lake_config_trace(&dir.join("lakefile.olean.trace")).is_some_and(|(_, _, hash)| hash == githash)
                        && dir.join("lakefile.olean").is_file()
                    {
                        continue;
                    }
                    if std::fs::create_dir_all(&dir).is_err() { continue; }
                    let mut ok = true;
                    for f in ["lakefile.olean", "lakefile.olean.trace"] {
                        let staging = dir.join(format!("{f}.tmp-{}", unique_suffix()));
                        if !copy_writable(&entry.join(f), &staging) || std::fs::rename(&staging, dir.join(f)).is_err() {
                            let _ = std::fs::remove_file(&staging);
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        let _ = std::fs::remove_file(dir.join("lakefile.olean.trace"));
                    }
                }
            }
        }
    }

    /// The workspace resolver's program set ([`resolver`]), saying so when it is prepared for the first time.
    fn prepared_resolver(&self, cfg: BuildCfg) -> PathBuf {
        if !program_set_cached(&self.base, "resolver", "LakeOptions", LAKE_OPTIONS) {
            log_progress(cfg, "Preparing workspace resolver (one-time)...");
        }
        resolver(&self.base)
    }

    /// `lake update PACKAGE…` (all of the root's dependencies when `packages` is empty), run by Lake in the resolver
    /// (LakeOptions' `update`): the exit status, Lake's output printed as it runs.
    fn update(&self, packages: &[String], cfg: BuildCfg) -> i32 {
        log_progress(cfg, "Updating the workspace's dependencies...");
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args: Vec<String> = ["update".to_string(), sysroot.display().to_string()].into_iter().chain(packages.iter().cloned()).collect();
        let resolver = self.prepared_resolver(cfg);
        let mut env = resolver_given(&resolver, &self.base).to_vec();
        env.push(("LAKE_NO_CACHE", "1".into()));
        env.push(("PATH", search));
        clear_any_transient();
        run_resolver_live(&resolver, &args, &leap, &self.dir, &env)
    }

    /// `leap cache get`: the workspace's dependency packages from the release server's cache, unless the user's cache
    /// has them: the exit status.
    fn cache_get(&self, cfg: BuildCfg, full: bool) -> i32 {
        let selection = self.baseline_selection();
        if selection.exists() {
            std::fs::remove_file(&selection).unwrap_or_else(|e| fail(&format!("{}: {e}", selection.display())));
            log_line(cfg, "the workspace's baseline is deselected: its builds use their own dependencies again");
        }
        let status = self.get_dependencies(cfg);
        if status != 0 || !full { return status; }
        self.complete_dependencies(cfg)
    }

    /// The workspace's selection of a baseline ([`Workspace::cache_get_baseline`], [`BaselineSelection`]), whose set its
    /// builds take as their dependency set while it is there.
    fn baseline_selection(&self) -> PathBuf {
        self.state.join("baseline.json")
    }

    /// The baseline sets of the workspace, each under its content's key (`.lake/leap/baselines/KEY`), never changed once
    /// written: a selection names one.
    fn baselines(&self) -> PathBuf {
        self.state.join("baselines")
    }

    /// `leap cache get --baseline=ID`: the workspace's dependency modules as the producer ID's build of them
    /// ([`crate::build::dependency_cache::Producer`]), another binary's of the same Lean core and artifact format, taken
    /// as the workspace's baseline set and selected ([`BaselineSelection`]): its toolchain set's modules, then each
    /// dependency module in the plan's order with the artifact of the producer's manifest of its package, built from
    /// source over the producer's toolchain set, of the plan's imports, which are the set's, and completed, so that a
    /// build over it fetches nothing. The workspace's dependency checkouts must be clean at their pinned revisions, which
    /// are the sources the producer built. The user's cache takes no index entry of the producer's, and of its
    /// manifests the artifacts of the workspace's dependency modules alone.
    fn cache_get_baseline(&self, id: &str, cfg: BuildCfg) -> i32 {
        use crate::build::dependency_cache as dc;
        if crate::elab::lean_meta::cache_base_dir().is_some() {
            fail("a baseline needs ~/.cache/leap writable: this run caches apart from a read-only one, and keeps nothing in the workspace for a later command");
        }
        let mut plan = self.plan(&[], cfg);
        if plan.dependencies().is_empty() { fail("the workspace imports no dependency module: a baseline has none to bring"); }
        // The dependency packages' native libraries, built as a build links them: their modules' keys take them.
        let dependency_modules: rustc_hash::FxHashSet<String> = plan.dependencies().into_iter().map(|m| m.name.clone()).collect();
        plan.natives.retain(|n| n.modules.iter().any(|m| dependency_modules.contains(m)));
        self.natives(&plan, cfg);
        let dependencies = plan.dependencies();
        let cache = crate::elab::lean_meta::cache_dir();
        let producer = dc::producer(id, &cache).unwrap_or_else(|e| fail(&e));
        let core = crate::build::deps::core_id(&self.base);
        if producer.core_id != core {
            fail(&format!("the baseline {id} is of Lean core {}, and this binary's toolchain set of Lean core {core}", producer.core_id));
        }
        let producer_base = crate::artifact::of_hex(&producer.base_key).unwrap_or_else(|e| fail(&format!("producer {id}: {e}")));
        let packages = self.baseline_packages(&plan, &producer).unwrap_or_else(|e| fail(&e));
        let text = std::fs::read_to_string(self.dir.join("lake-manifest.json")).unwrap_or_else(|e| fail(&format!("lake-manifest.json: {e}")));
        let manifest: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| fail(&format!("lake-manifest.json: {e}")));
        let packages_dir = self.dir.join(manifest["packagesDir"].as_str().unwrap_or(".lake/packages"));
        for (package, rev, _) in &packages {
            let checkout = packages_dir.join(package);
            let git = |args: &[&str]| std::process::Command::new("git").arg("-C").arg(&checkout).args(args).output()
                .ok().filter(|o| o.status.success()).map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
            if git(&["rev-parse", "HEAD"]).as_deref() != Some(rev.as_str()) || git(&["status", "--porcelain", "--untracked-files=no"]).as_deref() != Some("") {
                fail(&format!("{}: not a clean checkout of {rev}, the revision the baseline's producer built", checkout.display()));
            }
        }
        // Each dependency module's artifact, from its own package's manifest alone.
        let mut artifacts: std::collections::HashMap<String, crate::artifact::Hash> = std::collections::HashMap::new();
        for (package, rev, key) in &packages {
            let own: std::collections::HashSet<&str> = dependencies.iter()
                .filter(|m| m.package.as_deref() == Some(package.as_str())).map(|m| m.name.as_str()).collect();
            log_line(cfg, &format!("Downloading {package} of the baseline {id}..."));
            let fetched = dc::fetch_artifacts(key, &cache, |m| own.contains(m), true).unwrap_or_else(|e| fail(&e))
                .unwrap_or_else(|| fail(&format!("the baseline {id} has no build of {package} at {rev}")));
            artifacts.extend(fetched);
        }
        let missing: Vec<&str> = dependencies.iter().map(|m| m.name.as_str()).filter(|m| !artifacts.contains_key(*m)).collect();
        if !missing.is_empty() {
            fail(&format!("{} of the workspace's {} dependency modules are not in the baseline {id}, such as {}",
                missing.len(), dependencies.len(), missing[..missing.len().min(5)].join(", ")));
        }
        // Each artifact of its module, built from source over the producer's toolchain set, of the plan's imports in
        // order, each the toolchain's (Lean core's: the producer's LeapMeta is not this binary's) or an earlier module's
        // of the set, and of the import closure outside the toolchain that the set gives it.
        let base = load_set(&self.base);
        let toolchain: std::collections::HashSet<&str> = base.modules.iter().map(|m| m.header.module.as_str()).collect();
        let store = cache.join("artifacts");
        // Each module's import closure outside the toolchain, as the set's positions of its modules.
        let index: std::collections::HashMap<&str, usize> = dependencies.iter().enumerate().map(|(k, m)| (m.name.as_str(), k)).collect();
        let mut closures: Vec<Vec<u64>> = Vec::with_capacity(dependencies.len());
        let mut hashes: Vec<crate::artifact::Hash> = Vec::with_capacity(dependencies.len());
        let mut modules = Vec::with_capacity(dependencies.len());
        let refuse = |m: &str, why: String| -> ! { fail(&format!("the baseline {id}: module {m}: {why}")) };
        for (k, m) in dependencies.iter().enumerate() {
            let hash = artifacts[m.name.as_str()];
            let a = crate::artifact::Artifact::map(&crate::artifact::path(&store, &hash), &hash).unwrap_or_else(|e| refuse(&m.name, e));
            if a.header.module != m.name { refuse(&m.name, format!("an artifact of {}", a.header.module)); }
            if a.header.origin != crate::artifact::Origin::Built { refuse(&m.name, "an artifact not built from source".into()); }
            if a.header.base != producer_base { refuse(&m.name, "an artifact over another toolchain set than the producer's".into()); }
            if !direct_imports_are(&a.header.direct, &m.imports) { refuse(&m.name, "an artifact of other imports than the workspace's source".into()); }
            let mut closure = vec![0u64; dependencies.len().div_ceil(64)];
            for d in &a.header.direct {
                if toolchain.contains(d.module.as_str()) {
                    if d.module.starts_with("LeapMeta") { refuse(&m.name, format!("it imports {}, which is the producer's own", d.module)); }
                } else if let Some(&j) = index.get(d.module.as_str()).filter(|&&j| j < k) {
                    closure[j / 64] |= 1 << (j % 64);
                    for (w, v) in closure.iter_mut().zip(&closures[j]) { *w |= v; }
                } else {
                    refuse(&m.name, format!("it imports {}, which is not before it in the set", d.module));
                }
            }
            let imports = a.manifest().unwrap_or_else(|e| refuse(&m.name, e));
            if !manifest_is_closure(&imports, &closure, &index, &hashes) {
                refuse(&m.name, "an artifact of another import closure than the set's".into());
            }
            closures.push(closure);
            hashes.push(hash);
            modules.push((m.name.clone(), hash));
        }
        // Whole, so that a build over the set fetches nothing.
        crate::build::partial::complete_all(&cache, &hashes).unwrap_or_else(|e| fail(&format!("the baseline {id}: {e}")));
        let name = baseline_set_name(&base, &hashes);
        let dir = self.baselines().join(&name);
        if dir.exists() {
            check_baseline_set(&dir, &base, &modules).unwrap_or_else(|e| fail(&format!("{}: a damaged baseline set ({e}): remove it", dir.display())));
        } else {
            std::fs::create_dir_all(self.baselines()).unwrap_or_else(|e| fail(&format!("{}: {e}", self.baselines().display())));
            crate::build::deps::DependencySet::write(&dir, &base, &store, &modules, &self.base.join("head.jsonl"), Some(crate::build::deps::Layers::over(&base)))
                .unwrap_or_else(|e| fail(&e));
        }
        let selection = BaselineSelection {
            producer: id.to_string(),
            base_key: producer.base_key.clone(),
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            toolchain: crate::artifact::hex(&base.key()),
            packages: packages.iter().map(|(p, _, k)| (p.clone(), crate::artifact::hex(k))).collect(),
            modules: dependencies.iter().zip(&hashes).map(|(m, h)| (m.name.clone(), m.package.clone().unwrap_or_default(), crate::artifact::hex(h))).collect(),
            set: name,
        };
        write_atomic(&self.baseline_selection(), &serde_json::to_vec(&selection).expect("a baseline selection"))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", self.baseline_selection().display())));
        log_line(cfg, &format!("took the baseline {id}: {} dependency modules of {} packages, as the workspace's dependency set", modules.len(), packages.len()));
        0
    }

    /// What a baseline's keys are of ([`crate::build::dependency_cache::baseline_key`]): the workspace's git pins, and each
    /// package of the plan's dependency modules, by name, with its pinned revision and its modules of the plan, each
    /// with its settings and native fingerprint. Refused when a package is not pinned by git revision.
    #[allow(clippy::type_complexity)]
    fn baseline_inputs(&self, plan: &Plan) -> Result<(Vec<(String, String)>, Vec<(String, String, Vec<crate::build::dependency_cache::BaselineModule>)>), String> {
        let text = std::fs::read_to_string(self.dir.join("lake-manifest.json")).map_err(|e| format!("lake-manifest.json: {e}"))?;
        let pins = crate::build::dependency_cache::pinned(&text)?;
        let (rows, verified) = self.available_natives(plan);
        let natives = plan.native_fingerprints(&rows, &verified);
        let settings = plan.settings();
        let dependencies = plan.dependencies();
        let mut names: Vec<&str> = dependencies.iter().filter_map(|m| m.package.as_deref()).collect();
        names.sort();
        names.dedup();
        let packages = names.into_iter().map(|package| {
            let (_, rev) = pins.iter().find(|(name, _)| name == package)
                .ok_or_else(|| format!("the workspace's manifest pins no dependency package `{package}` by git revision, which a baseline holds"))?;
            let modules = dependencies.iter().filter(|m| m.package.as_deref() == Some(package)).map(|m| crate::build::dependency_cache::BaselineModule {
                name: m.name.clone(), settings: settings[&m.name].get().to_string(), native: natives.get(&m.name).cloned().unwrap_or_default(),
            }).collect();
            Ok((package.to_string(), rev.clone(), modules))
        }).collect::<Result<_, String>>()?;
        Ok((pins, packages))
    }

    /// The packages of the plan's dependency modules, each with its pinned revision and the key of the producer's
    /// baseline manifest of it ([`Workspace::baseline_inputs`]), by name.
    fn baseline_packages(&self, plan: &Plan, producer: &crate::build::dependency_cache::Producer) -> Result<Vec<(String, String, crate::artifact::Hash)>, String> {
        let (pins, packages) = self.baseline_inputs(plan)?;
        packages.into_iter().map(|(package, rev, modules)| {
            let key = producer.key(&pins, &package, &rev, &modules)?;
            Ok((package, rev, key))
        }).collect()
    }

    /// `leap cache build-baseline`: the workspace plan's dependency modules alone, built from source with nothing
    /// downloaded, for `leap cache pack-baseline`: whether one failed.
    fn build_baseline(&self, cfg: BuildCfg) -> i32 {
        let mut plan = self.plan(&[], cfg);
        let dependencies: Vec<String> = plan.dependencies().into_iter().map(|m| m.name.clone()).collect();
        if dependencies.is_empty() { fail("the workspace imports no dependency module: a baseline has none to build"); }
        let cfg = BuildCfg { no_cache: true, ..cfg };
        if self.build(&mut plan, &dependencies, cfg, false) { 1 } else { 0 }
    }

    /// `leap cache pack-baseline OUT`: the baseline of this binary for the workspace, a manifest per package of the
    /// plan's dependency modules into `OUT/PACKAGE/LEAN/FORMAT/baselines/KEY.json.zst`
    /// ([`crate::build::dependency_cache::baseline_key`]) with a pack of exactly those modules' artifacts, which the
    /// user's cache holds built from source and portable (none of a module whose elaboration read its path, as a build
    /// at a path of the other length parity verifies), and `OUT/PACKAGE.baseline.json`, what its key is of, from which a
    /// publisher computes it apart (release/cache-key.py `--baseline`); `OUT/packages.tsv` lists them, `PACKAGE REV KEY`
    /// (tab-separated) a line. Refused,
    /// packing nothing, when a module is not so held.
    fn pack_baseline(&self, out: &Path, cfg: BuildCfg) -> i32 {
        let plan = self.plan(&[], cfg);
        let dependencies = plan.dependencies();
        if dependencies.is_empty() { fail("the workspace imports no dependency module: a baseline has none to pack"); }
        let (pins, packages) = self.baseline_inputs(&plan).unwrap_or_else(|e| fail(&e));
        let (rows, verified) = self.available_natives(&plan);
        let native_keys = plan.native_fingerprints(&rows, &verified);
        let cache = crate::build::user_cache::UserCache::open();
        let entries = cached_entries(&cache, &load_set(&self.base), &dependencies, &plan.settings(), &native_keys, &self.dir, true, true, &Default::default())
            .unwrap_or_else(|| fail("the user's cache lacks a dependency module of the workspace: build them first (`leap cache build-baseline`)"));
        let portable: std::collections::HashSet<usize> = portable_pack_indices(&dependencies, &entries).into_iter().collect();
        let nonportable: Vec<&str> = (0..entries.len()).filter(|i| !portable.contains(i)).map(|i| entries[i].0.as_str()).collect();
        if !nonportable.is_empty() {
            fail(&format!("{} dependency modules are not portable (their elaboration read their path, or they import one that did), such as {}: \
                build them again at a path of the other length parity", nonportable.len(), nonportable[..nonportable.len().min(5)].join(", ")));
        }
        let root = crate::elab::lean_meta::cache_base_dir().unwrap_or_else(crate::elab::lean_meta::cache_dir);
        let artifacts: std::collections::HashMap<&str, crate::artifact::Hash> = entries.iter().map(|(name, _, entry)| (name.as_str(), entry.artifact)).collect();
        for (name, hash) in &artifacts {
            let a = crate::artifact::Artifact::map(&crate::artifact::path(cache.store(), hash), hash).unwrap_or_else(|e| fail(&format!("module {name}: {e}")));
            if a.header.origin != crate::artifact::Origin::Built { fail(&format!("module {name}: an artifact not built from source")); }
        }
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get() as u32);
        let build_id = env!("LEAP_BUILD_ID");
        let base = load_manifest(&self.base).key();
        let mut listed = String::new();
        for (package, rev, modules) in &packages {
            let dir = out.join(package).join(env!("LEAN_VERSION"));
            let files: Vec<PathBuf> = modules.iter().map(|m| crate::artifact::path(cache.store(), &artifacts[m.name.as_str()])
                .strip_prefix(&root).expect("the store in the user's cache").to_path_buf()).collect();
            let (id, _) = crate::build::dependency_cache::write_pack(&root, &files, &dir, threads).unwrap_or_else(|e| fail(&e));
            let key = crate::build::dependency_cache::baseline_key(build_id, &base, &pins, package, rev, modules);
            crate::build::dependency_cache::write_baseline(&key, vec![id], &dir).unwrap_or_else(|e| fail(&e));
            let inputs = serde_json::json!({"package": package, "rev": rev, "pins": pins, "modules": modules});
            let spec = out.join(format!("{package}.baseline.json"));
            std::fs::write(&spec, serde_json::to_vec(&inputs).expect("a baseline's inputs")).unwrap_or_else(|e| fail(&format!("{}: {e}", spec.display())));
            listed.push_str(&format!("{package}\t{rev}\t{}\n", crate::artifact::hex(&key)));
            println!("packed the baseline of {package} at {rev}: {}", crate::artifact::hex(&key));
        }
        let list = out.join("packages.tsv");
        std::fs::write(&list, listed).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        0
    }

    /// The baseline set the workspace selected ([`BaselineSelection`]), when it selected one, checked against the plan:
    /// refused, naming what changed, when the plan's dependency modules or their packages, their pinned revisions,
    /// the toolchain set or the artifact format are not those it was taken for, or its set is not complete.
    fn baseline_set(&self, plan: &Plan) -> Option<PathBuf> {
        let path = self.baseline_selection();
        let bytes = match std::fs::read(&path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
            Err(e) => fail(&format!("{}: {e}", path.display())),
        };
        let again = |why: &str| -> ! {
            fail(&format!("{}: {why}: take the baseline again (`leap cache get --baseline=ID`), or return to the workspace's own \
                builds of its dependencies (`leap cache get`)", path.display()))
        };
        let selection: BaselineSelection = serde_json::from_slice(&bytes).unwrap_or_else(|e| again(&format!("not a baseline selection ({e})")));
        if selection.format != crate::artifact::hex(&crate::artifact::toolchain()) { again("of another artifact format"); }
        let base = load_set(&self.base);
        if selection.toolchain != crate::artifact::hex(&base.key()) { again("over another toolchain set"); }
        let modules: Vec<(String, String)> = plan.dependencies().iter().map(|m| (m.name.clone(), m.package.clone().unwrap_or_default())).collect();
        if !modules.iter().map(|(m, p)| (m, p)).eq(selection.modules.iter().map(|(m, p, _)| (m, p))) {
            again("of other dependency modules than the workspace's");
        }
        let producer = crate::build::dependency_cache::Producer { build_id: selection.producer.clone(), base_key: selection.base_key.clone(), core_id: String::new() };
        let packages: Vec<(String, String)> = self.baseline_packages(plan, &producer).unwrap_or_else(|e| again(&e))
            .into_iter().map(|(p, _, k)| (p, crate::artifact::hex(&k))).collect();
        if packages != selection.packages { again("of other revisions of the workspace's dependency packages"); }
        let artifacts: Vec<(String, crate::artifact::Hash)> = selection.modules.iter()
            .map(|(m, _, h)| Ok((m.clone(), crate::artifact::of_hex(h).ok().filter(|x| crate::artifact::hex(x) == *h).ok_or(())?)))
            .collect::<Result<_, ()>>().unwrap_or_else(|()| again("not a baseline selection (an artifact not in hex)"));
        let hashes: Vec<crate::artifact::Hash> = artifacts.iter().map(|(_, h)| *h).collect();
        if selection.set != baseline_set_name(&base, &hashes) { again("of a set not of its modules' artifacts"); }
        let dir = self.baselines().join(&selection.set);
        check_baseline_set(&dir, &base, &artifacts).unwrap_or_else(|e| again(&format!("its set {} is damaged ({e})", dir.display())));
        Some(dir)
    }

    /// The marker that archives this workspace's builds admitted hold partial artifacts not yet completed
    /// ([`Workspace::complete_in_background`]).
    fn completion_pending(&self) -> PathBuf {
        self.state.join("completion-pending")
    }

    /// After a build that succeeded, when archives it or `leap cache get` admitted hold partial artifacts
    /// ([`Workspace::completion_pending`]): `leap cache complete` started apart from it, its output in
    /// `.lake/leap/completion.log`, to complete them while the network is there, so that a later build needs none of the
    /// server. It starts once the build is over, so that it takes nothing from the build.
    fn complete_in_background(&self) {
        // Not where it cannot download (`LEAP_NO_CACHE_FETCH`) or complete anything (a read-only home cache), and not
        // while another runs: it holds its lock ([`Workspace::cache_complete`]).
        if !self.completion_pending().exists() || std::env::var_os(crate::build::partial::NO_FETCH_VAR).is_some()
            || crate::elab::lean_meta::cache_base_dir().is_some()
        {
            return;
        }
        let Ok(lock) = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(self.state.join("completion.lock")) else { return };
        if lock.try_lock().is_err() { return; }
        drop(lock);
        let log = self.state.join("completion.log");
        let Ok(out) = std::fs::File::create(&log) else { return };
        let Ok(err) = out.try_clone() else { return };
        let mut child = std::process::Command::new(std::env::current_exe().expect("this executable"));
        std::os::unix::process::CommandExt::arg0(&mut child, "leap");
        std::os::unix::process::CommandExt::process_group(&mut child, 0);
        // A command of its own, not of this build's: neither its evictions' file nor its language server's set.
        child.args(["cache", "complete"]).current_dir(&self.dir)
            .env_remove(crate::build::partial::EVICT_VAR).env_remove("LEAP_EXACT_SET").env_remove("LEAP_LEAN_PATH")
            .stdin(std::process::Stdio::null()).stdout(out).stderr(err);
        // Its pid, `.lake/leap/completion.pid`, which a caller can wait on.
        match child.spawn() {
            Ok(child) => { let _ = write_atomic(&self.state.join("completion.pid"), child.id().to_string().as_bytes()); }
            Err(e) => { let _ = std::fs::write(&log, format!("leap cache complete: {e}\n")); }
        }
    }

    /// `leap cache complete`, which a build starts ([`Workspace::complete_in_background`]): the workspace's dependencies'
    /// partial artifacts completed, at the lowest priority, by one such process at a time; the exit status. Once they
    /// are, no build starts it again until an archive brings more.
    fn cache_complete(&self, cfg: BuildCfg) -> i32 {
        let _ = leap_sys::uv::setpriority(0, 19);
        let lock = self.state.join("completion.lock");
        let Ok(file) = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(&lock) else { return 1 };
        if file.try_lock().is_err() { return 0; }
        self.complete_dependencies(cfg)
    }

    /// The partial artifacts of the workspace's dependencies completed, and the completion pending when it started no
    /// longer then (an archive admitted meanwhile leaves its own pending): the exit status.
    fn complete_dependencies(&self, cfg: BuildCfg) -> i32 {
        let pending = std::fs::read(self.completion_pending()).ok();
        // A run apart from a read-only home cache (`lean_meta::cache_base_dir`) can complete none of its artifacts.
        if crate::elab::lean_meta::cache_base_dir().is_some() {
            log_warn(cfg, "error: ~/.cache/leap cannot be written here, so none of its partial artifacts can be completed: run `leap cache get --full` where it can");
            return 1;
        }
        // The deferred parts of the partial artifacts of the workspace's dependency modules the user's cache has, and of
        // those the workspace's archives brought (of a dependency the cache does not have whole), each deferred pack
        // downloaded whole. No set is made of them first: its links would stay the prefixes.
        let plan = self.plan(&[], cfg);
        let (rows, verified) = self.available_natives(&plan);
        let native_keys = plan.native_fingerprints(&rows, &verified);
        let (mut hashes, _) = self.cached_dependencies(&plan, &native_keys, cfg.no_olean);
        let cache = crate::elab::lean_meta::cache_dir();
        for (_, key) in self.package_keys(&plan) {
            match crate::build::dependency_cache::admitted(&cache, &key) {
                Ok(admitted) => hashes.extend(admitted),
                Err(e) => {
                    log_warn(cfg, &format!("error: {e}"));
                    return 1;
                }
            }
        }
        hashes.sort_unstable();
        hashes.dedup();
        match crate::build::partial::complete_all(&crate::elab::lean_meta::cache_dir(), &hashes) {
            Ok(n) => {
                if n > 0 { log_line(cfg, &format!("completed {n} artifacts from the leap cache's deferred packs")); }
                if pending.is_some() && std::fs::read(self.completion_pending()).ok() == pending {
                    let _ = std::fs::remove_file(self.completion_pending());
                }
                0
            }
            Err(e) => {
                log_warn(cfg, &format!("error: {e}"));
                1
            }
        }
    }

    /// The artifacts the user's cache has of the workspace's dependency modules, those whose imports it has too
    /// (`cached_prefix`), and how many dependency modules the workspace has: without making a dependency set of them.
    fn cached_dependencies(&self, plan: &Plan, native_keys: &std::collections::HashMap<String, String>, leap_only: bool) -> (Vec<crate::artifact::Hash>, usize) {
        let dependencies = plan.dependencies();
        let cache = crate::build::user_cache::UserCache::open();
        let preferred_stand_ins = if leap_only {
            Default::default()
        } else {
            self.prior_dep_stand_ins()
        };
        let hits = cached_prefix(&cache, crate::build::deps::SetView::Manifest(&load_manifest(&self.base)), &dependencies, &plan.settings(), native_keys, &self.dir, None, leap_only, true, false, &preferred_stand_ins);
        (hits.into_iter().map(|(_, _, entry, _)| entry.artifact).collect(), dependencies.len())
    }

    /// `leap cache get`'s download: the exit status.
    fn get_dependencies(&self, cfg: BuildCfg) -> i32 {
        let mut plan = self.plan(&[], cfg);
        let (rows, verified) = self.available_natives(&plan);
        let native_keys = plan.native_fingerprints(&rows, &verified);
        let (cached, total) = self.cached_dependencies(&plan, &native_keys, cfg.no_olean);
        if total > 0 && cached.len() == total {
            log_line(cfg, "the workspace's dependencies are in the local cache");
            // A top package a get took for another workspace, as one it depends on, brings what its build derived from
            // the dependency set now; a top package built here downloads nothing.
            let cache = crate::elab::lean_meta::cache_dir();
            let graph = dependency_graph(&plan);
            let top: Vec<_> = self.archive_keys(&plan).into_iter()
                .filter(|(_, key, top)| *top && crate::build::dependency_cache::derived_missing(key, &cache, &graph)).collect();
            if !top.is_empty() {
                self.admit_archives(&plan, &native_keys, download_archives(top, graph, cfg), cfg);
            }
            return 0;
        }
        let keys = self.archive_keys(&plan);
        let pinned = !keys.is_empty();
        // The dependency packages' native libraries, which a build of the workspace links, build while the archives
        // download: those of libraries with dependency modules. The root package's, which the user may be editing, are
        // left to `leap build`.
        let dependency_modules: rustc_hash::FxHashSet<String> = plan.dependencies().into_iter().map(|m| m.name.clone()).collect();
        plan.natives.retain(|n| n.modules.iter().any(|m| dependency_modules.contains(m)));
        let downloads = download_archives(keys, dependency_graph(&plan), cfg);
        if pinned { self.natives(&plan, cfg); }
        // The archives enter the user's cache under the keys of their modules, which take the native libraries'.
        let (rows, verified) = self.available_natives(&plan);
        let got = self.admit_archives(&plan, &plan.native_fingerprints(&rows, &verified), downloads, cfg);
        match got {
            crate::build::dependency_cache::Got::Unpacked { .. } => 0,
            crate::build::dependency_cache::Got::Had => {
                log_line(cfg, "the workspace's dependencies are in the local cache, downloaded from the leap cache before");
                0
            }
            crate::build::dependency_cache::Got::Missing => {
                log_line(cfg, "the workspace's dependencies are not in the leap cache: `leap build` builds them from source");
                1
            }
        }
    }

    /// The manifest of the dependency package `package` for the release server's cache, with its packs, in `out`
    /// ([`crate::build::dependency_cache::Manifest`]): the exit status. It holds the index entries of the modules of the
    /// package's default targets (`@PACKAGE`) as a build of them in this workspace left them in the user's cache, but for
    /// those that depend on their path, which every user builds, under the package's key, and a pack of their artifacts;
    /// and, of the package whose closure the workspace's dependency set is, what the build derived from that set, which a
    /// first build would otherwise make again: a pack of its kernel image and one of its snapshot, with the set's roots,
    /// the package's modules the workspace's own import, which a consumer makes the set of itself.
    fn pack_dependencies(&self, out: &Path, package: &str, cfg: BuildCfg) -> i32 {
        let plan = self.plan(&[], cfg);
        let Some((_, key, top)) = self.archive_keys(&plan).into_iter().find(|(p, _, _)| p == package) else {
            fail(&format!("the workspace's manifest pins no dependency package `{package}` by git revision"))
        };
        let covered = self.plan(&[format!("@{package}")], cfg);
        let dependencies = covered.dependencies();
        let (native_rows, verified_natives) = self.available_natives(&covered);
        let native_keys = covered.native_fingerprints(&native_rows, &verified_natives);
        let cache = crate::build::user_cache::UserCache::open();
        let no_stand_ins = rustc_hash::FxHashMap::default();
        let entries = cached_entries(&cache, &load_set(&self.base), &dependencies, &covered.settings(), &native_keys, &self.dir, true, true, &no_stand_ins)
            .unwrap_or_else(|| fail(&format!("the user's cache lacks a module of `@{package}`: build it (`leap build @{package}`) first")));
        let kept: std::collections::HashSet<usize> = portable_pack_indices(&dependencies, &entries).into_iter().collect();
        let all: Vec<usize> = (0..dependencies.len()).filter(|&i| dependencies[i].package.as_deref() == Some(package)).collect();
        if all.is_empty() { fail(&format!("`@{package}` has no modules")); }
        let mine: Vec<usize> = all.iter().copied().filter(|i| kept.contains(i)).collect();
        let omitted = all.len() - mine.len();
        // The cache the entries are read from: the home cache, also when this run caches apart from it.
        let root = crate::elab::lean_meta::cache_base_dir().unwrap_or_else(crate::elab::lean_meta::cache_dir);
        let mut manifest = crate::build::dependency_cache::Manifest::default();
        let mut artifacts = Vec::with_capacity(mine.len());
        for &i in &mine {
            let (_, key, entry) = &entries[i];
            let path = root.join("index").join(crate::artifact::hex(key));
            let text = std::fs::read_to_string(&path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
            let value = serde_json::from_str(&text).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
            manifest.index.insert(crate::artifact::hex(key), value);
            let artifact = crate::artifact::path(cache.store(), &entry.artifact);
            artifacts.push(artifact.strip_prefix(&root).expect("the store in the user's cache").to_path_buf());
        }
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get() as u32);
        let (id, pack) = crate::build::dependency_cache::write_pack(&root, &artifacts, out, threads).unwrap_or_else(|e| fail(&e));
        manifest.packs.push(id);
        let mut bytes = std::fs::metadata(&pack).map_or(0, |m| m.len());
        // What the build derived from the workspace's dependency set, named by the manifest of the package whose closure
        // it is. A workspace that imports no dependency module (one that only requires the package, to build `@PACKAGE`)
        // has no set to derive from: its manifest names the package's modules alone.
        let mut with = "";
        if top && !plan.dependencies().is_empty() {
            let (rows, verified) = self.available_natives(&plan);
            let set = self.dependency_set(&plan, &plan.native_fingerprints(&rows, &verified), cfg.no_olean, true)
                .unwrap_or_else(|| fail("the user's cache lacks the workspace's dependency set: build the workspace (`leap build`) first"));
            let set = load_set(&set.dir);
            // The set's roots: the dependency modules the workspace's own import, each the package's, whose closure the set
            // is, which a consumer plans itself.
            let dependencies: std::collections::HashSet<&str> = plan.dependencies().into_iter().map(|m| m.name.as_str()).collect();
            let mut roots: Vec<String> = plan.modules.iter().filter(|m| m.package == plan.root)
                .flat_map(|m| m.imports.iter().map(|i| i.module.clone())).filter(|i| dependencies.contains(i.as_str())).collect();
            roots.sort();
            roots.dedup();
            let closure = plan.closure(&roots).expect("the roots, dependency modules");
            if let Some(m) = closure.iter().find(|m| roots.contains(&m.name) && m.package.as_deref() != Some(package)) {
                fail(&format!("the workspace imports {} of {}, not of `{package}`: its dependency set is not of `{package}`'s modules", m.name, m.package.as_deref().unwrap_or("no package")));
            }
            if !closure.iter().map(|m| m.name.as_str()).eq(set.modules[set.toolchain_len()..].iter().map(|m| m.header.module.as_str())) {
                fail("the workspace's dependency set is not the closure of the dependency modules its modules import");
            }
            let derived = crate::build::dependency_cache::derived_files(&root, &set.key()).unwrap_or_else(|e| fail(&e));
            let mut pack_of = |root: &Path, files: &[PathBuf]| {
                let (id, pack) = crate::build::dependency_cache::write_pack(root, files, out, threads).unwrap_or_else(|e| fail(&e));
                bytes += std::fs::metadata(&pack).map_or(0, |m| m.len());
                id
            };
            // The image in its slim form over the toolchain set's image, which every consumer of this binary has.
            let image = derived.image.map(|(dir, files)| {
                let temp = TempDir::new("leap-slim-image");
                let staging = temp.path();
                let (base, _lease) = crate::build::dependency_cache::toolchain_image(&root.join("snapshots"), &set.toolchain_key())
                    .unwrap_or_else(|| fail("the toolchain set's kernel image is not here: the set's image is packed over it"));
                let mut packed = Vec::new();
                for file in files {
                    if file == Path::new("kernel.image") {
                        crate::build::slim_image::write_file(&dir.join(&file), &base, &staging.join("kernel.slim"))
                            .unwrap_or_else(|e| fail(&format!("the set's kernel image: {e}")));
                        packed.push(PathBuf::from("kernel.slim"));
                    } else {
                        std::fs::copy(dir.join(&file), staging.join(&file)).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
                        packed.push(file);
                    }
                }
                pack_of(staging, &packed)
            });
            let snapshot = derived.snapshot.map(|files| pack_of(&root, &files));
            with = match (image.is_some(), snapshot.is_some()) {
                (true, true) => ", with the set's snapshot and kernel image",
                (true, false) => ", with the set's kernel image",
                (false, true) => ", with the set's snapshot",
                (false, false) => "",
            };
            manifest.derived = Some(crate::build::dependency_cache::DerivedRefs { set: crate::artifact::hex(&set.key()), roots, image, snapshot });
        }
        let path = crate::build::dependency_cache::write_manifest(&key, &manifest, out).unwrap_or_else(|e| fail(&e));
        if omitted == 0 {
            println!("packed {package} ({} modules{with}, {} MB): {}", mine.len(), bytes / 1_000_000, path.display());
        } else {
            println!("packed {package} ({} modules, {omitted} path-dependent omitted{with}, {} MB): {}", mine.len(), bytes / 1_000_000, path.display());
        }
        0
    }

    /// The workspace's set: the base set and the workspace's modules built so far.
    fn set(&self) -> PathBuf {
        self.state.join("set")
    }

    /// Where Lake places the executable for `exe` (typically `.lake/build/bin/<name>`), relative to the workspace.
    fn exe_path(&self, exe: &crate::build::plan::Exe) -> PathBuf {
        exe_output_path(&self.dir, &exe.file)
    }

    /// The executable `exe`'s file: a program executable (`crate::launch`) that runs the root's `main` from the
    /// workspace's set with its arguments, on the toolchain's base set.
    fn launcher(&self, exe: &crate::build::plan::Exe) {
        let modules = std::fs::read_to_string(self.set().join("modules.txt"))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", self.set().join("modules.txt").display())));
        let base = crate::build::deps::Layers::read(&self.set())
            .unwrap_or_else(|| fail(&format!("{}: a workspace set without layers", self.set().display()))).base;
        let toolchain = crate::build::deps::DependencySet::read_key(&self.base);
        let runtime = std::env::current_exe().expect("this executable").display().to_string();
        crate::launch::write_executable(&self.exe_path(exe), &crate::launch::Payload {
            runtime, toolchain: crate::artifact::hex(&toolchain), root: exe.root.clone(), modules, base });
    }
}

/// The archives of the workspace's dependency packages (`keys`, [`Workspace::archive_keys`]) downloaded and checked, not
/// yet in the user's cache ([`Workspace::admit_archives`]): a package whose download fails, with a warning, as missing.
/// The other packages' archives, small beside the top package's, download first, at once, with the top package's
/// manifest, and the top package's packs after them: a connection that starts while another carries a large archive
/// slows that one by far more than its own download takes (on leap-bench, Mathlib's archive of 284 MB took 19 s when
/// eight small ones began beside it and 8 s alone). Each download runs on its own thread, and they come in the order of
/// `keys`, each as it ends, so that the archives that came first are admitted while the others still download.
/// The top package's download also brings what its build derived from the dependency set, for a workspace of the
/// dependency modules `graph`.
fn download_archives(keys: Vec<(String, crate::artifact::Hash, bool)>, graph: crate::build::dependency_cache::DependencyGraph, cfg: BuildCfg)
    -> impl Iterator<Item = (String, crate::build::dependency_cache::Fetched)>
{
    use crate::build::dependency_cache::Fetched;
    // A run that caches apart from the read-only home cache takes cached modules from the home cache alone: an archive
    // unpacked into its own cache would never be read.
    let home = crate::elab::lean_meta::cache_base_dir();
    let others = keys.iter().filter(|(_, _, top)| !top).count();
    let (ended, others_ended) = std::sync::mpsc::channel::<()>();
    let mut others_ended = Some(others_ended);
    let downloads: Vec<std::thread::JoinHandle<(String, Fetched)>> = keys.into_iter().map(|(package, key, top)| {
        let home = home.clone();
        let ended = (!top).then(|| ended.clone());
        let others_ended = top.then(|| others_ended.take().expect("one top package"));
        let graph = top.then(|| graph.clone());
        std::thread::spawn(move || {
            let fetched = match home {
                Some(home) => if crate::build::dependency_cache::had(&key, &home) { Fetched::Had } else { Fetched::Missing },
                None => {
                    // The top package's manifest, small, downloads beside the others' archives, and its packs after them.
                    let downloading = || {
                        if let Some(others_ended) = others_ended {
                            for _ in 0..others { if others_ended.recv().is_err() { break; } }
                        }
                        log_line(cfg, &format!("Downloading {package} from the leap cache..."));
                    };
                    // The top package's archive, the largest, shows its progress.
                    crate::build::dependency_cache::download(&key, &crate::elab::lean_meta::cache_dir(), graph.as_ref(), top, downloading)
                        .unwrap_or_else(|e| { log_warn(cfg, &format!("warning: the leap cache: {package}: {e}")); Fetched::Missing })
                }
            };
            if let Some(ended) = ended { let _ = ended.send(()); }
            (package, fetched)
        })
    }).collect();
    drop(ended);
    downloads.into_iter().map(|d| d.join().expect("a download"))
}

/// The workspace's dependency modules, of its plan `plan`, in order, each with its imports among them.
fn dependency_graph(plan: &Plan) -> crate::build::dependency_cache::DependencyGraph {
    let deps = plan.dependencies();
    let names: std::collections::HashSet<&str> = deps.iter().map(|m| m.name.as_str()).collect();
    crate::build::dependency_cache::DependencyGraph(deps.iter().map(|m| {
        (m.name.clone(), m.imports.iter().map(|i| i.module.clone()).filter(|i| names.contains(i.as_str())).collect())
    }).collect())
}

fn exe_output_path(ws_dir: &Path, exe_file: &Path) -> PathBuf {
    ws_dir.join(exe_file)
}

/// Which stream currently holds an unterminated ANSI transient progress line (`0 = none`, `1 = stdout`, `2 = stderr`).
static TRANSIENT_STREAM: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

const ANSI_CLEAR_LINE: &str = "\x1B[2K\r";

fn stream_code(stream: LogStream) -> u8 {
    match stream {
        LogStream::Build => 1,
        LogStream::Other => 2,
    }
}

fn clear_transient_on(stream: LogStream, w: &mut dyn std::io::Write) {
    let code = stream_code(stream);
    if TRANSIENT_STREAM
        .compare_exchange(
            code,
            0,
            std::sync::atomic::Ordering::AcqRel,
            std::sync::atomic::Ordering::Acquire,
        )
        .is_ok()
    {
        let _ = w.write_all(ANSI_CLEAR_LINE.as_bytes());
    }
}

fn clear_any_transient() {
    use std::io::Write;
    let prev = TRANSIENT_STREAM.swap(0, std::sync::atomic::Ordering::AcqRel);
    match prev {
        1 => {
            let mut out = std::io::stdout().lock();
            let _ = out.write_all(ANSI_CLEAR_LINE.as_bytes());
            let _ = out.flush();
        }
        2 => {
            let mut err = std::io::stderr().lock();
            let _ = err.write_all(ANSI_CLEAR_LINE.as_bytes());
            let _ = err.flush();
        }
        _ => {}
    }
}

fn chalk_ansi(code: &str, text: &str) -> String {
    format!("\x1B[{code}m{text}\x1B[m")
}

fn write_log_line(cfg: BuildCfg, line: &str, transient: bool) {
    use std::io::Write;
    let write_to = |w: &mut dyn Write| {
        if cfg.use_ansi && transient {
            let _ = write!(w, "{ANSI_CLEAR_LINE}{line}");
            TRANSIENT_STREAM.store(stream_code(cfg.stream), std::sync::atomic::Ordering::Release);
        } else {
            clear_transient_on(cfg.stream, w);
            let _ = writeln!(w, "{line}");
        }
        let _ = w.flush();
    };
    match cfg.stream {
        LogStream::Build => {
            let mut out = std::io::stdout().lock();
            write_to(&mut out);
        }
        LogStream::Other => {
            let mut err = std::io::stderr().lock();
            write_to(&mut err);
        }
    }
}

fn log_line(cfg: BuildCfg, line: &str) {
    if cfg.show_info() {
        write_log_line(cfg, line, false);
    }
}

/// Ephemeral build-phase status banner: replaced in place on a TTY, plain line otherwise.
fn log_progress(cfg: BuildCfg, line: &str) {
    if cfg.show_info() {
        write_log_line(cfg, line, true);
    }
}

fn log_warn(cfg: BuildCfg, line: &str) {
    if !cfg.is_raw_lean() && cfg.out_level <= LogLevel::Warning {
        write_log_line(cfg, line, false);
    }
}

fn check_received_signal() {
    let sig = leap_sys::process::received_signal();
    if sig != 0 {
        exit_clean(128 + sig);
    }
}

/// Configure `cmd` to run in its own process group and die immediately (`SIGKILL`) if `leap` dies (even on `SIGKILL`).
fn prepare_managed_child(cmd: &mut Command) {
    leap_sys::process::install_managed_child_signals();
    leap_sys::process::managed_child_cmd(cmd);
}

struct ActiveChildGuard {
    pgid: i32,
    disarmed: bool,
}

impl ActiveChildGuard {
    fn arm(child_pid: u32) -> Self {
        let pgid = child_pid as i32;
        leap_sys::process::set_active_child_pgid(pgid);
        let sig = leap_sys::process::received_signal();
        if sig != 0 {
            #[cfg(unix)]
            let _ = leap_sys::process::kill(pgid, true);
            leap_sys::process::set_active_child_pgid(0);
            exit_clean(128 + sig);
        }
        Self { pgid, disarmed: false }
    }

    fn disarm(&mut self) {
        self.disarmed = true;
        leap_sys::process::set_active_child_pgid(0);
    }
}

impl Drop for ActiveChildGuard {
    fn drop(&mut self) {
        if !self.disarmed {
            leap_sys::process::set_active_child_pgid(0);
            #[cfg(unix)]
            if self.pgid > 0 {
                let _ = leap_sys::process::kill(self.pgid, true);
            }
        }
    }
}

/// A workspace's selection of a baseline (`.lake/leap/baseline.json`, [`Workspace::cache_get_baseline`]): the producer
/// and its toolchain set's key, the artifact format and the toolchain set's key of the binary that took it, the
/// workspace's dependency packages with the keys of the producer's manifests of them (of their revisions and own pins),
/// its dependency modules in order with their packages and artifacts, and the set's name under `.lake/leap/baselines`
/// ([`baseline_set_name`]).
#[derive(serde::Serialize, serde::Deserialize)]
struct BaselineSelection {
    producer: String,
    base_key: String,
    format: String,
    toolchain: String,
    packages: Vec<(String, String)>,
    modules: Vec<(String, String, String)>,
    set: String,
}

/// The name of the baseline set of the modules of `base`, the toolchain set, then the dependency modules of the artifacts
/// `hashes` in order (`.lake/leap/baselines/NAME`): BLAKE3 of the artifacts and the set's layers, in lowercase hex.
fn baseline_set_name(base: &crate::build::deps::DependencySet, hashes: &[crate::artifact::Hash]) -> String {
    let mut key = blake3::Hasher::new();
    for hash in base.modules.iter().map(|m| &m.hash).chain(hashes) { key.update(hash); }
    key.update(crate::build::deps::Layers::over(base).text().as_bytes());
    key.finalize().to_hex().to_string()
}

/// Whether `dir` is the baseline set of `base`'s modules and then `modules` (name and artifact, in order), whole: complete,
/// of those layers and of those modules with those artifacts, each linked in its store.
fn check_baseline_set(dir: &Path, base: &crate::build::deps::DependencySet, modules: &[(String, crate::artifact::Hash)]) -> Result<(), String> {
    if !crate::build::deps::DependencySet::is_complete(dir) { return Err("not complete".into()); }
    let layers = std::fs::read_to_string(dir.join("layers")).map_err(|e| format!("layers: {e}"))?;
    if layers != crate::build::deps::Layers::over(base).text() { return Err("other layers".into()); }
    let listed = std::fs::read_to_string(dir.join("modules.txt")).map_err(|e| format!("modules.txt: {e}"))?;
    let expected: String = base.modules.iter().map(|m| (m.header.module.as_str(), &m.hash))
        .chain(modules.iter().map(|(m, h)| (m.as_str(), h)))
        .map(|(m, h)| format!("{m} {}\n", crate::artifact::hex(h))).collect();
    if listed != expected { return Err("other modules or artifacts".into()); }
    let store = dir.join("artifacts");
    let missing = base.modules.iter().map(|m| &m.hash).chain(modules.iter().map(|(_, h)| h))
        .find(|h| !crate::artifact::path(&store, h).is_file());
    match missing {
        Some(h) => Err(format!("no artifact {}", crate::artifact::hex(h))),
        None => Ok(()),
    }
}

/// Whether an artifact's direct imports `direct` are the plan's imports `planned` of its module, in order, repeats
/// included, each with its flags.
fn direct_imports_are(direct: &[crate::artifact::DirectImport], planned: &[crate::build::plan::Import]) -> bool {
    direct.len() == planned.len() && direct.iter().zip(planned).all(|(d, p)| {
        d.module == p.module && d.public == p.is_exported && d.all == p.import_all && d.meta == p.is_meta
    })
}

/// Whether an artifact's manifest `imports` is the import closure `closure` (positions in the set, a bit each, of the
/// modules `index` names) with each module's artifact of `hashes`, each once, none a stand-in.
fn manifest_is_closure(imports: &[crate::artifact::Import], closure: &[u64], index: &std::collections::HashMap<&str, usize>,
    hashes: &[crate::artifact::Hash]) -> bool
{
    let mut seen = vec![0u64; closure.len()];
    for i in imports {
        let Some(&j) = index.get(i.module.as_str()) else { return false };
        let (w, bit) = (j / 64, 1u64 << (j % 64));
        if i.stand_in || closure[w] & bit == 0 || seen[w] & bit != 0 || hashes.get(j) != Some(&i.hash) { return false; }
        seen[w] |= bit;
    }
    seen == closure
}

/// Packed workspace dependency set directory together with the sparse non-empty diagnostic messages
/// recorded for its modules, so warm builds can replay upstream dependency warnings without re-reading
/// every dependency's `UserCache` entry.
struct PackedDeps {
    dir: PathBuf,
    messages: Vec<(String, String)>,
}

/// Pack a downward-closed list of cached dependency modules (`deps` aligned 1-to-1 with `entries`) in canonical
/// import order under `sets_root/KEY`, reusing an existing complete set when present.
fn pack_canonical_dependency_set_in(
    sets_root: &Path,
    base: &crate::build::deps::DependencySet,
    head: &Path,
    store: &Path,
    deps: &[&crate::build::plan::Module],
    entries: &[(String, crate::artifact::Hash, crate::build::user_cache::Entry)],
) -> PackedDeps {
    assert_eq!(deps.len(), entries.len(), "dependency modules and cache entries must align");
    let index: rustc_hash::FxHashMap<&str, usize> =
        deps.iter().enumerate().map(|(k, m)| (m.name.as_str(), k)).collect();
    let order = crate::artifact::canonical_order(
        &(0..deps.len()).collect::<Vec<_>>(),
        &|k| deps[k].imports.iter().filter_map(|i| index.get(i.module.as_str()).copied()).collect(),
        &|k| deps[k].name.clone(),
    );
    let modules: Vec<(String, crate::artifact::Hash)> =
        order.iter().map(|&k| (entries[k].0.clone(), entries[k].2.artifact)).collect();
    let messages: Vec<(String, String)> = order
        .iter()
        .filter_map(|&k| {
            let (ref name, _, ref entry) = entries[k];
            (!entry.messages.is_empty()).then(|| (name.clone(), entry.messages.clone()))
        })
        .collect();
    let mut key = blake3::Hasher::new();
    for hash in base.modules.iter().map(|m| &m.hash).chain(modules.iter().map(|(_, h)| h)) {
        key.update(hash);
    }
    key.update(crate::build::deps::Layers::over(base).text().as_bytes());
    let dir = sets_root.join(key.finalize().to_hex().as_str());
    if !crate::build::deps::DependencySet::is_complete(&dir) {
        crate::build::deps::DependencySet::write(
            &dir,
            base,
            store,
            &modules,
            head,
            Some(crate::build::deps::Layers::over(base)),
        ).unwrap_or_else(|e| fail(&e));
    }
    PackedDeps { dir, messages }
}

/// Result of resolving cached workspace dependencies into a canonical dependency set.
enum DependencySetMatch {
    /// Every dependency module is cached; `packed` is the complete dependency set.
    Complete(PackedDeps),
    /// A substantial downward-closed subset of dependency modules (`covered`) is cached and packed into `packed`.
    Partial { packed: PackedDeps, covered: rustc_hash::FxHashSet<String> },
    /// Too few dependency modules are cached to form a reusable dependency set.
    None,
}

/// Which modules must end the build with exact (non-`ifaceHit`) manifests in `.lake/leap/set`:
/// `All` when `LEAP_EXACT_SET=1` (e.g. LSP dependency builds), `Targets(roots)` for executable roots
/// whose launchers require their transitive import closure in `set`, or `None` for plain library builds.
enum ExactSet {
    None,
    All,
    Targets(Vec<String>),
}

/// User-requested target scope for diagnostic reporting and failure gating, kept distinct from
/// opportunistic build scheduling (such as rebuilding unrelated kept dependencies to pack the
/// shared dependency set on a dependency-set miss).
struct ReportScope<'a, 'm> {
    targets: rustc_hash::FxHashSet<&'a str>,
    needed: rustc_hash::FxHashSet<&'m str>,
    /// Exact CLI file argument for the target in `RawLean` mode (stock `lean` uses this verbatim as `msg.fileName`).
    raw_target_file: Option<&'a str>,
    /// Modules without an `irArts` job: requested only for their elaboration artifacts (`M:olean`, `M:elabArts`)
    /// and imported by no module of the build.
    no_ir_arts: rustc_hash::FxHashSet<String>,
}

impl<'a, 'm> ReportScope<'a, 'm> {
    fn new(plan: &'m Plan, requested_targets: &'a [String], raw_target_file: Option<&'a str>) -> Self {
        let targets = requested_targets.iter().map(String::as_str).collect();
        let needed = transitive_module_closure(plan, requested_targets);
        let no_ir_arts = if plan.elab_only_targets.is_empty() {
            Default::default()
        } else {
            let imported: rustc_hash::FxHashSet<String> = plan
                .modules
                .iter()
                .filter(|m| needed.contains(m.name.as_str()))
                .flat_map(|m| m.imports.iter().map(|imp| imp.module.replace(['«', '»'], "")))
                .collect();
            plan.elab_only_targets
                .iter()
                .map(|m| m.replace(['«', '»'], ""))
                .filter(|m| !imported.contains(m))
                .collect()
        };
        Self { targets, needed, raw_target_file, no_ir_arts }
    }

    /// Borrow the remaining module names from the file index so the plan can be dropped.
    fn for_stream<'f>(self, files: &rustc_hash::FxHashMap<&'f str, &Path>) -> ReportScope<'a, 'f> {
        let needed = files.keys().copied().filter(|name| self.needed.contains(*name)).collect();
        ReportScope { targets: self.targets, needed, raw_target_file: self.raw_target_file, no_ir_arts: self.no_ir_arts }
    }
}

/// Transitive import closure of `roots` within `plan.modules`, used to scope diagnostic replay and
/// failure gating to modules actually imported by (or equal to) the user-requested targets.
fn transitive_module_closure<'a>(plan: &'a Plan, roots: &[String]) -> rustc_hash::FxHashSet<&'a str> {
    let by_name: rustc_hash::FxHashMap<&'a str, usize> = plan
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    let mut visited: rustc_hash::FxHashSet<&'a str> = Default::default();
    let mut stack: Vec<usize> = Vec::new();
    for root in roots {
        if let Some(&idx) = by_name.get(root.as_str()) {
            stack.push(idx);
        } else {
            let unescaped = root.replace(['«', '»'], "");
            if let Some(&idx) = by_name.get(unescaped.as_str()) {
                stack.push(idx);
            }
        }
    }
    while let Some(i) = stack.pop() {
        let m = &plan.modules[i];
        if !visited.insert(m.name.as_str()) {
            continue;
        }
        for imp in &m.imports {
            if let Some(&j) = by_name.get(imp.module.as_str())
                && !visited.contains(plan.modules[j].name.as_str())
            {
                stack.push(j);
            }
        }
    }
    visited
}

/// Format and write one module's status row (and its messages, if any) in Lake's format, reading
/// its messages from `out/{module}.messages`.
/// Returns `Some(module)` if the module failed (including under `--wfail` / `--iofail` / `--fail-level`).
#[allow(clippy::too_many_arguments)]
fn emit_status_row(
    display_root: &Path,
    files: &rustc_hash::FxHashMap<&str, &Path>,
    plan_warnings: &rustc_hash::FxHashMap<&str, &[String]>,
    out: &Path,
    row: &serde_json::Value,
    index: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
) -> Vec<String> {
    let Some(m) = row["module"].as_str() else { return Vec::new() };
    let messages = std::fs::read_to_string(out.join(format!("{m}.messages"))).unwrap_or_default();
    emit_status_row_with_messages(display_root, files, plan_warnings, row, &messages, index, total, cfg, is_deps, scope)
}

#[allow(clippy::too_many_arguments)]
fn emit_status_row_with_messages(
    display_root: &Path,
    files: &rustc_hash::FxHashMap<&str, &Path>,
    plan_warnings: &rustc_hash::FxHashMap<&str, &[String]>,
    row: &serde_json::Value,
    messages: &str,
    index: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
) -> Vec<String> {
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();
    emit_status_row_to_writers(
        display_root,
        files,
        plan_warnings,
        row,
        messages,
        index,
        total,
        cfg,
        is_deps,
        scope,
        &mut stdout,
        &mut stderr,
    )
}

#[derive(Clone, Copy)]
struct StatusRowRef<'a> {
    module: &'a str,
    status: Option<&'a str>,
    cached: bool,
    olean: bool,
    elapsed_ms: Option<u64>,
    reason: Option<&'a str>,
}

#[allow(clippy::too_many_arguments)]
fn emit_status_row_to_writers(
    display_root: &Path,
    files: &rustc_hash::FxHashMap<&str, &Path>,
    plan_warnings: &rustc_hash::FxHashMap<&str, &[String]>,
    row: &serde_json::Value,
    messages: &str,
    index: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
    stdout_w: &mut dyn std::io::Write,
    stderr_w: &mut dyn std::io::Write,
) -> Vec<String> {
    let status = row["status"].as_str();
    if status == Some("blocked") && cfg.is_raw_lean() {
        return Vec::new();
    }
    let m = row["module"].as_str().expect("a status row's module");
    let row_ref = StatusRowRef {
        module: m,
        status,
        cached: row["cached"] == true,
        olean: row["olean"] == true,
        elapsed_ms: row["elapsedMs"].as_u64(),
        reason: row["reason"].as_str(),
    };
    emit_status_row_ref_to_writers(
        &mut |stripped| {
            files
                .get(stripped)
                .map(|f| f.strip_prefix(display_root).unwrap_or(f).display().to_string())
                .unwrap_or_default()
        },
        plan_warnings,
        row_ref,
        messages,
        index,
        total,
        cfg,
        is_deps,
        scope,
        stdout_w,
        stderr_w,
    )
}

#[allow(clippy::too_many_arguments)]
fn emit_status_row_ref_to_writers(
    file_of: &mut dyn FnMut(&str) -> String,
    plan_warnings: &rustc_hash::FxHashMap<&str, &[String]>,
    row: StatusRowRef<'_>,
    messages: &str,
    index: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
    stdout_w: &mut dyn std::io::Write,
    stderr_w: &mut dyn std::io::Write,
) -> Vec<String> {
    let status = row.status;
    if status == Some("blocked") && cfg.is_raw_lean() {
        return Vec::new();
    }
    let m = row.module;
    let stripped: std::borrow::Cow<'_, str> = if m.contains(['«', '»']) {
        std::borrow::Cow::Owned(m.replace(['«', '»'], ""))
    } else {
        std::borrow::Cow::Borrowed(m)
    };
    let in_needed = scope.needed.contains(m) || scope.needed.contains(stripped.as_ref());
    if !in_needed {
        return Vec::new();
    }
    let is_target = scope.targets.contains(m) || scope.targets.contains(stripped.as_ref());
    if let OutputMode::RawLean { include_end_pos } = cfg.output {
        let file = file_of(stripped.as_ref());
        if is_target {
            let target_file = scope.raw_target_file.unwrap_or(file.as_str());
            let lines = raw_lean_messages(messages, target_file, include_end_pos);
            let max_lv = lines.iter().map(|(severity, _)| LogLevel::of_severity(severity)).max();
            let has_error = max_lv == Some(LogLevel::Error);
            let log_failed = max_lv.is_some_and(|lv| lv >= cfg.fail_level);
            let row_failed = status != Some("built") || has_error || log_failed;
            for (_, text) in &lines {
                stdout_w.write_all(text.as_bytes()).expect("write lean output");
            }
            let _ = stdout_w.flush();
            if status == Some("failed") && !has_error {
                writeln!(stderr_w, "error: {m}: {}", row.reason.unwrap_or("failed"))
                    .expect("write lean error");
                let _ = stderr_w.flush();
            }
            return row_failed.then(|| m.to_owned()).into_iter().collect();
        }
        let lines = raw_lean_messages(messages, &file, include_end_pos);
        let has_error = lines.iter().any(|(severity, _)| *severity == "error");
        let row_failed = status != Some("built") || has_error;
        if !row_failed {
            return Vec::new();
        }
        for (_, text) in &lines {
            stderr_w.write_all(text.as_bytes()).expect("write dependency error");
        }
        if status == Some("failed") && !has_error {
            writeln!(stderr_w, "error: {m}: {}", row.reason.unwrap_or("failed"))
                .expect("write dependency error");
        }
        let _ = stderr_w.flush();
        return vec![m.to_owned()];
    }

    let w: &mut dyn std::io::Write = match cfg.stream {
        LogStream::Build => stdout_w,
        LogStream::Other => stderr_w,
    };
    let denom = total.max(index);
    let progress = format!("[{index}/{denom}]");
    if status == Some("blocked") {
        // A module whose imports failed: its job fails with them, its log the import info's warnings, logged before
        // the imports are fetched; its `irArts` job fails with it and logs nothing.
        let warnings = plan_warnings.get(stripped.as_ref()).copied().unwrap_or_default();
        let lv = (!warnings.is_empty()).then_some(LogLevel::Warning);
        let failed = (cfg.replay_deps || is_target) && lv.is_some_and(|lv| lv >= cfg.fail_level);
        let has_output = failed || lv.is_some_and(|lv| lv >= cfg.out_level);
        let verbose_progress = cfg.show_progress() && !cfg.use_ansi && cfg.is_verbose();
        if has_output || verbose_progress {
            clear_transient_on(cfg.stream, w);
            let icon = if has_output { '⚠' } else { '✔' };
            let verb = if failed { "Running" } else { "Ran" };
            let header = format!("{icon} {progress} {verb} {m}");
            writeln!(w, "{}", format_status_header(&header, cfg.use_ansi, false, has_output, lv)).expect("write the build's log");
            if has_output {
                for warning in warnings {
                    writeln!(w, "{warning}").expect("write the build's log");
                }
            }
        }
        if verbose_progress && !scope.no_ir_arts.contains(stripped.as_ref()) {
            writeln!(w, "✔ {progress} Ran {m}:irArts").expect("write the build's log");
        }
        let _ = w.flush();
        return failed.then(|| m.to_owned()).into_iter().collect();
    }
    let mut lines: Vec<(&'static str, String)> = plan_warnings
        .get(stripped.as_ref())
        .map(|ws| ws.iter().map(|w| ("warning", w.clone())).collect())
        .unwrap_or_default();
    if !messages.is_empty() {
        let file = file_of(stripped.as_ref());
        lines.extend(lake_messages(messages, &file));
    }
    let max_lv = lines.iter().map(|(severity, _)| LogLevel::of_severity(severity)).max();
    let has_error = max_lv == Some(LogLevel::Error);
    let cached = row.cached;
    if !cfg.replay_deps && cached && status == Some("built") && !has_error && !is_target {
        return Vec::new();
    }
    let log_failed = (cfg.replay_deps || is_target) && max_lv.is_some_and(|lv| lv >= cfg.fail_level);
    let row_failed = status != Some("built") || has_error || log_failed;
    let has_output = row_failed || max_lv.is_some_and(|lv| lv >= cfg.out_level);
    let show_cached = cfg.is_verbose();
    let _ = is_deps;
    let show_job = has_output || (cfg.show_progress() && (!cached || show_cached));
    if !show_job {
        return Vec::new();
    }

    let icon = if has_output {
        match max_lv {
            Some(LogLevel::Error) => '✖',
            Some(LogLevel::Warning) => '⚠',
            Some(LogLevel::Info | LogLevel::Trace) => 'ℹ',
            None => '✖',
        }
    } else {
        '✔'
    };
    let elapsed = if !cached {
        row.elapsed_ms
            .map(|ms| format!(" ({})", format_duration_ms(ms)))
            .unwrap_or_default()
    } else {
        String::new()
    };
    let mut failed: Vec<String> = row_failed.then(|| m.to_owned()).into_iter().collect();
    let header = match status {
        Some("built") if cached && !has_output => format!("{icon} {progress} Cached {m}"),
        Some("built") if cached && !has_error => format!("{icon} {progress} Replayed {m}"),
        Some("built") if !has_error && row.olean => format!("{icon} {progress} Converted {m}{elapsed}"),
        Some("built") if !has_error => format!("{icon} {progress} Built {m}{elapsed}"),
        _ => format!("✖ {progress} Building {m}{elapsed}"),
    };
    let styled_header = format_status_header(&header, cfg.use_ansi, row_failed, has_output, max_lv);
    if cfg.use_ansi && !has_output {
        write!(w, "{ANSI_CLEAR_LINE}{styled_header}").expect("write the build's log");
        TRANSIENT_STREAM.store(stream_code(cfg.stream), std::sync::atomic::Ordering::Release);
        let _ = w.flush();
        return failed;
    }
    clear_transient_on(cfg.stream, w);
    writeln!(w, "{styled_header}").expect("write the build's log");
    if has_output {
        let min_msg_lv = if row_failed { LogLevel::Trace } else { cfg.out_level };
        for (severity, line) in &lines {
            if LogLevel::of_severity(severity) >= min_msg_lv {
                writeln!(w, "{line}").expect("write the build's log");
            }
        }
    }
    if status == Some("failed") && !has_error {
        writeln!(w, "error: {m}: {}", row.reason.unwrap_or("failed"))
            .expect("write the build's log");
    }
    // Lake's `irArts` job of the module consumes its import info too, so its log repeats the import info's warnings
    // whenever the module's own job runs or replays. When the module's job fails, the `irArts` job fails with it and
    // logs nothing.
    if matches!(status, Some("built" | "failed")) && !scope.no_ir_arts.contains(stripped.as_ref()) {
        let warnings = if status == Some("built") {
            plan_warnings.get(stripped.as_ref()).copied().unwrap_or_default()
        } else {
            &[]
        };
        let ir_lv = (!warnings.is_empty()).then_some(LogLevel::Warning);
        let ir_failed = (cfg.replay_deps || is_target) && ir_lv.is_some_and(|lv| lv >= cfg.fail_level);
        let ir_output = ir_failed || ir_lv.is_some_and(|lv| lv >= cfg.out_level);
        if ir_output || (cfg.show_progress() && !cfg.use_ansi && cfg.is_verbose()) {
            let icon = if ir_output { '⚠' } else { '✔' };
            let verb = if ir_failed { "Running" } else { "Ran" };
            let header = format!("{icon} {progress} {verb} {m}:irArts");
            writeln!(w, "{}", format_status_header(&header, cfg.use_ansi, false, ir_output, ir_lv))
                .expect("write the build's log");
            if ir_output {
                for warning in warnings {
                    writeln!(w, "{warning}").expect("write the build's log");
                }
            }
        }
        if ir_failed {
            failed.push(format!("{m}:irArts"));
        }
    }
    let _ = w.flush();
    failed
}

fn format_status_header(
    header: &str,
    use_ansi: bool,
    row_failed: bool,
    has_output: bool,
    max_lv: Option<LogLevel>,
) -> String {
    if !use_ansi {
        return header.to_owned();
    }
    let color = if row_failed {
        "1;31"
    } else if has_output {
        match max_lv {
            Some(LogLevel::Error) => "1;31",
            Some(LogLevel::Warning) => "1;33",
            Some(LogLevel::Info | LogLevel::Trace) => "1;34",
            None => "1;31",
        }
    } else {
        "1;32"
    };
    chalk_ansi(color, header)
}

/// Emit all rows for the `cached_build` fast path directly from the in-memory `hits`, avoiding
/// re-reading `out/status.jsonl`, parsing `serde_json::Value` per module, reading absent `.messages`
/// files from disk, and building a full-plan file map when no row has messages or `RawLean` output.
#[allow(clippy::too_many_arguments)]
fn report_cached_build_rows(
    display_root: &Path,
    plan: &Plan,
    hits: &[(String, crate::build::user_cache::Entry, bool)],
    index_offset: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
) -> Vec<String> {
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();
    report_cached_build_rows_to_writers(
        display_root,
        plan,
        hits,
        index_offset,
        total,
        cfg,
        is_deps,
        scope,
        &mut stdout,
        &mut stderr,
    )
}

#[allow(clippy::too_many_arguments)]
fn report_cached_build_rows_to_writers(
    display_root: &Path,
    plan: &Plan,
    hits: &[(String, crate::build::user_cache::Entry, bool)],
    index_offset: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
    stdout_w: &mut dyn std::io::Write,
    stderr_w: &mut dyn std::io::Write,
) -> Vec<String> {
    let mut files: Option<rustc_hash::FxHashMap<&str, &Path>> = None;
    let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = plan
        .modules
        .iter()
        .filter(|m| !m.warnings.is_empty())
        .map(|m| (m.name.as_str(), m.warnings.as_slice()))
        .collect();
    let total = total.max(index_offset + hits.len());
    let mut failed = Vec::new();
    for (i, (m, entry, _)) in hits.iter().enumerate() {
        let row = StatusRowRef {
            module: m.as_str(),
            status: Some("built"),
            cached: true,
            olean: false,
            elapsed_ms: None,
            reason: None,
        };
        failed.extend(emit_status_row_ref_to_writers(
            &mut |stripped| {
                let map = files.get_or_insert_with(|| {
                    plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect()
                });
                map.get(stripped)
                    .map(|f| f.strip_prefix(display_root).unwrap_or(f).display().to_string())
                    .unwrap_or_default()
            },
            &plan_warnings,
            row,
            &entry.messages,
            index_offset + i + 1,
            total,
            cfg,
            is_deps,
            scope,
            stdout_w,
            stderr_w,
        ));
    }
    failed
}

/// Emit all rows already present in `out/status.jsonl` (test reference for [`report_cached_build_rows`]).
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
fn report_build_rows_to_writers(
    display_root: &Path,
    plan: &Plan,
    out: &Path,
    index_offset: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
    stdout_w: &mut dyn std::io::Write,
    stderr_w: &mut dyn std::io::Write,
) -> Vec<String> {
    let files: rustc_hash::FxHashMap<&str, &Path> = plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
    let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = plan
        .modules
        .iter()
        .filter(|m| !m.warnings.is_empty())
        .map(|m| (m.name.as_str(), m.warnings.as_slice()))
        .collect();
    let text = std::fs::read_to_string(out.join("status.jsonl")).expect("the build's status");
    let rows: Vec<serde_json::Value> = text.lines().filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str::<serde_json::Value>(l).expect("a status row"))
        .collect();
    let total = total.max(index_offset + rows.len());
    let mut failed = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        let Some(m) = row["module"].as_str() else { continue };
        let messages = std::fs::read_to_string(out.join(format!("{m}.messages"))).unwrap_or_default();
        failed.extend(emit_status_row_to_writers(
            display_root,
            &files,
            &plan_warnings,
            row,
            &messages,
            index_offset + i + 1,
            total,
            cfg,
            is_deps,
            scope,
            stdout_w,
            stderr_w,
        ));
    }
    failed
}

fn format_phase_progress(row: &serde_json::Value) -> Option<String> {
    let phase = row["phase"].as_str()?;
    if phase == "save-ws-kernel" {
        return Some("Saving workspace kernel image...".into());
    }
    let done = row["done"].as_u64()?;
    let total = row["total"].as_u64()?;
    let label = match phase {
        "restore" => "Restoring cached modules",
        "dep-kernel" => "Preparing dependency kernel image",
        _ => return None,
    };
    Some(format!("{label} ({done}/{total})..."))
}

/// Adaptive poll interval for [`run_build_streaming`]: stay responsive right after launch and
/// right after a module row lands (when single-edit builds exit within a few milliseconds), and
/// back off during longer quiet stretches so multi-minute builds burn negligible CPU.
fn stream_poll_interval(elapsed: std::time::Duration, since_activity: std::time::Duration) -> std::time::Duration {
    if elapsed < std::time::Duration::from_millis(250) || since_activity < std::time::Duration::from_millis(100) {
        std::time::Duration::from_millis(2)
    } else if elapsed < std::time::Duration::from_secs(2) || since_activity < std::time::Duration::from_secs(2) {
        std::time::Duration::from_millis(5)
    } else {
        std::time::Duration::from_millis(15)
    }
}

/// Run a child `leap-elab build` process in a managed process group while streaming completed module
/// rows live from `out/progress.jsonl` (multi-lane builds) or `out/status.jsonl` (single-lane builds).
#[allow(clippy::too_many_arguments)]
fn run_build_streaming(
    build: &mut Command,
    out: &Path,
    log_path: &Path,
    display_root: &Path,
    files: &rustc_hash::FxHashMap<&str, &Path>,
    stream_warnings: &rustc_hash::FxHashMap<String, Vec<String>>,
    index_offset: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
    scope: &ReportScope<'_, '_>,
) -> Vec<String> {
    use std::io::{Read, Seek, SeekFrom};
    check_received_signal();
    prepare_managed_child(build);
    let log_file = std::fs::File::create(log_path).unwrap_or_else(|e| fail(&format!("{}: {e}", log_path.display())));
    let errors = crate::build::output::Errors::for_build(build).unwrap_or_else(|e| fail(&format!("open abstract Unix socket for build diagnostics: {e}")));
    let mut child = build
        .stdout(log_file.try_clone().expect("the build's log"))
        .stderr(log_file)
        .spawn()
        .expect("run the build");
    let mut guard = ActiveChildGuard::arm(child.id());

    let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = stream_warnings
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_slice()))
        .collect();
    let progress_path = out.join("progress.jsonl");
    let status_path = out.join("status.jsonl");
    let mut progress_offset: u64 = 0;
    let mut status_offset: u64 = 0;
    let mut seen: usize = 0;
    let mut seen_modules: rustc_hash::FxHashSet<String> = Default::default();
    let mut failed: Vec<String> = Vec::new();
    let started = std::time::Instant::now();
    let mut last_activity = started;
    let mut startup_noted = false;

    let drain_file = |path: &Path, offset: &mut u64, seen: &mut usize, seen_modules: &mut rustc_hash::FxHashSet<String>, failed: &mut Vec<String>, startup_noted: &mut bool| {
        let Ok(mut f) = std::fs::File::open(path) else { return };
        if f.seek(SeekFrom::Start(*offset)).is_err() { return; }
        let mut buf = String::new();
        if f.read_to_string(&mut buf).is_err() || buf.is_empty() { return; }
        let Some(last_nl) = buf.rfind('\n') else { return };
        let complete = &buf[..=last_nl];
        *offset += complete.len() as u64;
        for line in complete.lines() {
            if line.trim().is_empty() { continue; }
            if let Ok(row) = serde_json::from_str::<serde_json::Value>(line) {
                if let Some(module) = row["module"].as_str() {
                    if !seen_modules.insert(module.to_owned()) { continue; }
                    *seen += 1;
                    failed.extend(emit_status_row(display_root, files, &plan_warnings, out, &row, index_offset + *seen, total, cfg, is_deps, scope));
                } else if let Some(msg) = format_phase_progress(&row) {
                    *startup_noted = true;
                    log_progress(cfg, &msg);
                }
            }
        }
    };

    let status = loop {
        let prev_seen = seen;
        if progress_path.is_file() {
            drain_file(&progress_path, &mut progress_offset, &mut seen, &mut seen_modules, &mut failed, &mut startup_noted);
        } else {
            drain_file(&status_path, &mut status_offset, &mut seen, &mut seen_modules, &mut failed, &mut startup_noted);
        }
        if seen != prev_seen {
            last_activity = std::time::Instant::now();
        }
        if leap_sys::process::received_signal() != 0 {
            #[cfg(unix)]
            if guard.pgid > 0 {
                let _ = leap_sys::process::kill(guard.pgid, true);
            }
            let _ = child.wait();
            guard.disarm();
            check_received_signal();
        }
        if seen == 0 && !startup_noted && started.elapsed() >= std::time::Duration::from_secs(2) {
            startup_noted = true;
            log_progress(cfg, "Loading toolchain and dependency snapshot...");
        }
        match child.try_wait().expect("poll the build") {
            Some(status) => break status,
            None => std::thread::sleep(stream_poll_interval(started.elapsed(), last_activity.elapsed())),
        }
    };
    guard.disarm();
    check_received_signal();
    report_build_output(&errors).unwrap_or_else(|e| fail(&e));
    if progress_path.is_file() {
        drain_file(&progress_path, &mut progress_offset, &mut seen, &mut seen_modules, &mut failed, &mut startup_noted);
    }
    drain_file(&status_path, &mut status_offset, &mut seen, &mut seen_modules, &mut failed, &mut startup_noted);

    check_cache_failure(status.code(), log_path).unwrap_or_else(|e| e.exit());
    if !status.success() || !status_path.is_file() {
        fail_with_log(&format!("the build ended with {status}"), log_path);
    }
    failed
}

fn report_build_output(errors: &crate::build::output::Errors) -> Result<(), String> {
    let Some(message) = errors.diagnostic() else { return Ok(()) };
    if !message.starts_with(crate::build::output::WARNING) { return Err(message); }
    clear_any_transient();
    eprintln!("{message}");
    Ok(())
}

fn finish_report(failed: &[String], cfg: BuildCfg) -> bool {
    use std::io::Write;
    if cfg.is_raw_lean() {
        return !failed.is_empty();
    }
    let mut w: Box<dyn Write> = match cfg.stream {
        LogStream::Build => Box::new(std::io::stdout().lock()),
        LogStream::Other => Box::new(std::io::stderr().lock()),
    };
    clear_transient_on(cfg.stream, &mut *w);
    if failed.is_empty() {
        if cfg.stream == LogStream::Build && cfg.show_progress() {
            writeln!(w, "Build completed successfully.").expect("write the build's log");
        }
        let _ = w.flush();
        return false;
    }
    writeln!(w, "Some required targets logged failures:").expect("write the build's log");
    for m in failed {
        writeln!(w, "- {m}").expect("write the build's log");
    }
    writeln!(w, "error: build failed").expect("write the build's log");
    let _ = w.flush();
    true
}

/// The stock `.olean` files a build did not use, from its parts' logs `logs` (`M: its stock .olean is not used: REASON`
/// lines): each reason with its modules, the most frequent first.
fn olean_refusals(logs: &[PathBuf]) -> Vec<(String, Vec<String>)> {
    const MARK: &str = ": its stock .olean is not used: ";
    let mut by_reason: rustc_hash::FxHashMap<String, Vec<String>> = Default::default();
    for log in logs {
        for line in std::fs::read_to_string(log).unwrap_or_default().lines() {
            if let Some((module, reason)) = line.split_once(MARK) {
                by_reason.entry(reason.chars().take(200).collect()).or_default().push(module.to_owned());
            }
        }
    }
    let mut refused: Vec<_> = by_reason.into_iter().collect();
    refused.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    refused
}

fn prune_dep_memos(dir: &Path, keep: &Path) {
    const KEEP_DEP_MEMOS: usize = 16;
    let Ok(read_dir) = std::fs::read_dir(dir) else { return };
    let mut others: Vec<(std::time::SystemTime, PathBuf)> = read_dir
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p != keep && p.extension().is_some_and(|ext| ext == "json"))
        .map(|p| (std::fs::metadata(&p).and_then(|m| m.modified()).unwrap_or(std::time::SystemTime::UNIX_EPOCH), p))
        .collect();
    if others.len() >= KEEP_DEP_MEMOS {
        others.sort_by(|a, b| b.0.cmp(&a.0));
        for (_, old) in others.into_iter().skip(KEEP_DEP_MEMOS.saturating_sub(1)) {
            let _ = std::fs::remove_file(old.with_extension("bin"));
            let _ = std::fs::remove_file(old);
        }
    }
}

fn module_own_lake_fresh(m: &crate::build::plan::Module) -> bool {
    crate::build::plan::lake_olean(&m.name, &m.file)
        .is_none_or(|olean| olean.is_file() && crate::build::plan::source_traced(&m.name, &m.file, &olean))
}

/// Those of `targets` (a subset of `modules`) whose stock build Lake can take as it is as far as the sources tell,
/// as Lake's check would find: each with its `.olean` in its package's build ([`crate::build::plan::lake_olean`])
/// beside a trace that records its source as it is now ([`crate::build::plan::source_traced`]), and so each of its
/// imports among `modules`. Evaluates `targets`' own freshness in parallel first so an edited target whose own trace
/// is stale never scans its cached imports, and parallelizes closure checks when fresh targets exist.
fn lake_fresh_for(
    modules: &[&crate::build::plan::Module],
    targets: &[&crate::build::plan::Module],
) -> rustc_hash::FxHashSet<String> {
    if targets.is_empty() {
        return Default::default();
    }
    let own_targets = crate::build::par::map(targets, |m| module_own_lake_fresh(m));
    let live_targets: Vec<&crate::build::plan::Module> = targets
        .iter()
        .copied()
        .zip(own_targets)
        .filter_map(|(m, ok)| ok.then_some(m))
        .collect();
    if live_targets.is_empty() {
        return Default::default();
    }
    let by_name: rustc_hash::FxHashMap<&str, &crate::build::plan::Module> =
        modules.iter().map(|m| (m.name.as_str(), *m)).collect();
    let mut own_map: rustc_hash::FxHashMap<&str, bool> = Default::default();
    for m in &live_targets {
        own_map.insert(m.name.as_str(), true);
    }
    let mut closure: Vec<&crate::build::plan::Module> = Vec::new();
    let mut seen: rustc_hash::FxHashSet<&str> = live_targets.iter().map(|m| m.name.as_str()).collect();
    let mut stack: Vec<&crate::build::plan::Module> = live_targets.clone();
    while let Some(m) = stack.pop() {
        for imp in &m.imports {
            if let Some(&dep) = by_name.get(imp.module.as_str())
                && seen.insert(dep.name.as_str())
            {
                closure.push(dep);
                stack.push(dep);
            }
        }
    }
    if !closure.is_empty() {
        let dep_own = crate::build::par::map(&closure, |m| module_own_lake_fresh(m));
        for (m, ok) in closure.into_iter().zip(dep_own) {
            own_map.insert(m.name.as_str(), ok);
        }
    }
    fn fresh<'a>(
        name: &'a str,
        by_name: &rustc_hash::FxHashMap<&'a str, &'a crate::build::plan::Module>,
        own_map: &rustc_hash::FxHashMap<&'a str, bool>,
        memo: &mut rustc_hash::FxHashMap<&'a str, bool>,
    ) -> bool {
        if let Some(&f) = memo.get(name) { return f; }
        let m = by_name[name];
        let own = own_map.get(name).copied().unwrap_or(false);
        let f = own && m.imports.iter().all(|i| !by_name.contains_key(i.module.as_str()) || fresh(i.module.as_str(), by_name, own_map, memo));
        memo.insert(name, f);
        f
    }
    let mut memo = rustc_hash::FxHashMap::default();
    live_targets
        .into_iter()
        .filter(|m| fresh(m.name.as_str(), &by_name, &own_map, &mut memo))
        .map(|m| m.name.clone())
        .collect()
}

struct ParsedModuleMessage<'a> {
    severity: &'static str,
    start: Option<(&'a str, &'a str)>,
    end: Option<(&'a str, &'a str)>,
    name: Option<&'a str>,
    text: String,
}

fn parse_module_message_header(
    line: &str,
) -> Option<(&'static str, (&str, &str), Option<(&str, &str)>, Option<&str>, &str)> {
    let (position, rest) = line.split_once(": ")?;
    let (start_str, end) = match position.split_once('-') {
        Some((s, e)) => {
            let (el, ec) = e.split_once(':')?;
            if el.is_empty()
                || ec.is_empty()
                || !el.bytes().all(|b| b.is_ascii_digit())
                || !ec.bytes().all(|b| b.is_ascii_digit())
            {
                return None;
            }
            (s, Some((el, ec)))
        }
        None => (position, None),
    };
    let (l, c) = start_str.split_once(':')?;
    if l.is_empty()
        || c.is_empty()
        || !l.bytes().all(|b| b.is_ascii_digit())
        || !c.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let (sev_and_name, text) = rest.split_once(':')?;
    let (sev_str, name) = match sev_and_name.split_once('(') {
        Some((s, rest_name)) => {
            let n = rest_name.strip_suffix(')')?;
            if n.is_empty() || n.bytes().any(|b| b.is_ascii_whitespace()) {
                return None;
            }
            (s, Some(n))
        }
        None => (sev_and_name, None),
    };
    let severity = match sev_str {
        "info" => "info",
        "warning" => "warning",
        "error" => "error",
        _ => return None,
    };
    Some((severity, (l, c), end, name, text.strip_prefix(' ').unwrap_or(text)))
}

fn parse_module_messages(messages: &str) -> Vec<ParsedModuleMessage<'_>> {
    if messages.is_empty() {
        return Vec::new();
    }
    let body = messages.strip_suffix('\n').unwrap_or(messages);
    let mut parsed: Vec<ParsedModuleMessage<'_>> = Vec::new();
    for line in body.split('\n') {
        match (parse_module_message_header(line), parsed.last_mut()) {
            (Some((severity, start, end, name, text)), _) => {
                parsed.push(ParsedModuleMessage {
                    severity,
                    start: Some(start),
                    end,
                    name,
                    text: text.to_owned(),
                });
            }
            (None, Some(last)) => {
                last.text.push('\n');
                last.text.push_str(line);
            }
            (None, None) => {
                parsed.push(ParsedModuleMessage {
                    severity: "info",
                    start: None,
                    end: None,
                    name: None,
                    text: line.to_owned(),
                });
            }
        }
    }
    parsed
}

/// A module's messages (`LINE:COL[-LINE:COL]: SEVERITY[(KIND)]: TEXT` and its continuation lines) as Lake prints them for
/// the module's source `file`, each with its severity: `SEVERITY: FILE:LINE:COL: TEXT`, the text trimmed.
fn lake_messages(messages: &str, file: &str) -> Vec<(&'static str, String)> {
    parse_module_messages(messages)
        .into_iter()
        .map(|m| {
            let formatted = match m.start {
                Some((l, c)) => format!("{}: {file}:{l}:{c}: {}", m.severity, m.text.trim()),
                None => m.text,
            };
            (m.severity, formatted)
        })
        .collect()
}

/// A module's messages formatted byte-identically to stock `Lean.SerialMessage.toString`:
/// - `info` prints raw text without a `file:line:col: info:` prefix;
/// - `warning` and `error` print `{file}:{line}:{col}[-{endL}:{endC}]: {severity}[({name})]: {text}`;
/// - each entry ends with `\n` (without doubling an existing trailing `\n`).
fn raw_lean_messages(messages: &str, file: &str, include_end_pos: bool) -> Vec<(&'static str, String)> {
    parse_module_messages(messages)
        .into_iter()
        .map(|m| {
            let mut s = match (m.severity, m.start) {
                ("warning" | "error", Some((l, c))) => {
                    let end = if include_end_pos {
                        m.end.map_or(String::new(), |(el, ec)| format!("-{el}:{ec}"))
                    } else {
                        String::new()
                    };
                    let name = m.name.map_or(String::new(), |n| format!("({n})"));
                    format!("{file}:{l}:{c}{end}: {}{name}: {}", m.severity, m.text)
                }
                _ => m.text,
            };
            if s.is_empty() || !s.ends_with('\n') {
                s.push('\n');
            }
            (m.severity, s)
        })
        .collect()
}

/// The user cache's entries of `modules` (an import order of modules over the set `base`), each keyed by its source,
/// settings (`settings`) and its imports' artifacts, the set's or the entries' before it: none unless the cache has
/// every one; with `leap_only`, every one leap's own build ([`crate::build::user_cache::leap_built`]).
#[allow(clippy::too_many_arguments)]
fn cached_artifacts(cache: &crate::build::user_cache::UserCache, base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    native_keys: &std::collections::HashMap<String, String>,
    workspace: &Path, leap_only: bool, check_stock_oleans: bool,
    preferred_stand_ins: &rustc_hash::FxHashMap<String, crate::artifact::Hash>) -> Option<Vec<(String, crate::build::user_cache::Entry)>>
{
    Some(cached_entries(cache, base, modules, settings, native_keys, workspace, leap_only, check_stock_oleans, preferred_stand_ins)?.into_iter().map(|(m, _, entry)| (m, entry)).collect())
}

/// Indices of portable dependency entries to include in a release dependency archive: omits any module that is itself
/// `path_dependent` or transitively imports an omitted dependency module (whose artifact hash and elaborated content
/// depend on the packer's checkout path). Assumes `dependencies` and `entries` are aligned in topological import order.
fn portable_pack_indices(
    dependencies: &[&crate::build::plan::Module],
    entries: &[(String, crate::artifact::Hash, crate::build::user_cache::Entry)],
) -> Vec<usize> {
    let mut omitted = rustc_hash::FxHashSet::default();
    let mut kept = Vec::with_capacity(entries.len());
    for (i, (dep, (name, _, entry))) in dependencies.iter().zip(entries).enumerate() {
        debug_assert_eq!(dep.name, *name);
        if entry.path_dependent || entry.has_external_abs || dep.imports.iter().any(|imp| omitted.contains(imp.module.as_str())) {
            omitted.insert(dep.name.as_str());
            continue;
        }
        kept.push(i);
    }
    kept
}

/// [`cached_artifacts`], with each module's key in the user's cache.
#[allow(clippy::too_many_arguments)]
fn cached_entries(cache: &crate::build::user_cache::UserCache, base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    native_keys: &std::collections::HashMap<String, String>,
    workspace: &Path, leap_only: bool, check_stock_oleans: bool,
    preferred_stand_ins: &rustc_hash::FxHashMap<String, crate::artifact::Hash>) -> Option<Vec<(String, crate::artifact::Hash, crate::build::user_cache::Entry)>>
{
    let entries = cached_prefix(cache, crate::build::deps::SetView::Full(base), modules, settings, native_keys, workspace, None, leap_only, check_stock_oleans, false, preferred_stand_ins);
    (entries.len() == modules.len()).then(|| entries.into_iter().map(|(m, k, e, _)| (m, k, e)).collect())
}

/// The user cache's entries of those of `modules` (an import order over the set `base`) it has with each import's
/// artifact the set's or an entry's before it ([`cached_entries`] of each): a module whose import it lacks, it lacks.
/// Hashes module sources in parallel, resolves candidate index entries in topological order, and validates all
/// `stock_files`/`reads` in parallel (falling back sequentially only on any invalidated module and its dependents).
/// When `allow_interface` is true, misses on exact direct-import hashes fall back to Lake-5.0-compatible interface
/// keys so private edits to a `module` file do not invalidate downstream `module` files. Each returned tuple includes
/// whether the entry was resolved through an interface key rather than an exact-import key.
/// Compute native fingerprints for the inline `@STOCK` cache pre-filter.
/// When `inline_natives_sent` is true, pending unverified libraries without an existing row in
/// `avail_natives` are optimistically treated as verified no-link natives (`"none"`, matching
/// `extraDep`-only libraries like ProofWidgets); if an inline build actually links C objects or
/// libraries, `try_plan_inner` discards `inline_stock` so `stock_oleans` falls back to exact validation.
fn optimistic_native_fingerprints(
    plan: &crate::build::plan::Plan,
    avail_natives: &[crate::build::plan::NativeFile],
    verified_natives: &rustc_hash::FxHashSet<(String, String)>,
    inline_natives_sent: bool,
) -> std::collections::HashMap<String, String> {
    if !inline_natives_sent {
        return plan.native_fingerprints(avail_natives, verified_natives);
    }
    let mut optimistic_verified = verified_natives.clone();
    let mut optimistic_avail = avail_natives.to_vec();
    for n in &plan.natives {
        if optimistic_verified.insert((n.package.clone(), n.library.clone()))
            && !optimistic_avail.iter().any(|r| r.package == n.package && r.library == n.library)
        {
            optimistic_avail.push(crate::build::plan::NativeFile {
                package: n.package.clone(),
                library: n.library.clone(),
                modules: n.modules.clone(),
                file: None,
                hash: String::new(),
                inputs: Vec::new(),
            });
        }
    }
    plan.native_fingerprints(&optimistic_avail, &optimistic_verified)
}

#[allow(clippy::too_many_arguments)]
fn cached_prefix(cache: &crate::build::user_cache::UserCache, base: crate::build::deps::SetView<'_>,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    native_keys: &std::collections::HashMap<String, String>,
    workspace: &Path, prior_set: Option<&Path>, leap_only: bool, check_stock_oleans: bool, allow_interface: bool,
    preferred_stand_ins: &rustc_hash::FxHashMap<String, crate::artifact::Hash>)
    -> Vec<(String, crate::artifact::Hash, crate::build::user_cache::Entry, bool)>
{
    if modules.is_empty() {
        return Vec::new();
    }
    let key = base.toolchain_key();

    let canon_ws = crate::build::user_cache::canonical_path(workspace);

    // Phase 1: read & hash each `.lean` source and canonicalize its path in parallel (dropping source bytes immediately).
    // For larger prefixes (>= 16 modules), also speculatively read exact-key UserCache candidates in parallel using
    // prior artifact hashes from `prior_set/modules.txt`; Phase 2 verifies exact keys before accepting any hit.
    let raw_paths: Vec<&Path> = modules.iter().map(|m| m.file.as_path()).collect();
    let canon_paths = crate::build::user_cache::canonicalize_sources(&raw_paths);
    let base_hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> = base.hashes_map();
    let prior_ws_hashes: rustc_hash::FxHashMap<String, crate::artifact::Hash> = if modules.len() >= 16
        && let Some(set_dir) = prior_set
    {
        std::fs::read_to_string(set_dir.join("modules.txt"))
            .ok()
            .map(|text| {
                text.lines()
                    .filter_map(|line| {
                        let (name, hex_hash) = line.split_once(' ')?;
                        if base_hashes.contains_key(name) {
                            return None;
                        }
                        let h = crate::artifact::of_hex(hex_hash).ok()?;
                        Some((name.to_owned(), h))
                    })
                    .collect()
            })
            .unwrap_or_default()
    } else {
        Default::default()
    };
    let use_spec = !prior_ws_hashes.is_empty();
    if modules.len() >= 8 && cache.has_index_entries() {
        cache.preload_stamps(&canon_ws);
    }
    let phase1: Vec<(Option<(crate::artifact::Hash, PathBuf, PathBuf)>, Option<(crate::artifact::Hash, Option<crate::build::user_cache::CandidateEntry>)>)> =
        crate::build::par::map(&(0..modules.len()).collect::<Vec<_>>(), |&idx| {
            let m = modules[idx];
            let Some(mk) = cache.module_key_for_file(
                &m.file,
                &key,
                &m.name,
                settings[&m.name].get(),
                native_keys.get(&m.name).map(String::as_str),
                &canon_ws,
            ) else {
                return (None, None);
            };
            let (norm_src, real_src) = &canon_paths[idx];
            let spec = if use_spec {
                m.imports
                    .iter()
                    .map(|i| {
                        base_hashes
                            .get(i.module.as_str())
                            .or_else(|| prior_ws_hashes.get(&i.module))
                            .copied()
                    })
                    .collect::<Option<Vec<_>>>()
                    .map(|spec_imports| {
                        let spec_key = crate::build::user_cache::UserCache::key(&mk, &spec_imports);
                        let reject_stand_in = check_stock_oleans
                            && native_keys.get(&m.name).is_some_and(|k| k.starts_with("u:"))
                            && m.olean.is_none();
                        let pref = (!reject_stand_in)
                            .then(|| preferred_stand_ins.get(&m.name))
                            .flatten();
                        let cand = cache.read_candidate(&spec_key, norm_src, real_src, &canon_ws, leap_only, pref);
                        (spec_key, cand)
                    })
            } else {
                None
            };
            (Some((mk, norm_src.clone(), real_src.clone())), spec)
        });
    let mut pre = Vec::with_capacity(modules.len());
    let mut specs = Vec::with_capacity(modules.len());
    for (p, s) in phase1 {
        pre.push(p);
        specs.push(s);
    }

    // Phase 2: topological index walk to collect candidate entries without reading/hashing `stock_files` or `reads`.
    let mut hashes = base_hashes;
    let mut full_base_holder: Option<std::rc::Rc<crate::build::deps::DependencySet>> = None;
    let mut digests: Option<rustc_hash::FxHashMap<&str, crate::build::interface::ModuleDigests>> = None;
    let mut iface_hit: rustc_hash::FxHashSet<&str> = Default::default();
    let mut candidates: Vec<Option<(crate::artifact::Hash, crate::build::user_cache::CandidateEntry, bool)>> =
        Vec::with_capacity(modules.len());
    for (idx, ((m, pre_m), spec)) in modules.iter().zip(&pre).zip(specs).enumerate() {
        let Some((mk, norm_src, real_src)) = pre_m else {
            candidates.push(None);
            continue;
        };
        let Some(imports) = m.imports.iter().map(|i| hashes.get(i.module.as_str()).copied()).collect::<Option<Vec<_>>>() else {
            candidates.push(None);
            continue;
        };
        let exact_key = crate::build::user_cache::UserCache::key(mk, &imports);
        let dep_iface = allow_interface && m.imports.iter().any(|i| iface_hit.contains(i.module.as_str()));
        let reject_stand_in = check_stock_oleans
            && native_keys.get(&m.name).is_some_and(|k| k.starts_with("u:"))
            && m.olean.is_none();
        let pref = (!reject_stand_in)
            .then(|| preferred_stand_ins.get(&m.name))
            .flatten();
        let exact_cand = if !dep_iface {
            match spec {
                Some((spec_key, cand)) if spec_key == exact_key => cand,
                _ => cache.read_candidate(&exact_key, norm_src, real_src, &canon_ws, leap_only, pref),
            }
        } else {
            None
        };
        let mut trans_info = None;
        let (cache_key, cand, is_iface) = if let Some(c) = exact_cand {
            (exact_key, c, false)
        } else if allow_interface && cache.has_module(mk) {
            if digests.is_none() {
                let full_base: &crate::build::deps::DependencySet = match base.as_full() {
                    Some(s) => s,
                    None => full_base_holder.get_or_insert_with(|| load_set(base.dir())),
                };
                let mut map: rustc_hash::FxHashMap<&str, crate::build::interface::ModuleDigests> = full_base
                    .modules
                    .iter()
                    .zip(crate::build::interface::dep_set_digests(full_base))
                    .map(|(bm, d)| (bm.header.module.as_str(), d))
                    .collect();
                for (prev_m, prev_slot) in modules[..idx].iter().zip(&candidates[..idx]) {
                    let Some((_, prev_cand, _)) = prev_slot else { continue };
                    let Some(edges) = prev_m
                        .imports
                        .iter()
                        .map(|i| {
                            let d = map.get(i.module.as_str()).copied()?;
                            Some((
                                crate::build::interface::ImportEdge {
                                    module: &i.module,
                                    public: i.is_exported,
                                    all: i.import_all,
                                    meta: i.is_meta,
                                },
                                d,
                            ))
                        })
                        .collect::<Option<Vec<_>>>()
                    else {
                        continue;
                    };
                    let (_, trans_d) = crate::build::interface::compute_import_and_trans(prev_m.module, edges);
                    let self_d = prev_cand
                        .self_digests
                        .unwrap_or_else(|| crate::build::interface::SelfDigests::opaque(prev_cand.artifact));
                    map.insert(&prev_m.name, crate::build::interface::ModuleDigests { self_d, trans_d });
                }
                digests = Some(map);
            }
            let dmap = digests.as_ref().expect("digests initialized");
            trans_info = m
                .imports
                .iter()
                .map(|i| {
                    let d = dmap.get(i.module.as_str()).copied()?;
                    Some((
                        crate::build::interface::ImportEdge {
                            module: &i.module,
                            public: i.is_exported,
                            all: i.import_all,
                            meta: i.is_meta,
                        },
                        d,
                    ))
                })
                .collect::<Option<Vec<_>>>()
                .map(|edges| crate::build::interface::compute_import_and_trans(m.module, edges));
            let Some((trace, _)) = trans_info.as_ref() else {
                candidates.push(None);
                continue;
            };
            let ik = crate::build::user_cache::UserCache::interface_key(mk, m.module, trace);
            let Some(c) = cache.read_candidate(&ik, norm_src, real_src, &canon_ws, leap_only, pref) else {
                candidates.push(None);
                continue;
            };
            (ik, c, true)
        } else {
            candidates.push(None);
            continue;
        };
        if reject_stand_in
            && (cand.from_stand_in || crate::build::user_cache::stand_in_artifact(cache, &cand.artifact))
        {
            candidates.push(None);
            continue;
        }
        hashes.insert(&m.name, cand.artifact);
        if is_iface {
            iface_hit.insert(&m.name);
        }
        if allow_interface && let Some(dmap) = digests.as_mut() {
            let trans_d = trans_info.map(|(_, t)| t).or_else(|| {
                m.imports
                    .iter()
                    .map(|i| {
                        let d = dmap.get(i.module.as_str()).copied()?;
                        Some((
                            crate::build::interface::ImportEdge {
                                module: &i.module,
                                public: i.is_exported,
                                all: i.import_all,
                                meta: i.is_meta,
                            },
                            d,
                        ))
                    })
                    .collect::<Option<Vec<_>>>()
                    .map(|edges| crate::build::interface::compute_import_and_trans(m.module, edges).1)
            });
            if let Some(trans_d) = trans_d {
                let self_d = cand.self_digests.unwrap_or_else(|| crate::build::interface::SelfDigests::opaque(cand.artifact));
                dmap.insert(&m.name, crate::build::interface::ModuleDigests { self_d, trans_d });
            }
        }
        candidates.push(Some((cache_key, cand, is_iface)));
    }

    // Phase 3: validate all candidate entries' `stock_files`, `reads`, and `missing_reads` in parallel.
    let mut had_candidate = vec![false; modules.len()];
    let mut active_indices = Vec::new();
    let mut active_cands = Vec::new();
    for (i, slot) in candidates.into_iter().enumerate() {
        if let Some((ck, cand, is_iface)) = slot {
            had_candidate[i] = true;
            active_indices.push((i, ck, is_iface));
            active_cands.push(cand);
        }
    }
    if active_cands.iter().any(crate::build::user_cache::CandidateEntry::needs_file_stamps)
        && cache.has_index_entries()
    {
        cache.preload_stamps(&canon_ws);
    }
    let validated_active: Vec<Option<crate::build::user_cache::Entry>> =
        crate::build::par::map_paths(&active_cands, |cand| {
            // Validate using borrowed references without cloning `CandidateEntry`.
            cache.validate_candidate_ref(cand, &canon_ws)
        });
    let mut validated: Vec<Option<(crate::artifact::Hash, crate::build::user_cache::Entry, bool)>> =
        (0..modules.len()).map(|_| None).collect();
    let mut any_failed = false;
    for ((i, ck, is_iface), entry) in active_indices.into_iter().zip(validated_active) {
        if let Some(e) = entry {
            validated[i] = Some((ck, e, is_iface));
        } else {
            any_failed = true;
        }
    }
    drop(active_cands);

    if !any_failed {
        return modules
            .iter()
            .zip(validated)
            .filter_map(|(m, slot)| slot.map(|(ck, e, is_iface)| (m.name.clone(), ck, e, is_iface)))
            .collect();
    }

    // Rare Phase 4: at least one candidate failed `stock_files`/`reads` validation (e.g. a stock `.olean` or
    // `include_str` file changed while `.lean` source stayed unchanged). Re-check failed modules and their
    // transitive dependents sequentially with exact `lookup_in_precomputed` (handling source->stand-in fallback).
    let mut final_hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> = base.hashes_map();
    let full_base_p4;
    let mut final_digests: rustc_hash::FxHashMap<&str, crate::build::interface::ModuleDigests> = if allow_interface {
        let full_base: &crate::build::deps::DependencySet = match base.as_full() {
            Some(s) => s,
            None => {
                full_base_p4 = load_set(base.dir());
                &full_base_p4
            }
        };
        full_base.modules.iter().zip(crate::build::interface::dep_set_digests(full_base))
            .map(|(m, d)| (m.header.module.as_str(), d))
            .collect()
    } else {
        Default::default()
    };
    let mut final_iface: rustc_hash::FxHashSet<&str> = Default::default();
    let mut tainted: rustc_hash::FxHashSet<&str> = Default::default();
    let mut entries = Vec::with_capacity(modules.len());
    for (i, ((m, pre_m), slot)) in modules.iter().zip(&pre).zip(validated).enumerate() {
        let dep_tainted = m.imports.iter().any(|imp| tainted.contains(imp.module.as_str()));
        if !dep_tainted && !had_candidate[i] {
            continue;
        }
        if !dep_tainted && let Some((ck, e, is_iface)) = slot {
            final_hashes.insert(&m.name, e.artifact);
            if is_iface {
                final_iface.insert(&m.name);
            }
            if allow_interface {
                if let Some(&md) = digests.as_ref().and_then(|d| d.get(m.name.as_str())) {
                    final_digests.insert(&m.name, md);
                } else if let Some(edges) = m
                    .imports
                    .iter()
                    .map(|imp| {
                        let d = final_digests.get(imp.module.as_str()).copied()?;
                        Some((
                            crate::build::interface::ImportEdge {
                                module: &imp.module,
                                public: imp.is_exported,
                                all: imp.import_all,
                                meta: imp.is_meta,
                            },
                            d,
                        ))
                    })
                    .collect::<Option<Vec<_>>>()
                {
                    let (_, trans_d) = crate::build::interface::compute_import_and_trans(m.module, edges);
                    let self_d = e
                        .self_digests
                        .unwrap_or_else(|| crate::build::interface::SelfDigests::opaque(e.artifact));
                    final_digests.insert(&m.name, crate::build::interface::ModuleDigests { self_d, trans_d });
                }
            }
            entries.push((m.name.clone(), ck, e, is_iface));
            continue;
        }
        tainted.insert(&m.name);
        let Some((mk, norm_src, real_src)) = pre_m else { continue };
        let Some(imports) = m.imports.iter().map(|imp| final_hashes.get(imp.module.as_str()).copied()).collect::<Option<Vec<_>>>() else { continue };
        let exact_ck = crate::build::user_cache::UserCache::key(mk, &imports);
        let dep_iface = allow_interface && m.imports.iter().any(|imp| final_iface.contains(imp.module.as_str()));
        let trans_info = if allow_interface {
            m.imports.iter().map(|imp| {
                let d = final_digests.get(imp.module.as_str()).copied()?;
                Some((crate::build::interface::ImportEdge { module: &imp.module, public: imp.is_exported, all: imp.import_all, meta: imp.is_meta }, d))
            }).collect::<Option<Vec<_>>>().map(|edges| crate::build::interface::compute_import_and_trans(m.module, edges))
        } else {
            None
        };
        let reject_stand_in = check_stock_oleans
            && native_keys.get(&m.name).is_some_and(|k| k.starts_with("u:"))
            && m.olean.is_none();
        let pref = (!reject_stand_in)
            .then(|| preferred_stand_ins.get(&m.name))
            .flatten();
        let (ck, entry, is_iface) = if !dep_iface
            && let Some(e) = cache.lookup_in_precomputed(&exact_ck, norm_src, real_src, &canon_ws, leap_only, pref)
        {
            (exact_ck, e, false)
        } else if let Some((trace, _)) = trans_info.as_ref() {
            let ik = crate::build::user_cache::UserCache::interface_key(mk, m.module, trace);
            let Some(e) = cache.lookup_in_precomputed(&ik, norm_src, real_src, &canon_ws, leap_only, pref) else { continue };
            (ik, e, true)
        } else {
            continue;
        };
        if reject_stand_in && crate::build::user_cache::stand_in(cache, &entry) {
            continue;
        }
        final_hashes.insert(&m.name, entry.artifact);
        if is_iface {
            final_iface.insert(&m.name);
        }
        if allow_interface && let Some((_, trans_d)) = trans_info {
            let self_d = entry.self_digests.unwrap_or_else(|| crate::build::interface::SelfDigests::opaque(entry.artifact));
            final_digests.insert(&m.name, crate::build::interface::ModuleDigests { self_d, trans_d });
        }
        entries.push((m.name.clone(), ck, entry, is_iface));
    }
    entries
}

/// The build in `out` of modules the user's cache has (`cached_artifacts`): each one's artifact in its store, its
/// messages and its status row, as the build of a plan writes them for a module it takes from the cache.
fn cached_build(
    cache: &crate::build::user_cache::UserCache,
    plan: &crate::build::plan::Plan,
    out: &Path,
    hits: &[(String, crate::build::user_cache::Entry, bool)],
) {
    let store = out.join("artifacts");
    std::fs::create_dir_all(&store).unwrap_or_else(|e| fail(&format!("{}: {e}", store.display())));
    let stand_ins: Vec<bool> = if hits.len() >= 4 && hits.iter().any(|(_, e, _)| e.stand_in.is_none()) {
        crate::build::par::map(hits, |(_, entry, _)| crate::build::user_cache::stand_in(cache, entry))
    } else {
        hits.iter().map(|(_, entry, _)| crate::build::user_cache::stand_in(cache, entry)).collect()
    };
    let has_any_stand_in = stand_ins.iter().any(|&s| s);
    let plan_imports: rustc_hash::FxHashMap<&str, &[crate::build::plan::Import]> = if has_any_stand_in {
        plan.modules.iter().map(|m| (m.name.as_str(), m.imports.as_slice())).collect()
    } else {
        Default::default()
    };
    #[derive(serde::Serialize)]
    struct CachedStatusRow<'a> {
        module: &'a str,
        status: &'static str,
        artifact: &'a str,
        cached: bool,
        #[serde(rename = "onStandIns")]
        on_stand_ins: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        olean: Option<bool>,
        #[serde(rename = "ifaceHit", skip_serializing_if = "Option::is_none")]
        iface_hit: Option<bool>,
        #[serde(rename = "selfDigests", skip_serializing_if = "Option::is_none")]
        self_digests: Option<crate::build::interface::SelfDigests>,
    }
    let mut on_stand_ins: rustc_hash::FxHashSet<&str> = Default::default();
    let mut status = Vec::with_capacity(hits.len().saturating_mul(256));
    for ((m, entry, is_iface), is_stand_in) in hits.iter().zip(stand_ins) {
        cache.fetch(&entry.artifact, &store);
        if !entry.messages.is_empty() {
            let file = out.join(format!("{m}.messages"));
            std::fs::write(&file, &entry.messages).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
        }
        let upstream = has_any_stand_in
            && plan_imports
                .get(m.as_str())
                .is_some_and(|imps| imps.iter().any(|i| on_stand_ins.contains(i.module.as_str())));
        if is_stand_in || upstream {
            on_stand_ins.insert(m.as_str());
        }
        let artifact = blake3::Hash::from_bytes(entry.artifact).to_hex();
        let row = CachedStatusRow {
            module: m.as_str(),
            status: "built",
            artifact: artifact.as_str(),
            cached: true,
            on_stand_ins: upstream,
            olean: is_stand_in.then_some(true),
            iface_hit: (*is_iface).then_some(true),
            self_digests: entry.self_digests,
        };
        serde_json::to_writer(&mut status, &row).expect("serialize cached status row");
        status.push(b'\n');
    }
    let file = out.join("status.jsonl");
    std::fs::write(&file, status).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
}

/// Full dependency-memo input digest over every dependency module's settings, native keys, and imports.
fn dep_memo_inputs(
    plan: &Plan,
    base: &Path,
    native_keys: &std::collections::HashMap<String, String>,
    leap_only: bool,
    check_stock_oleans: bool,
    evictions: u64,
) -> String {
    let mut sorted_deps = plan.dependencies_unordered();
    sorted_deps.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    let mut inputs = blake3::Hasher::new();
    inputs.update(env!("LEAP_BUILD_ID").as_bytes()).update(base.as_os_str().as_encoded_bytes()).update(b"\0");
    inputs.update(&[u8::from(leap_only)]);
    plan.for_each_settings(&sorted_deps, |m, settings_str| {
        for part in [m.name.as_bytes(), m.file.as_os_str().as_encoded_bytes(), settings_str.as_bytes()] {
            inputs.update(&(part.len() as u64).to_le_bytes()).update(part);
        }
        if let Some(nk) = native_keys.get(&m.name) {
            inputs.update(&[1u8]).update(&(nk.len() as u64).to_le_bytes()).update(nk.as_bytes());
            if check_stock_oleans && nk.starts_with("u:") {
                inputs.update(&[u8::from(m.olean.is_some())]);
            }
        } else {
            inputs.update(&[0u8]);
        }
        for i in &m.imports { inputs.update(i.module.as_bytes()).update(i.flags().as_bytes()).update(b"\0"); }
        inputs.update(&[u8::from(m.module)]);
    });
    inputs.update(&evictions.to_le_bytes());
    inputs.finalize().to_hex().to_string()
}

/// Fast key for `dependency-set.bin` (`LDSB0002`) when `plan` came unmodified from a serialized plan
/// with digest `plan_hash`, covering every non-plan input hashed by [`Workspace::dependency_set_match`].
fn dep_memo_fast_key(
    base: &Path,
    leap_only: bool,
    check_stock_oleans: bool,
    sync_pass: bool,
    plan_hash: &crate::artifact::Hash,
    native_keys: &std::collections::HashMap<String, String>,
    evictions: u64,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"LDSB0002-fast-v1\0");
    h.update(env!("LEAP_BUILD_ID").as_bytes()).update(b"\0");
    h.update(base.as_os_str().as_encoded_bytes()).update(b"\0");
    h.update(&[u8::from(leap_only), u8::from(check_stock_oleans), u8::from(sync_pass)]);
    h.update(plan_hash);
    // Order-independent 256-bit additive multiset hash over `native_keys` avoids collecting and sorting
    // thousands of `(module, fingerprint)` entries on every warm invocation.
    let mut acc_lo = 0u128;
    let mut acc_hi = 0u128;
    for (k, v) in native_keys {
        let mut eh = blake3::Hasher::new();
        eh.update(&(k.len() as u64).to_le_bytes()).update(k.as_bytes());
        eh.update(&(v.len() as u64).to_le_bytes()).update(v.as_bytes());
        let d = eh.finalize();
        let bytes = d.as_bytes();
        let lo = u128::from_le_bytes(bytes[..16].try_into().unwrap());
        let hi = u128::from_le_bytes(bytes[16..].try_into().unwrap());
        let (new_lo, carry) = acc_lo.overflowing_add(lo);
        acc_lo = new_lo;
        acc_hi = acc_hi.wrapping_add(hi).wrapping_add(u128::from(carry));
    }
    h.update(&(native_keys.len() as u64).to_le_bytes());
    h.update(&acc_lo.to_le_bytes());
    h.update(&acc_hi.to_le_bytes());
    h.update(&evictions.to_le_bytes());
    *h.finalize().as_bytes()
}

/// Minimum number of exact-hit cached workspace modules before packing a reusable workspace-prefix dependency set.
const WS_PREFIX_MIN_MODULES: usize = 16;

/// Minimum number of cached dependency modules before packing a partial external dependency set.
const PARTIAL_DEP_MIN_MODULES: usize = 64;

/// Maximum number of cached workspace-prefix dependency sets retained per workspace (LRU by `ws-meta.bin` mtime).
const WS_SETS_PER_WORKSPACE: usize = 3;

/// Maximum total number of cached workspace-prefix dependency sets retained across all workspaces.
const WS_SETS_GLOBAL_MAX: usize = 8;

/// Whether `name` is a canonical 64-character lowercase hex ws-set key (excluding `.stale.*` and temp names).
fn is_canonical_hex_key(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn workspace_hash(dir: &Path) -> crate::artifact::Hash {
    let canon = std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    *blake3::hash(canon.as_os_str().as_encoded_bytes()).as_bytes()
}

/// Cache directory storing reusable workspace-prefix dependency sets (`ws-sets/`).
fn ws_sets_root() -> PathBuf {
    if let Some(run) = std::env::var_os("LEAP_BUILD_CACHE")
        && !run.is_empty()
    {
        return PathBuf::from(run).join("ws-sets");
    }
    crate::elab::lean_meta::cache_dir().join("ws-sets")
}

/// Reader lease on a cached workspace-prefix dependency set; explicitly unlocks on drop so brief `fork`+`exec`
/// children in the same process never pin the shared `flock` after the lease ends.
/// A reusable workspace-prefix dependency set selected for an incremental build.
struct SelectedWsSet {
    dir: PathBuf,
    lease: Option<crate::build::deps::SetLock>,
    covered: rustc_hash::FxHashSet<String>,
    stand_in: rustc_hash::FxHashMap<String, bool>,
}

/// Restrict `exact_hits` to modules that are downward-closed within `exact_hits` and transitively
/// imported by every module in `uncached_names`, so a workspace prefix set never exposes sibling
/// declarations outside an uncached module's import closure.
fn common_ws_prefix_hits<'a>(
    unbuilt: &[&crate::build::plan::Module],
    exact_hits: &[(&'a str, &'a crate::build::user_cache::Entry)],
    uncached_names: &rustc_hash::FxHashSet<&str>,
) -> Vec<(&'a str, &'a crate::build::user_cache::Entry)> {
    if uncached_names.is_empty() || exact_hits.is_empty() {
        return Vec::new();
    }
    let exact_names: rustc_hash::FxHashSet<&str> = exact_hits.iter().map(|&(m, _)| m).collect();
    let unbuilt_names: rustc_hash::FxHashSet<&str> = unbuilt.iter().map(|m| m.name.as_str()).collect();
    let imports_by_name: rustc_hash::FxHashMap<&str, &[crate::build::plan::Import]> = unbuilt
        .iter()
        .map(|m| (m.name.as_str(), m.imports.as_slice()))
        .collect();
    // 1. Downward-closed exact hits (every workspace import in `unbuilt` is itself a closed exact hit).
    let mut closed_exact: rustc_hash::FxHashSet<&str> = Default::default();
    for m in unbuilt {
        let name = m.name.as_str();
        if exact_names.contains(name)
            && m.imports
                .iter()
                .all(|i| !unbuilt_names.contains(i.module.as_str()) || closed_exact.contains(i.module.as_str()))
        {
            closed_exact.insert(name);
        }
    }
    if closed_exact.is_empty() {
        return Vec::new();
    }
    // 2. Intersection of strict transitive import closures across all uncached modules.
    let mut common: Option<rustc_hash::FxHashSet<&str>> = None;
    for &u in uncached_names {
        let mut seen: rustc_hash::FxHashSet<&str> = Default::default();
        let mut stack: Vec<&str> = imports_by_name
            .get(u)
            .map(|imps| imps.iter().map(|i| i.module.as_str()).collect())
            .unwrap_or_default();
        while let Some(dep) = stack.pop() {
            if !unbuilt_names.contains(dep) || !seen.insert(dep) {
                continue;
            }
            if let Some(imps) = imports_by_name.get(dep) {
                for i in *imps {
                    if unbuilt_names.contains(i.module.as_str()) && !seen.contains(i.module.as_str()) {
                        stack.push(i.module.as_str());
                    }
                }
            }
        }
        common = Some(match common {
            None => seen,
            Some(mut prev) => {
                prev.retain(|m| seen.contains(m));
                prev
            }
        });
        if common.as_ref().is_some_and(rustc_hash::FxHashSet::is_empty) {
            return Vec::new();
        }
    }
    let common = common.unwrap_or_default();
    exact_hits
        .iter()
        .copied()
        .filter(|&(m, _)| closed_exact.contains(m) && common.contains(m))
        .collect()
}

fn select_or_create_ws_prefix_set_in(
    root: &Path,
    workspace: crate::artifact::Hash,
    base_set: crate::build::deps::SetView<'_>,
    store: &Path,
    exact_hits: &[(&str, &crate::build::user_cache::Entry)],
    no_olean: bool,
    min_modules: usize,
) -> Option<SelectedWsSet> {
    if exact_hits.len() < min_modules {
        return None;
    }
    let exact_map: rustc_hash::FxHashMap<&str, &crate::build::user_cache::Entry> =
        exact_hits.iter().copied().collect();
    let base_key = base_set.key();

    // 1. Reuse an existing compatible ws-set that is a strict subset (or exact match) of `exact_hits`
    //    covering at least 75% of them. Supersets are never reused so non-imported sibling modules
    //    cannot leak into the kernel or environment of an uncached target.
    if let Ok(entries) = std::fs::read_dir(root) {
        let mut best: Option<(usize, std::time::SystemTime, SelectedWsSet)> = None;
        for entry in entries.flatten() {
            let dir = entry.path();
            let Some(name) = dir.file_name().and_then(|n| n.to_str()) else { continue };
            if !is_canonical_hex_key(name) || !dir.is_dir() {
                continue;
            }
            let lease = crate::build::deps::acquire_reader_lease(&dir);
            if !crate::build::deps::DependencySet::is_complete(&dir) {
                continue;
            }
            let Some(meta) = crate::build::deps::WsSetMeta::read(&dir) else { continue };
            if meta.base_key != base_key {
                continue;
            }
            let mut ok = true;
            let mut covered_count = 0usize;
            for m in &meta.modules {
                if no_olean && m.is_stand_in {
                    ok = false;
                    break;
                }
                match exact_map.get(m.name.as_str()) {
                    Some(hit) if m.artifact == hit.artifact => {
                        covered_count += 1;
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok || covered_count < min_modules || covered_count * 4 < exact_hits.len() * 3 {
                continue;
            }
            let mtime = std::fs::metadata(dir.join("ws-meta.bin"))
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            let better = match &best {
                None => true,
                Some((best_cov, best_mtime, _)) => {
                    covered_count > *best_cov || (covered_count == *best_cov && mtime > *best_mtime)
                }
            };
            if better {
                let mut covered = rustc_hash::FxHashSet::with_capacity_and_hasher(covered_count, Default::default());
                let mut stand_in = rustc_hash::FxHashMap::with_capacity_and_hasher(covered_count, Default::default());
                for m in meta.modules {
                    stand_in.insert(m.name.clone(), m.is_stand_in);
                    covered.insert(m.name);
                }
                best = Some((covered_count, mtime, SelectedWsSet { dir, lease, covered, stand_in }));
            }
        }
        if let Some((_, _, chosen)) = best {
            let _ = std::fs::File::options()
                .write(true)
                .open(chosen.dir.join("ws-meta.bin"))
                .and_then(|f| f.set_modified(std::time::SystemTime::now()));
            return Some(chosen);
        }
    }

    // 2. Pack a new ws-set containing all exact-hit workspace modules over `base_set`.
    if std::fs::create_dir_all(root).is_err() {
        return None;
    }
    let _create_lock = lock_file(&root.join(".create.lock"), true).ok()?;
    let mut h = blake3::Hasher::new_derive_key("leap ws prefix set v1");
    h.update(&base_key);
    for &(name, entry) in exact_hits {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&entry.artifact);
    }
    let key = crate::artifact::hex(h.finalize().as_bytes());
    let dir = root.join(&key);

    if crate::build::deps::DependencySet::is_complete(&dir)
        && let Some(meta) = crate::build::deps::WsSetMeta::read(&dir)
        && meta.base_key == base_key
    {
        let lease = crate::build::deps::acquire_reader_lease(&dir);
        let _ = std::fs::File::options()
            .write(true)
            .open(dir.join("ws-meta.bin"))
            .and_then(|f| f.set_modified(std::time::SystemTime::now()));
        let mut covered = rustc_hash::FxHashSet::with_capacity_and_hasher(meta.modules.len(), Default::default());
        let mut stand_in = rustc_hash::FxHashMap::with_capacity_and_hasher(meta.modules.len(), Default::default());
        for m in meta.modules {
            stand_in.insert(m.name.clone(), m.is_stand_in);
            covered.insert(m.name);
        }
        return Some(SelectedWsSet { dir, lease, covered, stand_in });
    }

    let stand_ins: Vec<bool> = crate::build::par::map(exact_hits, |&(_, entry)| {
        let path = crate::artifact::path(store, &entry.artifact);
        crate::artifact::Artifact::header(&path, &entry.artifact)
            .is_ok_and(|(h, _)| h.origin == crate::artifact::Origin::StandIn)
    });
    if no_olean && stand_ins.iter().any(|&s| s) {
        return None;
    }
    let pairs: Vec<(String, crate::artifact::Hash)> =
        exact_hits.iter().map(|&(name, entry)| (name.to_owned(), entry.artifact)).collect();
    let meta_modules: Vec<crate::build::deps::WsSetModule> = exact_hits
        .iter()
        .zip(&stand_ins)
        .map(|(&(name, entry), &is_stand_in)| crate::build::deps::WsSetModule {
            name: name.to_owned(),
            artifact: entry.artifact,
            is_stand_in,
            self_digests: entry.self_digests,
        })
        .collect();
    let loaded_full;
    let full_base = match base_set.as_full() {
        Some(s) => s,
        None => {
            loaded_full = load_set(base_set.dir());
            &loaded_full
        }
    };
    crate::build::deps::DependencySet::write_from_stores(
        &dir,
        full_base,
        &[store],
        &pairs,
        &full_base.dir.join("head.jsonl"),
        Some(crate::build::deps::Layers::over(full_base)),
    ).ok()?;
    let meta = crate::build::deps::WsSetMeta { base_key, workspace, modules: meta_modules };
    if crate::build::deps::WsSetMeta::write_atomic(&dir, &meta).is_err() {
        return None;
    }
    let lease = crate::build::deps::acquire_reader_lease(&dir);
    prune_ws_sets(root, WS_SETS_PER_WORKSPACE, WS_SETS_GLOBAL_MAX, Some(&dir));
    let mut covered = rustc_hash::FxHashSet::with_capacity_and_hasher(exact_hits.len(), Default::default());
    let mut stand_in = rustc_hash::FxHashMap::with_capacity_and_hasher(exact_hits.len(), Default::default());
    for (&(name, _), &is_stand_in) in exact_hits.iter().zip(&stand_ins) {
        covered.insert(name.to_owned());
        stand_in.insert(name.to_owned(), is_stand_in);
    }
    Some(SelectedWsSet { dir, lease, covered, stand_in })
}

fn prune_ws_sets(root: &Path, per_workspace: usize, global_max: usize, protected: Option<&Path>) {
    let Ok(entries) = std::fs::read_dir(root) else { return };
    let protected_ws = protected
        .and_then(crate::build::deps::WsSetMeta::read)
        .map(|m| m.workspace);
    let mut by_ws: rustc_hash::FxHashMap<crate::artifact::Hash, Vec<(std::time::SystemTime, PathBuf)>> = Default::default();
    let mut unknown_ws: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for entry in entries.flatten() {
        let dir = entry.path();
        let Some(name) = dir.file_name().and_then(|n| n.to_str()) else { continue };
        if !dir.is_dir() {
            continue;
        }
        // Finish removing directories left behind by an interrupted `retire_dir`.
        if name.contains(".stale.") {
            if let Some(_ex) = crate::build::deps::try_lock_set_exclusive(&dir) {
                let _ = crate::build::par::remove_dir_all(&dir);
            }
            continue;
        }
        if !is_canonical_hex_key(name) {
            continue;
        }
        if protected.is_some_and(|p| p == dir) {
            continue;
        }
        let mtime = std::fs::metadata(dir.join("ws-meta.bin"))
            .or_else(|_| std::fs::metadata(&dir))
            .and_then(|m| m.modified())
            .unwrap_or(std::time::UNIX_EPOCH);
        if let Some(meta) = crate::build::deps::WsSetMeta::read(&dir) {
            by_ws.entry(meta.workspace).or_default().push((mtime, dir));
        } else {
            unknown_ws.push((mtime, dir));
        }
    }
    // 1. Enforce per-workspace LRU cap first so one busy worktree does not evict another worktree's prefixes.
    let mut survivors: Vec<(std::time::SystemTime, PathBuf)> = unknown_ws;
    for (ws, mut dirs) in by_ws {
        dirs.sort_by(|a, b| b.0.cmp(&a.0));
        let keep_other = if protected_ws == Some(ws) { per_workspace.saturating_sub(1) } else { per_workspace };
        for (idx, (mtime, dir)) in dirs.into_iter().enumerate() {
            if idx < keep_other {
                survivors.push((mtime, dir));
            } else if let Some(_ex) = crate::build::deps::try_lock_set_exclusive(&dir) {
                crate::build::deps::retire_dir(&dir);
            }
        }
    }
    // 2. Enforce global cap by oldest-idle mtime across all workspaces.
    let keep_global = if protected.is_some() { global_max.saturating_sub(1) } else { global_max };
    if survivors.len() <= keep_global {
        return;
    }
    survivors.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, dir) in survivors.into_iter().skip(keep_global) {
        if let Some(_ex) = crate::build::deps::try_lock_set_exclusive(&dir) {
            crate::build::deps::retire_dir(&dir);
        }
    }
}

/// The source of `LakeOptions`, the resolver of Lake workspaces (leap/lean-meta/LakeOptions.lean).
const LAKE_OPTIONS: &str = include_str!("../lean-meta/LakeOptions.lean");

/// The source of `LeapServer`, the LSP request adapter (leap/lean-meta/LeapServer.lean).
const LEAP_SERVER: &str = include_str!("../lean-meta/LeapServer.lean");
const BUNDLED_MATHLIB_LAKEFILE: &[u8] = include_bytes!("../lakefiles/mathlib.lean");
const BUNDLED_PROOFWIDGETS_LAKEFILE: &[u8] = include_bytes!("../lakefiles/proofwidgets.lean");

/// The reference index's entries of `plan`'s modules.
fn workspace_module_infos(plan: &Plan) -> Vec<crate::lsp::refs::WorkspaceModuleInfo> {
    plan.modules
        .iter()
        .map(|m| {
            let canon = m.file.canonicalize().unwrap_or_else(|_| m.file.clone());
            crate::lsp::refs::WorkspaceModuleInfo {
                name: m.name.clone(),
                uri: crate::lsp::protocol::path_to_uri(&canon),
                direct_imports: crate::lsp::refs::explicit_imports_from_plan(&m.imports),
            }
        })
        .collect()
}

/// The modules of the whole workspace of `file`, for the language server's reference index: resolved in memory via
/// the plan cache without writing any shared `plan.json`. Empty outside a workspace or when it does not resolve.
pub(crate) fn lsp_workspace_modules(file: &Path, workspace_dir: &Path, lake_mode: bool) -> Vec<crate::lsp::refs::WorkspaceModuleInfo> {
    let Ok(base) = try_toolchain_set() else { return Vec::new() };
    let Some(dir) = find_lake_workspace(file).or_else(|| if lake_mode { find_lake_workspace(workspace_dir) } else { None }) else {
        return Vec::new();
    };
    let dir = clean_lexical_path(&dir);
    let dir = std::fs::canonicalize(&dir).unwrap_or(dir);
    let Ok(prefix) = try_toolchain_prefix() else { return Vec::new() };
    if crate::elab::lean_meta::in_run(&dir).is_err() {
        return Vec::new();
    }
    let state = dir.join(".lake/leap");
    let ws = Workspace { dir, prefix, base, state, cached_plan: std::cell::Cell::new(false), plan_entry: Default::default(), inline_natives: Default::default(), inline_stock: Default::default(), plan_store: Default::default(), pack_prewarm: Default::default(), _query_scope: plan_cache::QueryScope::enter() };
    try_workspace_plan_with_progress(&ws, &[], &mut |_| {}).map_or_else(|_| Vec::new(), |plan| workspace_module_infos(&plan))
}

/// The cached dependency set of `LeapServer` built once over `base` (`~/.cache/leap/lsp-server/KEY`),
/// emitting a progress line when the one-time build is needed.
pub(crate) fn lsp_server_set_with_progress(base: &Path, on_progress: &mut dyn FnMut(&str)) -> Result<PathBuf, String> {
    let cached = program_set_cached(base, "lsp-server", "LeapServer", LEAP_SERVER);
    crate::build::lsp_env::lsp_phase(if cached { "server set: cached check (hit)" } else { "server set: cached check (miss)" });
    if !cached {
        on_progress("Preparing language server runtime (one-time)...");
    }
    let on = ("LEAP_TOOLCHAIN", base.display().to_string());
    let r = program_set(base, "lsp-server", "LeapServer", LEAP_SERVER, &[on]);
    crate::build::lsp_env::lsp_phase("server set: program_set");
    r.map_err(ProgramError::message)
}

/// Return every module name in `names` that is not publicly (non-meta) imported by any other module in
/// `edges`, so warming a shared dependency set covers 100% of its modules regardless of which target
/// triggered the warm-up.
fn maximal_dep_roots(names: &[&str], edges: &[Vec<(u32, bool, bool, bool)>]) -> Vec<String> {
    let mut imported = vec![false; names.len()];
    for imps in edges {
        for &(j, public, _all, meta) in imps {
            if public && !meta && (j as usize) < imported.len() {
                imported[j as usize] = true;
            }
        }
    }
    names
        .iter()
        .enumerate()
        .filter(|&(i, _)| !imported[i])
        .map(|(_, &name)| name.to_owned())
        .collect()
}

thread_local! {
    /// The dependency sets this command has loaded, by directory ([`load_set`]).
    static LOADED_SETS: std::cell::RefCell<rustc_hash::FxHashMap<PathBuf, std::rc::Rc<crate::build::deps::DependencySet>>> = Default::default();
    /// Lightweight manifests of dependency sets loaded without `set-index.bin` ([`load_manifest`]).
    static LOADED_MANIFESTS: std::cell::RefCell<rustc_hash::FxHashMap<PathBuf, std::rc::Rc<crate::build::deps::SetManifest>>> = Default::default();
}

/// The dependency set in `dir`, loaded once by this command: the sets a command reads other than the workspace's own
/// (`.lake/leap/set`, which its build replaces), the toolchain's and those of `~/.cache/leap/sets`, are written once
/// and never rewritten.
fn load_set(dir: &Path) -> std::rc::Rc<crate::build::deps::DependencySet> {
    LOADED_SETS.with_borrow_mut(|loaded| loaded.entry(dir.to_path_buf())
        .or_insert_with(|| std::rc::Rc::new(crate::build::deps::DependencySet::load(dir))).clone())
}

/// Lightweight manifest (`format`, `modules.txt`, `layers`, keys) for the dependency set in `dir`, loaded once per
/// command without deserializing `set-index.bin` or opening `.oleap` headers.
fn load_manifest(dir: &Path) -> std::rc::Rc<crate::build::deps::SetManifest> {
    LOADED_MANIFESTS.with_borrow_mut(|loaded| loaded.entry(dir.to_path_buf())
        .or_insert_with(|| std::rc::Rc::new(crate::build::deps::SetManifest::load(dir))).clone())
}

/// Forget the sets [`load_set`] and [`load_manifest`] hold: a command that waits for a build process holds none of
/// them meanwhile (a set over Mathlib is a few hundred MiB), and loads a set again if it reads one after.
fn release_loaded_sets() {
    LOADED_SETS.with_borrow_mut(|loaded| loaded.clear());
    LOADED_MANIFESTS.with_borrow_mut(|loaded| loaded.clear());
}

/// Deterministic path to the resolver program set for `base`, without compiling or materializing it.
fn resolver_path_for(base: &Path) -> PathBuf {
    program_set_dir(base, "resolver", "LakeOptions", LAKE_OPTIONS).1.join("set")
}

/// User-cache path for the JSON array of Lean frontend option names matching `resolver`.
fn frontend_options_cache_path(resolver: &Path) -> PathBuf {
    resolver.parent().expect("resolver cache dir").join("frontend-options.json")
}

/// Whether a bundled or cached `frontend-options.json` exists for `resolver`.
fn frontend_options_available(resolver: &Path) -> bool {
    exe_root().is_some_and(|r| r.join("programs/frontend-options.json").is_file())
        || frontend_options_cache_path(resolver).is_file()
}

/// Load the set of Lean frontend option names from the release bundle (`programs/frontend-options.json`)
/// or the per-resolver cache directory.
fn load_frontend_options(resolver: &Path) -> Option<rustc_hash::FxHashSet<String>> {
    let candidates = [
        exe_root().map(|r| r.join("programs/frontend-options.json")),
        Some(frontend_options_cache_path(resolver)),
    ];
    for path in candidates.into_iter().flatten() {
        if let Ok(bytes) = std::fs::read(&path)
            && let Ok(names) = serde_json::from_slice::<Vec<String>>(&bytes)
        {
            return Some(names.into_iter().collect());
        }
    }
    None
}

/// The set of the resolver: the base set `base` and leap's build of `LakeOptions` over it ([`program_set`], with
/// `LEAP_TOOLCHAIN` set to `base` so callers that have not set it in-process, such as `leap serve`, still succeed).
fn resolver(base: &Path) -> PathBuf {
    let on = ("LEAP_TOOLCHAIN", base.display().to_string());
    program_set(base, "resolver", "LakeOptions", LAKE_OPTIONS, &[on]).unwrap_or_else(|e| e.exit())
}

/// The githash the resolver of the set `resolver` runs with (`LEAN_GITHASH`): `leap-KEY`, KEY the resolver's key. Lake's
/// configuration caches (`.lake/leap/config/N/lakefile.olean`) carry it in their trace: the resolver imports only the caches
/// it wrote, and elaborates a lakefile whose cache another toolchain wrote, stock's included.
fn resolver_githash(resolver: &Path) -> String {
    format!("leap-{}", resolver.parent().and_then(Path::file_name).expect("the resolver's key").to_string_lossy())
}

/// The environment a run of `resolver` is given whatever its caller's, as the plan cache observes its runs
/// (`plan_cache::snapshot`): its githash ([`resolver_githash`]) and toolchain (`LEAP_TOOLCHAIN`), which every resolver
/// invocation passes so both CLI builds and `leap serve` validate observations consistently even when `LEAP_TOOLCHAIN`
/// is unset in the caller's environment.
fn resolver_given(resolver: &Path, base: &Path) -> [(&'static str, String); 2] {
    [
        ("LEAN_GITHASH", resolver_githash(resolver)),
        ("LEAP_TOOLCHAIN", base.display().to_string()),
    ]
}

/// The Lake options (`LakeOptions`' `options`, a JSON object by module) of the modules the file `targets` lists, in the
/// workspace `dir`, as a file build resolves its project's (`build::options`): run from leap's build of the resolver
/// over the toolchain set this process runs on (`LEAP_TOOLCHAIN`), or else the installed one ([`toolchain_set`]), on
/// that set (the builds' `LEAP_TOOLCHAIN`; a file build's process has threads, and starts them in no other
/// environment).
pub(crate) fn lake_options(dir: &Path, modules: &[&str]) -> serde_json::Map<String, serde_json::Value> {
    let toolchain = std::env::var_os("LEAP_TOOLCHAIN").map_or_else(toolchain_set, PathBuf::from);
    let resolver_path = resolver_path_for(&toolchain);
    let leap = std::env::current_exe().expect("this executable");
    let prefix = toolchain_prefix();
    let entry = crate::elab::lean_meta::cache_dir().join("options")
        .join(plan_cache::key(&resolver_path, &leap, dir, &prefix, &[]));
    let (mut rows, mut prev) = match plan_cache::lookup_rows_with_snapshot(&entry, &resolver_given(&resolver_path, &toolchain)) {
        Some((rows, obs, snap)) => (rows, Some((obs, snap))),
        None => (Default::default(), None),
    };
    for _attempt in 0..2 {
        let missing: Vec<&str> = modules.iter().copied().filter(|m| !rows.contains_key(*m)).collect();
        if missing.is_empty() {
            break;
        }
        let githash = resolver_githash(&resolver_path);
        let tc_key = crate::artifact::hex(&load_manifest(&toolchain).key());
        let frontend = load_frontend_options(&resolver_path);
        let given = resolver_given(&resolver_path, &toolchain);
        let native = match crate::build::toml_workspace::resolve_workspace(dir, &prefix, &githash, &tc_key, frontend.as_ref(), &given) {
            crate::build::toml_workspace::NativeTomlResult::Resolved { catalog, observed: obs, snapshot, mutated } => {
                crate::build::plan::lake_options_from_catalog(&catalog, &missing).map(|res| (res, obs, snapshot, mutated))
            }
            crate::build::toml_workspace::NativeTomlResult::Fallback => None,
        };
        let (resolved, run_and_snap): (
            serde_json::Map<String, serde_json::Value>,
            Option<(lean_rt::prims::io::Observed, plan_cache::Snapshot)>,
        ) = if let Some((resolved, run, snapshot, mutated)) = native {
            let captured = (!mutated).then_some(snapshot).flatten().map(|s| (run, s));
            (resolved, captured)
        } else {
            let resolver = resolver(&toolchain);
            let list = entry.with_extension(format!("modules-{}", unique_suffix()));
            std::fs::create_dir_all(entry.parent().expect("the options' directory")).expect("create the options' directory");
            std::fs::write(&list, missing.join("\n")).expect("write the modules to resolve");
            let args = [String::from("options"), list.display().to_string(), prefix.display().to_string()];
            let frontend_cache_out = frontend_options_cache_path(&resolver);
            let mut env = resolver_given(&resolver, &toolchain).to_vec();
            if !frontend_options_available(&resolver) {
                env.push(("LEAP_FRONTEND_OPTIONS_OUT", frontend_cache_out.display().to_string()));
            }
            let (code, run, output) = run_resolver(&resolver, &args, &leap, dir, &env);
            let _ = std::fs::remove_file(&list);
            if code != 0 { fail(&format!("Lake option resolution in {} failed: {}", dir.display(), String::from_utf8_lossy(&output))); }
            let resolved: serde_json::Map<String, serde_json::Value> = serde_json::from_slice(&output).expect("resolved Lake module options");
            let captured = run.and_then(|mut run| {
                Workspace::strip_observed_paths(&mut run, &[list.as_path()]);
                Workspace::strip_observed_tmp_siblings(&mut run, &frontend_cache_out);
                Workspace::strip_observed_prefix(&mut run, &dir.join(".lake/leap/config"));
                run.env.remove("LEAP_FRONTEND_OPTIONS_OUT");
                run.captured.env.remove("LEAP_FRONTEND_OPTIONS_OUT");
                let given = resolver_given(&resolver, &toolchain);
                let snap = plan_cache::snapshot_from_observed(&run, &given)?;
                run.clear_captured();
                Some((run, snap))
            });
            (resolved, captured)
        };
        if let Some((prev_obs, prev_snap)) = prev.take() {
            if let Some((run, run_snap)) = run_and_snap
                && let Some((merged_obs, merged_snap)) =
                    plan_cache::merge_with_snapshot(&prev_obs, &prev_snap, &run, &run_snap)
            {
                rows.extend(resolved);
                plan_cache::store_rows_snapshot(&entry, &rows, &merged_obs, &merged_snap);
                break;
            }
            // Conflicting or unverified overlap with previously cached rows: discard stale cached rows and
            // re-resolve all requested modules together from a single consistent configuration.
            rows.clear();
            continue;
        }
        rows.extend(resolved);
        if let Some((run, run_snap)) = run_and_snap {
            plan_cache::store_rows_snapshot(&entry, &rows, &run, &run_snap);
        }
        break;
    }
    modules.iter().map(|&m| (m.to_owned(), rows[m].clone())).collect()
}

/// `lake-options DIR MODULE...`: the Lake options of the MODULEs in the workspace DIR, as a file build resolves them
/// ([`lake_options`]), printed as a JSON object by module: a run of many file builds in one workspace resolves their
/// modules at once first.
pub fn lake_options_command(args: &[String]) -> i32 {
    let [dir, modules @ ..] = args else { fail("expected `lake-options DIR MODULE...`") };
    let dir = std::fs::canonicalize(dir).unwrap_or_else(|e| fail(&format!("{dir}: {e}")));
    let modules: Vec<&str> = modules.iter().map(String::as_str).collect();
    println!("{}", serde_json::Value::Object(lake_options(&dir, &modules)));
    0
}

/// `leap-elab cache-identity`: what this binary's keys in the release server's cache hash besides a package's own
/// (`build::dependency_cache::key`), as JSON: its build identity and its toolchain set's key, and its toolchain set's
/// Lean core (`build::deps::core_id`). release/build.sh records them in a release's metadata.json, from which
/// release/cache-key.py computes an archive's key without running the binary; a producer's metadata on the server
/// (`FORMAT/producers/ID.json`) is them, which `leap cache get --baseline=ID` reads.
pub fn cache_identity_command() -> i32 {
    let toolchain = toolchain_set();
    let base = load_manifest(&toolchain).key();
    let core = crate::build::deps::core_id(&toolchain);
    println!("{}", serde_json::json!({"buildId": env!("LEAP_BUILD_ID"), "baseKey": crate::artifact::hex(&base), "coreId": core}));
    0
}

/// `bundle-programs DIR`: build leap's built-in helper programs (`LakeOptions` resolver and `LeapServer` LSP adapter)
/// over the active toolchain set and copy their module artifacts and manifests into `DIR/<kind>/<key>/` for release
/// tarballs so first-run `leap build` and `lake serve` do not compile them from source.
pub fn bundle_programs_command(args: &[String]) -> i32 {
    let [out] = args else { fail("expected `bundle-programs DIR`") };
    // Capture against the bundle's own caches, even when the caller overrides HOME's defaults.
    leap_sys::process::remove_env_var("LEAP_RUN_CACHE_DIR");
    leap_sys::process::remove_env_var("LEAP_BUILD_CACHE");
    let out = std::path::absolute(out).unwrap_or_else(|e| fail(&format!("{out}: {e}")));
    // Remove a partial bundle only when this invocation created the output directory.
    if let Some(parent) = out.parent() {
        std::fs::create_dir_all(parent).unwrap_or_else(|e| fail(&format!("{}: {e}", parent.display())));
    }
    let cleanup = match std::fs::create_dir(&out) {
        Ok(()) => Some(TempPath::new(out.clone())),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && out.is_dir() => None,
        Err(e) => fail(&format!("{}: {e}", out.display())),
    };
    let base = std::env::var_os("LEAP_TOOLCHAIN").map_or_else(toolchain_set, PathBuf::from);
    use_toolchain(&base);
    let base_set = load_set(&base);
    let on = ("LEAP_TOOLCHAIN", base.display().to_string());
    let programs = [
        ("resolver", "LakeOptions", LAKE_OPTIONS),
        ("lsp-server", "LeapServer", LEAP_SERVER),
    ];
    // Let the helper builds read the same snapshots a fresh installation will map.
    bundle_toolchain_startup_snapshots(&base, &out);
    let work = TempDir::new("leap-bundle-ranges");
    let work_home = ("HOME", work.path().display().to_string());
    let bundled_slots = out.join("native-slots");
    if bundled_slots.is_dir() {
        copy_bundled_slots(&bundled_slots, &work.path().join(".cache/leap/native-slots"));
    }
    let mut captures = Vec::new();
    for (kind, module, source) in programs {
        let capture = work.path().join(kind);
        // A cache hit skips elaboration and its working-set capture. Build the release helpers
        // from source in a private home, staging their sets beside the bundle for hard links.
        let env = [
            on.clone(),
            work_home.clone(),
            (crate::build::startup_files::CAPTURE, capture.display().to_string()),
        ];
        let stage = TempPath::new(crate::build::deps::sibling_temp(&out.join("helpers"), "capture"));
        let dir = stage.path().join(kind).join("program");
        let set_dir = build_program_set(&base_set, &dir, module, source, &env).unwrap_or_else(|e| e.exit());
        captures.push(capture);
        let built_set = crate::build::deps::DependencySet::load(&set_dir);
        let key = program_set_key(&base_set, module, source);
        let dest = out.join(kind).join(key);
        let store = dest.join("artifacts");
        std::fs::create_dir_all(&store)
            .unwrap_or_else(|e| fail(&format!("{}: {e}", store.display())));
        let mut modules = Vec::new();
        for m in &built_set.modules[base_set.modules.len()..] {
            let to = crate::artifact::path(&store, &m.hash);
            if let Some(parent) = to.parent() {
                std::fs::create_dir_all(parent)
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", parent.display())));
            }
            copy_atomic(&m.path, &to)
                .unwrap_or_else(|e| fail(&format!("{}: {e}", to.display())));
            modules.push((m.header.module.clone(), crate::artifact::hex(&m.hash)));
        }
        assert!(!modules.is_empty(), "bundle-programs built no modules for {module}");
        let manifest = BundledProgramManifest {
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            build_id: env!("LEAP_BUILD_ID").to_owned(),
            modules,
        };
        let manifest_path = dest.join("built.json");
        write_output(&manifest_path, serde_json::to_vec(&manifest).expect("serialize bundled program manifest"));
        if kind == "resolver" {
            let leap = std::env::current_exe().expect("this executable");
            let cwd = std::env::current_dir().expect("current directory");
            let args = [String::from("frontend-options")];
            let (code, _, output) = run_resolver(&set_dir, &args, &leap, &cwd, &[on.clone(), work_home.clone()]);
            if code != 0 {
                fail(&format!("bundle-programs: LakeOptions frontend-options failed: {}", String::from_utf8_lossy(&output)));
            }
            let _: Vec<String> = serde_json::from_slice(&output)
                .unwrap_or_else(|e| fail(&format!("bundle-programs: invalid frontend-options JSON: {e}")));
            let fe_path = out.join("frontend-options.json");
            write_output(&fe_path, &output);
            bundle_prebuilt_pkg_configs(&set_dir, &base_set, &out, &on, &work_home);
        }
    }
    let work_slots = work.path().join(".cache/leap/native-slots");
    if work_slots.is_dir() {
        copy_bundled_slots(&work_slots, &bundled_slots);
    }
    crate::build::startup_files::bundle(&base, &out, base_set.key(), &captures);
    if let Some(mut guard) = cleanup { guard.disarm(); }
    0
}

/// Pre-evaluate the pinned `mathlib` and `proofwidgets` `lakefile.lean` configurations using the
/// freshly built `LakeOptions` resolver and ship them in `out/package-configs/<key>.json` so
/// Mathlib-dependent `lakefile.toml` workspaces resolve natively without starting `LakeOptions`.
fn bundle_prebuilt_pkg_configs(
    resolver_set: &Path,
    base_set: &crate::build::deps::DependencySet,
    out: &Path,
    toolchain_env: &(&str, String),
    home_env: &(&str, String),
) {
    let leap = std::env::current_exe().expect("this executable");
    let tc_key = crate::artifact::hex(&base_set.key());
    let githash = resolver_githash(resolver_set);
    let temp = TempDir::new("leap-bundle-pkgcfg");
    let work = temp.path();
    let install_path = try_toolchain_prefix()
        .unwrap_or_else(|_| work.to_path_buf())
        .display()
        .to_string();
    let dest_dir = out.join("package-configs");
    let lake_cfg_dir = out.join("lake-config");
    let env = [toolchain_env.clone(), home_env.clone(), ("LEAN_GITHASH", githash.clone())];

    let eval_one = |name: &str, source_bytes: &[u8], opts: &[(String, String)], tag: &str| {
        let pkg_dir = work.join(format!("{name}-{tag}"));
        let lakefile = pkg_dir.join("lakefile.lean");
        write_output(&lakefile, source_bytes);
        let out_json = work.join(format!("{name}-{tag}.json"));
        let opts_json = serde_json::to_string(opts).expect("serialize lakeOpts");
        let args = [
            String::from("pkg-config"),
            out_json.display().to_string(),
            install_path.clone(),
            lakefile.display().to_string(),
            opts_json,
        ];
        let (code, _, output) = run_resolver(resolver_set, &args, &leap, &pkg_dir, &env);
        if code != 0 {
            fail(&format!(
                "bundle-programs: LakeOptions pkg-config failed for {name} ({tag}): {}",
                String::from_utf8_lossy(&output)
            ));
        }
        let bytes = std::fs::read(&out_json)
            .unwrap_or_else(|e| fail(&format!("bundle-programs: read {}: {e}", out_json.display())));
        let extracted: crate::build::toml_workspace::ExtractedPkgConfig = serde_json::from_slice(&bytes)
            .unwrap_or_else(|e| fail(&format!("bundle-programs: invalid pkg-config JSON for {name}: {e}")));
        crate::build::toml_workspace::write_bundled_pkg_config(&dest_dir, &tc_key, source_bytes, &extracted)
            .unwrap_or_else(|e| fail(&format!("bundle-programs: write package-config for {name} in {}: {e}", dest_dir.display())));
        // Also ship the elaborated `lakefile.olean` (relocatable when it never references `__dir__`)
        // so cold root builds and `pkg-natives` import it without re-elaborating `lakefile.lean`.
        if !source_bytes.windows(7).any(|w| w == b"__dir__")
            && !pkg_dir.join(".lake/leap/config/has-messages").exists()
        {
            let cfg_src = pkg_dir.join(".lake/leap/config/0");
            let (olean, trace) = (cfg_src.join("lakefile.olean"), cfg_src.join("lakefile.olean.trace"));
            if olean.is_file()
                && let Some((idx, tr_name, tr_hash, tr_opts)) = Workspace::lake_config_trace_full(&trace)
                && idx == 0
                && tr_name == "[anonymous]"
                && tr_hash == githash
            {
                let key = Workspace::lake_config_key(&githash, "[anonymous]", source_bytes);
                let subdir = Workspace::lake_config_opts_subdir(idx, &tr_opts);
                let dst = lake_cfg_dir.join(&key).join(&subdir);
                std::fs::create_dir_all(&dst).unwrap_or_else(|e| fail(&format!("{}: {e}", dst.display())));
                let dst_olean = dst.join("lakefile.olean");
                std::fs::copy(&olean, &dst_olean)
                    .unwrap_or_else(|e| fail(&format!("bundle-programs: copy lakefile.olean for {name} to {}: {e}", dst_olean.display())));
                let dst_trace = dst.join("lakefile.olean.trace");
                std::fs::copy(&trace, &dst_trace)
                    .unwrap_or_else(|e| fail(&format!("bundle-programs: copy lakefile.olean.trace for {name} to {}: {e}", dst_trace.display())));
            }
        }
        extracted
    };

    let mathlib = eval_one("mathlib", BUNDLED_MATHLIB_LAKEFILE, &[], "default");
    eval_one("proofwidgets", BUNDLED_PROOFWIDGETS_LAKEFILE, &[], "default");
    let mut seen_pw_opts: Vec<Vec<(String, String)>> = vec![Vec::new()];
    for dep in &mathlib.pkg.deps {
        if dep.name == "proofwidgets" && !seen_pw_opts.contains(&dep.opts) {
            let tag = format!("opt{}", seen_pw_opts.len());
            eval_one("proofwidgets", BUNDLED_PROOFWIDGETS_LAKEFILE, &dep.opts, &tag);
            seen_pw_opts.push(dep.opts.clone());
        }
    }
}

/// Copy finalized native slot sidecars (`*.slots-*`) from `src` into `dst`.
fn copy_bundled_slots(src: &Path, dst: &Path) {
    std::fs::create_dir_all(dst).unwrap_or_else(|e| fail(&format!("{}: {e}", dst.display())));
    for entry in std::fs::read_dir(src).unwrap_or_else(|e| fail(&format!("{}: {e}", src.display()))) {
        let entry = entry.unwrap_or_else(|e| fail(&format!("{}: {e}", src.display())));
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else { continue };
        if !name_str.contains(".slots-") {
            continue;
        }
        let from = entry.path();
        if from.is_file() {
            let to = dst.join(&name);
            copy_atomic(&from, &to).unwrap_or_else(|e| fail(&format!("{}: {e}", to.display())));
        }
    }
}

/// Recursively copy directory `src` into `dst`, skipping lock/temporary files and `module-visibility.bin`
/// (which hashes `dev`/`ino` and is rebuilt cheaply per install).
fn copy_bundled_dir(src: &Path, dst: &Path) {
    std::fs::create_dir_all(dst).unwrap_or_else(|e| fail(&format!("{}: {e}", dst.display())));
    for entry in std::fs::read_dir(src).unwrap_or_else(|e| fail(&format!("{}: {e}", src.display()))) {
        let entry = entry.unwrap_or_else(|e| fail(&format!("{}: {e}", src.display())));
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else { continue };
        if name_str.starts_with('.') || name_str.ends_with(".lease") || name_str.ends_with(".build")
            || name_str.ends_with(".tmp") || name_str == crate::modules::VISIBILITY_CACHE
        {
            continue;
        }
        let from = entry.path();
        let to = dst.join(&name);
        if from.is_dir() {
            copy_bundled_dir(&from, &to);
        } else if from.is_file() {
            copy_atomic(&from, &to).unwrap_or_else(|e| fail(&format!("{}: {e}", to.display())));
        }
    }
}

/// Pre-build the toolchain's startup snapshot (`deps_snapshot`, `kernel.image`, and `startup/` indices)
/// into `out/snapshots` and `out/startup` at release-build time so first-run builds and `LakeOptions`
/// fallback runs on a fresh `HOME` map them directly without replaying Lean core.
fn bundle_toolchain_startup_snapshots(base: &Path, out: &Path) {
    let temp = TempDir::new("leap-bundle-snap");
    let fake_home = temp.path().join("home");
    std::fs::create_dir_all(&fake_home).unwrap_or_else(|e| fail(&format!("{}: {e}", fake_home.display())));
    toolchain_startup_snapshots(base, &fake_home).unwrap_or_else(|e| fail(&format!("bundle-programs: {e}")));
    let snap_src = fake_home.join(".cache/leap/snapshots");
    if snap_src.is_dir() {
        let snap_dst = out.join("snapshots");
        for entry in std::fs::read_dir(&snap_src).unwrap_or_else(|e| fail(&format!("{}: {e}", snap_src.display()))) {
            let entry = entry.unwrap_or_else(|e| fail(&format!("{}: {e}", snap_src.display())));
            let from = entry.path();
            let name = entry.file_name();
            if let Some(key) = name.to_str()
                && from.is_dir()
                && crate::build::cache::snapshot_complete(&from, key)
            {
                copy_bundled_dir(&from, &snap_dst.join(key));
            }
        }
    }
    let startup_src = fake_home.join(".cache/leap/startup");
    if startup_src.is_dir() {
        copy_bundled_dir(&startup_src, &out.join("startup"));
    }
    let slots_src = fake_home.join(".cache/leap/native-slots");
    if slots_src.is_dir() {
        copy_bundled_slots(&slots_src, &out.join("native-slots"));
    }
}

/// The startup snapshot of the toolchain set `base` (its dependency snapshot, kernel image and `startup/` indices),
/// made in the user's cache of the home `home` by a build of a module that imports `Init` alone over it.
fn toolchain_startup_snapshots(base: &Path, home: &Path) -> Result<(), String> {
    let temp = TempDir::try_new("leap-toolchain-snap")?;
    let work = temp.path();
    let write = |path: &Path, bytes: &[u8]| write_atomic(path, bytes).map_err(|e| format!("{}: {e}", path.display()));
    let seed_file = work.join("StartupSeed.lean");
    write(&seed_file, b"import Init\n")?;
    let imp = |m: &str, meta: bool| serde_json::json!({"module": m, "importAll": false, "isExported": true, "isMeta": meta});
    let plan = serde_json::json!({
        "targets": [],
        "env": [],
        "natives": [],
        "modules": [{
            "name": "Leap.StartupSeed",
            "file": seed_file,
            "package": null,
            "module": false,
            "imports": [imp("Init", false), imp("Init", true)],
            "settings": [],
            "precompile": false
        }]
    });
    let plan_path = work.join("plan.json");
    write(&plan_path, plan.to_string().as_bytes())?;
    let build_out = work.join("build");
    let mut build = Command::new(std::env::current_exe().map_err(|e| format!("this executable: {e}"))?);
    own_build(&mut build);
    build
        .arg("build")
        .arg("--plan")
        .arg(&plan_path)
        .arg(base)
        .arg(&build_out)
        .arg("--startup-only")
        .arg("Leap.StartupSeed")
        .env("HOME", home)
        .env("LEAP_TOOLCHAIN", base)
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_LEAN_PATH");
    let log_path = work.join("startup.log");
    let status = quiet_build_with_poll(build.stdin(Stdio::null()), &log_path, None, |_| {}).map_err(ProgramError::message)?;
    if !status.success() {
        return Err(error_with_log(&format!("the toolchain's startup snapshot: its build ended with {status}"), &log_path));
    }
    Ok(())
}

/// The source of stock's elaboration-data exporter (bench/term-elab/TermElab.lean), whose `meta` mode writes what each
/// module gives its importers.
const TERM_ELAB: &str = include_str!("../../bench/term-elab/TermElab.lean");

/// `meta-export SET OUT MODULE... [-- MODULE...]`: `TermElab.lean meta OUT MODULE... [-- MODULE...]` run by leap over the
/// dependency set SET, from its artifacts: the elaboration data of the MODULEs' import closure (of the modules after
/// `--` if given) as Lean's `importModules` reads it from the modules SET has, in stock's metadata format. The
/// program's exit status.
fn meta_export_program(set: &Path) -> PathBuf {
    let toolchain = toolchain_set();
    use_toolchain(&toolchain);
    let (base_set, dir) = program_set_dir(set, "term-elab", "Leap.TermElab", TERM_ELAB);
    if crate::build::deps::DependencySet::is_complete(&dir.join("set")) {
        return dir.join("set");
    }
    let tc_canon = std::fs::canonicalize(&toolchain).unwrap_or_else(|_| toolchain.clone());
    if set != tc_canon {
        let tc_set = load_set(&tc_canon);
        if base_set.toolchain_key() == tc_set.key() {
            let tc_program = program_set(&tc_canon, "term-elab", "Leap.TermElab", TERM_ELAB, &[]).unwrap_or_else(|e| e.exit());
            let tc_prog_set = load_set(&tc_program);
            let built: Vec<(String, crate::artifact::Hash)> = tc_prog_set.modules[tc_set.modules.len()..]
                .iter()
                .map(|m| (m.header.module.clone(), m.hash))
                .collect();
            if !built.is_empty() {
                let work = crate::build::deps::sibling_temp(&dir, "tmp");
                let _cleanup = TempPath::new(work.clone());
                crate::build::deps::DependencySet::write(
                    &work.join("set"),
                    &base_set,
                    &tc_program.join("artifacts"),
                    &built,
                    &set.join("head.jsonl"),
                    Some(crate::build::deps::Layers::over(&base_set)),
                ).unwrap_or_else(|e| fail(&e));
                publish_program_dir(&work, &dir).unwrap_or_else(|e| fail(&e));
                return dir.join("set");
            }
        }
    }
    program_set(set, "term-elab", "Leap.TermElab", TERM_ELAB, &[]).unwrap_or_else(|e| e.exit())
}

pub fn meta_export(args: &[String]) -> i32 {
    if let [flag, set] = args && flag == "--prepare" {
        let set = std::fs::canonicalize(set).unwrap_or_else(|e| fail(&format!("{set}: {e}")));
        let program = meta_export_program(&set);
        let prog_set = load_set(&program);
        let temp = TempDir::new("leap-meta-snap");
        let cache = crate::elab::lean_meta::cache_dir();
        let _lease = crate::build::driver::deps_snapshot(&prog_set, &temp.path().join("snap"), &cache)
            .unwrap_or_else(|e| fail(&format!("prepare dependency snapshot: {e}")));
        return 0;
    }
    let [set, out, rest @ ..] = args else { fail("expected `meta-export SET OUT MODULE... [-- MODULE...]`") };
    let set = std::fs::canonicalize(set).unwrap_or_else(|e| fail(&format!("{set}: {e}")));
    let out = std::path::absolute(out).expect("the export's directory");
    let program = meta_export_program(&set);
    let mut run = vec![String::from("meta"), out.display().to_string()];
    run.extend(rest.iter().cloned());
    let leap = std::env::current_exe().expect("this executable");
    let (code, _, output) = run_main(&program, "Leap.TermElab", &run, &leap, &std::env::current_dir().expect("the current directory"), &[]);
    std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the exporter's output");
    code
}

fn program_set_key_for(
    build_id: &str,
    base_set: &crate::build::deps::DependencySet,
    module: &str,
    source: &str,
) -> String {
    let mut key = blake3::Hasher::new();
    let base_key = base_set.key();
    let layers = crate::build::deps::Layers::over(base_set).text();
    for part in [build_id.as_bytes(), &base_key[..], layers.as_bytes(), module.as_bytes(), source.as_bytes()] {
        key.update(&(part.len() as u64).to_le_bytes());
        key.update(part);
    }
    key.finalize().to_hex()[..32].to_owned()
}

fn program_set_key(base_set: &crate::build::deps::DependencySet, module: &str, source: &str) -> String {
    program_set_key_for(env!("LEAP_BUILD_ID"), base_set, module, source)
}

fn program_set_dir(base: &Path, kind: &str, module: &str, source: &str) -> (std::rc::Rc<crate::build::deps::DependencySet>, PathBuf) {
    let base_set = load_set(base);
    let key = program_set_key(&base_set, module, source);
    let dir = crate::elab::lean_meta::cache_dir().join(kind).join(key);
    (base_set, dir)
}

#[derive(serde::Serialize, serde::Deserialize)]
struct BundledProgramManifest {
    format: String,
    build_id: String,
    modules: Vec<(String, String)>,
}

fn bundled_program_built_for(
    bundled: &Path,
    expected_build_id: &str,
    expected_module: &str,
) -> Option<Vec<(String, crate::artifact::Hash)>> {
    let bytes = std::fs::read(bundled.join("built.json")).ok()?;
    let manifest: BundledProgramManifest = serde_json::from_slice(&bytes).ok()?;
    if manifest.format != crate::artifact::hex(&crate::artifact::toolchain())
        || manifest.build_id != expected_build_id
        || manifest.modules.is_empty()
        || !manifest.modules.iter().any(|(m, _)| m == expected_module)
    {
        return None;
    }
    let store = bundled.join("artifacts");
    let mut built = Vec::with_capacity(manifest.modules.len());
    for (module, hex) in manifest.modules {
        let hash = crate::artifact::of_hex(&hex).ok()?;
        if !crate::artifact::path(&store, &hash).is_file() {
            return None;
        }
        built.push((module, hash));
    }
    Some(built)
}

fn bundled_program_built(bundled: &Path, expected_module: &str) -> Option<Vec<(String, crate::artifact::Hash)>> {
    bundled_program_built_for(bundled, env!("LEAP_BUILD_ID"), expected_module)
}

fn materialize_bundled_program(
    bundled: &Path,
    base: &Path,
    base_set: &crate::build::deps::DependencySet,
    expected_module: &str,
    dir: &Path,
) -> Result<bool, String> {
    let Some(built) = bundled_program_built(bundled, expected_module) else {
        return Ok(false);
    };
    let work = crate::build::deps::sibling_temp(dir, "tmp");
    let _cleanup = TempPath::new(work.clone());
    crate::build::deps::DependencySet::write(
        &work.join("set"),
        base_set,
        &bundled.join("artifacts"),
        &built,
        &base.join("head.jsonl"),
        Some(crate::build::deps::Layers::over(base_set)),
    )?;
    publish_program_dir(&work, dir)?;
    Ok(true)
}

/// Atomically publish a staged program cache directory `work` (holding a complete `set/`) at `dir`, retiring any
/// incomplete leftover at `dir` first.
fn publish_program_dir(work: &Path, dir: &Path) -> Result<(), String> {
    let complete = |d: &Path| crate::build::deps::DependencySet::is_complete(&d.join("set"));
    crate::build::deps::publish_complete_dir(work, dir, complete)
        .map_err(|e| format!("publish program set at {}: {e}", dir.display()))?;
    if !complete(dir) { return Err(format!("incomplete program set at {}", dir.display())); }
    Ok(())
}

fn program_set_cached(base: &Path, kind: &str, module: &str, source: &str) -> bool {
    let (base_set, dir) = program_set_dir(base, kind, module, source);
    if crate::build::deps::DependencySet::is_complete(&dir.join("set")) {
        return true;
    }
    let key = program_set_key(&base_set, module, source);
    exe_root()
        .map(|root| root.join("programs").join(kind).join(key))
        .is_some_and(|bundled| bundled_program_built(&bundled, module).is_some())
}

/// Keep a nested cache failure distinct until the caller can decide how to recover.
/// The CLI propagates the status to its retry loop. The template notifies the watchdog.
enum ProgramError {
    Cache(String),
    Other(String),
}

impl From<String> for ProgramError {
    fn from(message: String) -> Self { Self::Other(message) }
}

impl ProgramError {
    fn message(self) -> String {
        match self { Self::Cache(message) | Self::Other(message) => message }
    }

    fn exit(self) -> ! {
        match self {
            Self::Other(message) => fail(&message),
            Self::Cache(message) => {
                if std::env::var_os(crate::build::partial::EVICT_VAR).is_none() {
                    clear_any_transient();
                    eprintln!("error: {message}");
                }
                exit_clean(crate::build::partial::EXIT)
            }
        }
    }
}

/// The set of the base set `base` and leap's build of the program module `module`, of source `source`, over it, with the
/// environment variables `env` and no stock file (`LEAP_LEAN_PATH`): made once per build identity, base set, module
/// name, and source, in `~/.cache/leap/KIND/KEY`. When a release bundles the pre-built module artifact under
/// `<root>/programs/KIND/KEY`, materializes the set directly without elaborating from source.
fn program_set(base: &Path, kind: &str, module: &str, source: &str, env: &[(&str, String)]) -> Result<PathBuf, ProgramError> {
    let (base_set, dir) = program_set_dir(base, kind, module, source);
    if crate::build::deps::DependencySet::is_complete(&dir.join("set")) { return Ok(dir.join("set")); }
    let key = program_set_key(&base_set, module, source);
    if let Some(root) = exe_root() {
        let bundled = root.join("programs").join(kind).join(key);
        if materialize_bundled_program(&bundled, base, &base_set, module, &dir)? {
            return Ok(dir.join("set"));
        }
    }
    build_program_set(&base_set, &dir, module, source, env)
}

fn build_program_set(
    base_set: &crate::build::deps::DependencySet, dir: &Path, module: &str, source: &str, env: &[(&str, String)],
) -> Result<PathBuf, ProgramError> {
    let base = &base_set.dir;
    // Built in a unique staging directory beside its place and published atomically so a program's set exists only complete.
    let work = crate::build::deps::sibling_temp(dir, "tmp");
    let mut cleanup = TempPath::new(work.clone());
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let file = work.join(format!("{module}.lean"));
    std::fs::write(&file, source).map_err(|e| format!("{}: {e}", file.display()))?;
    let (is_module, imports) = crate::build::plan::parse_imports(source)
        .map_err(|(_, e)| format!("{module}'s header: {e}"))?;
    let imports: Vec<serde_json::Value> = imports.iter().map(|i| serde_json::json!({"module": i.module, "importAll": i.import_all,
        "isExported": i.is_exported, "isMeta": i.is_meta})).collect();
    let plan = serde_json::json!({"targets": [], "env": [], "natives": [], "modules": [{"name": module, "file": file, "package": null, "module": is_module,
        "imports": imports, "settings": [], "precompile": false}]});
    let plan_path = work.join("plan.json");
    std::fs::write(&plan_path, plan.to_string()).map_err(|e| format!("{}: {e}", plan_path.display()))?;
    let out = work.join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    own_build(&mut build);
    build.arg("build").arg("--plan").arg(plan_path).arg(base).arg(&out).arg(module).envs(env.iter().map(|(k, v)| (k, v))).env_remove("LEAP_LEAN_PATH");
    let log = work.join("build.log");
    let status = quiet_build_with_poll(build.stdin(Stdio::null()), &log, None, |_| {})?;
    if !status.success() || !out.join("status.jsonl").is_file() {
        cleanup.disarm();
        return Err(error_with_log(&format!("the build ended with {status}"), &log).into());
    }
    let built = built_modules(&out);
    if built.is_empty() {
        // Keep the build log named in the diagnostic for a module that failed to elaborate.
        cleanup.disarm();
        let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
        if !messages.trim().is_empty() {
            return Err(format!("leap's build of {module} failed (log: {}):\n{}", log.display(), messages.trim()).into());
        }
        return Err(error_with_log(&format!("leap's build of {module} failed"), &log).into());
    }
    crate::build::deps::DependencySet::write(&work.join("set"), base_set, &out.join("artifacts"), &built, &base.join("head.jsonl"),
        Some(crate::build::deps::Layers::over(base_set)))?;
    publish_program_dir(&work, dir)?;
    Ok(dir.join("set"))
}

/// The new bytes of a file another process writes, copied to standard output as they come ([`quiet_build_with_poll`]).
struct Follow {
    path: PathBuf,
    offset: u64,
}

impl Follow {
    /// Copy what the file holds past what was copied: none while it does not exist yet.
    fn pump(&mut self) {
        use std::io::{Read, Seek, Write};
        let Ok(mut file) = std::fs::File::open(&self.path) else { return };
        if file.seek(std::io::SeekFrom::Start(self.offset)).is_err() { return; }
        let mut new = Vec::new();
        if file.read_to_end(&mut new).is_err() || new.is_empty() { return; }
        self.offset += new.len() as u64;
        let mut stdout = std::io::stdout().lock();
        stdout.write_all(&new).expect("print the program's output");
        stdout.flush().expect("print the program's output");
    }
}

/// Run a helper build, returning its output failures to the CLI or the language server that requested it.
fn quiet_build_with_poll(
    build: &mut Command,
    log: &Path,
    mut follow: Option<Follow>,
    mut on_poll: impl FnMut(&mut Option<std::process::ChildStdin>),
) -> Result<std::process::ExitStatus, ProgramError> {
    check_received_signal();
    prepare_managed_child(build);
    // An internal helper build (`program_set`, `run_main`) can be invoked from inside an outer build
    // (for example `options::resolve` -> `lake_options` during a checkpointed dependency run); isolate it
    // from any outer build's lane/checkpoint/recovery variables so it never joins the outer build's store.
    for v in crate::build::recovery::LANE_VARIABLES { build.env_remove(v); }
    build.env("LEAP_BUILD_LANES", "1");
    let log_file = std::fs::File::create(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let errors = crate::build::output::Errors::for_build(build).map_err(|e| format!("open abstract Unix socket for build diagnostics: {e}"))?;
    let mut child = build
        .stdout(log_file.try_clone().map_err(|e| format!("{}: {e}", log.display()))?)
        .stderr(log_file)
        .spawn()
        .map_err(|e| format!("run the build: {e}"))?;
    let mut stdin = child.stdin.take();
    let mut guard = ActiveChildGuard::arm(child.id());
    let status = loop {
        if leap_sys::process::received_signal() != 0 {
            #[cfg(unix)]
            if guard.pgid > 0 {
                let _ = leap_sys::process::kill(guard.pgid, true);
            }
            let _ = child.wait();
            guard.disarm();
            check_received_signal();
        }
        on_poll(&mut stdin);
        if let Some(f) = follow.as_mut() { f.pump(); }
        match child.try_wait().expect("wait for the build") {
            Some(status) => break status,
            None => {
                let delay = if stdin.is_some() { 5 } else { 25 };
                std::thread::sleep(std::time::Duration::from_millis(delay));
            }
        }
    };
    on_poll(&mut stdin);
    if let Some(f) = follow.as_mut() { f.pump(); }
    guard.disarm();
    check_received_signal();
    report_build_output(&errors)?;
    check_cache_failure(status.code(), log)?;
    Ok(status)
}

/// Run this command again in a process of its own, which records the artifacts it could not complete
/// (`build::partial::EVICT_VAR`), until it ends other than on such a failure: after each, the artifacts are evicted from
/// the user's store, so that their modules build from source, as they would without the cache, and the command runs
/// again. Each artifact counts once, and a run that evicts none ends the command with the failure's message, so the
/// command ends. The run shares this process's terminal and process group, which a terminal's signal reaches whole: this
/// process waits for the run to end on it; a signal to this process alone ends the run after a grace period, and this
/// process's end, the run. Its exit status is the command's.
fn rerun_past_cache_misses() -> i32 {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    let evict = std::env::temp_dir().join(format!("leap-cache-evict-{}", unique_suffix()));
    let _ = std::fs::remove_file(&evict);
    let mut argv = std::env::args_os();
    let arg0 = argv.next().expect("the command's name");
    let rest: Vec<std::ffi::OsString> = argv.collect();
    let exe = std::env::current_exe().unwrap_or_else(|e| fail(&format!("this program's path: {e}")));
    leap_sys::process::install_managed_child_signals();
    let mut retried = std::collections::BTreeSet::new();
    let code = loop {
        let mut run = Command::new(&exe);
        run.arg0(&arg0).args(&rest).env(crate::build::partial::EVICT_VAR, &evict);
        leap_sys::process::die_with_parent_cmd(&mut run);
        let mut child = run.spawn().unwrap_or_else(|e| fail(&format!("{}: {e}", exe.display())));
        // The run's pid leads no process group, so that the signal handler's kill of its group reaches nothing and the
        // handler leaves this process to wait for the run.
        leap_sys::process::set_active_child_pgid(child.id() as i32);
        let status = wait_through_signals(&mut child);
        leap_sys::process::set_active_child_pgid(0);
        let code = status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
        if code != crate::build::partial::EXIT || leap_sys::process::received_signal() != 0 { break code; }
        match crate::build::partial::evict_failed(&evict, &mut retried, |line| eprintln!("{line}")) {
            Ok(()) => continue,
            Err(message) => {
                if let Some(message) = message { eprintln!("{message}"); }
                break code;
            }
        }
    };
    let _ = std::fs::remove_file(&evict);
    code
}

/// The exit status of `child`, a run of this command ([`rerun_past_cache_misses`]), once it ends: on its own, or, a
/// signal to this process having gone unanswered for a grace period, killed. A `SIGTERM`, which a terminal does not
/// send to the run as it does `SIGINT`, the run gets too.
fn wait_through_signals(child: &mut std::process::Child) -> std::process::ExitStatus {
    const GRACE: std::time::Duration = std::time::Duration::from_secs(5);
    // The run's pidfd, which polls readable once the run ends: the wait between looks for signals sees its end at once,
    // and a signal interrupts it. The run stays unreaped until its status is taken, so a signal by its pid reaches it alone.
    let pidfd = leap_sys::process::pidfd_open(child.id() as libc::pid_t)
        .unwrap_or_else(|e| fail(&format!("wait for the build: {e}")));
    let mut signalled: Option<std::time::Instant> = None;
    loop {
        if let Some(status) = child.try_wait().unwrap_or_else(|e| fail(&format!("wait for the build: {e}"))) { return status; }
        let sig = leap_sys::process::received_signal();
        if sig != 0 {
            let at = *signalled.get_or_insert_with(|| {
                if sig == libc::SIGTERM { let _ = leap_sys::process::terminate(child.id() as i32); }
                std::time::Instant::now()
            });
            if at.elapsed() > GRACE {
                let _ = child.kill();
                return child.wait().unwrap_or_else(|e| fail(&format!("wait for the build: {e}")));
            }
        }
        match leap_sys::process::poll_read(std::os::fd::AsRawFd::as_raw_fd(&pidfd), 10) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => fail(&format!("wait for the build: {e}")),
        }
    }
}

/// A helper can record the failed artifact for eviction instead of printing its error.
fn check_cache_failure(code: Option<i32>, log: &Path) -> Result<(), ProgramError> {
    use crate::build::partial;
    if code != Some(partial::EXIT) { return Ok(()); }
    let log = std::fs::read_to_string(log).unwrap_or_default();
    let message = partial::failure_in(&log).map(str::to_owned).or_else(|| {
        let file = std::env::var_os(partial::EVICT_VAR)?;
        partial::read_failures(Path::new(&file), false).ok()?.pop().map(|f| f.message)
    }).unwrap_or_else(|| "the leap cache: an artifact could not be completed".into());
    Err(ProgramError::Cache(message.trim_start_matches("error: ").to_owned()))
}

/// The modules the build in `out` built, in build order, with their artifacts: those with an artifact, whose imports
/// have one too.
fn built_modules(out: &Path) -> Vec<(String, crate::artifact::Hash)> {
    std::fs::read_to_string(out.join("status.jsonl")).expect("the build's status").lines().filter_map(|l| {
        let row: serde_json::Value = serde_json::from_str(l).expect("a status row");
        if row["ifaceHit"] == true {
            return None;
        }
        let hash = crate::artifact::of_hex(row["artifact"].as_str()?).expect("an artifact hash");
        Some((row["module"].as_str().expect("a status row's module").to_owned(), hash))
    }).collect()
}

/// `cmd`, a build of leap's own that this process starts, as a build of its own: without the variables that make a
/// process a lane of a build (`recovery::LANE_VARIABLES`), which this process may have, as a lane or as a build over a
/// dependency run's checkpoint store, and which would make the started build join that build.
fn own_build(cmd: &mut Command) {
    for v in crate::build::recovery::LANE_VARIABLES { cmd.env_remove(v); }
}

/// Module `module`'s `main` run from the dependency set `set` with the arguments `args` in the directory `cwd`, as its
/// executable `app` runs (`IO.appPath`): the build of a module that imports `module` alone over `set` runs it
/// (`--run-main`), `module` from its artifact, with the environment variables `env` and no stock file
/// (`LEAP_LEAN_PATH`). Its exit status, what it observed outside its process when its `main` returned, and its output;
/// standard input is the program's.
pub fn run_main(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)])
    -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>)
{
    let env: Vec<(String, Option<String>)> = env.iter().map(|(k, v)| ((*k).to_owned(), Some(v.clone()))).collect();
    run_program(set, module, args, app, cwd, &env, false)
}

/// [`run_main`] with optional environment removals (`None` removes the variable).
pub fn run_main_with_env(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(String, Option<String>)])
    -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>)
{
    run_program(set, module, args, app, cwd, env, false)
}

/// [`run_main`] of a program the user runs (`lake update`, a script driver, `lean --run`): its output, standard
/// output and error both, printed to standard output as it writes it. Its exit status.
pub fn run_main_live(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)]) -> i32 {
    let env: Vec<(String, Option<String>)> = env.iter().map(|(k, v)| ((*k).to_owned(), Some(v.clone()))).collect();
    run_program(set, module, args, app, cwd, &env, true).0
}

/// Run Leap's internal `LakeOptions` resolver in workspace `cwd`, isolating its Lake config cache under
/// `.lake/leap/config` and enforcing Leap's `LEAN_GITHASH` override so user programs (even one named `LakeOptions`)
/// are never affected.
fn run_resolver(set: &Path, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)])
    -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>)
{
    plan_cache::invalidate_query_cache();
    let env: Vec<(String, Option<String>)> = env.iter().map(|(k, v)| ((*k).to_owned(), Some(v.clone()))).collect();
    let res = run_program_core(set, "LakeOptions", args, app, cwd, &env, false, false, true, |_| {});
    plan_cache::invalidate_query_cache();
    res
}

/// [`run_resolver`] with live output streaming (`lake update`, script drivers).
fn run_resolver_live(set: &Path, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)]) -> i32 {
    plan_cache::invalidate_query_cache();
    let env: Vec<(String, Option<String>)> = env.iter().map(|(k, v)| ((*k).to_owned(), Some(v.clone()))).collect();
    let code = run_program_core(set, "LakeOptions", args, app, cwd, &env, true, false, true, |_| {}).0;
    plan_cache::invalidate_query_cache();
    code
}

/// [`run_resolver`] with piped stdin and a poll callback so the parent can exchange data with the running resolver
/// (`LakeOptions meta` writing metadata and then reading reached native libraries from stdin).
fn run_resolver_interactive(
    set: &Path,
    args: &[String],
    app: &Path,
    cwd: &Path,
    env: &[(&str, String)],
    on_poll: impl FnMut(&mut Option<std::process::ChildStdin>),
) -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>) {
    plan_cache::invalidate_query_cache();
    let env: Vec<(String, Option<String>)> = env.iter().map(|(k, v)| ((*k).to_owned(), Some(v.clone()))).collect();
    let res = run_program_core(set, "LakeOptions", args, app, cwd, &env, false, true, true, on_poll);
    plan_cache::invalidate_query_cache();
    res
}

/// [`run_main`]'s run, its output followed live when `live` ([`run_main_live`]).
fn run_program(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(String, Option<String>)], live: bool)
    -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>)
{
    run_program_core(set, module, args, app, cwd, env, live, false, false, |_| {})
}

#[allow(clippy::too_many_arguments)]
fn run_program_core(
    set: &Path,
    module: &str,
    args: &[String],
    app: &Path,
    cwd: &Path,
    env: &[(String, Option<String>)],
    live: bool,
    pipe_stdin: bool,
    isolate_lake_config: bool,
    on_poll: impl FnMut(&mut Option<std::process::ChildStdin>),
) -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>) {
    let temp = TempDir::new("leap-run");
    let dir = temp.path();
    // The program's module, named apart from every workspace's (`Leap` names leap's own).
    let file = dir.join("RunMain.lean");
    write_output(&file, format!("import {module}\n"));
    // Lean's header of `import MODULE` (`HeaderSyntax.imports`): Init, Init for `meta`, then MODULE.
    let import = |m: &str, meta: bool| serde_json::json!({"module": m, "importAll": false, "isExported": true, "isMeta": meta});
    let plan = serde_json::json!({"targets": [], "env": [], "natives": [], "modules": [{"name": "Leap.RunMain", "file": file, "package": null, "module": false,
        "imports": [import("Init", false), import("Init", true), import(module, false)], "settings": [], "precompile": false}]});
    write_output(&dir.join("plan.json"), plan.to_string());
    let out = dir.join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    own_build(&mut build);
    build.arg("build").arg("--plan").arg(dir.join("plan.json")).arg(set).arg(&out).arg("Leap.RunMain").arg("--app-path").arg(app)
        .arg("--run-main").args(args)
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_OBSERVED_UNTIL")
        .env_remove("LEAP_OBSERVED_AFTER_RENAME")
        .env_remove("LEAP_OBSERVED_AFTER_SEP")
        .env_remove("LEAP_OBSERVED_AFTER_OUT")
        .env_remove("LEAP_LAKE_CONFIG_FROM")
        .env_remove("LEAP_LAKE_CONFIG_TO")
        .env_remove("LEAP_NATIVES_CHILD_ENV_START")
        .env_remove("LEAP_NATIVES_CHILD_PATH")
        .env_remove("LEAP_NATIVES_CHILD_NO_CACHE")
        .env_remove("LEAP_NATIVES_CHILD_TOOLCHAIN");
    for (k, v) in env {
        match v {
            Some(v) => { build.env(k, v); }
            None => { build.env_remove(k); }
        }
    }
    if isolate_lake_config {
        // Structurally isolate Leap's internal LakeOptions resolver from stock Lake's `.lake/config`: every internal
        // resolver invocation uses Leap's own `LEAN_GITHASH` and redirects `<ws>/.lake/config` into
        // `<ws>/.lake/leap/config`. User programs (`lean --run`, `launch.rs`) pass `isolate_lake_config = false`.
        // The resolver runs over the toolchain's set, which holds no partial artifact; the commands Lake's scripts and
        // targets start build past the cache's failures themselves (`rerun_past_cache_misses`).
        build
            .env("LEAN_GITHASH", resolver_githash(set))
            .env("LEAP_LAKE_CONFIG_FROM", cwd.join(".lake/config"))
            .env_remove(crate::build::partial::EVICT_VAR);
        if !env.iter().any(|(k, v)| k == "LEAP_LAKE_CONFIG_TO" && v.is_some()) {
            build.env("LEAP_LAKE_CONFIG_TO", cwd.join(".lake/leap/config"));
        }
    }
    let follow = live.then(|| Follow { path: out.join("Leap.RunMain.run"), offset: 0 });
    let stdin = if pipe_stdin { Stdio::piped() } else if live { Stdio::inherit() } else { Stdio::null() };
    let log = dir.join("build.log");
    let status = quiet_build_with_poll(build.current_dir(cwd).stdin(stdin), &log, follow, on_poll)
        .unwrap_or_else(|e| e.exit());
    if !status.success() || !out.join("status.jsonl").is_file() {
        fail_with_log(&format!("the build ended with {status}"), &log);
    }
    let row: serde_json::Value = serde_json::from_str(std::fs::read_to_string(out.join("status.jsonl")).expect("the run's status").trim())
        .expect("the run's status row");
    if row["status"] != "built" {
        fail_with_log(
            &format!("{module}: {}", row["reason"].as_str().unwrap_or("the program's module did not load")),
            &dir.join("build.log"),
        );
    }
    let (code, output) = program_exit(&out, "Leap.RunMain", &dir.join("build.log"));
    let observed = std::fs::read(out.join("Leap.RunMain.observed")).ok()
        .map(|o| serde_json::from_slice(&o).expect("the program's observations"));
    drop(temp);
    (code, observed, output)
}

/// The shared library of a library's link inputs, `objects` (its `moreLinkObjs` and its package's `extern_lib`s) and
/// `libraries` (its `moreLinkLibs`), linked by the system's C compiler as Lake links a library's shared library: kept
/// in the user cache by their contents.
/// Lean v4.35.0's C headers (`include/lean`), which leap's runtime objects and C API follow.
const LEAN_HEADERS: [(&str, &str); 6] = [
    ("lean.h", include_str!("../lean-sysroot/include/lean/lean.h")),
    ("config.h", include_str!("../lean-sysroot/include/lean/config.h")),
    ("mimalloc.h", include_str!("../lean-sysroot/include/lean/mimalloc.h")),
    ("version.h", include_str!("../lean-sysroot/include/lean/version.h")),
    ("lean_gmp.h", include_str!("../lean-sysroot/include/lean/lean_gmp.h")),
    ("lean_libuv.h", include_str!("../lean-sysroot/include/lean/lean_libuv.h")),
];

/// Link `objects` and `libraries` into a content-addressed `.so` under `dest_dir` with coherent input verification:
/// stamps every input before reading, copies the exact hashed bytes into a private per-link staging directory so the
/// linker can only consume the bytes hashed into the `.so` key, and verifies every input's stamp and bytes still match
/// after linking before returning `(lib_path, hex_hash, inputs)`. Retries up to 4 times if an input is replaced mid-link
/// and fails closed if inputs remain unstable.
fn link_natives_coherent(
    objects: &[PathBuf],
    libraries: &[PathBuf],
    dest_dir: &Path,
    mut link_fn: impl FnMut(&[PathBuf], &[PathBuf], &Path) -> Result<(), String>,
) -> Result<(PathBuf, String, Vec<crate::build::plan::NativeInput>), String> {
    std::fs::create_dir_all(dest_dir).map_err(|e| format!("{}: {e}", dest_dir.display()))?;
    const MAX_ATTEMPTS: usize = 4;
    for _attempt in 0..MAX_ATTEMPTS {
        let mut pre_stamps = Vec::with_capacity(objects.len() + libraries.len());
        for p in objects.iter().chain(libraries) {
            let st = plan_cache::stamp(p)
                .ok_or_else(|| format!("{}: missing native link input", p.display()))?;
            pre_stamps.push((p.clone(), st));
        }
        let work = dest_dir.join(format!("link-work-{}", unique_suffix()));
        let _work_guard = TempPath::new(work.clone());
        if !objects.is_empty() {
            std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
        }

        // Domain-separated v2 key so no broken cached v1 `.so` (which linked temporary staged shared paths)
        // can ever be reused. Static objects are keyed by bytes and staged into a private work dir; shared
        // libraries are linked at their real runtime path (preserving ELF DT_NEEDED / SONAME / rpath
        // resolution) and keyed by both runtime path and bytes.
        let mut key = blake3::Hasher::new_derive_key("leap native link v2");
        let mut file_hashes = Vec::with_capacity(pre_stamps.len());
        let mut staged_objects = Vec::with_capacity(objects.len());
        let mut runtime_libraries = Vec::with_capacity(libraries.len());
        let mut changed = false;

        for (idx, (orig, pre_st)) in pre_stamps.iter().enumerate() {
            let Ok(bytes) = std::fs::read(orig) else {
                changed = true;
                break;
            };
            if plan_cache::stamp(orig) != Some(*pre_st) {
                changed = true;
                break;
            }
            let h = blake3::hash(&bytes);
            file_hashes.push(h);
            if idx < objects.len() {
                key.update(b"obj\0");
                key.update(&(bytes.len() as u64).to_le_bytes());
                key.update(&bytes);
                let slot = work.join(idx.to_string());
                std::fs::create_dir_all(&slot).map_err(|e| format!("{}: {e}", slot.display()))?;
                let fname = orig.file_name().unwrap_or_else(|| std::ffi::OsStr::new("input.o"));
                let staged = slot.join(fname);
                std::fs::write(&staged, &bytes).map_err(|e| format!("{}: {e}", staged.display()))?;
                staged_objects.push(staged);
            } else {
                let runtime_path = std::path::absolute(orig).unwrap_or_else(|_| orig.clone());
                let path_bytes = runtime_path.as_os_str().as_encoded_bytes();
                key.update(b"lib\0");
                key.update(&(path_bytes.len() as u64).to_le_bytes());
                key.update(path_bytes);
                key.update(&(bytes.len() as u64).to_le_bytes());
                key.update(&bytes);
                runtime_libraries.push(runtime_path);
            }
        }
        if changed {
            continue;
        }
        let hex = key.finalize().to_hex()[..32].to_owned();
        let lib = dest_dir.join(format!("{hex}.so"));
        let mut pending_tmp: Option<(PathBuf, TempPath)> = None;
        if !lib.is_file() {
            let tmp = dest_dir.join(format!("{hex}.so.tmp-{}", unique_suffix()));
            let tmp_guard = TempPath::new(tmp.clone());
            link_fn(&staged_objects, &runtime_libraries, &tmp)?;
            pending_tmp = Some((tmp, tmp_guard));
        }
        // Verify all inputs (both staged objects and runtime-linked shared libraries) stayed identical
        // across linking BEFORE publishing `tmp -> lib`, so a concurrent replacement never poisons the cache.
        let coherent = pre_stamps.iter().zip(&file_hashes).all(|((orig, pre_st), expected_h)| {
            plan_cache::stamp(orig) == Some(*pre_st)
                && std::fs::read(orig).is_ok_and(|cur| blake3::hash(&cur) == *expected_h)
        });
        if !coherent {
            continue;
        }
        if let Some((tmp, mut tmp_guard)) = pending_tmp {
            std::fs::rename(&tmp, &lib).map_err(|e| format!("{}: {e}", lib.display()))?;
            tmp_guard.disarm();
        }
        let inputs = pre_stamps
            .into_iter()
            .map(|(path, st)| {
                let (len, modified, dev, ino) = st.parts();
                crate::build::plan::NativeInput { path, len, modified, dev, ino }
            })
            .collect();
        return Ok((lib, hex, inputs));
    }
    Err(format!(
        "native link inputs changed concurrently across {MAX_ATTEMPTS} link attempts: {}",
        objects.iter().chain(libraries).map(|f| f.display().to_string()).collect::<Vec<_>>().join(" ")
    ))
}

fn link_natives_in(
    objects: &[PathBuf],
    libraries: &[PathBuf],
    dest_dir: &Path,
) -> Result<(PathBuf, String, Vec<crate::build::plan::NativeInput>), String> {
    link_natives_coherent(objects, libraries, dest_dir, |staged_objs, runtime_libs, tmp| {
        let mut rpaths: Vec<PathBuf> = Vec::new();
        for lib in runtime_libs {
            if let Some(parent) = lib.parent()
                && !parent.as_os_str().is_empty()
                && !rpaths.iter().any(|p| p == parent)
            {
                rpaths.push(parent.to_path_buf());
            }
        }
        let mut cmd = Command::new("cc");
        cmd.arg("-shared")
            .arg("-o")
            .arg(tmp)
            .arg("-Wl,--start-group")
            .args(staged_objs)
            .args(runtime_libs)
            .arg("-Wl,--end-group");
        // Preserve DT_RPATH (not just DT_RUNPATH) for shared library directories so both direct SONAME
        // libraries and their relative sibling shared dependencies resolve cleanly in fresh processes.
        if !rpaths.is_empty() {
            cmd.arg("-Wl,--disable-new-dtags");
            for dir in &rpaths {
                let mut arg = std::ffi::OsString::from("-Wl,-rpath,");
                arg.push(dir.as_os_str());
                cmd.arg(arg);
            }
        }
        cmd.args(cxx_runtime(staged_objs));
        let status = cmd.status().map_err(|e| format!("cc: {e}"))?;
        if !status.success() {
            return Err(format!("cc exited with {status}"));
        }
        Ok(())
    })
}

fn link_natives(
    objects: &[PathBuf],
    libraries: &[PathBuf],
) -> Result<(PathBuf, String, Vec<crate::build::plan::NativeInput>), String> {
    let dest_dir = crate::elab::lean_meta::cache_dir().join("native/libraries");
    link_natives_in(objects, libraries, &dest_dir)
}

/// The C++ runtime that the C++ among `objects` needs, as the link's arguments, from their undefined symbols: libc++'s
/// (`-lc++ -lc++abi`, which cvc5's `ffi.o` built with `-stdlib=libc++` takes) for names in its `std::__1`, libstdc++'s
/// for other C++ runtime names, none for C. Stock's shared library has its libc++ from Lean's own; ours links the
/// system's, which comes in as the library's dependency.
fn cxx_runtime(objects: &[PathBuf]) -> Vec<&'static str> {
    let out = Command::new("nm").args(["-u", "--format=just-symbols"]).args(objects).stderr(Stdio::null()).output()
        .unwrap_or_else(|e| fail(&format!("nm: {e}")));
    let symbols = String::from_utf8_lossy(&out.stdout);
    if symbols.lines().any(|s| s.contains("St3__1")) {
        vec!["-lc++", "-lc++abi"]
    } else if symbols.lines().any(|s| s.starts_with("_ZNSt") || s.starts_with("_ZNKSt") || s.starts_with("__cxa_") || s.starts_with("__gxx_personality")) {
        vec!["-lstdc++"]
    } else {
        Vec::new()
    }
}

/// Entry point when invoked under the name `lean`:
/// - `lean --version` / `-v`: version string matching `vscode-lean4`'s `leanVersionRegex`
/// - `lean --help` / `-h`: usage summary (exit 0)
/// - `lean --print-prefix` / `--print-libdir`: toolchain directory queries
/// - `lean --server [ARGS...]`: LSP coordinator
/// - `lean --worker [ARGS...]`: LSP file worker
/// - `lean --run FILE [ARG…]`: builds and runs FILE over the base set (for Lake target helpers)
/// - `lean FILE`: elaborates FILE via leap
fn run_lean_script(workspace_set: Option<&Path>, file: &str, rest: &[String]) -> i32 {
    crate::elab::lean_meta::prepare_script_cache().unwrap_or_else(|e| fail(&e));
    // With a read-only home cache, a workspace's set is what the project could have written: the script runs over the
    // toolchain alone.
    let workspace_set = workspace_set.filter(|_| crate::elab::lean_meta::cache_base_dir().is_none());
    let source = std::fs::read_to_string(file).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
    let module = Path::new(file).file_stem().and_then(|s| s.to_str()).unwrap_or_else(|| fail(&format!("{file}: not a Lean file"))).to_string();
    let toolchain = toolchain_set();
    use_toolchain(&toolchain);
    let base = workspace_set.unwrap_or(&toolchain);
    let set = program_set(base, "lean-run", &module, &source, &[]).unwrap_or_else(|e| e.exit());
    let leap = std::env::current_exe().expect("this executable");
    run_main_live(&set, &module, rest, &leap, &std::env::current_dir().expect("the current directory"), &[])
}

pub fn lean_main(args: &[String]) -> i32 {
    let _release = running_release();
    if let Some(pos) = args.iter().position(|a| a == "--server") {
        let mut rest = Vec::with_capacity(args.len() - 1);
        rest.extend_from_slice(&args[..pos]);
        rest.extend_from_slice(&args[pos + 1..]);
        return crate::lsp::serve(&rest, false);
    }
    if let Some(pos) = args.iter().position(|a| a == "--worker") {
        let mut rest = Vec::with_capacity(args.len() - 1);
        rest.extend_from_slice(&args[..pos]);
        rest.extend_from_slice(&args[pos + 1..]);
        return crate::lsp::worker(&rest);
    }
    // A file or script, which may read a dependency's deferred part, runs past the cache's failures; a query does not.
    let runs = matches!(args, [run, ..] if run == "--run");
    let query = args.is_empty() || args.iter().any(|a| matches!(a.as_str(), "--help" | "-h" | "--version" | "-v" | "--print-prefix" | "--print-libdir"));
    if (runs || !query) && std::env::var_os(crate::build::partial::EVICT_VAR).is_none() {
        return rerun_past_cache_misses();
    }
    if let [run, file, rest @ ..] = args
        && run == "--run"
    {
        return run_lean_script(None, file, rest);
    }
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        print_lean_shim_help();
        return 0;
    }
    if args.iter().any(|a| a == "--version" || a == "-v") {
        println!("Lean (version {LEAN_VERSION_TAG}, {}, commit {LEAP_COMMIT}, leap)", lean_rt::TARGET_TRIPLE);
        return 0;
    }
    if args.iter().any(|a| a == "--print-prefix") {
        let prefix = exe_root().unwrap_or_else(|| std::env::current_dir().expect("cwd"));
        println!("{}", prefix.display());
        return 0;
    }
    if args.iter().any(|a| a == "--print-libdir") {
        let prefix = exe_root().unwrap_or_else(|| std::env::current_dir().expect("cwd"));
        println!("{}", prefix.join("lib/lean").display());
        return 0;
    }
    match parse_lean_shim_file_args(args) {
        Ok(Some((defines, file))) => {
            let workspace = std::env::current_dir().expect("cwd");
            let opts = CliOptions::default();
            let cfg = BuildCfg::new(LogStream::Other, &opts);
            return run_leap_lean(&workspace, false, &file, cfg, &defines, LeanInvocationMode::RawLean);
        }
        Ok(None) => {}
        Err(e) => fail_usage(&e),
    }
    fail("expected `--server`, `--version`, `--help`, `--print-prefix`, `--print-libdir`, `--run FILE [ARG…]`, or `[-D name=value]... FILE`")
}

/// The program's exit status and its output (`--run-main`'s OUT/ROOT.run-exit and OUT/ROOT.run).
fn program_exit(out: &Path, root: &str, log: &Path) -> (i32, Vec<u8>) {
    let output = std::fs::read(out.join(format!("{root}.run"))).unwrap_or_default();
    let code = std::fs::read_to_string(out.join(format!("{root}.run-exit"))).unwrap_or_default();
    let code = code.trim().parse().unwrap_or_else(|_| {
        // The runtime trapped (`trap: MESSAGE`), or the program did not run.
        let tail = std::fs::read_to_string(log)
            .ok()
            .map(|s| extract_log_tail(&s, 20))
            .unwrap_or_default();
        let reason = if code.is_empty() { "the program did not run" } else { code.trim() };
        if tail.is_empty() {
            eprintln!("error: {root}: {reason}");
        } else {
            eprintln!("error: {root}: {reason}\n{tail}");
        }
        1
    });
    if code >= 128 && output.is_empty() {
        if let Ok(text) = std::fs::read_to_string(log) {
            let tail = extract_log_tail(&text, 20);
            if !tail.is_empty() {
                eprintln!("error: {root}: terminated by signal {} (exit {code})\n{tail}", code - 128);
            }
        }
    }
    (code, output)
}

/// Resolved workspace and dependency-set inputs for one open LSP document.
pub(crate) struct LspWorkspaceSetup {
    pub toolchain_dir: PathBuf,
    pub set_dir: PathBuf,
    pub file_path: PathBuf,
    pub module_name: String,
    pub module_settings: Option<String>,
    pub natives: Vec<(String, String)>,
    pub precompiled: Vec<String>,
    pub src_search_path: String,
    /// Canonical `file://` URIs of workspace `.lean` files transitively imported by this document.
    pub import_closure: Vec<String>,
    /// Workspace modules from the Lake `Plan` (for module hierarchy of unopened workspace files).
    pub workspace_modules: Vec<crate::lsp::refs::WorkspaceModuleInfo>,
    pub startup_error: Option<String>,
}

fn default_lean_src_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    let mut push_lean_src = |root: &Path| {
        let lean_src = root.join("src/lean");
        let lake_src = lean_src.join("lake");
        if lake_src.is_dir() && !dirs.contains(&lake_src) {
            dirs.push(lake_src);
        }
        if lean_src.is_dir() && !dirs.contains(&lean_src) {
            dirs.push(lean_src);
        }
    };
    if let Some(root) = exe_root() {
        push_lean_src(&root);
    }
    if let Ok(prefix) = try_toolchain_prefix() {
        push_lean_src(&prefix);
    }
    if let Ok(existing) = std::env::var("LEAN_SRC_PATH") {
        for p in std::env::split_paths(&existing) {
            if !p.as_os_str().is_empty() && !dirs.contains(&p) {
                dirs.push(p);
            }
        }
    }
    dirs
}

fn plan_src_search_path(plan: Option<&Plan>) -> String {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut seen: rustc_hash::FxHashSet<PathBuf> = Default::default();
    if let Some(plan) = plan {
        for m in &plan.modules {
            let depth = m.name.split('.').count();
            let mut root = m.file.as_path();
            let mut ok = true;
            for _ in 0..depth {
                match root.parent() {
                    Some(p) => root = p,
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && !root.as_os_str().is_empty() {
                let pb = root.to_path_buf();
                if seen.insert(pb.clone()) {
                    dirs.push(pb);
                }
            }
        }
        // By path, whatever the order of the plan's modules: every file over the same packages has the same path (its
        // language server's template is keyed by it), and a module's source is under one of them only.
        dirs.sort();
    }
    for d in default_lean_src_dirs() {
        if seen.insert(d.clone()) {
            dirs.push(d);
        }
    }
    std::env::join_paths(dirs)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
}

fn try_toolchain_prefix() -> Result<PathBuf, String> {
    let name = toolchain_name();
    if let Some(root) = exe_root() {
        let bundled = root.join("elan/toolchains").join(&name);
        if bundled.is_dir() {
            return Ok(bundled);
        }
    }
    let elan = std::env::var_os("ELAN_HOME")
        .map_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"), PathBuf::from);
    let prefix = elan.join("toolchains").join(&name);
    if prefix.is_dir() {
        return Ok(prefix);
    }
    Err(format!("toolchain {TOOLCHAIN} is not installed at {}", prefix.display()))
}

pub(crate) fn try_toolchain_set() -> Result<PathBuf, String> {
    if let Some(env_set) = std::env::var_os("LEAP_TOOLCHAIN").map(PathBuf::from)
        && env_set.join("modules.txt").is_file()
    {
        let set = std::fs::canonicalize(&env_set).map_err(|e| format!("{}: {e}", env_set.display()))?;
        crate::build::deps::toolchain_programs(&set)?;
        return Ok(set);
    }
    if let Some(root) = exe_root() {
        let bundled = root.join("toolchain");
        if bundled.join("modules.txt").is_file() {
            let set = std::fs::canonicalize(&bundled).map_err(|e| format!("{}: {e}", bundled.display()))?;
            crate::build::deps::toolchain_programs(&set)?;
            return Ok(set);
        }
    }
    let base = crate::elab::lean_meta::cache_dir().join("toolchains").join(toolchain_name());
    if !base.join("modules.txt").is_file() {
        return Err(format!("no base dependency set for {TOOLCHAIN} at {}", base.display()));
    }
    let set = std::fs::canonicalize(&base).map_err(|e| format!("{}: {e}", base.display()))?;
    crate::build::deps::toolchain_programs(&set)?;
    Ok(set)
}

fn find_lake_workspace(start: &Path) -> Option<PathBuf> {
    let mut cur = if start.is_dir() { start.to_path_buf() } else { start.parent()?.to_path_buf() };
    loop {
        if cur.join("lakefile.lean").is_file() || cur.join("lakefile.toml").is_file() {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

fn valid_set_modules(dir: &Path) -> Option<rustc_hash::FxHashSet<String>> {
    let _reader = crate::build::deps::acquire_reader_lease(dir);
    let _update = crate::build::deps::lock_update(dir, false);
    let format = std::fs::read_to_string(dir.join("format")).ok()?;
    if format.trim() != crate::artifact::hex(&crate::artifact::toolchain()) {
        return None;
    }
    let manifest = std::fs::read_to_string(dir.join("modules.txt")).ok()?;
    Some(
        manifest
            .lines()
            .filter_map(|l| l.split_once(' ').map(|(m, _)| m.to_owned()))
            .collect(),
    )
}

fn standalone_module_name(file_path: &Path) -> String {
    match file_path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_'))
    {
        Some(s) if matches!(s, "Init" | "Std" | "Lean" | "Lake") => format!("_standalone_{s}"),
        Some(s) => s.to_owned(),
        None => "_untitled".to_owned(),
    }
}

fn try_workspace_plan_with_progress(
    ws: &Workspace,
    targets: &[String],
    on_progress: &mut dyn FnMut(&str),
) -> Result<Plan, String> {
    let leap = std::env::current_exe().map_err(|e| e.to_string())?;
    let resolver_path = ws.resolver_path();
    let githash = resolver_githash(&resolver_path);
    let given = resolver_given(&resolver_path, &ws.base);
    let entry = ws
        .state
        .join("plans")
        .join(plan_cache::key(&resolver_path, &leap, &ws.dir, &ws.prefix, targets));
    if let Some(plan) = plan_cache::lookup(&entry, &given) {
        crate::build::lsp_env::lsp_phase("plan: cache hit");
        return Ok(plan);
    }
    crate::build::lsp_env::lsp_phase("plan: cache miss");
    let tc_key = crate::artifact::hex(&load_manifest(&ws.base).key());
    let frontend = load_frontend_options(&resolver_path);
    if let crate::build::toml_workspace::NativeTomlResult::Resolved {
        catalog,
        observed: catalog_obs,
        snapshot: catalog_snap_opt,
        mutated,
    } = crate::build::toml_workspace::resolve_workspace(&ws.dir, &ws.prefix, &githash, &tc_key, frontend.as_ref(), &given)
    {
        let catalog_snap = if !mutated && plan_cache::can_cache(&catalog_obs) {
            catalog_snap_opt
        } else {
            None
        };
        if let crate::build::plan::CatalogResolve::Resolved {
            plan,
            plan_bytes,
            mut scanned,
            listed_dirs,
            checked_paths,
            real_paths,
        } = crate::build::plan::resolve_targets_from_catalog(&catalog, targets, &ws.kept(), &ws.dir)
        {
            crate::build::lsp_env::lsp_phase("plan: native toml");
            if let Some(cat_snap) = catalog_snap {
                let mut obs = catalog_obs.clone();
                let kept = ws.kept();
                let kept_abs = std::path::absolute(&kept).unwrap_or(kept);
                obs.read.insert(kept_abs.clone());
                obs.stat.insert(kept_abs);
                for file in &scanned.files {
                    obs.read.insert(file.clone());
                    obs.real.insert(file.clone());
                }
                for dir in listed_dirs {
                    obs.listed.insert(dir);
                }
                for path in checked_paths {
                    obs.stat.insert(path.clone());
                    obs.lstat.insert(path);
                }
                for path in real_paths {
                    obs.real.insert(path);
                }
                let source_set: std::collections::HashSet<&Path> = plan
                    .modules
                    .iter()
                    .map(|m| m.file.as_path())
                    .chain(scanned.files.iter().map(PathBuf::as_path))
                    .collect();
                if plan_cache::can_cache(&obs)
                    && let Some(snap) = plan_cache::snapshot_captured(
                        &obs,
                        &source_set,
                        Some(scanned.taken),
                        &mut scanned.captured,
                        Some((&catalog_obs, &cat_snap)),
                        &given,
                    )
                {
                    let ctx = plan_cache::context_key(&resolver_path, &leap, &ws.dir, &ws.prefix);
                    let _ = std::fs::create_dir_all(entry.parent().expect("plans dir"));
                    plan_cache::store_snapshot_in_context(&entry, Some(&ctx), &plan_bytes, &obs, &snap);
                }
            }
            return Ok(plan);
        }
    }
    if !program_set_cached(&ws.base, "resolver", "LakeOptions", LAKE_OPTIONS) {
        on_progress("Preparing workspace resolver (one-time)...");
    }
    let resolver = resolver(&ws.base);
    crate::build::lsp_env::lsp_phase("plan: resolver program set");
    on_progress("Resolving workspace...");
    let _ = std::fs::create_dir_all(&ws.state);
    let meta_dir = TempDir::new("leap-lsp-meta");
    let meta_out = meta_dir.path().join("meta.json");
    let mut args = vec![
        String::from("meta"),
        meta_out.display().to_string(),
        ws.prefix.display().to_string(),
        ws.kept().display().to_string(),
        String::new(),
        String::new(),
    ];
    args.extend(targets.iter().cloned());
    let run_given = resolver_given(&resolver, &ws.base);
    let (code, mut observed, output) = run_resolver(
        &resolver,
        &args,
        &leap,
        &ws.dir,
        &run_given,
    );
    if !output.is_empty() && is_verbose() {
        let _ = std::io::Write::write_all(&mut std::io::stderr(), &output);
    }
    if code != 0 {
        return Err(format!(
            "Lake workspace resolution failed in {}: {}",
            ws.dir.display(),
            format_resolver_output(&output).trim()
        ));
    }
    let meta_bytes = std::fs::read(&meta_out).map_err(|e| format!("{}: {e}", meta_out.display()))?;
    let mut meta: crate::build::plan::WorkspaceMeta = serde_json::from_slice(&meta_bytes)
        .map_err(|e| format!("{}: {e}", meta_out.display()))?;
    let pkg_configs = std::mem::take(&mut meta.pkg_configs);
    let (plan, mut scanned) = crate::build::plan::resolve_from_meta(meta, &ws.kept(), &ws.dir)?;
    let json = serde_json::to_vec(&plan).expect("serialize build plan");
    if let Some(ref mut obs) = observed {
        let meta_tmp = PathBuf::from(format!("{}.tmp", meta_out.display()));
        let fe_cache = frontend_options_cache_path(&resolver);
        Workspace::strip_observed_paths(obs, &[meta_out.as_path(), meta_tmp.as_path()]);
        Workspace::strip_observed_tmp_siblings(obs, &fe_cache);
        Workspace::strip_observed_prefix(obs, &ws.lake_config_dir());
        obs.env.remove("LEAP_FRONTEND_OPTIONS_OUT");
        obs.captured.env.remove("LEAP_FRONTEND_OPTIONS_OUT");
        let kept = ws.kept();
        let kept_abs = std::path::absolute(&kept).unwrap_or(kept);
        let mut cfg_obs = obs.clone();
        Workspace::strip_observed_paths(&mut cfg_obs, &[ws.kept().as_path(), kept_abs.as_path()]);
        let cfg_snap = if plan_cache::can_cache(&cfg_obs) {
            plan_cache::snapshot_from_observed(&cfg_obs, &given)
        } else {
            None
        };
        obs.read.insert(kept_abs.clone());
        obs.stat.insert(kept_abs);
        for file in &scanned.files {
            obs.read.insert(file.clone());
            obs.real.insert(file.clone());
        }
        let source_set: std::collections::HashSet<&Path> = plan
            .modules
            .iter()
            .map(|m| m.file.as_path())
            .chain(scanned.files.iter().map(PathBuf::as_path))
            .collect();
        if let Some(cs) = cfg_snap {
            if !pkg_configs.is_empty() && output.is_empty() && !ws.lake_config_dir().join("has-messages").exists() {
                crate::build::toml_workspace::store_lean_pkg_configs(&tc_key, &pkg_configs, &cfg_obs);
            }
            if let Some(snap) = plan_cache::snapshot_captured(
                obs,
                &source_set,
                Some(scanned.taken),
                &mut scanned.captured,
                Some((&cfg_obs, &cs)),
                &given,
            ) {
                obs.clear_captured();
                let ctx = plan_cache::context_key(&resolver, &leap, &ws.dir, &ws.prefix);
                let _ = std::fs::create_dir_all(entry.parent().expect("plans dir"));
                plan_cache::store_snapshot_in_context(&entry, Some(&ctx), &json, obs, &snap);
            }
        }
    }
    Ok(plan)
}

/// Run a child `leap build --no-ansi` for LSP dependencies, streaming stdout/stderr lines to
/// `on_progress` as they arrive and killing the child process group if `is_cancelled()` fires.
fn run_lsp_dep_build(
    cmd: &mut Command,
    on_progress: &mut dyn FnMut(&str),
    is_cancelled: &dyn Fn() -> bool,
) -> Result<(), String> {
    use std::io::{BufRead, BufReader};
    use std::sync::mpsc;

    prepare_managed_child(cmd);
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("Failed to invoke dependency build: {e}"))?;
    let pgid = child.id() as i32;
    let stdout = child.stdout.take();
    let stderr = child.stderr.take();
    let (tx, rx) = mpsc::channel::<(bool, String)>();

    let spawn_reader = |stream: Option<Box<dyn std::io::Read + Send>>, is_err: bool, tx: mpsc::Sender<(bool, String)>| {
        stream.map(|s| {
            std::thread::spawn(move || {
                let mut reader = BufReader::new(s);
                let mut line = String::new();
                while reader.read_line(&mut line).unwrap_or(0) > 0 {
                    if tx.send((is_err, std::mem::take(&mut line))).is_err() {
                        break;
                    }
                }
            })
        })
    };
    let h_out = spawn_reader(stdout.map(|s| Box::new(s) as Box<dyn std::io::Read + Send>), false, tx.clone());
    let h_err = spawn_reader(stderr.map(|s| Box::new(s) as Box<dyn std::io::Read + Send>), true, tx);

    let mut out_buf = String::new();
    let mut err_buf = String::new();
    let mut cancelled = false;
    loop {
        if is_cancelled() {
            cancelled = true;
            #[cfg(unix)]
            if pgid > 0 {
                let _ = leap_sys::process::kill(pgid, true);
            }
            let _ = child.kill();
            break;
        }
        match rx.recv_timeout(std::time::Duration::from_millis(25)) {
            Ok((is_err, line)) => {
                if is_err {
                    err_buf.push_str(&line);
                } else {
                    out_buf.push_str(&line);
                }
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    on_progress(trimmed);
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {}
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    let status = child.wait().map_err(|e| format!("Failed to wait for dependency build: {e}"))?;
    if let Some(h) = h_out { let _ = h.join(); }
    if let Some(h) = h_err { let _ = h.join(); }
    if cancelled {
        return Ok(());
    }
    if !status.success() {
        if is_verbose() {
            let _ = std::io::Write::write_all(&mut std::io::stderr(), out_buf.as_bytes());
            let _ = std::io::Write::write_all(&mut std::io::stderr(), err_buf.as_bytes());
        }
        if status.code() == Some(crate::build::partial::EXIT)
            && let Some(message) = crate::build::partial::failure_in(&err_buf)
        {
            return Err(message.strip_prefix("error: ").unwrap_or(message).to_owned());
        }
        let detail = if !err_buf.trim().is_empty() {
            err_buf.trim().to_owned()
        } else if !out_buf.trim().is_empty() {
            out_buf.trim().to_owned()
        } else {
            format!("dependency build exited with {status}")
        };
        return Err(format!("Failed to build dependencies:\n{detail}"));
    }
    Ok(())
}

/// Return `true` when `.lake/leap/set` already holds up-to-date artifacts for every module in
/// `visited` (the transitive workspace import closure of an open LSP file) matching the current
/// dependency set and `UserCache` entries for their sources, settings, and imports.
fn ws_imports_up_to_date(
    ws: &Workspace,
    plan: &Plan,
    visited: &rustc_hash::FxHashSet<String>,
    verified_natives: &rustc_hash::FxHashSet<(String, String)>,
    native_keys: &std::collections::HashMap<String, String>,
    require_natives: bool,
) -> bool {
    let log_reason = |reason: &str| {
        if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
            eprintln!("lsp setup: ws_imports_up_to_date=false ({reason})");
        }
    };
    if require_natives
        && !plan.natives.iter().all(|n| {
            !n.modules.iter().any(|m| visited.contains(m))
                || verified_natives.contains(&(n.package.clone(), n.library.clone()))
        })
    {
        log_reason("unverified_natives");
        return false;
    }
    let ws_set_dir = ws.set();
    let _reader_lease = crate::build::deps::acquire_reader_lease(&ws_set_dir);
    let (format, manifest, preferred_stand_ins) = {
        let _update_guard = crate::build::deps::lock_update(&ws_set_dir, false);
        let Ok(format) = std::fs::read_to_string(ws_set_dir.join("format")) else {
            log_reason("missing_format");
            return false;
        };
        let Ok(manifest) = std::fs::read_to_string(ws_set_dir.join("modules.txt")) else {
            log_reason("missing_modules_txt");
            return false;
        };
        let preferred_stand_ins =
            crate::build::deps::DependencySet::stand_in_hashes_locked(&ws_set_dir, &format, &manifest);
        (format, manifest, preferred_stand_ins)
    };
    if format.trim() != crate::artifact::hex(&crate::artifact::toolchain()) {
        log_reason("format_mismatch");
        return false;
    }
    let mut ws_entries: Vec<(&str, crate::artifact::Hash)> = Vec::new();
    for line in manifest.lines() {
        let Some((module, hex)) = line.split_once(' ') else {
            log_reason("malformed_modules_txt");
            return false;
        };
        let Ok(hash) = crate::artifact::of_hex(hex) else {
            log_reason("bad_hash_modules_txt");
            return false;
        };
        ws_entries.push((module, hash));
    }
    let base_dir = if plan.dependencies().is_empty() {
        ws.base.clone()
    } else {
        match ws.dependency_set(plan, native_keys, false, false) {
            Some(packed) => packed.dir,
            None => {
                log_reason("no_dependency_set");
                return false;
            }
        }
    };
    let base_set = load_set(&base_dir);
    let n = base_set.modules.len();
    if ws_entries.len() < n
        || ws_entries[..n]
            .iter()
            .zip(&base_set.modules)
            .any(|((name, hash), b)| *name != b.header.module || *hash != b.hash)
    {
        log_reason("base_set_mismatch");
        return false;
    }
    let ws_hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> =
        ws_entries.into_iter().collect();
    let store = ws_set_dir.join("artifacts");
    for m in visited {
        let Some(hash) = ws_hashes.get(m.as_str()) else {
            log_reason("missing_visited_module");
            return false;
        };
        if !crate::artifact::path(&store, hash).is_file() {
            log_reason("missing_artifact_file");
            return false;
        }
    }
    let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
    let needed_own: Vec<&crate::build::plan::Module> = plan
        .modules
        .iter()
        .filter(|m| visited.contains(&m.name) && !base_names.contains(m.name.as_str()))
        .collect();
    let mut unverified_stand_in_names: rustc_hash::FxHashSet<&str> = Default::default();
    for bm in &base_set.modules {
        if visited.contains(&bm.header.module)
            && bm.header.origin == crate::artifact::Origin::StandIn
            && native_keys.get(&bm.header.module).is_some_and(|k| k.starts_with("u:"))
        {
            unverified_stand_in_names.insert(bm.header.module.as_str());
        }
    }
    if !needed_own.is_empty() {
        let cache = crate::build::user_cache::UserCache::open();
        let needed_names: rustc_hash::FxHashSet<&str> = needed_own.iter().map(|m| m.name.as_str()).collect();
        let settings = plan.settings_for(&needed_names);
        let Some(hits) = cached_artifacts(&cache, &base_set, &needed_own, &settings, native_keys, &ws.dir, false, false, &preferred_stand_ins) else {
            log_reason("user_cache_miss");
            return false;
        };
        if !hits.iter().all(|(name, entry)| ws_hashes.get(name.as_str()) == Some(&entry.artifact)) {
            log_reason("ws_hash_mismatch");
            return false;
        }
        for (name, entry) in &hits {
            if native_keys.get(name).is_some_and(|k| k.starts_with("u:"))
                && crate::build::user_cache::stand_in(&cache, entry)
            {
                if let Some(m) = needed_own.iter().find(|m| m.name == *name) {
                    unverified_stand_in_names.insert(m.name.as_str());
                }
            }
        }
    }
    if !unverified_stand_in_names.is_empty() {
        // An unverified-native module served from a stock `.olean` stand-in (e.g. a Lean module that
        // materialized constants via native code at elaboration time) is only current while stock Lake
        // still reports its `.olean` as up to date under `noBuild := true`.
        let to_check: Vec<&crate::build::plan::Module> = plan
            .modules
            .iter()
            .filter(|m| unverified_stand_in_names.contains(m.name.as_str()))
            .collect();
        let Some(fresh_stock) = ws.check_stock_oleans_cached(&to_check) else {
            return false;
        };
        if !to_check.iter().all(|m| fresh_stock.contains_key(&m.name)) {
            return false;
        }
    }
    true
}

fn has_any_cached_artifact(
    cache: &crate::build::user_cache::UserCache,
    base: crate::build::deps::SetView<'_>,
    modules: &[&crate::build::plan::Module],
    settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    native_keys: &std::collections::HashMap<String, String>,
    workspace: &Path,
) -> bool {
    let key = base.toolchain_key();
    let mut hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> = base.hashes_map();
    for m in modules {
        let Ok(source) = std::fs::read(&m.file) else { continue };
        let Some(imports) = m.imports.iter().map(|i| hashes.get(i.module.as_str()).copied()).collect::<Option<Vec<_>>>() else {
            continue;
        };
        let module_key = crate::build::user_cache::UserCache::key(
            &crate::build::user_cache::UserCache::module_key_with_natives(
                &key,
                &m.name,
                &source,
                settings[&m.name].get(),
                native_keys.get(&m.name).map(String::as_str),
            ),
            &imports,
        );
        if let Some(entry) = cache.lookup_in(&module_key, &m.file, workspace, false) {
            hashes.insert(&m.name, entry.artifact);
            return true;
        }
    }
    false
}

fn ws_has_any_cached_import(
    ws: &Workspace,
    plan: &Plan,
    visited: &rustc_hash::FxHashSet<String>,
    native_keys: &std::collections::HashMap<String, String>,
) -> bool {
    let base_dir = if plan.dependencies().is_empty() {
        ws.base.clone()
    } else if let Some(packed) = ws.dependency_set(plan, native_keys, false, false) {
        packed.dir
    } else {
        let base_set = load_manifest(&ws.base);
        let deps: Vec<&crate::build::plan::Module> = plan.modules.iter().filter(|m| m.package != plan.root).collect();
        let cache = crate::build::user_cache::UserCache::open();
        return has_any_cached_artifact(&cache, crate::build::deps::SetView::Manifest(&base_set), &deps, &plan.settings(), native_keys, &ws.dir);
    };
    let base_set = load_manifest(&base_dir);
    let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
    let needed_own: Vec<&crate::build::plan::Module> = plan
        .modules
        .iter()
        .filter(|m| visited.contains(&m.name) && !base_names.contains(m.name.as_str()))
        .collect();
    if needed_own.is_empty() {
        return true;
    }
    let cache = crate::build::user_cache::UserCache::open();
    has_any_cached_artifact(&cache, crate::build::deps::SetView::Manifest(&base_set), &needed_own, &plan.settings(), native_keys, &ws.dir)
}

/// Check existing cached plans in `plans_dir` for `file_in_ws` without spawning the Lake resolver.
/// Returns `(matched_plan, cached_default_plan)` so an external/unowned file can reuse an already-validated
/// whole-workspace plan as fallback.
#[allow(clippy::too_many_arguments)]
fn try_cached_lsp_plan_in(
    plans_dir: &Path,
    resolver: &Path,
    leap: &Path,
    ws_dir: &Path,
    ws_prefix: &Path,
    file_in_ws: &Path,
    file_spec: &str,
    given: &[(&str, String)],
) -> (Option<Plan>, Option<Plan>) {
    let file_key = plan_cache::key(resolver, leap, ws_dir, ws_prefix, std::slice::from_ref(&file_spec.to_owned()));
    if let Some(plan) = plan_cache::lookup(&plans_dir.join(&file_key), given)
        && plan.modules.iter().any(|m| m.file == file_in_ws)
    {
        crate::build::lsp_env::lsp_phase("plan: cache hit (file)");
        return (Some(plan), None);
    }
    let default_key = plan_cache::key(resolver, leap, ws_dir, ws_prefix, &[]);
    let mut cached_default = None;
    if let Some(plan) = plan_cache::lookup(&plans_dir.join(&default_key), given) {
        if plan.modules.iter().any(|m| m.file == file_in_ws && m.by_src_owner) {
            crate::build::lsp_env::lsp_phase("plan: cache hit (default)");
            return (Some(plan), None);
        }
        cached_default = Some(plan);
    }
    let ctx = plan_cache::context_key(resolver, leap, ws_dir, ws_prefix);
    if let Some(plan) = plan_cache::lookup_for_file(
        plans_dir,
        &ctx,
        file_in_ws,
        given,
        &[file_key.as_str(), default_key.as_str()],
    ) {
        crate::build::lsp_env::lsp_phase("plan: cache hit (cross-target)");
        return (Some(plan), None);
    }
    (None, cached_default)
}

fn try_cached_lsp_plan(ws: &Workspace, file_in_ws: &Path, file_spec: &str) -> (Option<Plan>, Option<Plan>) {
    if !program_set_cached(&ws.base, "resolver", "LakeOptions", LAKE_OPTIONS) {
        return (None, None);
    }
    let Ok(leap) = std::env::current_exe() else {
        return (None, None);
    };
    let resolver = resolver(&ws.base);
    let given = resolver_given(&resolver, &ws.base);
    let plans_dir = ws.state.join("plans");
    try_cached_lsp_plan_in(&plans_dir, &resolver, &leap, &ws.dir, &ws.prefix, file_in_ws, file_spec, &given)
}

/// Resolve dependency set, module name, Lake module settings, and natives for an open LSP document,
/// streaming setup/build progress lines to `on_progress`.
/// Never exits the process; returns any fatal setup error inside `LspWorkspaceSetup::startup_error`.
pub(crate) fn resolve_lsp_document_with_progress(
    uri: &str,
    text: &str,
    workspace_dir: &Path,
    lake_mode: bool,
    build_mode: crate::lsp::protocol::DependencyBuildMode,
    on_progress: &mut dyn FnMut(&str),
    is_cancelled: &dyn Fn() -> bool,
) -> LspWorkspaceSetup {
    let file_path = crate::lsp::protocol::uri_to_path(uri)
        .unwrap_or_else(|| workspace_dir.join("_untitled.lean"));
    let base_toolchain = match try_toolchain_set() {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                toolchain_dir: PathBuf::new(),
                set_dir: PathBuf::new(),
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };

    let ws_root = find_lake_workspace(&file_path)
        .or_else(|| if lake_mode { find_lake_workspace(workspace_dir) } else { None });
    let Some(ws_dir) = ws_root else {
        return LspWorkspaceSetup {
            toolchain_dir: base_toolchain.clone(),
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            src_search_path: plan_src_search_path(None),
            import_closure: Vec::new(),
            workspace_modules: Vec::new(),
            startup_error: None,
        };
    };

    let ws_dir_lex = clean_lexical_path(&ws_dir);
    let ws_dir = std::fs::canonicalize(&ws_dir_lex).unwrap_or_else(|_| ws_dir_lex.clone());
    let prefix = match try_toolchain_prefix() {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                toolchain_dir: base_toolchain.clone(),
                set_dir: base_toolchain,
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };
    let state = ws_dir.join(".lake/leap");
    let ready = crate::elab::lean_meta::in_run(&ws_dir)
        .and_then(|()| std::fs::create_dir_all(&state).map_err(|e| format!("{}: {e}", state.display())));
    if let Err(e) = ready {
        return LspWorkspaceSetup {
            toolchain_dir: base_toolchain.clone(),
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            src_search_path: plan_src_search_path(None),
            import_closure: Vec::new(),
            workspace_modules: Vec::new(),
            startup_error: Some(e),
        };
    }
    let ws = Workspace {
        dir: ws_dir.clone(), prefix, base: base_toolchain.clone(), state, cached_plan: std::cell::Cell::new(false), plan_entry: Default::default(), inline_natives: Default::default(), inline_stock: Default::default(), plan_store: Default::default(), pack_prewarm: Default::default(), _query_scope: plan_cache::QueryScope::enter(),
    };

    let file_lex = clean_lexical_path(&file_path);
    let rel_path = file_lex
        .strip_prefix(&ws_dir_lex)
        .or_else(|_| file_lex.strip_prefix(&ws.dir))
        .ok();
    let rel_mod = rel_path.map(module_of).filter(|m| !m.is_empty());
    // Rebase under the resolved workspace root while preserving individual file/subdirectory symlinks so
    // lexical lookup matches `Plan::modules[i].file` before falling back to canonical matching.
    let file_in_ws = rel_path
        .map(|r| ws.dir.join(r))
        .unwrap_or_else(|| file_lex.clone());
    crate::build::lsp_env::lsp_phase("setup: toolchain and workspace");
    // Reuse any valid cached plan containing `file_in_ws` first (exact `[file_spec]`, whole-workspace `&[]`, or
    // cross-target `leap build TARGET`) before spawning the Lake resolver. On a cold miss, pass `file_spec` directly
    // rather than `rel_mod` (which includes `srcDir` prefixes and fails as an unknown target).
    let file_canon = file_path.canonicalize().unwrap_or_else(|_| file_path.clone());
    let file_spec = file_in_ws.display().to_string();
    let (cached_match, cached_default) = try_cached_lsp_plan(&ws, &file_in_ws, &file_spec);
    let plan = if let Some(p) = cached_match {
        Ok(p)
    } else if file_in_ws.starts_with(&ws.dir) && file_in_ws.is_file() {
        match try_workspace_plan_with_progress(&ws, std::slice::from_ref(&file_spec), on_progress) {
            Ok(p) if p.modules.iter().any(|m| m.file == file_in_ws) => Ok(p),
            _ => cached_default.map(Ok).unwrap_or_else(|| try_workspace_plan_with_progress(&ws, &[], on_progress)),
        }
    } else {
        cached_default.map(Ok).unwrap_or_else(|| try_workspace_plan_with_progress(&ws, &[], on_progress))
    };
    let plan = match plan {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                toolchain_dir: base_toolchain.clone(),
                set_dir: base_toolchain,
                module_name: rel_mod.unwrap_or_else(|| standalone_module_name(&file_path)),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };

    crate::build::lsp_env::lsp_phase("setup: workspace plan");
    let plan_mod = plan
        .modules
        .iter()
        .find(|m| m.file == file_in_ws)
        .or_else(|| {
            (!file_in_ws.starts_with(&ws.dir))
                .then(|| {
                    plan.modules
                        .iter()
                        .find(|m| m.file.canonicalize().unwrap_or_else(|_| m.file.clone()) == file_canon)
                })
                .flatten()
        });
    let module_name = plan_mod
        .map(|m| m.name.clone())
        .or(rel_mod)
        .unwrap_or_else(|| standalone_module_name(&file_path));
    let module_settings = if plan_mod.is_some() {
        plan.server_settings(&module_name)
    } else {
        plan.external_server_settings()
    }
    .map(|raw| raw.get().to_owned());
    let precompiled: Vec<String> = plan
        .modules
        .iter()
        .filter(|m| m.precompile)
        .map(|m| m.name.clone())
        .collect();

    // Parse buffer imports to determine which workspace imports must be present in the set.
    let base_modules = valid_set_modules(&base_toolchain).unwrap_or_default();
    let plan_by_name: rustc_hash::FxHashMap<&str, &crate::build::plan::Module> =
        plan.modules.iter().map(|m| (m.name.as_str(), m)).collect();
    let needed_ws_imports: Vec<String> = match crate::build::plan::parse_imports(text) {
        Ok((_, imports)) => imports
            .into_iter()
            .map(|i| i.module)
            .filter(|m| !base_modules.contains(m) && plan_by_name.contains_key(m.as_str()))
            .collect(),
        Err(_) => Vec::new(),
    };

    // Compute transitive workspace import closure as canonical `file://` URIs for stale-dependency tracking.
    let mut import_closure = Vec::new();
    let mut visited: rustc_hash::FxHashSet<String> = Default::default();
    let mut queue: std::collections::VecDeque<String> = needed_ws_imports.iter().cloned().collect();
    while let Some(mod_name) = queue.pop_front() {
        if !visited.insert(mod_name.clone()) {
            continue;
        }
        if let Some(pm) = plan_by_name.get(mod_name.as_str()) {
            let dep_canon = pm.file.canonicalize().unwrap_or_else(|_| pm.file.clone());
            import_closure.push(crate::lsp::protocol::path_to_uri(&dep_canon));
            for imp in &pm.imports {
                if !base_modules.contains(&imp.module) && plan_by_name.contains_key(imp.module.as_str()) {
                    queue.push_back(imp.module.clone());
                }
            }
        }
    }

    crate::build::lsp_env::lsp_phase("setup: import closure");
    let ws_set = ws.set();
    let mut dep_build_error: Option<String> = None;
    let never = matches!(build_mode, crate::lsp::protocol::DependencyBuildMode::Never);
    let (mut native_rows, mut verified_natives) = ws.available_natives(&plan);
    let mut native_keys = plan.native_fingerprints(&native_rows, &verified_natives);
    crate::build::lsp_env::lsp_phase("setup: available_natives");
    let mut ran_dep_build = false;
    let set_dir = if needed_ws_imports.is_empty() {
        base_toolchain
    } else {
        let up_to_date = ws_imports_up_to_date(&ws, &plan, &visited, &verified_natives, &native_keys, !never);
        crate::build::lsp_env::lsp_phase("setup: ws_imports_up_to_date");
        if !up_to_date {
            let run_olean_only = never
                && (ws.has_lake_build() || ws_has_any_cached_import(&ws, &plan, &visited, &native_keys));
            if !never || run_olean_only {
                on_progress(if run_olean_only {
                    "Loading prebuilt dependencies..."
                } else {
                    "Building dependencies..."
                });
                // Build (or, under `never`, only convert/restore existing stock `.olean`s and cached
                // artifacts for) ONLY the imported modules (never the open file itself) via a child
                // `leap` build so any failure cannot abort the worker process and progress streams live.
                let mut cmd = Command::new(std::env::current_exe().expect("current exe"));
                own_build(&mut cmd);
                cmd.arg("-d")
                    .arg(&ws.dir)
                    .arg("build")
                    .arg("--no-ansi");
                if run_olean_only {
                    cmd.arg("--olean-only");
                }
                // The build is a command of its own, which builds past the cache's failures (`rerun_past_cache_misses`).
                cmd.args(&needed_ws_imports)
                    .env_remove(crate::build::partial::EVICT_VAR)
                    .env("LEAP_TOOLCHAIN", &ws.base)
                    .env("LEAP_EXACT_SET", "1")
                    .env_remove("LEAP_LEAN_PATH")
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped());
                // Use argv[0] = "leap" so `cli::main` handles `-d DIR build MODULES...`.
                #[cfg(unix)]
                {
                    use std::os::unix::process::CommandExt;
                    cmd.arg0("leap");
                }
                ran_dep_build = true;
                if let Err(err) = run_lsp_dep_build(&mut cmd, on_progress, is_cancelled) {
                    dep_build_error = Some(if run_olean_only {
                        format!(
                            "Dependencies are out of date (`dependencyBuildMode = never`); run `leap build` or enable dependency building.\n{err}"
                        )
                    } else {
                        err
                    });
                }
            } else {
                dep_build_error = Some(
                    "Dependencies are out of date or not built (`dependencyBuildMode = never`); run `leap build` or enable dependency building.".into(),
                );
            }
        }
        if ran_dep_build && !never {
            (native_rows, verified_natives) = ws.available_natives(&plan);
            native_keys = plan.native_fingerprints(&native_rows, &verified_natives);
        }
        if valid_set_modules(&ws_set).is_some() {
            ws_set
        } else if let Some(dep_set) = ws.dependency_set(&plan, &native_keys, false, false) {
            dep_set.dir
        } else {
            base_toolchain
        }
    };

    crate::build::lsp_env::lsp_phase("setup: dependency set");
    let natives: Vec<(String, String)> = native_rows
        .into_iter()
        .filter_map(|r| Some((r.modules, r.file?)))
        .flat_map(|(modules, file)| {
            let s = file.display().to_string();
            modules.into_iter().map(move |m| (m, s.clone()))
        })
        .collect();
    let skip_precompile = plan.unverified_native_modules(&verified_natives);
    let precompiled: Vec<String> = precompiled
        .into_iter()
        .filter(|m| !skip_precompile.contains(m))
        .collect();

    crate::build::lsp_env::lsp_phase("setup: natives");
    let src_search_path = plan_src_search_path(Some(&plan));
    let workspace_modules = workspace_module_infos(&plan);
    LspWorkspaceSetup {
        toolchain_dir: ws.base,
        set_dir,
        file_path,
        module_name,
        module_settings,
        natives,
        precompiled,
        src_search_path,
        import_closure,
        workspace_modules,
        startup_error: dep_build_error,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn short_write_never_publishes_a_partial_file() {
        let dir = super::TempDir::new("leap-short-write");
        let path = dir.path().join("artifact");
        for existing in [false, true] {
            if existing { std::fs::write(&path, "complete").unwrap(); }
            let error = super::publish_file(&path, |tmp| {
                std::fs::write(tmp, "partial")?;
                Err(std::io::Error::from(std::io::ErrorKind::StorageFull))
            }).unwrap_err();
            assert_eq!(error.kind(), std::io::ErrorKind::StorageFull);
            assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), usize::from(existing));
            if existing { assert_eq!(std::fs::read(&path).unwrap(), b"complete"); }
        }
    }

    /// The toolchain's startup snapshot made for a get (`toolchain_startup_snapshots`) where its temporary directory
    /// cannot be made (TMPDIR a regular file): an error its caller takes, not an exit. Run in a process of its own, whose
    /// environment it sets.
    #[test]
    fn a_toolchain_snapshot_without_its_work_directory_is_an_error() {
        const CHILD: &str = "LEAP_TEST_TOOLCHAIN_SNAPSHOT_CHILD";
        if std::env::var_os(CHILD).is_some() {
            let e = super::toolchain_startup_snapshots(std::path::Path::new("/nonexistent-toolchain"), std::path::Path::new("/nonexistent-home")).unwrap_err();
            assert!(e.contains("leap-toolchain-snap"), "{e}");
            return;
        }
        let file = std::env::temp_dir().join(format!("leap-not-a-directory-{}", std::process::id()));
        std::fs::write(&file, b"a file").unwrap();
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "cli::tests::a_toolchain_snapshot_without_its_work_directory_is_an_error", "--nocapture"])
            .env(CHILD, "1").env("TMPDIR", &file).output().unwrap();
        let _ = std::fs::remove_file(&file);
        assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).contains("1 passed"), "{}", String::from_utf8_lossy(&out.stdout));
    }

    #[test]
    fn lake_messages() {
        let messages = "8:10-8:18: error(lean.unknownIdentifier): Unknown constant `Foo.test`\n9:0: info: f 10\n  (g 10) : Nat\n\
            5:0: warning: \n'M' has been deprecated: please replace this import by\n\n\n";
        assert_eq!(super::lake_messages(messages, "A/B.lean"), [
            ("error", "error: A/B.lean:8:10: Unknown constant `Foo.test`".to_owned()),
            ("info", "info: A/B.lean:9:0: f 10\n  (g 10) : Nat".to_owned()),
            ("warning", "warning: A/B.lean:5:0: 'M' has been deprecated: please replace this import by".to_owned()),
        ]);
    }

    /// A baseline artifact's direct imports are the plan's, in order, repeats and flags included; its manifest is the set's
    /// closure, each module once with the set's artifact.
    #[test]
    fn a_baseline_artifact_is_of_the_workspace_imports_and_the_set_closure() {
        use crate::artifact::{DirectImport, Import};
        let direct = |m: &str, public| DirectImport { module: m.into(), public, all: false, meta: false };
        let planned = |m: &str, is_exported| crate::build::plan::Import { module: m.into(), import_all: false, is_exported, is_meta: false };
        assert!(super::direct_imports_are(&[direct("Init", false), direct("Base", true)], &[planned("Init", false), planned("Base", true)]));
        assert!(!super::direct_imports_are(&[direct("Base", true), direct("Init", false)], &[planned("Init", false), planned("Base", true)]));
        assert!(!super::direct_imports_are(&[direct("Base", false)], &[planned("Base", true)]));
        assert!(!super::direct_imports_are(&[direct("Base", true), direct("Base", true)], &[planned("Base", true)]));
        let index: std::collections::HashMap<&str, usize> = [("Base", 0), ("Dep.Basic", 1)].into();
        let hashes = [[1u8; 32], [2u8; 32]];
        let import = |m: &str, h: u8| Import { module: m.into(), hash: [h; 32], stand_in: false };
        let both = [0b11u64];
        assert!(super::manifest_is_closure(&[import("Base", 1), import("Dep.Basic", 2)], &both, &index, &hashes));
        assert!(!super::manifest_is_closure(&[import("Base", 1), import("Base", 1)], &both, &index, &hashes), "a module twice");
        assert!(!super::manifest_is_closure(&[import("Base", 1)], &both, &index, &hashes), "a module missing");
        assert!(!super::manifest_is_closure(&[import("Base", 1), import("Dep.Basic", 3)], &both, &index, &hashes), "another artifact");
        assert!(!super::manifest_is_closure(&[Import { stand_in: true, ..import("Base", 1) }], &[0b1], &index, &hashes), "a stand-in");
        assert!(!super::manifest_is_closure(&[import("Other", 1)], &[0b1], &index, &hashes), "a module not in the set");
    }

    #[test]
    fn module_of() {
        assert_eq!(super::module_of(std::path::Path::new("./Frontend/Main.lean")), "Frontend.Main");
    }

    #[test]
    fn leap_version_line_format() {
        let line = super::leap_version_line();
        let format_short = &crate::artifact::hex(&crate::artifact::toolchain())[..8];
        let expected = format!(
            "leap {} ({}, Lean {}, artifact format {})",
            super::LEAP_VERSION,
            super::LEAP_COMMIT,
            super::LEAN_VERSION,
            format_short,
        );
        assert_eq!(line, expected);
        assert!(line.starts_with("leap "));
        let pin = include_str!("../lean-meta/lean-toolchain").trim();
        assert_eq!(super::TOOLCHAIN, pin);
        let version = pin.strip_prefix("leanprover/lean4:v").unwrap();
        assert_eq!(lean_rt::region::lean_version(), version);
        assert!(line.contains(&format!(", Lean {version}, artifact format ")));
    }

    #[test]
    fn link_natives_coherent_retries_on_mid_link_replacement_and_fails_closed() {
        let root = std::env::temp_dir().join(format!("leap-link-coherent-{}", super::unique_suffix()));
        let _ = std::fs::remove_dir_all(&root);
        let dest = root.join("libs");
        std::fs::create_dir_all(&dest).unwrap();
        let obj = root.join("add.o");
        std::fs::write(&obj, b"object-v1").unwrap();

        let mut calls = 0usize;
        let (lib, hex, inputs) = super::link_natives_coherent(
            std::slice::from_ref(&obj),
            &[],
            &dest,
            |staged_objs, _, tmp| {
                calls += 1;
                let staged_bytes = std::fs::read(&staged_objs[0]).unwrap();
                if calls == 1 {
                    assert_eq!(staged_bytes, b"object-v1");
                    std::fs::write(&obj, b"object-v2-replaced-mid-link").unwrap();
                } else {
                    assert_eq!(staged_bytes, b"object-v2-replaced-mid-link");
                }
                std::fs::write(tmp, &staged_bytes).unwrap();
                Ok(())
            },
        ).expect("retry should succeed once input stabilizes");
        assert_eq!(calls, 2, "must retry after mid-link replacement");
        let mut expected_hasher = blake3::Hasher::new_derive_key("leap native link v2");
        let b2 = b"object-v2-replaced-mid-link";
        expected_hasher.update(b"obj\0");
        expected_hasher.update(&(b2.len() as u64).to_le_bytes());
        expected_hasher.update(b2);
        let expected_hex = expected_hasher.finalize().to_hex()[..32].to_owned();
        assert_eq!(hex, expected_hex);
        assert_eq!(std::fs::read(&lib).unwrap(), b"object-v2-replaced-mid-link");
        assert_eq!(inputs.len(), 1);
        assert_eq!(inputs[0].len, b"object-v2-replaced-mid-link".len() as u64);

        std::fs::write(&obj, b"object-v3-unstable").unwrap();
        let mut mut_calls = 0usize;
        let err = super::link_natives_coherent(
            std::slice::from_ref(&obj),
            &[],
            &dest,
            |staged_objs, _, tmp| {
                mut_calls += 1;
                std::fs::write(tmp, std::fs::read(&staged_objs[0]).unwrap()).unwrap();
                std::fs::write(&obj, format!("mutating-{mut_calls}")).unwrap();
                Ok(())
            },
        );
        assert!(err.is_err(), "unstable inputs across all retries must fail closed");
        assert_eq!(mut_calls, 4, "must exhaust all retry attempts before failing closed");

        // Shared-library mid-link mutation must retry and NEVER publish the intermediate `tmp` output.
        let sh = root.join("libmut.so");
        std::fs::write(&sh, b"shared-v1").unwrap();
        let mut sh_calls = 0usize;
        let (sh_lib, sh_hex, sh_inputs) = super::link_natives_coherent(
            &[],
            std::slice::from_ref(&sh),
            &dest,
            |_, runtime_libs, tmp| {
                sh_calls += 1;
                // Shared libraries must be passed at their real runtime path, never under link-work-*.
                assert!(!runtime_libs[0].to_string_lossy().contains("link-work-"));
                assert_eq!(runtime_libs[0], std::path::absolute(&sh).unwrap());
                if sh_calls == 1 {
                    std::fs::write(tmp, b"polluted-v1").unwrap();
                    std::fs::write(&sh, b"shared-v2-stable").unwrap();
                } else {
                    std::fs::write(tmp, b"clean-v2").unwrap();
                }
                Ok(())
            },
        ).expect("shared lib mid-link mutation must retry cleanly");
        assert_eq!(sh_calls, 2);
        assert_eq!(std::fs::read(&sh_lib).unwrap(), b"clean-v2");
        assert_eq!(sh_inputs.len(), 1);
        assert_eq!(sh_inputs[0].len, b"shared-v2-stable".len() as u64);
        assert!(!sh_hex.is_empty());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn link_natives_preserves_nosoname_shared_lib_dt_needed_and_distinct_path_cache_keys() {
        let root = std::env::temp_dir().join(format!("leap-link-nosoname-{}", super::unique_suffix()));
        let _ = std::fs::remove_dir_all(&root);
        let dir_a = root.join("dir_a");
        let dir_b = root.join("dir_b");
        let cache = root.join("cache");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();
        std::fs::create_dir_all(&cache).unwrap();

        let dep_c = root.join("dep.c");
        let caller_c = root.join("caller.c");
        std::fs::write(&dep_c, "#include <stdint.h>\nuint32_t nosoname_secret(uint32_t x) { return x + 77; }\n").unwrap();
        std::fs::write(&caller_c, "#include <stdint.h>\nextern uint32_t nosoname_secret(uint32_t x);\nuint32_t call_secret(uint32_t x) { return nosoname_secret(x) + 1; }\n").unwrap();

        // Build shared library WITHOUT -Wl,-soname so ELF records the linked pathname in DT_NEEDED.
        let lib_a = dir_a.join("libnosoname.so");
        assert!(std::process::Command::new("cc")
            .args(["-shared", "-fPIC", "-o"])
            .arg(&lib_a)
            .arg(&dep_c)
            .status()
            .expect("cc shared")
            .success());
        let caller_o = root.join("caller.o");
        assert!(std::process::Command::new("cc")
            .args(["-fPIC", "-c", "-o"])
            .arg(&caller_o)
            .arg(&caller_c)
            .status()
            .expect("cc obj")
            .success());

        let (out_a, hex_a, inputs_a) = super::link_natives_in(
            std::slice::from_ref(&caller_o),
            std::slice::from_ref(&lib_a),
            &cache,
        ).expect("link_natives_in dir_a");
        assert_eq!(inputs_a.len(), 2);

        // Verify no link-work-* directories remain and DT_NEEDED references real lib_a (never link-work-*).
        let leftovers: Vec<_> = std::fs::read_dir(&cache)
            .unwrap()
            .flatten()
            .filter(|e| e.file_name().to_string_lossy().starts_with("link-work-"))
            .collect();
        assert!(leftovers.is_empty(), "link-work-* must be cleaned up");
        let readelf = std::process::Command::new("readelf")
            .args(["-d"])
            .arg(&out_a)
            .output()
            .expect("readelf -d");
        assert!(readelf.status.success());
        let dyn_str = String::from_utf8_lossy(&readelf.stdout);
        assert!(!dyn_str.contains("link-work-"), "DT_NEEDED must never embed deleted link-work path:\n{dyn_str}");
        assert!(dyn_str.contains("libnosoname.so"), "DT_NEEDED must record libnosoname.so:\n{dyn_str}");

        // Load and call in a fresh process after cleanup.
        let check_call = |so: &std::path::Path, expected: &str| {
            let py = std::process::Command::new("python3")
                .args(["-c", "import ctypes, sys; lib = ctypes.CDLL(sys.argv[1]); lib.call_secret.restype = ctypes.c_uint32; print(lib.call_secret(5))"])
                .arg(so)
                .output()
                .expect("python3 ctypes dlopen");
            assert!(py.status.success(), "fresh-process dlopen failed: {}", String::from_utf8_lossy(&py.stderr));
            assert_eq!(String::from_utf8_lossy(&py.stdout).trim(), expected);
        };
        check_call(&out_a, "83");

        // Warm cache hit must return the same `.so` and still load/call cleanly in a fresh process.
        let (out_a_warm, hex_a_warm, _) = super::link_natives_in(
            std::slice::from_ref(&caller_o),
            std::slice::from_ref(&lib_a),
            &cache,
        ).expect("warm link_natives_in dir_a");
        assert_eq!(hex_a_warm, hex_a);
        assert_eq!(out_a_warm, out_a);
        check_call(&out_a_warm, "83");

        // Different path with byte-for-byte identical shared library MUST get a distinct cache key and DT_NEEDED.
        let lib_b = dir_b.join("libnosoname.so");
        std::fs::copy(&lib_a, &lib_b).unwrap();
        let (out_b, hex_b, _) = super::link_natives_in(
            std::slice::from_ref(&caller_o),
            std::slice::from_ref(&lib_b),
            &cache,
        ).expect("link_natives_in dir_b");
        assert_ne!(hex_b, hex_a, "distinct shared library paths with equal bytes must not collide in cache");
        assert_ne!(out_b, out_a);
        let readelf_b = std::process::Command::new("readelf")
            .args(["-d"])
            .arg(&out_b)
            .output()
            .expect("readelf -d dir_b");
        let dyn_b = String::from_utf8_lossy(&readelf_b.stdout);
        assert!(dyn_b.contains(&dir_b.display().to_string()), "DT_NEEDED/RPATH must reference dir_b:\n{dyn_b}");
        assert!(!dyn_b.contains(&dir_a.display().to_string()), "must not reference dir_a:\n{dyn_b}");
        // Removing dir_a must NOT break out_b!
        std::fs::remove_dir_all(&dir_a).unwrap();
        check_call(&out_b, "83");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn publish_dir_preserving_old_restores_previous_on_failure() {
        let root = std::env::temp_dir().join(format!("leap-publish-rollback-{}", super::unique_suffix()));
        let _ = std::fs::remove_dir_all(&root);
        let dest = root.join("build");
        std::fs::create_dir_all(&dest).unwrap();
        std::fs::write(dest.join("status.jsonl"), "previous-complete\n").unwrap();

        let missing = root.join("build-missing");
        assert!(super::publish_dir_preserving_old(&missing, &dest).is_err());
        assert_eq!(std::fs::read_to_string(dest.join("status.jsonl")).unwrap(), "previous-complete\n");

        let src = root.join("build-new");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(src.join("status.jsonl"), "new-complete\n").unwrap();
        super::publish_dir_preserving_old(&src, &dest).unwrap();
        assert_eq!(std::fs::read_to_string(dest.join("status.jsonl")).unwrap(), "new-complete\n");
        let backups: Vec<_> = std::fs::read_dir(&root)
            .unwrap()
            .flatten()
            .filter(|e| e.file_name().to_string_lossy().starts_with("build-old-"))
            .collect();
        assert!(backups.is_empty(), "backup must be cleaned after successful publish");

        assert!(super::publish_dir_preserving_old(&root, &dest).is_err());
        assert_eq!(
            std::fs::read_to_string(dest.join("status.jsonl")).unwrap(),
            "new-complete\n",
            "previous complete output must be rolled back when second rename fails"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn remove_dir_all_parallel_preserves_symlink_targets() {
        let root = std::env::temp_dir().join(format!("leap-rm-par-{}", super::unique_suffix()));
        let _ = std::fs::remove_dir_all(&root);
        let keep = root.join("keep");
        std::fs::create_dir_all(&keep).unwrap();
        std::fs::write(keep.join("sentinel.txt"), "intact").unwrap();

        let target = root.join("old-build");
        let arts = target.join("artifacts");
        let ckpts = target.join("lanes/checkpoints");
        std::fs::create_dir_all(&arts).unwrap();
        std::fs::create_dir_all(&ckpts).unwrap();
        for i in 0..20 {
            std::fs::write(arts.join(format!("a{i}.oleap")), "x").unwrap();
            let d = ckpts.join(i.to_string());
            std::fs::create_dir_all(&d).unwrap();
            std::fs::write(d.join("status.json"), "{}\n").unwrap();
        }
        std::os::unix::fs::symlink(&keep, ckpts.join("ext-link")).unwrap();
        std::os::unix::fs::symlink("../../artifacts", ckpts.join("artifacts")).unwrap();

        super::remove_dir_all_parallel(&target);
        assert!(!target.exists(), "target build directory should be completely removed");
        assert_eq!(
            std::fs::read_to_string(keep.join("sentinel.txt")).unwrap(),
            "intact",
            "symlink target outside removed directory must remain untouched"
        );

        // Intermediate ancestor symlink (`lanes -> ext_lanes`) with >= 16 checkpoint dirs.
        let ext_lanes = root.join("ext-lanes");
        let ext_ckpts = ext_lanes.join("checkpoints");
        std::fs::create_dir_all(&ext_ckpts).unwrap();
        for i in 0..20 {
            let d = ext_ckpts.join(i.to_string());
            std::fs::create_dir_all(&d).unwrap();
            std::fs::write(d.join("status.json"), "{}\n").unwrap();
        }
        let target_lanes_link = root.join("old-build-lanes-link");
        std::fs::create_dir_all(&target_lanes_link).unwrap();
        std::os::unix::fs::symlink(&ext_lanes, target_lanes_link.join("lanes")).unwrap();
        super::remove_dir_all_parallel(&target_lanes_link);
        assert!(!target_lanes_link.exists());
        assert_eq!(std::fs::read_dir(&ext_ckpts).unwrap().count(), 20, "external lanes/checkpoints must stay intact");

        // Root symlink (`old-build-root-link -> ext_root`) with >= 16 artifacts and checkpoints.
        let ext_root = root.join("ext-root");
        std::fs::create_dir_all(ext_root.join("artifacts")).unwrap();
        std::fs::create_dir_all(ext_root.join("lanes/checkpoints")).unwrap();
        for i in 0..20 {
            std::fs::write(ext_root.join("artifacts").join(format!("b{i}.oleap")), "y").unwrap();
            let d = ext_root.join("lanes/checkpoints").join(i.to_string());
            std::fs::create_dir_all(&d).unwrap();
            std::fs::write(d.join("status.json"), "{}\n").unwrap();
        }
        let target_root_link = root.join("old-build-root-link");
        std::os::unix::fs::symlink(&ext_root, &target_root_link).unwrap();
        super::remove_dir_all_parallel(&target_root_link);
        assert!(std::fs::symlink_metadata(&target_root_link).is_err(), "root symlink itself must be removed");
        assert_eq!(std::fs::read_dir(ext_root.join("artifacts")).unwrap().count(), 20, "external root artifacts must stay intact");
        assert_eq!(std::fs::read_dir(ext_root.join("lanes/checkpoints")).unwrap().count(), 20, "external root checkpoints must stay intact");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn extract_log_tail_prefers_panic_line() {
        let mut lines: Vec<String> = (0..10).map(|i| format!("startup line {i}")).collect();
        lines.push("thread 'main' panicked at src/foo.rs:42:10:".into());
        lines.push("boom: assertion failed".into());
        for i in 0..30 {
            lines.push(format!("  {i}: frame_{i}"));
        }
        let log = lines.join("\n");
        let tail = super::extract_log_tail(&log, 10);
        assert!(tail.starts_with("thread 'main' panicked at src/foo.rs:42:10:\nboom: assertion failed"));
        assert_eq!(tail.lines().count(), 10);

        let plain = "line 1\n\nline 2\nline 3\nline 4\n";
        assert_eq!(super::extract_log_tail(plain, 2), "line 3\nline 4");

        let mut err_lines = vec!["error: the build's kernel process could not open a kernel session (boom): the build stops".to_string()];
        for i in 0..25 {
            err_lines.push(format!("unverified externs reached: {i}"));
        }
        let err_tail = super::extract_log_tail(&err_lines.join("\n"), 10);
        assert!(err_tail.starts_with("error: the build's kernel process could not open a kernel session"), "{err_tail}");
    }


    #[test]
    fn parse_cli_options_lake_compat() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();

        // Leading and trailing options across `build` (matching Lake's CLI).
        let args = s(&["-v", "-d", "/tmp/ws", "build", "--wfail", "-j", "4", "-R", "--no-cache", "Foo", "Bar"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        opts.parse_leading(&args, &mut i).unwrap();
        assert_eq!(args[i], "build");
        i += 1;
        let (targets, extra) = opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(targets, s(&["Foo", "Bar"]));
        assert!(extra.is_empty());
        assert_eq!(opts.dir, Some(std::path::PathBuf::from("/tmp/ws")));
        assert_eq!(opts.verbosity, super::Verbosity::Verbose);
        assert_eq!(opts.out_level(), super::LogLevel::Trace);
        assert_eq!(opts.fail_level, super::LogLevel::Warning);
        assert_eq!(opts.jobs, Some(4));
        assert!(opts.reconfigure);
        assert!(opts.no_cache);

        // `-q`, `--log-level`, `--fail-level`, `--iofail`, `-jN`, `-dDIR`, and benign Lake compat flags.
        let args = s(&["-q", "--log-level=error", "--iofail", "-j8", "-d/opt/proj", "--offline", "--allow-empty", "--no-ansi", "--rehash", "Foo"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        let (targets, _) = opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(targets, s(&["Foo"]));
        assert_eq!(opts.dir, Some(std::path::PathBuf::from("/opt/proj")));
        assert_eq!(opts.verbosity, super::Verbosity::Quiet);
        assert_eq!(opts.out_level(), super::LogLevel::Error);
        assert_eq!(opts.fail_level, super::LogLevel::Info);
        assert_eq!(opts.jobs, Some(8));
        assert!(opts.offline);

        // `--fail-level=trace` and `--try-cache` override earlier settings.
        let args = s(&["--no-cache", "--try-cache", "--fail-level", "trace", "--dir=/a/b"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        opts.parse_all(&args, &mut i).unwrap();
        assert!(!opts.no_cache);
        assert_eq!(opts.fail_level, super::LogLevel::Trace);
        assert_eq!(opts.dir, Some(std::path::PathBuf::from("/a/b")));

        // `exe` leading options stop at NAME so flags after NAME go to the executable untouched.
        let args = s(&["-q", "exe", "-R", "mytool", "--help", "-v", "--bogus"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        opts.parse_leading(&args, &mut i).unwrap();
        assert_eq!(args[i], "exe");
        i += 1;
        opts.parse_leading(&args, &mut i).unwrap();
        assert_eq!(args[i], "mytool");
        assert_eq!(&args[i + 1..], &s(&["--help", "-v", "--bogus"]));
        assert!(!opts.wants_help);
        assert_eq!(opts.verbosity, super::Verbosity::Quiet);
        assert!(opts.reconfigure);

        // `--` stops option parsing and preserves remaining args in `after_dd`.
        let args = s(&["-d", "/tmp", "--", "--stdio", "-x"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        let (pos, after_dd) = opts.parse_all(&args, &mut i).unwrap();
        assert!(pos.is_empty());
        assert_eq!(after_dd, s(&["--stdio", "-x"]));

        // Truly unknown flags and invalid option values still fail.
        for bad in [
            &["--bogus"][..],
            &["-Z"][..],
            &["-j", "0"][..],
            &["-j"][..],
            &["--jobs=abc"][..],
            &["--log-level=bogus"][..],
            &["--fail-level=bogus"][..],
            &["-d"][..],
        ] {
            let mut opts = super::CliOptions::default();
            let mut i = 0;
            assert!(opts.parse_all(&s(bad), &mut i).is_err(), "expected error for {bad:?}");
        }
    }

    #[test]
    fn supported_toolchain_check() {
        let v = super::LEAN_VERSION;
        assert!(super::is_supported_toolchain(&format!("leanprover/lean4:v{v}\n")));
        assert!(super::is_supported_toolchain(&format!("leanprover/lean4:{v}")));
        assert!(super::is_supported_toolchain(&format!("v{v}")));
        assert!(super::is_supported_toolchain(v));
        assert!(super::is_supported_toolchain(&format!("{v}-leap")));
        assert!(super::is_supported_toolchain("leap"));
        assert!(super::is_supported_toolchain("leap-v0.1.1"));
        assert!(super::is_supported_toolchain(""));
        assert!(super::is_supported_toolchain("../../../build/release/stage1\n"));
        assert!(super::is_supported_toolchain(&format!("/opt/lean/v{v}")));
        assert!(!super::is_supported_toolchain("leanprover/lean4:v4.14.0"));
        assert!(!super::is_supported_toolchain("leanprover/lean4:v4.34.0"));
        assert!(!super::is_supported_toolchain(&format!("leanprover/lean4:v{v}-rc1")));
        assert!(!super::is_supported_toolchain("leanprover/lean4:nightly-2026-01-01"));

        // Missing lean-toolchain file is allowed (matching Lake).
        let tmp = super::TempDir::new("leap-tc-test");
        super::check_lean_toolchain(tmp.path());
    }

    #[test]
    fn concurrent_plan_publication_cleans_up_same_inode_rename() {
        let tmp = super::TempDir::new("leap-plan-publication");
        let cached = tmp.path().join("cached.json");
        let plan = tmp.path().join("plan.json");
        std::fs::write(&cached, b"{}").unwrap();
        // Another invocation published between this writer's inode check and rename.
        std::fs::hard_link(&cached, &plan).unwrap();
        super::publish_cached_plan(&cached, &plan).unwrap();
        assert_eq!(std::fs::read(&plan).unwrap(), b"{}");
        assert_eq!(std::fs::read_dir(tmp.path()).unwrap().count(), 2);
    }

    #[test]
    fn exe_path_uses_lake_output_location() {
        let ws = std::path::Path::new("/work/hello");
        assert_eq!(
            super::exe_output_path(ws, std::path::Path::new(".lake/build/bin/hello")),
            std::path::PathBuf::from("/work/hello/.lake/build/bin/hello")
        );
        assert_eq!(
            super::exe_output_path(ws, std::path::Path::new("/work/hello/.lake/build/bin/hello")),
            std::path::PathBuf::from("/work/hello/.lake/build/bin/hello")
        );
        assert_eq!(
            super::exe_output_path(ws, std::path::Path::new("custom/out/tool")),
            std::path::PathBuf::from("/work/hello/custom/out/tool")
        );
    }

    #[test]
    fn format_duration_and_resolver_output() {
        assert_eq!(super::format_duration_ms(42), "42ms");
        assert_eq!(super::format_duration_ms(1250), "1.2s");
        assert_eq!(super::format_duration_ms(65_400), "1m5.4s");
        assert_eq!(
            super::format_resolver_output(b"uncaught exception: unknown target `foo`\n"),
            "error: unknown target `foo`\n"
        );
    }

    #[test]
    fn format_bytes_and_cache_clean_preserves_toolchains() {
        assert_eq!(super::format_bytes(0), "0 B");
        assert_eq!(super::format_bytes(1536), "1.5 KB");
        assert_eq!(super::format_bytes(12 * 1024 * 1024), "12.0 MB");
        assert_eq!(super::format_bytes(3 * 1024 * 1024 * 1024), "3.0 GB");

        let tmp = super::TempDir::new("leap-cache-clean-test");
        let tc_file = tmp.path().join(format!("toolchains/v{}/modules.txt", super::LEAN_VERSION));
        let art_file = tmp.path().join("artifacts/aa/bb.oleap");
        let kept_file = tmp.path().join("artifacts/aa/cc.oleap");
        let set_file = tmp.path().join("sets/xyz/bb.oleap");
        let other_file = tmp.path().join("snapshots/s/modules.txt");
        for f in [&tc_file, &art_file, &set_file, &other_file] {
            std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        }
        std::fs::write(&tc_file, "Init 123\n").unwrap();
        std::fs::write(&art_file, vec![1u8; 20000]).unwrap();
        std::fs::write(&kept_file, vec![1u8; 20000]).unwrap();
        std::fs::write(&other_file, vec![1u8; 1024]).unwrap();
        // A set's link to an artifact, and a toolchain's link to another.
        std::fs::hard_link(&art_file, &set_file).unwrap();
        std::fs::remove_file(&tc_file).unwrap();
        std::fs::hard_link(&kept_file, &tc_file).unwrap();
        let disk = |f: &std::path::Path| { use std::os::unix::fs::MetadataExt; std::fs::metadata(f).unwrap().blocks() * 512 };
        let expected = disk(&art_file) + disk(&other_file);

        let freed = super::clean_cache_dir(tmp.path()).unwrap();
        // The artifact once though linked twice; the file the toolchain links to is not freed.
        assert_eq!(freed, expected);
        assert!(tc_file.is_file(), "toolchains must be preserved");
        assert!(!tmp.path().join("artifacts").exists());
        assert!(!tmp.path().join("sets").exists());
    }

    #[test]
    fn targets_file_and_plan_compat() {
        let tmp = super::TempDir::new("leap-targets-file-test");
        let list = tmp.path().join("targets.txt");
        std::fs::write(&list, "Foo.A\n\nFoo.B\n").unwrap();
        let args = vec![String::from("--targets-file"), list.display().to_string(), String::from("Foo.C")];
        let parsed = crate::build::targets(&args);
        assert_eq!(parsed.only, vec!["Foo.A", "Foo.B", "Foo.C"]);

        let legacy_json = r#"{"root":"pkg","targets":[],"modules":[{"name":"M","file":"M.lean","package":"pkg","module":false,"imports":[],"settings":[],"precompile":false}],"env":[],"natives":[]}"#;
        let legacy: crate::build::plan::Plan = serde_json::from_str(legacy_json).unwrap();
        assert!(legacy.custom_targets.is_empty());
        assert!(legacy.modules[0].warnings.is_empty());

        let new_json = r#"{"root":"pkg","targets":[],"modules":[{"name":"M","file":"M.lean","package":"pkg","module":false,"imports":[],"settings":[],"precompile":false,"warnings":["warning: M.lean: test"]}],"env":[],"natives":[],"customTargets":[{"package":"pkg","target":"auditModules"}]}"#;
        let new_plan: crate::build::plan::Plan = serde_json::from_str(new_json).unwrap();
        assert_eq!(new_plan.custom_targets.len(), 1);
        assert_eq!(new_plan.custom_targets[0].target, "auditModules");
        assert_eq!(new_plan.modules[0].warnings, vec!["warning: M.lean: test"]);
    }

    #[test]
    fn self_update_version_helpers_and_prune() {
        assert!(super::is_valid_release_tag("v0.1.0"));
        assert!(super::is_valid_release_tag("v0.1.1-rc1"));
        assert!(super::is_valid_release_tag("4.35-0.6"));
        assert!(super::is_valid_release_tag("4.36-0.6"));
        assert!(super::is_valid_release_tag("4.36-0.10"));
        assert!(super::is_valid_release_tag("4.36-0.7-rc1"));
        assert!(!super::is_valid_release_tag("0.1.0"));
        assert!(!super::is_valid_release_tag("4.35-6"));
        assert!(!super::is_valid_release_tag("4-0.6"));
        assert!(!super::is_valid_release_tag("dev"));
        assert!(!super::is_valid_release_tag("v0.1.0;rm -rf /"));
        assert!(!super::is_valid_release_tag("4.35-0.6;rm -rf /"));

        assert!(super::is_newer_release("v0.1.1", "v0.1.0"));
        assert!(super::is_newer_release("v0.2.0", "v0.1.9"));
        assert!(super::is_newer_release("v0.1.1", "v0.1.1-rc1"));
        assert!(super::is_newer_release("4.35-0.6", "v0.1.5"));
        assert!(super::is_newer_release("4.35-0.7", "4.35-0.6"));
        assert!(super::is_newer_release("4.35-0.10", "4.35-0.7"));
        assert!(super::is_newer_release("4.36-0.6", "4.35-0.10"));
        assert!(super::is_newer_release("4.36-0.7", "4.36-0.7-rc1"));
        assert!(!super::is_newer_release("v0.1.5", "4.35-0.6"));
        assert!(!super::is_newer_release("4.35-0.6", "4.35-0.6"));
        assert!(!super::is_newer_release("4.35-0.6", "4.36-0.6"));

        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        let parsed = super::parse_update_args(&s(&["--check", "--prune", "4.36-0.6"])).unwrap();
        assert_eq!(
            parsed,
            super::UpdateArgs { help: false, check: true, force: false, prune: true, tag: Some("4.36-0.6".into()) }
        );
        assert!(super::parse_update_args(&s(&["--bogus"])).is_err());
        assert!(super::parse_update_args(&s(&["not-a-tag"])).is_err());
        assert!(super::parse_update_args(&s(&["v0.1.0", "v0.1.1"])).is_err());

        let tmp = super::TempDir::new("leap-update-unit");
        let r0 = tmp.path().join("releases/v0.1.0");
        let r1 = tmp.path().join("releases/v0.1.1");
        std::fs::create_dir_all(&r0).unwrap();
        std::fs::create_dir_all(&r1).unwrap();
        std::fs::write(r0.join("bin"), vec![0u8; 512]).unwrap();
        std::fs::write(r1.join("metadata.json"), r#"{"tag":"v0.1.1"}"#).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("releases/v0.1.1", tmp.path().join("current")).unwrap();

        assert_eq!(super::installed_release_tag(tmp.path()), Some("v0.1.1".into()));
        // What the old release occupies on disk: its file's blocks, whatever the filesystem's block size.
        let on_disk = { use std::os::unix::fs::MetadataExt; std::fs::metadata(r0.join("bin")).unwrap().blocks() * 512 };
        let links = tmp.path().join("cache-toolchains");
        std::fs::create_dir_all(&links).unwrap();
        let active = std::fs::File::open(&r0).unwrap();
        active.lock_shared().unwrap();
        assert_eq!(super::prune_old_releases_in(tmp.path(), &links).unwrap(), (0, 0));
        assert!(r0.join("bin").is_file());
        // A concurrent test can fork while this descriptor is open. Unlock
        // the shared file description even if a child still has a copy.
        active.unlock().unwrap();
        let (removed, freed) = super::prune_old_releases_in(tmp.path(), &links).unwrap();
        assert_eq!(removed, 1);
        assert_eq!(freed, on_disk);
        assert!(!r0.exists());
        assert!(r1.exists());
    }

    /// `--prune` keeps the newest release of each Lean version and the release `current` points to, and removes the
    /// others (and the old layout's `releases/`, but for current's), with the cache's toolchain links that pointed into
    /// a removed release.
    #[cfg(unix)]
    #[test]
    fn prune_keeps_each_lean_versions_newest_and_current() {
        let tmp = super::TempDir::new("leap-prune-versions");
        let home = tmp.path();
        let release = |rel: &str| {
            let dir = home.join(rel);
            std::fs::create_dir_all(dir.join("toolchain")).unwrap();
            std::fs::create_dir_all(dir.join("bin")).unwrap();
            std::fs::write(dir.join("bin/leap"), "").unwrap();
            dir
        };
        let old = release("toolchains/4.35.0/v0.1.5");
        let pinned = release("toolchains/4.35.0/4.35-0.6");
        let newest = release("toolchains/4.35.0/4.35-0.10");
        let other_old = release("toolchains/4.37.0/4.37-0.7-rc1");
        let other_newest = release("toolchains/4.37.0/4.37-0.7");
        let legacy = release("releases/v0.1.2");
        std::os::unix::fs::symlink("toolchains/4.35.0/4.35-0.6", home.join("current")).unwrap();
        let links = home.join("cache-toolchains");
        std::fs::create_dir_all(&links).unwrap();
        std::os::unix::fs::symlink(old.join("toolchain"), links.join("leanprover--lean4---v4.35.0")).unwrap();
        std::os::unix::fs::symlink(other_newest.join("toolchain"), links.join("leanprover--lean4---v4.37.0")).unwrap();
        std::os::unix::fs::symlink(home.join("elsewhere"), links.join("leanprover--lean4---v4.34.0")).unwrap();

        assert_eq!(super::installed_toolchains(home), [
            ("4.35.0".to_owned(), vec!["v0.1.5".to_owned(), "4.35-0.6".to_owned(), "4.35-0.10".to_owned()]),
            ("4.37.0".to_owned(), vec!["4.37-0.7-rc1".to_owned(), "4.37-0.7".to_owned()]),
        ]);
        let (removed, _) = super::prune_old_releases_in(home, &links).unwrap();
        assert_eq!(removed, 3);
        assert!(pinned.exists() && newest.exists() && other_newest.exists());
        assert!(!old.exists() && !other_old.exists() && !legacy.exists() && !home.join("releases").exists());
        assert!(std::fs::symlink_metadata(links.join("leanprover--lean4---v4.35.0")).is_err());
        assert!(links.join("leanprover--lean4---v4.37.0").exists());
        // A link that pointed elsewhere is not the pruning's.
        assert!(std::fs::symlink_metadata(links.join("leanprover--lean4---v4.34.0")).is_ok());
        assert_eq!(super::prune_old_releases_in(home, &links).unwrap().0, 0);
    }

    /// `leap toolchain remove` takes a Lean version's releases and toolchain link; `current` moves to the newest
    /// release of the newest Lean version left, and the only Lean version installed stays.
    #[cfg(unix)]
    #[test]
    fn toolchain_remove_moves_current() {
        let tmp = super::TempDir::new("leap-toolchain-remove");
        let home = tmp.path();
        for rel in ["toolchains/4.35.0/4.35-0.6", "toolchains/4.36.0/4.36-0.6", "toolchains/4.36.0/4.36-0.7", "toolchains/4.37.0/4.37-0.7"] {
            std::fs::create_dir_all(home.join(rel).join("bin")).unwrap();
            std::fs::create_dir_all(home.join(rel).join("toolchain")).unwrap();
            std::fs::write(home.join(rel).join("bin/leap"), "").unwrap();
        }
        std::os::unix::fs::symlink("toolchains/4.37.0/4.37-0.7", home.join("current")).unwrap();
        let links = home.join("cache-toolchains");
        std::fs::create_dir_all(&links).unwrap();
        std::os::unix::fs::symlink(home.join("toolchains/4.37.0/4.37-0.7/toolchain"), links.join("leanprover--lean4---v4.37.0")).unwrap();

        let busy = std::fs::File::open(home.join("toolchains/4.37.0/4.37-0.7")).unwrap();
        busy.lock_shared().unwrap();
        assert!(super::remove_toolchain_in(home, "4.37.0", &links).unwrap_err().contains("in use"));
        assert_eq!(std::fs::read_link(home.join("current")).unwrap(), std::path::Path::new("toolchains/4.37.0/4.37-0.7"));
        busy.unlock().unwrap();
        super::remove_toolchain_in(home, "4.37.0", &links).unwrap();
        assert!(!home.join("toolchains/4.37.0").exists());
        assert_eq!(std::fs::read_link(home.join("current")).unwrap(), std::path::Path::new("toolchains/4.36.0/4.36-0.7"));
        assert!(std::fs::symlink_metadata(links.join("leanprover--lean4---v4.37.0")).is_err());
        // Another Lean version than current's goes without moving it.
        super::remove_toolchain_in(home, "4.35.0", &links).unwrap();
        assert_eq!(std::fs::read_link(home.join("current")).unwrap(), std::path::Path::new("toolchains/4.36.0/4.36-0.7"));
        assert!(super::remove_toolchain_in(home, "4.36.0", &links).is_err());
        assert!(home.join("toolchains/4.36.0/4.36-0.7").exists());
        assert!(super::remove_toolchain_in(home, "4.35.0", &links).is_err());
    }

    #[test]
    fn lean_versions_and_the_site_index() {
        assert_eq!(super::parse_lean_version("4.35.0").as_deref(), Ok("4.35.0"));
        assert_eq!(super::parse_lean_version("v4.36.0-rc1").as_deref(), Ok("4.36.0-rc1"));
        assert_eq!(super::parse_lean_version("leanprover/lean4:v4.35.0").as_deref(), Ok("4.35.0"));
        assert!(super::parse_lean_version("4.35").is_err());
        assert!(super::parse_lean_version("../4.35.0").is_err());
        assert!(super::parse_lean_version("nightly-2026-11-01").is_err());
        assert!(super::lean_version_key("4.36.0-rc1") < super::lean_version_key("4.36.0"));
        assert!(super::lean_version_key("4.9.0") < super::lean_version_key("4.10.0"));

        let site = super::parse_versions("4.35.0 4.35-0.6 maintenance\n4.36.0 4.36-0.6 active\n").unwrap();
        assert_eq!(site[0], super::SiteLine { lean: "4.35.0".into(), tag: "4.35-0.6".into(), status: "maintenance".into() });
        assert_eq!(site[1], super::SiteLine { lean: "4.36.0".into(), tag: "4.36-0.6".into(), status: "active".into() });
        assert!(super::parse_versions("4.35.0 v0.1.5 active\n").is_ok());
        assert!(super::parse_versions("4.35.0 4.35-0.6\n").is_err());
        assert!(super::parse_versions("v4.35.0 4.35-0.6 active\n").is_err());
    }

    #[test]
    fn ansi_mode_options_and_status_headers() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        let mut opts = super::CliOptions::default();
        assert_eq!(opts.ansi, super::AnsiMode::Auto);
        let mut i = 0;
        let args = s(&["--ansi"]);
        opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(opts.ansi, super::AnsiMode::Ansi);
        assert!(super::BuildCfg::new(super::LogStream::Build, &opts).use_ansi);

        let mut i = 0;
        let args = s(&["--no-ansi"]);
        opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(opts.ansi, super::AnsiMode::NoAnsi);
        assert!(!super::BuildCfg::new(super::LogStream::Build, &opts).use_ansi);

        // Non-ANSI emits plain text with no escape sequences.
        let plain = super::format_status_header("✔ [1/2] Built Foo (1.2s)", false, false, false, None);
        assert_eq!(plain, "✔ [1/2] Built Foo (1.2s)");
        assert!(!plain.contains('\x1B'));

        // ANSI styles clean rows green, warnings yellow, info blue, errors red.
        let green = super::format_status_header("✔ [1/2] Built Foo (1.2s)", true, false, false, None);
        assert_eq!(green, "\x1B[1;32m✔ [1/2] Built Foo (1.2s)\x1B[m");
        let warn = super::format_status_header("⚠ [1/2] Built Foo (1.2s)", true, false, true, Some(super::LogLevel::Warning));
        assert_eq!(warn, "\x1B[1;33m⚠ [1/2] Built Foo (1.2s)\x1B[m");
        let err = super::format_status_header("✖ [1/2] Building Foo", true, true, true, Some(super::LogLevel::Error));
        assert_eq!(err, "\x1B[1;31m✖ [1/2] Building Foo\x1B[m");

        assert_eq!(
            super::format_phase_progress(&serde_json::json!({"phase": "save-ws-kernel"})).as_deref(),
            Some("Saving workspace kernel image..."),
        );
        assert_eq!(
            super::format_phase_progress(&serde_json::json!({"phase": "restore", "done": 128, "total": 500})).as_deref(),
            Some("Restoring cached modules (128/500)..."),
        );
        assert_eq!(
            super::format_phase_progress(&serde_json::json!({"phase": "dep-kernel", "done": 64, "total": 100})).as_deref(),
            Some("Preparing dependency kernel image (64/100)..."),
        );
        assert_eq!(
            super::format_phase_progress(&serde_json::json!({"phase": "unknown", "done": 1, "total": 2})),
            None,
        );
        assert_eq!(
            super::format_phase_progress(&serde_json::json!({"module": "Foo", "status": "built"})),
            None,
        );
    }

    #[test]
    fn lean_shim_help_and_lake_env_dispatch() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        assert_eq!(super::lean_main(&s(&["--help"])), 0);
        assert_eq!(super::lean_main(&s(&["-h"])), 0);
        assert_eq!(super::lean_main(&s(&["--version"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "--help"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "lean", "--help"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "lean", "--version"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "true"])), 0);
    }

    #[test]
    fn lake_config_seed_and_store_isolate_stock_dir() {
        let tmp = super::TempDir::new("leap-lake-cfg-iso");
        let ws_dir = tmp.path().join("ws");
        let dep_dir = ws_dir.join("dep");
        std::fs::create_dir_all(&dep_dir).unwrap();
        std::fs::write(ws_dir.join("lakefile.lean"), "import Lake
open Lake DSL
package rootpkg
").unwrap();
        std::fs::write(dep_dir.join("lakefile.lean"), "import Lake
open Lake DSL
package dep
").unwrap();
        std::fs::write(
            ws_dir.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"dep","configFile":"lakefile.lean"}],"name":"rootpkg","lakeDir":".lake"}"#,
        )
        .unwrap();

        // Populate stock `.lake/config/{0,1}` with sentinel bytes that Leap must never touch or consume.
        let stock0 = ws_dir.join(".lake/config/0");
        let stock1 = ws_dir.join(".lake/config/1");
        std::fs::create_dir_all(&stock0).unwrap();
        std::fs::create_dir_all(&stock1).unwrap();
        let stock_olean0 = b"STOCK-OLEAN-0";
        let stock_trace0 = br#"{"idx":0,"name":"[anonymous]","leanHash":"stock-hash"}"#;
        let stock_olean1 = b"STOCK-OLEAN-1";
        let stock_trace1 = br#"{"idx":1,"name":"dep","leanHash":"stock-hash"}"#;
        std::fs::write(stock0.join("lakefile.olean"), stock_olean0).unwrap();
        std::fs::write(stock0.join("lakefile.olean.trace"), stock_trace0).unwrap();
        std::fs::write(stock1.join("lakefile.olean"), stock_olean1).unwrap();
        std::fs::write(stock1.join("lakefile.olean.trace"), stock_trace1).unwrap();

        let ws = super::Workspace {
            dir: ws_dir.clone(),
            state: ws_dir.join(".lake/leap"),
            base: tmp.path().join("base"),
            prefix: tmp.path().join("prefix"),
            cached_plan: std::cell::Cell::new(false),
            inline_natives: std::cell::RefCell::new(None),
            inline_stock: std::cell::RefCell::new(None),
            plan_entry: std::cell::RefCell::new(None),
            plan_store: std::cell::RefCell::new(super::JoinOnDrop(None)),
            pack_prewarm: std::cell::RefCell::new(super::JoinOnDrop(None)),
            _query_scope: super::plan_cache::QueryScope::enter(),
        };

        let githash = format!("leap-test-{}", super::unique_suffix());
        let leap1 = ws.lake_config_dir().join("1");
        std::fs::create_dir_all(&leap1).unwrap();
        let leap_olean1 = b"LEAP-OLEAN-1";
        let leap_trace1 = format!(r#"{{"idx":1,"name":"dep","leanHash":"{githash}"}}"#);
        std::fs::write(leap1.join("lakefile.olean"), leap_olean1).unwrap();
        std::fs::write(leap1.join("lakefile.olean.trace"), &leap_trace1).unwrap();

        // Store from `.lake/leap/config` into user cache, wipe `.lake/leap/config`, and seed back.
        ws.store_lake_configs(&githash);
        std::fs::remove_dir_all(ws.lake_config_dir()).unwrap();
        ws.seed_lake_configs(&githash);

        // Leap's isolated config was restored under `.lake/leap/config/1`.
        assert_eq!(std::fs::read(leap1.join("lakefile.olean")).unwrap(), leap_olean1);
        assert_eq!(std::fs::read_to_string(leap1.join("lakefile.olean.trace")).unwrap(), leap_trace1);

        // Stock's `.lake/config/{0,1}` remained completely untouched.
        assert_eq!(std::fs::read(stock0.join("lakefile.olean")).unwrap(), stock_olean0);
        assert_eq!(std::fs::read(stock0.join("lakefile.olean.trace")).unwrap(), stock_trace0);
        assert_eq!(std::fs::read(stock1.join("lakefile.olean")).unwrap(), stock_olean1);
        assert_eq!(std::fs::read(stock1.join("lakefile.olean.trace")).unwrap(), stock_trace1);

        // Clean up the test entry in user cache.
        if let Some(entry) = super::Workspace::lake_config_entry(&githash, "dep", &dep_dir.join("lakefile.lean")) {
            let _ = std::fs::remove_dir_all(entry);
        }
    }

    #[test]
    fn program_set_key_depends_on_build_id_and_module_name() {
        let tmp = super::TempDir::new("leap-prog-key");
        let head = tmp.path().join("head.jsonl");
        let parse = tmp.path().join("parse.json");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let base_dir = tmp.path().join("base");
        crate::build::deps::empty(&head, &parse, &base_dir);
        let base = crate::build::deps::DependencySet::load(&base_dir);

        let src = "def main : IO Unit := IO.println \"ok\"\n";
        let k_a1 = super::program_set_key_for("build-old", &base, "Alpha", src);
        let k_a1_again = super::program_set_key_for("build-old", &base, "Alpha", src);
        assert_eq!(k_a1, k_a1_again, "same build_id, module, and source must produce the same key");

        let k_a2 = super::program_set_key_for("build-new", &base, "Alpha", src);
        assert_ne!(k_a1, k_a2, "different LEAP_BUILD_ID must invalidate program_set_key");

        let k_b1 = super::program_set_key_for("build-old", &base, "Beta", src);
        assert_ne!(k_a1, k_b1, "distinct module names with identical source must not collide");

        // Length-prefixed framing prevents module/source boundary collisions.
        assert_ne!(
            super::program_set_key_for("build-old", &base, "AB", "C"),
            super::program_set_key_for("build-old", &base, "A", "BC"),
        );
    }

    #[test]
    fn bundled_program_manifest_validation() {
        let tmp = super::TempDir::new("leap-bundled-program");
        let hash = [0xabu8; 32];
        let hex = crate::artifact::hex(&hash);
        let artifact_path = crate::artifact::path(&tmp.path().join("artifacts"), &hash);
        std::fs::create_dir_all(artifact_path.parent().unwrap()).unwrap();
        std::fs::write(&artifact_path, b"placeholder").unwrap();

        let valid = super::BundledProgramManifest {
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            build_id: env!("LEAP_BUILD_ID").into(),
            modules: vec![("LeapServer".into(), hex.clone())],
        };
        std::fs::write(tmp.path().join("built.json"), serde_json::to_vec(&valid).unwrap()).unwrap();
        assert_eq!(
            super::bundled_program_built(tmp.path(), "LeapServer"),
            Some(vec![("LeapServer".into(), hash)])
        );

        // Wrong module name is rejected even with matching format and build_id.
        assert_eq!(super::bundled_program_built(tmp.path(), "LakeOptions"), None);

        // Old/mismatched build_id is rejected even with matching format and module.
        let wrong_build = super::BundledProgramManifest {
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            build_id: "old-build-id".into(),
            modules: vec![("LeapServer".into(), hex.clone())],
        };
        std::fs::write(tmp.path().join("built.json"), serde_json::to_vec(&wrong_build).unwrap()).unwrap();
        assert_eq!(super::bundled_program_built(tmp.path(), "LeapServer"), None);

        // Wrong artifact format is rejected.
        let wrong_fmt = super::BundledProgramManifest {
            format: "0000".into(),
            build_id: env!("LEAP_BUILD_ID").into(),
            modules: vec![("LeapServer".into(), hex)],
        };
        std::fs::write(tmp.path().join("built.json"), serde_json::to_vec(&wrong_fmt).unwrap()).unwrap();
        assert_eq!(super::bundled_program_built(tmp.path(), "LeapServer"), None);

        // Missing artifact file is rejected even with matching format and build_id.
        std::fs::write(tmp.path().join("built.json"), serde_json::to_vec(&valid).unwrap()).unwrap();
        std::fs::remove_file(&artifact_path).unwrap();
        assert_eq!(super::bundled_program_built(tmp.path(), "LeapServer"), None);
    }

    #[test]
    fn materialize_bundled_program_validates_build_id_and_module() {
        let tmp = super::TempDir::new("leap-materialize-bundled");
        let head = tmp.path().join("head.jsonl");
        let parse = tmp.path().join("parse.json");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let base_dir = tmp.path().join("base");
        crate::build::deps::empty(&head, &parse, &base_dir);
        let base_set = crate::build::deps::DependencySet::load(&base_dir);

        let bundled = tmp.path().join("bundled");
        let store = bundled.join("artifacts");
        std::fs::create_dir_all(&store).unwrap();
        let header = crate::artifact::Header {
            module: "LakeOptions".into(),
            origin: crate::artifact::Origin::Built,
            base: [0; 32],
            direct: Vec::new(),
        };
        let hash = crate::artifact::store(&store, &header, &[], &[(crate::artifact::Section::Module, b"v1")]).unwrap();
        let hex = crate::artifact::hex(&hash);

        let manifest = super::BundledProgramManifest {
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            build_id: env!("LEAP_BUILD_ID").into(),
            modules: vec![("LakeOptions".into(), hex.clone())],
        };
        std::fs::write(bundled.join("built.json"), serde_json::to_vec(&manifest).unwrap()).unwrap();

        let dst_wrong_mod = tmp.path().join("dst-wrong-mod");
        assert!(!super::materialize_bundled_program(&bundled, &base_dir, &base_set, "LeapServer", &dst_wrong_mod).unwrap());
        assert!(!crate::build::deps::DependencySet::is_complete(&dst_wrong_mod.join("set")));

        let dst_ok = tmp.path().join("dst-ok");
        assert!(super::materialize_bundled_program(&bundled, &base_dir, &base_set, "LakeOptions", &dst_ok).unwrap());
        assert!(crate::build::deps::DependencySet::is_complete(&dst_ok.join("set")));
        let manifest_txt = std::fs::read_to_string(dst_ok.join("set/modules.txt")).unwrap();
        assert!(manifest_txt.contains(&format!("LakeOptions {hex}")), "{manifest_txt}");

        // Stale build_id bundle must not materialize.
        let old_manifest = super::BundledProgramManifest {
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            build_id: "stale-build-id".into(),
            modules: vec![("LakeOptions".into(), hex)],
        };
        std::fs::write(bundled.join("built.json"), serde_json::to_vec(&old_manifest).unwrap()).unwrap();
        let dst_old = tmp.path().join("dst-old");
        assert!(!super::materialize_bundled_program(&bundled, &base_dir, &base_set, "LakeOptions", &dst_old).unwrap());
        assert!(!crate::build::deps::DependencySet::is_complete(&dst_old.join("set")));
    }

    #[test]
    fn restrict_plan_keeps_external_deps_and_target_closure_only() {
        let mk = |name: &str, pkg: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("{name}.lean")),
            package: Some(pkg.into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let mut plan = super::Plan {
            root: Some("foo".into()),
            targets: Vec::new(),
            modules: vec![
                mk("Mathlib.Dep", "mathlib", &[]),
                mk("Foo.Util", "foo", &[]),
                mk("Foo.Basic", "foo", &["Foo.Util"]),
                mk("Foo", "foo", &["Foo.Basic", "Mathlib.Dep"]),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        super::restrict_plan_to_module(&mut plan, "Foo.Basic", true);
        let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, vec!["Mathlib.Dep", "Foo.Util", "Foo.Basic"]);
    }

    #[test]
    fn find_cached_exe_target_matches_plain_and_escaped_names() {
        let exe = crate::build::plan::Exe {
            root: "Main".into(),
            file: std::path::PathBuf::from(".lake/build/bin/cli-test"),
        };
        let plan = super::Plan {
            root: Some("cli-test".into()),
            targets: vec![
                crate::build::plan::Target {
                    target: "CliTest".into(),
                    modules: vec!["CliTest".into()],
                    exe: None,
                },
                crate::build::plan::Target {
                    target: "«cli-test»".into(),
                    modules: vec!["Main".into()],
                    exe: Some(exe.clone()),
                },
            ],
            modules: Vec::new(),
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        assert_eq!(super::find_cached_exe_target(&plan, "cli-test"), Some(&exe));
        assert_eq!(super::find_cached_exe_target(&plan, "«cli-test»"), Some(&exe));
        assert_eq!(super::find_cached_exe_target(&plan, "CliTest"), None);
        assert_eq!(super::find_cached_exe_target(&plan, "other"), None);
    }

    #[test]
    fn write_kept_dependencies_avoids_creating_empty_file_when_missing() {
        let dir = super::TempDir::new("leap-kept-deps");
        let path = dir.path().join("dependencies.txt");
        super::write_kept_dependencies(&path, &[]);
        assert!(!path.exists(), "empty deps must not create dependencies.txt and invalidate plan cache");

        let dep = crate::build::plan::Module {
            name: "Dep.Basic".into(),
            file: std::path::PathBuf::from("Dep/Basic.lean"),
            package: Some("dep".into()),
            module: false,
            imports: Vec::new(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        super::write_kept_dependencies(&path, &[&dep]);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "Dep.Basic\n");

        super::write_kept_dependencies(&path, &[]);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "");
    }

    #[test]
    fn cli_parses_olean_only_flag() {
        let mut opts = super::CliOptions::default();
        let args = vec!["--olean-only".to_string(), "Tiny.A".to_string()];
        let mut i = 0;
        assert!(opts.parse_one(&args, &mut i).unwrap());
        assert_eq!(i, 1);
        assert!(opts.olean_only);
        assert!(!opts.no_olean);
    }

    #[test]
    fn nested_build_preserves_cache_status_and_message() {
        let log = super::TempPath::new(std::env::temp_dir().join(format!("leap-cache-log-{}", super::unique_suffix())));
        std::fs::write(log.path(), "other output\nerror: the leap cache: missing proof\n").unwrap();
        assert!(super::check_cache_failure(Some(1), log.path()).is_ok());
        let err = super::check_cache_failure(Some(crate::build::partial::EXIT), log.path()).unwrap_err();
        assert!(matches!(err, super::ProgramError::Cache(message) if message == "the leap cache: missing proof"));
    }

    #[test]
    fn publish_program_dir_replaces_incomplete_resolver_entry() {
        let root = std::env::temp_dir().join(format!("leap-resolver-publish-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let head = root.join("head.jsonl");
        let parse = root.join("parse.jsonl");
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();

        // Simulate an incomplete cached resolver entry left behind without `set/format`.
        let dir = root.join("resolver/abc123");
        std::fs::create_dir_all(dir.join("set/artifacts")).unwrap();
        std::fs::write(dir.join("set/modules.txt"), "").unwrap();
        assert!(!crate::build::deps::DependencySet::is_complete(&dir.join("set")));

        // Stage a complete program set and publish over the broken cache entry.
        let work = crate::build::deps::sibling_temp(&dir, "tmp");
        std::fs::create_dir_all(&work).unwrap();
        crate::build::deps::empty(&head, &parse, &work.join("set"));
        super::publish_program_dir(&work, &dir).unwrap();
        assert!(!work.exists());
        assert!(crate::build::deps::DependencySet::is_complete(&dir.join("set")));
        let loaded = crate::build::deps::DependencySet::load(&dir.join("set"));
        assert!(loaded.modules.is_empty());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn portable_pack_indices_omits_path_dependent_and_transitive_importers() {
        let mk_mod = |name: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("/tmp/{name}.lean")),
            package: Some("dep".into()),
            module: false,
            imports: imports.iter().map(|m| crate::build::plan::Import {
                module: (*m).into(),
                is_exported: true,
                import_all: false,
                is_meta: false,
            }).collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let mk_entry = |name: &str, id: u8, path_dependent: bool| (
            name.to_string(),
            [id; 32],
            crate::build::user_cache::Entry {
                artifact: [id; 32],
                messages: String::new(),
                reads: Vec::new(),
                missing_reads: Vec::new(),
                stock_files: Vec::new(),
                path_dependent,
                has_external_abs: false,
                stand_in: None,
                self_digests: None,
            },
        );
        let m_pure = mk_mod("Dep.Pure", &[]);
        let m_embed = mk_mod("Dep.Embed", &["Dep.Pure"]);
        let m_down1 = mk_mod("Dep.Down1", &["Dep.Embed"]);
        let m_down2 = mk_mod("Dep.Down2", &["Dep.Down1", "Dep.Pure"]);
        let m_sibling = mk_mod("Dep.Sibling", &["Dep.Pure"]);
        let deps = [&m_pure, &m_embed, &m_down1, &m_down2, &m_sibling];
        let entries = vec![
            mk_entry("Dep.Pure", 1, false),
            mk_entry("Dep.Embed", 2, true),
            mk_entry("Dep.Down1", 3, false),
            mk_entry("Dep.Down2", 4, false),
            mk_entry("Dep.Sibling", 5, false),
        ];
        assert_eq!(super::portable_pack_indices(&deps, &entries), vec![0, 4]);
    }

    #[test]
    fn cli_lean_parses_dash_d_forms_and_rejects_malformed() {
        let mut opts = super::CliOptions::default();
        let args: Vec<String> = [
            "-DmaxHeartbeats=20000",
            "-D",
            "pp.all=true",
            "Dependencies.lean",
            "-Dtrace.profiler.output=a=b.json",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let mut i = 0;
        let (pos, after_dd, defs) = opts.parse_all_for_lean(&args, &mut i).unwrap();
        assert_eq!(pos, vec!["Dependencies.lean"]);
        assert!(after_dd.is_empty());
        assert_eq!(
            defs,
            vec![
                ("maxHeartbeats".to_string(), "20000".to_string()),
                ("pp.all".to_string(), "true".to_string()),
                ("trace.profiler.output".to_string(), "a=b.json".to_string()),
            ]
        );

        // Missing '=' matches stock Lean's diagnostic.
        let mut opts = super::CliOptions::default();
        let bad: Vec<String> = ["-Dfoo", "Dependencies.lean"].into_iter().map(String::from).collect();
        let mut i = 0;
        let err = opts.parse_all_for_lean(&bad, &mut i).unwrap_err();
        assert_eq!(err, "invalid -D parameter, argument must contain '='");

        // Missing value after `-D`.
        let mut opts = super::CliOptions::default();
        let bad: Vec<String> = ["-D"].into_iter().map(String::from).collect();
        let mut i = 0;
        assert!(opts.parse_all_for_lean(&bad, &mut i).unwrap_err().contains("-D"));

        // Non-lean subcommands still reject `-D`.
        let mut opts = super::CliOptions::default();
        let non_lean: Vec<String> = ["-DmaxHeartbeats=20000"].into_iter().map(String::from).collect();
        let mut i = 0;
        assert!(opts.parse_one(&non_lean, &mut i).unwrap_err().contains("unknown option"));

        // Shim parser handles `-D` before/after FILE and rejects malformed `-D`.
        let shim: Vec<String> = ["-DmaxHeartbeats=20000", "-D", "autoImplicit=false", "Foo.lean"]
            .into_iter()
            .map(String::from)
            .collect();
        assert_eq!(
            super::parse_lean_shim_file_args(&shim).unwrap(),
            Some((
                vec![
                    ("maxHeartbeats".to_string(), "20000".to_string()),
                    ("autoImplicit".to_string(), "false".to_string()),
                ],
                "Foo.lean".to_string()
            ))
        );
        let shim_bad: Vec<String> = ["-Dfoo", "Foo.lean"].into_iter().map(String::from).collect();
        assert_eq!(
            super::parse_lean_shim_file_args(&shim_bad).unwrap_err(),
            "invalid -D parameter, argument must contain '='"
        );
    }

    #[test]
    fn apply_cli_defines_isolates_cache_keys_and_excludes_overridden_deps() {
        let mk_mod = |name: &str, pkg: &str, imports: &[&str], settings: &str| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("{name}.lean")),
            package: Some(pkg.into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string(settings.into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let lake_settings = r#"[{"name":"weak.maxHeartbeats","value":20000,"frontend":true}]"#;
        let dep_base = mk_mod("Dep.Base", "dep", &[], lake_settings);
        let mut dep_override = mk_mod("Dep.Mid", "dep", &["Dep.Base"], lake_settings);
        let dep_downstream = mk_mod("Dep.Top", "dep", &["Dep.Mid"], lake_settings);
        let root_mod = mk_mod("Root", "app", &["Dep.Top"], lake_settings);

        let defines = vec![
            ("maxHeartbeats".to_string(), "12345".to_string()),
            ("weak.maxHeartbeats".to_string(), "bad".to_string()),
        ];
        crate::build::plan::apply_cli_defines(&mut dep_override, &defines);
        // Lake's raw settings stay untouched for phase-1/1.5 resolution in `options::prepare_import`.
        assert_eq!(dep_override.settings.get(), lake_settings);
        assert_eq!(dep_override.cli_defines, defines);

        let plan_default = super::Plan {
            root: Some("app".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Dep.Base", "dep", &[], lake_settings),
                mk_mod("Dep.Mid", "dep", &["Dep.Base"], lake_settings),
                mk_mod("Dep.Top", "dep", &["Dep.Mid"], lake_settings),
                mk_mod("Root", "app", &["Dep.Top"], lake_settings),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            native_files: None,
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let plan_override = super::Plan {
            root: Some("app".into()),
            targets: Vec::new(),
            modules: vec![dep_base, dep_override, dep_downstream, root_mod],
            env: Vec::new(),
            natives: Vec::new(),
            native_files: None,
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };

        // Plan::dependencies() excludes the overridden external module and any external module importing it.
        let def_deps: Vec<&str> = plan_default.dependencies().iter().map(|m| m.name.as_str()).collect();
        let ovr_deps: Vec<&str> = plan_override.dependencies().iter().map(|m| m.name.as_str()).collect();
        assert_eq!(def_deps, vec!["Dep.Base", "Dep.Mid", "Dep.Top"]);
        assert_eq!(ovr_deps, vec!["Dep.Base"]);

        // Untouched dependency settings are byte-for-byte identical; overridden target settings differ.
        let s_def = plan_default.settings();
        let s_ovr = plan_override.settings();
        assert_eq!(s_def["Dep.Base"].get(), s_ovr["Dep.Base"].get());
        assert_ne!(s_def["Dep.Mid"].get(), s_ovr["Dep.Mid"].get());
        assert!(!s_def["Dep.Mid"].get().contains("cliDefines"));
        assert!(s_ovr["Dep.Mid"].get().contains("cliDefines"));
    }

    #[test]
    fn lake_fresh_for_skips_cached_imports_when_target_is_stale_and_enforces_transitive_freshness() {
        let dir = super::TempDir::new("leap-lake-fresh");
        let ws = dir.path();
        std::fs::create_dir_all(ws.join("Pkg")).unwrap();
        std::fs::create_dir_all(ws.join(".lake/build/lib/lean/Pkg")).unwrap();
        std::fs::write(ws.join("lakefile.toml"), "name = \"pkg\"\n").unwrap();

        let write_traced = |mod_file: &str, source: &str, traced_source: &str| {
            let src_path = ws.join(format!("Pkg/{mod_file}.lean"));
            std::fs::write(&src_path, source).unwrap();
            let olean_path = ws.join(format!(".lake/build/lib/lean/Pkg/{mod_file}.olean"));
            std::fs::write(&olean_path, b"olean").unwrap();
            let hash = format!("{:016x}", lean_rt::verified::lake_hash(traced_source.as_bytes()));
            let trace = serde_json::json!({ "inputs": [[format!("Pkg/{mod_file}.lean"), hash]] });
            std::fs::write(olean_path.with_extension("trace"), trace.to_string()).unwrap();
            src_path
        };

        let dep_path = write_traced("Dep", "def dep := 1\n", "def dep := 1\n");
        let target_path = write_traced("Target", "import Pkg.Dep\ndef t := 2 -- edited\n", "import Pkg.Dep\ndef t := 1\n");
        let raw = serde_json::value::RawValue::from_string("[]".to_owned()).unwrap();
        let dep_mod = crate::build::plan::Module {
            name: "Pkg.Dep".into(),
            file: dep_path,
            package: Some("pkg".into()),
            module: false,
            imports: Vec::new(),
            settings: raw.clone(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let target_mod = crate::build::plan::Module {
            name: "Pkg.Target".into(),
            file: target_path,
            package: Some("pkg".into()),
            module: false,
            imports: vec![crate::build::plan::Import {
                module: "Pkg.Dep".into(),
                import_all: false,
                is_exported: true,
                is_meta: false,
            }],
            settings: raw,
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let all = [&dep_mod, &target_mod];

        // 1. All cached (`targets = []`): immediately empty.
        assert!(super::lake_fresh_for(&all, &[]).is_empty());
        // 2. Edited target (`source_traced` false): returns empty without requiring dep freshness.
        assert!(super::lake_fresh_for(&all, &[&target_mod]).is_empty());
        // 3. Target matches trace and dep matches trace: fresh.
        write_traced("Target", "import Pkg.Dep\ndef t := 2 -- edited\n", "import Pkg.Dep\ndef t := 2 -- edited\n");
        let fresh = super::lake_fresh_for(&all, &[&target_mod]);
        assert!(fresh.contains("Pkg.Target"));
        assert!(!fresh.contains("Pkg.Dep"));
        // 4. Target matches trace but cached dep is stale: transitive check disqualifies target.
        write_traced("Dep", "def dep := 999\n", "def dep := 1\n");
        assert!(super::lake_fresh_for(&all, &[&target_mod]).is_empty());
    }

    #[test]
    fn optimistic_native_fingerprints_marks_pending_inline_natives_none() {
        let raw = serde_json::value::RawValue::from_string("[]".to_owned()).unwrap();
        let mk_mod = |name: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("/tmp/{name}.lean")),
            package: Some("pkg".into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: raw.clone(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let plan = crate::build::plan::Plan {
            root: Some("pkg".into()),
            targets: Vec::new(),
            modules: vec![mk_mod("PW", &[]), mk_mod("Mathlib.Foo", &["PW"])],
            env: Vec::new(),
            natives: vec![crate::build::plan::Natives {
                package: "pw".into(),
                library: "PW".into(),
                modules: vec!["PW".into()],
                standalone: None,
            }],
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let empty_verified = rustc_hash::FxHashSet::default();
        // Without inline natives sent, pending native stays unverified (`u:`).
        let pessimistic = super::optimistic_native_fingerprints(&plan, &[], &empty_verified, false);
        assert!(pessimistic["Mathlib.Foo"].starts_with("u:"), "got {}", pessimistic["Mathlib.Foo"]);
        // With inline natives sent on a cold workspace (empty avail_natives), pending native resolves to the
        // exact same verified fingerprint as an explicit no-link `NativeFile { file: None }`.
        let optimistic = super::optimistic_native_fingerprints(&plan, &[], &empty_verified, true);
        let mut verified_pw = rustc_hash::FxHashSet::default();
        verified_pw.insert(("pw".into(), "PW".into()));
        let explicit_none = vec![crate::build::plan::NativeFile {
            package: "pw".into(),
            library: "PW".into(),
            modules: vec!["PW".into()],
            file: None,
            hash: String::new(),
            inputs: Vec::new(),
        }];
        let expected = plan.native_fingerprints(&explicit_none, &verified_pw);
        assert!(optimistic["Mathlib.Foo"].starts_with("v:"), "got {}", optimistic["Mathlib.Foo"]);
        assert_eq!(optimistic["Mathlib.Foo"], expected["Mathlib.Foo"]);
    }

    #[test]
    fn apply_raw_lean_clears_lake_setup_and_isolates_cache_and_deps() {
        let mk_mod = |name: &str, pkg: &str, imports: &[&str], settings: &str| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("{name}.lean")),
            package: Some(pkg.into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string(settings.into()).unwrap(),
            precompile: true,
            warnings: vec!["warning: lake setup warning".into()],
            olean: None,
            lean_args: vec!["-Dpp.all=true".into()],
            weak_lean_args: vec!["-Dpp.explicit=true".into()],
            server_options: Some(serde_json::value::RawValue::from_string(r#"[{"name":"pp.raw","value":true,"frontend":true}]"#.into()).unwrap()),
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let strict_settings = r#"[{"name":"maxHeartbeats","value":20000,"frontend":true},{"name":"warningAsError","value":true,"frontend":true}]"#;

        // 1. Empty Lake settings + no `-D`: rawLean still produces a disjoint cache key from LakeSetup
        //    and clears Lake lean_args/weak_lean_args/server_options.
        let mut root_default = mk_mod("Root", "app", &["Dep.Mid"], "[]");
        root_default.lean_args.clear();
        root_default.weak_lean_args.clear();
        root_default.server_options = None;
        let mut root_raw_empty = mk_mod("Root", "app", &["Dep.Mid"], "[]");
        crate::build::plan::apply_raw_lean(&mut root_raw_empty, &[]);
        assert!(root_raw_empty.raw_lean);
        assert!(root_raw_empty.skip_stock_olean);
        assert!(root_raw_empty.is_ad_hoc_override());
        assert_eq!(root_raw_empty.package.as_deref(), Some("app"));
        assert_eq!(root_raw_empty.settings.get(), "[]");
        assert!(!root_raw_empty.precompile);
        assert!(root_raw_empty.warnings.is_empty());
        assert!(root_raw_empty.lean_args.is_empty());
        assert!(root_raw_empty.weak_lean_args.is_empty());
        assert!(root_raw_empty.server_options.is_none());

        let plan_empty_def = super::Plan {
            root: Some("app".into()),
            targets: Vec::new(),
            modules: vec![root_default],
            env: Vec::new(),
            natives: Vec::new(),
            native_files: None,
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let plan_empty_raw = super::Plan {
            root: Some("app".into()),
            targets: Vec::new(),
            modules: vec![root_raw_empty],
            env: Vec::new(),
            natives: Vec::new(),
            native_files: None,
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let sd = plan_empty_def.settings();
        let sr = plan_empty_raw.settings();
        assert_ne!(sd["Root"].get(), sr["Root"].get());
        let sr_val: serde_json::Value = serde_json::from_str(sr["Root"].get()).unwrap();
        assert_eq!(sr_val["rawLean"], serde_json::Value::Bool(true));
        assert_eq!(sr_val["package"], serde_json::Value::Null);
        assert_eq!(sr_val["precompile"], serde_json::Value::Bool(false));
        assert_eq!(sr_val["settings"], serde_json::json!([]));
        assert!(sr_val.get("cliDefines").is_none());

        // 2. Strict workspace + rawLean on external dep target with explicit `-D`:
        //    clears target Lake setup, preserves Dep.Base Lake setup, excludes Dep.Mid & Dep.Top from dependencies().
        let dep_base = mk_mod("Dep.Base", "dep", &[], strict_settings);
        let mut dep_raw = mk_mod("Dep.Mid", "dep", &["Dep.Base"], strict_settings);
        let dep_top = mk_mod("Dep.Top", "dep", &["Dep.Mid"], strict_settings);
        let defines = vec![
            ("maxHeartbeats".to_string(), "20000".to_string()),
            ("warningAsError".to_string(), "true".to_string()),
        ];
        crate::build::plan::apply_raw_lean(&mut dep_raw, &defines);
        assert_eq!(dep_raw.settings.get(), "[]");
        assert!(!dep_raw.precompile);
        assert!(dep_raw.warnings.is_empty());
        assert_eq!(dep_raw.cli_defines, defines);
        assert_eq!(dep_raw.package.as_deref(), Some("dep"));

        let plan_dep_raw = super::Plan {
            root: Some("app".into()),
            targets: Vec::new(),
            modules: vec![dep_base, dep_raw, dep_top],
            env: Vec::new(),
            natives: Vec::new(),
            native_files: None,
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let deps: Vec<&str> = plan_dep_raw.dependencies().iter().map(|m| m.name.as_str()).collect();
        assert_eq!(deps, vec!["Dep.Base"]);
        let s_dep = plan_dep_raw.settings();
        let base_val: serde_json::Value = serde_json::from_str(s_dep["Dep.Base"].get()).unwrap();
        assert_eq!(base_val["package"], serde_json::json!("dep"));
        assert!(base_val.get("rawLean").is_none());
        let mid_val: serde_json::Value = serde_json::from_str(s_dep["Dep.Mid"].get()).unwrap();
        assert_eq!(mid_val["rawLean"], serde_json::Value::Bool(true));
        assert_eq!(mid_val["package"], serde_json::Value::Null);
        assert_eq!(mid_val["settings"], serde_json::json!([]));
        assert_eq!(mid_val["cliDefines"], serde_json::json!([["maxHeartbeats", "20000"], ["warningAsError", "true"]]));
    }

    #[test]
    fn transitive_module_closure_and_replay_deps_filter() {
        let mk_mod = |name: &str, pkg: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("{name}.lean")),
            package: Some(pkg.into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let plan = super::Plan {
            root: Some("app".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Ext.WarnA", "ext", &[]),
                mk_mod("Ext.CleanB", "ext", &[]),
                mk_mod("App.UsesA", "app", &["Ext.WarnA"]),
                mk_mod("App.UsesB", "app", &["Ext.CleanB"]),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            native_files: None,
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let closure_a = super::transitive_module_closure(&plan, &["App.UsesA".into()]);
        assert!(closure_a.contains("App.UsesA"));
        assert!(closure_a.contains("Ext.WarnA"));
        assert!(!closure_a.contains("Ext.CleanB"));
        assert!(!closure_a.contains("App.UsesB"));

        let closure_b = super::transitive_module_closure(&plan, &["App.UsesB".into()]);
        assert!(closure_b.contains("App.UsesB"));
        assert!(closure_b.contains("Ext.CleanB"));
        assert!(!closure_b.contains("Ext.WarnA"));

        // Verify emit_status_row_to_writers honors replay_deps, fail_level (--wfail), and RawLean
        // stock stdout/stderr formatting using captured buffers.
        let files: rustc_hash::FxHashMap<&str, &std::path::Path> =
            plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
        let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = Default::default();
        let warn_msg = "1:14-1:15: warning: Variable name `x` is not explicitly referenced.\n";
        let err_msg = "1:0-1:3: error(lean.unknownIdentifier): Unknown identifier `bad`\n";
        let row_warn_cached = serde_json::json!({"module": "Ext.WarnA", "status": "built", "cached": true});
        let row_warn_fresh = serde_json::json!({"module": "Ext.WarnA", "status": "built", "cached": false});
        let req_a = vec!["App.UsesA".to_owned()];
        let req_b = vec!["App.UsesB".to_owned()];
        // The build can report modules outside the requested closure, while a cached prefix
        // has already reported some of the closure. Keep only the intersection.
        let mut streamed = files.clone();
        streamed.remove("Ext.WarnA");
        let filtered = super::ReportScope::new(&plan, &req_a, None).for_stream(&streamed);
        assert_eq!(filtered.needed.len(), 1);
        assert!(filtered.needed.contains("App.UsesA"));
        let scope_a = super::ReportScope::new(&plan, &req_a, None).for_stream(&files);
        let scope_b = super::ReportScope::new(&plan, &req_b, None);
        let scope_a_raw = super::ReportScope::new(&plan, &req_a, Some("./App/UsesA.lean"));
        let scope_b_raw = super::ReportScope::new(&plan, &req_b, Some("/tmp/App/UsesB.lean"));
        let emit_captured = |row, msg, idx, total, cfg, is_deps, scope| -> (Vec<String>, String, String) {
            let mut out_buf = Vec::new();
            let mut err_buf = Vec::new();
            let res = super::emit_status_row_to_writers(
                std::path::Path::new("."), &files, &plan_warnings, row, msg, idx, total, cfg, is_deps, scope, &mut out_buf, &mut err_buf,
            );
            (
                res,
                String::from_utf8(out_buf).expect("utf-8 stdout"),
                String::from_utf8(err_buf).expect("utf-8 stderr"),
            )
        };

        // LakeSetup / leap build with default fail_level (Error): in-closure warning replayed on stderr, does not fail.
        let mut opts_default = super::CliOptions::default();
        opts_default.verbosity = super::Verbosity::Quiet;
        let cfg_default = super::BuildCfg::new(super::LogStream::Other, &opts_default);
        assert!(cfg_default.replay_deps);
        let (failed, out, err) = emit_captured(&row_warn_cached, warn_msg, 1, 2, cfg_default, false, &scope_a);
        assert!(failed.is_empty(), "got: {failed:?}");
        assert!(out.is_empty());
        assert!(err.contains("Replayed Ext.WarnA") && err.contains("Variable name `x`"), "got: {err}");

        // LakeSetup / leap build with --wfail (fail_level = Warning): in-closure warning fails `App.UsesA`.
        let mut opts_wfail = super::CliOptions::default();
        opts_wfail.fail_level = super::LogLevel::Warning;
        opts_wfail.verbosity = super::Verbosity::Quiet;
        let cfg_wfail = super::BuildCfg::new(super::LogStream::Other, &opts_wfail);
        let (failed, _out, err) = emit_captured(&row_warn_cached, warn_msg, 1, 2, cfg_wfail, false, &scope_a);
        assert_eq!(failed, ["Ext.WarnA"]);
        assert!(err.contains("Replayed Ext.WarnA"), "got: {err}");

        // Lake's `irArts` job of a module consumes its import info too: the import info's warning is reported under
        // the module's job and again under `Ran M:irArts`.
        let import_warning = vec!["warning: Ext/WarnA.lean: imports `A` from package `a`, which is designed for use with the module system; consider adding `module` to the start of this file".to_owned()];
        let warned: rustc_hash::FxHashMap<&str, &[String]> = [("Ext.WarnA", import_warning.as_slice())].into_iter().collect();
        for row in [&row_warn_fresh, &row_warn_cached] {
            let (mut out_buf, mut err_buf) = (Vec::new(), Vec::new());
            super::emit_status_row_to_writers(
                std::path::Path::new("."), &files, &warned, row, "", 1, 2, cfg_default, false, &scope_a, &mut out_buf, &mut err_buf,
            );
            let err = String::from_utf8(err_buf).expect("utf-8 stderr");
            assert_eq!(err.matches("designed for use with the module system").count(), 2, "got: {err}");
            let job = err.find(" Ext.WarnA").expect("the module's job");
            let ir_arts = err.find("Ran Ext.WarnA:irArts").expect("the irArts job");
            assert!(job < ir_arts, "got: {err}");
        }
        // Under `--wfail` the `irArts` job fails on its own.
        let mut cfg_wfail_plain = cfg_wfail;
        cfg_wfail_plain.use_ansi = false;
        let (mut out_buf, mut err_buf) = (Vec::new(), Vec::new());
        let failed = super::emit_status_row_to_writers(
            std::path::Path::new("."), &files, &warned, &row_warn_fresh, "", 1, 2, cfg_wfail_plain, false, &scope_a, &mut out_buf, &mut err_buf,
        );
        assert_eq!(failed, ["Ext.WarnA", "Ext.WarnA:irArts"]);
        let err = String::from_utf8(err_buf).expect("utf-8 stderr");
        assert!(err.contains("⚠ [1/2] Running Ext.WarnA:irArts\n"), "got: {err}");
        // A module requested only as `M:olean` / `M:elabArts`, and imported by no module of the build, has no `irArts` job.
        let elab_only_plan = super::Plan { elab_only_targets: vec!["Ext.WarnA".to_owned()], ..plan.clone() };
        for (requested, has_ir_arts) in [(vec!["Ext.WarnA".to_owned()], false), (vec!["Ext.WarnA".to_owned(), "App.UsesA".to_owned()], true)] {
            let scope = super::ReportScope::new(&elab_only_plan, &requested, None);
            let (mut out_buf, mut err_buf) = (Vec::new(), Vec::new());
            super::emit_status_row_to_writers(
                std::path::Path::new("."), &files, &warned, &row_warn_fresh, "", 1, 2, cfg_default, false, &scope, &mut out_buf, &mut err_buf,
            );
            let err = String::from_utf8(err_buf).expect("utf-8 stderr");
            assert_eq!(err.contains("Ext.WarnA:irArts"), has_ir_arts, "got: {err}");
        }
        // Verbose builds show the `irArts` job without output too.
        let mut opts_verbose = super::CliOptions::default();
        opts_verbose.verbosity = super::Verbosity::Verbose;
        let mut cfg_verbose = super::BuildCfg::new(super::LogStream::Other, &opts_verbose);
        cfg_verbose.use_ansi = false;
        let row_clean = serde_json::json!({"module": "Ext.WarnA", "status": "built", "cached": false});
        let (failed, _out, err) = emit_captured(&row_clean, "", 1, 2, cfg_verbose, false, &scope_a);
        assert!(failed.is_empty(), "got: {failed:?}");
        assert!(err.contains("✔ [1/2] Ran Ext.WarnA:irArts\n"), "got: {err}");
        // When the module's job fails, its `irArts` job logs nothing.
        let row_failed = serde_json::json!({"module": "Ext.WarnA", "status": "failed", "cached": false});
        let (mut out_buf, mut err_buf) = (Vec::new(), Vec::new());
        let failed = super::emit_status_row_to_writers(
            std::path::Path::new("."), &files, &warned, &row_failed, err_msg, 1, 2, cfg_verbose, false, &scope_a, &mut out_buf, &mut err_buf,
        );
        assert_eq!(failed, ["Ext.WarnA"]);
        let err = String::from_utf8(err_buf).expect("utf-8 stderr");
        assert!(err.ends_with("✔ [1/2] Ran Ext.WarnA:irArts\n"), "got: {err}");
        assert_eq!(err.matches("designed for use with the module system").count(), 1, "got: {err}");
        // A blocked importer's jobs show only in verbose progress, with nothing logged.
        let row_blocked = serde_json::json!({"module": "App.UsesA", "status": "blocked", "cached": false});
        let (failed, _out, err) = emit_captured(&row_blocked, "", 2, 2, cfg_verbose, false, &scope_a);
        assert!(failed.is_empty(), "got: {failed:?}");
        assert_eq!(err, "✔ [2/2] Ran App.UsesA\n✔ [2/2] Ran App.UsesA:irArts\n");
        let (failed, _out, err) = emit_captured(&row_blocked, "", 2, 2, cfg_default, false, &scope_a);
        assert!(failed.is_empty() && err.is_empty(), "got: {failed:?} {err}");
        // Its log holds its import info's warnings, logged before its imports failed.
        let row_blocked_warned = serde_json::json!({"module": "Ext.WarnA", "status": "blocked", "cached": false});
        let (mut out_buf, mut err_buf) = (Vec::new(), Vec::new());
        let failed = super::emit_status_row_to_writers(
            std::path::Path::new("."), &files, &warned, &row_blocked_warned, "", 1, 2, cfg_wfail_plain, false, &scope_a, &mut out_buf, &mut err_buf,
        );
        assert_eq!(failed, ["Ext.WarnA"]);
        let err = String::from_utf8(err_buf).expect("utf-8 stderr");
        assert!(err.starts_with("⚠ [1/2] Running Ext.WarnA\nwarning: "), "got: {err}");
        assert_eq!(err.matches("designed for use with the module system").count(), 1, "got: {err}");

        // Unrelated scheduled-only dependency (`Ext.WarnA` during dep-miss build of `App.UsesB`):
        // must NEVER fail `--wfail` or leak into raw lean whether cached or fresh.
        let (failed, out, err) = emit_captured(&row_warn_cached, warn_msg, 1, 3, cfg_wfail, true, &scope_b);
        assert!(failed.is_empty(), "got: {failed:?}");
        assert!(out.is_empty() && err.is_empty(), "unrelated dep must not emit output: {out}{err}");
        let (failed, out, err) = emit_captured(&row_warn_fresh, warn_msg, 1, 3, cfg_wfail, true, &scope_b);
        assert!(failed.is_empty(), "got: {failed:?}");
        assert!(out.is_empty() && err.is_empty(), "unrelated fresh dep must not emit output: {out}{err}");

        // RawLean: suppresses both cached and fresh non-error dependency output on stdout and stderr,
        // writes stock-formatted target messages to stdout with empty stderr, and reports dep compile errors on stderr.
        let mut cfg_raw = cfg_wfail;
        cfg_raw.replay_deps = false;
        cfg_raw.use_ansi = false;
        cfg_raw.output = super::OutputMode::RawLean { include_end_pos: false };
        let (failed, out, err) = emit_captured(&row_warn_cached, warn_msg, 1, 2, cfg_raw, false, &scope_a_raw);
        assert!(failed.is_empty(), "got: {failed:?}");
        assert!(out.is_empty() && err.is_empty(), "raw lean must suppress cached dep warning: out={out} err={err}");
        let (failed, out, err) = emit_captured(&row_warn_fresh, warn_msg, 1, 2, cfg_raw, true, &scope_a_raw);
        assert!(failed.is_empty(), "got: {failed:?}");
        assert!(out.is_empty() && err.is_empty(), "raw lean must suppress fresh dep warning: out={out} err={err}");
        // RawLean still fails on in-closure dependency compile errors (reported on stderr, stdout clean).
        let row_dep_err = serde_json::json!({"module": "Ext.CleanB", "status": "failed", "cached": false});
        let (failed, out, err) = emit_captured(&row_dep_err, err_msg, 1, 2, cfg_raw, true, &scope_b_raw);
        assert_eq!(failed, ["Ext.CleanB"]);
        assert!(out.is_empty(), "dep error must not pollute stdout: {out}");
        assert_eq!(err, "Ext.CleanB.lean:1:0: error(lean.unknownIdentifier): Unknown identifier `bad`\n");
        // Target warning & error in RawLean: stock format on stdout using raw_target_file, empty stderr, no Lake banner.
        let target_row = serde_json::json!({"module": "App.UsesA", "status": "built", "cached": true});
        let (failed, out, err) = emit_captured(&target_row, warn_msg, 1, 1, cfg_raw, false, &scope_a_raw);
        assert_eq!(failed, ["App.UsesA"]);
        assert_eq!(out, "./App/UsesA.lean:1:14: warning: Variable name `x` is not explicitly referenced.\n");
        assert!(err.is_empty(), "expected empty stderr, got: {err}");
        let target_err_row = serde_json::json!({"module": "App.UsesB", "status": "failed", "cached": false});
        let (failed, out, err) = emit_captured(&target_err_row, err_msg, 2, 2, cfg_raw, true, &scope_b_raw);
        assert_eq!(failed, ["App.UsesB"]);
        assert_eq!(out, "/tmp/App/UsesB.lean:1:0: error(lean.unknownIdentifier): Unknown identifier `bad`\n");
        assert!(err.is_empty(), "expected empty stderr, got: {err}");
        // RawLean info + multiline + trailing newline + include_end_pos formatting.
        let mixed = concat!(
            "474:0-474:12: info: EXPORT\tfoo\tbar\n",
            "475:0-475:10: info:   leading_spaces  \n",
            "476:0-476:10: info: trailing_nl\n\n",
            "477:0-477:5: warning: line1\nline2\n",
            "478:12-478:20: error(my.err): boom\n",
        );
        let raw_no_end = super::raw_lean_messages(mixed, "Pkg/Test.lean", false);
        let joined_no_end: String = raw_no_end.into_iter().map(|(_, s)| s).collect();
        assert_eq!(
            joined_no_end,
            concat!(
                "EXPORT\tfoo\tbar\n",
                "  leading_spaces  \n",
                "trailing_nl\n",
                "Pkg/Test.lean:477:0: warning: line1\nline2\n",
                "Pkg/Test.lean:478:12: error(my.err): boom\n",
            )
        );
        let raw_with_end = super::raw_lean_messages(mixed, "Pkg/Test.lean", true);
        let joined_with_end: String = raw_with_end.into_iter().map(|(_, s)| s).collect();
        assert_eq!(
            joined_with_end,
            concat!(
                "EXPORT\tfoo\tbar\n",
                "  leading_spaces  \n",
                "trailing_nl\n",
                "Pkg/Test.lean:477:0-477:5: warning: line1\nline2\n",
                "Pkg/Test.lean:478:12-478:20: error(my.err): boom\n",
            )
        );
    }

    #[test]
    fn restrict_plan_to_module_drops_custom_targets_unrelated_natives_and_exes() {
        let mk_mod = |name: &str, pkg: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("{name}.lean")),
            package: Some(pkg.into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: true,
        };
        let mut plan = super::Plan {
            root: Some("app".into()),
            targets: vec![
                crate::build::plan::Target {
                    target: "myexe".into(),
                    modules: vec!["A".into()],
                    exe: Some(crate::build::plan::Exe { root: "A".into(), file: "/tmp/myexe".into() }),
                },
                crate::build::plan::Target {
                    target: "auditModules".into(),
                    modules: Vec::new(),
                    exe: None,
                },
            ],
            modules: vec![
                mk_mod("UsedNat", "app", &[]),
                mk_mod("A", "app", &["UsedNat"]),
                mk_mod("UnusedNat", "app", &[]),
                mk_mod("B", "app", &["UnusedNat"]),
            ],
            env: Vec::new(),
            natives: vec![
                crate::build::plan::Natives {
                    package: "app".into(),
                    library: "UsedNatLib".into(),
                    modules: vec!["UsedNat".into(), "UnusedNat".into()],
                    standalone: None,
                },
                crate::build::plan::Natives {
                    package: "app".into(),
                    library: "UnusedNatLib".into(),
                    modules: vec!["UnusedNat".into()],
                    standalone: None,
                },
            ],
            leap_only: false,
            olean_only: false,
            custom_targets: vec![crate::build::plan::CustomTarget {
                package: "app".into(),
                target: "auditModules".into(),
            }],
            elab_only_targets: vec!["UsedNat".into()],
            native_files: Some(Vec::new()),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };

        super::restrict_plan_to_module(&mut plan, "A", true);
        let mods: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(mods, vec!["UsedNat", "A"]);
        assert!(plan.custom_targets.is_empty(), "unrelated custom targets must be cleared");
        assert!(plan.elab_only_targets.is_empty(), "the requested facets must be cleared");
        assert!(plan.native_files.is_none(), "stale embedded native_files must be cleared");
        assert_eq!(plan.targets.len(), 1);
        assert_eq!(plan.targets[0].target, "A");
        assert_eq!(plan.targets[0].modules, vec!["A"]);
        assert!(plan.targets[0].exe.is_none());
        assert_eq!(plan.natives.len(), 1, "unrelated native library must be dropped");
        assert_eq!(plan.natives[0].library, "UsedNatLib");
        assert_eq!(plan.natives[0].modules, vec!["UsedNat"]);
    }

    #[test]
    fn try_cached_lsp_plan_reuses_srcdir_cross_target_and_default_plans() {
        let root = std::env::temp_dir().join(format!("leap-lsp-plan-cache-{}", super::unique_suffix()));
        let _ = std::fs::remove_dir_all(&root);
        let plans_dir = root.join("plans");
        let ws_dir = root.join("ws");
        let layered_file = ws_dir.join("layered/Layered/Foo.lean");
        let unowned_file = ws_dir.join("Scratch.lean");
        std::fs::create_dir_all(layered_file.parent().unwrap()).unwrap();
        std::fs::write(&layered_file, "import Init
").unwrap();
        std::fs::write(&unowned_file, "import Init
").unwrap();

        let resolver = root.join("resolver");
        let leap = root.join("leap-elab");
        let prefix = root.join("toolchain");
        let ctx = crate::build::plan_cache::context_key(&resolver, &leap, &ws_dir, &prefix);

        let mk_plan = |by_src_owner: bool| super::Plan {
            root: Some("app".into()),
            targets: vec![crate::build::plan::Target {
                target: "Layered.Foo".into(),
                modules: vec!["Layered.Foo".into()],
                exe: None,
            }],
            modules: vec![crate::build::plan::Module {
                name: "Layered.Foo".into(),
                file: layered_file.clone(),
                package: Some("app".into()),
                module: false,
                imports: Vec::new(),
                settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
                precompile: false,
                warnings: Vec::new(),
                olean: None,
                lean_args: Vec::new(),
                weak_lean_args: Vec::new(),
                server_options: None,
                skip_stock_olean: false,
                cli_defines: Vec::new(),
                raw_lean: false,
                by_src_owner,
            }],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };

        let mut obs = lean_rt::prims::io::Observed::default();
        obs.read.insert(layered_file.clone());
        let target_key = crate::build::plan_cache::key(
            &resolver, &leap, &ws_dir, &prefix, &[String::from("Layered.Foo")],
        );
        let plan_non_owner = serde_json::to_vec(&mk_plan(false)).unwrap();
        assert!(crate::build::plan_cache::store_bytes_in_context(
            &plans_dir.join(&target_key), Some(&ctx), &plan_non_owner, &[layered_file.clone()], &obs, &[],
        ));
        let spec = layered_file.display().to_string();
        // Non-owner plan must not match cross-target lookup.
        let (matched, def) = super::try_cached_lsp_plan_in(
            &plans_dir, &resolver, &leap, &ws_dir, &prefix, &layered_file, &spec, &[],
        );
        assert!(matched.is_none() && def.is_none());

        // Cross-target `leap build Layered.Foo` plan with `by_src_owner = true` hits for `layered/Layered/Foo.lean`.
        let plan_owner = serde_json::to_vec(&mk_plan(true)).unwrap();
        assert!(crate::build::plan_cache::store_bytes_in_context(
            &plans_dir.join(&target_key), Some(&ctx), &plan_owner, &[layered_file.clone()], &obs, &[],
        ));
        let (matched, _) = super::try_cached_lsp_plan_in(
            &plans_dir, &resolver, &leap, &ws_dir, &prefix, &layered_file, &spec, &[],
        );
        assert_eq!(matched.expect("cross-target srcDir cache hit").modules[0].name, "Layered.Foo");

        // Unowned file returns cached default plan as fallback without matching as owned.
        let default_key = crate::build::plan_cache::key(&resolver, &leap, &ws_dir, &prefix, &[]);
        assert!(crate::build::plan_cache::store_bytes_in_context(
            &plans_dir.join(&default_key), Some(&ctx), &plan_owner, &[layered_file.clone()], &obs, &[],
        ));
        let unowned_spec = unowned_file.display().to_string();
        let (matched, def) = super::try_cached_lsp_plan_in(
            &plans_dir, &resolver, &leap, &ws_dir, &prefix, &unowned_file, &unowned_spec, &[],
        );
        assert!(matched.is_none());
        assert!(def.is_some());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn ws_prefix_set_create_reuse_reject_and_preserve_digests() {
        use crate::artifact::{Header, Origin, Section};
        use crate::build::deps::{DependencySet, WsSetMeta};
        use crate::build::interface::{SelfDigests, dep_set_digests};
        use crate::build::user_cache::Entry;

        let dir = std::env::temp_dir().join(format!("leap-ws-set-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let base_dir = dir.join("base");
        crate::build::deps::empty(&head, &parse, &base_dir);
        let base = DependencySet::load(&base_dir);
        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();
        let ws_root = dir.join("ws-sets");

        let make_art = |module: &str, payload: &[u8], origin: Origin| -> crate::artifact::Hash {
            let header = Header { module: module.into(), origin, base: [0; 32], direct: Vec::new() };
            crate::artifact::store(&store, &header, &[], &[(Section::Module, payload)]).unwrap()
        };
        let mk_entry = |artifact: crate::artifact::Hash, sd: Option<SelfDigests>| Entry {
            artifact,
            messages: String::new(),
            reads: Vec::new(),
            missing_reads: Vec::new(),
            stock_files: Vec::new(),
            path_dependent: false,
            has_external_abs: false,
            stand_in: None,
            self_digests: sd,
        };

        let sd_a = SelfDigests {
            pub_hash: [1; 32],
            kernel_pub_hash: [4; 32],
            meta_hash: [2; 32],
            all_hash: [3; 32],
        };
        let h_a = make_art("Ws.A", b"a1", Origin::Built);
        let h_b = make_art("Ws.B", b"b1", Origin::Built);
        let h_c = make_art("Ws.C", b"c1", Origin::Built);
        let h_d = make_art("Ws.D", b"d1", Origin::StandIn);
        let e_a = mk_entry(h_a, Some(sd_a));
        let e_b = mk_entry(h_b, None);
        let e_c = mk_entry(h_c, None);
        let e_d = mk_entry(h_d, None);

        // 1. Create a new ws-set over 4 exact hits.
        let ws_a = [0xAA; 32];
        let ws_b = [0xBB; 32];
        let hits = vec![("Ws.A", &e_a), ("Ws.B", &e_b), ("Ws.C", &e_c), ("Ws.D", &e_d)];
        let base_view = crate::build::deps::SetView::Full(&base);
        let sel1 = super::select_or_create_ws_prefix_set_in(&ws_root, ws_a, base_view, &store, &hits, false, 2)
            .expect("create ws-set");
        assert_eq!(sel1.covered.len(), 4);
        assert_eq!(sel1.stand_in.get("Ws.D"), Some(&true));
        assert_eq!(sel1.stand_in.get("Ws.A"), Some(&false));
        let meta = WsSetMeta::read(&sel1.dir).expect("ws-meta.bin");
        assert_eq!(meta.modules.len(), 4);
        assert_eq!(meta.workspace, ws_a);
        // dep_set_digests preserves real SelfDigests from ws-meta.bin instead of opaque artifact hashes.
        let loaded = DependencySet::load(&sel1.dir);
        let digests = dep_set_digests(&loaded);
        assert_eq!(digests[0].self_d, sd_a);
        assert_eq!(digests[1].self_d, SelfDigests::opaque(h_b));

        // 2. Sibling build with only 3 of 4 modules rejects superset sel1 (must not leak Ws.D) and creates a clean ws-set.
        let hits2 = vec![("Ws.A", &e_a), ("Ws.B", &e_b), ("Ws.C", &e_c)];
        let sel2 = super::select_or_create_ws_prefix_set_in(&ws_root, ws_a, base_view, &store, &hits2, false, 2)
            .expect("create subset-clean ws-set");
        assert_ne!(sel2.dir, sel1.dir);
        assert_eq!(sel2.covered.len(), 3);
        assert!(!sel2.covered.contains("Ws.D"));

        // 3. A build whose prefix is a superset of sel2 (>=75% covered) can reuse subset sel2 cleanly.
        let h_e = make_art("Ws.E", b"e1", Origin::Built);
        let e_e = mk_entry(h_e, None);
        let hits3 = vec![("Ws.A", &e_a), ("Ws.B", &e_b), ("Ws.C", &e_c), ("Ws.E", &e_e)];
        let sel3 = super::select_or_create_ws_prefix_set_in(&ws_root, ws_a, base_view, &store, &hits3, false, 2)
            .expect("reuse subset ws-set");
        assert_eq!(sel3.dir, sel2.dir);
        assert_eq!(sel3.covered.len(), 3);

        // 4. `--no-olean` rejects sel1 (contains stand-in Ws.D) and reuses sel2 (all leap-built).
        let sel4 = super::select_or_create_ws_prefix_set_in(&ws_root, ws_a, base_view, &store, &hits2, true, 2)
            .expect("reuse non-stand-in ws-set under --no-olean");
        assert_eq!(sel4.dir, sel2.dir);

        // 5. Interrupted retirement (`<hex>.stale.<pid>.<seq>` with empty `artifacts/` but intact metadata)
        //    is never selected and is cleaned up during pruning once unleased.
        let stale_root = dir.join("ws-sets-stale");
        let sel_stale_src = super::select_or_create_ws_prefix_set_in(&stale_root, ws_a, base_view, &store, &hits, false, 2)
            .expect("create ws-set for interrupted-retirement test");
        let stale_orig_dir = sel_stale_src.dir.clone();
        drop(sel_stale_src);
        let stale_dir = stale_orig_dir.with_file_name(format!(
            "{}.stale.99999.0",
            stale_orig_dir.file_name().unwrap().to_string_lossy()
        ));
        std::fs::rename(&stale_orig_dir, &stale_dir).unwrap();
        for entry in std::fs::read_dir(stale_dir.join("artifacts")).unwrap().flatten() {
            let _ = std::fs::remove_file(entry.path());
        }
        assert!(DependencySet::is_complete(&stale_dir), "interrupted retirement still looks structurally complete");
        let sel_after_stale = super::select_or_create_ws_prefix_set_in(&stale_root, ws_a, base_view, &store, &hits, false, 2)
            .expect("must ignore stale dir and recreate canonical ws-set");
        assert_ne!(sel_after_stale.dir, stale_dir);
        assert_eq!(sel_after_stale.dir, stale_orig_dir);
        assert!(!stale_dir.exists(), "pruning must finish removing interrupted .stale.* directory");
        drop(sel_after_stale);
        drop(sel1);
        drop(loaded);

        // 6. Common ancestor filter drops sibling modules not imported by every uncached target.
        let mk_mod = |name: &str, imps: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: dir.join(format!("{name}.lean")),
            package: None,
            module: false,
            imports: imps.iter().map(|i| crate::build::plan::Import { module: (*i).into(), import_all: false, is_exported: true, is_meta: false }).collect(),
            settings: serde_json::value::RawValue::from_string("{}".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let m_a = mk_mod("Ws.A", &[]);
        let m_b = mk_mod("Ws.B", &["Ws.A"]);
        let m_c = mk_mod("Ws.C", &["Ws.A"]); // sibling not imported by Ws.T1
        let m_t1 = mk_mod("Ws.T1", &["Ws.B"]);
        let m_t2 = mk_mod("Ws.T2", &["Ws.B", "Ws.C", "Ws.T1"]);
        let unbuilt = vec![&m_a, &m_b, &m_c, &m_t1, &m_t2];
        let uncached: rustc_hash::FxHashSet<&str> = ["Ws.T1", "Ws.T2"].into_iter().collect();
        let common = super::common_ws_prefix_hits(&unbuilt, &hits2, &uncached);
        let names: Vec<&str> = common.iter().map(|&(n, _)| n).collect();
        assert_eq!(names, vec!["Ws.A", "Ws.B"]);

        // 7. Per-workspace retention keeps a second workspace's set alive while trimming workspace A to 1.
        let h_f = make_art("Ws.F", b"f1", Origin::Built);
        let e_f = mk_entry(h_f, None);
        let hits_b = vec![("Ws.A", &e_a), ("Ws.F", &e_f)];
        let sel_b = super::select_or_create_ws_prefix_set_in(&ws_root, ws_b, base_view, &store, &hits_b, false, 2)
            .expect("create ws-b set");
        drop(sel3);
        drop(sel4);
        super::prune_ws_sets(&ws_root, 1, 4, Some(&sel2.dir));
        assert!(sel2.dir.is_dir(), "protected ws_a set must stay");
        assert!(sel_b.dir.is_dir(), "ws_b set must survive ws_a's per-workspace eviction");
        let remaining: Vec<_> = std::fs::read_dir(&ws_root)
            .unwrap()
            .flatten()
            .filter(|e| e.path().is_dir() && super::is_canonical_hex_key(&e.file_name().to_string_lossy()))
            .collect();
        assert_eq!(remaining.len(), 2, "only sel2 (ws_a) and sel_b (ws_b) should remain");

        // 8. Pruning respects an active reader lease on sel_b even when global_max = 1.
        super::prune_ws_sets(&ws_root, 1, 1, Some(&sel2.dir));
        assert!(sel_b.dir.is_dir(), "active reader lease must protect sel_b from pruning");
        drop(sel_b);
        super::prune_ws_sets(&ws_root, 1, 1, Some(&sel2.dir));
        assert!(!sel2.dir.parent().unwrap().read_dir().unwrap().flatten().any(|e| {
            e.path().is_dir() && e.path() != sel2.dir && super::is_canonical_hex_key(&e.file_name().to_string_lossy())
        }));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn pack_canonical_dependency_set_orders_and_reuses_partial_prefix() {
        use crate::artifact::{Header, Origin, Section};
        use crate::build::deps::DependencySet;
        let dir = std::env::temp_dir().join(format!("leap-partial-dep-set-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let base_dir = dir.join("base");
        crate::build::deps::empty(&head, &parse, &base_dir);
        let store = dir.join("store");
        let sets_root = dir.join("sets");
        std::fs::create_dir_all(&store).unwrap();
        let base = DependencySet::load(&base_dir);

        let make_art = |name: &str, body: &[u8]| -> crate::artifact::Hash {
            let header = Header { module: name.into(), origin: Origin::Built, base: [0; 32], direct: Vec::new() };
            let secs = [
                (Section::Kernel, body),
                (Section::Constants, &[][..]),
                (Section::Records, &[][..]),
                (Section::Module, &b"{\"renames\":[],\"recursion\":{},\"visibility\":{\"module\":false}}"[..]),
            ];
            crate::artifact::store(&store, &header, &[], &secs).unwrap()
        };
        let mk_entry = |artifact: crate::artifact::Hash, msg: &str| crate::build::user_cache::Entry {
            artifact,
            messages: msg.into(),
            reads: Vec::new(),
            missing_reads: Vec::new(),
            stock_files: Vec::new(),
            path_dependent: false,
            has_external_abs: false,
            stand_in: None,
            self_digests: None,
        };
        let mk_mod = |name: &str, imps: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: dir.join(format!("{name}.lean")),
            package: Some("mathlib".into()),
            module: false,
            imports: imps.iter().map(|i| crate::build::plan::Import { module: (*i).into(), import_all: false, is_exported: true, is_meta: false }).collect(),
            settings: serde_json::value::RawValue::from_string("{}".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };

        let h_a = make_art("Mathlib.A", b"a");
        let h_b = make_art("Mathlib.B", b"b");
        let h_c = make_art("Mathlib.C", b"c");
        let m_a = mk_mod("Mathlib.A", &[]);
        let m_b = mk_mod("Mathlib.B", &["Mathlib.A"]);
        let m_c = mk_mod("Mathlib.C", &[]);

        // Two different topological input orders for the same partial dependency subset must produce
        // the exact same canonical set directory, module order, and message order.
        let deps_1 = vec![&m_c, &m_a, &m_b];
        let entries_1 = vec![
            ("Mathlib.C".into(), [1; 32], mk_entry(h_c, "warn C\n")),
            ("Mathlib.A".into(), [2; 32], mk_entry(h_a, "warn A\n")),
            ("Mathlib.B".into(), [3; 32], mk_entry(h_b, "")),
        ];
        let packed_1 = super::pack_canonical_dependency_set_in(&sets_root, &base, &base_dir.join("head.jsonl"), &store, &deps_1, &entries_1);

        let deps_2 = vec![&m_a, &m_b, &m_c];
        let entries_2 = vec![
            ("Mathlib.A".into(), [2; 32], mk_entry(h_a, "warn A\n")),
            ("Mathlib.B".into(), [3; 32], mk_entry(h_b, "")),
            ("Mathlib.C".into(), [1; 32], mk_entry(h_c, "warn C\n")),
        ];
        let packed_2 = super::pack_canonical_dependency_set_in(&sets_root, &base, &base_dir.join("head.jsonl"), &store, &deps_2, &entries_2);

        assert_eq!(packed_1.dir, packed_2.dir, "canonical partial dependency set key must be order-independent");
        assert_eq!(packed_1.messages, vec![("Mathlib.A".into(), "warn A\n".into()), ("Mathlib.C".into(), "warn C\n".into())]);
        assert_eq!(packed_1.messages, packed_2.messages);
        let loaded = DependencySet::load(&packed_1.dir);
        let loaded_names: Vec<&str> = loaded.names().collect();
        assert_eq!(loaded_names, vec!["Mathlib.A", "Mathlib.B", "Mathlib.C"]);
        assert!(loaded.layers.is_some());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn strip_observed_prefix_rejects_escapes_and_symlinked_root() {
        let dir = std::env::temp_dir().join(format!("leap-strip-prefix-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let ws = dir.join("ws");
        let cfg = ws.join(".lake/leap/config");
        std::fs::create_dir_all(cfg.join("0")).unwrap();
        let lakefile = ws.join("lakefile.lean");
        let trace = cfg.join("0/lakefile.olean.trace");
        std::fs::write(&lakefile, "package t\n").unwrap();
        std::fs::write(&trace, "ok\n").unwrap();
        std::os::unix::fs::symlink(&lakefile, cfg.join("link-file")).unwrap();
        std::os::unix::fs::symlink(&ws, cfg.join("link-ws")).unwrap();

        let escape_dotdot = cfg.join("../../../ws/lakefile.lean");
        let link_file = cfg.join("link-file");
        let link_desc = cfg.join("link-ws/lakefile.lean");

        let mut obs = lean_rt::prims::io::Observed::default();
        for p in [&trace, &lakefile, &escape_dotdot, &link_file, &link_desc] {
            obs.read.insert(p.clone());
            obs.captured.changed_paths.insert(p.clone());
        }
        super::Workspace::strip_observed_prefix(&mut obs, &cfg);
        assert!(!obs.read.contains(&trace));
        assert!(!obs.captured.changed_paths.contains(&trace));
        for kept in [&lakefile, &escape_dotdot, &link_file, &link_desc] {
            assert!(obs.read.contains(kept), "must not strip {}", kept.display());
            assert!(obs.captured.changed_paths.contains(kept), "must not strip changed {}", kept.display());
        }

        // If the config directory itself is a symlink to the workspace root, nothing may be stripped.
        let sym_cfg = ws.join(".lake/leap/sym-config");
        std::os::unix::fs::symlink(&ws, &sym_cfg).unwrap();
        let mut obs_sym = lean_rt::prims::io::Observed::default();
        obs_sym.read.insert(lakefile.clone());
        obs_sym.read.insert(sym_cfg.join("lakefile.lean"));
        obs_sym.captured.changed_paths.insert(sym_cfg.join("lakefile.lean"));
        super::Workspace::strip_observed_prefix(&mut obs_sym, &sym_cfg);
        assert!(obs_sym.read.contains(&lakefile));
        assert!(obs_sym.read.contains(&sym_cfg.join("lakefile.lean")));
        assert!(obs_sym.captured.changed_paths.contains(&sym_cfg.join("lakefile.lean")));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn natives_check_cache_ignores_lake_config_writes_and_tracks_real_inputs() {
        let dir = std::env::temp_dir().join(format!("leap-natives-config-strip-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let ws_dir = dir.join("ws");
        let state = ws_dir.join(".lake/leap");
        let cfg = state.join("config");
        std::fs::create_dir_all(cfg.join("0")).unwrap();
        let lakefile = ws_dir.join("lakefile.lean");
        let c_src = ws_dir.join("add.c");
        let cfg_trace = cfg.join("0/lakefile.lean.trace");
        std::fs::write(&lakefile, "package t\n").unwrap();
        std::fs::write(&c_src, "int add(int x) { return x + 1; }\n").unwrap();
        std::fs::write(&cfg_trace, "trace-v1\n").unwrap();

        let h_lake = blake3::hash(b"package t\n").to_hex().to_string();
        let h_c = blake3::hash(b"int add(int x) { return x + 1; }\n").to_hex().to_string();
        let h_trace = blake3::hash(b"trace-v1\n").to_hex().to_string();

        let mut ws_obs = lean_rt::prims::io::Observed::default();
        ws_obs.read.insert(lakefile.clone());
        ws_obs.read.insert(cfg_trace.clone());
        ws_obs.captured.read.insert(
            lakefile.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_lake)),
        );
        ws_obs.captured.read.insert(
            cfg_trace.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_trace)),
        );
        // Simulate Lake writing its redirected lakefile trace inside `.lake/leap/config/`.
        ws_obs.captured.changed_paths.insert(cfg_trace.clone());

        let mut lib_obs = lean_rt::prims::io::Observed::default();
        lib_obs.read.insert(c_src.clone());
        lib_obs.captured.read.insert(
            c_src.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_c)),
        );
        lib_obs.captured.changed_paths.insert(cfg_trace.clone());

        // Without stripping `.lake/leap/config`, point-of-use snapshot capture declines to cache.
        assert!(crate::build::plan_cache::snapshot_from_observed(&ws_obs, &[]).is_none());
        assert!(crate::build::plan_cache::snapshot_from_observed(&lib_obs, &[]).is_none());

        super::Workspace::strip_observed_prefix(&mut ws_obs, &cfg);
        super::Workspace::strip_observed_prefix(&mut lib_obs, &cfg);
        let base_snap = crate::build::plan_cache::snapshot_from_observed(&ws_obs, &[]).expect("base snap");
        let lib_snap = crate::build::plan_cache::snapshot_from_observed(&lib_obs, &[]).expect("lib snap");
        ws_obs.clear_captured();
        lib_obs.clear_captured();

        let res = dir.join("resolver");
        let leap = dir.join("leap-elab");
        let prefix = dir.join("prefix");
        let row = super::CheckedNative {
            package: "t".into(),
            library: "T".into(),
            up_to_date: true,
            objects: vec!["add.o".into()],
            libraries: vec![],
        };
        let entry = super::Workspace::native_check_entry_in(&state, &res, &leap, &ws_dir, &prefix);
        super::Workspace::store_native_check_snapshots(
            &entry,
            &ws_obs,
            &base_snap,
            &[(row, lib_obs, lib_snap)],
        );

        // Touching or deleting `.lake/leap/config` must not invalidate the cached natives-check row.
        std::fs::write(&cfg_trace, "trace-v2\n").unwrap();
        assert_eq!(crate::build::plan_cache::lookup_keyed_values(&entry, &["t T"], &[]).len(), 1);
        std::fs::remove_dir_all(&cfg).unwrap();
        assert_eq!(crate::build::plan_cache::lookup_keyed_values(&entry, &["t T"], &[]).len(), 1);

        // Editing the real C source must invalidate immediately.
        std::fs::write(&c_src, "int add(int x) { return x + 2; }\n").unwrap();
        assert!(crate::build::plan_cache::lookup_keyed_values(&entry, &["t T"], &[]).is_empty());

        // Changing an observed env var (e.g. ambient LAKE_NO_CACHE or custom env) must invalidate the unified
        // natives-check table, while matching env hits the same entry across meta / natives / natives-check.
        let env_var = "LEAP_TEST_NATIVES_UNIFIED_ENV";
        let env_entry = state.join("natives-check/00000000000000000000000000000011");
        let row_env = super::CheckedNative {
            package: "t".into(),
            library: "EnvLib".into(),
            up_to_date: true,
            objects: vec!["a.o".into()],
            libraries: vec![],
        };
        let mut obs_env = lean_rt::prims::io::Observed::default();
        obs_env.env.insert(env_var.into());
        obs_env.captured.env.insert(env_var.into(), None);
        let snap_env = crate::build::plan_cache::snapshot_from_observed(&obs_env, &[]).expect("env snap");
        obs_env.clear_captured();

        let empty_lib = lean_rt::prims::io::Observed::default();
        let empty_snap = crate::build::plan_cache::snapshot_from_observed(&empty_lib, &[]).expect("empty snap");
        super::Workspace::store_native_check_snapshots(
            &env_entry,
            &obs_env,
            &snap_env,
            &[(row_env, empty_lib, empty_snap)],
        );

        assert_eq!(
            crate::build::plan_cache::lookup_keyed_values(&env_entry, &["t EnvLib"], &[]).len(),
            1,
            "matching ambient env must hit unified natives-check entry"
        );
        let changed_given = [(env_var, "1".to_owned())];
        assert!(
            crate::build::plan_cache::lookup_keyed_values(&env_entry, &["t EnvLib"], &changed_given).is_empty(),
            "changed observed env var must miss unified natives-check entry"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn resolver_given_includes_toolchain_for_natives_check_cache() {
        let dir = std::env::temp_dir().join(format!("leap-resolver-given-tc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let res = dir.join("resolver/abc123/set");
        let base = dir.join("toolchains/test-tc");
        let state = dir.join("ws/.lake/leap");
        let entry = state.join("natives-check/00000000000000000000000000000022");
        let given = super::resolver_given(&res, &base);
        assert!(
            given.iter().any(|(k, v)| *k == "LEAN_GITHASH" && v == "leap-abc123"),
            "resolver_given must include LEAN_GITHASH"
        );
        assert!(
            given.iter().any(|(k, v)| *k == "LEAP_TOOLCHAIN" && v == &base.display().to_string()),
            "resolver_given must include LEAP_TOOLCHAIN so run_resolver works when LEAP_TOOLCHAIN is unset"
        );

        let mut ws_obs = lean_rt::prims::io::Observed::default();
        ws_obs.env.insert("LEAP_TOOLCHAIN".into());
        ws_obs.captured.env.insert("LEAP_TOOLCHAIN".into(), Some(base.display().to_string()));
        let base_snap = crate::build::plan_cache::snapshot_from_observed(&ws_obs, &given).expect("base snap");
        ws_obs.clear_captured();

        let empty_lib = lean_rt::prims::io::Observed::default();
        let empty_snap = crate::build::plan_cache::snapshot_from_observed(&empty_lib, &given).expect("empty snap");
        let row = super::CheckedNative {
            package: "t".into(),
            library: "TcLib".into(),
            up_to_date: true,
            objects: vec!["a.o".into()],
            libraries: vec![],
        };
        super::Workspace::store_native_check_snapshots(
            &entry,
            &ws_obs,
            &base_snap,
            &[(row, empty_lib, empty_snap)],
        );
        assert_eq!(
            crate::build::plan_cache::lookup_keyed_values(&entry, &["t TcLib"], &given).len(),
            1,
            "natives-check lookup must hit under resolver_given even when ambient LEAP_TOOLCHAIN differs or is unset"
        );
        let other_given = super::resolver_given(&res, &dir.join("toolchains/other-tc"));
        assert!(
            crate::build::plan_cache::lookup_keyed_values(&entry, &["t TcLib"], &other_given).is_empty(),
            "different LEAP_TOOLCHAIN in given must miss"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn maximal_dep_roots_covers_all_unimported_branches_of_dependency_set() {
        // DAG: 0 (Init) <-pub- 1 (BranchA), 0 <-pub- 2 (BranchB) <-pub- 3 (TopB),
        //      4 (PrivOnly) <-priv- 3, 5 (MetaOnly) <-meta- 3, 6 (Isolated)
        let names = ["Init", "BranchA", "BranchB", "TopB", "PrivOnly", "MetaOnly", "Isolated"];
        let edges = vec![
            vec![],
            vec![(0, true, false, false)],
            vec![(0, true, false, false)],
            vec![(2, true, false, false), (4, false, false, false), (5, true, false, true)],
            vec![],
            vec![],
            vec![],
        ];
        assert_eq!(
            super::maximal_dep_roots(&names, &edges),
            vec![
                "BranchA".to_owned(),
                "TopB".to_owned(),
                "PrivOnly".to_owned(),
                "MetaOnly".to_owned(),
                "Isolated".to_owned(),
            ]
        );
    }

    #[test]
    fn sweep_abandoned_build_dirs_reclaims_dead_and_preserves_active_and_published() {
        let root = std::env::temp_dir().join(format!("leap-sweep-build-dirs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let state = root.join(".lake/leap");
        std::fs::create_dir_all(&state).unwrap();

        // 1. Published `.lake/leap/build` directory (must survive).
        let published = state.join("build");
        std::fs::create_dir_all(&published).unwrap();
        std::fs::write(published.join("status.jsonl"), "published\n").unwrap();

        // 2. Active lock-protected build directory (must survive).
        let active_dir = state.join(format!("build-{}-9", std::process::id()));
        let active_lock = super::BuildRunLock::acquire(&active_dir).expect("acquire active run lock");
        std::fs::create_dir_all(active_dir.join("lanes")).unwrap();
        let active_nested = active_dir.join(format!("lanes/kernel-1.image.{}.tmp", std::process::id()));
        std::fs::write(&active_nested, b"active-staging").unwrap();

        // 3. Abandoned lock-protected build directory (unlocked .lock, nested temp file inside).
        // PID above Linux's PID_MAX_LIMIT (4,194,304) can never collide with a live process.
        let dead_pid = 10_000_011u32;
        assert!(!crate::build::cache::pid_alive(dead_pid));
        let abandoned_locked = state.join(format!("build-{dead_pid}-1"));
        std::fs::create_dir_all(abandoned_locked.join("lanes")).unwrap();
        std::fs::write(abandoned_locked.join("lanes/kernel-2.image.10000012.tmp"), b"stale").unwrap();
        std::fs::write(state.join(format!("build-{dead_pid}-1.lock")), b"").unwrap();
        std::fs::write(state.join(format!("build-{dead_pid}-1.log")), b"log").unwrap();
        std::fs::write(state.join(format!("build-{dead_pid}-1.targets")), b"T\n").unwrap();

        // 4. Abandoned legacy unlocked build directory (no .lock, dead PID, nested .tmp.<pid>.tmp).
        let abandoned_legacy = state.join(format!("build-{dead_pid}-3"));
        std::fs::create_dir_all(abandoned_legacy.join("lanes")).unwrap();
        std::fs::write(abandoned_legacy.join("lanes/kernel-4.tmp.10000013.tmp"), b"stale-legacy").unwrap();
        std::fs::write(state.join(format!("build-{dead_pid}-3.log")), b"log").unwrap();

        // 5. Legacy unlocked build directory with dead PID whose nested temp file is still held open by a live fd.
        let held_legacy = state.join(format!("build-{dead_pid}-4"));
        std::fs::create_dir_all(held_legacy.join("lanes")).unwrap();
        let held_file = held_legacy.join("lanes/kernel-5.tmp.10000014.tmp");
        let holder = crate::build::cache::tests::ChildFdHolder::open(&held_file);

        // 6. Symlink `build-<dead>-8` pointing outside `.lake/leap` (must never follow or delete target).
        let external = root.join("external-target");
        std::fs::create_dir_all(&external).unwrap();
        std::fs::write(external.join("keep.txt"), b"keep").unwrap();
        let sym_build = state.join(format!("build-{dead_pid}-8"));
        std::os::unix::fs::symlink(&external, &sym_build).unwrap();

        // 7. Abandoned `build-old-*` directory (reclaimed by publish sweep).
        let abandoned_old = state.join(format!("build-old-{dead_pid}-0"));
        std::fs::create_dir_all(&abandoned_old).unwrap();
        std::fs::write(abandoned_old.join("status.jsonl"), "old\n").unwrap();

        super::sweep_abandoned_build_dirs_in(&state);
        super::sweep_abandoned_build_old_dirs_in(&state);

        assert!(published.join("status.jsonl").is_file(), "published build must survive");
        assert!(active_nested.is_file(), "active locked build dir must survive");
        assert!(!abandoned_locked.exists(), "abandoned locked build dir must be reclaimed");
        assert!(!state.join(format!("build-{dead_pid}-1.lock")).exists());
        assert!(!state.join(format!("build-{dead_pid}-1.log")).exists());
        assert!(!state.join(format!("build-{dead_pid}-1.targets")).exists());
        assert!(!abandoned_legacy.exists(), "abandoned legacy build dir must be reclaimed");
        assert!(!state.join(format!("build-{dead_pid}-3.log")).exists());
        assert!(held_file.is_file(), "legacy build dir with open fd must survive");
        assert!(external.join("keep.txt").is_file(), "symlink target must not be touched");
        assert!(!abandoned_old.exists(), "abandoned build-old-* must be reclaimed");

        // Once the child holding the fd exits and is reaped, the next sweep must reclaim `held_legacy`.
        holder.release();
        super::sweep_abandoned_build_dirs_in(&state);
        assert!(!held_legacy.exists(), "released legacy build dir must be reclaimed");

        // Clean up active run dir before dropping BuildRunLock so its .lock unlinks cleanly.
        std::fs::remove_dir_all(&active_dir).unwrap();
        drop(active_lock);
        assert!(!active_dir.with_extension("lock").exists());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn cached_build_preserves_olean_and_propagates_on_stand_ins() {
        let dir = std::env::temp_dir().join(format!("leap-cached-build-provenance-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cache_dir = dir.join("cache");
        let out_dir = dir.join("out");
        let cache = crate::build::user_cache::UserCache::open_in(cache_dir, None);

        let store_art = |name: &str, origin: crate::artifact::Origin, tag: &[u8]| -> crate::artifact::Hash {
            let hdr = crate::artifact::Header {
                module: name.into(),
                origin,
                base: [0; 32],
                direct: Vec::new(),
            };
            crate::artifact::store(
                cache.store(),
                &hdr,
                &[],
                &[(crate::artifact::Section::Constants, tag)],
            )
            .expect("store test artifact")
        };

        let mk_mod = |name: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: dir.join(format!("{name}.lean")),
            package: Some("test".into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let mk_entry = |artifact: crate::artifact::Hash, stand_in: Option<bool>| crate::build::user_cache::Entry {
            artifact,
            messages: String::new(),
            reads: Vec::new(),
            missing_reads: Vec::new(),
            stock_files: Vec::new(),
            path_dependent: false,
            has_external_abs: false,
            stand_in,
            self_digests: Some(crate::build::interface::SelfDigests::opaque(artifact)),
        };

        // Graph:
        // - Clean: Origin::Built (no stand-ins)
        // - StandInRoot: Origin::StandIn (cached with stand_in: None to test artifact header fallback)
        // - StandInOnStandIn: Origin::StandIn importing StandInRoot
        // - DirectImporter: Origin::Built importing StandInRoot
        // - TransitiveIface: Origin::Built (ifaceHit) importing DirectImporter
        let h_clean = store_art("Clean", crate::artifact::Origin::Built, b"clean");
        let h_si_root = store_art("StandInRoot", crate::artifact::Origin::StandIn, b"si-root");
        let h_si_child = store_art("StandInOnStandIn", crate::artifact::Origin::StandIn, b"si-child");
        let h_direct = store_art("DirectImporter", crate::artifact::Origin::Built, b"direct");
        let h_trans = store_art("TransitiveIface", crate::artifact::Origin::Built, b"trans");

        let plan = super::Plan {
            root: Some("test".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Clean", &[]),
                mk_mod("StandInRoot", &[]),
                mk_mod("StandInOnStandIn", &["StandInRoot"]),
                mk_mod("DirectImporter", &["StandInRoot"]),
                mk_mod("TransitiveIface", &["DirectImporter"]),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let hits = vec![
            ("Clean".into(), mk_entry(h_clean, Some(false)), false),
            ("StandInRoot".into(), mk_entry(h_si_root, None), false),
            ("StandInOnStandIn".into(), mk_entry(h_si_child, Some(true)), false),
            ("DirectImporter".into(), mk_entry(h_direct, Some(false)), false),
            ("TransitiveIface".into(), mk_entry(h_trans, Some(false)), true),
        ];

        super::cached_build(&cache, &plan, &out_dir, &hits);

        let rows: std::collections::HashMap<String, serde_json::Value> = std::fs::read_to_string(out_dir.join("status.jsonl"))
            .expect("status.jsonl")
            .lines()
            .map(|l| {
                let v: serde_json::Value = serde_json::from_str(l).expect("status row json");
                (v["module"].as_str().unwrap().to_owned(), v)
            })
            .collect();

        assert_eq!(rows["Clean"]["cached"], true);
        assert!(rows["Clean"].get("olean").is_none());
        assert_eq!(rows["Clean"]["onStandIns"], false);
        assert!(rows["Clean"].get("selfDigests").is_some());

        assert_eq!(rows["StandInRoot"]["cached"], true);
        assert_eq!(rows["StandInRoot"]["olean"], true);
        assert_eq!(rows["StandInRoot"]["onStandIns"], false);

        assert_eq!(rows["StandInOnStandIn"]["cached"], true);
        assert_eq!(rows["StandInOnStandIn"]["olean"], true);
        assert_eq!(rows["StandInOnStandIn"]["onStandIns"], true);

        assert_eq!(rows["DirectImporter"]["cached"], true);
        assert!(rows["DirectImporter"].get("olean").is_none());
        assert_eq!(rows["DirectImporter"]["onStandIns"], true);

        assert_eq!(rows["TransitiveIface"]["cached"], true);
        assert_eq!(rows["TransitiveIface"]["ifaceHit"], true);
        assert!(rows["TransitiveIface"].get("olean").is_none());
        assert_eq!(rows["TransitiveIface"]["onStandIns"], true);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn standalone_native_checks_participate_in_cache_eviction() {
        use crate::build::{plan::StandaloneNativePkg, plan_cache};
        let tmp = super::TempDir::new("leap-native-eviction");
        let dir = tmp.path();
        let entry = |pkg: Option<&StandaloneNativePkg>| super::Workspace::native_check_entry_for(dir, dir, dir, dir, dir, pkg);
        let obs = lean_rt::prims::io::Observed::default();
        for i in 0..12 {
            let pkg = StandaloneNativePkg {
                dir: dir.join(format!("pkg{i}")),
                rel_config_file: "lakefile.lean".into(),
                lake_opts: Vec::new(),
            };
            let path = entry(Some(&pkg));
            assert_ne!(path, entry(None));
            assert!(plan_cache::lookup_keyed_values(&path, &["lib"], &[]).is_empty());
            assert!(plan_cache::store_keyed_values(&path, &obs, &[("lib", b"value", &obs)], &[]));
            assert_eq!(plan_cache::lookup_keyed_values(&path, &["lib"], &[]).len(), 1);
        }
        let cached = std::fs::read_dir(dir.join("natives-check")).unwrap()
            .filter(|e| e.as_ref().unwrap().path().is_dir()).count();
        assert_eq!(cached, 8);
    }

    #[test]
    fn standalone_native_pkg_hash_and_lake_config_opts_matching() {
        use crate::build::plan::{Natives, StandaloneNativePkg};
        let dir = std::env::temp_dir().join(format!("leap-standalone-natives-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let pkg_a = dir.join("pkg_a");
        let pkg_b = dir.join("pkg_b");
        std::fs::create_dir_all(&pkg_a).unwrap();
        std::fs::create_dir_all(&pkg_b).unwrap();

        let s_a1 = StandaloneNativePkg {
            dir: pkg_a.clone(),
            rel_config_file: "lakefile.lean".into(),
            lake_opts: vec![("errorOnBuild".into(), "msg1".into())],
        };
        let s_a2 = StandaloneNativePkg {
            dir: pkg_a.clone(),
            rel_config_file: "lakefile.lean".into(),
            lake_opts: vec![("errorOnBuild".into(), "msg2".into())],
        };
        let s_b = StandaloneNativePkg {
            dir: pkg_b.clone(),
            rel_config_file: "lakefile.lean".into(),
            lake_opts: Vec::new(),
        };
        assert_ne!(
            super::Workspace::standalone_pkg_hash(&s_a1),
            super::Workspace::standalone_pkg_hash(&s_a2),
            "changing lakeOpts must change standalone natives-check cache key"
        );
        assert_ne!(
            super::Workspace::standalone_pkg_hash(&s_a1),
            super::Workspace::standalone_pkg_hash(&s_b),
        );

        let n1 = Natives { package: "a".into(), library: "L1".into(), modules: vec!["A".into()], standalone: Some(s_a1.clone()) };
        let n2 = Natives { package: "a".into(), library: "L2".into(), modules: vec!["A2".into()], standalone: Some(s_a1.clone()) };
        let n_other = Natives { package: "b".into(), library: "B".into(), modules: vec!["B".into()], standalone: Some(s_b.clone()) };
        let n_none = Natives { package: "c".into(), library: "C".into(), modules: vec!["C".into()], standalone: None };
        assert_eq!(super::Workspace::single_standalone_pkg(&[&n1, &n2]), Some(&s_a1));
        assert_eq!(super::Workspace::single_standalone_pkg(&[&n1, &n_other]), None);
        assert_eq!(super::Workspace::single_standalone_pkg(&[&n1, &n_none]), None);

        // Option subdir: empty stays "0"; non-empty is deterministic and order-independent.
        let empty = serde_json::Map::new();
        assert_eq!(super::Workspace::lake_config_opts_subdir(0, &empty), "0");
        let mut o1 = serde_json::Map::new();
        o1.insert("a".into(), serde_json::json!("1"));
        o1.insert("b".into(), serde_json::json!("2"));
        let mut o2 = serde_json::Map::new();
        o2.insert("b".into(), serde_json::json!("2"));
        o2.insert("a".into(), serde_json::json!("1"));
        let sub1 = super::Workspace::lake_config_opts_subdir(0, &o1);
        assert!(sub1.starts_with("0-"));
        assert_eq!(sub1, super::Workspace::lake_config_opts_subdir(0, &o2));

        // Trace options matching: lake_config_trace_full parses idx, name, leanHash, and options.
        let trace_path = dir.join("lakefile.olean.trace");
        std::fs::write(
            &trace_path,
            r#"{"platform":"x86_64-unknown-linux-gnu","options":{"errorOnBuild":"msg1"},"name":"[anonymous]","leanHash":"leap-abc","idx":0,"configHash":"1234"}"#,
        ).unwrap();
        let (idx, name, hash, opts) = super::Workspace::lake_config_trace_full(&trace_path).unwrap();
        assert_eq!((idx, name.as_str(), hash.as_str()), (0, "[anonymous]", "leap-abc"));
        assert_eq!(opts, super::Workspace::lake_opts_to_json_map(&s_a1.lake_opts));
        assert_ne!(opts, super::Workspace::lake_opts_to_json_map(&s_a2.lake_opts));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn stream_poll_interval_is_responsive_at_start_and_after_activity() {
        use std::time::Duration;
        let ms = Duration::from_millis;
        // Responsive right after launch.
        assert_eq!(super::stream_poll_interval(ms(0), ms(0)), ms(2));
        assert_eq!(super::stream_poll_interval(ms(249), ms(249)), ms(2));
        // Medium cadence once startup passes 250 ms.
        assert_eq!(super::stream_poll_interval(ms(300), ms(300)), ms(5));
        assert_eq!(super::stream_poll_interval(ms(1999), ms(1999)), ms(5));
        // Drops back to 2 ms right after a module row arrives so build exit is noticed quickly.
        assert_eq!(super::stream_poll_interval(ms(5000), ms(10)), ms(2));
        assert_eq!(super::stream_poll_interval(ms(5000), ms(99)), ms(2));
        assert_eq!(super::stream_poll_interval(ms(5000), ms(500)), ms(5));
        // Quiet long-running phase backs off to 15 ms.
        assert_eq!(super::stream_poll_interval(ms(5000), ms(3000)), ms(15));
    }

    #[test]
    fn dep_memo_fast_key_tracks_every_input_and_ignores_native_map_order() {
        let base_a = std::path::Path::new("/base/a");
        let base_b = std::path::Path::new("/base/b");
        let plan_a = [1u8; 32];
        let plan_b = [2u8; 32];
        let mut nat_1 = std::collections::HashMap::new();
        nat_1.insert("A".to_owned(), "v:1".to_owned());
        nat_1.insert("B".to_owned(), "u:2".to_owned());
        let mut nat_2 = std::collections::HashMap::new();
        nat_2.insert("B".to_owned(), "u:2".to_owned());
        nat_2.insert("A".to_owned(), "v:1".to_owned());
        let mut nat_diff = nat_1.clone();
        nat_diff.insert("A".to_owned(), "v:9".to_owned());

        let k0 = super::dep_memo_fast_key(base_a, false, true, false, &plan_a, &nat_1, 0);
        assert_eq!(k0, super::dep_memo_fast_key(base_a, false, true, false, &plan_a, &nat_2, 0));
        assert_ne!(k0, super::dep_memo_fast_key(base_b, false, true, false, &plan_a, &nat_1, 0));
        assert_ne!(k0, super::dep_memo_fast_key(base_a, true, true, false, &plan_a, &nat_1, 0));
        assert_ne!(k0, super::dep_memo_fast_key(base_a, false, false, false, &plan_a, &nat_1, 0));
        assert_ne!(k0, super::dep_memo_fast_key(base_a, false, true, true, &plan_a, &nat_1, 0));
        assert_ne!(k0, super::dep_memo_fast_key(base_a, false, true, false, &plan_b, &nat_1, 0));
        assert_ne!(k0, super::dep_memo_fast_key(base_a, false, true, false, &plan_a, &nat_diff, 0));
        assert_ne!(k0, super::dep_memo_fast_key(base_a, false, true, false, &plan_a, &nat_1, 1));
    }

    #[test]
    fn plan_mutations_clear_source_hash_and_report_scope_skips_empty_elab_only() {
        let mk_mod = |name: &str, pkg: &str, imports: &[&str], weak: &[&str]| crate::build::plan::Module {
            name: name.to_owned(),
            file: std::path::PathBuf::from(format!("/ws/{name}.lean")),
            package: Some(pkg.to_owned()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).to_owned(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string("[]".to_owned()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: weak.iter().map(|s| (*s).to_owned()).collect(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let mut plan = super::Plan {
            root: Some("ws".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Dep", "dep", &[], &["-DmaxHeartbeats=100"]),
                mk_mod("Root", "ws", &["Dep"], &["-DmaxHeartbeats=200"]),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: Some([7u8; 32]),
        };

        let targets = vec!["Root".to_owned()];
        let empty_scope = super::ReportScope::new(&plan, &targets, None);
        assert!(empty_scope.no_ir_arts.is_empty());

        let mut plan_with_elab_only = plan.clone();
        plan_with_elab_only.elab_only_targets = vec!["Dep".to_owned(), "Root".to_owned()];
        let elab_scope = super::ReportScope::new(&plan_with_elab_only, &targets, None);
        assert!(!elab_scope.no_ir_arts.contains("Dep"), "imported module still has irArts");
        assert!(elab_scope.no_ir_arts.contains("Root"), "unimported elab_only target skips irArts");

        assert!(plan.strip_target_weak_lean_args("Root"));
        assert!(plan.source_hash.is_none(), "strip_target_weak_lean_args must clear source_hash");

        let mut plan2 = plan.clone();
        plan2.source_hash = Some([9u8; 32]);
        super::restrict_plan_to_module(&mut plan2, "Root", true);
        assert!(plan2.source_hash.is_none(), "restrict_plan_to_module must clear source_hash");
    }

    #[test]
    fn report_cached_build_rows_matches_status_jsonl_reference() {
        let dir = std::env::temp_dir().join(format!("leap-cached-report-parity-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let store_dir = dir.join("store");
        let out_dir = dir.join("out");
        std::fs::create_dir_all(&store_dir).unwrap();
        let cache = crate::build::user_cache::UserCache::open_in(dir.join("ucache"), None);

        let store_art = |module: &str, origin: crate::artifact::Origin, payload: &[u8]| {
            let hdr = crate::artifact::Header {
                module: module.to_owned(),
                origin,
                base: [0; 32],
                direct: Vec::new(),
            };
            crate::artifact::store(cache.store(), &hdr, &[], &[(crate::artifact::Section::Constants, payload)])
                .expect("store artifact")
        };
        let mk_mod = |name: &str, warnings: &[&str]| crate::build::plan::Module {
            name: name.to_owned(),
            file: dir.join(format!("{name}.lean")),
            package: Some("ws".into()),
            module: false,
            imports: Vec::new(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: warnings.iter().map(|s| (*s).to_owned()).collect(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let mk_entry = |artifact: crate::artifact::Hash, stand_in: Option<bool>, messages: &str| {
            crate::build::user_cache::Entry {
                artifact,
                messages: messages.to_owned(),
                reads: Vec::new(),
                missing_reads: Vec::new(),
                stock_files: Vec::new(),
                path_dependent: false,
                has_external_abs: false,
                stand_in,
                self_digests: None,
            }
        };

        let h_clean = store_art("Clean", crate::artifact::Origin::Built, b"clean");
        let h_msg = store_art("WithMsg", crate::artifact::Origin::Built, b"msg");
        let h_si = store_art("StandIn", crate::artifact::Origin::StandIn, b"si");
        let plan = super::Plan {
            root: Some("ws".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Clean", &[]),
                mk_mod("WithMsg", &["warning: plan-level warning"]),
                mk_mod("StandIn", &[]),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let msg_json = r#"{"severity":"warning","pos":{"line":2,"column":4},"endPos":{"line":2,"column":8},"data":"unused variable"}"#;
        let hits = vec![
            ("Clean".into(), mk_entry(h_clean, Some(false), ""), false),
            ("WithMsg".into(), mk_entry(h_msg, Some(false), msg_json), false),
            ("StandIn".into(), mk_entry(h_si, Some(true), ""), false),
        ];
        super::cached_build(&cache, &plan, &out_dir, &hits);

        let targets = vec!["Clean".to_owned(), "WithMsg".to_owned(), "StandIn".to_owned()];
        let scope = super::ReportScope::new(&plan, &targets, None);

        let mut lake_cfg = super::BuildCfg::new(super::LogStream::Build, &super::CliOptions::default());
        lake_cfg.verbosity = super::Verbosity::Verbose;
        lake_cfg.use_ansi = false;
        let mut raw_cfg = super::BuildCfg::new(super::LogStream::Build, &super::CliOptions::default());
        raw_cfg.output = super::OutputMode::RawLean { include_end_pos: true };
        raw_cfg.replay_deps = false;
        raw_cfg.use_ansi = false;

        for cfg in [lake_cfg, raw_cfg] {
            let (mut out_mem, mut err_mem) = (Vec::new(), Vec::new());
            let failed_mem = super::report_cached_build_rows_to_writers(
                &dir, &plan, &hits, 0, hits.len(), cfg, false, &scope, &mut out_mem, &mut err_mem,
            );
            let (mut out_disk, mut err_disk) = (Vec::new(), Vec::new());
            let failed_disk = super::report_build_rows_to_writers(
                &dir, &plan, &out_dir, 0, hits.len(), cfg, false, &scope, &mut out_disk, &mut err_disk,
            );
            assert_eq!(failed_mem, failed_disk);
            assert_eq!(out_mem, out_disk);
            assert_eq!(err_mem, err_disk);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dependency_set_match_fast_key_hit_refresh_and_stale_crosscheck() {
        let tmp = super::TempDir::new("leap-dep-fast-key-test");
        let ws_dir = tmp.path().join("ws");
        let state = ws_dir.join(".lake/leap");
        let set_dir = tmp.path().join("complete-set");
        std::fs::create_dir_all(&state).unwrap();
        std::fs::create_dir_all(set_dir.join("artifacts")).unwrap();
        std::fs::write(set_dir.join("format"), crate::artifact::hex(&crate::artifact::toolchain())).unwrap();
        std::fs::write(set_dir.join("modules.txt"), "").unwrap();
        std::fs::write(set_dir.join("head.jsonl"), "").unwrap();
        std::fs::write(set_dir.join(crate::build::deps::BUILTIN_PARSER), "").unwrap();

        let dep_file = ws_dir.join("Dep.lean");
        std::fs::write(&dep_file, "def dep := 1\n").unwrap();
        let (ls, st) = crate::build::plan_cache::file_stamps(&dep_file).unwrap();
        // Mark `taken` 10 s (in ns) past `now()` so `settled(taken)` holds immediately without sleeping.
        let taken = crate::build::plan_cache::now() + 10_000_000_000;

        let ws = super::Workspace {
            dir: ws_dir.clone(),
            state: state.clone(),
            base: tmp.path().join("base"),
            prefix: tmp.path().join("prefix"),
            cached_plan: std::cell::Cell::new(false),
            inline_natives: std::cell::RefCell::new(None),
            inline_stock: std::cell::RefCell::new(None),
            plan_entry: std::cell::RefCell::new(None),
            plan_store: std::cell::RefCell::new(super::JoinOnDrop(None)),
            pack_prewarm: std::cell::RefCell::new(super::JoinOnDrop(None)),
            _query_scope: super::plan_cache::QueryScope::enter(),
        };
        let mut plan = super::Plan {
            root: Some("ws".into()),
            targets: Vec::new(),
            modules: vec![crate::build::plan::Module {
                name: "Dep".into(),
                file: dep_file.clone(),
                package: Some("dep".into()),
                module: false,
                imports: Vec::new(),
                settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
                precompile: false,
                warnings: Vec::new(),
                olean: None,
                lean_args: Vec::new(),
                weak_lean_args: Vec::new(),
                server_options: None,
                skip_stock_olean: false,
                cli_defines: Vec::new(),
                raw_lean: false,
                by_src_owner: false,
            }],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: Some([11u8; 32]),
        };
        let native_keys = std::collections::HashMap::new();
        let evictions = crate::build::partial::evictions(&crate::elab::lean_meta::cache_dir());
        let inputs = super::dep_memo_inputs(&plan, &ws.base, &native_keys, false, true, evictions);
        // Write a valid `dependency-set.json` with 64 entries so `load_memo` upgrades it to `LDSB0002` `dependency-set.bin`.
        let files: Vec<_> = (0..64).map(|_| (dep_file.clone(), st)).collect();
        let lstats: Vec<_> = (0..64).map(|_| ls).collect();
        let memo_json = serde_json::json!({
            "inputs": inputs,
            "set": set_dir,
            "taken": taken,
            "files": files,
            "lstats": lstats,
            "missing": [],
            "messages": [],
        });
        std::fs::write(state.join("dependency-set.json"), serde_json::to_vec(&memo_json).unwrap()).unwrap();

        // 1. First lookup hits JSON and writes `LDSB0002` `dependency-set.bin` with `fast_key` for `[11; 32]`.
        assert!(matches!(
            ws.dependency_set_match(&plan, &native_keys, false, true, false),
            super::DependencySetMatch::Complete(ref p) if p.dir == set_dir
        ));
        let bin_bytes = std::fs::read(state.join("dependency-set.bin")).expect("dependency-set.bin created");
        assert!(bin_bytes.starts_with(b"LDSB0002"));

        // 2. Second lookup takes the `fast_key` hit path and passes the `#[cfg(any(debug_assertions, test))]` cross-check.
        assert!(matches!(
            ws.dependency_set_match(&plan, &native_keys, false, true, false),
            super::DependencySetMatch::Complete(ref p) if p.dir == set_dir
        ));

        // 3. Different `source_hash` with identical deps misses `fast_key`, falls back to full `inputs`, and refreshes `.bin`.
        plan.source_hash = Some([22u8; 32]);
        assert!(matches!(
            ws.dependency_set_match(&plan, &native_keys, false, true, false),
            super::DependencySetMatch::Complete(ref p) if p.dir == set_dir
        ));
        let bin_bytes_2 = std::fs::read(state.join("dependency-set.bin")).expect("dependency-set.bin refreshed");
        assert_ne!(bin_bytes, bin_bytes_2, "dependency-set.bin must refresh fast_key on new source_hash");

        // 4. Simulated stale `source_hash` (mutated dependency without clearing `source_hash`) must trip the cross-check.
        plan.modules[0].precompile = true;
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ws.dependency_set_match(&plan, &native_keys, false, true, false)
        }));
        assert!(caught.is_err(), "stale source_hash on fast_key hit must panic in test/debug cross-check");
    }
}
