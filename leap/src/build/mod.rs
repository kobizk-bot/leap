//! File builds (bench/file-build.md): our stack builds every module of a project from its source, over the dependency
//! set of the project's dependencies and our own outputs of its imports. A build of the file-build boards compares
//! each module's output with stock's (the equivalence check); `leap build`'s builds a Lake plan with no stock input.
pub(crate) mod artifacts;
pub(crate) mod deps;
pub(crate) mod dependency_cache;
pub(crate) mod cache;
mod census;
mod checkpoint;
pub(crate) use checkpoint::covers_workspace_hits;
pub(crate) mod compare_artifacts;
pub(crate) mod const_section;
mod completion;
pub mod driver;
pub mod equiv;
pub(crate) mod export;
#[cfg(test)]
mod format_fixtures;
pub(crate) mod interface;
pub mod layout;
pub(crate) mod lsp_env;
pub(crate) mod module_data;
pub(crate) mod memory;
mod options;
pub(crate) mod output;
pub(crate) mod startup_files;
pub(crate) mod plan;
pub(crate) mod par;
pub(crate) mod partial;
pub(crate) mod plan_cache;
pub(crate) mod recovery;
pub(crate) mod toml_parse;
pub(crate) mod toml_workspace;
pub(crate) mod user_cache;
pub mod write;

use std::path::{Path, PathBuf};

/// The dependency set DEPS as a build on this process's toolchain set reads it ([`deps::for_core`]): the set
/// `LEAP_TOOLCHAIN` names, or else the installed one; a process with neither reads DEPS as it is.
fn for_toolchain(deps: PathBuf) -> PathBuf {
    match crate::cli::try_toolchain_set() {
        Ok(toolchain) => deps::for_core(&deps, &toolchain),
        Err(_) => deps,
    }
}

/// A build's inputs, its arguments before OUT: `PROJECT DEPS EXPORT META PARSE` for a build of the project checked out
/// at PROJECT over the dependency set DEPS compared with stock's build of the project (its export, elaboration data
/// and parser export), or `--plan PLAN DEPS` for a build of the Lake plan PLAN (`leap-lake-options plan`) over DEPS,
/// with no stock input.
pub enum Inputs {
    Stock { project: PathBuf, deps: PathBuf, export: PathBuf, meta: PathBuf, parse: PathBuf },
    Plan { plan: PathBuf, deps: PathBuf },
}

impl Inputs {
    /// The inputs `args` begins with, and the arguments after them (OUT first).
    /// DEPS is the set over this process's toolchain set's Lean core ([`for_toolchain`]).
    pub fn parse(args: &[String]) -> (Inputs, &[String]) {
        let p = |i: usize| PathBuf::from(&args[i]);
        if args[0] == "--plan" {
            (Inputs::Plan { plan: p(1), deps: for_toolchain(p(2)) }, &args[3..])
        } else {
            (Inputs::Stock { project: p(0), deps: for_toolchain(p(1)), export: p(2), meta: p(3), parse: p(4) }, &args[5..])
        }
    }

    /// The inputs as [`Inputs::parse`] reads them, each path absolute.
    pub fn args(&self) -> Vec<String> {
        let path = |p: &Path| std::path::absolute(p).expect("an absolute path").display().to_string();
        match self {
            Inputs::Stock { project, deps, export, meta, parse } => [project, deps, export, meta, parse].map(|p| path(p)).to_vec(),
            Inputs::Plan { plan, deps } => vec!["--plan".into(), path(plan), path(deps)],
        }
    }

    pub fn deps(&self) -> &Path {
        match self { Inputs::Stock { deps, .. } | Inputs::Plan { deps, .. } => deps }
    }

    /// The build's dependency set, the modules of DEPS the build imports, and its layout over them.
    pub fn layout(&self) -> (deps::DependencySet, layout::Layout) {
        let (set, layout, _) = self.layout_with_plan();
        (set, layout)
    }

    /// Like [`Inputs::layout`], also returning the loaded [`plan::Plan`] and any precomputed native
    /// fingerprints for `Inputs::Plan` so callers do not read and deserialize the plan file twice.
    #[allow(clippy::type_complexity)]
    pub fn layout_with_plan(
        &self,
    ) -> (deps::DependencySet, layout::Layout, Option<(plan::Plan, Option<std::collections::HashMap<String, String>>)>) {
        let set = deps::DependencySet::load(self.deps());
        match self {
            Inputs::Stock { project, export, .. } => {
                let set = set.within(export);
                let layout = layout::Layout::new(&set, export, project);
                (set, layout, None)
            }
            // The set is the toolchain's, whose frontend's builtin initializers the parser runs whatever a module imports.
            Inputs::Plan { plan, .. } => {
                let (loaded, native_keys) = plan::Plan::load_with_native_keys(plan);
                let layout = layout::Layout::plan(&set, &loaded);
                (set, layout, Some((loaded, native_keys)))
            }
        }
    }
}

/// What follows a build's OUT argument: `--parser-bootstrap SET`, `--lake-workspace DIR`, `--toolchain`,
/// `--header-references`, `--startup-only`, the modules to build, `--app-path FILE`, and last `--run-main ARG…`.
pub struct Targets<'a> {
    pub only: Vec<String>,
    /// The artifact set used to bootstrap the parser for a build of Lean core.
    pub parser_bootstrap: Option<&'a std::path::Path>,
    pub lake_workspace: Option<&'a std::path::Path>,
    /// The build is of the toolchain (`--toolchain`): every module is stock's, stood in, as the toolchain's prebuilt
    /// modules are what Lake builds projects over.
    pub toolchain: bool,
    /// `--header-references`: the stock export's project modules are their import headers (the Lean-test lane's: a
    /// test's reference is the header stock builds), so a module that differs from its reference stays the build's
    /// own, for its importers to build on, rather than stock's standing in for it.
    pub header_references: bool,
    /// `--startup-only`: the build runs its startup, as the build of the same modules does, so that the caches its
    /// startup reads exist, and ends where it would fork its lanes or build its first module.
    pub startup_only: bool,
    /// `--run-main ARG…`, the rest of the arguments: once the single module named builds, its `main` runs with the
    /// shell arguments ARG… as `lean --run` runs it, its output (standard output and error) in OUT/MODULE.run and its
    /// exit code in OUT/MODULE.run-exit.
    pub run_main: Option<&'a [String]>,
    /// `--app-path FILE`: the program `--run-main` runs is the executable FILE (`IO.appPath`), not a script that runs
    /// this build again.
    pub app_path: Option<&'a std::path::Path>,
}

pub fn targets(rest: &[String]) -> Targets<'_> {
    let mut t = Targets { only: Vec::new(), parser_bootstrap: None, lake_workspace: None, toolchain: false, header_references: false, startup_only: false, run_main: None, app_path: None };
    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--parser-bootstrap" => { t.parser_bootstrap = Some(std::path::Path::new(&rest[i + 1])); i += 2; }
            "--lake-workspace" => { t.lake_workspace = Some(std::path::Path::new(&rest[i + 1])); i += 2; }
            "--toolchain" => { t.toolchain = true; i += 1; }
            "--header-references" => { t.header_references = true; i += 1; }
            "--startup-only" => { t.startup_only = true; i += 1; }
            "--app-path" => { t.app_path = Some(std::path::Path::new(&rest[i + 1])); i += 2; }
            "--targets-file" => {
                let text = std::fs::read_to_string(&rest[i + 1])
                    .unwrap_or_else(|e| panic!("{}: {e}", rest[i + 1]));
                for line in text.lines() {
                    let line = line.trim();
                    if !line.is_empty() {
                        t.only.push(line.to_owned());
                    }
                }
                i += 2;
            }
            "--run-main" => { t.run_main = Some(&rest[i + 1..]); break; }
            _ => { t.only.push(rest[i].clone()); i += 1; }
        }
    }
    assert!(t.run_main.is_none() || t.only.len() == 1, "--run-main runs the main of the single module named");
    assert!(t.app_path.is_none() || t.run_main.is_some(), "--app-path names the executable of `--run-main`'s program");
    t
}
