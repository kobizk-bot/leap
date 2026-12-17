//! Resolve the build-type, package and library options for the selected Lake targets: leap's resolver
//! (`LakeOptions`' `options`, run from leap's build of it over the toolchain set, [`crate::cli::lake_options`]) on the
//! project's Lake workspace, its rows kept while what it observed holds.
use serde_json::value::RawValue;
use std::collections::HashMap;
use std::path::Path;

pub(super) fn resolve(project: &Path, workspace: Option<&Path>, modules: &[&str]) -> HashMap<String, Box<RawValue>> {
    let Some(dir) = workspace.or_else(|| ["lakefile.lean", "lakefile.toml"].iter()
        .any(|name| project.join(name).is_file()).then_some(project)) else { return HashMap::new() };
    let dir = dir.canonicalize().expect("the Lake workspace's directory");
    crate::cli::lake_options(&dir, modules).into_iter()
        .map(|(m, mut row)| {
            super::plan::apply_lake_args_to_options_row(&mut row);
            (m, serde_json::value::to_raw_value(&row).expect("a module's options"))
        })
        .collect()
}
