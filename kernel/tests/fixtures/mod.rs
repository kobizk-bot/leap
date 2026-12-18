//! Each test binary shares one generated directory and loads each input on first use.
use std::{path::PathBuf, process::Command, sync::LazyLock};

pub(crate) static ROOT: LazyLock<PathBuf> = LazyLock::new(|| {
    let output = Command::new("python3")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["-B", "tests/fixtures/generate.py"])
        .output()
        .expect("run kernel fixture generator");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    PathBuf::from(String::from_utf8(output.stdout).unwrap().trim())
});

macro_rules! text {
    ($name:literal) => {{
        static DATA: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        DATA.get_or_init(|| {
            let path = $crate::fixtures::ROOT.join(concat!($name, ".ndjson"));
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        }).as_str()
    }};
}
pub(crate) use text;

/// Name numbers depend on the order in which the exporter visits dependencies.
pub(crate) fn name_id(source: &str, name: &str) -> u32 {
    name.split('.').fold(0, |parent, part| {
        let suffix = format!(r#","str":{{"pre":{parent},"str":"{part}"}}}}"#);
        source.lines().find_map(|line| {
            line.strip_prefix(r#"{"in":"#)?.strip_suffix(&suffix)?.parse().ok()
        }).unwrap_or_else(|| panic!("missing export name {name}"))
    })
}
