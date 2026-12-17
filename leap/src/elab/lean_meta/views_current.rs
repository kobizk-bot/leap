//! lean-rt's typed views and call stubs are those `leap-views` generates from the meta layer's image.
#![forbid(unsafe_code)]

/// `leap/lean-rt/src/views.rs` is what `lake exe leap-views` makes of `views.list`, `calls.rs` of `calls.list` and
/// `overrides.rs` of `overrides.list`, at the meta layer's toolchain.
#[test]
fn views_are_current() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for (args, file) in [(&["../lean-rt/src/views.list"][..], "views.rs"), (&["calls", "../lean-rt/src/views.list", "../lean-rt/src/calls.list"][..], "calls.rs"),
        (&["overrides", "../lean-rt/src/views.list", "../lean-rt/src/overrides.list"][..], "overrides.rs")] {
        let out = std::process::Command::new("lake").args(["exe", "leap-views"]).args(args)
            .current_dir(root.join("lean-meta")).output().expect("running lake exe leap-views");
        assert!(out.status.success(), "leap-views failed: {}", String::from_utf8_lossy(&out.stderr));
        let checked_in = std::fs::read_to_string(root.join("lean-rt/src").join(file)).expect(file);
        assert!(out.stdout == checked_in.as_bytes(),
            "leap/lean-rt/src/{file} is not current: regenerate it with `lake exe leap-views {} > ../lean-rt/src/{file}` in leap/lean-meta", args.join(" "));
    }
}
