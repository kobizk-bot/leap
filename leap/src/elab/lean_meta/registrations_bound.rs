//! The runtime's primitives and the meta layer's overrides each replace a function of the toolchain.
#![forbid(unsafe_code)]

/// Every name registered as a primitive or override is a function of the toolchain's images or the host's own
/// (`unbound_registrations`; the host's own `leap.macro`, `leap.parser`, and the language server's `LeapServer` aside), and the registrations that name a
/// compiler specialization (a `_at_` or `spec_N` component), which a toolchain's compiler may name otherwise, are those
/// `specialization_overrides.txt` lists.
#[test]
fn registrations_bind_toolchain_functions() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        // The toolchain's library and the meta layer's build, as `lean --print-libdir` and `lake build` place them.
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let out = std::process::Command::new("lean").arg("--print-libdir").current_dir(root.join("lean-meta")).output().expect("running lean");
        let lib = String::from_utf8(out.stdout).expect("utf-8");
        let path = format!("{}:{}", lib.trim(), root.join("lean-meta/.lake/build/lib/lean").display());
        // Three namespaces have no image here: `leap.macro` and `leap.parser` (host-created closures),
        // and `LeapServer`, the language server's adapter, which leap's language server builds.
        let names: Vec<String> = super::toolchain_images(&path).into_iter().map(|(n, _)| n).collect();
        let (rt, _) = super::load_rt::<crate::meta::Meta>(super::load_images(&path, names), None);
        let unbound: Vec<&str> = rt.unbound_registrations().into_iter()
            .filter(|n| !n.starts_with("leap.macro.") && !n.starts_with("leap.parser.") && !n.starts_with("LeapServer.")).collect();
        assert!(unbound.is_empty(), "registered names that no toolchain function has:\n{}", unbound.join("\n"));
        let specializations: Vec<&str> = rt.registered_names().into_iter()
            .filter(|n| n.split('.').any(|c| c == "_at_" || c.strip_prefix("spec_").is_some_and(|i| i.parse::<u32>().is_ok())))
            .collect();
        let listed: Vec<&str> = include_str!("specialization_overrides.txt").lines().collect();
        if specializations != listed {
            eprintln!("registrations naming a specialization:\n{}", specializations.join("\n"));
        }
        assert_eq!(specializations, listed, "specialization_overrides.txt is not the list of registrations naming a specialization");
    }).unwrap().join().unwrap();
}
