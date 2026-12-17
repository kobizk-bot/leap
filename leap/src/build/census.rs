//! The structure census (`LEAP_STRUCTURE_CENSUS=FILE`, census builds only): the entries and bytes of each store, a JSON
//! line a store, appended to FILE in the zygote every 1000 installs and in a lane at its module's end.
//! `bench/memory-census/density.py` makes them a table of bytes per entry per store and process role. The native
//! stores' bytes are their entries times an entry's size (basis `sizeof`); the Lean small objects', walked in the
//! process's own chunks (basis `walked`), are keyed by shape: `lean-small:TAG/OBJS/SCALARS/KIND0/KIND1`
//! (`lean_rt::obj::CensusShape`).

/// The file the census appends to, when it runs.
pub(super) fn file() -> Option<std::path::PathBuf> { std::env::var_os("LEAP_STRUCTURE_CENSUS").map(Into::into) }

/// The Lean small objects' shapes a sample keeps, the largest by bytes.
const SHAPES: usize = 60;

/// Append to `path` the census of `m` and this thread's Lean small objects, for process role `role` (`zygote`,
/// `lane`) at `at` (the module a lane built, the installs a zygote made).
pub(super) fn append(path: &std::path::Path, m: &crate::meta::Meta, ps: &crate::parse::parsers::Parsers, role: &str, at: &str) {
    let mut rows: Vec<(String, usize, usize, &str)> = Vec::new();
    let names = m.st.names.len();
    rows.push(("names".into(), names, names * crate::name::Names::census_entry_bytes(), "sizeof"));
    let node = crate::expr::Exprs::census_node_bytes();
    let (persisted, local) = (m.st.ex.persisted_len(), m.st.ex.local_len());
    rows.push(("exprs-persisted".into(), persisted, persisted * node, "sizeof"));
    rows.push(("exprs-local".into(), local, local * node, "sizeof"));
    let ([imported, local, lane], one) = m.env.census_decoded();
    rows.push(("constants-decoded-imported".into(), imported, imported * one, "sizeof"));
    rows.push(("constants-decoded-local".into(), local, local * one, "sizeof"));
    rows.push(("constants-decoded-lane".into(), lane, lane * one, "sizeof"));
    let (added, one) = m.info.census_added();
    rows.push(("info-added".into(), added, added * one, "sizeof"));
    for (store, layers) in [("extra-mod-uses", m.info.extra_mod_uses.census_layers()),
                            ("indirect-mod-uses", m.info.indirect_mod_uses.census_layers())] {
        let ([base, own], [base_one, own_one]) = layers;
        rows.push((format!("{store}-base"), base, base * base_one, "sizeof"));
        rows.push((format!("{store}-lane"), own, own * own_one, "sizeof"));
    }
    let ([inherited, own], one) = ps.census_module_entries();
    rows.push(("parser-module-entries-inherited".into(), inherited, inherited * one, "sizeof"));
    rows.push(("parser-module-entries-lane".into(), own, own * one, "sizeof"));
    let (shapes, free) = lean_rt::obj::census_small_objects();
    let (count, bytes) = shapes.values().fold((0, 0), |(c, b), &(n, s)| (c + n, b + s));
    rows.push(("lean-small".into(), count, bytes, "walked"));
    rows.push(("lean-small-free".into(), 0, free, "walked"));
    let mut shapes: Vec<_> = shapes.into_iter().collect();
    shapes.sort_by_key(|&(_, (_, b))| std::cmp::Reverse(b));
    for ((t, objs, scalars, k0, k1), (n, b)) in shapes.into_iter().take(SHAPES) {
        rows.push((format!("lean-small:{t}/{objs}/{scalars}/{k0}/{k1}"), n, b, "walked"));
    }
    let mut out = String::new();
    for (store, entries, bytes, basis) in rows {
        out += &serde_json::json!({"role": role, "at": at, "store": store, "entries": entries, "bytes": bytes, "basis": basis})
            .to_string();
        out.push('\n');
    }
    use std::io::Write as _;
    let written = std::fs::OpenOptions::new().append(true).create(true).open(path).and_then(|mut f| f.write_all(out.as_bytes()));
    if let Err(e) = written { eprintln!("structure census: writing {}: {e}", path.display()); }
}
