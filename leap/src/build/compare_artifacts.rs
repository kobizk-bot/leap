#![forbid(unsafe_code)]
//! Compare a workspace build's published artifacts against an external stock export.
use super::deps::{self, DependencySet};
use super::driver::{deps_snapshot, imported_renames, visible_renames};
use super::equiv::{self, ModuleOutput};
use super::module_data::ModuleData;
use crate::artifact::{self, Hash, Origin, Section};
use crate::env::Store;
use crate::modules::Modules;
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
use std::fs;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::{Condvar, Mutex};

/// Compare each built module in `status` to stock, using the exact artifacts in `set` for both its output and imports:
/// its declarations, records and parser entries, and the elaboration data its importers read, which `meta-export`
/// writes from its artifact ([`importer_records`]), against stock's records. A module converted from stock's `.olean`
/// (its row's `olean`) is compared as a built one; the set holds no other stand-in.
pub(crate) fn compare(set_dir: &Path, status: &Path, export: &Path, records: &Path, parser: &Path, out: &Path) {
    let (targets, converted) = built_artifacts(status);
    let set = DependencySet::load(set_dir);
    for m in &set.modules {
        let name = m.header.module.as_str();
        assert!(m.header.origin == Origin::Built || converted.contains(name), "{name}: the workspace set has a stock stand-in of it");
    }
    let mut seen = FxHashSet::default();
    let indices: Vec<_> = set.names().enumerate().filter_map(|(k, name)| {
        assert!(seen.insert(name), "{name}: duplicate module in workspace set");
        let hash = targets.get(name)?;
        assert_eq!(&set.modules[k].hash, hash, "{name}: the set and build status disagree about the artifact");
        Some(k)
    }).collect();
    assert_eq!(targets.len(), indices.len(), "the set lacks artifacts named in the build status");

    let names = read(&export.join("modules.txt"));
    assert_eq!(read(&records.join("modules.txt")), names, "stock's declarations and records have different module orders");
    let stock_index: FxHashMap<_, _> = names.lines().enumerate().map(|(k, name)| (name, k)).collect();
    let stock_visibility = read(&export.join("visibility.jsonl"));
    let stock_visibility: Vec<_> = stock_visibility.lines().collect();
    assert_eq!(stock_visibility.len(), stock_index.len(), "stock visibility covers a different module list");

    fs::create_dir_all(out).expect("create comparison directory");
    let meta_jobs = worker_count(8, 3);
    let cmp_jobs = worker_count(8, 2);
    let snap = out.join("snap");
    let views_root = out.join("views");
    let _ = fs::remove_dir_all(&views_root);

    // Overlap `importer_records` (`meta-export` subprocesses) with preparing the local snapshot, parser export,
    // base renames, and the comparison DAG.
    let importer_dir = out.join("importer-meta");
    let (importer, (_lease, mut meta, stock_parsers, base, base_json, dag)) = std::thread::scope(|s| {
        let importer_handle = s.spawn(|| importer_records(set_dir, &set, &indices, &importer_dir, meta_jobs));

        let lease = deps_snapshot(&set, &snap, &set.dir)
            .unwrap_or_else(|e| crate::cli::fail(&format!("prepare dependency snapshot: {e}")));
        let mut meta = crate::load(snap.to_str().expect("snapshot path"));
        let modules = Modules::load_cached(&snap, &mut meta.st.names, &meta.env);
        meta.info.cache_views(&views_root.join("0"));
        meta.info.plan_views(&modules, indices.iter().map(|&k| k as u32));
        meta.modules = Some(modules);
        let parse = crate::parse::state::Export::load(parser.to_str().expect("parser export path"), &mut meta.st.names);
        let stock_parsers: Vec<Value> = indices.iter().map(|&k| {
            let name = set.modules[k].header.module.as_str();
            let m = parse.materialize_module(name).unwrap_or_else(|| panic!("{name}: missing from stock parser export"));
            equiv::parser_entries(&meta.st.names, &m)
        }).collect();
        drop(parse);
        // Base modules supply their recorded pairs. Each workspace module supplies pairs from this comparison.
        let base_pairs: FxHashMap<_, _> = deps::renames(&set.module_data(), &mut meta.st.names).into_iter().enumerate()
            .filter(|(k, pairs)| !pairs.is_empty() && !targets.contains_key(set.modules[*k].header.module.as_str()))
            .map(|(k, pairs)| (k as u32, pairs)).collect();
        let base = visible_renames(&base_pairs, |_| true);
        let base_json: Vec<(Value, Value)> = base.iter()
            .map(|(&a, &b)| (crate::record::name_json(&meta.st.names, a), crate::record::name_json(&meta.st.names, b)))
            .collect();
        let dag = build_dag(&set, &indices);

        let importer = importer_handle.join().expect("importer_records thread panicked");
        (importer, (lease, meta, stock_parsers, base, base_json, dag))
    });

    let results = if cmp_jobs <= 1 || indices.len() <= 1 {
        compare_sequential(
            &mut meta, &set, &indices, export, records, &stock_index, &stock_visibility,
            &stock_parsers, &base, &importer,
        )
    } else {
        compare_parallel(
            meta, &snap, &views_root, &set, &indices, export, records, &stock_index, &stock_visibility,
            &stock_parsers, base, &base_json, &importer, dag, cmp_jobs.min(indices.len()),
        )
    };

    let _ = fs::remove_dir_all(&views_root);
    let mut rows = BufWriter::new(fs::File::create(out.join("status.jsonl")).expect("create comparison status"));
    for row in results {
        writeln!(rows, "{row}").expect("write comparison status");
    }
    rows.flush().expect("flush comparison status");
}

struct TargetDag {
    in_deg: Vec<usize>,
    dependents: Vec<Vec<usize>>,
    height: Vec<usize>,
}

/// Build the target dependency DAG over `indices` from `set.modules[*].header.direct`.
/// Handles any subset of modules, propagating target predecessors through non-target intermediaries if any exist.
fn build_dag(set: &DependencySet, indices: &[usize]) -> TargetDag {
    let mod_index: FxHashMap<&str, usize> = set.names().enumerate().map(|(k, name)| (name, k)).collect();
    let direct: Vec<Vec<usize>> = set.modules.iter().enumerate().map(|(k, module)| {
        module.header.direct.iter().map(|d| {
            let dep_k = *mod_index.get(d.module.as_str())
                .unwrap_or_else(|| panic!("{} imports {}, which its dependency set lacks", module.header.module, d.module));
            assert!(dep_k < k, "{} imports {}, which comes later in its dependency set", module.header.module, d.module);
            dep_k
        }).collect()
    }).collect();
    build_dag_from_edges(&direct, indices)
}

fn build_dag_from_edges(direct: &[Vec<usize>], indices: &[usize]) -> TargetDag {
    let n = indices.len();
    let pos_of_mod: FxHashMap<usize, usize> = indices.iter().enumerate().map(|(pos, &k)| (k, pos)).collect();
    let mut non_target_preds: Vec<Vec<usize>> = vec![Vec::new(); direct.len()];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_deg: Vec<usize> = vec![0; n];

    for (k, deps) in direct.iter().enumerate() {
        let mut preds = Vec::new();
        for &dep_k in deps {
            assert!(dep_k < k, "import order violation: {dep_k} >= {k}");
            if let Some(&dep_pos) = pos_of_mod.get(&dep_k) {
                preds.push(dep_pos);
            } else if !non_target_preds[dep_k].is_empty() {
                preds.extend_from_slice(&non_target_preds[dep_k]);
            }
        }
        if preds.is_empty() { continue; }
        preds.sort_unstable();
        preds.dedup();
        if let Some(&pos) = pos_of_mod.get(&k) {
            for dep_pos in preds {
                assert!(dep_pos < pos, "target import order violation");
                dependents[dep_pos].push(pos);
                in_deg[pos] += 1;
            }
        } else {
            non_target_preds[k] = preds;
        }
    }

    let mut height = vec![1usize; n];
    for pos in (0..n).rev() {
        let h = dependents[pos].iter().map(|&d| height[d]).max().unwrap_or(0);
        height[pos] = h + 1;
    }
    TargetDag { in_deg, dependents, height }
}

#[allow(clippy::too_many_arguments)]
fn compare_one(
    meta: &mut crate::meta::Meta,
    set: &DependencySet,
    k: usize,
    export: &Path,
    records_dir: &Path,
    stock_index: &FxHashMap<&str, usize>,
    stock_visibility: &[&str],
    stock_parser: &Value,
    known: &[(Name, Name)],
    importer: &FxHashMap<String, String>,
) -> (Value, Vec<(Value, Value)>, Vec<(Name, Name)>) {
    let module = &set.modules[k];
    let name = module.header.module.as_str();
    let stock = *stock_index.get(name).unwrap_or_else(|| panic!("{name}: missing from stock declarations"));
    let stock_bin = fs::read(export.join(format!("{stock}.bin"))).unwrap_or_else(|e| panic!("{name}: stock declarations: {e}"));
    let stock_records = read(&records_dir.join(format!("{stock}.jsonl")));
    let stock_visibility: Value = serde_json::from_str(stock_visibility[stock]).expect("stock visibility");

    let artifact = module.open_whole();
    let section = |kind| artifact.section(kind).unwrap_or_else(|e| panic!("{name}: {e}"));
    let constants = section(Section::Constants);
    let data: ModuleData = crate::json::from_slice_deep(section(Section::Module)).expect("artifact module data");
    let raw_records = section(Section::Records);
    let decoded_records;
    let records: &str = if crate::record_bin::is_binary(raw_records) {
        let mut tmp_names = crate::name::Names::new();
        let recs = crate::record_bin::decode(&mut tmp_names, raw_records).expect("artifact binary records");
        decoded_records = recs.iter().map(|r| format!("{}\n", r.to_json(&tmp_names))).collect::<String>();
        &decoded_records
    } else {
        std::str::from_utf8(raw_records).expect("UTF-8 artifact records")
    };
    let (store, consts) = crate::ingest::read_module(std::mem::replace(&mut meta.st, Store::empty()), constants);
    meta.st = store;
    let consts: Vec<_> = consts.iter().collect();
    let (names, report, difference) = equiv::module(meta, &consts,
        ModuleOutput { constants: &stock_bin, records: &stock_records, visibility: &stock_visibility, parser: stock_parser },
        ModuleOutput { constants, records, visibility: &data.visibility, parser: &data.parser }, known);

    let (matched_json, matched_local) = if report.matched_renames.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        let mut mj = Vec::with_capacity(report.matched_renames.len());
        let mut ml = Vec::with_capacity(report.matched_renames.len());
        for &(a, b) in &report.matched_renames {
            let aj = crate::record::name_json(&names, a);
            let bj = crate::record::name_json(&names, b);
            let al = crate::info::name(&mut meta.st.names, &aj);
            let bl = crate::info::name(&mut meta.st.names, &bj);
            mj.push((aj, bj));
            ml.push((al, bl));
        }
        (mj, ml)
    };

    let mut entries = equiv::Report { renamed: report.renamed.clone(), one_sided: report.one_sided.clone(),
        aux_namespaces: report.aux_namespaces.clone(), ..Default::default() };
    equiv::records(&names, &stock_records, importer.get(name).map_or("", String::as_str), &mut entries);
    let by_kind = |records: &[String]| {
        let mut counts: BTreeMap<&str, usize> = Default::default();
        for r in records { *counts.entry(entries.record_kinds.get(r).map_or("", String::as_str)).or_default() += 1; }
        counts
    };
    // Compatible: the module's own output and the data its importers read are stock's.
    let difference = difference.or_else(|| entries.first_difference(&names));
    let row = json!({"module": name, "artifact": artifact::hex(&module.hash),
        "compatible": difference.is_none(), "firstDifference": difference,
        "entryDifferences": {"missing": by_kind(&entries.missing_records), "extra": by_kind(&entries.extra_records)}});
    (row, matched_json, matched_local)
}

#[allow(clippy::too_many_arguments)]
fn compare_sequential(
    meta: &mut crate::meta::Meta,
    set: &DependencySet,
    indices: &[usize],
    export: &Path,
    records_dir: &Path,
    stock_index: &FxHashMap<&str, usize>,
    stock_visibility: &[&str],
    stock_parsers: &[Value],
    base: &FxHashMap<Name, Name>,
    importer: &FxHashMap<String, String>,
) -> Vec<Value> {
    let mut renamed = FxHashMap::default();
    let mut results = Vec::with_capacity(indices.len());
    for (pos, &k) in indices.iter().enumerate() {
        meta.reset();
        meta.begin_heartbeats();
        let native_name = meta.modules.as_ref().expect("artifact modules").name(k as u32);
        meta.enter_module(native_name);
        let visible = meta.modules.as_ref().expect("artifact modules").visible(k as u32);
        let known: Vec<_> = imported_renames(base, &renamed, |owner| visible.contains(owner)).into_iter().collect();
        let (row, _, matched_local) = compare_one(
            meta, set, k, export, records_dir, stock_index, stock_visibility, &stock_parsers[pos], &known, importer,
        );
        if !matched_local.is_empty() {
            renamed.insert(k as u32, matched_local);
        }
        results.push(row);
    }
    results
}

#[allow(clippy::too_many_arguments)]
fn compare_parallel(
    meta0: crate::meta::Meta,
    snap: &Path,
    views_root: &Path,
    set: &DependencySet,
    indices: &[usize],
    export: &Path,
    records_dir: &Path,
    stock_index: &FxHashMap<&str, usize>,
    stock_visibility: &[&str],
    stock_parsers: &[Value],
    base0: FxHashMap<Name, Name>,
    base_json: &[(Value, Value)],
    importer: &FxHashMap<String, String>,
    dag: TargetDag,
    workers: usize,
) -> Vec<Value> {
    struct Sched {
        ready: BinaryHeap<(usize, Reverse<usize>)>,
        in_deg: Vec<usize>,
        done: Vec<bool>,
        remaining: usize,
        aborted: bool,
        renamed: FxHashMap<u32, Vec<(Value, Value)>>,
        results: Vec<Option<Value>>,
    }

    struct AbortGuard<'a> {
        sched: &'a (Mutex<Sched>, Condvar),
        armed: bool,
    }
    impl Drop for AbortGuard<'_> {
        fn drop(&mut self) {
            if self.armed {
                if let Ok(mut g) = self.sched.0.lock() {
                    g.aborted = true;
                    self.sched.1.notify_all();
                }
            }
        }
    }

    let n = indices.len();
    let mut ready = BinaryHeap::new();
    for pos in 0..n {
        if dag.in_deg[pos] == 0 {
            ready.push((dag.height[pos], Reverse(pos)));
        }
    }
    assert!(!ready.is_empty() || n == 0, "comparison target DAG has a cycle");

    let shared = (
        Mutex::new(Sched {
            ready,
            in_deg: dag.in_deg,
            done: vec![false; n],
            remaining: n,
            aborted: false,
            renamed: FxHashMap::default(),
            results: vec![None; n],
        }),
        Condvar::new(),
    );
    let dependents = &dag.dependents;
    let height = &dag.height;

    let run_worker = |mut meta: crate::meta::Meta, base: FxHashMap<Name, Name>| {
        let mut guard = AbortGuard { sched: &shared, armed: true };
        let mut local_renamed: FxHashMap<u32, Vec<(Name, Name)>> = FxHashMap::default();
        loop {
            let pos = {
                let mut g = shared.0.lock().expect("scheduler lock");
                while g.ready.is_empty() && g.remaining > 0 && !g.aborted {
                    g = shared.1.wait(g).expect("scheduler wait");
                }
                if g.aborted || g.remaining == 0 {
                    break;
                }
                g.ready.pop().expect("ready target").1.0
            };

            let k = indices[pos];
            meta.reset();
            meta.begin_heartbeats();
            let native_name = meta.modules.as_ref().expect("artifact modules").name(k as u32);
            meta.enter_module(native_name);
            let visible = meta.modules.as_ref().expect("artifact modules").visible(k as u32);

            let newly_visible: Vec<(u32, Vec<(Value, Value)>)> = {
                let g = shared.0.lock().expect("scheduler lock");
                for (p, &dep_k) in indices.iter().enumerate() {
                    if p != pos && visible.contains(dep_k as u32) {
                        assert!(g.done[p], "{}: visible target dependency {} was not compared first",
                            set.modules[k].header.module, set.modules[dep_k].header.module);
                    }
                }
                g.renamed.iter()
                    .filter(|&(&owner, _)| visible.contains(owner) && !local_renamed.contains_key(&owner))
                    .map(|(&owner, pairs)| (owner, pairs.clone()))
                    .collect()
            };
            for (owner, pairs) in newly_visible {
                let interned: Vec<(Name, Name)> = pairs.iter()
                    .map(|(a, b)| (crate::info::name(&mut meta.st.names, a), crate::info::name(&mut meta.st.names, b)))
                    .collect();
                local_renamed.insert(owner, interned);
            }

            let known: Vec<_> = imported_renames(&base, &local_renamed, |owner| visible.contains(owner)).into_iter().collect();
            let (row, matched_json, matched_local) = compare_one(
                &mut meta, set, k, export, records_dir, stock_index, stock_visibility, &stock_parsers[pos], &known, importer,
            );
            if !matched_local.is_empty() {
                local_renamed.insert(k as u32, matched_local);
            }

            let mut g = shared.0.lock().expect("scheduler lock");
            if !matched_json.is_empty() {
                g.renamed.insert(k as u32, matched_json);
            }
            g.results[pos] = Some(row);
            g.done[pos] = true;
            g.remaining -= 1;
            let mut pushed = 0usize;
            for &dep_pos in &dependents[pos] {
                g.in_deg[dep_pos] -= 1;
                if g.in_deg[dep_pos] == 0 {
                    g.ready.push((height[dep_pos], Reverse(dep_pos)));
                    pushed += 1;
                }
            }
            if g.remaining == 0 || pushed > 1 {
                shared.1.notify_all();
            } else if pushed == 1 {
                shared.1.notify_one();
            }
        }
        guard.armed = false;
    };

    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(workers - 1);
        for tid in 1..workers {
            let run = &run_worker;
            handles.push(s.spawn(move || {
                let mut t_meta = crate::load(snap.to_str().expect("snapshot path"));
                let modules = Modules::load_cached(snap, &mut t_meta.st.names, &t_meta.env);
                t_meta.info.cache_views(&views_root.join(tid.to_string()));
                t_meta.info.plan_views(&modules, indices.iter().map(|&k| k as u32));
                t_meta.modules = Some(modules);
                let t_base: FxHashMap<Name, Name> = base_json.iter()
                    .map(|(a, b)| (crate::info::name(&mut t_meta.st.names, a), crate::info::name(&mut t_meta.st.names, b)))
                    .collect();
                run(t_meta, t_base);
            }));
        }
        run_worker(meta0, base0);
        for h in handles {
            h.join().expect("comparison worker thread panicked");
        }
    });

    let g = shared.0.into_inner().expect("scheduler lock");
    assert_eq!(g.remaining, 0, "comparison DAG stalled with {} targets remaining", g.remaining);
    g.results.into_iter().map(|r| r.expect("missing comparison row")).collect()
}

/// Worker concurrency budget, respecting `LEAP_COMPARE_JOBS`, available CPUs, and available memory.
fn worker_count(cap: usize, gib_per_worker: usize) -> usize {
    if let Ok(val) = std::env::var("LEAP_COMPARE_JOBS") {
        if let Ok(n) = val.trim().parse::<usize>() && n >= 1 {
            return n.min(cap).max(1);
        }
    }
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mem_cap = mem_available_gib()
        .map_or(cpus, |avail| (avail.saturating_sub(2) / gib_per_worker.max(1)).max(1));
    cpus.min(cap).min(mem_cap).max(1)
}

fn mem_available_gib() -> Option<usize> {
    let text = fs::read_to_string("/proc/meminfo").ok()?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("MemAvailable:") {
            let kib: usize = rest.split_whitespace().next()?.parse().ok()?;
            return Some(kib / (1024 * 1024));
        }
    }
    None
}

/// The elaboration data the importers of each of the modules `indices` of `set` read, by module: `meta-export`'s records
/// of the modules from their artifacts in the set at `set_dir` (stock's metadata format, as `TermElab.lean meta` writes
/// stock's), written under `dir`. An executable's root (a module compiling `main`) is exported alone: every one defines
/// `main`, so no two can be imported together; the other modules are exported together in parallel chunks that each
/// import the full joint set and emit their own balanced slice.
fn importer_records(set_dir: &Path, set: &DependencySet, indices: &[usize], dir: &Path, jobs: usize) -> FxHashMap<String, String> {
    #[derive(serde::Deserialize)]
    struct Compiled {
        #[serde(default)]
        ir_decls: Option<Vec<String>>,
    }
    let _ = fs::remove_dir_all(dir);
    let mut joint: Vec<(&str, u64)> = Vec::new();
    let mut exe_roots: Vec<&str> = Vec::new();
    for &k in indices {
        let module = &set.modules[k];
        let name = module.header.module.as_str();
        let a = module.open();
        let data: Compiled = serde_json::from_slice(a.section(Section::Module).unwrap_or_else(|e| panic!("{name}: {e}")))
            .expect("artifact module data");
        if data.ir_decls.is_some_and(|decls| decls.iter().any(|d| d == "main")) {
            exe_roots.push(name);
        } else {
            let weight = fs::metadata(&module.path).map_or(1, |m| m.len().max(1));
            joint.push((name, weight));
        }
    }
    if joint.is_empty() && exe_roots.is_empty() {
        return FxHashMap::default();
    }

    let exe = std::env::current_exe().expect("this executable");
    // Materialize `Leap.TermElab` and warm its dependency snapshot once before spawning parallel `meta-export` workers.
    let prep = std::process::Command::new(&exe)
        .arg("meta-export").arg("--prepare").arg(set_dir)
        .env_remove("LEAP_BUILD_CACHE")
        .stdin(std::process::Stdio::null()).status().expect("prepare meta-export");
    assert!(prep.success(), "meta-export --prepare ended with {prep}");

    let joint_imports: Vec<&str> = joint.iter().map(|&(name, _)| name).collect();
    // Each task is (imports_to_load, modules_to_emit).
    let exe_count = exe_roots.len();
    let mut tasks: Vec<(Vec<&str>, Vec<&str>)> = exe_roots.into_iter().map(|name| (vec![name], vec![name])).collect();
    if !joint.is_empty() {
        let num_chunks = joint.len().div_ceil(8).min(jobs.max(1)).max(1);
        if num_chunks == 1 {
            tasks.push((joint_imports.clone(), joint_imports.clone()));
        } else {
            // Largest-artifact-first bin packing so every `meta-export` worker emits comparable work.
            let mut weighted = joint;
            weighted.sort_unstable_by(|a, b| b.1.cmp(&a.1));
            let mut bins: Vec<(u64, Vec<&str>)> = vec![(0, Vec::new()); num_chunks];
            for (name, weight) in weighted {
                let bin = bins.iter_mut().min_by_key(|(w, _)| *w).expect("non-empty bins");
                bin.0 += weight;
                bin.1.push(name);
            }
            for (_, chunk) in bins {
                if !chunk.is_empty() {
                    tasks.push((joint_imports.clone(), chunk));
                }
            }
        }
    }

    let joint_chunks = tasks.len().saturating_sub(exe_count);
    let pool = jobs.min(tasks.len()).max(1);
    let next = Mutex::new(0usize);
    let outputs: Mutex<Vec<(bool, FxHashMap<String, String>, String, u64)>> = Mutex::new(Vec::with_capacity(tasks.len()));
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(pool);
        for _ in 0..pool {
            handles.push(s.spawn(|| loop {
                let g = {
                    let mut idx = next.lock().expect("meta-export queue");
                    if *idx >= tasks.len() { break; }
                    let cur = *idx;
                    *idx += 1;
                    cur
                };
                let (imports, only) = &tasks[g];
                let out_dir = dir.join(g.to_string());
                let out = std::process::Command::new(&exe)
                    .arg("meta-export").arg(set_dir).arg(&out_dir).args(imports).arg("--").args(only)
                    // Its builds' caches are the user's, apart from the comparison's own (`LEAP_BUILD_CACHE`), whose
                    // dependency snapshot of the set is the comparison's.
                    .env_remove("LEAP_BUILD_CACHE")
                    .stdin(std::process::Stdio::null()).output().expect("run meta-export");
                let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
                assert!(out.status.success(), "meta-export of chunk {g} ({} modules) ended with {}:\n{text}",
                    only.len(), out.status);
                let head_simprocs = fs::read_to_string(out_dir.join("head.jsonl"))
                    .map_or(0, |h| h.lines().filter(|l| !l.is_empty()).count() as u64);
                let mut part = FxHashMap::default();
                for (i, name) in read(&out_dir.join("modules.txt")).lines().enumerate() {
                    let file = out_dir.join(format!("{i}.jsonl"));
                    if file.is_file() {
                        part.insert(name.to_owned(), read(&file));
                    }
                }
                outputs.lock().expect("meta-export outputs").push((g >= exe_count, part, text, head_simprocs));
            }));
        }
        for h in handles {
            h.join().expect("meta-export worker thread panicked");
        }
    });

    let mut records = FxHashMap::default();
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    let mut extra_lines = Vec::new();
    let mut joint_head_simprocs = 0u64;
    for (is_joint, part, text, head_simprocs) in outputs.into_inner().expect("meta-export outputs") {
        records.extend(part);
        if is_joint && joint_head_simprocs == 0 {
            joint_head_simprocs = head_simprocs;
        }
        for line in text.lines() {
            if let Some((kind, num)) = line.split_once(": ")
                && !kind.is_empty()
                && !kind.contains(' ')
                && let Ok(c) = num.trim().parse::<u64>()
            {
                *counts.entry(kind.to_owned()).or_default() += c;
            } else if !line.is_empty() {
                extra_lines.push(line.to_owned());
            }
        }
    }
    if joint_chunks > 1 && joint_head_simprocs > 0 {
        if let Some(c) = counts.get_mut("simproc") {
            *c = c.saturating_sub((joint_chunks as u64 - 1) * joint_head_simprocs);
        }
    }
    let mut stdout = std::io::stdout().lock();
    for line in extra_lines {
        let _ = writeln!(stdout, "{line}");
    }
    for (kind, count) in counts {
        let _ = writeln!(stdout, "{kind}: {count}");
    }
    records
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The built rows name the artifacts to compare, and which of them are conversions of stock's `.olean` files. Failed and
/// blocked modules have no output.
fn built_artifacts(status: &Path) -> (FxHashMap<String, Hash>, FxHashSet<String>) {
    let mut seen = FxHashSet::default();
    let mut targets = FxHashMap::default();
    let mut converted = FxHashSet::default();
    for line in read(status).lines() {
        let row: Value = serde_json::from_str(line).expect("build status row");
        let name = row["module"].as_str().expect("build status module");
        assert!(seen.insert(name.to_owned()), "{name}: duplicate build status");
        // No stand-in of a stock reference's export: a module built over stand-ins is over conversions, which the set's
        // check in `compare` finds are its only stand-ins.
        assert!(row["standIn"] != true, "{name}: a stock stand-in");
        if row["olean"] == true { converted.insert(name.to_owned()); }
        if row["status"] == "built" {
            let hash = row["artifact"].as_str().expect("built module's artifact");
            targets.insert(name.to_owned(), artifact::of_hex(hash).expect("artifact hash"));
        }
    }
    (targets, converted)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn target_dag_propagates_through_non_target_intermediaries() {
        // 0: Base, 1: T0 -> [0], 2: Mid -> [1], 3: T1 -> [2], 4: T2 -> [1, 3]
        let direct = vec![vec![], vec![0], vec![1], vec![2], vec![1, 3]];
        let dag = build_dag_from_edges(&direct, &[1, 3, 4]);
        assert_eq!(dag.in_deg, vec![0, 1, 2]);
        assert_eq!(dag.dependents[0], vec![1, 2]);
        assert_eq!(dag.dependents[1], vec![2]);
        assert!(dag.dependents[2].is_empty());
        assert_eq!(dag.height, vec![3, 2, 1]);
    }
}
