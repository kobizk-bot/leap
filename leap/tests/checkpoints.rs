use std::path::PathBuf;
use std::process::Command;

// The parser lives in the binary. Use its lexer and token table to stage the fixture's import graph.
#[path = "../src/parse/chars.rs"]
mod chars;
#[allow(dead_code)]
#[path = "../src/parse/lex.rs"]
mod lex;
#[allow(dead_code)]
#[path = "../src/parse/tokens.rs"]
mod tokens;

/// A fixture project's directory, and the pinned project whose dependency data it builds on.
struct Project(PathBuf, &'static str);

impl Project {
    fn temporary(name: &'static str) -> Self {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let k = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("leap-checkpoints-{}-{k}-{nonce}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        Self(path, name)
    }

    fn lean_path(&self, scratch: &std::path::Path) -> String {
        let path = scratch.join(format!("verif-elab/{}-env/lean-path.txt", self.1));
        let dependencies = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let meta = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean-meta/.lake/build/lib/lean");
        format!("{}:{}", dependencies.trim(), meta.display())
    }
}

/// The pinned project a fixture module belongs to: its dependency environment, parser export and kernel export are
/// the fixture's.
fn pinned_project(module: &str) -> &'static str {
    match module.split('.').next().unwrap() {
        "CompPoly" => "comppoly",
        "Aeneas" | "AeneasMeta" => "aeneas",
        root => panic!("fixture module {module}: {root} is no pinned project's (CompPoly, Aeneas)"),
    }
}

/// The build cache every fixture build of this test run shares (`LEAP_BUILD_CACHE`): one dependency snapshot and one
/// kernel image per dependency set, removed when the run exits.
static RUN_CACHE: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();

/// The fixture builds running at once, at most one per 4 GiB of the memory available when the run started.
static RUNNING: std::sync::Mutex<usize> = std::sync::Mutex::new(0);
static FINISHED: std::sync::Condvar = std::sync::Condvar::new();

fn build_slots() -> usize {
    static SLOTS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *SLOTS.get_or_init(|| {
        let meminfo = std::fs::read_to_string("/proc/meminfo").unwrap();
        let available_kib: usize = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:"))
            .and_then(|v| v.split_whitespace().next()?.parse().ok()).expect("MemAvailable");
        (available_kib >> 22).max(1)
    })
}

fn run_cache() -> &'static std::path::Path {
    RUN_CACHE.get_or_init(|| {
        let dir = std::env::temp_dir().join(format!("leap-fixture-cache-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        leap_sys::process::remove_dir_at_exit(dir.clone());
        dir
    })
}

/// A fixture project's builds keep their dependency snapshot in the run's cache (`run_cache`), not under the project.
impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn exported_mod_uses(source: &str) -> Vec<String> {
    let project = check_project(&[("CompPoly", source)]);
    let metadata = std::fs::read_to_string(project.0.join("out/CompPoly.jsonl")).unwrap();
    metadata.lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .filter_map(|record| record["extraModUse"].as_array().map(|name| {
            name.iter().map(|part| part.as_str().unwrap()).collect::<Vec<_>>().join(".")
        })).collect()
}

fn extra_mod_use_modules(source: &str) -> Vec<String> {
    let mut modules = exported_mod_uses(source);
    modules.sort_unstable();
    modules
}

fn rows(out: &std::path::Path) -> Vec<serde_json::Value> {
    std::fs::read_to_string(out.join("status.jsonl")).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

/// Each built module's artifact hash, from the status rows of the build in `out`.
fn artifacts(out: &std::path::Path) -> std::collections::BTreeMap<String, String> {
    std::fs::read_to_string(out.join("status.jsonl")).unwrap().lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .filter(|row| row["status"] == "built")
        .map(|row| (row["module"].as_str().unwrap().to_owned(), row["artifact"].as_str().unwrap().to_owned()))
        .collect()
}

fn trace(out: &std::path::Path) -> Vec<serde_json::Value> {
    std::fs::read_to_string(out.join("trace.jsonl")).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

/// `f` of each IR declaration of `module` in the build of `project`.
fn ir_decls<T>(project: &Project, module: &str, f: impl Fn(lean_rt::obj::Ref<'_>) -> T) -> Vec<T> {
    let out = project.0.join("out");
    let row = std::fs::read_to_string(out.join("status.jsonl")).unwrap().lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap()).find(|row| row["module"] == module).unwrap();
    let hash = leap_elab::artifact::of_hex(row["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
    let (offset, len, digest) = artifact.place(leap_elab::artifact::Section::Ir).unwrap();
    let region = lean_rt::region::map_section(&artifact.path, &artifact.file, offset, len, &digest).unwrap();
    lean_rt::images::Images::index_entries(region.root()).get("Lean.IR.declMapExt")
        .map_or_else(Vec::new, |&decls| (0..decls.array_size()).map(|k| f(decls.array_get(k))).collect())
}

fn ir_names(project: &Project, module: &str) -> Vec<String> {
    ir_decls(project, module, |d| d.field(0).downcast::<lean_rt::views::Name>().unwrap().to_string())
}

/// Lean object `o` written out whole: constructors with their tags, scalar fields and fields, arrays, strings and
/// scalar arrays.
fn object_text(o: lean_rt::obj::Ref<'_>) -> String {
    use lean_rt::obj::ObjKind;
    if o.is_scalar() { return format!("#{}", o.unbox()); }
    match o.object_kind() {
        ObjKind::Ctor(t) => {
            let fields: Vec<String> = (0..o.num_objs()).map(|i| object_text(o.field(i))).collect();
            format!("{t}{:?}({})", o.scalars(), fields.join(" "))
        }
        ObjKind::Array => format!("[{}]", (0..o.array_size()).map(|i| object_text(o.array_get(i))).collect::<Vec<_>>().join(" ")),
        ObjKind::String => format!("{:?}", o.str()),
        ObjKind::ScalarArray => format!("{:?}", o.scalar_array().1),
        kind => panic!("an object of kind {kind:?} in IR"),
    }
}

/// Stage the pinned dependency data in `project` (export, metadata, parser export). A fixture module that is its own
/// stock version is a `module` file and imports as its header says, in the export's visibility and import graph and
/// the parser export alike, as stock's export of its source would.
fn stage_inputs(project: &Project, files: &[(&str, &str)], on_stock: &[&str]) {
    let env = scratch().join(format!("verif-elab/{}-env", project.1));
    for (dir, from) in [("export", env.join("modules")), ("meta", env.join("meta"))] {
        let stage = project.0.join(dir);
        std::fs::create_dir(&stage).unwrap();
        for entry in std::fs::read_dir(&from).unwrap() {
            let entry = entry.unwrap();
            std::os::unix::fs::symlink(entry.path(), stage.join(entry.file_name())).unwrap();
        }
    }
    let export = project.0.join("export");
    let modules = std::fs::read_to_string(export.join("modules.txt")).unwrap();
    let index = |name: &str| modules.lines().position(|line| line == name);
    let pinned = |name: &str| index(name).unwrap_or_else(|| panic!("{name} is not a module of the pinned {} environment", project.1));
    let imports = std::fs::read_to_string(export.join("imports.txt")).unwrap();
    let mut rows: Vec<String> = imports.lines().map(str::to_owned).collect();
    let mut headers = std::collections::HashMap::new();
    let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).unwrap();
    let mut visibility: Vec<String> = visibility.lines().map(str::to_owned).collect();
    for &(module, source) in files.iter().filter(|(module, _)| !on_stock.contains(module)) {
        let (is_module, imports) = header(source);
        let mut row: serde_json::Value = serde_json::from_str(&visibility[pinned(module)]).unwrap();
        row["module"] = serde_json::json!(is_module);
        visibility[pinned(module)] = row.to_string();
        // The pinned environment is the project's dependencies' import closure; a fixture imports within it.
        for i in &imports {
            assert!(index(&i.module).is_some(),
                "fixture {module} imports {}, which the pinned {} environment does not have: it holds {}'s import closure; \
                name the fixture after a module of a project whose closure has it", i.module, project.1, project.1);
        }
        rows[pinned(module)] = imports.iter().map(|i| {
            format!("{}{}{}{}", pinned(&i.module), if i.exported { "p" } else { "" }, if i.all { "a" } else { "" }, if i.meta { "m" } else { "" })
        }).collect::<Vec<_>>().join(" ");
        let imports: Vec<_> = imports.iter().map(|i| serde_json::json!({
            "all": i.all, "exported": i.exported, "meta": i.meta, "module": i.module.split('.').collect::<Vec<_>>(),
        })).collect();
        headers.insert(serde_json::json!(module.split('.').collect::<Vec<_>>()), serde_json::Value::Array(imports));
    }
    replace(&export.join("imports.txt"), (rows.join("\n") + "\n").as_bytes());
    replace(&export.join("visibility.jsonl"), (visibility.join("\n") + "\n").as_bytes());
    let parse = std::fs::read_to_string(scratch().join(format!("parse/stock/{}/export.jsonl", project.1))).unwrap();
    let lines: Vec<String> = parse.lines().map(|line| {
        let mut v: serde_json::Value = serde_json::from_str(line).unwrap();
        match v.get("module").and_then(|m| headers.get(m)) {
            Some(imports) => { v["imports"] = imports.clone(); v.to_string() }
            None => line.to_owned(),
        }
    }).collect();
    std::fs::write(project.0.join("parse.jsonl"), lines.join("\n") + "\n").unwrap();
}

struct HeaderImport {
    module: String,
    exported: bool,
    all: bool,
    meta: bool,
}

/// Whether a fixture's header says `module` (`HeaderSyntax.isModule`), and its imports (`HeaderSyntax.imports`): `Init`
/// and its `meta` import unless it says `prelude`, then each explicit import. Use Lean's lexer so that comments and
/// whitespace between tokens do not affect the dependency graph.
fn header(source: &str) -> (bool, Vec<HeaderImport>) {
    use crate::{lex::{Kind, Lexer}, tokens::TokenTable};

    let mut keywords = TokenTable::default();
    for keyword in ["module", "prelude", "public", "meta", "import", "all"] {
        keywords.insert(keyword);
    }
    let lexer = Lexer::new(source, &keywords);
    let mut pos = lexer.whitespace(0).ok();
    let mut tokens = std::iter::from_fn(|| {
        let token = lexer.token(pos?).ok()?;
        pos = Some(token.trail);
        Some((token.kind, &source[token.start..token.stop]))
    }).peekable();
    let is_module = tokens.next_if_eq(&(Kind::Atom, "module")).is_some();
    let mut imports = Vec::new();
    if tokens.next_if_eq(&(Kind::Atom, "prelude")).is_none() {
        imports.push(HeaderImport { module: "Init".into(), exported: true, all: false, meta: false });
        imports.push(HeaderImport { module: "Init".into(), exported: true, all: false, meta: true });
    }
    loop {
        let public = tokens.next_if_eq(&(Kind::Atom, "public")).is_some();
        let meta = tokens.next_if_eq(&(Kind::Atom, "meta")).is_some();
        if tokens.next_if_eq(&(Kind::Atom, "import")).is_none() { break; }
        let all = tokens.next_if_eq(&(Kind::Atom, "all")).is_some();
        let Some((Kind::Ident, module)) = tokens.next() else { break };
        imports.push(HeaderImport { module: module.to_owned(), exported: public || !is_module, all, meta });
    }
    (is_module, imports)
}

/// Replace a staged file (a link into the pinned data) with `bytes`.
fn replace(path: &std::path::Path, bytes: &[u8]) {
    std::fs::remove_file(path).unwrap();
    std::fs::write(path, bytes).unwrap();
}

/// The key of stock's export of the fixture modules `modules` (in import order, each with its source) on `project`'s
/// pinned data: what the export depends on, the Lean toolchain, the sources, and the export formats of the pinned data.
fn stock_key(project: &Project, modules: &[(&str, &str)]) -> String {
    let env = scratch().join(format!("verif-elab/{}-env", project.1));
    let mut h = blake3::Hasher::new();
    h.update(b"fixture-stock\0");
    h.update(project.1.as_bytes());
    h.update(b"\0");
    h.update(include_str!("../lean-meta/lean-toolchain").trim().as_bytes());
    for stamp in [env.join("modules/export-format"), env.join("meta/export-format")] {
        h.update(b"\0");
        h.update(&std::fs::read(&stamp).unwrap_or_else(|e| panic!("{}: {e}", stamp.display())));
    }
    for (module, source) in modules {
        h.update(b"\0");
        h.update(module.as_bytes());
        h.update(b"\0");
        h.update(source.as_bytes());
    }
    h.finalize().to_hex()[..32].to_owned()
}

/// Make stock's export of the fixture module `files[i]` the stock data the build compares it with: stock Lean's
/// compile of its source as that module, on stock's compile of the fixture modules before it that are not `on_stock`.
fn stock_reference(project: &Project, files: &[(&str, &str)], on_stock: &[&str], i: usize) {
    let module = files[i].0;
    let modules: Vec<(&str, &str)> = files[..=i].iter().copied().filter(|(m, _)| !on_stock.contains(m)).collect();
    let key = stock_key(project, &modules);
    let dir = scratch().join("fixture-stock").join(&key);
    let export = project.0.join("export");
    let names = std::fs::read_to_string(export.join("modules.txt")).unwrap();
    let names: Vec<&str> = names.lines().collect();
    let k = names.iter().position(|&n| n == module).unwrap();
    let slots: Vec<usize> = files.iter().map(|(m, _)| names.iter().position(|n| n == m).unwrap()).collect();
    let imports = std::fs::read_to_string(export.join("imports.txt")).unwrap();
    for (j, row) in imports.lines().enumerate() {
        if slots.contains(&j) { continue; }
        let imported = row.split_whitespace().any(|i| i.trim_end_matches(|c: char| c.is_ascii_alphabetic()).parse() == Ok(k));
        assert!(!imported, "fixture {module}: the pinned {} module {} imports it, and would see the fixture's content; \
            name the fixture after a module nothing in the pinned environment imports", project.1, names[j]);
    }
    if !dir.is_dir() {
        if let Some(requests) = std::env::var_os("LEAP_FIXTURE_STOCK_REQUESTS") {
            let row = serde_json::json!({ "key": key, "project": project.1, "test": std::thread::current().name(),
                "modules": modules.iter().map(|(m, s)| serde_json::json!([m, s])).collect::<Vec<_>>() });
            // One write per line: the tests running at once append to the one file.
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(requests).unwrap();
            f.write_all(format!("{row}\n").as_bytes()).unwrap();
        }
        panic!("no stock export of fixture {module} ({key}): validation's fixtures part makes it; by hand, on a VM, run \
            the test with LEAP_FIXTURE_STOCK_REQUESTS=FILE, then bench/file-build/fixture-stock.py FILE {}",
            dir.parent().unwrap().display());
    }
    for (m, _) in &modules {
        if let Ok(messages) = std::fs::read_to_string(dir.join(format!("{m}.rejected"))) {
            panic!("stock Lean rejects the fixture {m}: a fixture holds stock's behaviour; fix it to stock's, or make it \
                a test that expects the failure. Stock's messages:\n{messages}");
        }
    }
    replace(&export.join(format!("{k}.bin")), &std::fs::read(dir.join(format!("{module}.bin"))).unwrap());
    replace(&project.0.join("meta").join(format!("{k}.jsonl")), &std::fs::read(dir.join(format!("{module}.jsonl"))).unwrap());
    let row = std::fs::read_to_string(dir.join(format!("{module}.visibility.json"))).unwrap();
    let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).unwrap();
    let lines: Vec<String> = visibility.lines().enumerate()
        .map(|(j, line)| if j == k { row.trim().to_owned() } else { line.to_owned() }).collect();
    replace(&export.join("visibility.jsonl"), (lines.join("\n") + "\n").as_bytes());
    let entries: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(dir.join(format!("{module}.parser.json"))).unwrap()).unwrap();
    let components: Vec<&str> = module.split('.').collect();
    let parse = std::fs::read_to_string(project.0.join("parse.jsonl")).unwrap();
    let lines: Vec<String> = parse.lines().map(|line| {
        let mut v: serde_json::Value = serde_json::from_str(line).unwrap();
        if v["module"] == serde_json::json!(components) { v["entries"] = entries.clone(); }
        v.to_string()
    }).collect();
    std::fs::write(project.0.join("parse.jsonl"), lines.join("\n") + "\n").unwrap();
}

fn scratch() -> PathBuf {
    PathBuf::from(std::env::var_os("HOME").expect("home directory")).join("code/leap-scratch")
}

/// The toolchain set this checkout's revision reads (`deps/leap/KEY`, KEY `bench/leapmeta-key.py dir HEAD`'s), which
/// every fixture build runs on (`LEAP_TOOLCHAIN`), not the machine's installed one, which another revision's job may
/// have linked to its own.
fn toolchain_set() -> PathBuf {
    static SET: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    SET.get_or_init(|| {
        let key_script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../bench/leapmeta-key.py");
        let key = Command::new("python3").args(["-B", key_script.to_str().unwrap(), "dir", "HEAD"]).output().unwrap();
        assert!(key.status.success(), "{}", String::from_utf8_lossy(&key.stderr));
        let set = scratch().join("deps/leap").join(String::from_utf8_lossy(&key.stdout).trim());
        assert!(set.join("modules.txt").is_file(), "{}", set.display());
        set
    }).clone()
}

/// A project of the fixture modules `files`, in import order, on the dependencies' pinned data, each fixture module
/// compared with stock's compile of its source.
fn fixture(files: &[(&str, &str)]) -> Project {
    fixture_on_stock(files, &[])
}

/// A project of the fixture modules `files`, in import order, whose modules `on_stock` have stock's real version (the
/// pinned project's module of their name) and the others stock's compile of their source.
fn fixture_on_stock(files: &[(&str, &str)], on_stock: &[&str]) -> Project {
    let project = Project::temporary(pinned_project(files[0].0));
    for &(name, source) in files {
        let path = project.0.join(name.replace('.', "/")).with_extension("lean");
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
    stage_inputs(&project, files, on_stock);
    for (i, &(name, _)) in files.iter().enumerate() {
        if !on_stock.contains(&name) { stock_reference(&project, files, on_stock, i); }
    }
    project
}

/// A project of the fixture modules `files`, in import order, whose last module is expected to fail (so it has no
/// stock reference export of its own, only its own header staged for the build graph).
fn fixture_failing(files: &[(&str, &str)]) -> Project {
    let project = Project::temporary(pinned_project(files[0].0));
    for &(name, source) in files {
        let path = project.0.join(name.replace('.', "/")).with_extension("lean");
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
    stage_inputs(&project, files, &[]);
    for i in 0..files.len().saturating_sub(1) {
        stock_reference(&project, files, &[], i);
    }
    project
}

/// Stage headers for modules that `leapexport` cannot load together. Its `import all`
/// can expose conflicting bodies even when ordinary imports agree on the export.
fn fixture_header_references(files: &[(&str, &str)]) -> Project {
    let project = Project::temporary(pinned_project(files[0].0));
    for &(name, source) in files {
        let path = project.0.join(name.replace('.', "/")).with_extension("lean");
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
    stage_inputs(&project, files, &[]);
    let export = project.0.join("export");
    let names = std::fs::read_to_string(export.join("modules.txt")).unwrap();
    let names: Vec<&str> = names.lines().collect();
    let slots: Vec<usize> = files.iter().map(|(m, _)| names.iter().position(|n| n == m).unwrap()).collect();
    let imports = std::fs::read_to_string(export.join("imports.txt")).unwrap();
    for (j, row) in imports.lines().enumerate() {
        if slots.contains(&j) { continue; }
        for &k in &slots {
            let imported = row.split_whitespace().any(|i| i.trim_end_matches(|c: char| c.is_ascii_alphabetic()).parse() == Ok(k));
            assert!(!imported, "fixture {}: the pinned {} module {} imports it, and would see the fixture's content",
                names[k], project.1, names[j]);
        }
    }
    project
}

/// Build `project` into `out` with the environment variables `vars`; its standard error.
fn run_build(project: &Project, out: &std::path::Path, target: &str, vars: &[(&str, PathBuf)]) -> String {
    let result = build(project, out, target, vars);
    let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
    assert!(result.status.success(), "fixture build aborted: {stderr}");
    stderr
}

/// Build `project` into `out` with `--header-references` (still comparing against stock binaries in `driver::finish`,
/// but keeping built fixture modules when incompatible instead of substituting stand-ins); its standard error.
fn run_build_header_references(project: &Project, out: &std::path::Path, target: &str, vars: &[(&str, PathBuf)]) -> String {
    let result = build_with(project, out, &["--header-references", target], vars);
    let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
    assert!(result.status.success(), "fixture build aborted: {stderr}");
    stderr
}

/// The build of `target` in `project` into `out`, with the environment `vars`, however it ends.
fn build(project: &Project, out: &std::path::Path, target: &str, vars: &[(&str, PathBuf)]) -> std::process::Output {
    build_with(project, out, &[target], vars)
}

fn build_with(project: &Project, out: &std::path::Path, extra_args: &[&str], vars: &[(&str, PathBuf)]) -> std::process::Output {
    let scratch = scratch();
    let mut command = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
    command.arg("build")
        .arg(&project.0)
        .arg(scratch.join(format!("deps/{}", project.1)))
        .arg(project.0.join("export"))
        .arg(project.0.join("meta"))
        .arg(project.0.join("parse.jsonl"))
        .arg(out)
        .args(extra_args)
        .env("LEAP_LEAN_PATH", project.lean_path(&scratch))
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_BUILD_CACHE", run_cache())
        // One lane, unless the test asks for lanes.
        .env("LEAP_BUILD_LANES", "1");
    for (key, value) in vars { command.env(key, value); }
    run_fixture_command(&mut command)
}

fn run_fixture_command(command: &mut Command) -> std::process::Output {
    if !command.get_envs().any(|(k, _)| k == "LEAP_VERIFY_DEP_MEMO_KEY") {
        command.env("LEAP_VERIFY_DEP_MEMO_KEY", "1");
    }
    let mut running = RUNNING.lock().unwrap();
    while *running >= build_slots() { running = FINISHED.wait(running).unwrap(); }
    *running += 1;
    drop(running);
    let result = command.output();
    *RUNNING.lock().unwrap() -= 1;
    FINISHED.notify_one();
    result.unwrap()
}

/// The modules of `out`'s status rows, each built on own imports and compatible with stock's.
fn statuses(out: &std::path::Path, stderr: &str) -> Vec<String> {
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap();
    status.lines().map(|line| {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        let module = row["module"].as_str().unwrap();
        assert_eq!(row["status"], "built", "{status}\n{stderr}");
        assert_eq!(row["onStandIns"], false, "{status}\n{stderr}");
        assert_eq!(row["compatible"], true, "{status}\n{}\n{stderr}",
            std::fs::read_to_string(out.join(format!("{module}.diff.json"))).unwrap_or_default());
        assert_ne!(row["standIn"], true, "{status}\n{stderr}");
        module.to_owned()
    }).collect()
}

/// Build the fixture modules `files`, in import order, as a project whose last module imports the others; each builds
/// on own imports.
fn check_project(files: &[(&str, &str)]) -> Project {
    let project = fixture(files);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, files.last().unwrap().0, &[]);
    let modules: Vec<&str> = files.iter().map(|&(name, _)| name).collect();
    assert_eq!(statuses(&out, &stderr), modules, "{stderr}");
    project
}

// The tests, by topic, each topic in a file of its own under checkpoints/ (included here, so that a test keeps its
// name): a new test goes at the end of its topic's file.
include!("checkpoints/environment.rs");
include!("checkpoints/realizations.rs");
include!("checkpoints/extra_mod_uses.rs");
include!("checkpoints/tactics.rs");
include!("checkpoints/elaboration.rs");
include!("checkpoints/runtime.rs");
