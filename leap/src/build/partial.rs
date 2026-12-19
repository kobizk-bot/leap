//! Partial artifacts, the leap cache's base tier: an artifact whose file ends at its first theorem-proof node
//! ([`cut`]). The artifact format puts the Constants section's proof nodes, the Kernel section and the ColdEntries
//! section last (`artifact::FILE_ORDER`), so the prefix holds everything an importing build reads but theorem proofs,
//! the kernel's declarations and cold entries; the rest, the artifact's deferred suffix, is a frame of the archive's
//! deferred pack on the server. `leap cache get` writes a partial artifact at its place in the user's store with its
//! record beside the store (`partial/HASH.json`, [`Record`]), from the archive, whose SHA-256 the server's `.sha256`
//! names: the record binds the artifact, its cut and the digests of its prefix and suffix. The record admits the prefix
//! wherever a hard link puts it (a build's store, a dependency set's, `artifact::recorded_cut`), and stays when the
//! artifact is completed. A reader of a deferred part completes the artifact first ([`complete`]): the suffix fetched
//! and checked against the record, the whole file checked against the artifact's hash, and renamed over the partial
//! file in the user's store as a new inode, so that what a reader mapped of the partial file, and its other links, stay
//! as they were. A completion that fails ends the process with [`EXIT`] ([`fatal`]): a cache failure, no verdict on the
//! Lean input, which the build's supervisor and the language server report as such.
use crate::artifact::{Artifact, Hash, Section};
use std::path::{Path, PathBuf};

/// Where an artifact's deferred suffix is: `len` bytes from `offset` of a frame of the deferred pack at `url`, the frame
/// `frame` bytes of the pack from `frame_at` (an independent zstd frame).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Deferred {
    pub url: String,
    pub frame_at: u64,
    pub frame: u64,
    pub offset: u64,
    pub len: u64,
}

/// A partial artifact's record: its cut, the BLAKE3 of its prefix and of its suffix, and where the suffix is.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Record {
    pub cut: u64,
    pub prefix: String,
    pub suffix: String,
    pub deferred: Deferred,
    /// The extensions whose entries the artifact's ColdEntries section holds, as its module data names them
    /// (`ModuleData::cold_entries_exts`): none when it does not, an empty list when it holds none.
    pub cold_exts: Option<Vec<String>>,
}

/// Why an artifact could not be completed: no verdict on the Lean input, a cache failure the build reports as such. It
/// names the artifact's module, when its header was read, and the theorem whose proof was to be read, when known.
#[derive(Debug)]
pub(crate) struct CacheError {
    pub artifact: Hash,
    pub module: Option<String>,
    pub theorem: Option<String>,
    pub cause: String,
}

/// What the first line of a cache failure's message begins with ([`fatal`]), by which the build's supervisor, `leap
/// build` and the language server find it in a process's error output.
pub(crate) const MESSAGE: &str = "error: the leap cache: ";

impl std::fmt::Display for CacheError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let module = self.module.as_deref().map_or_else(|| format!("artifact {}", crate::artifact::hex(&self.artifact)),
            |m| format!("module {m} (artifact {})", crate::artifact::hex(&self.artifact)));
        let theorem = self.theorem.as_deref().map_or_else(String::new, |t| format!(", for the proof of theorem {t},"));
        write!(f, "{}{module} is not complete here{theorem} and could not be completed: {}; \
                   `leap cache get --full` downloads every artifact whole", &MESSAGE["error: ".len()..], self.cause)
    }
}

/// The exit status of a process that ended on a cache failure ([`fatal`]).
pub(crate) const EXIT: i32 = 76;

/// The file of a build process's recovery directory (`LEAP_BUILD_RECOVERY`) where [`fatal`] leaves its message.
pub(crate) const FAILURE_FILE: &str = "cache-failure.txt";

/// The variable naming the file where [`fatal`] leaves its message for the process that supervises this one: the
/// build's supervisor ([`FAILURE_FILE`] in its recovery directory), the language server's watchdog.
pub(crate) const FAILURE_VAR: &str = "LEAP_CACHE_FAILURE";

/// The file where [`fatal`] leaves its message, when this process's is not the one [`FAILURE_VAR`] names: a language
/// server's worker forked from its template, which another worker started.
static FAILURE_FILE_OF: std::sync::Mutex<Option<PathBuf>> = std::sync::Mutex::new(None);

/// Leave the message of a cache failure this process ends on in `file` ([`fatal`]).
pub(crate) fn report_failures_to(file: PathBuf) {
    *FAILURE_FILE_OF.lock().unwrap_or_else(|e| e.into_inner()) = Some(file);
}

/// End the process on the cache failure `e`: its message on standard error, beginning with [`MESSAGE`], and in this
/// process's failure file ([`report_failures_to`], else [`FAILURE_VAR`]'s), and the exit status [`EXIT`]. The process
/// exits at once, without unwinding: no Lean code catches a cache failure, and no stand-in or cache entry is made of the
/// module.
pub(crate) fn fatal(e: &CacheError) -> ! {
    use std::io::Write;
    let message = format!("error: {e}");
    let file = FAILURE_FILE_OF.lock().ok().and_then(|f| f.clone()).or_else(|| std::env::var_os(FAILURE_VAR).map(PathBuf::from));
    if let Some(file) = file {
        let _ = std::fs::write(&file, &message);
    }
    let _ = std::io::stdout().flush();
    let _ = writeln!(std::io::stderr(), "{message}");
    leap_sys::process::exit_now(EXIT)
}

/// The cache failure's message a process left in its error output `text` ([`fatal`]).
pub(crate) fn failure_in(text: &str) -> Option<&str> {
    text.lines().rev().find(|l| l.starts_with(MESSAGE))
}

/// Check `bytes`, the prefix of the partial artifact `hash` its record names ([`crate::artifact::Artifact::check_prefix`]).
pub(crate) fn check_prefix(bytes: &[u8], hash: &Hash, record: &Record) -> Result<(), String> {
    if blake3::hash(bytes).to_hex().as_str() != record.prefix { return Err("not the prefix its record names".into()); }
    let cut = usize::try_from(record.cut).map_err(|_| "a cut past memory")?;
    Artifact::check_prefix(bytes, hash, cut, super::const_section::ConstSectionLayout::proof_nodes_at)
}

/// Where the artifact `a`'s deferred suffix begins: its Constants section's first theorem-proof node, which the Kernel
/// and ColdEntries sections follow to the end of the file.
pub(crate) fn cut(a: &Artifact) -> Result<usize, String> {
    let (at, len, _) = a.place(Section::Constants)?;
    let proofs = super::const_section::ConstSectionLayout::proof_nodes_at(a.section_lazy(Section::Constants)?, len)?;
    assert!(proofs <= len, "proof nodes within the Constants section");
    Ok(at + proofs)
}

/// The directory of partial artifacts' records in the user's cache `cache`.
pub(crate) fn records(cache: &Path) -> PathBuf {
    cache.join("partial")
}

/// The record of the artifact `hash` that `leap cache get` wrote partial in the user's cache `cache`, which stays when
/// it is completed: none for an artifact that came whole.
pub(crate) fn record(cache: &Path, hash: &Hash) -> Result<Option<Record>, String> {
    let path = crate::artifact::partial_record(cache, hash);
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    serde_json::from_slice(&bytes).map(Some).map_err(|e| format!("{}: {e}", path.display()))
}

/// A name for a file written beside its place in `dir` and renamed into it, of the artifact `hash`: one of its own in
/// this process, so that two writers of the same artifact never share one.
fn temp(dir: &Path, what: &str, hash: &Hash) -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    dir.join(format!(".{what}-{}-{}-{n}", crate::artifact::hex(hash), std::process::id()))
}

/// Write `record`, the record of the partial artifact `hash`, into the user's cache `cache`, replacing it by rename.
pub(crate) fn write(cache: &Path, hash: &Hash, record: &Record) -> Result<(), String> {
    let dir = records(cache);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let path = dir.join(format!("{}.json", crate::artifact::hex(hash)));
    let temp = temp(&dir, "record", hash);
    let written = std::fs::write(&temp, serde_json::to_vec(record).expect("a record")).and_then(|()| std::fs::rename(&temp, &path));
    if let Err(e) = written {
        let _ = std::fs::remove_file(&temp);
        return Err(format!("{}: {e}", path.display()));
    }
    Ok(())
}

/// The lock on the artifact `hash` in the user's cache `cache`, under which its place in the store changes: one
/// completion or admission of it at a time.
fn lock(cache: &Path, hash: &Hash) -> Result<std::fs::File, String> {
    let dir = records(cache);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let lock = dir.join(format!("{}.lock", crate::artifact::hex(hash)));
    super::cache::lock_path(&lock, libc::LOCK_EX).map_err(|e| format!("{}: {e}", lock.display()))
}

/// Admit the prefix at `staged` of the partial artifact `hash`, whose record is `record`, into the user's cache `cache`
/// (`leap cache get`): the record, then the prefix, at the artifact's place in the store, unless the store has the
/// artifact, a prefix or whole, which it keeps: a whole artifact never goes back to a prefix.
pub(crate) fn admit(cache: &Path, hash: &Hash, record: &Record, staged: &Path) -> Result<(), String> {
    let _lock = lock(cache, hash)?;
    let path = crate::artifact::path(&cache.join("artifacts"), hash);
    if path.try_exists().map_err(|e| format!("{}: {e}", path.display()))? { return Ok(()); }
    write(cache, hash, record)?;
    std::fs::create_dir_all(path.parent().expect("the store")).map_err(|e| format!("{}: {e}", path.display()))?;
    std::fs::rename(staged, &path).map_err(|e| format!("{}: {e}", path.display()))
}

/// The variable that forbids this process and those it starts to download from the leap cache (`--offline`,
/// `--no-cache`): a deferred part it needs is then a cache failure.
pub(crate) const NO_FETCH_VAR: &str = "LEAP_NO_CACHE_FETCH";

/// Whether this process may download a deferred part ([`NO_FETCH_VAR`]).
fn fetch_allowed() -> Result<(), String> {
    match std::env::var_os(NO_FETCH_VAR) {
        Some(_) => Err("this build does not download from the leap cache (--offline or --no-cache)".into()),
        None => Ok(()),
    }
}

/// The bytes `at..at + len` of `url`, by an HTTP range request.
fn fetch_range(url: &str, at: u64, len: u64) -> Result<Vec<u8>, String> {
    let mut curl = std::process::Command::new("curl");
    curl.args(["--silent", "--show-error", "--location", "--fail", "--retry", "2", "--range"])
        .arg(format!("{at}-{}", at + len - 1))
        .arg(url);
    leap_sys::process::die_with_parent_cmd(&mut curl);
    let out = curl.output().map_err(|e| format!("curl: {e}"))?;
    if !out.status.success() {
        return Err(format!("{url}: {} ({})", String::from_utf8_lossy(&out.stderr).trim(), out.status));
    }
    if out.stdout.len() as u64 != len {
        return Err(format!("{url}: {} bytes for the range of {len}", out.stdout.len()));
    }
    Ok(out.stdout)
}

/// The decompressed frame `compressed` of the deferred pack at `url`.
fn decode_frame(url: &str, compressed: &[u8]) -> Result<Vec<u8>, String> {
    let mut decoder = zstd::stream::read::Decoder::new(compressed).map_err(|e| format!("{url}: {e}"))?;
    decoder.window_log_max(super::dependency_cache::WINDOW_LOG).map_err(|e| format!("{url}: {e}"))?;
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut decoder, &mut bytes).map_err(|e| format!("{url}: a frame of the deferred pack: {e}"))?;
    Ok(bytes)
}

/// The artifact `hash` of the user's cache `cache` complete at its place in the user's store: as it is when complete,
/// else its deferred suffix fetched, checked and joined to its prefix, the whole checked against `hash` and renamed
/// over the partial file. The prefix is the store's, or `prefix_from`'s, a link of it elsewhere (a dependency set's), when
/// the store has none. Its path.
pub(crate) fn complete(cache: &Path, hash: &Hash, prefix_from: &Path) -> Result<PathBuf, CacheError> {
    let _lock = lock(cache, hash).map_err(|cause| CacheError { artifact: *hash, module: None, theorem: None, cause })?;
    complete_locked(cache, hash, prefix_from, |d| {
        fetch_allowed()?;
        decode_frame(&d.url, &fetch_range(&d.url, d.frame_at, d.frame)?)
    })
}

/// [`complete`] under the artifact's lock ([`lock`]), `frame` giving the decompressed frame of the deferred pack a
/// record names.
fn complete_locked<F: AsRef<[u8]>>(cache: &Path, hash: &Hash, prefix_from: &Path, frame: impl FnOnce(&Deferred) -> Result<F, String>) -> Result<PathBuf, CacheError> {
    let fail = |cause: String| CacheError { artifact: *hash, module: None, theorem: None, cause };
    let store = cache.join("artifacts");
    let path = crate::artifact::path(&store, hash);
    let Some(record) = record(cache, hash).map_err(&fail)? else {
        return Err(fail(format!("{}: no record of a partial artifact", path.display())));
    };
    let len = |p: &Path| match std::fs::metadata(p) {
        Ok(m) => Ok(Some(m.len())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(fail(format!("{}: {e}", p.display()))),
    };
    let source = match len(&path)? {
        // A completion renamed the whole over the prefix, which only a verified whole replaces.
        Some(n) if n != record.cut => {
            Artifact::map(&path, hash).map_err(|e| fail(format!("neither the partial artifact its record names nor complete: {e}")))?;
            return Ok(path);
        }
        Some(_) => path.clone(),
        None => prefix_from.to_path_buf(),
    };
    let prefix = std::fs::read(&source).map_err(|e| fail(format!("{}: {e}", source.display())))?;
    let module = Artifact::head(&prefix).ok().map(|h| h.module);
    let fail = |cause: String| CacheError { artifact: *hash, module: module.clone(), theorem: None, cause };
    if prefix.len() as u64 != record.cut || blake3::hash(&prefix).to_hex().as_str() != record.prefix {
        return Err(fail(format!("{}: not the partial artifact its record names", source.display())));
    }
    let d = &record.deferred;
    let bytes = frame(d).map_err(&fail)?;
    let bytes = bytes.as_ref();
    let suffix = usize::try_from(d.offset).ok().zip(usize::try_from(d.len).ok())
        .and_then(|(at, len)| bytes.get(at..at.checked_add(len)?))
        .ok_or_else(|| fail(format!("{}: the frame holds no bytes {}..+{}", d.url, d.offset, d.len)))?;
    if blake3::hash(suffix).to_hex().as_str() != record.suffix {
        return Err(fail(format!("{}: the deferred suffix is not the one its record names", d.url)));
    }
    std::fs::create_dir_all(&store).map_err(|e| fail(format!("{}: {e}", store.display())))?;
    let temp = temp(&store, "complete", hash);
    let written = (|| {
        let mut file = std::fs::File::create(&temp).map_err(|e| e.to_string())?;
        std::io::Write::write_all(&mut file, &prefix).map_err(|e| e.to_string())?;
        std::io::Write::write_all(&mut file, suffix).map_err(|e| e.to_string())?;
        file.sync_all().map_err(|e| e.to_string())?;
        Artifact::map(&temp, hash).and_then(|a| a.verify())?;
        std::fs::rename(&temp, &path).map_err(|e| format!("{}: {e}", path.display()))
    })();
    if let Err(e) = written {
        let _ = std::fs::remove_file(&temp);
        return Err(fail(format!("{}: {e}", temp.display())));
    }
    Ok(path)
}

/// Complete the partial artifacts among `hashes` in the user's cache `cache` (`leap cache get --full`, a workspace's
/// dependency set's): each deferred pack their records name downloaded whole, once, each of its frames decompressed
/// once, its frames in parallel, and the artifacts completed from it. How many it completed.
pub(crate) fn complete_all(cache: &Path, hashes: &[Hash]) -> Result<usize, CacheError> {
    let fail = |hash: &Hash, cause: String| CacheError { artifact: *hash, module: None, theorem: None, cause };
    // By pack, by frame, the artifacts still partial.
    let mut by_pack: std::collections::BTreeMap<String, std::collections::BTreeMap<(u64, u64), Vec<Hash>>> = Default::default();
    for hash in hashes {
        let Some(record) = record(cache, hash).map_err(|e| fail(hash, e))? else { continue };
        let path = crate::artifact::path(&cache.join("artifacts"), hash);
        let len = std::fs::metadata(&path).map_err(|e| fail(hash, format!("{}: {e}", path.display())))?.len();
        if len == record.cut {
            let d = record.deferred;
            by_pack.entry(d.url).or_default().entry((d.frame_at, d.frame)).or_default().push(*hash);
        }
    }
    let mut completed = 0;
    for (url, frames) in by_pack {
        let first = *frames.values().next().and_then(|h| h.first()).expect("a pack's artifact");
        let pack = temp(&records(cache), "pack", &first);
        let downloaded = (|| {
            let mut curl = std::process::Command::new("curl");
            curl.args(["--silent", "--show-error", "--location", "--fail", "--retry", "2", "--output"]).arg(&pack).arg(&url);
            leap_sys::process::die_with_parent_cmd(&mut curl);
            let out = curl.output().map_err(|e| format!("curl: {e}"))?;
            if !out.status.success() {
                return Err(format!("{url}: {} ({})", String::from_utf8_lossy(&out.stderr).trim(), out.status));
            }
            std::fs::File::open(&pack).map_err(|e| format!("{}: {e}", pack.display()))
        })();
        let file = match downloaded {
            Ok(file) => file,
            Err(e) => {
                let _ = std::fs::remove_file(&pack);
                return Err(fail(&first, e));
            }
        };
        let frames: Vec<((u64, u64), Vec<Hash>)> = frames.into_iter().collect();
        let results = super::par::map(&frames, |&((at, len), ref hashes)| -> Result<usize, CacheError> {
            use std::os::unix::fs::FileExt;
            let mut compressed = vec![0; usize::try_from(len).map_err(|_| fail(&hashes[0], format!("{url}: a frame past memory")))?];
            file.read_exact_at(&mut compressed, at).map_err(|e| fail(&hashes[0], format!("{url}: {e}")))?;
            let bytes = decode_frame(&url, &compressed).map_err(|e| fail(&hashes[0], e))?;
            for hash in hashes {
                let _lock = lock(cache, hash).map_err(|e| fail(hash, e))?;
                let path = crate::artifact::path(&cache.join("artifacts"), hash);
                complete_locked(cache, hash, &path, |_| Ok(&bytes[..]))?;
            }
            Ok(hashes.len())
        });
        let _ = std::fs::remove_file(&pack);
        for result in results { completed += result?; }
    }
    Ok(completed)
}

/// The file of the artifact `hash` at `path` complete: as it is when whole, else, a partial artifact's prefix, the
/// artifact completed in the user's store ([`complete`]) and linked in its place, by rename as a new inode, so that what
/// a reader mapped of the prefix stays as it was and its store (a dependency set's, a build's) holds the artifact whole.
/// A file that is neither, shorter than its directory names with no record of that cut, is as it is: its readers
/// refuse it.
pub(crate) fn whole(path: &Path, hash: &Hash) -> Result<PathBuf, CacheError> {
    let fail = |cause: String| CacheError { artifact: *hash, module: None, theorem: None, cause };
    let cache = crate::artifact::user_cache();
    let partial = |path: &Path| -> Result<bool, CacheError> {
        let len = std::fs::metadata(path).map_err(|e| fail(format!("{}: {e}", path.display())))?.len();
        Ok(crate::artifact::recorded_cut(hash).map_err(&fail)?.is_some_and(|cut| cut as u64 == len))
    };
    if !partial(path)? { return Ok(path.to_path_buf()); }
    let _lock = lock(&cache, hash).map_err(&fail)?;
    // Another completion may have linked the whole here meanwhile.
    if !partial(path)? { return Ok(path.to_path_buf()); }
    let completed = complete_locked(&cache, hash, path, |d| {
        fetch_allowed()?;
        decode_frame(&d.url, &fetch_range(&d.url, d.frame_at, d.frame)?)
    })?;
    if completed != path {
        let dir = path.parent().expect("an artifact's store");
        let temp = temp(dir, "whole", hash);
        let linked = std::fs::hard_link(&completed, &temp).or_else(|e| match e.kind() {
            std::io::ErrorKind::CrossesDevices => std::fs::copy(&completed, &temp).map(|_| ()),
            _ => Err(e),
        }).and_then(|()| std::fs::rename(&temp, path));
        // A rename of one link of an inode over another of it leaves both.
        let _ = std::fs::remove_file(&temp);
        linked.map_err(|e| fail(format!("{}: {e}", path.display())))?;
    }
    Ok(path.to_path_buf())
}

/// [`whole`], ending the process on a cache failure ([`fatal`]).
pub(crate) fn whole_or_exit(path: &Path, hash: &Hash) -> PathBuf {
    whole(path, hash).unwrap_or_else(|e| fatal(&e))
}

/// The artifact `a`, complete: `a` when its file is whole, else mapped again once completed ([`whole`]).
pub(crate) fn whole_artifact(a: Artifact) -> Result<Artifact, CacheError> {
    if !a.is_partial() { return Ok(a); }
    let path = whole(&a.path, &a.hash)?;
    Artifact::remap(&path, &a.hash, &a.header, a.directory())
        .map_err(|cause| CacheError { artifact: a.hash, module: Some(a.header.module.clone()), theorem: None, cause })
}

/// Check the artifact `a` against its hash ([`Artifact::verify`]); a partial artifact's prefix against its record
/// ([`Artifact::verify_prefix`]), its suffix checked as it is completed.
pub(crate) fn verify(a: &Artifact) -> Result<(), String> {
    verify_with_buf(a, &mut vec![0; crate::artifact::VERIFY_BUF])
}

/// [`verify`], with the scratch buffer `buf` ([`Artifact::verify_with_buf`]).
pub(crate) fn verify_with_buf(a: &Artifact, buf: &mut [u8]) -> Result<(), String> {
    if !a.is_partial() { return a.verify_with_buf(buf); }
    let record = record(&crate::artifact::user_cache(), &a.hash)?
        .ok_or_else(|| format!("{}: a partial artifact without its record", a.path.display()))?;
    a.verify_prefix(&record.prefix)
}

/// The file at `path`, of an artifact named by its hash, with the bytes `offset..offset + len` of a section in it: as
/// it is when it has them, else, a partial artifact's prefix, completed in its place first ([`whole`]). A failure to
/// complete it, or a file that still lacks them, ends the process ([`fatal`]).
pub(crate) fn with_section(path: &Path, offset: u64, len: u64) -> PathBuf {
    let readable = |path: &Path| std::fs::metadata(path).is_ok_and(|m| offset.checked_add(len).is_some_and(|end| end <= m.len()));
    if readable(path) { return path.to_path_buf(); }
    let hash = path.file_stem().and_then(|s| s.to_str()).and_then(|s| crate::artifact::of_hex(s).ok())
        .unwrap_or_else(|| panic!("{}: a section past its file's end, not of an artifact named by its hash", path.display()));
    let whole = whole_or_exit(path, &hash);
    if !readable(&whole) {
        fatal(&CacheError { artifact: hash, module: None, theorem: None,
            cause: format!("{}: the bytes {offset}..+{len} lie past its end, and no record admits it as a prefix", whole.display()) });
    }
    whole
}

/// The kernel section `at` with its bytes in its file ([`with_section`]): a partial artifact lacks its Kernel section,
/// which a kernel process reads by its path.
pub(crate) fn kernel_section(at: &crate::kernel::worker::SectionAt) -> crate::kernel::worker::SectionAt {
    crate::kernel::worker::SectionAt { path: with_section(&at.path, at.offset, at.len), ..at.clone() }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::env::{Block, Const, Env, Kind, Store};

    /// An artifact whose Constants section has a theorem, so proof nodes end it, with the Records section `records` and
    /// Kernel and ColdEntries sections.
    pub(in crate::build) fn artifact(store: &Path, records: &[u8]) -> Hash {
        let mut st = Store::empty();
        let (name, proof) = (st.names.of("thm"), st.names.of("proof"));
        let c = Const { name, lparams: vec![], ty: st.prop(), unsafe_: false, kind: Kind::Thm { value: st.cnst(proof, &[]).into(), all: Block::Alone } };
        let nat = st.names.of("Nat");
        let hidden = Const {
            name: st.names.of("hidden"), lparams: vec![], ty: st.cnst(nat, &[]), unsafe_: false,
            kind: Kind::Def { value: st.nat_lit(0), hints: crate::env::Hints::Abbrev, all: Block::Alone, partial: false },
        };
        let constants = super::super::const_section::write(&st, &[&c, &hidden], &Env::new(vec![]));
        let header = crate::artifact::Header { module: "P".into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![] };
        let cold = vec![4u8; 5000];
        crate::artifact::store(store, &header, &[], &[(Section::Constants, &constants), (Section::Records, records),
            (Section::Module, br#"{"cold_entries_exts":["Lean.declRangeExt"]}"#), (Section::Kernel, b"kernel"), (Section::ColdEntries, &cold)]).unwrap()
    }

    /// A partial artifact's prefix checks against its hash and cut; a prefix with another cut or another byte does not;
    /// completion joins the suffix its record names, served, and refuses a suffix that is not it.
    #[test]
    fn a_prefix_checks_and_completes() {
        let root = std::env::temp_dir().join(format!("leap-partial-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = root.join("cache");
        let store = cache.join("artifacts");
        let hash = artifact(&store, b"records");
        let path = crate::artifact::path(&store, &hash);
        let whole = std::fs::read(&path).unwrap();
        let at = cut(&Artifact::map(&path, &hash).unwrap()).unwrap();
        assert!(at < whole.len());
        let (prefix, suffix) = whole.split_at(at);
        let proof_at = super::super::const_section::ConstSectionLayout::proof_nodes_at;
        Artifact::check_prefix(prefix, &hash, at, proof_at).unwrap();
        assert!(Artifact::check_prefix(&whole[..at - 20], &hash, at - 20, proof_at).is_err());
        assert!(Artifact::check_prefix(&whole[..at + 20], &hash, at + 20, proof_at).is_err());
        let mut other = prefix.to_vec();
        let records_at = Artifact::map(&path, &hash).unwrap().place(Section::Records).unwrap().0;
        other[records_at] ^= 1;
        assert!(Artifact::check_prefix(&other, &hash, at, proof_at).is_err());
        // The deferred pack: a frame holding another artifact's suffix, then this one's.
        let served = root.join("served");
        std::fs::create_dir_all(&served).unwrap();
        let frame_bytes = [&[9u8; 100][..], suffix].concat();
        let frame = zstd::encode_all(&frame_bytes[..], 3).unwrap();
        std::fs::write(served.join("pack"), [&[0u8; 7][..], &frame].concat()).unwrap();
        let url = format!("{}/pack", super::super::dependency_cache::tests::serve(served.clone()));
        let record = |suffix_digest: String| Record {
            cut: at as u64, prefix: blake3::hash(prefix).to_hex().to_string(), suffix: suffix_digest,
            deferred: Deferred { url: url.clone(), frame_at: 7, frame: frame.len() as u64, offset: 100, len: suffix.len() as u64 },
            cold_exts: None,
        };
        let write_record = |r: &Record| {
            std::fs::create_dir_all(records(&cache)).unwrap();
            std::fs::write(records(&cache).join(format!("{}.json", crate::artifact::hex(&hash))), serde_json::to_vec(r).unwrap()).unwrap();
        };
        let partial = || std::fs::write(&path, prefix).unwrap();
        // A suffix that is not the record's: the artifact stays partial.
        partial();
        write_record(&record(blake3::hash(b"other").to_hex().to_string()));
        assert!(complete(&cache, &hash, &path).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), prefix);
        // The record's suffix: complete, a link of the prefix elsewhere the prefix still, the record kept for it.
        write_record(&record(blake3::hash(suffix).to_hex().to_string()));
        check_prefix(prefix, &hash, &self::record(&cache, &hash).unwrap().unwrap()).unwrap();
        let link = root.join("link.oleap");
        std::fs::hard_link(&path, &link).unwrap();
        assert_eq!(complete(&cache, &hash, &path).unwrap(), path);
        assert_eq!(std::fs::read(&path).unwrap(), whole);
        assert_eq!(std::fs::read(&link).unwrap(), prefix);
        assert!(self::record(&cache, &hash).unwrap().is_some());
        assert_eq!(complete(&cache, &hash, &link).unwrap(), path);
        // A store without the artifact completes it from a link of its prefix elsewhere.
        std::fs::remove_file(&path).unwrap();
        assert_eq!(complete(&cache, &hash, &link).unwrap(), path);
        assert_eq!(std::fs::read(&path).unwrap(), whole);
        // A frame the server does not have: a cache failure that names the module.
        partial();
        let mut gone = record(blake3::hash(suffix).to_hex().to_string());
        gone.deferred.url = format!("{url}-gone");
        write_record(&gone);
        let e = complete(&cache, &hash, &path).unwrap_err();
        assert_eq!(e.module.as_deref(), Some("P"));
        assert!(e.to_string().starts_with(&MESSAGE["error: ".len()..]) && e.to_string().contains("leap cache get --full"), "{e}");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Run the test `name` again in a child process whose home is a new directory, so that the user's cache, whose
    /// records admit partial artifacts, is the test's: `body` runs in the child. The parent checks that the child exited
    /// with `exit` and gives its error output.
    pub(in crate::build) fn in_home(name: &str, exit: i32, envs: &[(&str, &str)], body: impl FnOnce()) -> Option<String> {
        if std::env::var_os("LEAP_TEST_IN_HOME").is_some() {
            body();
            return None;
        }
        let home = std::env::temp_dir().join(format!("leap-home-{}-{}", std::process::id(), name.replace("::", "-")));
        let _ = std::fs::remove_dir_all(&home);
        std::fs::create_dir_all(&home).unwrap();
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([name, "--exact", "--nocapture", "--test-threads=1"])
            .env("HOME", &home).env("LEAP_TEST_IN_HOME", "1").env_remove(FAILURE_VAR).env_remove(NO_FETCH_VAR).envs(envs.iter().copied())
            .output().unwrap();
        let _ = std::fs::remove_dir_all(&home);
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(exit), "{name}: {}\n{stderr}", String::from_utf8_lossy(&out.stdout));
        Some(stderr)
    }

    /// A partial artifact in the user's store (`artifact`, cut), with its record, whose deferred suffix the frame at
    /// `url` holds, `offset` bytes into it: its path, the whole file's bytes and the frame.
    fn install(cache: &Path, hash: &Hash, url: &str, corrupt: bool) -> (PathBuf, Vec<u8>, Vec<u8>) {
        let path = crate::artifact::path(&cache.join("artifacts"), hash);
        let whole = std::fs::read(&path).unwrap();
        let at = cut(&Artifact::map(&path, hash).unwrap()).unwrap();
        let (prefix, suffix) = whole.split_at(at);
        let mut served = suffix.to_vec();
        if corrupt { served[0] ^= 1; }
        let frame = zstd::encode_all(&served[..], 3).unwrap();
        write(cache, hash, &Record {
            cut: at as u64, prefix: blake3::hash(prefix).to_hex().to_string(), suffix: blake3::hash(suffix).to_hex().to_string(),
            deferred: Deferred { url: url.into(), frame_at: 0, frame: frame.len() as u64, offset: 0, len: suffix.len() as u64 },
            cold_exts: None,
        }).unwrap();
        std::fs::write(&path, prefix).unwrap();
        (path, whole, frame)
    }

    /// The user's cache of the test's home, with the artifact `artifact` in its store.
    fn user_cache_with_artifact() -> (PathBuf, Hash) {
        let cache = crate::artifact::user_cache();
        let hash = artifact(&cache.join("artifacts"), b"records");
        (cache, hash)
    }

    /// The readers of a partial artifact read what its prefix has and refuse what lies past its cut, and only the prefix
    /// its record names is admitted, wherever a link puts it.
    #[test]
    fn readers_take_a_partial_artifact_s_prefix() {
        in_home("build::partial::tests::readers_take_a_partial_artifact_s_prefix", 0, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let (path, whole, _) = install(&cache, &hash, "http://127.0.0.1:1/none", false);
            let prefix_len = std::fs::metadata(&path).unwrap().len() as usize;
            let a = Artifact::map(&path, &hash).unwrap();
            assert!(a.is_partial());
            assert_eq!(a.section(Section::Records).unwrap(), b"records");
            for s in [Section::Constants, Section::Kernel, Section::ColdEntries] {
                assert!(a.section(s).is_err() && a.section_lazy(s).is_err(), "{s:?}");
            }
            let (offset, _, _) = a.place(Section::Constants).unwrap();
            assert_eq!(a.section_prefix(Section::Constants).unwrap().len(), prefix_len - offset);
            assert!(a.contains_bytes(b"records").is_err());
            assert!(a.verify().is_err(), "a prefix is not the artifact");
            let record = record(&cache, &hash).unwrap().unwrap();
            a.verify_prefix(&record.prefix).unwrap();
            assert!(a.verify_prefix(&blake3::hash(b"other").to_hex().to_string()).is_err());
            verify(&a).unwrap();
            // The Constants section's prefix: its tables and the nodes before the proofs.
            let sec = super::super::const_section::ConstSection::of_artifact(&a).unwrap();
            assert_eq!(sec.const_count(), 2);
            let visibility = serde_json::json!({"axioms": [["hidden"], ["thm"]]});
            assert_eq!(super::super::artifacts::artifact_unexposed(&a, &visibility).unwrap(),
                vec![vec![crate::kernel::worker::Component::Str("hidden".into())]]);
            assert_eq!(std::fs::metadata(&path).unwrap().len() as usize, prefix_len);
            assert!(sec.non_proof_node_count() < sec.total_node_count());
            let (header, directory) = Artifact::header(&path, &hash).unwrap();
            assert_eq!(header.module, "P");
            Artifact::remap(&path, &hash, &header, &directory).unwrap();
            // A link elsewhere, a dependency set's, is the same partial artifact.
            let link = cache.join("set.oleap");
            std::fs::hard_link(&path, &link).unwrap();
            assert!(Artifact::map(&link, &hash).unwrap().is_partial());
            // Another length than the record's cut, or no record: refused, as a truncated file is.
            std::fs::write(&link, &whole[..prefix_len - 1]).unwrap();
            assert!(Artifact::map(&link, &hash).is_err() && Artifact::header(&link, &hash).is_err());
            assert!(Artifact::remap(&link, &hash, &header, &directory).is_err());
            std::fs::remove_file(crate::artifact::partial_record(&cache, &hash)).unwrap();
            assert!(Artifact::map(&path, &hash).is_err() && Artifact::header(&path, &hash).is_err());
            assert!(Artifact::remap(&path, &hash, &header, &directory).is_err());
        });
    }

    /// A partial artifact's theorem proof is read from the artifact completed on first use, its other constants from
    /// the prefix: the set's link of the prefix is replaced by the whole artifact, which the user's store has too, and a
    /// mapping of the prefix stays as it was.
    #[test]
    fn a_proof_completes_the_artifact() {
        in_home("build::partial::tests::a_proof_completes_the_artifact", 0, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let served = cache.join("served");
            std::fs::create_dir_all(&served).unwrap();
            let url = format!("{}/deferred", super::super::dependency_cache::tests::serve(served.clone()));
            let (path, whole, frame) = install(&cache, &hash, &url, false);
            std::fs::write(served.join("deferred"), &frame).unwrap();
            let set = cache.join("set");
            std::fs::create_dir_all(&set).unwrap();
            let link = crate::artifact::path(&set, &hash);
            std::fs::hard_link(&path, &link).unwrap();
            let prefix = std::fs::read(&link).unwrap();
            let a = Artifact::map(&link, &hash).unwrap();
            let (offset, len, _) = a.place(Section::Constants).unwrap();
            let mut env = Env::new(vec![]);
            let m = env.add_mapped_module(crate::env::MappedModule::deferred(link.clone(), offset, len, hash));
            let st = Store::empty();
            let c = {
                let sec = env.mapped_module(m).section();
                let mut memo = super::super::const_section::DecodeMemo::default();
                sec.decode_const(0, Some(m), &mut super::super::const_section::SharedStoreSink { st: &st }, &mut memo)
            };
            assert_eq!(st.names.display(c.name), "thm");
            assert_eq!(std::fs::read(&link).unwrap(), prefix, "decoding the theorem's statement reads the prefix alone");
            let Kind::Thm { value, .. } = &c.kind else { panic!("a theorem") };
            let proof = env.thm_value(&st, value);
            let crate::expr::E::Const(n, _) = st.ex.get(proof) else { panic!("the proof, a constant") };
            assert_eq!(st.names.display(n), "proof");
            assert_eq!(std::fs::read(&link).unwrap(), whole);
            assert_eq!(std::fs::read(&path).unwrap(), whole);
            assert!(a.is_partial(), "a mapping of the prefix stays");
            // The kernel section of a partial link, completed in place.
            let kernel = crate::build::partial::kernel_section(&crate::kernel::worker::SectionAt {
                path: link.clone(), offset: 0, len: whole.len() as u64, hash: [0; 32],
            });
            assert_eq!(kernel.path, link);
        });
    }

    /// A proof that cannot be read, the server out of reach or its suffix another than the record's, ends the process
    /// on a cache failure, which names the module, the theorem and `leap cache get --full`.
    #[test]
    fn a_proof_offline_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_offline_ends_the_process", EXIT, &[], || read_the_proof(false)).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("module P") && line.contains("theorem thm") && line.contains("leap cache get --full"), "{line}");
    }

    #[test]
    fn a_proof_of_a_corrupt_suffix_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_of_a_corrupt_suffix_ends_the_process", EXIT, &[], || read_the_proof(true)).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("not the one its record names") && line.contains("theorem thm"), "{line}");
    }

    /// Under `--offline` or `--no-cache` ([`NO_FETCH_VAR`]), a proof whose suffix the server has is a cache failure,
    /// fetched from nowhere.
    #[test]
    fn a_proof_under_no_fetch_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_under_no_fetch_ends_the_process", EXIT, &[(NO_FETCH_VAR, "1")], || {
            let (cache, hash) = user_cache_with_artifact();
            let served = cache.join("served");
            std::fs::create_dir_all(&served).unwrap();
            let url = format!("{}/deferred", super::super::dependency_cache::tests::serve(served.clone()));
            let (path, _, frame) = install(&cache, &hash, &url, false);
            std::fs::write(served.join("deferred"), &frame).unwrap();
            whole_or_exit(&path, &hash);
            panic!("completed");
        }).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("--offline or --no-cache") && line.contains("leap cache get --full"), "{line}");
    }

    /// A record removed after a module's prefix was mapped (`leap cache clean` meanwhile) leaves a prefix no record
    /// admits: reading its proof is a cache failure, which names the theorem, not a fault.
    #[test]
    fn a_proof_after_its_record_went_ends_the_process() {
        let stderr = in_home("build::partial::tests::a_proof_after_its_record_went_ends_the_process", EXIT, &[], || {
            let (cache, hash) = user_cache_with_artifact();
            let (path, _, _) = install(&cache, &hash, "http://127.0.0.1:1/deferred", false);
            let a = Artifact::map(&path, &hash).unwrap();
            let (offset, len, _) = a.place(Section::Constants).unwrap();
            let mut env = Env::new(vec![]);
            let m = env.add_mapped_module(crate::env::MappedModule::deferred(path, offset, len, hash));
            let st = Store::empty();
            let c = {
                let sec = env.mapped_module(m).section();
                let mut memo = super::super::const_section::DecodeMemo::default();
                sec.decode_const(0, Some(m), &mut super::super::const_section::SharedStoreSink { st: &st }, &mut memo)
            };
            std::fs::remove_file(crate::artifact::partial_record(&cache, &hash)).unwrap();
            let Kind::Thm { value, .. } = &c.kind else { panic!("a theorem") };
            env.thm_value(&st, value);
            panic!("the proof read");
        }).unwrap();
        let line = failure_in(&stderr).unwrap_or_else(|| panic!("no cache failure in:\n{stderr}"));
        assert!(line.contains("theorem thm") && line.contains("no partial artifact's prefix"), "{line}");
    }

    /// A prefix enters the user's store with its record, unless the store has the artifact: a whole one stays whole.
    #[test]
    fn admission_never_replaces_a_whole_artifact() {
        let root = std::env::temp_dir().join(format!("leap-partial-admit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = root.join("cache");
        let hash = artifact(&cache.join("artifacts"), b"records");
        let path = crate::artifact::path(&cache.join("artifacts"), &hash);
        let whole = std::fs::read(&path).unwrap();
        let at = cut(&Artifact::map(&path, &hash).unwrap()).unwrap();
        let record = Record { cut: at as u64, prefix: blake3::hash(&whole[..at]).to_hex().to_string(), suffix: blake3::hash(&whole[at..]).to_hex().to_string(),
            deferred: Deferred { url: "http://127.0.0.1:1/none".into(), frame_at: 0, frame: 1, offset: 0, len: 1 }, cold_exts: Some(Vec::new()) };
        let staged = root.join("staged");
        std::fs::write(&staged, &whole[..at]).unwrap();
        admit(&cache, &hash, &record, &staged).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), whole);
        assert!(staged.exists());
        std::fs::remove_file(&path).unwrap();
        admit(&cache, &hash, &record, &staged).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), &whole[..at]);
        assert_eq!(self::record(&cache, &hash).unwrap(), Some(record));
        // A record that does not read is an error, not an artifact that came whole.
        std::fs::write(crate::artifact::partial_record(&cache, &hash), b"{").unwrap();
        assert!(self::record(&cache, &hash).is_err());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Read the theorem proof of a partial artifact whose suffix is not to be had: none is served when `corrupt` is
    /// false, another one when it is.
    fn read_the_proof(corrupt: bool) {
        let (cache, hash) = user_cache_with_artifact();
        let served = cache.join("served");
        std::fs::create_dir_all(&served).unwrap();
        let url = if corrupt { format!("{}/deferred", super::super::dependency_cache::tests::serve(served.clone())) } else { "http://127.0.0.1:1/deferred".into() };
        let (path, _, frame) = install(&cache, &hash, &url, corrupt);
        std::fs::write(served.join("deferred"), &frame).unwrap();
        let a = Artifact::map(&path, &hash).unwrap();
        let (offset, len, _) = a.place(Section::Constants).unwrap();
        let mut env = Env::new(vec![]);
        let m = env.add_mapped_module(crate::env::MappedModule::deferred(path, offset, len, hash));
        let st = Store::empty();
        let c = {
            let sec = env.mapped_module(m).section();
            let mut memo = super::super::const_section::DecodeMemo::default();
            sec.decode_const(0, Some(m), &mut super::super::const_section::SharedStoreSink { st: &st }, &mut memo)
        };
        let Kind::Thm { value, .. } = &c.kind else { panic!("a theorem") };
        env.thm_value(&st, value);
        panic!("the proof read");
    }
}
