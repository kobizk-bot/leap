//! The release server's cache of workspaces' dependency builds: an archive of the user's cache entries
//! (`build::user_cache`: each module's index entry and its artifact) of the modules of a workspace's other packages,
//! as a build of them over the toolchain's base set makes them, published at `URL/FORMAT/KEY.tar.zst` with its SHA-256 in
//! `KEY.tar.zst.sha256`. FORMAT is the artifact format (`artifact::toolchain`); KEY ([`key`]) names a dependency
//! package at its revision with the packages its own manifest pins, as the workspace's manifests give them before
//! anything is built, and the binary's build identity and base set: an archive of Mathlib's serves every workspace on
//! that Mathlib, whatever it imports of it. What it holds is checked module by module: the user's cache takes a module's
//! entry only under the module's own key (`build::user_cache`), so a module of other content builds from source. A
//! module's index entry is under a key of the binary that built it, so an archive serves the binary of that identity:
//! the one a release's install has. `LEAP_CACHE_URL` names the server's directory of the binary's Lean version, by default
//! [`DEFAULT_URL`]'s. The archive holds each artifact's prefix up to its first theorem-proof node with its record
//! (`partial/HASH.json`, [`super::partial`]); the rest of each artifact is in `KEY.deferred` beside it, in independent
//! zstd frames of [`FRAME`] artifacts each, which a reader that needs a deferred part fetches by range.
use crate::artifact::Hash;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// The release server's cache of the binary's Lean version: `https://leap.mitscha-baude.at/cache/LEAN`.
pub(crate) const DEFAULT_URL: &str = concat!("https://leap.mitscha-baude.at/cache/", env!("LEAN_VERSION"));

/// What an archive's record names as the deferred pack: the one beside the archive, whose URL `get` gives it.
const DEFERRED: &str = "beside";

/// How many artifacts' deferred suffixes a frame of the deferred pack holds: a reader that needs one fetches its frame.
const FRAME: usize = 16;

/// The zstd window of an archive and of its deferred pack's frames (`--long=23`): a decoder takes up to 8 MiB for it, which
/// `leap cache get` holds while the archive streams in and `leap cache get --full` once per frame it decodes. Mathlib's
/// archive is about 3% larger than with a 128 MiB window, whose decoder would hold about 120 MiB more.
pub(super) const WINDOW_LOG: u32 = 23;

/// The server's directory of the binary's Lean version: `LEAP_CACHE_URL`, else [`DEFAULT_URL`].
pub(crate) fn url() -> String {
    std::env::var("LEAP_CACHE_URL").unwrap_or_else(|_| DEFAULT_URL.to_string()).trim_end_matches('/').to_string()
}

/// How long a server's answer that it has no archive of a key stands.
const MISSING_FOR: std::time::Duration = std::time::Duration::from_secs(3600);

/// The key of package `package` at revision `rev`, whose own manifest pins the packages `pinned` (name and revision),
/// built over the base set `base` (its key) by this binary.
pub(crate) fn key(base: &Hash, package: &str, rev: &str, pinned: &[(String, String)]) -> Hash {
    key_of(env!("LEAP_BUILD_ID"), base, package, rev, pinned)
}

/// [`key`] for the binary of build identity `build_id`, which release/cache-key.py computes too: the release server
/// checks an archive's key with it, from the release's metadata (`leap-elab cache-identity`).
fn key_of(build_id: &str, base: &Hash, package: &str, rev: &str, pinned: &[(String, String)]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap dependency cache v1");
    h.update(build_id.as_bytes());
    h.update(base);
    let mut pinned = pinned.to_vec();
    pinned.sort();
    for (name, rev) in std::iter::once((package.to_string(), rev.to_string())).chain(pinned) {
        for part in [name.as_bytes(), rev.as_bytes()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
    }
    *h.finalize().as_bytes()
}

/// The git packages a Lake manifest (`lake-manifest.json`'s text) pins: name and revision.
pub(crate) fn pinned(manifest: &str) -> Result<Vec<(String, String)>, String> {
    let m: serde_json::Value = serde_json::from_str(manifest).map_err(|e| format!("a Lake manifest: {e}"))?;
    Ok(m["packages"].as_array().into_iter().flatten().filter_map(|p| {
        Some((p["name"].as_str()?.to_string(), p["rev"].as_str()?.to_string()))
    }).collect())
}

/// The archive's path on the server and in a published directory: `FORMAT/KEY.tar.zst`.
pub(crate) fn deferred_path(key: &Hash) -> String {
    format!("{}/{}.deferred", crate::artifact::hex(&crate::artifact::toolchain()), crate::artifact::hex(key))
}

pub(crate) fn archive_path(key: &Hash) -> String {
    format!("{}/{}.tar.zst", crate::artifact::hex(&crate::artifact::toolchain()), crate::artifact::hex(key))
}

/// The artifacts the server's archive of `key` brought into the user's cache `cache`, which a `get` unpacked
/// (`downloads/KEY`): none when it did not.
pub(crate) fn admitted(cache: &Path, key: &Hash) -> Result<Vec<Hash>, String> {
    let marker = cache.join("downloads").join(crate::artifact::hex(key));
    let text = match std::fs::read_to_string(&marker) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", marker.display())),
    };
    text.lines().skip(1).map(|h| crate::artifact::of_hex(h).map_err(|e| format!("{}: {e}", marker.display()))).collect()
}

/// What a download did.
pub(crate) enum Got {
    /// The server's archive, unpacked into the user's cache: its compressed size and the modules it held.
    Unpacked { bytes: u64, modules: usize },
    /// The user's cache holds the archive already: an earlier `get` unpacked it (`downloads/KEY` in the cache).
    Had,
    /// The server has no archive of the key.
    Missing,
}

/// The server's archive of `key`, verified against its SHA-256 and unpacked into the user's cache `cache`
/// (`~/.cache/leap`): each file written beside its place and renamed into it, a file the cache already has kept. Once
/// unpacked, `downloads/KEY` in the cache records it, and a later `get` of the key downloads nothing. A server without
/// the archive is asked again only after [`MISSING_FOR`] (`downloads/KEY.missing`). With `progress`, curl's progress bar
/// on standard error when it is a terminal: for one of the downloads that run at once, whose bars would overwrite each other.
pub(crate) fn download(key: &Hash, cache: &Path, derived: bool, progress: bool, downloading: impl FnOnce()) -> Result<Fetched, String> {
    download_from(&url(), key, cache, derived, progress, downloading)
}

/// What [`download`] found.
pub(crate) enum Fetched {
    /// The server's archive, checked and staged ([`Staged::admit_artifacts`], [`Staged::admit`]).
    Staged(Staged),
    /// The user's cache holds the archive already.
    Had,
    /// The server has no archive of the key.
    Missing,
}

/// An artifact of a staged archive, checked against its hash: of the module its header names, a prefix with its record
/// ([`super::partial`]) or whole.
struct StagedArtifact {
    rel: PathBuf,
    hash: Hash,
    module: String,
    record: Option<super::partial::Record>,
}

/// A downloaded archive, checked against its SHA-256, its artifacts against their hashes and its index entries for
/// their form, beside the user's cache, not yet in it: its artifacts enter first ([`Staged::admit_artifacts`]), then its
/// index entries and derived files ([`Staged::admit`]).
pub(crate) struct Staged {
    url: String,
    staging: PathBuf,
    files: Vec<PathBuf>,
    artifacts: Vec<StagedArtifact>,
    artifacts_admitted: bool,
    bytes: u64,
    marker: PathBuf,
    derived: bool,
}

impl Staged {
    /// The directory of the archive's index entries, which [`super::user_cache::UserCache::with_staged`] reads.
    pub(crate) fn index(&self) -> PathBuf {
        self.staging.join("files/index")
    }

    /// The keys of the archive's index entries.
    pub(crate) fn index_keys(&self) -> Vec<Hash> {
        self.files.iter().filter_map(|rel| rel.strip_prefix("index").ok())
            .map(|name| crate::artifact::of_hex(name.to_str().expect("an index entry named by its key")).expect("an index entry named by its key"))
            .collect()
    }

    /// The modules of the archive's artifacts, as their headers, which their hashes bind, name them.
    pub(crate) fn modules(&self) -> impl Iterator<Item = &str> {
        self.artifacts.iter().map(|a| a.module.as_str())
    }

    /// Admit the archive's artifacts into the user's cache `cache`, which content-addresses them: refused whole, none
    /// entering, when one is of a module that `owns` does not hold, its caller's of the archive's package. The cache
    /// takes an artifact's prefix with its record, which it checks no further than its hash binds it, from the archive of
    /// the artifact's own package alone.
    pub(crate) fn admit_artifacts(&mut self, cache: &Path, owns: impl Fn(&str) -> bool) -> Result<(), String> {
        if let Some(a) = self.artifacts.iter().find(|a| !owns(&a.module)) {
            return Err(format!("{}: an artifact of module {}, not one of the package's", self.url, a.module));
        }
        move_artifacts(&self.artifacts, &self.url, &self.staging.join("files"), cache)?;
        self.artifacts_admitted = true;
        Ok(())
    }

    /// Admit the archive's index entries and derived files into the user's cache `cache`, its artifacts there
    /// ([`Staged::admit_artifacts`]), and record it: refused whole when it has an index entry under a key outside
    /// `keys`, which its caller computed for the package's own modules.
    pub(crate) fn admit(self, cache: &Path, keys: &std::collections::HashSet<Hash>) -> Result<Got, String> {
        assert!(self.artifacts_admitted, "an archive's artifacts admitted before its entries");
        if let Some(key) = self.index_keys().iter().find(|k| !keys.contains(*k)) {
            return Err(format!("{}: an index entry under {}, not a key of the package's own modules", self.url, crate::artifact::hex(key)));
        }
        admit_entries(&self.files, &self.url, &self.staging.join("files"), cache, self.derived)?;
        // The marker names the archive and the artifacts it brought, which `get --full` completes.
        let artifacts: String = self.files.iter().filter_map(|rel| rel.strip_prefix("artifacts").ok()?.to_str()?.strip_suffix(".oleap"))
            .map(|hash| format!("{hash}\n")).collect();
        // Written whole beside it and renamed into place: a marker read is never one being written.
        let staged = self.staging.join("marker");
        std::fs::write(&staged, format!("{}\n{artifacts}", self.url)).map_err(|e| format!("{}: {e}", staged.display()))?;
        std::fs::rename(&staged, &self.marker).map_err(|e| format!("{}: {e}", self.marker.display()))?;
        Ok(Got::Unpacked { bytes: self.bytes, modules: self.files.iter().filter(|f| f.starts_with("artifacts")).count() })
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.staging);
    }
}

/// Whether `cache` has the archive of `key` unpacked.
pub(crate) fn had(key: &Hash, cache: &Path) -> bool {
    cache.join("downloads").join(crate::artifact::hex(key)).exists()
}

/// [`get`] from the server directory `server`.
fn download_from(server: &str, key: &Hash, cache: &Path, derived: bool, progress: bool, downloading: impl FnOnce()) -> Result<Fetched, String> {
    let url = format!("{server}/{}", archive_path(key));
    let deferred_url = format!("{server}/{}", deferred_path(key));
    if had(key, cache) { return Ok(Fetched::Had); }
    let marker = cache.join("downloads").join(crate::artifact::hex(key));
    let missing = marker.with_extension("missing");
    let recent = |m: std::fs::Metadata| m.modified().ok().and_then(|t| t.elapsed().ok()).is_some_and(|age| age < MISSING_FOR);
    if std::fs::metadata(&missing).is_ok_and(recent) { return Ok(Fetched::Missing); }
    std::fs::create_dir_all(marker.parent().expect("the downloads' directory")).map_err(|e| format!("{}: {e}", cache.display()))?;
    remove_abandoned_downloads(cache);
    let staging = tempdir(cache, "download")?;
    leap_sys::process::remove_dir_at_exit(staging.clone());
    let result = (|| {
        // The SHA-256 first, small: an archive the server lacks is known before anything large downloads.
        let sum = staging.join("archive.sha256");
        if !fetch(&format!("{url}.sha256"), &sum, false)? {
            std::fs::write(&missing, format!("{url}\n")).map_err(|e| format!("{}: {e}", missing.display()))?;
            return Ok(None);
        }
        let expected = std::fs::read_to_string(&sum).map_err(|e| format!("{}: {e}", sum.display()))?;
        let expected = expected.split_whitespace().next().unwrap_or_default().to_ascii_lowercase();
        downloading();
        // The archive streams from curl through the SHA-256 into the decoder and the untar, so that it is unpacked when it
        // has arrived. Its files enter the cache only after the whole archive matched its SHA-256.
        let mut curl = std::process::Command::new("curl");
        let progress = progress && std::io::IsTerminal::is_terminal(&std::io::stderr());
        let curl_err = staging.join("curl.err");
        // curl retries a server's transient error (HTTP 408, 429, 5xx), which comes before any of the archive's bytes; a
        // retry after some had been written would fail the SHA-256.
        curl.args([if progress { "--progress-bar" } else { "--silent" }, "--show-error", "--location", "--fail", "--retry", "2", "--output", "-"])
            .arg(&url)
            .stdout(std::process::Stdio::piped());
        leap_sys::process::die_with_parent_cmd(&mut curl);
        if progress {
            curl.stderr(std::process::Stdio::inherit());
        } else {
            curl.stderr(std::fs::File::create(&curl_err).map_err(|e| format!("{}: {e}", curl_err.display()))?);
        }
        let mut child = curl.spawn().map_err(|e| format!("curl: {e}"))?;
        let mut reader = Hashing::new(std::io::BufReader::with_capacity(1 << 20, child.stdout.take().expect("curl's output")));
        let curl_failed = |status: std::process::ExitStatus| {
            let err = std::fs::read_to_string(&curl_err).unwrap_or_default();
            match err.trim() {
                "" => format!("{url}: curl {status}"),
                err => format!("{url}: {err} ({status})"),
            }
        };
        let files = match extract(&mut reader, &url, &staging.join("files")) {
            Ok(files) => files,
            Err(e) => {
                // A curl that failed itself (a server error, a dropped connection) ended the stream early: its error is
                // the cause. One still running is stopped before its output closes, so that it does not fail writing.
                let _ = child.kill();
                drop(reader);
                let status = child.wait().map_err(|e| format!("curl: {e}"))?;
                return Err(if status.code().is_some_and(|c| c != 0) { curl_failed(status) } else { e });
            }
        };
        // The rest of the stream, which the untar did not need, still counts for the SHA-256.
        let drained = std::io::copy(&mut reader, &mut std::io::sink());
        let status = child.wait().map_err(|e| format!("curl: {e}"))?;
        if !status.success() { return Err(curl_failed(status)); }
        drained.map_err(|e| format!("{url}: {e}"))?;
        let (actual, bytes) = reader.finish();
        if actual != expected { return Err(format!("{url}: SHA-256 {actual}, the server's {expected}")); }
        let artifacts = check_artifacts(&files, &url, &staging.join("files"), &deferred_url)?;
        check_entries(&files, &url, &staging.join("files"))?;
        Ok(Some((files, artifacts, bytes)))
    })();
    match result {
        Ok(Some((files, artifacts, bytes))) =>
            Ok(Fetched::Staged(Staged { url, staging, files, artifacts, artifacts_admitted: false, bytes, marker, derived })),
        Ok(None) => {
            let _ = std::fs::remove_dir_all(&staging);
            Ok(Fetched::Missing)
        }
        Err(e) => {
            let _ = std::fs::remove_dir_all(&staging);
            Err(e)
        }
    }
}

/// `url` into `to` with curl: false when the server has none (404). With `progress`, curl's progress bar on standard
/// error.
fn fetch(url: &str, to: &Path, progress: bool) -> Result<bool, String> {
    let mut curl = std::process::Command::new("curl");
    curl.args([if progress { "--progress-bar" } else { "--silent" }, "--show-error", "--location", "--retry", "2", "--write-out", "%{http_code}", "--output"]);
    leap_sys::process::die_with_parent_cmd(&mut curl);
    if progress { curl.stderr(std::process::Stdio::inherit()); }
    let out = curl.arg(to).arg(url).output().map_err(|e| format!("curl: {e}"))?;
    let code = String::from_utf8_lossy(&out.stdout).trim().to_string();
    match code.as_str() {
        "200" if out.status.success() => Ok(true),
        "404" => Ok(false),
        _ => Err(format!("{url}: {} (HTTP {code})", String::from_utf8_lossy(&out.stderr).trim())),
    }
}

/// A reader that hashes, with SHA-256, and counts every byte read through it.
struct Hashing<R> {
    inner: R,
    hash: sha2::Sha256,
    bytes: u64,
}

impl<R: Read> Hashing<R> {
    fn new(inner: R) -> Self {
        use sha2::Digest;
        Self { inner, hash: sha2::Sha256::new(), bytes: 0 }
    }

    /// The SHA-256 (hex) and the count of the bytes read.
    fn finish(self) -> (String, u64) {
        use sha2::Digest;
        (self.hash.finalize().iter().map(|b| format!("{b:02x}")).collect(), self.bytes)
    }
}

impl<R: Read> Read for Hashing<R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        use sha2::Digest;
        let n = self.inner.read(buf)?;
        self.hash.update(&buf[..n]);
        self.bytes += n as u64;
        Ok(n)
    }
}

fn sha256(file: &Path) -> Result<String, String> {
    use sha2::Digest;
    let mut f = std::fs::File::open(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut h = sha2::Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f.read(&mut buf).map_err(|e| format!("{}: {e}", file.display()))?;
        if n == 0 { break; }
        h.update(&buf[..n]);
    }
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/// The zstd-compressed tar archive `archive` (named `what` in errors) unpacked into `staging`: its files' paths. An archive
/// holds regular files: `artifacts/NAME` and `index/NAME`, and under `snapshots/NAME/` and `startup/NAME/` what a build
/// derived from the set ([`derived_files`]).
fn extract(archive: impl Read, what: &str, staging: &Path) -> Result<Vec<PathBuf>, String> {
    let mut decoder = zstd::stream::read::Decoder::new(archive).map_err(|e| format!("{what}: {e}"))?;
    decoder.window_log_max(WINDOW_LOG).map_err(|e| format!("{what}: {e}"))?;
    let mut tar = tar::Archive::new(decoder);
    let mut files = Vec::new();
    for entry in tar.entries().map_err(|e| format!("{what}: {e}"))? {
        let mut entry = entry.map_err(|e| format!("{what}: {e}"))?;
        let rel = entry.path().map_err(|e| format!("{what}: {e}"))?.into_owned();
        let depth = rel.components().count();
        let safe = rel.components().all(|c| matches!(c, std::path::Component::Normal(_)))
            && match rel.components().next().map(|c| c.as_os_str()) {
                Some(d) if d == "artifacts" || d == "index" || d == "partial" => depth == 2,
                Some(d) if d == "snapshots" || d == "startup" => depth >= 3,
                _ => false,
            };
        if !safe || !entry.header().entry_type().is_file() {
            return Err(format!("{what}: unexpected entry {}", rel.display()));
        }
        let to = staging.join(&rel);
        std::fs::create_dir_all(to.parent().expect("an entry's directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        entry.unpack(&to).map_err(|e| format!("{}: {e}", to.display()))?;
        files.push(rel);
    }
    Ok(files)
}

/// The artifacts among the files `files` an archive (named `what` in errors) unpacked into `staging`, each checked
/// against its hash, a prefix against its hash and its record, whose deferred pack becomes `deferred_url`'s, the one
/// this archive came with. Each is checked while its bytes are fresh: the sets made from the store take its artifacts as
/// they are ([`super::deps::DependencySet::write`]).
fn check_artifacts(files: &[PathBuf], what: &str, staging: &Path, deferred_url: &str) -> Result<Vec<StagedArtifact>, String> {
    let artifacts = staging.join("artifacts");
    let checked = super::par::map(files, |rel| {
        let Ok(name) = rel.strip_prefix("artifacts") else { return Ok(None) };
        let hash = name.to_str().and_then(|n| n.strip_suffix(".oleap")).and_then(|h| crate::artifact::of_hex(h).ok())
            .ok_or_else(|| format!("{what}: an artifact not named by its hash: {}", rel.display()))?;
        let Some(mut record) = super::partial::record(staging, &hash).map_err(|e| format!("{what}: {e}"))? else {
            let a = crate::artifact::Artifact::open(&artifacts, &hash).map_err(|e| format!("{what}: {e}"))?;
            a.verify().map_err(|e| format!("{what}: {e}"))?;
            return Ok(Some(StagedArtifact { rel: rel.clone(), hash, module: a.header.module.clone(), record: None }));
        };
        let bytes = std::fs::read(staging.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
        super::partial::check_prefix(&bytes, &hash, &record).map_err(|e| format!("{what}: {}: {e}", rel.display()))?;
        if record.deferred.url != DEFERRED { return Err(format!("{what}: {}'s record names another deferred pack", rel.display())); }
        record.deferred.url = deferred_url.to_string();
        let module = crate::artifact::Artifact::head(&bytes).map_err(|e| format!("{what}: {}: {e}", rel.display()))?.module;
        Ok(Some(StagedArtifact { rel: rel.clone(), hash, module, record: Some(record) }))
    });
    Ok(checked.into_iter().collect::<Result<Vec<_>, String>>()?.into_iter().flatten().collect())
}

/// The checked artifacts `artifacts` of an archive (named `what` in errors) staged in `staging` into the user's cache
/// `cache`, which content-addresses them, unless it has them: each prefix with its record, which admits it, first.
fn move_artifacts(artifacts: &[StagedArtifact], what: &str, staging: &Path, cache: &Path) -> Result<(), String> {
    for a in artifacts {
        let Some(record) = &a.record else { continue };
        super::partial::admit(cache, &a.hash, record, &staging.join(&a.rel)).map_err(|e| format!("{what}: {e}"))?;
    }
    for a in artifacts.iter().filter(|a| a.record.is_none()) {
        let to = cache.join(&a.rel);
        if to.exists() { continue; }
        std::fs::create_dir_all(to.parent().expect("a cache directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        std::fs::rename(staging.join(&a.rel), &to).map_err(|e| format!("{}: {e}", to.display()))?;
    }
    Ok(())
}

/// Check the index entries among the files `files` an archive (named `what` in errors) unpacked into `staging` for the
/// form a lookup reads (`build::user_cache`): each named by its key in lowercase hex, an object with its artifact's hash,
/// its reads and its messages.
fn check_entries(files: &[PathBuf], what: &str, staging: &Path) -> Result<(), String> {
    for rel in files.iter().filter(|rel| rel.starts_with("index")) {
        let name = rel.file_name().and_then(|n| n.to_str()).unwrap_or_default();
        if crate::artifact::of_hex(name).ok().is_none_or(|key| crate::artifact::hex(&key) != name) {
            return Err(format!("{what}: an index entry not named by its key: {}", rel.display()));
        }
        let text = std::fs::read_to_string(staging.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
        let entry: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("{what}: {}: {e}", rel.display()))?;
        let artifact = entry["artifact"].as_str().is_some_and(|h| crate::artifact::of_hex(h).is_ok());
        if !artifact || !entry["reads"].is_array() || !entry["messages"].is_string() {
            return Err(format!("{what}: {}: not an index entry", rel.display()));
        }
    }
    Ok(())
}

/// The index entries of a staged archive's files `files` (named `what`) in `staging`, whose artifacts are in the user's
/// cache `cache` ([`move_artifacts`]), into it, and with `derived` what its packer's build derived from its dependency
/// set: each directory unless the cache has it, a snapshot as a build here would publish it, a startup cache by a
/// rename (one that a build here wrote meanwhile stays).
fn admit_entries(files: &[PathBuf], what: &str, staging: &Path, cache: &Path, derived: bool) -> Result<(), String> {
    // What its packer's build derived from its dependency set enters only from the archive of the package whose closure
    // the workspace's set is: the archive of a package it depends on carries that package's set's.
    let mut dirs: Vec<PathBuf> = if derived { files.iter().filter_map(|rel| derived_dir(rel)).collect() } else { Vec::new() };
    dirs.sort_unstable();
    dirs.dedup();
    for dir in dirs.iter().filter(|dir| dir.starts_with("snapshots")) {
        let name = dir.file_name().and_then(|n| n.to_str()).expect("a snapshot's name");
        if !super::cache::snapshot_complete(&staging.join(dir), name) {
            return Err(format!("{what}: {} is not a complete snapshot", dir.display()));
        }
    }
    for rel in files.iter().filter(|rel| rel.starts_with("index")) {
        let to = cache.join(rel);
        // A file the cache has stays, but an index entry scoped to source paths yields to the archive's portable one.
        if to.exists() && !super::user_cache::yields_to(&to, &staging.join(rel)) { continue; }
        std::fs::create_dir_all(to.parent().expect("a cache directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        std::fs::rename(staging.join(rel), &to).map_err(|e| format!("{}: {e}", to.display()))?;
    }
    for dir in dirs {
        let staged = staging.join(&dir);
        if dir.starts_with("snapshots") {
            let installed = super::cache::install(&cache.join("snapshots"), &staged)
                .map_err(|e| format!("install snapshot {}: {e}", cache.join(&dir).display()))?;
            if !installed { return Err(format!("{what}: {} is not a complete snapshot", dir.display())); }
        } else {
            let to = cache.join(&dir);
            if to.exists() { continue; }
            std::fs::create_dir_all(to.parent().expect("a cache directory")).map_err(|e| format!("{}: {e}", to.display()))?;
            if let Err(e) = std::fs::rename(&staged, &to)
                && !matches!(e.kind(), std::io::ErrorKind::DirectoryNotEmpty | std::io::ErrorKind::AlreadyExists)
            {
                return Err(format!("{}: {e}", to.display()));
            }
        }
    }
    Ok(())
}

/// The directory, `snapshots/NAME` or `startup/NAME`, of a file of what a build derived from the dependency set
/// ([`derived_files`]); none for an artifact or an index entry.
fn derived_dir(rel: &Path) -> Option<PathBuf> {
    let mut parts = rel.components();
    let (Some(top), Some(name)) = (parts.next(), parts.next()) else { return None };
    (top.as_os_str() == "snapshots" || top.as_os_str() == "startup").then(|| Path::new(top.as_os_str()).join(name))
}

/// What a build derived from a dependency set ([`derived_files`]).
pub(crate) struct Derived {
    /// Relative to the user's cache.
    pub files: Vec<PathBuf>,
    /// Whether they hold the set's dependency snapshot and kernel image.
    pub snapshots: bool,
}

/// The files, relative to the user's cache `cache`, of what a build derives from the dependency set `set` and a first
/// build elsewhere would make again: the set's dependency snapshot and kernel image, when the build made both complete
/// (a build over the set made the snapshot; a build of more than one module, the image), and the images' startup caches
/// (`startup/*/` with an `olean-entries.bin`; the other startup caches are keyed by this machine's files). Files a writer
/// left behind (`*.tmp`, `*.new`) are not among them.
pub(crate) fn derived_files(cache: &Path, set: &Hash) -> Result<Derived, String> {
    fn walk(cache: &Path, rel: &Path, files: &mut Vec<PathBuf>) -> Result<(), String> {
        let dir = cache.join(rel);
        let mut entries: Vec<_> = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?
            .collect::<Result<_, _>>().map_err(|e| format!("{}: {e}", dir.display()))?;
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let rel = rel.join(entry.file_name());
            if entry.file_type().map_err(|e| format!("{}: {e}", rel.display()))?.is_dir() {
                walk(cache, &rel, files)?;
            } else if rel.extension().is_none_or(|e| e != "tmp" && e != "new") {
                files.push(rel);
            }
        }
        Ok(())
    }
    let mut files = Vec::new();
    let names = [super::cache::dependency_set(set), super::cache::KernelImageKeys::dependencies().key(set)];
    let snapshots = names.iter().all(|name| super::cache::snapshot_complete(&cache.join("snapshots").join(name), name));
    if snapshots {
        for name in &names { walk(cache, &Path::new("snapshots").join(name), &mut files)?; }
    }
    let startup = cache.join("startup");
    let caches: Vec<_> = match std::fs::read_dir(&startup) {
        Ok(entries) => entries.collect::<Result<_, _>>().map_err(|e| format!("{}: {e}", startup.display()))?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Vec::new(),
        Err(e) => return Err(format!("{}: {e}", startup.display())),
    };
    let mut caches: Vec<_> = caches.into_iter().filter(|e| e.path().join("olean-entries.bin").is_file()).collect();
    caches.sort_by_key(|e| e.file_name());
    for entry in caches { walk(cache, &Path::new("startup").join(entry.file_name()), &mut files)?; }
    Ok(Derived { files, snapshots })
}

/// The archive of the cache files `files` (paths relative to the user's cache `cache`), as `OUT/FORMAT/KEY.tar.zst`
/// with its SHA-256 beside it: zstd at level 19 with a window of 2^`WINDOW_LOG`, compressed on `threads` threads. Its path.
pub(crate) fn pack(key: &Hash, cache: &Path, files: &[PathBuf], out: &Path, threads: u32) -> Result<PathBuf, String> {
    let archive = out.join(archive_path(key));
    // An archive is one workspace's dependency set with what its build derived from that set: another workspace's pack
    // under the same key would replace it with a set its consumers do not have.
    if archive.exists() { return Err(format!("{}: packed already", archive.display())); }
    let dir = archive.parent().expect("the format's directory");
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let staging = archive.with_extension(format!("zst.{}.tmp", std::process::id()));
    let file = std::fs::File::create(&staging).map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut encoder = zstd::stream::write::Encoder::new(file, 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    encoder.long_distance_matching(true).and_then(|_| encoder.window_log(WINDOW_LOG)).and_then(|_| encoder.multithread(threads))
        .map_err(|e| format!("{}: {e}", staging.display()))?;
    // Each artifact's cut. One that has nothing past it goes whole; the others' suffixes go to the deferred pack in
    // frames of FRAME artifacts in the archive's order, compressed in parallel and written in order.
    let artifacts: Vec<(&PathBuf, Hash)> = files.iter().filter_map(|rel| {
        let name = rel.strip_prefix("artifacts").ok()?.to_str()?.strip_suffix(".oleap")?;
        Some((rel, crate::artifact::of_hex(name).ok()?))
    }).collect();
    let cuts = super::par::map(&artifacts, |(rel, hash)| {
        // A partial artifact of the packer's cache, which a `get` put there, completes first: an archive holds artifacts
        // whole, cut here.
        let path = super::partial::whole(&cache.join(rel), hash).map_err(|e| format!("{}: {e}", rel.display()))?;
        let a = crate::artifact::Artifact::map(&path, hash).map_err(|e| format!("{}: {e}", rel.display()))?;
        let cut = super::partial::cut(&a).map_err(|e| format!("{}: {e}", rel.display()))?;
        let len = a.file.metadata().map_err(|e| format!("{}: {e}", rel.display()))?.len() as usize;
        if cut == len { return Ok(None); }
        // The cold extensions the module data names, which a reader of the prefix maps the cold entries for alone.
        #[derive(serde::Deserialize)]
        struct Cold { #[serde(default)] cold_entries_exts: Option<Vec<String>> }
        if !a.has_section(crate::artifact::Section::Module) { return Ok(Some((cut, None))); }
        let module = a.section(crate::artifact::Section::Module).map_err(|e| format!("{}: {e}", rel.display()))?;
        let cold: Cold = crate::json::from_slice_deep(module).map_err(|e| format!("{}: its module data: {e}", rel.display()))?;
        Ok(Some((cut, cold.cold_entries_exts)))
    }).into_iter().collect::<Result<Vec<Option<(usize, Option<Vec<String>>)>>, String>>()?;
    let split: Vec<(&PathBuf, Hash, usize, Option<Vec<String>>)> = artifacts.iter().zip(cuts)
        .filter_map(|(&(rel, hash), cut)| { let (cut, cold) = cut?; Some((rel, hash, cut, cold)) }).collect();
    let frames: Vec<&[(&PathBuf, Hash, usize, Option<Vec<String>>)]> = split.chunks(FRAME).collect();
    let compressed = super::par::map(&frames, |frame| -> Result<(Vec<u8>, Vec<super::partial::Record>), String> {
        let mut bytes = Vec::new();
        let mut records = Vec::with_capacity(frame.len());
        for (rel, _, cut, cold) in frame.iter() {
            let cut = *cut;
            let whole = std::fs::read(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
            let (prefix, suffix) = whole.split_at(cut);
            records.push(super::partial::Record {
                cut: cut as u64,
                prefix: blake3::hash(prefix).to_hex().to_string(),
                suffix: blake3::hash(suffix).to_hex().to_string(),
                deferred: super::partial::Deferred { url: DEFERRED.to_string(), frame_at: 0, frame: 0, offset: bytes.len() as u64, len: suffix.len() as u64 },
                cold_exts: cold.clone(),
            });
            bytes.extend_from_slice(suffix);
        }
        let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 19).map_err(|e| e.to_string())?;
        encoder.long_distance_matching(true).and_then(|_| encoder.window_log(WINDOW_LOG)).map_err(|e| e.to_string())?;
        encoder.write_all(&bytes).map_err(|e| e.to_string())?;
        Ok((encoder.finish().map_err(|e| e.to_string())?, records))
    });
    let deferred = out.join(deferred_path(key));
    let deferred_staging = deferred.with_extension(format!("deferred.{}.tmp", std::process::id()));
    let fail = |e: std::io::Error| format!("{}: {e}", deferred_staging.display());
    let mut pack_file = std::io::BufWriter::new(std::fs::File::create(&deferred_staging).map_err(fail)?);
    let mut records = std::collections::HashMap::with_capacity(split.len());
    let mut at = 0u64;
    for (frame, result) in frames.iter().zip(compressed) {
        let (bytes, frame_records) = result?;
        pack_file.write_all(&bytes).map_err(fail)?;
        for (&(_, hash, _, _), mut record) in frame.iter().zip(frame_records) {
            (record.deferred.frame_at, record.deferred.frame) = (at, bytes.len() as u64);
            records.insert(hash, record);
        }
        at += bytes.len() as u64;
    }
    pack_file.into_inner().map_err(|e| fail(e.into_error()))?.sync_all().map_err(fail)?;
    let mut tar = tar::Builder::new(encoder);
    tar.mode(tar::HeaderMode::Deterministic);
    let entry = |tar: &mut tar::Builder<_>, rel: &Path, bytes: &[u8]| -> Result<(), String> {
        let mut header = tar::Header::new_gnu();
        header.set_size(bytes.len() as u64);
        header.set_mode(0o644);
        header.set_mtime(0);
        header.set_entry_type(tar::EntryType::Regular);
        tar.append_data(&mut header, rel, bytes).map_err(|e| format!("{}: {e}", rel.display()))
    };
    let hashes: std::collections::HashMap<&Path, Hash> = artifacts.iter().map(|&(rel, hash)| (rel.as_path(), hash)).collect();
    for rel in files {
        match hashes.get(rel.as_path()).and_then(|hash| records.get(hash)) {
            Some(record) => {
                let whole = std::fs::read(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
                entry(&mut tar, rel, &whole[..record.cut as usize])?;
            }
            None => tar.append_path_with_name(cache.join(rel), rel).map_err(|e| format!("{}: {e}", rel.display()))?,
        }
    }
    for &(_, hash, _, _) in &split {
        let path = Path::new("partial").join(format!("{}.json", crate::artifact::hex(&hash)));
        entry(&mut tar, &path, &serde_json::to_vec(&records[&hash]).expect("a record"))?;
    }
    let encoder = tar.into_inner().map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut file = encoder.finish().map_err(|e| format!("{}: {e}", staging.display()))?;
    file.flush().map_err(|e| format!("{}: {e}", staging.display()))?;
    drop(file);
    let sum = sha256(&staging)?;
    let name = archive.file_name().expect("the archive's name").to_string_lossy().into_owned();
    std::fs::write(archive.with_extension("zst.sha256"), format!("{sum}  {name}\n")).map_err(|e| format!("{}: {e}", archive.display()))?;
    std::fs::rename(&deferred_staging, &deferred).map_err(|e| format!("{}: {e}", deferred.display()))?;
    std::fs::rename(&staging, &archive).map_err(|e| format!("{}: {e}", archive.display()))?;
    Ok(archive)
}

/// Remove the staging directories in `cache` of downloads whose process is gone (killed by a signal, which skips the
/// cleanup), so that they do not accumulate.
fn remove_abandoned_downloads(cache: &Path) {
    let Ok(entries) = std::fs::read_dir(cache) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(pid) = name.to_str().and_then(|n| n.strip_prefix(".download-")).and_then(|p| p.split('-').next()?.parse::<u32>().ok()) else { continue };
        if !Path::new("/proc").join(pid.to_string()).exists() {
            let _ = std::fs::remove_dir_all(entry.path());
        }
    }
}

/// A new directory in `dir` of this process, apart from its others: a `get` stages each package's archive.
fn tempdir(dir: &Path, what: &str) -> Result<PathBuf, String> {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let t = dir.join(format!(".{what}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&t);
    std::fs::create_dir_all(&t).map_err(|e| format!("{}: {e}", t.display()))?;
    Ok(t)
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    /// A download from `server` admitted with every module its artifacts are of and every index key it stages.
    fn get_from(server: &str, key: &Hash, cache: &Path, derived: bool, downloading: impl FnOnce()) -> Result<Got, String> {
        match download_from(server, key, cache, derived, false, downloading)? {
            Fetched::Staged(mut staged) => {
                staged.admit_artifacts(cache, |_| true)?;
                let keys = staged.index_keys().into_iter().collect();
                staged.admit(cache, &keys)
            }
            Fetched::Had => Ok(Got::Had),
            Fetched::Missing => Ok(Got::Missing),
        }
    }

    /// The artifacts of the files `files` an archive (named `what`) unpacked into `staging`, checked, into the cache
    /// `cache`.
    fn admit_artifacts(files: &[PathBuf], what: &str, staging: &Path, cache: &Path) -> Result<(), String> {
        move_artifacts(&check_artifacts(files, what, staging, "")?, what, staging, cache)
    }

    /// An archive's artifacts enter only when they are of its package's modules, and its index entries only under the
    /// keys its caller computed for them: an artifact of another module refuses the archive, nothing of it entering; an
    /// entry under another key refuses it, its entries, derived files and marker kept out, its artifacts, which the
    /// store content-addresses, in. An entry not named by its key, or not of an entry's form, refuses it at download.
    #[test]
    fn an_archive_enters_under_its_keys_alone() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-keys-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let from = root.join("from");
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        std::fs::create_dir_all(from.join("index")).unwrap();
        let entry = format!("{{\"artifact\":\"{}\",\"reads\":[],\"messages\":\"\"}}", crate::artifact::hex(&hash));
        let (own, other) = ([1u8; 32], [2u8; 32]);
        for key in [own, other] {
            std::fs::write(from.join("index").join(crate::artifact::hex(&key)), &entry).unwrap();
        }
        let files = [artifact.clone(), Path::new("index").join(crate::artifact::hex(&own)), Path::new("index").join(crate::artifact::hex(&other))];
        let key = [7; 32];
        let out = root.join("out");
        pack(&key, &from, &files, &out, 2).unwrap();
        let server = serve(out.clone());
        let admitted = |cache: &Path, module: &str, keys: &[[u8; 32]]| match download_from(&server, &key, cache, true, false, || {}).unwrap() {
            Fetched::Staged(mut staged) => {
                assert_eq!(staged.modules().collect::<Vec<_>>(), ["P"]);
                staged.admit_artifacts(cache, |m| m == module)?;
                staged.admit(cache, &keys.iter().copied().collect())
            }
            _ => panic!("not staged"),
        };
        let foreign = root.join("foreign");
        assert!(admitted(&foreign, "Q", &[own, other]).is_err());
        assert!(!foreign.join(&artifact).exists());
        assert!(!crate::artifact::partial_record(&foreign, &hash).exists());
        assert!(!foreign.join("index").join(crate::artifact::hex(&own)).exists());
        let refused = root.join("refused");
        assert!(admitted(&refused, "P", &[own]).is_err());
        assert!(!refused.join("index").join(crate::artifact::hex(&own)).exists());
        assert!(!refused.join("downloads").join(crate::artifact::hex(&key)).exists());
        assert!(refused.join(&artifact).exists());
        let taken = root.join("taken");
        assert!(matches!(admitted(&taken, "P", &[own, other]), Ok(Got::Unpacked { .. })));
        assert!(taken.join("index").join(crate::artifact::hex(&other)).exists());
        let lettered = crate::artifact::hex(&[0xab; 32]);
        for (name, text) in [(lettered.to_uppercase(), entry.clone()), ("k".to_string(), entry.clone()), (lettered, "{\"artifact\":\"a\"}".to_string())] {
            let bad = root.join("bad");
            let _ = std::fs::remove_dir_all(&bad);
            std::fs::create_dir_all(bad.join("index")).unwrap();
            std::fs::write(bad.join("index").join(&name), &text).unwrap();
            let out = root.join("out-bad");
            let _ = std::fs::remove_dir_all(&out);
            archive_of(&bad, &[Path::new("index").join(&name)], &out);
            std::fs::write(out.join(archive_path(&[8; 32])).with_extension("zst.sha256"), sha256(&out.join(archive_path(&[8; 32]))).unwrap()).unwrap();
            let into = root.join("into");
            assert!(download_from(&serve(out), &[8; 32], &into, true, false, || {}).is_err(), "{name}");
            assert!(!into.join("index").join(&name).exists(), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// An archive of `files` of `from` taken whole, as `pack` would were they not artifacts it cuts: for inputs `pack`
    /// refuses.
    fn archive_of(from: &Path, files: &[PathBuf], out: &Path) -> PathBuf {
        let archive = out.join(archive_path(&[8; 32]));
        std::fs::create_dir_all(archive.parent().unwrap()).unwrap();
        let mut tar = tar::Builder::new(zstd::stream::write::Encoder::new(std::fs::File::create(&archive).unwrap(), 3).unwrap());
        for rel in files { tar.append_path_with_name(from.join(rel), rel).unwrap(); }
        tar.into_inner().unwrap().finish().unwrap();
        archive
    }

    /// A packed archive unpacks into another cache as the files it was packed from; a cache's own copy stays.
    #[test]
    fn pack_then_unpack() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, to, out) = (root.join("from"), root.join("to"), root.join("out"));
        // A store artifact, named by its hash, and an index entry.
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        std::fs::create_dir_all(from.join("index")).unwrap();
        std::fs::write(from.join("index/k"), "{\"artifact\":\"a\"}").unwrap();
        let files = [artifact.clone(), PathBuf::from("index/k")];
        let key = [7; 32];
        let archive = pack(&key, &from, &files, &out, 2).unwrap();
        assert!(archive.with_extension("zst.sha256").is_file());
        // An archive once packed stays: another pack under its key is refused.
        assert!(pack(&key, &from, &files, &out, 2).is_err());
        std::fs::create_dir_all(to.join("index")).unwrap();
        std::fs::write(to.join("index/k"), "kept").unwrap();
        let staging = tempdir(&to, "test").unwrap();
        let unpack = |archive: &Path, staging: &Path, cache: &Path| -> Result<usize, String> {
            let what = archive.display().to_string();
            let files = extract(std::fs::File::open(archive).unwrap(), &what, staging)?;
            admit_artifacts(&files, &what, staging, cache)?;
            admit_entries(&files, &what, staging, cache, true)?;
            Ok(files.len())
        };
        // The artifact's prefix, its record and the index entry; the deferred pack beside the archive.
        assert_eq!(unpack(&archive, &staging, &to).unwrap(), 3);
        let record = super::super::partial::record(&to, &hash).unwrap().unwrap();
        assert_eq!(record.cold_exts, Some(vec!["Lean.declRangeExt".to_string()]), "the cold extensions the module data names");
        let whole = std::fs::read(from.join(&artifact)).unwrap();
        assert_eq!(std::fs::read(to.join(&artifact)).unwrap(), &whole[..record.cut as usize]);
        assert!(out.join(deferred_path(&key)).is_file());
        assert_eq!(std::fs::read_to_string(to.join("index/k")).unwrap(), "kept");
        // An artifact not named by its hash, or whose bytes are not its hash's, enters no store.
        for (name, bytes) in [("a.oleap", std::fs::read(from.join(&artifact)).unwrap()), (artifact.file_name().unwrap().to_str().unwrap(), b"other".to_vec())] {
            let bad = root.join("bad");
            let _ = std::fs::remove_dir_all(&bad);
            std::fs::create_dir_all(bad.join("artifacts")).unwrap();
            std::fs::write(bad.join("artifacts").join(name), bytes).unwrap();
            let archive = archive_of(&bad, &[PathBuf::from("artifacts").join(name)], &root.join("out-bad").join(name));
            let into = root.join("into");
            let staging = tempdir(&into, "test").unwrap();
            assert!(unpack(&archive, &staging, &into).is_err(), "{name}");
            assert!(!into.join("artifacts").join(name).exists(), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// What a build derived from a set travels with the archive: its dependency snapshot and kernel image are installed
    /// whole in the snapshot cache, a startup cache in `startup`; a snapshot that is not complete is refused.
    #[test]
    fn derived_files_travel_and_install() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-derived-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let set = [3; 32];
        let names = [super::super::cache::dependency_set(&set), super::super::cache::KernelImageKeys::dependencies().key(&set)];
        // A sealed snapshot: its files and `snapshot.json` naming them with their lengths, and a later cache beside them.
        let seal = |dir: &Path, key: &str, len: usize| {
            std::fs::create_dir_all(dir.join("views")).unwrap();
            std::fs::write(dir.join("data.bin"), vec![1u8; 10]).unwrap();
            std::fs::write(dir.join("views/later.bin"), b"later").unwrap();
            std::fs::write(dir.join("snapshot.json"), format!("{{\"key\":\"{key}\",\"files\":{{\"data.bin\":{len}}}}}")).unwrap();
        };
        for name in &names { seal(&from.join("snapshots").join(name), name, 10); }
        std::fs::create_dir_all(from.join("startup/abc")).unwrap();
        std::fs::write(from.join("startup/abc/olean-entries.bin"), b"entries").unwrap();
        std::fs::write(from.join("startup/region-headers.bin"), b"headers").unwrap();
        std::fs::create_dir_all(from.join("startup/local")).unwrap();
        std::fs::write(from.join("startup/local/module-visibility.bin"), b"this machine's").unwrap();
        std::fs::write(from.join("startup/abc/olean-entries.bin.tmp"), b"half written").unwrap();
        std::fs::write(from.join("startup/abc/ir-functions.bin.7.1.new"), b"half written").unwrap();
        let derived = derived_files(&from, &set).unwrap();
        assert!(derived.snapshots);
        let files = derived.files;
        assert!(files.iter().all(|f| f.starts_with("snapshots") || f.starts_with("startup/abc")), "{files:?}");
        assert!(files.iter().all(|f| f.extension().is_none_or(|e| e != "tmp" && e != "new")), "{files:?}");
        let archive = pack(&[5; 32], &from, &files, &out, 2).unwrap();
        let to = root.join("to");
        let staging = tempdir(&to, "test").unwrap();
        let what = archive.display().to_string();
        let extracted = extract(std::fs::File::open(&archive).unwrap(), &what, &staging).unwrap();
        admit_artifacts(&extracted, &what, &staging, &to).unwrap();
        // A failure to acquire the destination lease leaves the staged archive available to retry.
        let first = names.iter().min().unwrap();
        let blocked = to.join("snapshots").join(format!("{first}.build"));
        std::fs::create_dir_all(&blocked).unwrap();
        let error = admit_entries(&extracted, &what, &staging, &to, true).unwrap_err();
        assert!(error.contains(to.join("snapshots").join(first).to_str().unwrap()), "{error}");
        std::fs::remove_dir(blocked).unwrap();
        admit_entries(&extracted, &what, &staging, &to, true).unwrap();
        for name in &names {
            let dir = to.join("snapshots").join(name);
            assert!(super::super::cache::snapshot_complete(&dir, name), "{name}");
            assert_eq!(std::fs::read(dir.join("views/later.bin")).unwrap(), b"later");
            assert!(to.join("snapshots").join(format!("{name}.lease")).is_file(), "{name}");
        }
        assert_eq!(std::fs::read(to.join("startup/abc/olean-entries.bin")).unwrap(), b"entries");
        // A snapshot whose files are not those its seal names enters no cache.
        let bad = root.join("bad");
        for name in &names { seal(&bad.join("snapshots").join(name), name, 11); }
        let derived = derived_files(&bad, &set).unwrap();
        assert!(!derived.snapshots && derived.files.is_empty(), "{:?}", derived.files);
        let files: Vec<PathBuf> = names.iter().map(|n| Path::new("snapshots").join(n).join("data.bin"))
            .chain(names.iter().map(|n| Path::new("snapshots").join(n).join("snapshot.json"))).collect();
        let archive = pack(&[6; 32], &bad, &files, &out, 2).unwrap();
        let into = root.join("into");
        let staging = tempdir(&into, "test").unwrap();
        let extracted = extract(std::fs::File::open(&archive).unwrap(), &what, &staging).unwrap();
        assert!(admit_artifacts(&extracted, &what, &staging, &into).and_then(|()| admit_entries(&extracted, &what, &staging, &into, true)).is_err());
        assert!(!into.join("snapshots").join(&names[0]).exists());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// An HTTP server, on its own thread, of the files under `dir`: 404 for a file it lacks, a range of one when asked. A
    /// file with a `.cut` beside it (holding a number N) is announced whole and sent only in its first N bytes, a
    /// connection that drops.
    pub(in crate::build) fn serve(dir: PathBuf) -> String {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { continue };
                let mut request = Vec::new();
                let mut buf = [0u8; 4096];
                while !request.windows(4).any(|w| w == b"\r\n\r\n") {
                    match stream.read(&mut buf) {
                        Ok(0) | Err(_) => break,
                        Ok(n) => request.extend_from_slice(&buf[..n]),
                    }
                }
                let request = String::from_utf8_lossy(&request).into_owned();
                let file = dir.join(request.split_whitespace().nth(1).unwrap_or("/").trim_start_matches('/'));
                // A range request (`Range: bytes=A-B`) gets those bytes.
                let range = request.lines().find_map(|l| l.to_ascii_lowercase().strip_prefix("range: bytes=").map(str::to_owned))
                    .and_then(|r| r.split_once('-').map(|(a, b)| (a.trim().parse::<usize>().unwrap(), b.trim().parse::<usize>().unwrap())));
                let _ = match std::fs::read(&file) {
                    Ok(body) if range.is_some() => {
                        let (a, b) = range.unwrap();
                        let head = format!("HTTP/1.1 206 Partial Content\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", b + 1 - a);
                        stream.write_all(head.as_bytes()).and_then(|()| stream.write_all(&body[a..=b]))
                    }
                    Ok(body) => {
                        let cut = std::fs::read_to_string(file.with_extension("cut")).map_or(body.len(), |n| n.trim().parse().unwrap());
                        let head = format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", body.len());
                        stream.write_all(head.as_bytes()).and_then(|()| stream.write_all(&body[..cut]))
                    }
                    Err(_) => stream.write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"),
                };
            }
        });
        format!("http://{address}")
    }

    /// A served archive streams into the cache; one the server lacks, that arrives cut off, or whose bytes are not its
    /// SHA-256's leaves nothing in the cache and no staging behind, and says why. A dead process's staging goes.
    #[test]
    fn get_streams_and_fails_closed() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-get-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let from = root.join("from");
        // Incompressible, so that the archive is still arriving when a corrupt start fails the untar.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let records: Vec<u8> = (0..4 << 20).map(|_| { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state as u8 }).collect();
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), &records);
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        std::fs::create_dir_all(from.join("index")).unwrap();
        let entry = Path::new("index").join(crate::artifact::hex(&[1; 32]));
        std::fs::write(from.join(&entry), format!("{{\"artifact\":\"{}\",\"reads\":[],\"messages\":\"\"}}", crate::artifact::hex(&hash))).unwrap();
        let key = [7; 32];
        let good = root.join("good");
        let archive = pack(&key, &from, &[artifact.clone(), entry.clone()], &good, 2).unwrap();
        let sum = archive.with_extension("zst.sha256");
        let bytes = std::fs::read(&archive).unwrap();
        // A server like the good one, with `archive` as given or none.
        let server = |name: &str, archive: Option<&[u8]>| {
            let dir = root.join(name);
            let at = dir.join(archive_path(&key));
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::copy(&sum, at.with_extension("zst.sha256")).unwrap();
            if let Some(archive) = archive { std::fs::write(&at, archive).unwrap(); }
            (dir, at)
        };
        let staged = |cache: &Path| std::fs::read_dir(cache).unwrap().flatten().any(|e| e.file_name().to_string_lossy().starts_with(".download-"));

        let cache = root.join("cache-good");
        std::fs::create_dir_all(cache.join(".download-4294967295")).unwrap();
        let good_server = serve(good.clone());
        assert!(matches!(get_from(&good_server, &key, &cache, true, || {}), Ok(Got::Unpacked { modules: 1, .. })));
        // The artifact's prefix and its record, which names the deferred pack the server has beside the archive; the
        // artifact completes from it.
        let whole = std::fs::read(from.join(&artifact)).unwrap();
        let record = super::super::partial::record(&cache, &hash).unwrap().unwrap();
        assert_eq!(record.deferred.url, format!("{good_server}/{}", deferred_path(&key)));
        assert_eq!(std::fs::read(cache.join(&artifact)).unwrap(), &whole[..record.cut as usize]);
        super::super::partial::complete(&cache, &hash, &cache.join(&artifact)).unwrap();
        assert_eq!(std::fs::read(cache.join(&artifact)).unwrap(), whole);
        assert!(cache.join("downloads").join(crate::artifact::hex(&key)).is_file());
        assert!(!staged(&cache));
        // `get --full`'s completion: the deferred pack downloaded whole, its artifacts completed from it.
        let full = root.join("cache-full");
        assert!(matches!(get_from(&good_server, &key, &full, true, || {}), Ok(Got::Unpacked { modules: 1, .. })));
        assert_eq!(admitted(&full, &key).unwrap(), vec![hash], "the marker names the archive's artifacts");
        assert_eq!(super::super::partial::complete_all(&full, &[hash]).unwrap(), 1);
        assert_eq!(std::fs::read(full.join(&artifact)).unwrap(), whole);
        assert_eq!(super::super::partial::complete_all(&full, &[hash]).unwrap(), 0);

        let mut corrupt = bytes.clone();
        corrupt[64] ^= 0xff;
        let (cut, at) = server("cut", Some(bytes.as_slice()));
        std::fs::write(at.with_extension("cut"), (bytes.len() / 2).to_string()).unwrap();
        for (name, dir, from_curl) in [
            ("missing", server("missing", None).0, Some("404")),
            ("cut", cut, Some("curl: (18)")),
            ("corrupt", server("corrupt", Some(corrupt.as_slice())).0, None),
        ] {
            let cache = root.join(format!("cache-{name}"));
            std::fs::create_dir_all(&cache).unwrap();
            let e = get_from(&serve(dir), &key, &cache, true, || {}).map(|_| ()).unwrap_err();
            match from_curl {
                Some(says) => assert!(e.contains(says), "{name}: {e}"),
                None => assert!(!e.contains("curl"), "{name}: {e}"),
            }
            assert!(!cache.join(&artifact).exists(), "{name}");
            assert!(!cache.join(&entry).exists(), "{name}");
            assert!(!cache.join("downloads").join(crate::artifact::hex(&key)).exists(), "{name}");
            assert!(!staged(&cache), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// The key covers the package, its revision, what its manifest pins and the base set, not the pins' order.
    #[test]
    fn key_covers_the_package() {
        let base = [1; 32];
        let pins = |v: &[(&str, &str)]| v.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect::<Vec<_>>();
        let a = key(&base, "mathlib", "r1", &pins(&[("batteries", "b1"), ("aesop", "a1")]));
        assert_eq!(a, key(&base, "mathlib", "r1", &pins(&[("aesop", "a1"), ("batteries", "b1")])));
        assert_ne!(a, key(&base, "mathlib", "r2", &pins(&[("batteries", "b1"), ("aesop", "a1")])));
        assert_ne!(a, key(&base, "mathlib", "r1", &pins(&[("batteries", "b2"), ("aesop", "a1")])));
        assert_ne!(a, key(&[2; 32], "mathlib", "r1", &pins(&[("batteries", "b1"), ("aesop", "a1")])));
        let manifest = r#"{"packages": [{"name": "batteries", "rev": "b1", "type": "git"}, {"name": "local", "type": "path"}]}"#;
        assert_eq!(pinned(manifest).unwrap(), pins(&[("batteries", "b1")]));
    }

    /// release/cache-key.py computes the same key: its VECTOR.
    #[test]
    fn key_matches_cache_key_py() {
        let pins = |p: &[(&str, &str)]| p.iter().map(|(n, r)| (n.to_string(), r.to_string())).collect::<Vec<_>>();
        let k = key_of("test-build", &[1; 32], "mathlib", "r1", &pins(&[("batteries", "b1"), ("aesop", "a1")]));
        assert_eq!(crate::artifact::hex(&k), "75b4caedf709636bf27b93b018e90536272e9fc8cae1b3a327e5303a40b54a33");
    }
}
